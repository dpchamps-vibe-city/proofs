import Submission.Stacks

/-! Sliding-window selectors. At the native/compiled boundary we see an
unknown number of ordinary arguments (at most w+1), followed by *any*
number of selectors. The latter may have been forwarded unchanged by a
short lambda prefix. After padding, we recover the entire list without
having to distinguish a forwarded selector from an ordinary child. -/
noncomputable section
namespace Tronci.Machine.Window
open Term Queries Twice Expr

def post : List V → V
  | [] => v I
  | x::l => fn 1 (val (post l) ◇ (arg 0 ◇ val x))

theorem post_eq (l : List V) (a : V) : post l ⊙ a = spine a l := by
  induction l generalizing a with
  | nil => exact it _
  | cons x l ih => simp only [post,fn,apply_bind,eval0,eval,push,ih,scons]

theorem gather_eq (l : List V) (f a : V) :
    spine (v (gather l.length) ⊙ f ⊙ a) l = f ⊙ spine a l := by
  have h := veq.mpr (collect (l.map raw) (raw f) (raw a))
  simp only [vapps,vapp,List.length_map,List.map_map,Function.comp_def,rep] at h
  simpa using h

def ignore (w : Nat) := fn 1 (val (v (gather w)) ◇ (val (v T) ◇ arg 0) ◇ val (v I))

theorem ignore_eq (a : V) (l : List V) : spine (ignore l.length ⊙ a) l = a := by
  simp only [ignore,fn,apply_bind,eval0,eval,push,gather_eq,kt]

/-- A selector that receives a packet as its first argument sends the
packet's continue branch to D. E selects the stop branch instead. -/
def D (w : Nat) := fn 1 (val (ignore (w+1)) ◇ (arg 0 ◇ val left ◇ val code))
def E (w : Nat) := fn 1 (val (ignore (w+1)) ◇ (arg 0 ◇ val right))
def trail (w : Nat) := List.replicate w (v I) ++ [D w]

def send (w : Nat) := fn 4 (val (post (trail w)) ◇ (arg 0 ◇
  (val pack ◇ arg 3 ◇ (arg 2 ◇ val (v T)) ◇ (arg 1 ◇ arg 0))))

def body (w : Nat) := fn 3 (val (v (gather w)) ◇ (val (send w) ◇ arg 0 ◇ arg 1) ◇
  (arg 2 ◇ (val snoc ◇ arg 1 ◇ arg 0)))
def slide (w : Nat) := fix (body w)

theorem slide_eq (w : Nat) (k x z : V) (l : List V) (len : l.length = w) :
    spine (slide w ⊙ k ⊙ x) l ⊙ z = spine (z ⊙ (pack ⊙ x ⊙ (k ⊙ v T) ⊙
      (spine (slide w ⊙ (snoc ⊙ k ⊙ x)) l ⊙ z))) (trail w) := by
  have eq : slide w ⊙ k ⊙ x = v (gather w) ⊙ (send w ⊙ x ⊙ k) ⊙
      (slide w ⊙ (snoc ⊙ k ⊙ x)) := by
    conv => lhs; unfold slide; rw [fix_eq]
    simp only [body,slide,fn,apply_bind,eval0,eval,push]
  subst w
  rw [eq,gather_eq]
  simp only [send,fn,apply_bind,eval0,eval,push,post_eq]

theorem shift (w : Nat) (k p : V) :
    spine (slide w ⊙ k ⊙ p) (trail w) = p ⊙ code := by
  unfold trail
  rw [scat, scons, snil,slide_eq _ _ _ _ _ (List.length_replicate ..)]
  have len : (trail w).length = w+1 := by simp [trail]
  have drop (a) : spine (ignore (w+1) ⊙ a) (trail w) = a := len ▸ ignore_eq a (trail w)
  have step (a) : D w ⊙ a = ignore (w+1) ⊙ (a ⊙ left ⊙ code) := by
    simp only [D,fn,apply_bind,eval0,eval,push]
  rw [step,drop,fst]

theorem last (w : Nat) (p : V) : spine (E w ⊙ p) (trail w) = p ⊙ right := by
  have len : (trail w).length = w+1 := by simp [trail]
  have drop (a) : spine (ignore (w+1) ⊙ a) (trail w) = a := len ▸ ignore_eq a (trail w)
  simp only [E,fn,apply_bind,eval0,eval,push,drop]

def start := fn 2 (val pack ◇ arg 1 ◇ arg 0 ◇ val (v I))
def sel (w : Nat) := fn 1 (val (slide w) ◇ (val start ◇ arg 0))
def pad (w : Nat) := List.replicate (w+1) (sel w ⊙ v I) ++ [E w]

theorem sel_eq (w : Nat) (a) : sel w ⊙ a = slide w ⊙ (start ⊙ a) := by
  simp only [sel,fn,apply_bind,eval0,eval,push]

def Moves (w : Nat) (x : V) := ∀ p, spine (x ⊙ p) (trail w) = p ⊙ code

theorem moves (w : Nat) (a : V) : Moves w (sel w ⊙ a) := by
  intro p; rw [sel_eq,shift]

def Ready (w : Nat) (l : List V) := ∀ i h, w+1 ≤ i → Moves w (l[i]'h)

theorem advance {w : Nat} (k x : V) {l : List V} (lt : w < l.length)
    (ok : Moves w (l[w]'lt)) :
    spine (slide w ⊙ k ⊙ x) l = spine (slide w ⊙ (snoc ⊙ k ⊙ x)) l := by
  generalize ha : l[w]'lt = z at ok
  have decomp : l = l.take w ++ z :: l.drop (w+1) := by
    rw [← ha,← List.drop_eq_getElem_cons lt,List.take_append_drop]
  have len : (l.take w).length = w := by simp; omega
  rw [decomp,scat,scat,scons,scons,slide_eq _ _ _ _ _ len,ok _,sim]

theorem run (w : Nat) (a : V) (raws fwd : List V) (le : Ready w raws) :
    spine (sel w ⊙ a) (raws ++ fwd.map (sel w ⊙ ·) ++ pad w) =
      pack ⊙ a ⊙ stack (raws ++ fwd.map (sel w ⊙ ·)) ⊙ v I := by
  let args := raws ++ fwd.map (sel w ⊙ ·)
  have ok : ∀ i h, w+1 ≤ i → i < args.length+(w+1) →
      Moves w ((args ++ pad w)[i]'h) := by
    intro i h hi bound
    by_cases e : i < args.length
    · rw [List.getElem_append_left e]
      unfold args
      by_cases z : i < raws.length
      · rw [List.getElem_append_left z]; exact le _ _ hi
      rw [List.getElem_append_right (by omega),List.getElem_map]; exact moves _ _
    · rw [List.getElem_append_right (by omega)]
      unfold pad
      rw [List.getElem_append_left (by rw [List.length_replicate]; omega),List.getElem_replicate]
      exact moves _ _
  rw [sel_eq]
  suffices ∀ (r pre : List V) (k : V), pre ++ r = args →
      (∀ l, k ⊙ stack l = pack ⊙ a ⊙ stack (pre ++ l) ⊙ v I) →
      spine (slide w ⊙ k) (r ++ pad w) = pack ⊙ a ⊙ stack args ⊙ v I by
    apply this args [] _ rfl
    intro l; simp only [start,fn,apply_bind,eval0,eval,push,List.nil_append]
  intro r
  induction r with
  | nil =>
    intro pre k e h
    rw [List.append_nil] at e
    subst pre
    simp only [List.nil_append,pad,List.replicate_succ,List.cons_append,scons,scat,snil]
    rw [slide_eq _ _ _ _ _ (List.length_replicate ..),last,snd]
    simpa only [List.append_nil,stack] using h []
  | cons x r ih =>
    intro pre k e h
    have sz : pre.length + (r.length + 1) = args.length := by simpa using congrArg List.length e
    have big : w < (r ++ pad w).length := by simp [pad]; omega
    have get : Moves w ((r ++ pad w)[w]'big) := by
      have eq : args ++ pad w = (pre ++ [x]) ++ (r ++ pad w) := by simp [← e]
      have hit : pre.length+1+w < (args ++ pad w).length := by simp [pad]; omega
      have y := ok (pre.length+1+w) hit (by omega) (by omega)
      simp only [eq] at y
      rw [List.getElem_append_right (by simp)] at y
      simpa using y
    rw [List.cons_append,scons,advance k x big get]
    apply ih (pre ++ [x]) _ (by simp [e])
    intro l; simp only [snoc,fn,apply_bind,eval0,eval,push,List.append_assoc,List.singleton_append]
    exact h (x::l)

end Tronci.Machine.Window
