import Submission.Stacks

/-! A λ-definable oracle for matching unbounded flat spines while
simulating a pair of storage computations. Only the projections of the
*current* stack have to consume the two spines. -/
noncomputable section
namespace Tronci.Machine
open Term Queries Twice Expr

def check := v (lam (lam (lam (twice (var 2) (var 1) (var 0)))))

theorem check_run (d a g : Term) : check ⊙ v d ⊙ v a ⊙ v g = v (twice d a g) := by
  let t := twice (var 2) (var 1) (var 0)
  have hc : (lam (lam (lam t))).Closed := by
    intro i
    exact twice_fresh (i := i+3) (by simp [Fresh]) (by simp [Fresh]) (by simp [Fresh])
  unfold check
  rw [← sclosed hc (fun _ => v I),slam,slam,slam]
  apply (sub_eq _ _ (push g (push a (push d (fun _ => I)))) (by
    rintro (_|_|_|_) <;> rfl)).trans
  rw [show t = _ by rfl,twice_sub]; rfl

def Makes (d : V) (l : List V) := ∀ x : V, d ⊙ x = spine x l

theorem check_eq {d a : V} {l : List V} (prod : Makes d l) (consume : spine a l = v I)
    {k : Nat} (le : k ≤ l.length) :
    check ⊙ d ⊙ a ⊙ v (gather (k+1)) = if k = l.length then v T else v F := by
  let r := l.map raw
  have len : r.length = l.length := List.length_map _
  have m : r.map v = l := by simp [r,List.map_map,Function.comp_def,rep]
  have hp (x) : Conv (raw d ⬝ x) (apps x r) := by
    apply veq.mp; rw [vapp,rep,vapps,m,prod]
  have hc : Conv (apps (raw a) r) I := by
    apply veq.mp; rw [vapps,m,rep,consume]
  have eq := check_run (raw d) (raw a) (gather (k+1))
  rw [rep,rep] at eq
  apply eq.trans; split
  · rename_i h
    rw [h,← len]; exact veq.mpr (hit hp hc)
  · exact veq.mpr (miss hp hc k (by omega))

/-- `probe p d a l` consumes the node d's output followed by the
projection p of the pending stack l, starting with consumer `a p`. -/
def probe := fn 4 (val check ◇ (val extend ◇ arg 3 ◇ arg 2 ◇ arg 0) ◇ (arg 1 ◇ arg 3))

def Measures (p : V) (b n : Nat) : Prop := ∀ k ≤ n,
  p ⊙ v (gather (b+k+1)) = if k = n then v T else v F

theorem measure {d : V} {u : List V} (prod : Makes d u) {p a : V} {l : List V}
    (consume : spine (d ⊙ (a ⊙ p)) (l.map (· ⊙ p)) = v I) :
    Measures (probe ⊙ p ⊙ d ⊙ a ⊙ stack l) l.length u.length := by
  intro k le
  let r := u ++ l.map (· ⊙ p)
  have len : r.length = l.length + u.length := by simp [r,Nat.add_comm]
  have hp : Makes (extend ⊙ p ⊙ d ⊙ stack l) r := by
    intro x; rw [extend_eq,prod]; exact (scat _ _ _).symm
  have hc : spine (a ⊙ p) r = v I := by rw [← hp,extend_eq]; exact consume
  simp only [probe,fn,apply_bind,eval0,eval,push]
  rw [check_eq hp hc (by omega),len]; simp only [Nat.add_left_cancel_iff]

/-- Search both lengths simultaneously; the first end either stops
the machine, or supplies the exact child reader to the continuation. -/
def compareBody := fn 6 (arg 4 ◇ arg 1 ◇
    (arg 3 ◇ arg 1 ◇ (arg 2 ◇ (arg 0 ◇ val (v I))) ◇ val (v F)) ◇
    (arg 3 ◇ arg 1 ◇ val (v F) ◇
      (arg 5 ◇ arg 4 ◇ arg 3 ◇ arg 2 ◇ (val (v grow) ◇ arg 1) ◇ (val readStep ◇ arg 0))))
def compareN := fix compareBody

theorem cmp_eq {x y : V} {m n b : Nat} (hx : Measures x b m) (hy : Measures y b n) (c : V)
    {k : Nat} (hm : k ≤ m) (hn : k ≤ n) :
    compareN ⊙ x ⊙ y ⊙ c ⊙ v (gather (b+k+1)) ⊙ readN k =
      if m = n then c ⊙ (readN m ⊙ v I) else v F := by
  have step (g h) : compareN ⊙ x ⊙ y ⊙ c ⊙ g ⊙ h =
      x ⊙ g ⊙ (y ⊙ g ⊙ (c ⊙ (h ⊙ v I)) ⊙ v F) ⊙
        (y ⊙ g ⊙ v F ⊙ (compareN ⊙ x ⊙ y ⊙ c ⊙ (v grow ⊙ g) ⊙ (readStep ⊙ h))) := by
    conv => lhs; unfold compareN; rw [fix_eq]
    simp only [compareN,compareBody,fn,apply_bind,eval0,eval,push]
  suffices ∀ j k, k+j = m → k ≤ n →
      compareN ⊙ x ⊙ y ⊙ c ⊙ v (gather (b+k+1)) ⊙ readN k =
      if m = n then c ⊙ (readN m ⊙ v I) else v F from
    this (m-k) k (by omega) hn
  intro j; induction j with
  | zero =>
    intro i e h
    rw [Nat.add_zero] at e; subst i
    rw [step,hx _ (Nat.le_refl _),ite_eq_left rfl,kt,hy _ h]; split <;> simp
  | succ j ih =>
    intro i e h
    rw [step,hx _ (by omega),ite_eq_right (by omega),kf,hy _ h]
    by_cases a : i = n
    · rw [ite_eq_left a,kt,ite_eq_right (by omega)]
    · rw [ite_eq_right a,kf]; exact ih (i+1) (by omega) (by omega)

def resume := fn 6 (arg 2 ◇ val code ◇ (val pairUp ◇ arg 5 ◇ arg 1 ◇
  (arg 4 ◇ arg 0) ◇ (arg 3 ◇ arg 0)))

def nodeStep := fn 5 (val compareN ◇ (val probe ◇ val left ◇ arg 3 ◇ arg 1 ◇ arg 0) ◇
  (val probe ◇ val right ◇ arg 2 ◇ arg 1 ◇ arg 0) ◇
  (val resume ◇ arg 4 ◇ arg 3 ◇ arg 2 ◇ arg 1 ◇ arg 0) ◇
  (val count ◇ arg 0) ◇ val endList)

def nodeCall := fn 4 (arg 0 ◇ val (v F) ◇ (val nodeStep ◇ arg 3 ◇ arg 2 ◇ arg 1))
def nodeBody := fn 3 (val pack ◇ arg 1 ◇ arg 0 ◇ (val nodeCall ◇ arg 2 ◇ arg 1 ◇ arg 0))
def node := fix nodeBody

theorem node_eq (x y : V) : node ⊙ x ⊙ y = pack ⊙ x ⊙ y ⊙ (nodeCall ⊙ node ⊙ x ⊙ y) := by
  conv => lhs; unfold node; rw [fix_eq]
  simp only [node,nodeBody,fn,apply_bind,eval0,eval,push]

@[simp] theorem nl (x y : V) : node ⊙ x ⊙ y ⊙ left = x := by rw [node_eq,fst]
@[simp] theorem nr (x y : V) : node ⊙ x ⊙ y ⊙ right = y := by rw [node_eq,snd]

def zipped (l r : List V) := List.zipWith (fun x y => node ⊙ x ⊙ y) l r

theorem branch {d e a : V} {l r s : List V} (hd : Makes d l) (he : Makes e r)
    (hl : spine (d ⊙ (a ⊙ left)) (s.map (· ⊙ left)) = v I)
    (hr : spine (e ⊙ (a ⊙ right)) (s.map (· ⊙ right)) = v I) :
    node ⊙ d ⊙ e ⊙ code ⊙ stack (a::s) =
      if l.length = r.length then a ⊙ code ⊙ stack (zipped l r ++ s) else v F := by
  have m := cmp_eq (measure hd hl) (measure he hr)
    (resume ⊙ node ⊙ d ⊙ e ⊙ a ⊙ stack s) (Nat.zero_le _) (Nat.zero_le _)
  rw [node_eq,sim]
  simp only [nodeCall,nodeStep,fn,apply_bind,eval0,eval,push,more,count_eq]
  apply m.trans
  split
  · rename_i eq
    simp only [resume,fn,apply_bind,eval0,eval,push]
    rw [hd _,read_eq,eq,he _,read_eq,pair_eq _ _ _ _ eq]; rfl
  · rfl
end Tronci.Machine
