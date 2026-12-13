import Submission.Observed

/-! A replayable raw callback H takes a labeling function f. On a
successful run it gives `f h (H₁ f) ... (Hₙ f)`, where h is a labeled
machine closure. The crucial local condition is that changing f at h
leaves all Hᵢ f unchanged. No branching or binder bound is needed. -/
noncomputable section
namespace Tronci.Machine.Replay
open Term Queries Twice Expr Window

-- A label distinguishes *binding sites*, not the values in the slots.
def name (k : Nat) := Quote.bits (Quote.ix k)
def tagOf (k : Nat) (a : V) := pack ⊙ name k ⊙ a ⊙ v I

def replace := fn 4 (val Quote.eq ◇ (arg 3 ◇ val left) ◇ (arg 0 ◇ val left) ◇
  arg 2 ◇ (arg 1 ◇ arg 0))

theorem replace_eq (k j : Nat) (a b x f : V) :
    replace ⊙ tagOf k a ⊙ x ⊙ f ⊙ tagOf j b = if k = j then x else f ⊙ tagOf j b := by
  simp only [replace,fn,apply_bind,eval0,eval,push,tagOf,fst,name,Quote.equal,
    Quote.ix_inj.eq_iff]; split <;> simp

def get := fn 2 (arg 0 ◇ val right ◇ arg 1)
theorem get_eq (p : V) (k : Nat) (a : V) : get ⊙ p ⊙ tagOf k a = a ⊙ p := by
  simp only [get,fn,apply_bind,eval0,eval,push,tagOf,snd]

def rerun := fn 4 (arg 3 ◇ (val replace ◇ arg 2 ◇ arg 0 ◇ arg 1))

def lengthOf := fn 2 (val tally ◇ (val check ◇
  (val rerun ◇ arg 1 ◇ arg 0 ◇ (val get ◇ val right)) ◇ (val get ◇ val right ◇ arg 0)) ◇
  val (v (gather 1)) ◇ val (v (church 0)))

/-- A reply schema with a varying argument vector. Only the head
position is required to be independently programmable. -/
structure Reply (H h : V) (L : V → List V) (n : Nat) : Prop where
  size : ∀ f, (L f).length = n
  call : ∀ f, H ⊙ f = spine (f ⊙ h) (L f)
  separate : ∀ x f, H ⊙ (replace ⊙ h ⊙ x ⊙ f) = spine x (L f)
  consumed : spine (get ⊙ right ⊙ h) (L (get ⊙ right)) = v I

variable {H h : V} {L : V → List V} {n : Nat}

theorem Reply.length (r : Reply H h L n) : lengthOf ⊙ H ⊙ h = v (church n) := by
  have make : Makes (rerun ⊙ H ⊙ h ⊙ (get ⊙ right)) (L (get ⊙ right)) := by
    intro x; simp only [rerun,fn,apply_bind,eval0,eval,push,r.separate]
  have m : Measures (check ⊙ (rerun ⊙ H ⊙ h ⊙ (get ⊙ right)) ⊙ (get ⊙ right ⊙ h)) 0 n := by
    intro k le
    rw [Nat.zero_add,check_eq make r.consumed (by rw [r.size]; exact le),r.size]
  simp only [lengthOf,fn,apply_bind,eval0,eval,push]; exact tally_eq m

-- A lazy simultaneous probe. Only the selected label's length is forced.
def skipN := fn 2 (arg 1 ◇ val (v I) ◇ val (v grow) ◇ (val (v T) ◇ arg 0) ◇ val (v I))
def identify := fn 2 (val skipN ◇ (val lengthOf ◇ arg 1 ◇ arg 0) ◇ arg 0)

theorem grows (n : Nat) : iterV (v I) (v grow) n = v (gather n) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iterV,ih,gather,vapp]

theorem Reply.find (r : Reply H h L n) : H ⊙ (identify ⊙ H) = h := by
  rw [r.call]
  have a : identify ⊙ H ⊙ h = Window.ignore n ⊙ h := by
    simp only [identify,skipN,Window.ignore,fn,apply_bind,eval0,eval,push,r.length,
      count_church n _ _,grows]
  rw [a]; exact (r.size (identify ⊙ H)) ▸ ignore_eq h (L (identify ⊙ H))

def readAll := fn 4 (arg 3 ◇ (val replace ◇ arg 2 ◇
   (arg 1 ◇ val endList ◇ val readStep ◇ val (v I)) ◇ arg 0))

theorem reads (n : Nat) : iterV endList readStep n = readN n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iterV,ih,readN]

theorem Reply.read (r : Reply H h L n) (f : V) :
    readAll ⊙ H ⊙ h ⊙ v (church n) ⊙ f = stack (L f) := by
  simp only [readAll,fn,apply_bind,eval0,eval,push,count_church n _ _,reads,r.separate]
  exact r.size f ▸ read_eq (L f)

-- Transpose a function returning a Scott list to a Scott list of
-- functions. No function extensionality in the beta algebra is required.
def first := fn 2 (arg 1 ◇ arg 0 ◇ val (v F) ◇ val (v T))
def rest := fn 2 (arg 1 ◇ arg 0 ◇ val (v F) ◇ val (v F))
def tabStep := fn 3 (val cell ◇ (arg 1 ◇ (val first ◇ arg 0)) ◇
  (arg 2 ◇ arg 1 ◇ (val rest ◇ arg 0)))
def tabBase := v T ⊙ (v T ⊙ v T)
def tabulate := fn 3 (arg 2 ◇ val tabBase ◇ val tabStep ◇ arg 1 ◇ arg 0)

inductive Implements : List V → List (V → V) → Prop
  | nil : Implements [] []
  | cons {x g xs gs} : (∀ f, x ⊙ f = g f) → Implements xs gs → Implements (x::xs) (g::gs)

theorem tab_eq (a M : V) (l : List (V → V))
    (m : ∀ f, M ⊙ f = stack (l.map (· f))) :
    ∃ r : List V, Implements r l ∧
      tabulate ⊙ v (church l.length) ⊙ a ⊙ M = stack (r.map (a ⊙ ·)) := by
  simp only [tabulate,fn,apply_bind,eval0,eval,push,count_church _ _ _]
  induction l generalizing M with
  | nil => exact ⟨[],.nil,by rw [List.length_nil,iterV,tabBase,kt,kt]; rfl⟩
  | cons g l ih =>
    have f1 (f : V) : first ⊙ M ⊙ f = g f := by
      simp only [first,fn,apply_bind,eval0,eval,push,m,List.map_cons,more,kt]
    have f2 (f : V) : rest ⊙ M ⊙ f = stack (l.map (· f)) := by
      simp only [rest,fn,apply_bind,eval0,eval,push,m,List.map_cons,more,kf]
    obtain ⟨r,hr,eq⟩ := ih _ f2
    refine ⟨first ⊙ M :: r,.cons f1 hr,?_⟩
    simp only [List.length_cons,iterV,tabStep,fn,apply_bind,eval0,eval,push,List.map_cons,stack]
    exact congrArg (act (cell ⊙ (a ⊙ (first ⊙ M)))) eq

def jump := fn 3 (arg 0 ◇ val right ◇ val code ◇
  (val tabulate ◇ (val lengthOf ◇ arg 1 ◇ arg 0) ◇ arg 2 ◇
   (val readAll ◇ arg 1 ◇ arg 0 ◇ (val lengthOf ◇ arg 1 ◇ arg 0))))
def drive := fn 2 (val jump ◇ arg 1 ◇ arg 0 ◇ (arg 0 ◇ (val identify ◇ arg 0)))

theorem advance (a : V) (l : List (V → V))
    (r : Reply H h (fun f => l.map (· f)) l.length) :
    ∃ children : List V, Implements children l ∧
    drive ⊙ a ⊙ H = h ⊙ right ⊙ code ⊙ stack (children.map (a ⊙ ·)) := by
  obtain ⟨c,m,e⟩ := tab_eq a _ l r.read
  refine ⟨c,m,?_⟩
  simp only [drive,jump,fn,apply_bind,eval0,eval,push,r.find,r.length,e]

end Tronci.Machine.Replay
