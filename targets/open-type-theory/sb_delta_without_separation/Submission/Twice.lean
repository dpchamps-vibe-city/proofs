import Submission.Append

/-! A length test for a *flat* stack with arbitrary, unknown contents. The
only prerequisite is a term that can consume the stack, leaving I behind.
Use two copies: replay the prefix from the first on the suffix of the second.
The two copies need not be compared or normalized. -/
namespace Tronci.Twice
open Term Search Queries

def I : Term := lam (var 0)

theorem ic : I.Closed := fun i => Nat.zero_ne_add_one i
theorem tc : T.Closed := by simp [T, Closed, Fresh]
theorem fc : F.Closed := by simp [F, Closed, Fresh]
theorem ident (x) : Conv (I ⬝ x) x := (Beta.root (var 0) x).conv

theorem ac {x y : Term} (h : x.Closed) (k : y.Closed) : (x ⬝ y).Closed :=
  fun i => ⟨h i,k i⟩

theorem both {x y s t : Term} (e : Conv x y) (f : Conv s t) : Conv (x ⬝ s) (y ⬝ t) :=
  (l e _).trans (r _ f)

theorem cat (x : Term) (l m : List Term) : apps x (l ++ m) = apps (apps x l) m :=
  List.foldl_append

/-- Collect k applications before calling a continuation. -/
def grow := lam (lam (lam (lam (var 3 ⬝ var 2 ⬝ (var 1 ⬝ var 0)))))

def gather : Nat → Term
  | 0 => I
  | k+1 => grow ⬝ gather k

theorem gc (k : Nat) : (gather k).Closed := by
  induction k with
  | zero => exact ic
  | succ k ih => exact ac (by simp [grow, Closed, Fresh]) ih

theorem collect_step (k : Nat) (f x a : Term) :
    Conv (gather (k+1) ⬝ f ⬝ x ⬝ a) (gather k ⬝ f ⬝ (x ⬝ a)) := by
  have e := (Beta.root (lam (lam (lam (var 3 ⬝ var 2 ⬝ (var 1 ⬝ var 0))))) (gather k)).conv
  simp only [inst, Term.subst, up, single, (gc k).rename] at e
  have b := (Beta.root (lam (lam (gather k ⬝ var 2 ⬝ (var 1 ⬝ var 0)))) f).conv
  simp only [inst, Term.subst, up, single, (gc k).subst] at b
  let f' := f.rename Nat.succ
  have c := (Beta.root (lam (gather k ⬝ f'.rename Nat.succ ⬝ (var 1 ⬝ var 0))) x).conv
  have sf : (f'.rename Nat.succ).subst (up (single x)) = f' := by
    have h := congrArg (Term.rename Nat.succ) (inst_shift f x)
    rw [inst, rename_subst] at h
    rw [subst_rename]
    exact h
  have d := (Beta.root (gather k ⬝ f' ⬝ (x.rename Nat.succ ⬝ var 0)) a).conv
  simp only [inst, Term.subst, (gc k).subst, sf, up, single] at c d
  have rf : f'.subst (single a) = f := inst_shift f a
  have rx : (x.rename Nat.succ).subst (single a) = x := inst_shift x a
  rw [rf,rx] at d
  exact (l ((l ((l e f).trans b) x).trans c) a).trans d

theorem collect (l : List Term) (f x : Term) :
    Conv (apps (gather l.length ⬝ f ⬝ x) l) (f ⬝ apps x l) := by
  induction l generalizing x with
  | nil => exact Search.l (ident f) x
  | cons a l ih =>
    exact (Append.congr_apps (collect_step l.length f x a) l).trans (ih (x ⬝ a))

/-- K p ignores its argument. Gathering under it therefore skips k slots. -/
theorem skip (l : List Term) (p : Term) :
    Conv (apps (gather l.length ⬝ (T ⬝ p) ⬝ I) l) p :=
  (collect l _ _).trans (yes _ _)

def inner (d g : Term) := lam (d.rename Nat.succ ⬝ (g.rename Nat.succ ⬝ (T ⬝ var 0) ⬝ I)
    ⬝ (T ⬝ var 0) ⬝ (T ⬝ T))

theorem inside (d g p : Term) :
    Conv (inner d g ⬝ p) (d ⬝ (g ⬝ (T ⬝ p) ⬝ I) ⬝ (T ⬝ p) ⬝ (T ⬝ T)) := by
  have e := (Beta.root (d.rename Nat.succ ⬝ (g.rename Nat.succ ⬝ (T ⬝ var 0) ⬝ I)
    ⬝ (T ⬝ var 0) ⬝ (T ⬝ T)) p).conv
  have fix (a : Term) : (a.rename Nat.succ).subst (single p) = a := inst_shift a p
  simp only [inst, Term.subst, fix, tc.subst, ic.subst, single] at e
  exact e

/-- `d x = x L`; `a L = I`. Pop k+1 slots, duplicating the partial call
P = a L[:k+1]. The second call of d skips k+1 slots and resumes P. -/
def twice (d a g : Term) := d ⬝ (g ⬝ inner d g ⬝ a) ⬝ I ⬝ F

variable {d a : Term} {L : List Term}

theorem hit (prod : ∀ x, Conv (d ⬝ x) (apps x L)) (drain : Conv (apps a L) I) :
    Conv (twice d a (gather (L.length+1))) T := by
  let g := gather (L.length+1)
  let p := apps a L ⬝ I
  have hp : Conv p I := (l drain _).trans (ident I)
  have app1 (x : Term) : Conv (apps x L ⬝ I) (apps x (L ++ [I])) := by
    rw [cat]; exact Conv.refl _
  have fill := collect (L ++ [I]) (inner d g) a
  rw [List.length_append] at fill
  have first := (l (prod (g ⬝ inner d g ⬝ a)) I).trans ((app1 _).trans fill)
  rw [cat] at first
  apply (l (first.trans (inside d g p)) F).trans
  have second := l (prod (g ⬝ (T ⬝ p) ⬝ I)) (T ⬝ p)
  have sk := skip (L ++ [T ⬝ p]) p
  rw [cat,List.length_append] at sk
  apply (l (l (second.trans sk) (T ⬝ T)) F).trans
  exact (l ((l hp _).trans (ident _)) F).trans (yes _ _)

theorem miss (prod : ∀ x, Conv (d ⬝ x) (apps x L)) (drain : Conv (apps a L) I)
    (k : Nat) (lt : k < L.length) : Conv (twice d a (gather (k+1))) F := by
  let pre := L.take (k+1)
  let rest := L.drop (k+1)
  have split : L = pre ++ rest := (List.take_append_drop _ _).symm
  have len : pre.length = k+1 := by
    rw [show pre = L.take (k+1) by rfl, List.length_take, Nat.min_eq_left lt]
  have decomp (x : Term) : Conv (d ⬝ x) (apps (apps x pre) rest) := by
    rw [← cat, ← split]; exact prod x
  let p := apps a pre
  let g := gather (k+1)
  have hp : Conv (apps p rest) I := (by rw [show p = apps a pre by rfl, ← cat, ← split]; exact drain)
  have first := collect pre (inner d g) a
  rw [len] at first
  have second := skip pre p
  rw [len] at second
  have run : Conv (d ⬝ (g ⬝ (T ⬝ p) ⬝ I)) I :=
    (decomp _).trans ((Append.congr_apps second rest).trans hp)
  have resume : Conv (inner d g ⬝ p) p :=
    (inside _ _ _).trans ((l ((l run _).trans (ident _)) _).trans (yes _ _))
  have done : Conv (d ⬝ (g ⬝ inner d g ⬝ a)) I :=
    (decomp _).trans ((Append.congr_apps (first.trans resume) rest).trans hp)
  exact (l ((l done I).trans (ident _)) F).trans (ident _)

end Tronci.Twice
