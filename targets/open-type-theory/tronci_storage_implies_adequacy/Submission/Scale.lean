import Submission.Recode

/-! An application with unbounded branching and unrestricted uses of
bound variables inside the children. The length of the outer flat spine
need not identify the numeral, grow monotonically, or bound its size. -/
noncomputable section
namespace Tronci.Machine.Window
open Term Queries Twice Guards Expr

def tallyBody := fn 4 (arg 2 ◇ arg 1 ◇ arg 0 ◇
  (arg 3 ◇ arg 2 ◇ (val (v grow) ◇ arg 1) ◇ (val (v churchSucc) ◇ arg 0)))
def tally := fix tallyBody

theorem tally_eq {x : V} {n b : Nat} (h : Measures x b n) :
    tally ⊙ x ⊙ v (gather (b+1)) ⊙ v (church 0) = v (church n) := by
  have step (g a) : tally ⊙ x ⊙ g ⊙ a = x ⊙ g ⊙ a ⊙ (tally ⊙ x ⊙ (v grow ⊙ g) ⊙ (v churchSucc ⊙ a)) := by
    conv => lhs; unfold tally; rw [fix_eq]
    simp only [tally,tallyBody,fn,apply_bind,eval0,eval,push]
  suffices ∀ j k, k+j = n → tally ⊙ x ⊙ v (gather (b+k+1)) ⊙ v (church k) = v (church n) from
    this n 0 (Nat.zero_add _)
  intro j
  induction j with
  | zero =>
    intro k eq; rw [Nat.add_zero] at eq; subst k
    rw [step,h _ (Nat.le_refl _),ite_eq_left rfl,kt]
  | succ j ih =>
    intro k eq; rw [step,h _ (by omega),ite_eq_right (by omega),kf,← vapp churchSucc,
      veq.mpr (church_successor.2 k)]
    exact ih (k+1) (by omega)

theorem width {d : Nat → Term} (hd : IsNumeralSystem d) (hs : HasStorageOperator d)
    {L : Nat → List Term} (out : ∀ n x, Conv (d n ⬝ x) (apps x (L n))) :
    ∃ W : V, ∀ n, W ⊙ v (d n) = v (church (L n).length) := by
  obtain ⟨b,P,_,p⟩ := Twice.flat hd hs out
  let tester := fn 2 (val (v P) ◇ arg 1 ◇ (val (v T) ◇ arg 0))
  have test (n) : Measures (tester ⊙ v (d n)) b (L n).length := by
    intro k le
    have a := p n k (T ⬝ gather (b+k+1)) (Search.yes _ _) le
    simp only [tester,fn,apply_bind,eval0,eval,push]
    apply (veq.mpr a).trans; split <;> split <;> first | rfl | omega
  refine ⟨fn 1 (val tally ◇ (val tester ◇ arg 0) ◇ val (v (gather (b+1))) ◇
    val (v (church 0))),fun n => ?_⟩
  simp only [fn,apply_bind,eval0,eval,push]; exact tally_eq (test n)

/-- A fixed lambda-definable transformation of the length is enough. -/
theorem scaled {d : Nat → Term} (hd : IsNumeralSystem d) (hs : HasStorageOperator d)
    {L : Nat → List Term} (out : ∀ n x, Conv (d n ⬝ x) (apps x (L n)))
    (scale : V) (bound : ∀ n, ∃ b, Counts (scale ⊙ v (church (L n).length)) b ∧ Fits b (d n)) :
    IsAdequate d := by
  obtain ⟨W,hW⟩ := width hd hs out
  apply dynamic hd hs (fn 1 (val scale ◇ (val W ◇ arg 0)))
  intro n
  obtain ⟨b,h,k⟩ := bound n
  exact ⟨b,k,by simp only [fn,apply_bind,eval0,eval,push,hW]; exact h⟩

theorem widest {d : Nat → Term} (hd : IsNumeralSystem d) (hs : HasStorageOperator d)
    {L : Nat → List Term} (out : ∀ n x, Conv (d n ⬝ x) (apps x (L n)))
    (bound : ∀ n, Degree (L n).length (d n)) : IsAdequate d := by
  apply scaled hd hs out (v I)
  exact fun n => ⟨_,by rw [it]; exact count_church _,(bound n).fits⟩

end Tronci.Machine.Window
