import Checks
import Submission.Bounded

/-! Sharpness of the two-trace obligation in Meter.reader. This check imports
some of the machine and quotation library, not the reader or storage theorems. -/
namespace Review
open Tronci Tronci.Term Tronci.Nour Tronci.Queries Tronci.Machine
open Tronci.Machine.Window Tronci.Machine.Expr

def marked (n : Nat) := paint 1 (syn (fun _ => endSlot)) (num n)

/-- Fixed t = dₙ and u = its painted presentation. Both traces are genuine head
reductions; the one failed premise is closedness of u. -/
theorem traces (n : Nat) : (num n).Normal ∧ (num n).Closed ∧ Conv (marked n) (num n) ∧
    HeadRed (initial passThrough (num n)) (var 0 ⬝ marked n) ∧
    HeadRed (passThrough ⬝ marked n ⬝ var 0) (var 0 ⬝ marked n) ∧ ¬ (marked n).Closed := by
  have e : Conv (marked n) (num n) := by
    simpa only [marked, (num_closed n).subst] using paint_conv (num n) 1 (syn (fun _ => endSlot))
  have run := passThrough_headRed (marked n) (var 0)
  refine ⟨num_normal n, num_closed n, e, run, run, fun closed => ?_⟩
  have free := closed 1
  obtain ⟨a, ha⟩ := paint_tag (num n) 1 (syn (fun _ => endSlot))
  rw [marked, ha] at free
  exact free.2 rfl

/-- Meter.reader with only u.Closed removed is false, even at one closed O.
Use the library's word comparator, but not its storage-to-discriminator result. -/
theorem noLooseReader : ¬ ∃ Q : V, passThrough.Closed → ∀ t u : Term,
    t.Normal → t.Closed → Conv u t →
    HeadRed (initial passThrough t) (var 0 ⬝ u) →
    HeadRed (passThrough ⬝ u ⬝ var 0) (var 0 ⬝ u) →
    Q ⊙ v t = Quote.text u := by
  rintro ⟨Q, read⟩
  have codes (n) : Q ⊙ v (num n) = Quote.text (marked n) := by
    obtain ⟨norm, ct, cv, a, b, _⟩ := traces n
    exact read passThrough_conv.1 _ _ norm ct cv a b
  let C := fn 1 (val Quote.eq ◇ val (Quote.text (marked 1)) ◇ (val Q ◇ arg 0))
  apply noRow (raw C)
  intro k
  have key : Quote.lit (marked 1) = Quote.lit (marked (k+1)) ↔ k = 0 := by
    constructor
    · intro eq
      have a := (traces 1).2.2.1
      rw [Quote.lit_inj eq] at a
      exact Nat.succ.inj ((Nour.system.conv_iff _ _).mp ((traces (k+1)).2.2.1.symm.trans a))
    · rintro rfl; rfl
  apply veq.mp
  rw [vapp, rep]
  simp only [C, fn, apply_bind, eval0, eval, push, codes, Quote.text, Quote.equal, key]
  split <;> rfl

#print axioms traces
#print axioms noLooseReader
end Review
