import Submission.Reader

/-!
# Equality on stored families, and the successor search

The two results below use only `Support.Tronci`, so every Tronci workspace can import
them. `Discriminator.lean` and `Predecessor.lean` restate them with the predicates of
`Support.TronciQuote`.
-/

namespace Tronci.Machine
open Term Queries Window Expr

/-- One closed equality test for every injective family of closed normal terms stored by
`O`. The reader, and hence the test, depends on `O` alone. -/
theorem equalityFor (O : Term) : ∃ Δ : Term, Δ.Closed ∧ ∀ d : Nat → Term,
    (∀ n, (d n).Normal) → (∀ n, (d n).Closed) → Function.Injective d →
    IsStorageOperator d O → ∀ m n, Conv (Δ ⬝ d m ⬝ d n) (if m = n then T else F) := by
  obtain ⟨Q, read⟩ := Meter.reader O
  let E := fn 2 (val Quote.eq ◇ (val Q ◇ arg 1) ◇ (val Q ◇ arg 0))
  obtain ⟨Δ, closed, applyΔ⟩ := close₂ E
  refine ⟨Δ, closed, fun d hn hc inj ho => ?_⟩
  obtain ⟨co, store⟩ := (isStorageOperator_iff d O).mp ho
  -- Fix witnesses in the proof only. They are not parameters of E.
  obtain ⟨u, hu⟩ := Classical.axiomOfChoice store
  have codeAt (n : Nat) : Q ⊙ v (d n) = Quote.text (u n) := by
    obtain ⟨cu, conv, run⟩ := hu n
    exact read co _ _ (hn n) (hc n) cu conv
      (initial_run (hc n) (fun θ h => run θ h _)) (run _ conv _)
  intro m n
  have same : Quote.lit (u m) = Quote.lit (u n) ↔ m = n := by
    constructor
    · intro h
      have e := Quote.lit_inj h
      exact inj (((hu m).2.1.symm.trans (e.symm ▸ (hu n).2.1)).eq_of_normal (hn m) (hn n))
    · intro h; rw [h]
  apply applyΔ _ _ _ (hc m) (hc n) (by split; exact tc; exact fc)
  simp only [E, fn, apply_bind, eval0, eval, push, codeAt, Quote.text, Quote.equal, same]
  split <;> rfl

/-- An equality test and a successor give a predecessor on any family of closed terms.
The search uses neither a zero test nor a representation of the indices. -/
theorem search {d : Nat → Term} {Δ S : Term}
    (test : ∀ m n, Conv (Δ ⬝ d m ⬝ d n) (if m = n then T else F))
    (closed : ∀ n, (d n).Closed) (hs : IsSuccessor d S) : ∃ P, IsPredecessor d P := by
  -- L x y = Δ (S x) y x (L (S x) y), with x the candidate and y the input.
  let next := val (v S) ◇ arg 1
  let step := fn 3 (val (v Δ) ◇ next ◇ arg 0 ◇ arg 1 ◇ (arg 2 ◇ next ◇ arg 0))
  let L := fix step
  have run (k n : Nat) : L ⊙ v (d k) ⊙ v (d (n+1)) =
      v (if k = n then T else F) ⊙ v (d k) ⊙ (L ⊙ v (d (k+1)) ⊙ v (d (n+1))) := by
    have succ : v S ⊙ v (d k) = v (d (k+1)) := veq.mpr (hs.2 k)
    have t := veq.mpr (test (k+1) (n+1))
    simp only [vapp, Nat.succ.injEq] at t
    conv => lhs; rw [show L = step ⊙ L from fix_eq step]
    simp only [step, next, fn, apply_bind, eval0, eval, push, succ, t]
  obtain ⟨R, cr, applyR⟩ := close₂ L
  refine ⟨R ⬝ d 0, fun i => ⟨cr i, closed 0 i⟩, fun n => ?_⟩
  apply applyR _ _ _ (closed 0) (closed (n+1)) (closed n)
  -- Each earlier comparison misses, so the search reaches d n.
  have advance (k : Nat) (hk : k ≤ n) :
      L ⊙ v (d 0) ⊙ v (d (n+1)) = L ⊙ v (d k) ⊙ v (d (n+1)) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [ih (Nat.le_of_succ_le hk), run k n, ite_eq_right (Nat.ne_of_lt hk), kf]
  rw [advance n (Nat.le_refl n), run n n, ite_eq_left rfl, kt]

end Tronci.Machine
