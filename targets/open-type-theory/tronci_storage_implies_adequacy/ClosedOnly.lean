import Submission.Probes

/-!
# Closed versus open presentations (first review, Attack 5)

Adapted from the second review's scratch check. This file is separate from the
reviewed submission. It uses only the earlier lemmas about head reduction, not
storage implying adequacy.
-/
namespace Tronci
open Term Queries Twice Guards Relation

/-- Leave the observer (slot 0) alone. If every constant closing substitution
on the other slots gives the same answer, the open run gives that answer too. -/
private theorem reflect_output {x u : Term} (h : ∀ a : Term, a.Closed →
    HeadRed (x.subst (fill (fun _ => a))) (var 0 ⬝ u)) : HeadRed x (var 0 ⬝ u) := by
  obtain ⟨i, l, run⟩ := expose (h I ic)
  have rest (a : Term) (ca : a.Closed) := cancel (run.subst (fill (fun _ => a))) (h a ca)
  cases i with
  | succ i =>
    -- A free data variable at the head can be given more binders than arguments.
    have r := rest (padding l.length) (padding_closed _)
    rw [apps_subst, subst, fill] at r
    have bound := arity_bound r
    rw [arity_padding, List.length_map] at bound
    exact (Nat.not_succ_le_self _ bound).elim
  | zero =>
    -- No further steps are possible. Agreement for I and T excludes any
    -- residual data variable, so the identity substitution gives the same term.
    have obs (a : Term) (ca : a.Closed) :
        (apps (var 0) l).subst (fill (fun _ => a)) = var 0 ⬝ u := by
      have r := rest a ca
      rw [apps_subst, subst, fill] at r ⊢
      exact ((reflTransGen_iff_eq (rigid 0 _)).mp r).symm
    have e := agree (ζ := var) _ ((obs I ic).trans (obs T tc).symm) (by
      rintro (_ | k) hk
      · rfl
      · simp [fill, I, T] at hk)
    rw [subst_id, obs I ic] at e
    exact e.symm ▸ run

/-- The same closed operator and the same closed representative work on open
presentations. In fact the observer need not be fresh for the input. -/
theorem storage_run_of_closed {O d τ : Term} (co : O.Closed) (cd : d.Closed) (ct : τ.Closed)
    (h : ∀ t : Term, t.Closed → Conv t d → ∀ f, HeadRed (O ⬝ t ⬝ var f) (var f ⬝ τ))
    {θ : Term} (ht : Conv θ d) (f : Nat) : HeadRed (O ⬝ θ ⬝ var f) (var f ⬝ τ) := by
  -- Shift all input variables out of the observer slot before closing them.
  have run : HeadRed (O ⬝ θ.rename Nat.succ ⬝ var 0) (var 0 ⬝ τ) := by
    apply reflect_output
    intro a ca
    simp only [subst, co.subst, subst_rename, fill]
    have eq := cv_sub ht (fun _ => a)
    rw [cd.subst] at eq
    exact h _ (fun _ => fresh_sub θ (fun _ => ca _)) eq 0
  have undo : (θ.rename Nat.succ).subst (single (var f)) = θ := inst_shift θ _
  simpa only [subst, co.subst, ct.subst, undo, single] using run.subst (single (var f))

theorem isStorageOperator_iff_closed {d : Nat → Term} (hd : ∀ n, (d n).Closed) (O : Term) :
    IsStorageOperator d O ↔
      O.Closed ∧ ∀ n, ∃ τ : Term, τ.Closed ∧ Conv τ (d n) ∧
        ∀ θ : Term, θ.Closed → Conv θ (d n) → ∀ f, HeadRed (O ⬝ θ ⬝ var f) (var f ⬝ τ) := by
  constructor
  · rintro ⟨co, h⟩
    refine ⟨co, fun n => ?_⟩
    obtain ⟨τ, ct, e, run⟩ := h n
    exact ⟨τ, ct, e, fun θ c eq f => run θ eq f (c f)⟩
  · rintro ⟨co, h⟩
    refine ⟨co, fun n => ?_⟩
    obtain ⟨τ, ct, e, run⟩ := h n
    exact ⟨τ, ct, e, fun _ eq f _ => storage_run_of_closed co (hd n) ct run eq f⟩

end Tronci
