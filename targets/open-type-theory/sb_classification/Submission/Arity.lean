import Submission.Queries

/-! A storage obstruction which applies even to components under a common
context and to infinite subsequences. -/
namespace Tronci.Queries
open Term Relation

def arity : Term → Nat
  | lam t => arity t + 1
  | _ => 0

theorem arity_subst (t : Term) (σ : Nat → Term) : arity t ≤ arity (t.subst σ) := by
  induction t generalizing σ with
  | app | var => exact Nat.zero_le _
  | lam t ih => exact Nat.succ_le_succ (ih _)

theorem root_apps (t u : Term) (l : List Term) :
    HeadRed (apps (lam t) (u :: l)) (apps (t.inst u) l) := by
  exact SpineStep.headRed (spineStep_iff.mpr ⟨t,u,l,rfl,rfl⟩)

theorem arity_bound {t v : Term} {l : List Term} {i : Nat}
    (h : HeadRed (apps t l) (var i ⬝ v)) : arity t ≤ l.length := by
  induction l generalizing t with
  | nil => cases t with
    | lam => exact (no_lam h).elim
    | var | app => exact Nat.zero_le _
  | cons u l ih =>
    cases t with
    | var | app => exact Nat.zero_le _
    | lam t => exact Nat.succ_le_succ (Nat.le_trans (arity_subst t (single u))
        (ih (cancel (root_apps t u l) h)))

theorem Runs.bounded {t : Term} {p : Nat → Nat → Term} {τ : Nat → Term}
    (h : Runs t p τ) (diff : τ 0 ≠ τ 1) :
    ∃ i k, ∀ n u, Conv u (p n i) → arity u ≤ k := by
  obtain ⟨i,l,_,q⟩ := h.query diff
  refine ⟨i,l.length,fun n u hu => ?_⟩
  let σ := fun j => if j = i then u else p n j
  have hr := q n σ (fun j => by
    unfold σ
    split
    · subst j; exact hu
    · exact Conv.refl _)
  rw [apps_subst, Term.subst, fill, show σ i = u by simp [σ]] at hr
  simpa only [List.length_map] using arity_bound hr

theorem Conv_subst (t : Term) {σ ξ : Nat → Term}
    (e : ∀ i, Conv (σ i) (ξ i)) : Conv (t.subst σ) (t.subst ξ) := by
  induction t generalizing σ ξ with
  | var i => exact e i
  | app u v ih ik =>
    exact ((ih e).map (· ⬝ v.subst σ) (Beta.appL _)).trans
      ((ik e).map (Term.app _) (Beta.appR _))
  | lam u ih =>
    apply Conv.map _ lam Beta.lam
    apply ih
    rintro (_|i)
    · exact Conv.refl _
    · apply (e i).map (Term.rename Nat.succ)
      intro s t h
      suffices ∀ ρ, Beta (s.rename ρ) (t.rename ρ) from this _
      induction h with
      | root => intro ρ; rw [rename_inst]; exact Beta.root _ _
      | appL _ _ ih => exact fun ρ => Beta.appL _ (ih ρ)
      | appR _ _ ih => exact fun ρ => Beta.appR _ (ih ρ)
      | lam _ ih => exact fun ρ => Beta.lam (ih _)

/-- Start the computation at an arbitrary template. Slot zero of the
program is reserved for the final continuation; the template uses all slots. -/
theorem template {d : Nat → Term} (hd : IsNumeralSystem d) (hs : HasStorageOperator d)
    (t : Term) (p : Nat → Nat → Term) (idx : Nat → Nat) (diff : idx 0 ≠ idx 1)
    (e : ∀ n, Conv (t.subst (p n)) (d (idx n))) :
    ∃ O τ, O.Closed ∧ (∀ n, Conv (τ n) (d (idx n))) ∧ τ 0 ≠ τ 1 ∧
      Runs (O ⬝ t.rename Nat.succ ⬝ var 0) p τ := by
  obtain ⟨O,ho⟩ := hs
  obtain ⟨hc,hr⟩ := (isStorageOperator_iff _ _).mp ho
  obtain ⟨τ,hτ⟩ := Classical.axiomOfChoice hr
  refine ⟨O,fun n => τ (idx n),hc,fun n => (hτ _).2.1,?_,?_⟩
  · intro eq
    change τ (idx 0) = τ (idx 1) at eq
    have cv := (hτ (idx 0)).2.1.symm
    rw [eq] at cv
    exact diff ((hd.conv_iff _ _).mp (cv.trans (hτ _).2.1))
  · intro n σ hσ
    simp only [Term.subst, hc.subst, subst_rename, fill]
    exact (hτ _).2.2 _ ((Conv_subst t hσ).trans (e n)) _

/-- For every common skeleton of a nonconstant subfamily, some hole admits
an arity bound uniform in *both* the numeral and its presentation. -/
theorem uniform_bound {d : Nat → Term} (hd : IsNumeralSystem d) (hs : HasStorageOperator d)
    (t : Term) (p : Nat → Nat → Term) (idx : Nat → Nat) (diff : idx 0 ≠ idx 1)
    (e : ∀ n, Conv (t.subst (p n)) (d (idx n))) :
    ∃ i k, ∀ n u, Conv u (p n i) → arity u ≤ k := by
  obtain ⟨_,_,_,_,neq,h⟩ := template hd hs t p idx diff e
  exact h.bounded neq

theorem outer_bound {d : Nat → Term} (hd : IsNumeralSystem d) (hs : HasStorageOperator d) :
    ∃ k, ∀ n, arity (d n) ≤ k := by
  obtain ⟨i,k,h⟩ := uniform_bound hd hs (var 0) (fun n _ => d n) id
    (by decide) (fun _ => Conv.refl _)
  exact ⟨k,fun n => h n (d n) (Conv.refl _)⟩

def padding : Nat → Term
  | 0 => lam (var 0)
  | n+1 => lam (padding n)

theorem arity_padding (n : Nat) : arity (padding n) = n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg Nat.succ ih

theorem padding_closed (n : Nat) : (padding n).Closed := by
  induction n with
  | zero => exact fun i => Nat.zero_ne_add_one i
  | succ _ ih => exact fun i => ih (i+1)

/-- Both index conventions for the nonadequate example in Nour (1996)
are covered. Nothing is assumed about the zeroth term here. -/
theorem no_storage_nour {d : Nat → Term} (hd : IsNumeralSystem d) (offset : Nat)
    (h : ∀ n, d (n+1) = lam (var 0 ⬝ F ⬝ padding (n + offset))) :
    ¬HasStorageOperator d := by
  intro hs
  let t := lam (var 0 ⬝ F ⬝ var 1)
  obtain ⟨i,k,hk⟩ := uniform_bound hd hs t (fun n _ => padding (n + offset)) Nat.succ
    (by decide) (fun n => by
      rw [h]
      simp only [t, Term.subst, up, (padding_closed _).rename]
      exact Conv.refl _)
  have bad := hk k _ (Conv.refl _)
  rw [arity_padding] at bad
  omega

end Tronci.Queries
