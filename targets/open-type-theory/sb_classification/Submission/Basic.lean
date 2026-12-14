import Support.Tronci

/-! Substitution, closed instances and the boolean selectors. -/
namespace Tronci.Machine
open Term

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

theorem cv_sub {x y : Term} (h : Conv x y) (σ : Nat → Term) : Conv (x.subst σ) (y.subst σ) := by
  apply h.map
  intro u v a
  induction a generalizing σ with
  | root => rw [subst_inst]; exact .root _ _
  | lam _ ih => exact .lam (ih _)
  | appL _ _ ih => exact .appL _ (ih _)
  | appR _ _ ih => exact .appR _ (ih _)

theorem fresh_shift (t : Term) {i : Nat} (h : t.Fresh i) :
    (t.rename Nat.succ).Fresh (i+1) := by
  suffices ∀ {j : Nat} {ρ : Nat → Nat}, (∀ x, ρ x = j → x = i) → (t.rename ρ).Fresh j from
    this (fun _ => Nat.succ.inj)
  induction t generalizing i with
  | var k => exact fun e v => h (e _ v)
  | app u v ih ik => exact fun e => ⟨ih h.1 e,ik h.2 e⟩
  | lam t ih =>
    intro j ρ e
    apply ih (i := i+1) h (ρ := upRen ρ)
    rintro (_|x) eq
    · contradiction
    · exact congrArg Nat.succ (e x (Nat.succ.inj eq))

theorem fresh_sub (t : Term) {σ : Nat → Term} {i : Nat} (h : ∀ k, (σ k).Fresh i) :
    (t.subst σ).Fresh i := by
  induction t generalizing σ i with
  | var => exact h _
  | app _ _ ih ik => exact ⟨ih h, ik h⟩
  | lam _ ih =>
    apply ih (σ := up σ) (i := i+1)
    rintro (_|k)
    · exact Nat.zero_ne_add_one _
    · exact fresh_shift _ (h k)

theorem l {a b : Term} (h : Conv a b) (c : Term) : Conv (a ⬝ c) (b ⬝ c) :=
  h.map (· ⬝ c) (Beta.appL _)

theorem r (a : Term) {b c : Term} (h : Conv b c) : Conv (a ⬝ b) (a ⬝ c) :=
  h.map (Term.app _) (Beta.appR _)

theorem yes (x y : Term) : Conv (T ⬝ x ⬝ y) x := by
  have h := (l (Beta.root (lam (var 1)) x).conv y).trans
    (Beta.root (x.rename Nat.succ) y).conv
  rwa [inst_shift] at h

theorem no (x y : Term) : Conv (F ⬝ x ⬝ y) y :=
  (l (Beta.root (lam (var 0)) x).conv y).trans (Beta.root (var 0) y).conv

def I : Term := lam (var 0)

theorem ic : I.Closed := fun i => Nat.zero_ne_add_one i
theorem tc : T.Closed := by simp [T, Closed, Fresh]
theorem fc : F.Closed := by simp [F, Closed, Fresh]
theorem ident (x) : Conv (I ⬝ x) x := (Beta.root (var 0) x).conv

theorem both {x y s t : Term} (e : Conv x y) (f : Conv s t) : Conv (x ⬝ s) (y ⬝ t) :=
  (l e _).trans (r _ f)

end Tronci.Machine
