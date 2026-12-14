import Submission.Queries

/-! A storage operator with closed representatives cannot distinguish two
terms having a common η-reduct. We don't assume that the operator respects
η or that its output is in normal form. Tag each η-redex just inside its
binder. A head computation must either discard the tag, or supply an
argument to every surviving expansion. -/
namespace Tronci.Queries
open Term Relation

def eta (t : Term) : Term := lam (t.rename Nat.succ ⬝ var 0)

theorem eta_inst (s u : Term) : (s.rename Nat.succ ⬝ var 0).inst u = s ⬝ u :=
  congrArg (· ⬝ u) (inst_shift s u)

theorem sh_ren (t : Term) (ρ : Nat → Nat) :
    (t.rename Nat.succ).rename (upRen ρ) = (t.rename ρ).rename Nat.succ := by
  rw [rename_rename, rename_rename]; rfl

theorem sh_sub (t : Term) (σ : Nat → Term) :
    (t.rename Nat.succ).subst (up σ) = (t.subst σ).rename Nat.succ := by
  rw [subst_rename, rename_subst]; rfl

theorem eta_ren (t : Term) (ρ : Nat → Nat) : (eta t).rename ρ = eta (t.rename ρ) := by
  simp only [eta, rename, sh_ren]; rfl

theorem tag_ren (t : Term) (i : Nat) (ρ : Nat → Nat) :
    (tag t i).rename ρ = tag (t.rename ρ) (ρ i) := by
  simp only [tag, rename, sh_ren]

/-- Delete marked η-expansions, keeping the rest of the syntax exactly.
The `hide` clause accounts for the intermediate step after consuming one
argument of an expansion. -/
inductive Shadow : Nat → Term → Term → Prop
  | var (i x : Nat) : Shadow i (.var x) (.var x)
  | app {i s t u v} : Shadow i s t → Shadow i u v → Shadow i (s ⬝ u) (t ⬝ v)
  | lam {i s t} : Shadow (i+1) s t → Shadow i (.lam s) (.lam t)
  | hide {i s t} : Shadow i s t → Shadow i (tag s i) t
  | exp {i s t} : Shadow i s t → Shadow i (eta (tag s i)) t

namespace Shadow
variable {i j : Nat} {s t u v : Term}

theorem same (i : Nat) (s : Term) : Shadow i s s := by
  induction s generalizing i with
  | var => exact .var _ _
  | app _ _ ih ik => exact .app (ih _) (ik _)
  | lam _ ih => exact .lam (ih _)

theorem eq (h : Shadow i s t) (clean : s.Fresh i) : s = t := by
  induction h with
  | var => rfl
  | app _ _ ih ik => exact congrArg₂ Term.app (ih clean.1) (ik clean.2)
  | lam _ ih => exact congrArg Term.lam (ih clean)
  | hide => exact (clean.2 rfl).elim
  | exp => exact (clean.1.2 rfl).elim

theorem ren (h : Shadow i s t) (ρ : Nat → Nat) :
    Shadow (ρ i) (s.rename ρ) (t.rename ρ) := by
  induction h generalizing ρ with
  | var => exact .var _ _
  | lam _ ih => exact .lam (ih (upRen ρ))
  | app _ _ ih ik => exact .app (ih _) (ik _)
  | hide _ ih =>
    simp only [tag, rename, sh_ren]
    exact .hide (ih _)
  | exp _ ih =>
    rw [eta_ren, tag_ren]
    exact .exp (ih ρ)

theorem subst (h : Shadow i s t) {σ ξ : Nat → Term}
    (m : σ i = Term.var j) (e : ∀ k, Shadow j (σ k) (ξ k)) :
    Shadow j (s.subst σ) (t.subst ξ) := by
  induction h generalizing j σ ξ with
  | var => exact e _
  | app _ _ ih ik => exact .app (ih m e) (ik m e)
  | lam _ ih =>
    apply Shadow.lam
    apply ih (σ := up σ) (ξ := up ξ)
    · rw [up, m]; rfl
    · rintro (_|k)
      · exact .var _ _
      · exact (e k).ren Nat.succ
  | hide _ ih =>
    simp only [tag, Term.subst, sh_sub, m]
    exact .hide (ih m e)
  | exp _ ih =>
    simp only [eta, Term.subst, sh_sub]
    simp only [tag, Term.subst, sh_sub, m]
    exact .exp (ih m e)

theorem inst (h : Shadow (i+1) s t) (k : Shadow i u v) :
    Shadow i (s.inst u) (t.inst v) := by
  apply h.subst (σ := single u) (ξ := single v) rfl
  rintro (_|n)
  · exact k
  · exact .var _ _

theorem step (h : Shadow i s t) (a : SpineStep s u) :
    ∃ v, ReflGen SpineStep t v ∧ Shadow i u v := by
  induction h generalizing u with
  | var | lam | exp => cases a
  | @hide i x y h =>
    have e := a.deterministic (.root _ _)
    rw [inst_shift] at e
    exact ⟨y,.refl,e.symm ▸ h⟩
  | @app i x y p q hx hp ih _ =>
    cases a with
    | root =>
      cases hx with
      | lam h => exact ⟨_, .single (.root _ _), h.inst hp⟩
      | exp h => rw [eta_inst]; exact ⟨_, .refl, .app (.hide h) hp⟩
    | app _ a =>
      obtain ⟨v,k,hv⟩ := ih a
      refine ⟨v ⬝ q,?_,.app hv hp⟩
      cases k with
      | refl => exact .refl
      | single k => exact .single (.app _ k)

/-- No occurrence of the tag can survive in a closed answer. -/
theorem run (h : Shadow i s t) {f : Nat} (hc : u.Closed)
    (a : HeadRed s (Term.var f ⬝ u)) : HeadRed t (Term.var f ⬝ u) := by
  induction a using ReflTransGen.head_induction_on generalizing t with
  | refl =>
    cases h with
    | app x y => cases x; rw [← y.eq (hc i)]; exact .refl
  | head e k ih =>
    cases e with
    | lam => exact (no_lam k).elim
    | spine e =>
      obtain ⟨v,p,hv⟩ := h.step e
      cases p with
      | refl => exact ih hv
      | single p => exact p.headRed.trans (ih hv)

end Shadow

/-- Ordinary contextual η-contraction (one step). -/
inductive Eta : Term → Term → Prop
  | root (s : Term) : Eta (eta s) s
  | left {s t} (v) : Eta s t → Eta (s ⬝ v) (t ⬝ v)
  | right (s) {u v} : Eta u v → Eta (s ⬝ u) (s ⬝ v)
  | lam {s t} : Eta s t → Eta (.lam s) (.lam t)

/-- A presentation with inert tags at arbitrary locations. -/
inductive Decor : Term → Term → Prop
  | var (i) : Decor (.var i) (.var i)
  | app {s t u v} : Decor s t → Decor u v → Decor (s ⬝ u) (t ⬝ v)
  | lam {s t} : Decor s t → Decor (.lam s) (.lam t)
  | mark {s t} (i) : Decor s t → Decor s (tag t i)

namespace Decor
variable {s t u : Term}

theorem same (s : Term) : Decor s s := by
  induction s with
  | var => exact .var _
  | app _ _ ih ik => exact .app ih ik
  | lam _ ih => exact .lam ih

theorem conv (h : Decor s t) : Conv t s := by
  induction h with
  | var => exact Conv.refl _
  | lam _ ih => exact ih.map _ Beta.lam
  | mark _ _ ih => exact (tag_conv _ _).trans ih
  | app _ _ ih ik =>
    exact (ih.map (· ⬝ _) (Beta.appL _)).trans (ik.map (Term.app _) (Beta.appR _))

theorem ren (h : Decor s t) (ρ : Nat → Nat) : Decor (s.rename ρ) (t.rename ρ) := by
  induction h generalizing ρ with
  | var => exact .var _
  | lam _ ih => exact .lam (ih _)
  | app _ _ ih ik => exact .app (ih _) (ik _)
  | mark _ _ ih => simp only [tag, rename, sh_ren]; exact .mark _ (ih _)

theorem expand (h : Decor s t) (i : Nat) : Decor (eta s) (eta (tag t i)) :=
  .lam (.app ((h.mark i).ren Nat.succ) (.var 0))

/-- Lift decorations backwards over an η-step, marking precisely the
additional expansion with the chosen fresh marker. -/
theorem lift (h : Decor s t) (e : Eta u s) (i : Nat) :
    ∃ v, Decor u v ∧ Shadow i v t := by
  induction h generalizing u i with
  | var =>
    cases e
    exact ⟨_, (.var _ : Decor _ _).expand i, .exp (.same _ _)⟩
  | lam h ih =>
    cases e with
    | root => exact ⟨_, (Decor.lam h).expand i, .exp (.same _ _)⟩
    | lam e =>
      obtain ⟨_,a,b⟩ := ih e (i+1)
      exact ⟨_, .lam a, .lam b⟩
  | app h k ih ik =>
    cases e with
    | root => exact ⟨_, (h.app k).expand i, .exp (.same _ _)⟩
    | left _ e =>
      obtain ⟨_,a,b⟩ := ih e i
      exact ⟨_, .app a k, .app b (.same _ _)⟩
    | right _ e =>
      obtain ⟨_,a,b⟩ := ik e i
      exact ⟨_, .app h a, .app (.same _ _) b⟩
  | mark j h ih =>
    obtain ⟨v,a,b⟩ := ih e i
    exact ⟨tag v j, .mark _ a, .app (.lam (b.ren Nat.succ)) (.var _ _)⟩
end Decor

theorem eta_output {d : Nat → Term} {O : Term} (h : IsStorageOperator d O)
    (n : Nat) : ∃ τ, Conv τ (d n) ∧
      ∀ t, ReflTransGen Eta (d n) t → HeadRed (O ⬝ t ⬝ var 0) (var 0 ⬝ τ) := by
  obtain ⟨τ,hc,cv,r⟩ := ((isStorageOperator_iff _ _).mp h).2 n
  refine ⟨τ,cv,fun t e => ?_⟩
  suffices ∀ v, Decor t v → HeadRed (O ⬝ v ⬝ var 0) (var 0 ⬝ τ) from this t (.same t)
  induction e with
  | refl => exact fun v h => r v h.conv _
  | tail _ e ih =>
    intro v hv
    obtain ⟨w,hw,s⟩ := hv.lift e 1
    exact (Shadow.app (.app (.same 1 O) s) (.var 1 0)).run hc (ih w hw)

theorem eta_separated {d : Nat → Term} (hd : IsNumeralSystem d) (hs : HasStorageOperator d)
    {n m : Nat} {t : Term} (hn : ReflTransGen Eta (d n) t) (hm : ReflTransGen Eta (d m) t) :
    n = m := by
  obtain ⟨_,h⟩ := hs
  obtain ⟨_,a,r⟩ := eta_output h n
  obtain ⟨_,b,s⟩ := eta_output h m
  rw [(r t hn).output_unique (s t hm)] at a
  exact (hd.conv_iff _ _).mp (a.symm.trans b)

end Tronci.Queries
