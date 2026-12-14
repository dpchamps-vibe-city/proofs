import Support.Tronci

/-! Weak-head factorization for β-reduction, including open terms. A standard
reduction to a given tree first exposes its root constructor, then reduces
the subtrees independently. -/
namespace Tronci.Queries
open Term Relation

abbrev Steps := ReflTransGen SpineStep

theorem liftL {a b : Term} (e : Steps a b) (v : Term) : Steps (a ⬝ v) (b ⬝ v) :=
  ReflTransGen.lift (p := SpineStep) (· ⬝ v) (fun _ _ => SpineStep.app _) _ _ e

theorem liftσ {a b : Term} (e : Steps a b) (σ : Nat → Term) :
    Steps (a.subst σ) (b.subst σ) :=
  ReflTransGen.lift (p := SpineStep) (Term.subst σ) (fun _ _ h => h.subst σ) _ _ e

theorem toHead {a b : Term} (e : Steps a b) : HeadRed a b :=
  ReflTransGen.mono (fun _ _ h => HeadStep.spine h) _ _ e

theorem rn_step {u v : Term} (h : SpineStep u v) (ρ : Nat → Nat) :
    SpineStep (u.rename ρ) (v.rename ρ) := by
  induction h with
  | root => rw [rename_inst]; exact .root _ _
  | app _ _ ih => exact .app _ ih

theorem liftR {a b : Term} (e : Steps a b) (ρ : Nat → Nat) :
    Steps (a.rename ρ) (b.rename ρ) :=
  ReflTransGen.lift (p := SpineStep) (Term.rename ρ) (fun _ _ h => rn_step h ρ) _ _ e

inductive StdRed : Term → Term → Prop
  | var {t i} : Steps t (.var i) → StdRed t (.var i)
  | lam {t s u} : Steps t (.lam s) → StdRed s u → StdRed t (.lam u)
  | app {t a b u v} : Steps t (a ⬝ b) → StdRed a u → StdRed b v → StdRed t (u ⬝ v)

namespace StdRed
variable {s t u v : Term}

theorem refl (t : Term) : StdRed t t := by
  induction t with
  | var => exact .var .refl
  | lam _ ih => exact .lam .refl ih
  | app _ _ ih ik => exact .app .refl ih ik

theorem pre (e : Steps s t) (h : StdRed t u) : StdRed s u := by
  cases h with
  | var a => exact .var (e.trans a)
  | lam a b => exact .lam (e.trans a) b
  | app a b c => exact .app (e.trans a) b c

theorem ren (h : StdRed s t) (ρ : Nat → Nat) : StdRed (s.rename ρ) (t.rename ρ) := by
  induction h generalizing ρ with
  | var a => exact .var (liftR a ρ)
  | lam a _ ih => exact .lam (liftR a ρ) (ih _)
  | app a _ _ ih ik => exact .app (liftR a ρ) (ih _) (ik _)

theorem sub (h : StdRed s t) {σ ξ : Nat → Term} (e : ∀ i, StdRed (σ i) (ξ i)) :
    StdRed (s.subst σ) (t.subst ξ) := by
  induction h generalizing σ ξ with
  | var a => exact pre (liftσ a σ) (e _)
  | app a _ _ ih ik => exact .app (liftσ a σ) (ih e) (ik e)
  | lam a _ ih =>
    apply StdRed.lam (liftσ a σ)
    apply ih (σ := up σ) (ξ := up ξ)
    rintro (_|i)
    · exact .var .refl
    · exact (e i).ren Nat.succ

theorem inst (h : StdRed s t) (k : StdRed u v) : StdRed (s.inst u) (t.inst v) := by
  apply h.sub (σ := single u) (ξ := single v)
  rintro (_|i)
  · exact k
  · exact .var .refl

theorem tail (h : StdRed s t) (a : Beta t u) : StdRed s u := by
  induction a generalizing s with
  | root =>
    cases h with
    | app e l r =>
      cases l with
      | lam k m => exact pre ((e.trans (liftL k _)).tail (.root _ _)) (m.inst r)
  | lam _ ih => cases h with | lam e k => exact .lam e (ih k)
  | appL _ _ ih => cases h with | app e k m => exact .app e (ih k) m
  | appR _ _ ih => cases h with | app e k m => exact .app e k (ih m)

theorem of_conv (e : Conv s t) (h : t.Normal) : StdRed s t := by
  obtain ⟨u,a,b⟩ := e.join
  have eq := (reflTransGen_iff_eq h).mp b
  subst u
  clear e h b
  induction a with
  | refl => exact refl _
  | tail _ k ih => exact ih.tail k

theorem conv (h : StdRed s t) : Conv s t := by
  induction h with
  | var e => exact (toHead e).conv
  | lam e _ ih => exact (toHead e).conv.trans (ih.map Term.lam Beta.lam)
  | app e _ _ ih ik =>
    exact (toHead e).conv.trans
      ((ih.map (· ⬝ _) (Beta.appL _)).trans (ik.map (Term.app _) (Beta.appR _)))

theorem to_var {i : Nat} (h : Conv s (Term.var i)) : Steps s (Term.var i) := by
  cases of_conv h (by intro u a; cases a) with | var e => exact e
end StdRed
end Tronci.Queries
