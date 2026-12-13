import Submission.Standard

/-! Paint the input with a free tag at every syntax node. The simulation
relates its spine reduction to that of an arbitrary β-presentation. -/
namespace Tronci.Queries
open Term Relation

def tag (t : Term) (i : Nat) := lam (t.rename Nat.succ) ⬝ var i

theorem tag_conv (t : Term) (i : Nat) : Conv (tag t i) t := by
  unfold tag
  have h := (Beta.root (t.rename Nat.succ) (var i)).conv
  rwa [inst_shift] at h

theorem sh_ren (t : Term) (ρ : Nat → Nat) :
    (t.rename Nat.succ).rename (upRen ρ) = (t.rename ρ).rename Nat.succ := by
  rw [rename_rename, rename_rename]; rfl

theorem sh_sub (t : Term) (σ : Nat → Term) :
    (t.rename Nat.succ).subst (up σ) = (t.subst σ).rename Nat.succ := by
  rw [subst_rename, rename_subst]; rfl

theorem tag_ren (t : Term) (i : Nat) (ρ : Nat → Nat) :
    (tag t i).rename ρ = tag (t.rename ρ) (ρ i) := by
  simp only [tag, rename, sh_ren]

def paint (i : Nat) (σ : Nat → Term) : Term → Term
  | var k => tag (σ k) i
  | lam t => tag (lam (paint (i+1) (up σ) t)) i
  | app t u => tag (paint i σ t ⬝ paint i σ u) i

theorem paint_tag (t : Term) (i : Nat) (σ : Nat → Term) : ∃ a, paint i σ t = tag a i := by
  cases t <;> exact ⟨_,rfl⟩

theorem paint_conv (t : Term) (i : Nat) (σ : Nat → Term) : Conv (paint i σ t) (t.subst σ) := by
  induction t generalizing i σ with
  | var => exact tag_conv _ _
  | lam _ ih => exact (tag_conv _ _).trans ((ih (i+1) (up σ)).map Term.lam Beta.lam)
  | app _ _ ih ik =>
    exact (tag_conv _ _).trans (((ih i σ).map (· ⬝ _) (Beta.appL _)).trans
      ((ik i σ).map (Term.app _) (Beta.appR _)))

theorem tag_sub (t : Term) {i j : Nat} {σ : Nat → Term} (e : σ i = var j) :
    (tag t i).subst σ = tag (t.subst σ) j := by
  simp only [tag, Term.subst, sh_sub, e]

theorem paint_ren (t : Term) (i : Nat) (σ : Nat → Term) (ρ : Nat → Nat) :
    (paint i σ t).rename ρ = paint (ρ i) (fun k => (σ k).rename ρ) t := by
  induction t generalizing i σ ρ with
  | var => exact tag_ren _ _ _
  | app _ _ ih ik => rw [paint, tag_ren, rename, ih, ik, paint]
  | lam _ ih =>
    rw [paint, tag_ren, rename, ih, paint]
    have a : (fun k => (up σ k).rename (upRen ρ)) = up (fun k => (σ k).rename ρ) := by
      funext k
      cases k with
      | zero => rfl
      | succ k => exact sh_ren _ _
    rw [a]; rfl

theorem paint_sub (t : Term) {i j : Nat} (σ : Nat → Term) {ξ : Nat → Term} (m : ξ i = var j) :
    (paint i σ t).subst ξ = paint j (fun k => (σ k).subst ξ) t := by
  induction t generalizing i j σ ξ with
  | var => exact tag_sub _ m
  | app _ _ ih ik => rw [paint, tag_sub _ m, Term.subst, ih _ m, ik _ m, paint]
  | lam _ ih =>
    have e : up ξ (i+1) = var (j+1) := by rw [up,m]; rfl
    rw [paint, tag_sub _ m, Term.subst, ih _ e, paint]
    have a : (fun k => (up σ k).subst (up ξ)) = up (fun k => (σ k).subst ξ) := by
      funext k
      cases k with
      | zero => rfl
      | succ k => exact sh_sub _ _
    rw [a]

/-- A box pairs an unevaluated painted subtree with any expansion of its
unpainted version. Its free variables stand for pairs of related closures.
When the tag is consumed we can expose the corresponding constructor on
the right by weak-head steps (`StdRed`), without normalizing arguments. -/
inductive Sim : Nat → Term → Term → Prop
  | var (i k) : Sim i (.var k) (.var k)
  | app {i s t u v} : Sim i s t → Sim i u v → Sim i (s ⬝ u) (t ⬝ v)
  | lam {i s t} : Sim (i+1) s t → Sim i (.lam s) (.lam t)
  | box {i s t} {σ ξ : Nat → Term} : StdRed s t → (∀ k, Sim i (σ k) (ξ k)) →
      Sim i (paint i σ t) (s.subst ξ)

namespace Sim
variable {i j : Nat} {s t u v : Term}

theorem same (i : Nat) (s : Term) : Sim i s s := by
  induction s generalizing i with
  | var => exact .var _ _
  | lam _ ih => exact .lam (ih _)
  | app _ _ ih ik => exact .app (ih _) (ik _)

theorem ren (h : Sim i s t) (ρ : Nat → Nat) : Sim (ρ i) (s.rename ρ) (t.rename ρ) := by
  induction h generalizing ρ with
  | var => exact .var _ _
  | lam _ ih => exact .lam (ih (upRen ρ))
  | app _ _ ih ik => exact .app (ih _) (ik _)
  | box a _ ih =>
    rw [paint_ren, rename_subst]
    exact .box a (fun k => ih k ρ)

theorem up_env {σ ξ : Nat → Term} (e : ∀ k, Sim i (σ k) (ξ k)) :
    ∀ k, Sim (i+1) (up σ k) (up ξ k)
  | 0 => .var _ _
  | k+1 => (e k).ren Nat.succ

theorem sub (h : Sim i s t) {σ ξ : Nat → Term}
    (m : σ i = Term.var j) (e : ∀ k, Sim j (σ k) (ξ k)) :
    Sim j (s.subst σ) (t.subst ξ) := by
  induction h generalizing j σ ξ with
  | var => exact e _
  | app _ _ ih ik => exact .app (ih m e) (ik m e)
  | lam _ ih => exact .lam (ih (by rw [up,m]; rfl) (up_env e))
  | box a _ ih =>
    rw [paint_sub _ _ m, subst_subst]
    exact .box a (fun k => ih k m e)

theorem inst (h : Sim (i+1) s t) (k : Sim i u v) : Sim i (s.inst u) (t.inst v) := by
  apply h.sub (σ := single u) (ξ := single v) rfl
  rintro (_|n)
  · exact k
  · exact .var _ _

theorem lam_inv (h : Sim i (Term.lam s) t) : ∃ b, t = Term.lam b ∧ Sim (i+1) s b := by
  generalize eq : Term.lam s = x at h
  cases h with
  | var | app => contradiction
  | lam k => cases eq; exact ⟨_,rfl,k⟩
  | @box i s t σ ξ a b =>
    obtain ⟨_,e⟩ := paint_tag t i σ
    rw [e] at eq
    contradiction

theorem untag {s u : Term} (a : SpineStep (tag s i) u) : u = s := by
  have e := a.deterministic (.root _ _)
  rwa [inst_shift] at e

theorem step (h : Sim i s t) (a : SpineStep s u) : ∃ v, Steps t v ∧ Sim i u v := by
  induction h generalizing u with
  | var | lam => cases a
  | @app i x y p q hx hp ih _ =>
    cases a with
    | root =>
      obtain ⟨b,rfl,h⟩ := hx.lam_inv
      exact ⟨_, .single (.root _ _), h.inst hp⟩
    | app _ a =>
      obtain ⟨v,k,hv⟩ := ih a
      exact ⟨_,liftL k q,.app hv hp⟩
  | @box i s t σ ξ d h _ =>
    cases d with
    | var b => rw [paint] at a; rw [untag a]; exact ⟨_,liftσ b ξ,h _⟩
    | lam b k =>
      rw [paint] at a; rw [untag a]
      exact ⟨_,liftσ b ξ,.lam (.box k (up_env h))⟩
    | app b l r =>
      rw [paint] at a; rw [untag a]
      exact ⟨_,liftσ b ξ,.app (.box l h) (.box r h)⟩

end Sim
end Tronci.Queries
