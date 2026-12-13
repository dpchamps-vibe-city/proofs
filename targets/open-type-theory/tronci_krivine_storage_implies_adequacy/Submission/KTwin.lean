import Submission.KMask
import Submission.Bounded

/-! Two presentations differ at the left child of *every* remaining tag.
The argument on the right of the tag is always a free marker. -/
namespace Tronci.Machine.KRead
open Term Queries Quote Window

def alt (x : Term) (i : Nat) := I ⬝ lam (x.rename Nat.succ) ⬝ var i

inductive Twin : Nat → Term → Term → Prop
  | var {n i} : i ≤ n → Twin n (.var i) (.var i)
  | tag {n x y} : Twin n x y → Twin n (Queries.tag x (n+1)) (alt y (n+1))
  | app {n x y s t} : Twin n x y → Twin n s t → Twin n (x ⬝ s) (y ⬝ t)
  | lam {n x y} : Twin (n+1) x y → Twin n (.lam x) (.lam y)

namespace Twin
variable {n m : Nat} {x y a b : Term}

theorem same (c : small n x) : Twin n x x := by
  induction x generalizing n with
  | var i =>
    apply Twin.var
    apply Classical.byContradiction
    intro e
    exact c (i-n) (by omega)
  | lam _ ih => exact .lam (ih fun i => c i)
  | app _ _ ih ik => exact .app (ih fun i => (c i).1) (ik fun i => (c i).2)

theorem ren (h : Twin n x y) (ρ : Nat → Nat) (k : ρ (n+1) = m+1)
    (l : ∀ i, i ≤ n → ρ i ≤ m) : Twin m (x.rename ρ) (y.rename ρ) := by
  induction h generalizing ρ m with
  | var e => exact .var (l _ e)
  | tag _ ih =>
    simp only [tag_ren,alt,rename,ic.rename,sh_ren,k]
    exact .tag (ih ρ k l)
  | app _ _ ih ik => exact .app (ih _ k l) (ik _ k l)
  | lam _ ih =>
    apply Twin.lam (ih (upRen ρ) (by rw [upRen,k]) ?_)
    rintro (_|i) hi
    · exact Nat.zero_le _
    · exact Nat.succ_le_succ (l _ (by omega))

theorem sub (h : Twin n x y) {σ ξ : Nat → Term} (k : σ (n+1) = Term.var (m+1))
    (d : ξ (n+1) = Term.var (m+1)) (l : ∀ i, i ≤ n → Twin m (σ i) (ξ i)) :
    Twin m (x.subst σ) (y.subst ξ) := by
  induction h generalizing σ ξ m with
  | var e => exact l _ e
  | tag _ ih =>
    rw [tag_sub _ k]
    simp only [alt,Term.subst,ic.subst,sh_sub,d]
    exact .tag (ih k d l)
  | app _ _ ih ik => exact .app (ih k d l) (ik k d l)
  | lam _ ih =>
    apply Twin.lam
    apply ih (σ := up σ) (ξ := up ξ) (by rw [up,k]; rfl) (by rw [up,d]; rfl)
    rintro (_|i) hi
    · exact .var (Nat.zero_le _)
    · exact (l _ (by omega)).ren Nat.succ rfl (fun _ => Nat.succ_le_succ)

theorem inst (h : Twin (n+1) x y) (r : Twin n a b) : Twin n (x.inst a) (y.inst b) := by
  apply h.sub (σ := single a) (ξ := single b) rfl rfl
  rintro (_|i) hi
  · exact r
  · exact .var (by omega)

theorem alt_steps (x : Term) (i : Nat) : Steps (alt x i) x := by
  have e := SpineStep.root (x.rename Nat.succ) (Term.var i)
  rw [inst_shift] at e
  exact .head (.app _ (.root _ _)) (.single e)

theorem step (h : Twin n x y) (s : SpineStep x a) : ∃ b, Steps y b ∧ Twin n a b := by
  induction h generalizing a with
  | var | lam => cases s
  | tag h _ => rw [Sim.untag s]; exact ⟨_,alt_steps _ _,h⟩
  | app l r ih _ =>
    cases s with
    | root => cases l with | lam h => exact ⟨_,.single (.root _ _),h.inst r⟩
    | app _ s =>
      obtain ⟨_,e,h⟩ := ih s
      exact ⟨_,liftL e _,.app h r⟩

theorem steps (h : Twin n x y) (s : Steps x a) : ∃ b, Steps y b ∧ Twin n a b := by
  induction s with
  | refl => exact ⟨_,.refl,h⟩
  | tail _ e ih =>
    obtain ⟨_,k,r⟩ := ih
    obtain ⟨_,v,t⟩ := r.step e
    exact ⟨_,k.trans v,t⟩

theorem conv (h : Twin n x y) : Conv x y := by
  induction h with
  | var => exact .refl _
  | lam _ ih => exact ih.map Term.lam Beta.lam
  | app _ _ ih ik => exact both ih ik
  | tag _ ih => exact (tag_conv _ _).trans (ih.trans (toHead (alt_steps _ _)).conv.symm)

theorem painted (t : Term) (σ : Nat → Term) (h : ∀ i, Twin n (σ i) (σ i)) :
    ∃ y, Twin n (paint (n+1) σ t) y := by
  induction t generalizing n σ with
  | var => exact ⟨_,.tag (h _)⟩
  | app _ _ ih ik =>
    obtain ⟨_,l⟩ := ih _ h
    obtain ⟨_,r⟩ := ik _ h
    exact ⟨_,.tag (.app l r)⟩
  | lam _ ih =>
    obtain ⟨_,k⟩ := ih (n := n+1) (up σ) (by
      rintro (_|i)
      · exact .var (Nat.zero_le _)
      · exact (h i).ren Nat.succ rfl (fun _ => Nat.succ_le_succ))
    exact ⟨_,.tag (.lam k)⟩

theorem strip (h : Twin n x y) : ∃ z, Strip n x z := by
  induction h with
  | var l =>
    rcases Nat.lt_or_eq_of_le l with k|rfl
    · exact ⟨_,.var k⟩
    · exact ⟨_,.halt⟩
  | tag => exact ⟨_,.box⟩
  | lam _ ih => obtain ⟨_,g⟩ := ih; exact ⟨_,.lam g⟩
  | app _ _ ih ik => obtain ⟨_,g⟩ := ih; obtain ⟨_,k⟩ := ik; exact ⟨_,.app g k⟩

/-- Regardless of where a template puts its holes, the projected payload
is a mask of that template. At a tag even the application itself may be
in the template, but then both children must be free variables. -/
theorem mask (τ : Term) (σ ξ : Nat → Term)
    (h : Twin n (τ.subst (ups σ n)) (τ.subst (ups ξ n))) :
    ∃ z, Strip n (τ.subst (ups σ n)) z ∧ Mask n τ z := by
  induction τ generalizing n with
  | var i =>
    by_cases k : i < n
    · rw [Term.subst,bound _ _ _ k]; exact ⟨_,.var k,.var⟩
    · obtain ⟨_,g⟩ := h.strip; exact ⟨_,g,.free (by omega)⟩
  | lam _ ih =>
    rw [Term.subst,Term.subst] at h
    cases h with | lam g =>
      obtain ⟨_,r,k⟩ := ih g
      exact ⟨_,.lam r,.lam k⟩
  | app a b ih ik =>
    simp only [Term.subst] at h ⊢
    generalize e : a.subst (ups σ n) ⬝ b.subst (ups σ n) = x at h
    generalize f : a.subst (ups ξ n) ⬝ b.subst (ups ξ n) = y at h
    cases h with
    | var | lam => contradiction
    | app l r =>
      obtain ⟨p,q⟩ := Term.app.inj e
      obtain ⟨s,t⟩ := Term.app.inj f
      rw [← p,← s] at l
      rw [← q,← t] at r
      obtain ⟨_,g,u⟩ := ih l
      obtain ⟨_,k,v⟩ := ik r
      rw [← e]
      exact ⟨_,.app g k,.app u v⟩
    | tag _ =>
      refine ⟨_,.box,?_⟩
      obtain ⟨p,q⟩ := Term.app.inj e
      have s := (Term.app.inj f).1
      cases a with
      | app => contradiction
      | lam => contradiction
      | var i =>
        have l : n ≤ i := by
          apply Nat.le_of_not_lt
          intro hi
          rw [Term.subst,bound _ _ _ hi] at p; contradiction
        cases b with
        | app | lam => contradiction
        | var j =>
          apply Mask.pair l
          apply Nat.le_of_not_lt
          intro hj
          rw [Term.subst,bound _ _ _ hj] at q
          have := Term.var.inj q; omega
end Twin

/-- Use two of the presentations allowed by the specification. The fresh
observer has already been specialized to 0 by the continuation lemma. -/
theorem project {O t τ : Term} (co : O.Closed) (ct : t.Closed) (nt : t.Normal)
    (conv : Conv τ t) (run : ∀ θ, Conv θ t → ∃ σ, HeadRed (O ⬝ θ ⬝ var 0) (var 0 ⬝ τ.subst σ)) :
    ∃ x u, HeadRed (initial O t) (var 0 ⬝ x) ∧ Strip 0 x u ∧ Conv u t := by
  let e := syn (fun _ => endSlot)
  have cp : Conv (paint 1 e t) t := by simpa only [ct.subst] using paint_conv t 1 e
  obtain ⟨y,h⟩ := Twin.painted (n := 0) t e (fun _ => .var (Nat.le_refl _))
  obtain ⟨σ,k⟩ := run _ cp
  obtain ⟨ξ,d⟩ := run y (h.conv.symm.trans cp)
  have start : Twin 0 (initial O t) (O ⬝ y ⬝ var 0) :=
    .app (.app (.same co) h) (.var (Nat.le_refl _))
  obtain ⟨_,a,b⟩ := start.steps (steps_of_head k)
  cases b with | app l r =>
    cases l with | var =>
      have eq := (toHead a).output_unique d
      rw [eq] at r
      obtain ⟨z,g,m⟩ := Twin.mask (n := 0) τ σ ξ r
      exact ⟨_,z,k,g,m.preserves conv ct nt⟩
end Tronci.Machine.KRead
