import Submission.Runs

/-!
# An η-expansion and two β-presentations

At the position of an η-expansion `λx.u x` in the third term, put the redexes
`(λ_.u) T` and `(λ_.u) F` in the other two. A spine step using the expansion
consumes the marker redex in each of the other runs. An unused marker would
make their outputs syntactically distinct, which proper storage forbids.
-/
namespace Tronci.EtaStorage
open Term Queries

/-- The pointwise condition in `isStorageOperator_iff`, with the operator fixed. -/
def StoresAt (O t : Term) : Prop :=
  ∃ τ : Term, τ.Closed ∧ Conv τ t ∧
    ∀ θ, Conv θ t → ∀ K : Term, HeadRed (O ⬝ θ ⬝ K) (K ⬝ τ)

/-- Two marked copies of a term, and its expanded version. The three subterms
can themselves contain marks, also after duplication by substitution. -/
inductive Marked : Term → Term → Term → Prop
  | atom (i : Nat) : Marked (var i) (var i) (var i)
  | abs {a b c} : Marked a b c → Marked (lam a) (lam b) (lam c)
  | ap {a b c x y z} : Marked a b c → Marked x y z → Marked (a ⬝ x) (b ⬝ y) (c ⬝ z)
  | expand {a b c} : Marked a b c →
      Marked (lam (a.rename Nat.succ) ⬝ T) (lam (b.rename Nat.succ) ⬝ F)
        (lam (c.rename Nat.succ ⬝ var 0))

namespace Marked
variable {a b c x y z : Term}

theorem refl (t : Term) : Marked t t t := by
  induction t with
  | var => exact .atom _
  | lam _ ih => exact .abs ih
  | app _ _ ih ik => exact .ap ih ik

/-- Literal agreement of the first two copies excludes any remaining marks. -/
theorem collapse (h : Marked a b c) (e : a = b) : a = c := by
  induction h with
  | atom => rfl
  | abs _ ih => exact congrArg lam (ih (lam.inj e))
  | ap _ _ ih ik => exact congrArg₂ app (ih (app.inj e).1) (ik (app.inj e).2)
  | expand => cases (app.inj e).2

theorem ren (h : Marked a b c) (ρ : Nat → Nat) :
    Marked (a.rename ρ) (b.rename ρ) (c.rename ρ) := by
  induction h generalizing ρ with
  | atom => exact .atom _
  | abs _ ih => exact .abs (ih _)
  | ap _ _ ih ik => exact .ap (ih _) (ik _)
  | expand _ ih =>
    simpa only [T, F, rename, rename_rename, upRen] using (ih ρ).expand

theorem sub (h : Marked a b c) {σ ξ ζ : Nat → Term} (s : ∀ i, Marked (σ i) (ξ i) (ζ i)) :
    Marked (a.subst σ) (b.subst ξ) (c.subst ζ) := by
  induction h generalizing σ ξ ζ with
  | atom => exact s _
  | abs _ ih =>
    apply Marked.abs
    apply ih (σ := up σ) (ξ := up ξ) (ζ := up ζ)
    rintro (_ | i)
    · exact .atom 0
    · exact (s i).ren Nat.succ
  | ap _ _ ih ik => exact .ap (ih s) (ik s)
  | expand _ ih =>
    simpa only [T, F, Term.subst, subst_rename, rename_subst, up, rename] using (ih s).expand

theorem inst (h : Marked a b c) (k : Marked x y z) :
    Marked (a.inst x) (b.inst y) (c.inst z) := by
  apply h.sub (σ := single x) (ξ := single y) (ζ := single z)
  rintro (_ | i)
  · exact k
  · exact .atom i

/-- The special root case simulates `(λx.c x) z → c z` with the steps
`(λ_.a) T x → a x` and `(λ_.b) F y → b y`. -/
theorem step (h : Marked a b c) (s : SpineStep c z) :
    ∃ x y, SpineStep a x ∧ SpineStep b y ∧ Marked x y z := by
  induction s generalizing a b with
  | app _ _ ih =>
    cases h with | ap l r =>
      obtain ⟨_, _, p, q, k⟩ := ih l
      exact ⟨_, _, .app _ p, .app _ q, .ap k r⟩
  | root =>
    cases h with | ap l r =>
      cases l with
      | abs k => exact ⟨_, _, .root _ _, .root _ _, k.inst r⟩
      | expand k =>
        refine ⟨_, _, .app _ (.root _ _), .app _ (.root _ _), ?_⟩
        rw [inst_shift, inst_shift]
        simp only [Term.inst, Term.subst, subst_rename, subst_id, single]
        exact .ap k r

theorem replay (h : Marked a b c) (s : Steps c z) :
    ∃ x y, HeadRed a x ∧ HeadRed b y ∧ Marked x y z := by
  induction s with
  | refl => exact ⟨_, _, .refl, .refl, h⟩
  | tail _ e ih =>
    obtain ⟨_, _, p, q, k⟩ := ih
    obtain ⟨_, _, u, v, m⟩ := k.step e
    exact ⟨_, _, p.trans u.headRed, q.trans v.headRed, m⟩

/-- A successful run on the expansion forces the same answer as on the two
marked presentations, provided the latter agree *as syntax*. -/
theorem output (h : Marked a b c) (p : HeadRed a (var 0 ⬝ x))
    (q : HeadRed b (var 0 ⬝ x)) (r : HeadRed c (var 0 ⬝ z)) : x = z := by
  obtain ⟨_, _, u, v, k⟩ := h.replay (steps_of_head r)
  cases k with | ap l m =>
    cases l
    exact (p.output_unique u).trans (m.collapse ((u.output_unique p).trans (q.output_unique v)))

end Marked

/-- One operator storing both inputs forces them to be β-convertible. -/
theorem conv_of_stores {O s t a b : Term} (h : Marked a b t)
    (ha : Conv a s) (hb : Conv b s) (hs : StoresAt O s) (ht : StoresAt O t) : Conv s t := by
  obtain ⟨_, _, es, rs⟩ := hs
  obtain ⟨_, _, et, rt⟩ := ht
  have m := ((Marked.refl O).ap h).ap (.atom 0)
  have e := m.output (rs a ha _) (rs b hb _) (rt t (.refl _) _)
  exact es.symm.trans (e.symm ▸ et)

end Tronci.EtaStorage
