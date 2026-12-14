import Submission.KExtract
import Submission.KTrial

/-! The reader depends only on `O`. Templates and runs certify its result.
Reading the *normal form* rather than the representative means we need
neither fixed instances nor an equality test on partial trees. -/
namespace Tronci.Machine.KRead
open Term Queries Window Expr

theorem reader (O : Term) (co : O.Closed) : ∃ Q : V, ∀ t τ : Term,
    t.Normal → t.Closed → Conv τ t →
    (∀ θ, Conv θ t → ∃ σ, HeadRed (O ⬝ θ ⬝ var 0) (var 0 ⬝ τ.subst σ)) →
    Q ⊙ v t = Quote.text t := by
  obtain ⟨F,loadF⟩ := Meter.load O
  obtain ⟨W,width⟩ := Meter.search F
  obtain ⟨R,read⟩ := Family.extractor O
  refine ⟨fn 1 (val deep ◇ (val head ◇ (val R ◇ (val W ◇ arg 0) ◇ arg 0))),?_⟩
  intro t τ nt ct conv run
  obtain ⟨x,u,first,cut,cu⟩ := project co ct nt conv run
  obtain ⟨_,second⟩ := run _ cu
  obtain ⟨_,r⟩ := Run.of_steps (steps_of_head second)
  obtain ⟨p,bound,least⟩ := Meter.peak r
  have start := boundA nt ct cu bound
  obtain ⟨w,le,eq⟩ := width _ p (passes co loadF ct cut first start second bound least)
  have fit := scope_fit nt (Meter.observed start le first)
  simp only [fn,apply_bind,eval0,eval,push,eq,read w _ (count_church w)]
  exact normalize cu nt ct (extract_part co ct fit cut first .refl)

theorem discriminator {d : Nat → Term} (hd : IsNumeralSystem d) (Q : V)
    (read : ∀ n, Q ⊙ v (d n) = Quote.text (d n)) :
    ∃ Δ, ∀ m n, Conv (Δ ⬝ d m ⬝ d n) (if m = n then T else F) := by
  let E := fn 2 (val Quote.eq ◇ (val Q ◇ arg 1) ◇ (val Q ◇ arg 0))
  obtain ⟨Δ,_,applyΔ⟩ := close₂ E
  refine ⟨Δ,fun m n => ?_⟩
  apply applyΔ _ _ _ (hd.closed m) (hd.closed n) (by split; exact tc; exact fc)
  simp only [E,fn,apply_bind,eval0,eval,push,read,Quote.text,Quote.equal,
    Quote.lit_inj.eq_iff,hd.distinct.eq_iff]
  split <;> rfl
end Tronci.Machine.KRead
