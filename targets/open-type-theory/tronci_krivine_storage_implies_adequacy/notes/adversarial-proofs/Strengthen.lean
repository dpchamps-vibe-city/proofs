import Support.TronciKrivine
import Submission.Equality
import Submission.KReader
import Submission.Recode

namespace Tronci.Review
open Machine Machine.Expr Term

theorem joint : IsNumeralSystem church ∧ ∃ O, IsKrivineStorageOperator church O ∧ ¬ IsStorageOperator church O := by
  obtain ⟨O,_,store,notProper⟩ := exists_krivine_not_proper_church
  exact ⟨church_numeralSystem,O,store,notProper⟩

-- One pair of closed programs works simultaneously on *all* closed normal families stored by O.
theorem stronger (O : Term) (co : O.Closed) : ∃ Q Δ : Term, Q.Closed ∧ Δ.Closed ∧ ∀ d,
    IsNormalFamily d → IsKrivineStorageOperator d O → IsQuoter d Q ∧ IsDiscriminator d Δ := by
  obtain ⟨R, read⟩ := KRead.reader O co
  let recoded := fn 1 (val Tree.recode ◇ (val R ◇ arg 0))
  let compare := fn 2 (val Quote.eq ◇ (val R ◇ arg 1) ◇ (val R ◇ arg 0))
  obtain ⟨Q, cQ, runQ⟩ := close₁ recoded
  obtain ⟨Δ, cΔ, runΔ⟩ := close₂ compare
  refine ⟨Q, Δ, cQ, cΔ, fun d hd h => ?_⟩
  obtain ⟨_,store⟩ := (isKrivineStorageOperator_iff d O).mp h
  have rawCode (n : Nat) : R ⊙ v (d n) = Quote.text (d n) := by
    obtain ⟨τ,e,run⟩ := store n
    apply read _ τ (hd.normal n) (hd.closed n) e
    intro θ hθ
    obtain ⟨_,k⟩ := run θ hθ
    exact ⟨_,k (.var 0)⟩
  refine ⟨(isQuoter_iff d Q).mpr ⟨cQ, fun n => ?_⟩, cΔ, fun m n => ?_⟩
  · apply runQ _ _ (hd.closed n) (syntaxCode_closed _)
    simp only [recoded, fn, apply_bind, eval0, eval, push, rawCode, Tree.recode_eq]
  · apply runΔ _ _ _ (hd.closed m) (hd.closed n) (by split; exact tc; exact fc)
    simp only [compare,fn,apply_bind,eval0,eval,push,rawCode,Quote.text,Quote.equal,
      Quote.lit_inj.eq_iff,hd.distinct.eq_iff]
    split <;> rfl

theorem noZeroTestNeeded (d : Nat → Term) (hd : IsNormalFamily d) (hs : ∃ S, IsSuccessor d S)
    (store : HasKrivineStorageOperator d) : (∃ Z, IsZeroTest d Z) ∧ IsAdequate d := by
  obtain ⟨O,h⟩ := store
  obtain ⟨_,_,_,_,ok⟩ := stronger O h.1
  have test := (ok d hd h).2
  obtain ⟨_,s⟩ := hs
  exact ⟨⟨_,test.zeroTest (hd.closed 0)⟩, Machine.search test.2 hd.closed s⟩

-- Under a binder, a corrupted variable code can have *any* lambda value at runtime.
theorem discarded (z : V) : KRead.deep ⊙ (KRead.head ⊙ (Tree.mkLam ⊙ (Tree.mkApp ⊙
    (Tree.mkLam ⊙ Quote.text (.var 1)) ⊙ z))) = Quote.text I := by
  let a := lam (lam (var 1) ⬝ var 2)
  have norm : I.Normal := by intro _ e; cases e with | lam e => cases e
  have e : Conv a I := (Beta.lam (Beta.root (var 1) (var 2))).conv
  exact KRead.normalize e norm ic (.lam (.app (.lam .var) (.hole (by decide))))

#print axioms joint
#print axioms stronger
#print axioms noZeroTestNeeded
#print axioms discarded
end Tronci.Review
