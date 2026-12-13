
/- Suffix for a *separate scratch copy* of Submission.lean (see replay.sh).
   This gives ordinary source-level access to the private declarations. -/
namespace SBQuote

#print treePair
#print treeCode
#print equations treeCode
#print H
#print G
#print F
#print pairN
#print sub3
#print foldBody
#print equations foldBody
#print sepD
#check @treePair_inj
#check @treeCode_injective
#check @pairN_conv
#check @sub3_inst
#check @syntaxCode_fold
#check @foldBody_conv
#check @sepD_closed
#print axioms exp_of_odd_mul_eq
#print axioms treePair_inj
#print axioms treeCode_injective
#print axioms addN_conv
#print axioms doubleNum_conv
#print axioms mul3N_conv
#print axioms pairN_config
#print axioms pow2_iter
#print axioms pairN_conv
#print axioms H_conv
#print axioms G_conv
#print axioms F_conv
#print axioms sub3_inst
#print axioms foldBody_subst
#print axioms syntaxCode_fold
#print axioms foldBody_conv
#print axioms sepD_closed

namespace DecodeTest

/- Attack injectivity from the opposite direction, without the submission's
   injectivity or parity lemmas. Recover the exponent by prime factorization. -/
def unpack (p : Nat) : Nat × Nat :=
  let a := p.factorization 2
  (a, (p / 2^a) / 2)

theorem unpack_pair (a b : Nat) : unpack (treePair a b) = (a,b) := by
  have e : (treePair a b).factorization 2 = a := by
    rw [treePair, Nat.factorization_mul (by positivity) (by positivity), Finsupp.add_apply,
      Nat.factorization_pow_self Nat.prime_two,
      Nat.factorization_eq_zero_of_not_dvd (by omega : ¬2 ∣ 2*b+1), Nat.add_zero]
  unfold unpack
  rw [e]
  dsimp only
  rw [treePair, Nat.mul_div_cancel_left _ (by positivity)]
  exact congrArg (Prod.mk a) (by omega)

/- Fuel is needed only to make decoding total on arbitrary numbers.
   The fallback is irrelevant on codes with the proved bound. -/
def decode : Nat → Nat → Term
  | 0, _ => var 0
  | k+1, z =>
    if z%3 = 0 then var (z/3)
    else if z%3 = 1 then lam (decode k (z/3))
    else app (decode k (unpack (z/3)).1) (decode k (unpack (z/3)).2)

theorem children (a b : Nat) : a < treePair a b ∧ b < treePair a b := by
  unfold treePair
  have ha : a < 2^a := Nat.lt_two_pow_self
  have hb : b < 2*b+1 := by omega
  exact ⟨ha.trans_le (Nat.le_mul_of_pos_right _ (by omega)),
         hb.trans_le (Nat.le_mul_of_pos_left _ (by positivity))⟩

theorem recover (t : Term) (k : Nat) (h : treeCode t < k) : decode k (treeCode t) = t := by
  induction t generalizing k with
  | var i =>
    cases k with
    | zero => omega
    | succ k =>
      rw [treeCode, decode, ite_eq_left (by omega)]
      exact congrArg var (by omega)
  | lam t ih =>
    cases k with
    | zero => omega
    | succ k =>
      rw [treeCode] at h ⊢
      rw [decode, ite_eq_right (by omega), ite_eq_left (by omega),
          show (3*treeCode t+1)/3 = treeCode t from by omega, ih k (by omega)]
  | app s t ihs iht =>
    cases k with
    | zero => omega
    | succ k =>
      rw [treeCode] at h ⊢
      have hc := children (treeCode s) (treeCode t)
      rw [decode, ite_eq_right (by omega), ite_eq_right (by omega),
          show (3*treePair (treeCode s) (treeCode t)+2)/3 =
            treePair (treeCode s) (treeCode t) from by omega, unpack_pair]
      exact congrArg₂ app (ihs k (by omega)) (iht k (by omega))

theorem left_inverse : Function.LeftInverse (fun z => decode (z+1) z) treeCode :=
  fun t => recover t _ (Nat.lt_succ_self _)

theorem boundaries :
    treeCode (var 0) = 0 ∧ treeCode (lam (var 0)) = 1 ∧
    treeCode (var 0 ⬝ var 0) = 5 ∧ treeCode (church 0) = 31 ∧
    treeCode (church 1) = 211 ∧ treeCode (c 1) = 238 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

#print axioms unpack_pair
#print axioms children
#print axioms recover
#print axioms left_inverse
#print axioms boundaries
end DecodeTest

/- Can we internalize even the map Q ↦ sepD Q? Check the two contractions
   directly, without sepD_closed or any of the submitted arithmetic facts. -/
def compiler := lam (lam (flipArgs ⬝ (var 1 ⬝ var 0 ⬝ H ⬝ G ⬝ F)))

theorem two_inputs : compiler.Closed ∧ ∀ Q : Term, Q.Closed →
    Beta (compiler ⬝ Q) (sepD Q) ∧
    ∀ θ, Beta (sepD Q ⬝ θ) (flipArgs ⬝ (Q ⬝ θ ⬝ H ⬝ G ⬝ F)) := by
  have ch : H.Closed := by simp [Closed, Fresh, H, mul3N, addN]
  have cg : G.Closed := by
    simp [Closed, Fresh, G, succN, churchSucc, mul3N, addN, pairN, doubleNum]
  have cf : F.Closed := by simp [Closed, Fresh, F, succN, churchSucc, mul3N, addN]
  refine ⟨fun i => ⟨flipArgs_closed _, ⟨⟨⟨⟨by simp [Fresh], by simp [Fresh]⟩, ch _⟩, cg _⟩, cf _⟩⟩,
          fun Q closed => ⟨?_, fun θ => ?_⟩⟩
  · simpa only [compiler, sepD, inst, subst, single, up, closed.rename,
      flipArgs_closed.subst, ch.subst, cg.subst, cf.subst] using
      Beta.root (lam (flipArgs ⬝ (var 1 ⬝ var 0 ⬝ H ⬝ G ⬝ F))) Q
  · simpa only [sepD, inst, subst, single, closed.subst,
      flipArgs_closed.subst, ch.subst, cg.subst, cf.subst] using
      Beta.root (flipArgs ⬝ (Q ⬝ var 0 ⬝ H ⬝ G ⬝ F)) θ

#print axioms two_inputs
end SBQuote
