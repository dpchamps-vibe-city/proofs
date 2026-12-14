import Submission.Delta
import Submission.EtaStorage

/-!
# A two-column family for diagonalization

The payloads `I` and `c₁` (Statman–Barendregt, Remark 3.4) are β-normal and
β-distinct, but the latter is an η-expansion of the former. At each tag, a
proper operator must miss at least one of the two pairs. Whatever the choice
of column, comparing the tags suffices to discriminate the chosen pairs.
-/
namespace SBDelta.Tagged
open Tronci Tronci.Term Tronci.EtaStorage StatmanBarendregt

/-- Def. 1(v) with first component `cᵢ`. We use only closed payloads. -/
def pair (i : Nat) (p : Term) : Term := lam (var 0 ⬝ c i ⬝ p)

def payload : Bool → Term
  | false => lam (var 0)
  | true => c 1

def row (i : Nat) (b : Bool) : Term := pair i (payload b)

private theorem payload_closed (b : Bool) : (payload b).Closed := by
  cases b
  · exact fun i => Nat.zero_ne_add_one i
  · exact c_closed 1

theorem closed (i : Nat) (b : Bool) : (row i b).Closed :=
  fun f => ⟨⟨Nat.zero_ne_add_one f, c_closed i _⟩, payload_closed b _⟩

private theorem c_normal (i : Nat) : (c i).Normal := by
  suffices (iter (var 1) (var 0) i).Normal by
    intro _ h
    cases h with | lam h => cases h with | lam h => exact this _ h
  induction i with
  | zero => intro _ h; cases h
  | succ _ ih =>
    intro _ h
    cases h with
    | appL _ e => cases e
    | appR _ e => exact ih _ e

theorem normal (i : Nat) (b : Bool) : (row i b).Normal := by
  have hp : (payload b).Normal := by
    cases b
    · intro _ h; cases h with | lam e => cases e
    · exact c_normal 1
  intro _ h
  cases h with | lam h => cases h with
    | appR _ e => exact hp _ e
    | appL _ e => cases e with
      | appL _ k => cases k
      | appR _ k => exact c_normal i _ k

/-- The two presentations of the short payload are `λx.(λ_.x) T` and
`λx.(λ_.x) F`. They reduce to `I` under the binder. -/
private def trial (i : Nat) (flag : Term) := pair i (lam (lam (var 1) ⬝ flag))

private theorem trial_conv (i : Nat) (flag : Term) : Conv (trial i flag) (row i false) :=
  (Beta.lam (.appR (var 0 ⬝ c i) (.lam (.root (var 1) flag)))).conv

theorem missed (O : Term) (i : Nat) : ∃ b, ¬ StoresAt O (row i b) := by
  by_cases hs : StoresAt O (row i false)
  · refine ⟨true, fun ht => ?_⟩
    have m : Marked (trial i T) (trial i F) (row i true) :=
      .abs (.ap (.refl (var 0 ⬝ c i)) (.abs (.expand (.atom 0))))
    have e := conv_of_stores m (trial_conv i T) (trial_conv i F) hs ht
    cases (app.inj (lam.inj (e.eq_of_normal (normal i false) (normal i true)))).2
  · exact ⟨false, hs⟩

/-- Projection forgets the choice entirely. -/
theorem project (i : Nat) (b : Bool) : Conv (row i b ⬝ T) (c i) := by
  apply Conv.trans (Beta.root _ _).conv
  simp only [inst, subst, single, (c_closed i).subst, (payload_closed b).subst]
  exact boolTrue _ _

theorem family (pick : Nat → Bool) : IsNormalFamily (fun i => row i (pick i)) := by
  refine ⟨fun i => normal i _, fun i => closed i _, ?_⟩
  intro i j h
  have e := (app.inj (app.inj (lam.inj h)).1).2
  exact (c_conv_iff i j).mp (e ▸ Conv.refl _)

/-- One fixed test for every transversal: `λx y.eqNum (x T) (y T)`. -/
def delta : Term := lam (lam (eqNum ⬝ (var 1 ⬝ T) ⬝ (var 0 ⬝ T)))

theorem delta_conv (x y : Term) :
    Conv (delta ⬝ x ⬝ y) (eqNum ⬝ (x ⬝ T) ⬝ (y ⬝ T)) := by
  have h : Conv (delta ⬝ x ⬝ y) (eqNum ⬝ ((x.rename Nat.succ).inst y ⬝ T) ⬝ (y ⬝ T)) :=
    (Beta.appL y (.root _ _)).conv.trans (Beta.root _ _).conv
  rwa [inst_shift] at h

theorem discriminator (pick : Nat → Bool) :
    IsDiscriminator (fun i => row i (pick i)) delta := by
  have tc : T.Closed := by simp [T, Closed, Fresh]
  refine ⟨fun f => ⟨⟨eqNum_closed _, ⟨by simp [Fresh], tc _⟩⟩,
    ⟨Nat.zero_ne_add_one _, tc _⟩⟩, fun i j => ?_⟩
  apply Conv.trans (delta_conv _ _)
  apply Conv.trans ((project i (pick i)).map (fun t => eqNum ⬝ t ⬝ (row j (pick j) ⬝ T))
    (fun e => .appL _ (.appR _ e)))
  exact ((project j (pick j)).map (app (eqNum ⬝ c i)) (Beta.appR _)).trans (eqNum_conv i j)

end SBDelta.Tagged
