import Submission.Nour

/-!
K. Nour, *An example of a non adequate numeral system* (1996), §3,
<https://arxiv.org/html/0905.0551v1#S3>. We use the English indexing and
project the second component before adding a binder in the successor.
-/
open Tronci

namespace Tronci.Nour
open Term Machine

def flag : Nat → Term
  | 0 => T
  | _ + 1 => F

/-- `dₙ = ⟨flag n, pₙ⟩`, with the zero flag first. Both components are closed. -/
def num (n : Nat) : Term := lam (var 0 ⬝ flag n ⬝ pad n)

theorem flag_closed (n : Nat) : (flag n).Closed := by
  cases n
  · exact tc
  · exact fc

theorem num_closed (n : Nat) : (num n).Closed :=
  fun i => ⟨⟨Nat.zero_ne_add_one i, flag_closed n (i + 1)⟩, pad_closed n (i + 1)⟩

theorem num_normal (n : Nat) : (num n).Normal := by
  have hf : (flag n).Normal := by
    cases n <;> intro _ h <;> cases h with | lam h => cases h with | lam h => cases h
  intro _ h
  cases h with
  | lam h => cases h with
    | appR _ e => exact pad_normal n _ e
    | appL _ e => cases e with
      | appL _ k => cases k
      | appR _ k => exact hf _ k

theorem select (n : Nat) (b : Term) : Conv (num n ⬝ b) (b ⬝ flag n ⬝ pad n) := by
  simpa only [num, inst, subst, single, (flag_closed n).subst, (pad_closed n).subst] using
    (Beta.root (var 0 ⬝ flag n ⬝ pad n) b).conv

/-- `λn.⟨F, λx.(n F)⟩`, not `λn.⟨F, λx.n⟩`. -/
def nextNum := lam (lam (var 0 ⬝ F ⬝ lam (var 2 ⬝ F)))

theorem successor : IsSuccessor num nextNum := by
  refine ⟨by simp [nextNum, F, Closed, Fresh], fun n => ?_⟩
  have h := (Beta.root (lam (var 0 ⬝ F ⬝ lam (var 2 ⬝ F))) (num n)).conv
  simp only [inst, subst, single, up, fc.subst, (num_closed n).rename] at h
  have snd := (select n F).trans (no _ _)
  exact h.trans (snd.map (fun t => lam (var 0 ⬝ F ⬝ lam t)) (fun e => .lam (.appR _ (.lam e))))

def zeroTest := lam (var 0 ⬝ T)

theorem zeroTest_eq (n : Nat) : Conv (zeroTest ⬝ num n) (flag n) :=
  (Beta.root (var 0 ⬝ T) (num n)).conv.trans ((select n T).trans (yes _ _))

theorem system : IsNumeralSystem num := by
  refine ⟨num_normal, num_closed, ?_, ⟨_, successor⟩,
    ⟨zeroTest, by simp [zeroTest, T, Closed, Fresh], zeroTest_eq 0, fun n => zeroTest_eq (n + 1)⟩⟩
  exact fun _ _ e => pad_injective (app.inj (lam.inj e)).2

/-- A predecessor would let us test whether a positive numeral is one.
Leave its payload open in slot 0; slots 1 and 2 are the two possible answers. -/
theorem not_adequate : ¬ IsAdequate num := by
  rintro ⟨P, closed, pred⟩
  let t := zeroTest ⬝ (P ⬝ lam (var 0 ⬝ F ⬝ var 1)) ⬝ var 1 ⬝ var 2
  have answer (n : Nat) : Conv (t.inst (pad (n + 1))) (flag n ⬝ var 0 ⬝ var 1) := by
    have plug : t.inst (pad (n + 1)) = zeroTest ⬝ (P ⬝ num (n + 1)) ⬝ var 0 ⬝ var 1 := by
      simp only [t, inst, subst, single, up, closed.subst, (pad_closed _).rename]
      rfl
    rw [plug]
    exact l (l ((r zeroTest (pred n)).trans (zeroTest_eq n)) _) _
  exact no_test t ((answer 0).trans (yes _ _)) (fun n => (answer (n + 1)).trans (no _ _))

end Tronci.Nour

theorem tronci_nonadequate_numeral_system : ∃ d : Nat → Term,
    IsNumeralSystem d ∧ ¬ IsAdequate d := by
  exact ⟨Nour.num, Nour.system, Nour.not_adequate⟩
