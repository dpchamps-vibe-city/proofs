import Submission.MeterPad

/-! Both readers run this two-pass trial and use the same `Outcome` for width search.
`Meter.two` (proper storage) and `KRead.passes` (Krivine storage) justify it
with different invariants on the first pass's result. -/
noncomputable section
namespace Tronci.Machine.Meter
open Term Queries Window Expr

def Loads (O : Term) (F : V) := ∀ a, F ⊙ a = loaded a O (fun _ => v I)
def invoke := fn 4 (arg 2 ◇ (arg 2 ◇ (arg 3 ◇ arg 2) ◇ arg 1) ◇ arg 0)
def finish (w : Nat) := v T ⊙ Window.ignore w
def again := fn 4 (val invoke ◇ arg 3 ◇ arg 2 ◇ arg 0 ◇ arg 1)
def next (F : V) (w : Nat) (g : V) := again ⊙ F ⊙ (look w ⊙ g) ⊙ finish w

def blank (p w : Nat) : Bottom p w := ⟨false,by simp,fun _ => List.replicate w (v I),by simp⟩

def trial (F : V) (w : Nat) := fn 2 (val (post (v (church w) :: List.replicate w (v I))) ◇
  (val invoke ◇ val F ◇ (val (look w) ◇ arg 0) ◇ arg 1 ◇
    (val again ◇ val F ◇ (val (look w) ◇ arg 0) ◇ val (finish w))))

theorem succ_eq (n) : v churchSucc ⊙ v (church n) = v (church (n+1)) :=
  veq.mpr (church_successor.2 n)

theorem numbers : Family (fun w => v (church w)) := by
  have h : (fun w => v (church w)) = iterV (v (church 0)) (v churchSucc) := by
    funext w
    induction w with
    | zero => rfl
    | succ w ih => rw [iterV,← ih,succ_eq]
  rw [h]; exact (Family.const _).repeatV (Family.const _)

theorem trials (F : V) : Family (trial F) := by
  have ps : Family (fun w => post (v (church w) :: List.replicate w (v I))) := by
    have empty (w) : post (List.replicate w (v I)) = iterV (post []) (Family.addPost ⊙ v I) w := by
      simpa using Family.post_iter w (v I) []
    simp only [← Family.addPost_eq,empty]
    exact ((Family.const _).ap numbers).ap ((Family.const _).repeatV (Family.const _))
  have lk : Family look := by
    unfold look; apply Family.build
    refine .both (.both (.value Family.gathered) ?_) ?_
    all_goals repeat' first | apply Family.Uniform.both | exact Family.Uniform.index _ |
      exact Family.Uniform.value (Family.const _)
  have ender : Family finish := by
    unfold finish Window.ignore; apply Family.ap (Family.const _); apply Family.build
    refine .both (.both (.value Family.gathered) ?_) (.value (Family.const _))
    exact .both (.value (Family.const _)) (.index _)
  unfold trial; apply Family.build
  repeat' first | apply Family.Uniform.both | exact Family.Uniform.index _ |
    exact Family.Uniform.value ps | exact Family.Uniform.value lk | exact Family.Uniform.value ender |
    exact Family.Uniform.value (Family.const _)

def Outcome (p w : Nat) (M : V) :=
  (p ≤ w ∧ ∀ g, M ⊙ g = v (church w)) ∨ Hit p w (M ⊙ ·)

end Tronci.Machine.Meter
