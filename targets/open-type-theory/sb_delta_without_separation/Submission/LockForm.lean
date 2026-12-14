import Submission.LockRun

/-! # Normality of the adjusted locks -/
namespace SBInterlock
open Tronci Tronci.Term Tronci.Guards Tronci.Queries Tronci.Twice

private theorem absNormal {x : Term} (h : x.Normal) : (lam x).Normal := by
  intro _ b; cases b with | lam e => exact h _ e

private theorem varNormal (i : Nat) : (var i).Normal := by intro _ e; cases e

private theorem shiftNormal {u : Term} (h : u.Normal) : (u.rename Nat.succ).Normal :=
  fun _ e => wait_normal h 1 _ (.lam e)

private theorem spine (i : Nat) (l : List Term) (h : ∀ t ∈ l, t.Normal) :
    (apps (var i) l).Normal := by
  suffices ∀ p : Term, p.Normal → (∀ t, p ≠ lam t) → (apps p l).Normal from
    this _ (varNormal i) (by intro _ e; cases e)
  induction l with
  | nil => exact fun _ hp _ => hp
  | cons a l ih =>
    intro p hp ne
    apply ih (fun t ht => h t (List.mem_cons_of_mem _ ht)) (p ⬝ a) _ (by intro _ e; cases e)
    intro _ e
    cases e with
    | root => exact ne _ rfl
    | appL _ e => exact hp _ e
    | appR _ e => exact h a (by simp) _ e

private theorem unary {x : Term} (i : Nat) (h : x.Normal) : (var i ⬝ x).Normal :=
  spine i [x] (by simpa)

theorem junk_normal (m : Nat) : (Checkpoint.junk m).Normal := wait_normal emitI.2.1 _

private theorem padded {u x : Term} (hu : u.Normal) (hx : x.Normal) (j k : Nat) :
    ∀ t ∈ List.replicate j u ++ x :: List.replicate k u, t.Normal := by
  intro t ht
  simp only [List.mem_append, List.mem_replicate, List.mem_cons] at ht
  rcases ht with ⟨_,rfl⟩ | rfl | ⟨_,rfl⟩ <;> assumption

private theorem key_normal (m : Nat) : (Checkpoint.key m).Normal := by
  apply absNormal
  apply wait_normal
  apply spine 0 (wait (Checkpoint.B m) I ::
    Checkpoint.row m (Checkpoint.B m) 0 (wait (Checkpoint.B m) (var 0)))
  intro t ht
  rcases List.mem_cons.mp ht with rfl | rest
  · exact wait_normal emitI.2.1 _
  · exact padded (junk_normal m) (wait_normal (varNormal 0) _) _ _ _ rest

theorem armed_normal (r m : Nat) {u : Term} (hu : u.Normal) : (armed r m u).Normal := by
  have bal : (balanced r (var 0)).Normal :=
    absNormal (wait_normal (unary 1 (varNormal 0)) r)
  have latch : (Checkpoint.latch (balanced r (var 0))).Normal :=
    absNormal (unary 0 (shiftNormal bal))
  apply absNormal
  apply spine 0 (wait m (Checkpoint.latch (balanced r (var 0))) ::
    (deck r m (u.rename Nat.succ) ++ finish r))
  intro t ht
  rcases List.mem_cons.mp ht with rfl | rest
  · exact wait_normal latch _
  rcases List.mem_append.mp rest with a | b
  · exact padded (shiftNormal hu) (key_normal m) _ _ _ a
  · simp only [finish, List.mem_cons, List.mem_append, List.mem_replicate, List.not_mem_nil,
      or_false] at b
    rcases b with rfl | ⟨_,rfl⟩ | rfl
    · exact emitI.2.1
    · exact emitI.2.1
    · exact absNormal (absNormal (varNormal 1))

end SBInterlock
