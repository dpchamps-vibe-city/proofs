import Submission.Interlock

/-! # On a mismatch the latch selects the outer padding

The two sides of the checkpoint contain the same U. We count the entire
remaining stack, including the latch argument, to turn U into a false answer.
-/
namespace SBInterlock
open Tronci Tronci.Term Tronci.Guards Tronci.Twice Tronci.Queries

private theorem deck_get {r m t : Nat} (u : Term) (hr : r ≤ m) (ht : t ≤ m) (ne : t ≠ r)
    (h : m-t < (deck r m u).length) : (deck r m u)[m-t] = u := by
  unfold deck at h ⊢
  by_cases lt : m-t < (List.replicate (m-r) u).length
  · rw [List.getElem_append_left lt, List.getElem_replicate]
  · rw [List.getElem_append_right (Nat.le_of_not_gt lt)]
    rw [List.length_replicate] at lt
    have pos : m-t-(List.replicate (m-r) u).length ≠ 0 := by
      rw [List.length_replicate]; omega
    have past (i : Nat) (hi : i ≠ 0) (len : i < (Checkpoint.key m :: List.replicate m u).length) :
        (Checkpoint.key m :: List.replicate m u)[i] = u := by
      cases i with
      | zero => contradiction
      | succ i => rw [List.getElem_cons_succ, List.getElem_replicate]
    exact past _ pos _

theorem wrong_body {r s m : Nat} {p : Term} (h : Emits p s) (hr : r ≤ m) (hs : s ≤ m)
    (ne : s ≠ r) : Conv (body r m (wait (m+s+3) F) p) F := by
  let z := Checkpoint.latch (balanced r p)
  obtain ⟨l, hl, pe⟩ := h.2.2.2 (wait m z)
  subst s
  let u := wait (m+l.length+3) F
  let slots := l ++ deck r m u
  have len : slots.length = l.length + (m-r) + 1 + m := by
    simp [slots, deck]; omega
  have lt : m < slots.length := by omega
  have sel : slots[m] = u := by
    unfold slots
    rw [List.getElem_append_right hs]
    exact deck_get u hr hs ne _
  have w := waits m z slots
  rw [Nat.sub_eq_zero_of_le (by omega : m ≤ slots.length), List.drop_eq_getElem_cons lt, sel] at w
  have hit : Conv (apps (wait m z) slots)
      (apps (u ⬝ balanced r p) (slots.drop (m+1))) :=
    w.trans (Append.congr_apps (Checkpoint.latch_app (balanced r p) u).beta.conv _)
  rw [body, cat]
  apply Conv.trans (Append.congr_apps (Append.congr_apps pe _) _)
  rw [← cat (wait m z) l]
  apply Conv.trans (Append.congr_apps hit _)
  rw [← cat]
  let rest := balanced r p :: (slots.drop (m+1) ++ finish r)
  have size : rest.length = m + l.length + 3 := by
    simp only [rest, finish, List.length_cons, List.length_append, List.length_replicate,
      List.length_nil, List.length_drop]; omega
  have run := Guards.lock (x := F) rest
  rw [size] at run
  exact (toHead run).conv

end SBInterlock
