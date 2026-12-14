import Support.Tronci

/-! Application stacks and the head steps that cannot act on them. -/
namespace Tronci.Queries
open Term

def apps (t : Term) (l : List Term) : Term := l.foldl app t

theorem rigid (i : Nat) (l : List Term) : ∀ u, ¬HeadStep (apps (var i) l) u := by
  suffices ∀ t, (∀ a, t ≠ lam a) → (∀ u, ¬SpineStep t u) →
      ∀ u, ¬HeadStep (apps t l) u by
    exact this (var i) (by intro _ e; cases e) (by intro u h; cases h)
  induction l with
  | nil =>
    intro t h e u s
    cases s with
    | spine k => exact e _ k
    | lam => exact h _ rfl
  | cons a l ih =>
    intro t h e
    apply ih (t ⬝ a) (by intro _ e; cases e)
    intro u k
    cases k with
    | root => exact h _ rfl
    | app _ k => exact e _ k

theorem no_lam {a b : Term} {i : Nat} : ¬HeadRed (lam a) (var i ⬝ b) := by
  intro h
  have remains : ∀ t, HeadRed (lam a) t → ∃ u, t = lam u := by
    intro t ht
    induction ht with
    | refl => exact ⟨a,rfl⟩
    | tail _ s ih =>
      obtain ⟨u,rfl⟩ := ih
      cases s with
      | spine e => cases e
      | lam => exact ⟨_,rfl⟩
  obtain ⟨_,e⟩ := remains _ h
  contradiction

end Tronci.Queries
