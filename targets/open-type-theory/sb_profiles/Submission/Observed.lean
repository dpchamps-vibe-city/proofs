import Submission.Dynamic

/-! Bound just the spines that can be observed on the marked input. -/
noncomputable section
namespace Tronci.Machine.Window
open Term Queries Expr

def Observed (w : Nat) (x : Term) : Prop := ∀ (i : Nat) (l : List Term) σ s,
  Steps x (apps (paint 1 σ (apps (var i) l)) s) → l.length ≤ w + 1

theorem scope_fit {t x : Term} {w : Nat} (n : t.Normal) (size : Observed w x) :
    FitsIn w (reachable x) t := by
  have make (i : Nat) (l : List Term) (h : ∀ u ∈ l, FitsIn w (reachable x) u) :
      FitsIn w (reachable x) (apps (var i) l) := by
    apply FitsIn.node _ _ h
    intro σ s k ρ j hj le
    have len := size i l σ s k
    rw [List.length_map] at hj; omega
  induction t with
  | var i => exact make i [] (by simp)
  | lam t ih => exact .lam (ih (fun _ b => n _ (.lam b)))
  | app t u ih ik =>
    have z := ih (fun _ b => n _ (.appL _ b))
    have y := ik (fun _ b => n _ (.appR _ b))
    cases z with
    | lam => exact (n _ (.root _ _)).elim
    | node i l h _ =>
      have e := make i (l ++ [u]) (by
        intro v hv; rcases List.mem_append.mp hv with hv|hv
        · exact h _ hv
        · rw [List.mem_singleton.mp hv]; exact y)
      rw [cat] at e; exact e

theorem suffix {x y u : Term} {p : Nat} (a : Steps x y)
    (b : Run p x (var 0 ⬝ u)) : ∃ q, q ≤ p ∧ Run q y (var 0 ⬝ u) := by
  induction a with
  | refl => exact ⟨p,Nat.le_refl _,b⟩
  | tail _ z ih =>
    obtain ⟨q,le,r⟩ := ih
    obtain ⟨k,lt,h⟩ := reduce r z
    exact ⟨k,by omega,h⟩

end Tronci.Machine.Window
