import Submission.Observed

/-! A stack-height bound for the second application of storage also
bounds all exposed arities in the first, painted application. -/
noncomputable section
namespace Tronci.Machine.Meter
open Term Queries Twice Guards Window Expr Relation

def height : Term → Nat
  | app t _ => height t + 1
  | var _ | lam _ => 0

theorem height_apps (x : Term) (l : List Term) : height (apps x l) = height x + l.length := by
  induction l generalizing x with
  | nil => rfl
  | cons a l ih =>
    change height (apps (x ⬝ a) l) = _
    rw [ih,height,List.length_cons]; omega

def Bound (p : Nat) (x : Term) := ∀ y, Steps x y → height y ≤ p

theorem Bound.here {p x} (b : Bound p x) : height x ≤ p := b _ .refl

theorem Bound.next {p x y} (b : Bound p x) (s : SpineStep x y) : Bound p y :=
  fun _ e => b _ (.head s e)

theorem Bound.prev {p x y} (b : Bound p y) (s : SpineStep x y) (now : height x ≤ p) : Bound p x := by
  intro z h
  cases h using ReflTransGen.head_induction_on with
  | refl => exact now
  | head a r => rw [a.deterministic s] at r; exact b _ r

theorem peak {x u : Term} {n : Nat} (r : Run n x (var 0 ⬝ u)) :
    ∃ p, Bound p x ∧ ∀ w, Bound w x → p ≤ w := by
  induction n generalizing x with
  | zero =>
    rw [r.eq]
    refine ⟨_,?_,fun _ h => h.here⟩
    intro y e
    have eq : y = var 0 ⬝ u := (reflTransGen_iff_eq (fun _ k => rigid 0 [u] _ (.spine k))).mp e
    rw [eq]; exact Nat.le_refl _
  | succ n ih =>
    cases r with
    | step s r =>
      obtain ⟨p,b,k⟩ := ih r
      exact ⟨max (height x) p,Bound.prev (fun y e => Nat.le_trans (b _ e) (Nat.le_max_right _ _)) s (Nat.le_max_left _ _),
        fun w h => Nat.max_le.mpr ⟨h.here,k w (h.next s)⟩⟩

theorem painted_height {i : Nat} {x y : Term} (e : Sim i x y) : height x ≤ height y + 1 := by
  induction e with
  | var | lam => simp [height]
  | app _ _ ih _ => simp only [height]; omega
  | @box i s t σ ξ _ _ =>
    obtain ⟨a,h⟩ := paint_tag t i σ
    rw [h,tag,height,height]; omega

theorem bound_first {O t u : Term} {p : Nat} (n : t.Normal) (cu : u.Closed) (c : Conv u t)
    (b : Bound p (O ⬝ u ⬝ var 0)) : Bound (p+1) (initial O t) := by
  have a := Sim.box (StdRed.of_conv c n) (σ := syn (fun _ => endSlot))
    (ξ := syn (fun _ => endSlot)) (fun _ => Sim.var 1 0)
  rw [cu.subst] at a
  have start : Sim 1 (initial O t) (O ⬝ u ⬝ var 0) := .app (.app (.same _ _) a) (.var _ _)
  intro y e
  suffices ∃ z, Steps (O ⬝ u ⬝ var 0) z ∧ Sim 1 y z by
    obtain ⟨z,h,k⟩ := this
    exact Nat.le_trans (painted_height k) (Nat.succ_le_succ (b _ h))
  induction e with
  | refl => exact ⟨_,.refl,start⟩
  | tail _ s ih =>
    obtain ⟨z,h,k⟩ := ih
    obtain ⟨v,l,m⟩ := k.step s
    exact ⟨_,h.trans l,m⟩

theorem observed {x u : Term} {p w : Nat} (b : Bound (p+1) x) (le : p ≤ w)
    (r : HeadRed x (var 0 ⬝ u)) : Observed w x := by
  intro i l σ s e
  obtain ⟨_,h⟩ := Run.of_steps (steps_of_head r)
  obtain ⟨_,_,a⟩ := suffix e h
  obtain ⟨_,_,_,reach⟩ := unspine i l σ s a (g := reachable x) e
  have k := b _ reach
  rw [height_apps,List.length_append,List.length_map] at k; omega

end Tronci.Machine.Meter
