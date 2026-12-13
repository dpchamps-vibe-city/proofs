import Submission.Standard

/-! Spine reduction on a stack. A head trace ending at the observer
never enters a leading lambda. Count its steps for the simulations. -/
namespace Tronci.Queries
open Term Relation

def apps (t : Term) (l : List Term) : Term := l.foldl app t

theorem cat (x : Term) (l m : List Term) : apps x (l ++ m) = apps (apps x l) m :=
  List.foldl_append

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

inductive Run : Nat → Term → Term → Prop
  | done {t : Term} : Run 0 t t
  | step {m : Nat} {x y z : Term} : SpineStep x y → Run m y z → Run (m+1) x z

@[elab_as_elim] theorem revInd {motive : List Term → Prop} (l : List Term) (nil : motive [])
    (snoc : ∀ l a, motive l → motive (l ++ [a])) : motive l := by
  suffices ∀ m : List Term, motive m.reverse by simpa using this l.reverse
  intro m
  induction m with
  | nil => exact nil
  | cons a l ih => rw [List.reverse_cons]; exact snoc _ _ ih

theorem Run.eq {x y : Term} (h : Run 0 x y) : x = y := by cases h; rfl

theorem Run.of_steps {x y : Term} (h : Steps x y) : ∃ n, Run n x y := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨_,.done⟩
  | head a _ ih => obtain ⟨_,e⟩ := ih; exact ⟨_,.step a e⟩

theorem Run.no_spine {n : Nat} {x y : Term} (h : Run n x y) (e : ∀ z, ¬SpineStep x z) : x = y := by
  cases h with
  | done => rfl
  | step a _ => exact (e _ a).elim

theorem apps_inj {i j : Nat} {l m : List Term} (e : apps (var i) l = apps (var j) m) :
    i = j ∧ l = m := by
  induction l using revInd generalizing m with
  | nil =>
    cases m using revInd with
    | nil => exact ⟨Term.var.inj e,rfl⟩
    | snoc _ _ _ => rw [cat] at e; contradiction
  | snoc l a ih =>
    rw [cat] at e
    cases m using revInd with
    | nil => contradiction
    | snoc m b _ =>
      rw [cat] at e
      obtain ⟨eq,rfl⟩ := app.inj e
      obtain ⟨rfl,rfl⟩ := ih eq
      exact ⟨rfl,rfl⟩

theorem steps_of_head {s t : Term} (h : HeadRed s (var 0 ⬝ t)) : Steps s (var 0 ⬝ t) := by
  induction h using ReflTransGen.head_induction_on with
  | refl => exact .refl
  | head e k ih =>
    cases e with
    | lam => exact (no_lam k).elim
    | spine a => exact .head a ih

theorem run_head {p : Nat} {x y : Term} (h : Run p x y) : HeadRed x y := by
  induction h with
  | done => exact .refl
  | step a _ ih => exact .head (.spine a) ih

theorem reduce {p : Nat} {x y z : Term} (h : Run p x (var 0 ⬝ z)) (e : SpineStep x y) :
    ∃ q, q < p ∧ Run q y (var 0 ⬝ z) := by
  cases h with
  | done => exact (rigid 0 [z] _ (.spine e)).elim
  | step b k => rw [e.deterministic b]; exact ⟨_,Nat.lt_succ_self _,k⟩

theorem step_stack {x y : Term} (h : SpineStep x y) (l : List Term) :
    SpineStep (apps x l) (apps y l) := by
  induction l generalizing x y with
  | nil => exact h
  | cons a l ih => exact ih (.app a h)

end Tronci.Queries
