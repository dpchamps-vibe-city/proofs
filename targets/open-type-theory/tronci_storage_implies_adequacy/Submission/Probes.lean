import Submission.Guards
import Submission.Standard

/-! Apply a program to a list of fresh variable probes. We can pull
back successful computations to the probes without increasing the number
of spine steps, and put arbitrary arguments back afterwards. -/
namespace Tronci.Guards
open Term Search Queries Twice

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

theorem Run.pull {n : Nat} {x : Term} {σ : Nat → Term} {i : Nat} {l : List Term}
    (h : Run n (x.subst σ) (apps (var i) l)) :
    ∃ m j r, m ≤ n ∧ Run m x (apps (var j) r) := by
  induction n generalizing x with
  | zero =>
    rcases classify x with ⟨j,r,e⟩ | ⟨u,e⟩ | ⟨_,a⟩
    · subst x; exact ⟨_,_,_,Nat.le_refl _,.done⟩
    · have eq := h.eq
      rw [e,Term.subst] at eq
      cases l using revInd with
      | nil => contradiction
      | snoc _ _ _ => rw [cat] at eq; contradiction
    · have eq := h.eq
      have b := a.subst σ
      rw [eq] at b
      exact (rigid _ _ _ (.spine b)).elim
  | succ n ih =>
    rcases classify x with ⟨j,r,e⟩ | ⟨u,e⟩ | ⟨_,a⟩
    · subst x; exact ⟨_,_,_,Nat.zero_le _,.done⟩
    · rw [e,Term.subst] at h
      cases h with | step a _ => cases a
    · cases h with
      | step b h =>
        cases b.deterministic (a.subst σ)
        obtain ⟨m,j,r,le,e⟩ := ih h
        exact ⟨_,_,_,Nat.succ_le_succ le,.step a e⟩

theorem Run.more {n : Nat} {x y : Term} (h : Run n x y) (z : Term) : Run n (x ⬝ z) (y ⬝ z) := by
  induction h with
  | done => exact .done
  | step a _ ih => exact .step (.app z a) ih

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

theorem cv_sub {x y : Term} (h : Conv x y) (σ : Nat → Term) : Conv (x.subst σ) (y.subst σ) := by
  apply h.map
  intro u v a
  induction a generalizing σ with
  | root => rw [subst_inst]; exact .root _ _
  | lam _ ih => exact .lam (ih _)
  | appL _ _ ih => exact .appL _ (ih _)
  | appR _ _ ih => exact .appR _ (ih _)

def vars (k : Nat) := (List.range k).map Term.var

def test (x : Term) (k : Nat) := apps (x.rename (· + k)) (vars k)

def mock (x : Term) (k : Nat) := apps (x.rename (upRen (· + k))) ((vars k).map (rename Nat.succ))

theorem mock_eq (x : Term) (k : Nat) {v : Term} (hv : ∀ σ, v.subst σ = v) :
    (mock x k).inst v = test (x.inst v) k := by
  have rv : v.rename (·+k) = v :=
    (subst_id _).symm.trans ((subst_rename v _ var).trans (hv _))
  rw [mock,inst,apps_subst,List.map_map]
  have s : Term.subst (single v) ∘ rename Nat.succ = id := funext (fun z => inst_shift z v)
  rw [s,List.map_id, test,rename_inst,rv]; rfl

def put (l : List Term) (i : Nat) : Term :=
  if h : i < l.length then l[i] else var (i - l.length)

theorem test_sub (x : Term) (l : List Term) :
    (test x l.length).subst (put l) = apps x l := by
  rw [test,apps_subst,subst_rename]
  have e : (fun i => put l (i+l.length)) = var := by funext i; simp [put,show ¬ i+l.length < l.length by omega]
  have m : (vars l.length).map (Term.subst (put l)) = l := by
    apply List.ext_getElem
    · simp [vars]
    · intro i h hi
      simp [vars,Term.subst,put,hi]
  rw [e,subst_id,m]

theorem mock_run {n : Nat} {x : Term} {l : List Term} {i : Nat} {r : List Term}
    (h : Run n (apps (x.inst I) (l.map (Term.subst (single I)))) (apps (var i) r)) :
    ∃ m j s, m ≤ n ∧ Run m ((mock x (l.length+1)).inst I) (apps (var j) s) := by
  let l' := l.map (Term.subst (single I)) ++ [I]
  have e := h.more I
  have a : Run n (apps (x.inst I) l') (apps (var i) (r ++ [I])) := by
    unfold l'; rw [cat,cat]; exact e
  rw [← test_sub] at a
  have len : l'.length = l.length+1 := by simp [l']
  rw [mock_eq x _ ic.subst,← len]
  exact a.pull

/-- The number of slots is controlled by the height of the derivation,
not by the size of the replacement for I. -/
def Answer (n c : Nat) (f : Prop) (t : Term) : Prop :=
  Tall (cap n - c*(n+1)) t ∨ ∃ j l, Conv t (apps (var j) l) ∧ l.length ≤ c*(n+1) ∧ (l.length < n → f)

theorem Answer.pre {n c : Nat} {f : Prop} {t u : Term} (h : Answer n c f t) (e : Conv u t) :
    Answer n c f u := by
  rcases h with a | ⟨j,l,a,b,d⟩
  · exact .inl (a.pre e)
  · exact .inr ⟨_,_,e.trans a,b,d⟩

theorem Answer.mono {n c d : Nat} {f : Prop} {t : Term} (h : Answer n c f t) (e : c ≤ d) :
    Answer n d f t := by
  rcases h with a | ⟨j,l,a,b,u⟩
  · exact .inl (a.weaken (Nat.sub_le_sub_left (Nat.mul_le_mul_right (n+1) e) _))
  · exact .inr ⟨_,_,a,Nat.le_trans b (Nat.mul_le_mul_right (n+1) e),u⟩

theorem Answer.imp {n c : Nat} {f g : Prop} {t : Term} (h : Answer n c f t) (e : f → g) :
    Answer n c g t := by
  rcases h with a | ⟨j,l,a,b,u⟩
  · exact .inl a
  · exact .inr ⟨_,_,a,b,e ∘ u⟩

variable {n c k : Nat} {f g : Prop} {x : Term}

theorem put_run {j : Nat} {l : List Term} (h : Conv (test x (k+1)) (apps (var j) l)) (u : Term) :
    ∃ m : List Term, m.length = l.length ∧
      Conv (apps (x ⬝ u) (List.replicate k (J n))) (apps (put (u :: List.replicate k (J n)) j) m) := by
  let a := u :: List.replicate k (J n)
  have e := cv_sub h (put a)
  have eq : k+1 = a.length := by simp [a]
  rw [eq,test_sub,apps_subst,Term.subst] at e
  exact ⟨_,List.length_map _,e⟩

/-- Transfer of the small-answer invariant through one nonlinear call. -/
theorem transfer {l : List Term} (le : c ≤ n) (kl : l.length ≤ n)
    (ready : (∃ m : List Term, m.length = l.length ∧ Conv (test x (l.length+1)) (apps (var 0) m)) →
      Answer n c f (apps x l)) (probe : Answer n c g (test x (l.length+1))) :
    Answer n (c+1) f (apps (shell n x) l) := by
  have wide := nt n
  have small : c*(n+1) ≤ big n := by
    have := Nat.mul_le_mul_right (n+1) le
    unfold big; omega
  rcases probe with h | ⟨j,m,h,b,_⟩
  · have kill := h.sub (put (wait n (many n x (reps n)) :: List.replicate l.length (J n)))
    have s : l.length + 1 = (wait n (many n x (reps n)) :: List.replicate l.length (J n)).length := by simp
    rw [s,test_sub] at kill
    rw [shell,split n n _ kl]
    left
    apply ((kill.apps (List.replicate (n-l.length) (J n))).apps l).weaken
    rw [List.length_replicate,Nat.succ_mul]; omega
  · have bound : m.length ≤ big n := Nat.le_trans b small
    cases j with
    | zero =>
      have first : First n l.length m.length x := fun v => put_run (n := n) h v
      rcases Nat.lt_trichotomy m.length l.length with lt | eq | gt
      · exact .inl (((first.deficit kl lt).apps l).weaken (by omega))
      · rw [eq] at first
        exact ((ready ⟨m,eq,h⟩).mono (by omega)).pre (Append.congr_apps (first.ok kl) _)
      · exact .inl (((first.excess kl gt bound).apps l).weaken (by omega))
    | succ j =>
      obtain ⟨z,hz,e⟩ := put_run (n := n) h (wait n (many n x (reps n)))
      rw [shell,split n n _ kl]
      have a := Append.congr_apps (Append.congr_apps e (List.replicate (n-l.length) (J n))) l
      apply Answer.pre _ a
      by_cases lt : j < l.length
      · have p : put (wait n (many n x (reps n)) :: List.replicate l.length (J n)) (j+1) = J n := by
          simp [put,lt]
        rw [p]
        left
        apply ((((deep n).apps z).apps _).apps l).weaken
        rw [List.length_replicate,hz]
        unfold depth cap; rw [Nat.add_mul (reps n) 10]; omega
      · have p : put (wait n (many n x (reps n)) :: List.replicate l.length (J n)) (j+1) =
            var (j-l.length) := by simp [put,lt]
        rw [p,← cat,← cat]
        right
        refine ⟨_,_,Conv.refl _,?_,?_⟩
        · rw [List.length_append,List.length_append,List.length_replicate,hz,Nat.succ_mul]; omega
        · rw [List.length_append,List.length_append,List.length_replicate]; intro lt; omega
end Tronci.Guards
