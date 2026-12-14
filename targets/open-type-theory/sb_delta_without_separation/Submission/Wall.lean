import Submission.Checkpoint

/-! An escaping free variable can carry a large stack. We remember just
one position of that stack, which is sufficient for the next checkpoint
even through arbitrary nesting and substitution. -/
namespace Tronci.Guards.Checkpoint
open Term Search Queries Twice Relation

def Wall (n : Nat) (l : List Term) := ∃ a z b, a.length = n ∧
  (z = junk n ∨ z = key n) ∧ l = a ++ z :: b

theorem Wall.long {n l} (h : Wall n l) : n < l.length := by
  obtain ⟨a,z,b,ha,_,rfl⟩ := h; simp [ha]

theorem Wall.append {n l} (h : Wall n l) (r : List Term) : Wall n (l ++ r) := by
  obtain ⟨a,z,b,ha,hz,rfl⟩ := h
  exact ⟨a,z,b++r,ha,hz,by simp⟩

theorem Wall.sub {n l} (h : Wall n l) (σ : Nat → Term) : Wall n (l.map (Term.subst σ)) := by
  obtain ⟨a,z,b,ha,hz,rfl⟩ := h
  refine ⟨a.map (Term.subst σ),z,b.map (Term.subst σ),by simp [ha],hz,?_⟩
  rcases hz with rfl|rfl <;> simp only [List.map_append,List.map_cons,junk,js,key_sub]

theorem barrier {n k : Nat} {l : List Term} (le : k ≤ n) (sm : l.length ≤ n) :
    Wall n (l ++ row n n k (key n)) := by
  let s := l ++ row n n k (key n)
  have len : n < s.length := by simp only [s,List.length_append,row_length]; omega
  have split : s = s.take n ++ s[n] :: s.drop (n+1) := by
    rw [← List.drop_eq_getElem_cons len,List.take_append_drop]
  have eq (r : List Term) (lt : n < (r ++ (List.replicate (n-k) (junk n) ++
      key n :: List.replicate n (junk n))).length) (rs : r.length ≤ n) :
      (r ++ (List.replicate (n-k) (junk n) ++ key n :: List.replicate n (junk n)))[n] = junk n ∨
      (r ++ (List.replicate (n-k) (junk n) ++ key n :: List.replicate n (junk n)))[n] = key n := by
    rw [List.getElem_append_right rs]
    have a := List.getElem_mem (l := List.replicate (n-k) (junk n) ++ key n :: List.replicate n (junk n))
      (n := n-r.length) (by rw [List.length_append,List.length_cons,List.length_replicate,List.length_replicate]; omega)
    rcases List.mem_append.mp a with h|h
    · exact .inl (List.mem_replicate.mp h).2
    · rcases List.mem_cons.mp h with h|h
      · exact .inr h
      · exact .inl (List.mem_replicate.mp h).2
  exact ⟨s.take n,s[n],s.drop (n+1),by rw [List.length_take]; omega,eq l len sm,split⟩

theorem fail_outer {n k m : Nat} {x : Term} (kl : k ≤ n) (mb : m ≤ B n)
    (ne : m ≠ k) (a : First (w n) k m x) {l : List Term} (len : l.length = m)
    (wall : Wall n (l ++ row n n k (key n))) :
    Tall (5*B n+3) (apps (wait n (latch x)) (l ++ row n n k (key n))) := by
  have wide := B_ge n
  have sz := row_length n n k (key n)
  obtain ⟨p,z,r,hp,hz,eq⟩ := wall
  have bound : r.length ≤ 2*B n := by
    have e := congrArg List.length eq
    rw [List.length_append,List.length_append,List.length_cons] at e; omega
  have h := lock (x := latch x) p
  rw [hp] at h
  rw [eq,cat]
  apply Tall.pre _ (toHead (spine_apps h _)).conv
  apply Tall.pre _ (toHead (spine_apps (.single (latch_app x z)) r)).conv
  rcases hz with rfl|rfl
  · exact ((junk_deep n).apps (x::r)).weaken (by rw [List.length_cons]; omega)
  · apply Tall.pre _ (toHead (spine_apps (.single (key_app n x)) r)).conv
    exact (((fail_inner kl mb ne a).wait n).apps r).weaken (by omega)

/-- The small case is bounded by c, independent of n. -/
def Result (n c : Nat) (P : Prop) (t : Term) :=
  Tall (cap (w n) - c*(w n+1)) t ∨ ∃ j l, Conv t (apps (var j) l) ∧
    l.length ≤ c*(w n+1) ∧ (Wall n l ∨ (l.length ≤ c ∧ P))

variable {n c : Nat} {P Q : Prop} {x y : Term}

theorem Result.pre (h : Result n c P x) (e : Conv y x) : Result n c P y := by
  rcases h with h|⟨j,l,a,b,d⟩
  · exact .inl (h.pre e)
  · exact .inr ⟨_,_,e.trans a,b,d⟩

theorem Result.mono {d : Nat} (h : Result n c P x) (le : c ≤ d) (imp : P → Q) : Result n d Q x := by
  have m := Nat.mul_le_mul_right (w n+1) le
  rcases h with a|⟨j,l,a,b,e⟩
  · exact .inl (a.weaken (Nat.sub_le_sub_left m _))
  · refine .inr ⟨_,_,a,by omega,?_⟩
    rcases e with e | ⟨l,p⟩
    · exact .inl e
    · exact .inr ⟨by omega,imp p⟩

theorem cap_eq (n : Nat) : cap (w n) = 2*B n+2 := rfl

theorem budget (le : c ≤ n) : c*(w n+1) ≤ B n := by
  have e := Nat.mul_le_mul_right (w n+1) (show c ≤ w n by unfold w; omega)
  unfold B big; omega

theorem transfer {l : List Term} (le : c ≤ n) (kl : l.length ≤ n)
    (ready : (∃ m : List Term, m.length = l.length ∧ Conv (test x (l.length+1)) (apps (var 0) m)) →
      Result n c P (apps x l)) (probe : Result n c Q (test x (l.length+1))) :
    Result n (c+1) P (apps (D n ⬝ x) l) := by
  have wide := B_ge n
  have bd := budget le
  let a := wait n (latch x) :: List.replicate l.length (junk n)
  let r := row n n l.length (key n)
  have rl : r.length = n-l.length+(n+1) := row_length _ _ _ _
  have ew : w n = 2*n+2 := rfl
  have cv : Conv (apps (D n ⬝ x) l) (apps (apps ((test x (l.length+1)).subst (put a)) r) l) := by
    have eq : l.length+1 = a.length := by simp [a]
    rw [eq,test_sub]
    apply Append.congr_apps
    exact (D_app n x).beta.conv.trans (by rw [outer,row_split kl]; exact Conv.refl _) 
  rcases probe with kill|⟨j,m,h,b,cl⟩
  · apply Result.pre _ cv
    left
    apply (((kill.sub (put a)).apps r).apps l).weaken
    rw [Nat.succ_mul]; omega
  · have mb : m.length ≤ B n := by omega
    have step := cv_sub h (put a)
    rw [apps_subst,Term.subst] at step
    have step' := cv.trans (Append.congr_apps (Append.congr_apps step r) l)
    rw [← cat (put a j) _ r] at step'
    have wall : Wall n (m.map (Term.subst (put a)) ++ r) := by
      rcases cl with wall | ⟨sm,_⟩
      · exact (wall.sub _).append _
      · exact barrier kl (by rw [List.length_map]; omega)
    cases j with
    | zero =>
      by_cases eq : m.length = l.length
      · have ok : ∃ z : List Term, z.length = l.length ∧ Conv (test x (l.length+1)) (apps (var 0) z) := ⟨m,eq,h⟩
        exact ((ready ok).mono (Nat.le_succ _) id).pre (toHead (spine_apps (aligned kl ok) l)).conv
      · have first : First (w n) l.length m.length x := fun v => put_run (n := w n) h v
        have bad := fail_outer kl mb eq first (List.length_map _) wall
        exact .inl ((bad.apps l).weaken (by rw [cap_eq]; omega) |>.pre step')
    | succ j =>
      apply Result.pre _ step'
      by_cases e : j < l.length
      · have jx : put a (j+1) = junk n := by simp [put,a,e]
        rw [jx]; left
        apply (((junk_deep n).apps _).apps l).weaken
        rw [List.length_append,List.length_map,cap_eq]; omega
      · have jx : put a (j+1) = var (j-l.length) := by simp [put,a,e]
        rw [jx,← cat]
        refine .inr ⟨_,_,Conv.refl _,?_,.inl (wall.append _)⟩
        rw [List.length_append,List.length_append,List.length_map,Nat.succ_mul]; omega

end Tronci.Guards.Checkpoint
