import Submission.Barrier

/-! A bounded-copy alternative to repeating a guard. In a small outer
checkpoint, the (n+1)-st return slot is interrogated with the candidate.
In the large inner checkpoint, a single projection distinguishes the
right stack balance from all others. -/
namespace Tronci.Guards.Checkpoint
open Term Search Queries Twice Relation

def w (n : Nat) := 2*n+2
def B (n : Nat) := big (w n)
def junk (n : Nat) := J (w n)
def row (n b k : Nat) (h : Term) := List.replicate (b-k) (junk n) ++ h :: List.replicate b (junk n)
def inner (n : Nat) (x : Term) := apps (x ⬝ wait (B n) I) (row n (B n) 0 (wait (B n) x))
def key (n : Nat) := lam (wait n (inner n (var 0)))
def latch (x : Term) := lam (var 0 ⬝ x.rename Nat.succ)
def outer (n : Nat) (x : Term) := apps (x ⬝ wait n (latch x)) (row n n 0 (key n))
def D (n : Nat) := lam (outer n (var 0))

theorem B_ge (n : Nat) : 2*n+4 ≤ B n := nt (w n)
theorem junk_deep (n : Nat) : Tall (10*(B n+1)) (junk n) := by
  apply (deep (w n)).weaken
  exact Nat.mul_le_mul_right _ (Nat.le_add_left _ _)

theorem row_sub (n b k : Nat) (h : Term) (σ : Nat → Term) :
    (row n b k h).map (Term.subst σ) = row n b k (h.subst σ) := by
  simp only [row,List.map_append,List.map_replicate,junk,js,List.map_cons]

theorem inner_sub (n : Nat) (x : Term) (σ : Nat → Term) :
    (inner n x).subst σ = inner n (x.subst σ) := by
  simp only [inner,apps_subst,Term.subst,wait_sub,ic.subst,row_sub]

theorem key_sub (n : Nat) (σ : Nat → Term) : (key n).subst σ = key n := by
  simp only [key,Term.subst,wait_sub,inner_sub,up]

theorem outer_sub (n : Nat) (x : Term) (σ : Nat → Term) :
    (outer n x).subst σ = outer n (x.subst σ) := by
  simp only [outer,latch,apps_subst,Term.subst,wait_sub,sh_sub,up,row_sub,key_sub]

theorem D_sub (n : Nat) (σ : Nat → Term) : (D n).subst σ = D n := by
  simp only [D,Term.subst,outer_sub,up]

theorem D_app (n : Nat) (x : Term) : SpineStep (D n ⬝ x) (outer n x) := by
  have a := SpineStep.root (outer n (var 0)) x
  simp only [inst,outer_sub,Term.subst,single] at a; exact a

theorem key_app (n : Nat) (x : Term) : SpineStep (key n ⬝ x) (wait n (inner n x)) := by
  have a := SpineStep.root (wait n (inner n (var 0))) x
  simp only [inst,wait_sub,inner_sub,Term.subst,single] at a; exact a

theorem latch_app (x z : Term) : SpineStep (latch x ⬝ z) (z ⬝ x) := by
  have a := SpineStep.root (var 0 ⬝ x.rename Nat.succ) z
  rw [eta_inst_aux] at a
  exact a
where
  eta_inst_aux : (var 0 ⬝ x.rename Nat.succ).inst z = z ⬝ x :=
    congrArg (z ⬝ ·) (inst_shift x z)

theorem row_length (n b k : Nat) (h : Term) : (row n b k h).length = b-k+(b+1) := by simp [row]

theorem row_split {n b k : Nat} (le : k ≤ b) (x p h : Term) :
    apps (x ⬝ p) (row n b 0 h) =
      apps (apps (x ⬝ p) (List.replicate k (junk n))) (row n b k h) := by
  rw [← cat,row,row,← List.append_assoc,List.replicate_append_replicate,Nat.add_sub_of_le le,Nat.sub_zero]

theorem guard_hit {x : Term} {k n b : Nat} (kl : k ≤ b) {m : List Term}
    (run : Steps (test x (k+1)) (apps (var 0) m)) (len : m.length = k) (z h : Term) :
    Steps (apps (x ⬝ wait b z) (row n b 0 h)) (apps (z ⬝ h) (List.replicate b (junk n))) := by
  let a := wait b z :: List.replicate k (junk n)
  have e := liftσ run (put a)
  have eq : k+1 = a.length := by simp [a]
  rw [eq,test_sub,apps_subst,Term.subst] at e
  rw [row_split kl]
  apply (spine_apps e _).trans
  rw [← cat,row,← List.append_assoc,cat]
  have t := lock (x := z) (m.map (Term.subst (put a)) ++ List.replicate (b-k) (junk n))
  rw [List.length_append,List.length_map,List.length_replicate,len,Nat.add_sub_of_le kl] at t
  exact spine_apps t _

theorem aligned {n k : Nat} {x : Term} (le : k ≤ n)
    (a : ∃ m : List Term, m.length = k ∧ Conv (test x (k+1)) (apps (var 0) m)) : Steps (D n ⬝ x) x := by
  obtain ⟨m,hm,cv⟩ := a
  obtain ⟨l,hl,run⟩ := to_apps cv
  have len := hl.trans hm
  have clear (z : Term) (b : Nat) : Steps (apps (wait b z) (List.replicate b (junk n))) z := by
    have h := lock (x := z) (List.replicate b (junk n)); rwa [List.length_replicate] at h
  apply ReflTransGen.head (D_app n x)
  apply (guard_hit le run len (latch x) _).trans
  apply (spine_apps (.single (latch_app _ _)) _).trans
  apply (spine_apps (.single (key_app n x)) _).trans
  apply (clear _ _).trans
  apply (guard_hit (b := B n) (by have := B_ge n; omega) run len I _).trans
  exact (spine_apps (.single (.root (var 0) _)) _).trans (clear _ _)

/-- If the candidate supplied at most b arguments, an imbalance in
 either direction puts junk in the selected slot. -/
theorem wrong {n b k : Nat} {l : List Term} (kl : k ≤ b) (small : l.length ≤ b)
    (ne : l.length ≠ k) (z h : Term) :
    ∃ r : List Term, r.length ≤ 2*b ∧
      Conv (apps (wait b z) (l ++ row n b k h)) (apps (z ⬝ junk n) r) := by
  let s := l ++ row n b k h
  have sz : s.length = l.length + (b-k+(b+1)) := by rw [show s = _ by rfl,List.length_append,row_length]
  have lt : b < s.length := by omega
  have aux (l' : List Term) (lw : (l').length = l.length)
      (hl : b < (l' ++ (List.replicate (b-k) (junk n) ++ h :: List.replicate b (junk n))).length) :
      (l' ++ (List.replicate (b-k) (junk n) ++ h :: List.replicate b (junk n)))[b] = junk n := by
    rw [List.getElem_append_right (by omega : l'.length ≤ b)]
    by_cases e : b-l.length < b-k
    · rw [List.getElem_append_left (by rw [List.length_replicate]; omega),List.getElem_replicate]
    · rw [List.getElem_append_right (by rw [List.length_replicate]; omega)]
      have lt' : b-l'.length-(List.replicate (b-k) (junk n)).length ≠ 0 := by
        rw [List.length_replicate]; omega
      have jmp (i : Nat) (pos : i ≠ 0) (hi : i < (h :: List.replicate b (junk n)).length) :
          (h :: List.replicate b (junk n))[i] = junk n := by
        cases i with
        | zero => contradiction
        | succ i => rw [List.getElem_cons_succ,List.getElem_replicate]
      exact jmp _ lt' _
  have atb : s[b] = junk n := aux l rfl lt
  refine ⟨s.drop (b+1),by rw [List.length_drop]; omega,?_⟩
  have a := waits b z s
  rw [Nat.sub_eq_zero_of_le (by omega : b ≤ s.length),List.drop_eq_getElem_cons lt,atb] at a
  exact a

theorem fail_inner {n k m : Nat} {x : Term} (kl : k ≤ n) (le : m ≤ B n)
    (ne : m ≠ k) (a : First (w n) k m x) : Tall (7*B n+5) (inner n x) := by
  have wide := B_ge n
  obtain ⟨l,hl,cv⟩ := a (wait (B n) I)
  obtain ⟨r,hr,e⟩ := wrong (n := n) (b := B n) (k := k) (l := l)
    (by omega) (by omega) (by omega) I (wait (B n) x)
  unfold inner
  rw [row_split (show k ≤ B n by omega)]
  apply Tall.pre _ (Append.congr_apps cv _)
  rw [← cat]
  apply Tall.pre _ e
  exact (((junk_deep n).apps r).pre (Append.congr_apps (ident _) _)).weaken (by omega)

end Tronci.Guards.Checkpoint
