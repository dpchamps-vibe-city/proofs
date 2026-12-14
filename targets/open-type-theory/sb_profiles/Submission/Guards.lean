import Submission.Flat

/-! A barrier to extending the two-pass argument naively. Nonlinear
producers admit guards. Test a function X on a continuation under a long
stack of junk; if X selects its first argument with the right stack
balance, the guard disappears. Otherwise amplify the imbalance. -/
namespace Tronci.Guards
open Term Search Queries Twice

/-- `t` can expose at least `n` leading lambdas. -/
def Tall (n : Nat) (t : Term) : Prop := ∃ u, Conv t u ∧ n ≤ arity u

theorem Tall.zero (t : Term) : Tall 0 t := ⟨t,Conv.refl _,Nat.zero_le _⟩
theorem Tall.weaken {n m : Nat} {t : Term} (h : Tall n t) (e : m ≤ n) : Tall m t :=
  let ⟨_,a,b⟩ := h; ⟨_,a,Nat.le_trans e b⟩
theorem Tall.pre {n : Nat} {t u : Term} (h : Tall n t) (e : Conv u t) : Tall n u :=
  let ⟨_,a,b⟩ := h; ⟨_,e.trans a,b⟩
theorem Tall.sub {n : Nat} {t : Term} (h : Tall n t) (σ : Nat → Term) : Tall n (t.subst σ) := by
  obtain ⟨u,a,b⟩ := h
  refine ⟨_,a.map (Term.subst σ) ?_,Nat.le_trans b (arity_subst u σ)⟩
  intro x y k
  induction k generalizing σ with
  | root => rw [subst_inst]; exact .root _ _
  | lam _ ih => exact .lam (ih _)
  | appL _ _ ih => exact .appL _ (ih _)
  | appR _ _ ih => exact .appR _ (ih _)

theorem Tall.apps {n : Nat} {t : Term} (h : Tall n t) (l : List Term) :
    Tall (n-l.length) (Queries.apps t l) := by
  induction l generalizing n t with
  | nil => exact h
  | cons a l ih =>
    cases n with
    | zero => rw [Nat.zero_sub]; exact Tall.zero _
    | succ n =>
      obtain ⟨u,e,b⟩ := h
      cases u with
      | app | var => simp [arity] at b
      | lam u =>
        have k := (Search.l e a).trans (Beta.root u a).conv
        have hh : Tall n (t ⬝ a) := ⟨_,k,Nat.le_trans (Nat.le_of_succ_le_succ b)
          (arity_subst u (single a))⟩
        rw [List.length_cons,Nat.succ_sub_succ_eq_sub]; exact ih hh

/-- Delay by exactly n arguments. -/
def wait : Nat → Term → Term
  | 0,t => t
  | n+1,t => lam ((wait n t).rename Nat.succ)

theorem wait_sub (n : Nat) (x : Term) (σ : Nat → Term) :
    (wait n x).subst σ = wait n (x.subst σ) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [wait, wait, Term.subst, sh_sub, ih]

theorem ar_ren (x : Term) (ρ : Nat → Nat) : arity (x.rename ρ) = arity x := by
  induction x generalizing ρ <;> simp_all [rename,arity]

theorem Tall.wait {n : Nat} {x : Term} (h : Tall n x) (k : Nat) : Tall (n+k) (Guards.wait k x) := by
  induction k with
  | zero => exact h
  | succ k ih =>
    obtain ⟨u,e,b⟩ := ih
    have re : Conv ((Guards.wait k x).rename Nat.succ) (u.rename Nat.succ) := by
      apply e.map
      intro s t a
      suffices ∀ ρ, Beta (s.rename ρ) (t.rename ρ) from this _
      induction a with
      | root => intro ρ; rw [rename_inst]; exact .root _ _
      | appL _ _ ih => exact fun ρ => Beta.appL _ (ih ρ)
      | appR _ _ ih => exact fun ρ => Beta.appR _ (ih ρ)
      | lam _ ih => exact fun ρ => Beta.lam (ih _)
    exact ⟨_,re.map lam Beta.lam, by rw [arity,ar_ren]; omega⟩

theorem waits (n : Nat) (x : Term) (l : List Term) :
    Conv (apps (wait n x) l) (apps (wait (n-l.length) x) (l.drop n)) := by
  induction n generalizing l with
  | zero => simp; exact Conv.refl _
  | succ n ih =>
    cases l with
    | nil => simp; exact Conv.refl _
    | cons a l =>
      have k := (Beta.root ((wait n x).rename Nat.succ) a).conv
      rw [inst_shift] at k
      simp only [List.length_cons,Nat.succ_sub_succ_eq_sub,List.drop_succ_cons]
      exact (Append.congr_apps k l).trans (ih _)

def big (n : Nat) := n*(n+1)+n+2
def reps (n : Nat) := 4*big n+4
def cap (n : Nat) := 2*big n+2
def depth (n : Nat) := (reps n+10)*(big n+1)
def J (n : Nat) := wait (depth n) I

theorem nt (n : Nat) : n+2 ≤ big n := by unfold big; omega

theorem deep (n : Nat) : Tall (depth n) (J n) := by
  simpa only [Nat.zero_add,J] using (Tall.zero I).wait (depth n)

theorem js (n : Nat) (σ : Nat → Term) : (J n).subst σ = J n := by rw [J,wait_sub,ic.subst]

def frame (n w : Nat) (x y : Term) := apps (x ⬝ wait w y) (List.replicate w (J n))

def many (n : Nat) (x : Term) : Nat → Term
  | 0 => x
  | r+1 => frame n (big n) x (many n x r)

def shell (n : Nat) (x : Term) := frame n n x (many n x (reps n))

def Q (n : Nat) := lam (shell n (var 0))

theorem frm_sub (n w : Nat) (x y : Term) (σ : Nat → Term) :
    (frame n w x y).subst σ = frame n w (x.subst σ) (y.subst σ) := by
  simp only [frame,apps_subst,Term.subst,wait_sub,List.map_replicate,js]

theorem many_sub (n : Nat) (x : Term) (r : Nat) (σ : Nat → Term) :
    (many n x r).subst σ = many n (x.subst σ) r := by
  induction r with
  | zero => rfl
  | succ r ih => rw [many, many, frm_sub, ih]

theorem Q_app (n : Nat) (x : Term) : Conv (Q n ⬝ x) (shell n x) := by
  have e := (Beta.root (shell n (var 0)) x).conv
  simp only [inst,shell,frm_sub,many_sub,Term.subst,single] at e
  exact e

theorem Q_sub (n : Nat) (σ : Nat → Term) : (Q n).subst σ = Q n := by
  simp only [Q,Term.subst,shell,frm_sub,many_sub,up]

/-- X selects its first argument after k+1 pops, passing on m arguments.
Only calls with all the other popped arguments equal to junk are needed. -/
def First (n k m : Nat) (x : Term) := ∀ h,
  ∃ l : List Term, l.length = m ∧ Conv (apps (x ⬝ h) (List.replicate k (J n))) (apps h l)

theorem split (n w k : Nat) (le : k ≤ w) (x y : Term) :
    frame n w x y = apps (apps (x ⬝ wait w y) (List.replicate k (J n)))
      (List.replicate (w-k) (J n)) := by
  rw [← cat,List.replicate_append_replicate,Nat.add_sub_of_le le]; rfl

variable {n k m : Nat} {x : Term}

theorem First.expose (h : First n k m x) {w : Nat} (le : k ≤ w) (y : Term) :
    ∃ l : List Term, l.length = m ∧ Conv (frame n w x y)
      (apps (wait (k-m) y) ((l ++ List.replicate (w-k) (J n)).drop w)) := by
  obtain ⟨l,e,c⟩ := h (wait w y)
  refine ⟨l,e,?_⟩
  rw [split n w k le]
  apply (Append.congr_apps c _).trans
  rw [← cat]
  have a := waits w y (l ++ List.replicate (w-k) (J n))
  rw [List.length_append,List.length_replicate,e,show w-(m+(w-k)) = k-m by omega] at a
  exact a

theorem First.low (h : First n k m x) {w : Nat} (le : k ≤ w) (y : Term) (e : m ≤ k) :
    Conv (frame n w x y) (wait (k-m) y) := by
  obtain ⟨l,hl,c⟩ := h.expose le y
  rw [List.drop_eq_nil_of_le (by rw [List.length_append,List.length_replicate,hl]; omega)] at c
  exact c

theorem First.ok (h : First n k k x) (le : k ≤ n) : Conv (shell n x) x := by
  have a := h.low le (many n x (reps n)) (Nat.le_refl _)
  rw [Nat.sub_self] at a
  apply a.trans
  suffices ∀ r, Conv (many n x r) x from this _
  intro r
  induction r with
  | zero => exact Conv.refl _
  | succ r ih =>
    have b := h.low (w := big n) (by have := nt n; omega) (many n x r) (Nat.le_refl _)
    rw [Nat.sub_self] at b
    exact b.trans ih

theorem First.deficit (h : First n k m x) (le : k ≤ n) (lt : m < k) :
    Tall (cap n + k) (shell n x) := by
  have a (r : Nat) : Tall r (many n x r) := by
    induction r with
    | zero => exact Tall.zero _
    | succ r ih =>
      have b := h.low (w := big n) (by have := nt n; omega) (many n x r) (Nat.le_of_lt lt)
      exact ((ih.wait (k-m)).pre b).weaken (by omega)
  have b := h.low le (many n x (reps n)) (Nat.le_of_lt lt)
  exact (((a _).wait (k-m)).pre b).weaken (by unfold reps cap; have := nt n; omega)

theorem First.excess (h : First n k m x) (le : k ≤ n) (lt : k < m) (bd : m ≤ big n) :
    Tall (cap n + k) (shell n x) := by
  have small := nt n
  have run (r : Nat) : Conv (many n x (r+1))
      (apps (many n x r) (List.replicate (m-k) (J n))) := by
    obtain ⟨l,hl,c⟩ := h.expose (w := big n) (by omega) (many n x r)
    rw [List.drop_append,List.drop_eq_nil_of_le (by omega : l.length ≤ big n),List.nil_append,
      List.drop_replicate,hl,show big n-k-(big n-m) = m-k by omega,
      Nat.sub_eq_zero_of_le (Nat.le_of_lt lt)] at c
    exact c
  have loop (r : Nat) : Conv (many n x r) (apps x (List.replicate (r*(m-k)) (J n))) := by
    induction r with
    | zero => rw [Nat.zero_mul,List.replicate_zero]; exact Conv.refl _
    | succ r ih =>
      rw [Nat.succ_mul,← List.replicate_append_replicate,cat]
      exact (run r).trans (Append.congr_apps ih _)
  have j := h (J n)
  obtain ⟨l,hl,c⟩ := j
  have lower : k+1 ≤ reps n*(m-k) := by
    have := Nat.mul_le_mul_left (reps n) (show 1 ≤ m-k by omega)
    rw [Nat.mul_one] at this
    unfold reps at *; omega
  have upper := Nat.mul_le_mul_left (reps n) (show m-k ≤ big n+1 by omega)
  have y := loop (reps n)
  rw [show reps n*(m-k) = k+1+(reps n*(m-k)-(k+1)) by omega,← List.replicate_append_replicate,
    cat,List.replicate_succ] at y
  have t := (((deep n).apps l).pre c).apps (List.replicate (reps n*(m-k)-(k+1)) (J n))
  obtain ⟨z,hz,e⟩ := h.expose le (many n x (reps n))
  rw [Nat.sub_eq_zero_of_le (Nat.le_of_lt lt)] at e
  apply (((t.pre y).apps _).pre e).weaken
  rw [List.length_drop,List.length_append,List.length_replicate,List.length_replicate,hz,hl]
  unfold depth cap
  rw [Nat.add_mul]; omega
end Tronci.Guards
