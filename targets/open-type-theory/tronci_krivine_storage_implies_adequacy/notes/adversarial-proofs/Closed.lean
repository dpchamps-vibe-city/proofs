import Support.TronciKrivine
import Submission.Runs
import Submission.Basic

/- Robustness test. If one reads 'every presentation' as 'every CLOSED presentation',
can the use of open markers be a loophole? No. This proof does not import the reader. -/
namespace Tronci.Review.ClosedOnly
open Term Queries Machine Relation

-- Use one divergent closing substitution to reflect termination at the observer.
def loopBody := lam (var 0 ⬝ var 0)
def loop := loopBody ⬝ loopBody

theorem cycle : SpineStep loop loop := SpineStep.root (var 0 ⬝ var 0) loopBody

theorem classify (x : Term) : (∃ i s, x = apps (var i) s) ∨ (∃ t, x = lam t) ∨ (∃ y, SpineStep x y) := by
  induction x with
  | var i => exact .inl ⟨i,[],rfl⟩
  | lam t => exact .inr (.inl ⟨t,rfl⟩)
  | app t u h _ =>
    rcases h with ⟨j,l,rfl⟩|⟨b,rfl⟩|⟨_,s⟩
    · exact .inl ⟨j,l++[u],by rw [cat]; rfl⟩
    · exact .inr (.inr ⟨_,.root _ _⟩)
    · exact .inr (.inr ⟨_,.app u s⟩)

theorem apps_sub (x : Term) (s : List Term) (δ : Nat → Term) :
    (apps x s).subst δ = apps (x.subst δ) (s.map (Term.subst δ)) := by
  induction s generalizing x with
  | nil => rfl
  | cons a l ih => exact ih (x ⬝ a)

def fill (a : Nat → Term) : Nat → Term
  | 0 => var 0
  | i+1 => a i

theorem unblock {x z : Term} {p : Nat} (r : Run p (x.subst (fill (fun _ => loop))) (var 0 ⬝ z)) :
    ∃ y, HeadRed x (var 0 ⬝ y) := by
  induction p using Nat.strongRecOn generalizing x with
  | ind p ih =>
    rcases classify x with ⟨i,s,rfl⟩|⟨t,rfl⟩|⟨t,e⟩
    · rw [apps_sub, Term.subst] at r
      cases i with
      | zero =>
        have eq := (apps_inj (j := 0) (m := [z]) (r.no_spine
          (fun _ z => rigid 0 _ _ (.spine z)))).2
        cases s with
        | nil => contradiction
        | cons y ys =>
          have k : ys = [] := List.map_eq_nil_iff.mp (List.cons.inj eq).2
          subst ys; exact ⟨y,.refl⟩
      | succ i =>
        obtain ⟨q,lt,rest⟩ := reduce r (step_stack cycle _)
        apply ih q lt
        rw [apps_sub]
        exact rest
    · exact (no_lam (run_head r)).elim
    · obtain ⟨q,lt,next⟩ := reduce r (e.subst _)
      obtain ⟨y,h⟩ := ih q lt next
      exact ⟨y,e.headRed.trans h⟩

-- Decode the input variables by merging two outputs, one with lambda tags and
-- the other with application tags. Merge distributes over the common template.
def depth : Term → Nat
  | lam t => depth t + 1
  | _ => 0

def tag : Nat → Term
  | 0 => I
  | n+1 => lam (tag n)

theorem depth_tag (i : Nat) : depth (tag i) = i+1 := by
  induction i with
  | zero => rfl
  | succ i ih => rw [tag, depth, ih]

theorem tag_closed (i : Nat) : (tag i).Closed := by
  induction i with
  | zero => exact ic
  | succ _ ih => exact fun f => ih (f+1)

theorem depth_ren (x : Term) (ρ : Nat → Nat) : depth (x.rename ρ) = depth x := by
  induction x generalizing ρ with
  | var | app => rfl
  | lam t ih => rw [rename,depth,ih,depth]

def merge (n : Nat) : Term → Term → Term
  | lam a, lam b => lam (merge (n+1) a b)
  | a ⬝ b, x ⬝ y => merge n a x ⬝ merge n b y
  | lam a, _ => var (n + depth (lam a))
  | t, _ => t

theorem merge_ren (a b : Term) (ρ : Nat → Nat) (n : Nat) (h : ∀ i, n ≤ i → ρ i = i+1) :
    merge (n+1) (a.rename ρ) (b.rename ρ) = (merge n a b).rename ρ := by
  induction a generalizing b ρ n with
  | var => rfl
  | app u v ia ib =>
    cases b <;> try rfl
    simp only [rename,merge,ia _ _ _ h,ib _ _ _ h]
  | lam t ih =>
    cases b with
    | lam b =>
      simp only [rename,merge]
      apply congrArg lam
      apply ih
      rintro (_|i) e; omega
      rw [upRen,h i (by omega)]
    | var | app =>
      simp only [rename,merge,depth,depth_ren,h _ (Nat.le_add_right _ _)]
      apply congrArg Term.var
      omega

theorem merge_sub (t : Term) (σ ξ : Nat → Term) (n : Nat) :
    merge n (t.subst σ) (t.subst ξ) = t.subst (fun i => merge n (σ i) (ξ i)) := by
  induction t generalizing n σ ξ with
  | var => rfl
  | app a b ia ib => rw [Term.subst,Term.subst,merge,ia,ib]; rfl
  | lam t ih =>
    rw [Term.subst,Term.subst,merge,ih,Term.subst]
    congr 2
    funext i
    cases i with
    | zero => rfl
    | succ i => exact merge_ren _ _ _ n (fun _ _ => rfl)

theorem restore (x : Term) : merge 0 (x.subst (fill tag)) (x.subst (fill (fun _ => loop))) = x := by
  rw [merge_sub]
  apply subst_eq_self
  rintro (_|i) _
  · rfl
  · change merge 0 (tag i) loop = _
    have e : merge 0 (tag i) loop = var (0 + depth (tag i)) := by cases i <;> rfl
    rw [e,depth_tag, Nat.zero_add]

-- The free output variables are recovered even if the template repeats variables under binders.
theorem lift_run {O t τ θ : Term} (co : O.Closed) (ct : t.Closed)
    (store : ∀ x : Term, x.Closed → Conv x t → ∀ f : Nat, τ.Fresh f →
      ∃ σ : Nat → Term, HeadRed (O ⬝ x ⬝ var f) (var f ⬝ τ.subst σ))
    (hθ : Conv θ t) (f : Nat) : ∃ σ, HeadRed (O ⬝ θ ⬝ var f) (var f ⬝ τ.subst σ) := by
  let x := O ⬝ θ.rename Nat.succ ⬝ var 0
  have go (a : Nat → Term) (ca : ∀ i, (a i).Closed) : ∃ σ,
      HeadRed (x.subst (fill a)) (var 0 ⬝ τ.subst σ) := by
    obtain ⟨j,hj⟩ := τ.exists_fresh
    have c : (θ.subst a).Closed := fun _ => fresh_sub _ (fun i => ca i _)
    have conv := cv_sub hθ a
    rw [ct.subst] at conv
    obtain ⟨_,run⟩ := store _ c conv j hj
    obtain ⟨_,k⟩ := run.krivine_continuations co (c j)
    simp only [x,Term.subst,co.subst,subst_rename]
    exact ⟨_,k (var 0)⟩
  obtain ⟨δ,r⟩ := go (fun _ => loop) (by simp [loop,loopBody,Closed,Fresh])
  obtain ⟨_,k⟩ := Run.of_steps (steps_of_head r)
  obtain ⟨y,ry⟩ := unblock k
  obtain ⟨σ,s⟩ := go tag tag_closed
  have e : y = τ.subst (fun i => merge 0 (σ i) (δ i)) := by
    rw [← restore y, (ry.subst (fill tag)).output_unique s, (ry.subst (fill (fun _ => loop))).output_unique r, merge_sub]
  rw [e] at ry
  have back := ry.subst (single (var f))
  have undo : (θ.rename Nat.succ).subst (single (var f)) = θ := inst_shift θ _
  simp only [x,Term.subst,co.subst,undo,single,subst_subst] at back
  exact ⟨_,back⟩

theorem equivalent {d : Nat → Term} (hd : ∀ n, (d n).Closed) (O : Term) :
    IsKrivineStorageOperator d O ↔
    O.Closed ∧ ∀ n, ∃ τ : Term, Conv τ (d n) ∧ ∀ θ, θ.Closed → Conv θ (d n) →
      ∀ f, τ.Fresh f → ∃ σ, HeadRed (O ⬝ θ ⬝ var f) (var f ⬝ τ.subst σ) := by
  constructor
  · rintro ⟨co,h⟩
    refine ⟨co, fun n => ?_⟩
    obtain ⟨τ,e,s⟩ := h n
    exact ⟨τ,e,fun θ c t f => s θ t f (c f)⟩
  · rintro ⟨co,h⟩
    refine ⟨co, fun n => ?_⟩
    obtain ⟨τ,e,s⟩ := h n
    exact ⟨τ,e,fun _ ht f _ _ => lift_run co (hd n) s ht f⟩
#print axioms equivalent
end Tronci.Review.ClosedOnly
