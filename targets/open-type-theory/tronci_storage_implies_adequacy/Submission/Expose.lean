import Submission.Adapt
import Submission.Paint
import Submission.Lockstep

/-! Native evaluation of an arbitrary bounded-branching normal form. An
unbounded suffix is also allowed whenever its elements satisfy Moves, in
particular, whenever they are variables (with unrestricted repetition). -/
noncomputable section
namespace Tronci.Machine.Window
open Term Queries Twice Guards Expr

def rawAt (w : Nat) (ρ : Nat → V) (t : Term) := sub t (fun i => sel w ⊙ ρ i)

/-- A set of machine states closed under taking one native spine step. -/
structure Scope where
  holds : Term → Prop
  next : ∀ {u v}, holds u → SpineStep u v → holds v

def all : Scope := ⟨fun _ => True, fun _ _ => trivial⟩
def reachable (x : Term) : Scope := ⟨Steps x, fun a b => a.tail b⟩

inductive FitsIn (w : Nat) (g : Scope) : Term → Prop
  | lam {t} : FitsIn w g t → FitsIn w g (Term.lam t)
  | node (i : Nat) (l : List Term) : (∀ t ∈ l, FitsIn w g t) →
      (∀ σ s, g.holds (apps (paint 1 σ (apps (var i) l)) s) →
        ∀ ρ, Ready w (l.map (rawAt w ρ))) → FitsIn w g (apps (var i) l)

abbrev Fits (w : Nat) := FitsIn w all

inductive Degree (b : Nat) : Term → Prop
  | lam {t} : Degree b t → Degree b (Term.lam t)
  | node (i : Nat) (l : List Term) : (∀ t ∈ l, Degree b t) →
      l.length ≤ b → Degree b (apps (var i) l)

theorem Degree.fits {b : Nat} {t : Term} (h : Degree b t) : Fits b t := by
  induction h with
  | lam _ ih => exact .lam ih
  | node i l _ le ih =>
    apply FitsIn.node _ _ ih
    intro _ _ _ ρ j h lt; rw [List.length_map] at h; omega

theorem Fits.variables {w : Nat} (i : Nat) (l : List Term) (h : ∀ t ∈ l, Fits w t)
    (f : ∀ j hj, w+1 ≤ j → ∃ k, l[j]'hj = var k) : Fits w (apps (var i) l) := by
  apply FitsIn.node _ _ h
  intro _ _ _ ρ j hj lt
  rw [List.getElem_map]
  obtain ⟨k,hk⟩ := f j (by simpa using hj) lt
  rw [hk,rawAt,svar]; exact moves _ _

structure Slot where
  x : Term
  a : V

def terms (s : List Slot) := s.map Slot.x
def values (s : List Slot) := s.map Slot.a
def syn (e : Nat → Slot) := fun i => (e i).x
def sem (e : Nat → Slot) := fun i => (e i).a

def stop := pack ⊙ v I ⊙ v I ⊙ (fn 1 (arg 0 ◇ val (v F) ◇
  val (fn 2 (arg 1 ◇ val left))))

def endSlot : Slot := ⟨var 0, stop⟩
def trusted (e : Nat → Slot) (t : Term) : Slot := ⟨t.subst (syn e), prog t (sem e)⟩
def box (w : Nat) (e : Nat → Slot) (t : Term) : Slot :=
  ⟨paint 1 (syn e) t, adapt w ⊙ rawAt w (sem e) t⟩
def wrap (w : Nat) (i : Slot) : Slot := ⟨i.x, adapt w ⊙ (sel w ⊙ i.a)⟩

inductive Live (w : Nat) (g : Scope) : Slot → Prop
  | halt : Live w g endSlot
  | prog (e) (t) : (∀ i, Live w g (e i)) → Live w g (trusted e t)
  | raw (e) (t) : (∀ i, Live w g (e i)) → FitsIn w g t → Live w g (box w e t)
  | ref {i} : Live w g i → Live w g (wrap w i)

def Valid (w : Nat) (g : Scope) (s : List Slot) := ∀ i ∈ s, Live w g i

variable {w : Nat} {g : Scope}

theorem Live.quote {i : Slot} (h : Live w g i) : i.x.Closed → i.a ⊙ left = Quote.text i.x := by
  induction h with
  | halt => intro c; exact (c 0 rfl).elim
  | prog e t _ ih => exact prog_quote t (syn e) (sem e) ih
  | raw e t _ _ =>
    intro c
    have b : (paint 1 (syn e) t).Fresh 1 := c 1
    obtain ⟨_,q⟩ := paint_tag t 1 (syn e); rw [q] at b; exact (b.2 rfl).elim
  | ref _ ih => intro c; exact (alias_quote w _).trans (ih c)

theorem syn_push (i : Slot) (e) : syn (push i e) = push i.x (syn e) := by
  funext k; cases k <;> rfl

theorem sem_push (i : Slot) (e) : sem (push i e) = push i.a (sem e) := by
  funext k; cases k <;> rfl

theorem untag (t : Term) : SpineStep (tag t 1) t := by
  have a := SpineStep.root (t.rename Nat.succ) (var 1)
  rwa [inst_shift] at a

theorem unspine (i : Nat) (l : List Term) (σ : Nat → Term) {p t} (r : List Term)
    (run : Run p (apps (paint 1 σ (apps (var i) l)) r) (var 0 ⬝ t))
    (inScope : g.holds (apps (paint 1 σ (apps (var i) l)) r)) :
    ∃ q, q + l.length < p ∧ Run q (apps (σ i) (l.map (paint 1 σ) ++ r)) (var 0 ⬝ t) ∧
      g.holds (apps (σ i) (l.map (paint 1 σ) ++ r)) := by
  induction l using revInd generalizing p r with
  | nil =>
    obtain ⟨q,hq,a⟩ := reduce run (step_stack (untag _) r)
    exact ⟨q,hq,a,g.next inScope (step_stack (untag _) r)⟩
  | snoc l y ih =>
    rw [cat] at run
    change Run p (apps (paint 1 σ (apps (var i) l ⬝ y)) r) _ at run
    rw [paint] at run
    obtain ⟨j,h,k⟩ := reduce run (step_stack (untag _) r)
    rw [cat] at inScope
    change g.holds (apps (paint 1 σ (apps (var i) l ⬝ y)) r) at inScope
    rw [paint] at inScope
    obtain ⟨q,hq,a⟩ := ih (paint 1 σ y :: r) k (g.next inScope (step_stack (untag _) _))
    refine ⟨q,by simp; omega,?_⟩
    simpa only [List.map_append,List.append_assoc,List.map_cons,List.map_nil,List.cons_append,
      List.nil_append] using a

theorem unbind (t : Term) (e) (a : Slot) :
    SpineStep (lam (paint 2 (up (syn e)) t) ⬝ a.x) (paint 1 (syn (push a e)) t) := by
  have h := SpineStep.root (paint 2 (up (syn e)) t) a.x
  have e' : (fun k => (up (syn e) k).subst (single a.x)) = syn (push a e) := by
    funext k; cases k with
    | zero => rfl
    | succ k => exact inst_shift _ _
  rw [inst,paint_sub _ _ (j := 1) (by rfl),e'] at h; exact h

theorem appl (w : Nat) (t : Term) (e) (i : Slot) :
    rawAt w (sem e) (lam t) ⊙ (sel w ⊙ i.a) = rawAt w (sem (push i e)) t := by
  rw [rawAt,rawAt,slam]; congr 1; funext k; cases k <;> rfl

theorem out (w : Nat) (i : Nat) (l : List Term) (e : Nat → Slot) :
    rawAt w (sem e) (apps (var i) l) = spine (sel w ⊙ (e i).a) (l.map (rawAt w (sem e))) := by
  induction l using revInd with
  | nil => exact svar _ _
  | snoc l x ih =>
    rw [cat,List.map_append,scat,← ih]; rfl

theorem exposed (e : Nat → Slot) (ge : ∀ i, Live w g (e i)) {t} (h : FitsIn w g t)
    (s) (gs : Valid w g s) {p u}
    (r : Run p (apps (paint 1 (syn e) t) (terms s)) (var 0 ⬝ u))
    (scope : g.holds (apps (paint 1 (syn e) t) (terms s))) :
    ∃ i a, ∃ l : List Term, ∃ b q, Live w g i ∧ (∀ j ∈ l, Live w g (box w a j)) ∧ Valid w g b ∧ q < p ∧
      g.holds (apps i.x (l.map (paint 1 (syn a)) ++ terms b)) ∧
      Run q (apps i.x ((l.map (paint 1 (syn a))) ++ terms b)) (var 0 ⬝ u) ∧
      spine (rawAt w (sem e) t) ((values s).map (sel w ⊙ ·)) =
        spine (sel w ⊙ i.a) (l.map (rawAt w (sem a)) ++ (values b).map (sel w ⊙ ·)) ∧
      Ready w (l.map (rawAt w (sem a))) := by
  induction h generalizing s e p with
  | node i l children ready _ =>
    obtain ⟨q,hq,v,z⟩ := unspine i l _ _ r scope
    refine ⟨e i,e,l,s,q,ge i,fun j hj => .raw _ _ ge (children j hj),gs,by omega,z,v,?_,ready _ _ scope _⟩
    rw [out,scat]
  | lam ht ih =>
    rw [paint] at r scope
    obtain ⟨p',lt,h⟩ := reduce r (step_stack (untag _) _)
    have z := g.next scope (step_stack (untag _) _)
    cases s with
    | nil => exact (no_lam (run_head h)).elim
    | cons a s =>
      obtain ⟨p'',lt',k⟩ := reduce h (step_stack (unbind _ e a) (terms s))
      have fg : ∀ i, Live w g (push a e i) := by
        rintro (_|i); exact gs a (by simp); exact ge i
      obtain ⟨i,f,l,b,q,gi,gl,gb,lt'',ok,v,y,hf⟩ :=
        ih _ fg s (fun _ m => gs _ (List.mem_cons_of_mem _ m)) k
          (g.next z (step_stack (unbind _ e a) (terms s)))
      refine ⟨i,f,l,b,q,gi,gl,gb,by omega,ok,v,?_,hf⟩
      simp only [values,List.map_cons,scons,appl]; exact y

end Tronci.Machine.Window
