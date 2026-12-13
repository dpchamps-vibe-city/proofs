import Submission.Meter

/-! Instrument each trusted push by replacing slot w (before the push)
with a gate. The code does not need to distinguish padding from data. -/
noncomputable section
namespace Tronci.Machine.Meter
open Term Queries Twice Guards Window Expr

def replace := fn 3 (arg 1 ◇ arg 2)
def look (w : Nat) := fn 3 (val (v (gather w)) ◇ (val replace ◇ arg 2) ◇ (arg 1 ◇ arg 0))

theorem look_eq (w : Nat) (g a b : V) (l : List V) (h : w < l.length) :
    spine (look w ⊙ g ⊙ a ⊙ b) l = spine a (b :: l.set w g) := by
  have d : l = l.take w ++ l[w] :: l.drop (w+1) := by
    rw [← List.drop_eq_getElem_cons h,List.take_append_drop]
  have len : (l.take w).length = w := by simp; omega
  have take (k x) : spine (v (gather w) ⊙ k ⊙ x) (l.take w) = k ⊙ spine x (l.take w) := by
    simpa only [len] using gather_eq (l.take w) k x
  conv => lhs; rw [d,scat]
  conv => rhs; rw [d,List.set_append_right _ _ (by rw [len]; exact Nat.le_refl _),len,
    Nat.sub_self,List.set_cons_zero,scons,scat]
  simp only [look,fn,apply_bind,eval0,eval,push,take,scons,replace]

def instrument (A : V) : Term → Expr
  | var i => arg i
  | app t u => val A ◇ instrument A t ◇ instrument A u
  | lam t => (instrument A t).abs

def loaded (A : V) (t : Term) (ρ : Nat → V) := (instrument A t).eval ρ

theorem loaded_lam (A : V) (t : Term) (ρ : Nat → V) (x : V) :
    loaded A (lam t) ρ ⊙ x = loaded A t (push x ρ) := eval_abs _ _ _

-- Exact beta-definability of the compiled operator as a function of A,
-- including when A occurs under arbitrarily many abstractions.
inductive Vary : (V → Expr) → Prop
  | idx (i) : Vary (fun _ => arg i)
  | atom (a : V) : Vary (fun z => val (a ⊙ z))
  | pair {x y} : Vary x → Vary y → Vary (fun z => x z ◇ y z)

theorem Vary.const (x : V) : Vary (fun _ => val x) := by
  simpa only [kt] using Vary.atom (v T ⊙ x)

theorem Vary.abs {f} (h : Vary f) : Vary (fun z => (f z).abs) := by
  induction h with
  | idx i =>
    cases i with
    | zero => exact .const _
    | succ i => exact .pair (.const _) (.idx i)
  | atom a =>
    simpa only [sc,kt,Expr.abs] using Vary.atom (v comb ⊙ (v T ⊙ v T) ⊙ a)
  | pair _ _ ih ik => exact .pair (.pair (.const _) ih) ik

theorem Vary.make {f} (h : Vary f) (ρ : Nat → V) : ∃ F : V, ∀ a, F ⊙ a = (f a).eval ρ := by
  induction h with
  | idx i => exact ⟨v T ⊙ ρ i,fun _ => kt _ _⟩
  | atom a => exact ⟨a,fun _ => rfl⟩
  | pair _ _ ih ik =>
    obtain ⟨p,hp⟩ := ih
    obtain ⟨q,hq⟩ := ik
    exact ⟨v comb ⊙ p ⊙ q,fun a => by rw [sc,hp,hq]; rfl⟩

theorem load (O : Term) : ∃ F : V, ∀ a, F ⊙ a = loaded a O (fun _ => v I) := by
  have h : Vary (fun z => instrument z O) := by
    induction O with
    | var i => exact .idx _
    | lam _ ih => exact ih.abs
    | app _ _ ih ik => exact .pair (.pair (by simpa only [it] using Vary.atom (v I)) ih) ik
  exact h.make _

structure Port where
  x : Term
  a : V → V

def syntaxOf (e : Nat → Port) := fun i => (e i).x
def runtimeOf (e : Nat → Port) (g : V) := fun i => (e i).a g
def src (w : Nat) (e : Nat → Port) (t : Term) : Port :=
  ⟨t.subst (syntaxOf e),fun g => loaded (look w ⊙ g) t (runtimeOf e g)⟩
def foreign (e : Nat → Port) (t : Term) : Port :=
  ⟨paint 1 (syntaxOf e) t,fun g => sub t (runtimeOf e g)⟩
def marker (x : Term) : Port := ⟨x,id⟩

inductive Alive (p w : Nat) (dirty : Prop) (f : V → V) : Port → Prop
  | halt : Alive p w dirty f ⟨var 0,f⟩
  | prog (e) (t : Term) : (∀ i, ¬t.Fresh i → Alive p w dirty f (e i)) → Alive p w dirty f (src w e t)
  | raw (e) (t) : dirty → (∀ i, Alive p w dirty f (e i)) → Alive p w dirty f (foreign e t)
  | gate (x) : w ≤ p → Alive p w dirty f (marker x)

variable {p w : Nat} {dirty : Prop} {f : V → V}

theorem used (t : Term) (σ : Nat → Term) (i : Nat) (h : ¬t.Fresh i)
    (n : Nat) (c : Quote.small n (t.subst (Quote.ups σ n))) (le : n ≤ i) : (σ (i-n)).Closed := by
  induction t generalizing n i with
  | var j =>
    have e : j = i := Classical.byContradiction h
    subst j
    obtain ⟨k,rfl⟩ : ∃ k, i = k+n := ⟨i-n,by omega⟩
    rw [Nat.add_sub_cancel]; exact (Quote.free σ n k c).1
  | app t u ih ik =>
    by_cases a : t.Fresh i
    · exact ik i (fun k => h ⟨a,k⟩) n (fun j => (c j).2) le
    · exact ih i a n (fun j => (c j).1) le
  | lam t ih => simpa using ih (i+1) h (n+1) c (by omega)

theorem Alive.clean {i : Port} (h : Alive p w dirty f i) (c : i.x.Closed) (f' : V → V) :
    Alive p w False f' i := by
  induction h with
  | halt => exact (c 0 rfl).elim
  | gate x le => exact .gate x le
  | raw e t _ _ =>
    obtain ⟨_,k⟩ := paint_tag t 1 (syntaxOf e)
    have a : (paint 1 (syntaxOf e) t).Fresh 1 := c 1
    rw [k] at a; exact (a.2 rfl).elim
  | prog e t _ ih => exact .prog _ _ (fun i hi => ih i hi (used t (syntaxOf e) i hi 0 c (Nat.zero_le _)))

theorem syntax_push (a : Port) (e) : syntaxOf (push a e) = push a.x (syntaxOf e) := by
  funext i; cases i <;> rfl

theorem runtime_push (a : Port) (e) (g) : runtimeOf (push a e) g = push (a.a g) (runtimeOf e g) := by
  funext i; cases i <;> rfl

theorem foreign_enter (t : Term) (e) (a : Port) :
    SpineStep (lam (paint 2 (up (syntaxOf e)) t) ⬝ a.x) (foreign (push a e) t).x := by
  have h := SpineStep.root (paint 2 (up (syntaxOf e)) t) a.x
  have e' : (fun k => (up (syntaxOf e) k).subst (single a.x)) = syntaxOf (push a e) := by
    funext k; cases k with
    | zero => rfl
    | succ k => exact inst_shift _ _
  rw [inst,paint_sub _ _ (j := 1) (by rfl),e'] at h; exact h

end Tronci.Machine.Meter
