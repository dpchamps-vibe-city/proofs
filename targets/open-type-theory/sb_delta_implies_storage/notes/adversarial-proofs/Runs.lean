import Checks
import Submission

/-! Concrete checks use only the submission's *term definitions*. -/
namespace Stress
open Tronci Term StatmanBarendregt

theorem same_syntax (O D E : Term) : wrap O D E = Bridge O D E := rfl

def inner := lam (lam (var 1 ⬝ var 0 ⬝ lam (lam (var 1 ⬝ (churchSucc ⬝ var 0))) ⬝ church 0))
def program := Bridge inner (FirstHit.D delta enumTerm) enumTerm
def frozen (k : Nat) := payload enumTerm (iter churchSucc (church 0) k)

theorem contract_seed : Beta Krivine.churchStore inner :=
  .lam (.lam (.appR _ (.root _ _)))

-- Contract only the outer spine; stop even at an unreduced lambda body.
def tick : Term → Option Term
  | app (lam body) v => some (body.inst v)
  | app u v => (tick u).map (· ⬝ v)
  | _ => none

theorem tick_ok {a b : Term} (h : tick a = some b) : SpineStep a b := by
  induction a generalizing b with
  | var | lam => contradiction
  | app x y ih _ =>
    cases x with
    | lam body => obtain rfl := Option.some.inj h; exact .root _ _
    | var => contradiction
    | app u v =>
      change (tick (u ⬝ v)).map (· ⬝ y) = some b at h
      obtain ⟨_, ha, rfl⟩ := Option.map_eq_some_iff.mp h
      exact .app _ (ih ha)

def steps : Nat → Term → Option Term
  | 0, t => some t
  | n+1, t => (tick t).bind (steps n)

theorem certified {n : Nat} {a b : Term} (h : steps n a = some b) : Trace n a b := by
  induction n generalizing a with
  | zero => obtain rfl := Option.some.inj h; exact .done _
  | succ n ih =>
    rw [steps] at h
    obtain ⟨_, hx, hy⟩ := Option.bind_eq_some_iff.mp h
    exact .cons (.spine (tick_ok hx)) (ih hy)

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

theorem first_duplicate : Trace 43 (program ⬝ family 1 ⬝ var 0) (var 0 ⬝ frozen 0) :=
  certified rfl

theorem after_duplicates : Trace 181 (program ⬝ family 0 ⬝ var 0) (var 0 ⬝ frozen 2) :=
  certified rfl

theorem open_input : Trace 185 (program ⬝ tricky ⬝ var 1) (var 1 ⬝ frozen 2) :=
  certified rfl

-- K = λw. y w shares the free y of tricky, and K τ is itself a redex.
-- Stop at the promised prefix, not at a common reduct.
theorem collision : Trace 185 (program ⬝ tricky ⬝ lam (var 1 ⬝ var 0))
    (lam (var 1 ⬝ var 0) ⬝ frozen 2) := certified rfl

theorem frozen_spec (k : Nat) : (frozen k).Closed ∧ Conv (frozen k) (church (k-1)) ∧
    ¬ (frozen k).Normal := by
  obtain ⟨cl, v⟩ := church_successor.iter (church_closed 0) k
  exact ⟨fun f => ⟨enum_ok.1 f, flipArgs_closed f, cl f⟩,
    (arg enumTerm ((arg flipArgs v).trans (flip_church k))).trans (enum_run k),
    fun hn => hn _ (.appR _ (.root _ _))⟩

-- On this input no amount of head reduction can replace the stored argument
-- with its β-normal form. Conversely, conversion alone cannot detect the difference.
theorem frozen_not_normalized :
    Conv (program ⬝ tricky ⬝ var 1) (var 1 ⬝ family 0) ∧
    ¬ HeadRed (program ⬝ tricky ⬝ var 1) (var 1 ⬝ family 0) := by
  have h := open_input.erase
  refine ⟨h.conv.trans (arg _ (frozen_spec 2).2.1), fun wrong => ?_⟩
  exact (frozen_spec 2).2.2 (wrong.output_unique h ▸ normal.normal 0)

def junkProgram := Bridge inner (FirstHit.D posDelta enumTerm) enumTerm

-- Invalid as a counterexample: Stress.junk proves exactly which premise fails.
theorem false_hit : Trace 67 (junkProgram ⬝ pos 0 ⬝ var 0) (var 0 ⬝ frozen 0) :=
  certified rfl

theorem junk_breaks_search : ¬ IsStorageOperator pos junkProgram := by
  intro h
  obtain ⟨τ, _, v, run⟩ := h.2 0
  have eq := (run _ (.refl _) 0 (junk.1.closed 0 0)).output_unique false_hit.erase
  rw [eq] at v
  exact Nat.zero_ne_one ((church_normalFamily.conv_iff 0 1).mp
    ((frozen_spec 0).2.1.symm.trans v))

#print axioms same_syntax
#print axioms contract_seed
#print axioms tick_ok
#print axioms certified
#print axioms first_duplicate
#print axioms after_duplicates
#print axioms open_input
#print axioms collision
#print axioms frozen_spec
#print axioms frozen_not_normalized
#print axioms false_hit
#print axioms junk_breaks_search
end Stress
