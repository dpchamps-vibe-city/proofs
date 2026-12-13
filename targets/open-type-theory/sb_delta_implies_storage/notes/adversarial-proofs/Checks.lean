import Fixture

/-! Neither the submission nor its bridge lemmas are imported. Runs.lean checks the
syntax of `wrap` against the submitted Bridge by reflexivity. We use the support's
proper Church theorem but NOT isStorageOperator_iff, and count actual head steps. -/
namespace Stress
open Tronci Term StatmanBarendregt

inductive Trace : Nat → Term → Term → Prop
  | done (a : Term) : Trace 0 a a
  | cons {n : Nat} {a b c : Term} : HeadStep a b → Trace n b c → Trace (n+1) a c

variable {a b c' : Term} {r : Nat}

theorem Trace.snoc (h : Trace r a b) (e : HeadStep b c') : Trace (r+1) a c' := by
  induction h with
  | done => exact .cons e (.done _)
  | cons k _ ih => exact .cons k (ih e)

theorem Trace.erase (h : Trace r a b) : HeadRed a b := by
  induction h with
  | done => exact .refl
  | cons k _ ih => exact .head k ih

theorem Trace.map (h : Trace r a b) (σ : Nat → Term) : Trace r (a.subst σ) (b.subst σ) := by
  induction h with
  | done => exact .done _
  | cons k _ ih => exact .cons (k.subst σ) ih

theorem measure (h : HeadRed a b) : ∃ r, Trace r a b := by
  induction h with
  | refl => exact ⟨0, .done _⟩
  | tail _ e ih => obtain ⟨_, hr⟩ := ih; exact ⟨_, hr.snoc e⟩

def replace (f : Nat) (C : Term) (j : Nat) := if j = f then C else var j

-- Preserve the *same* length, even when C shares variables with X. Keep the
-- substitution on u explicit: the mutant below shows why it cannot be dropped.
theorem plug {O X u : Term} {f : Nat} (ho : O.Closed) (hf : X.Fresh f)
    (h : HeadRed (O ⬝ X ⬝ var f) (var f ⬝ u)) :
    ∃ r, ∀ C, Trace r (O ⬝ X ⬝ C) (C ⬝ u.subst (replace f C)) := by
  obtain ⟨r, t⟩ := measure h
  refine ⟨r, fun C => ?_⟩
  have fixX : X.subst (replace f C) = X :=
    subst_eq_self _ _ fun j hj => ite_eq_right (fun e : j = f => hj (e.symm ▸ hf))
  have hit : replace f C f = C := ite_eq_left rfl
  simpa only [Term.subst, ho.subst, fixX, hit] using t.map (replace f C)

def input (D θ : Term) := flipArgs ⬝ (D ⬝ θ)
def payload (E u : Term) := E ⬝ (flipArgs ⬝ u)
def cont (E K : Term) := lam (K.rename Nat.succ ⬝ payload E (var 0))
def wrap (O D E : Term) := lam (lam (O ⬝ input D (var 1) ⬝ cont E (var 0)))

-- No assumptions on θ, K or u. Exactly two head contractions before and
-- one after the inner trace, including both cancellations of a protecting shift.
theorem splice {O D E θ K u : Term} (ho : O.Closed) (hd : D.Closed) (he : E.Closed)
    (h : Trace r (O ⬝ input D θ ⬝ cont E K) (cont E K ⬝ u)) :
    Trace (r+3) (wrap O D E ⬝ θ ⬝ K) (K ⬝ payload E u) := by
  have e : HeadStep (cont E K ⬝ u) (K ⬝ payload E u) := by
    simpa only [cont, payload, inst, Term.subst, single, subst_rename, subst_id,
      he.subst, flipArgs_closed.subst] using
      HeadStep.spine (SpineStep.root (K.rename Nat.succ ⬝ payload E (var 0)) u)
  refine .cons (.spine (.app K (.root _ _))) (.cons (.spine (.root _ _)) ?_)
  simpa only [input, cont, payload, inst, Term.subst, up, single, rename, subst_rename,
    subst_id, flipArgs_closed.subst, ho.subst, hd.subst, he.subst] using h.snoc e

def ExactAt (W E t : Term) (k : Nat) : Prop :=
  ∃ u, u.Closed ∧ Conv u (church k) ∧ (payload E u).Closed ∧ Conv (payload E u) t ∧
    ¬ (payload E u).Normal ∧
    ∀ θ, Conv θ t → ∃ r, ∀ K, Trace (r+3) (W ⬝ θ ⬝ K) (K ⬝ payload E u)

-- Local: a single round trip at t suffices. No choice of label after seeing θ.
theorem fixed {O D E t : Term} {k : Nat} (hO : IsStorageOperator church O)
    (hd : D.Closed) (he : E.Closed) (out : Conv (D ⬝ t) (c k)) (back : Conv (E ⬝ c k) t) :
    ExactAt (wrap O D E) E t k := by
  obtain ⟨u, cu, vu, run⟩ := hO.2 k
  refine ⟨u, cu, vu, fun f => ⟨he f, flipArgs_closed f, cu f⟩,
    (arg E ((arg flipArgs vu).trans (flip_church k))).trans back,
    fun hn => hn _ (.appR E (.root _ _)), fun θ hθ => ?_⟩
  have hx : Conv (input D θ) (church k) :=
    (arg flipArgs ((arg D hθ).trans out)).trans (flip_c k)
  obtain ⟨f, hf⟩ := (input D θ).exists_fresh
  obtain ⟨r, hr⟩ := plug hO.1 hf (run _ hx f hf)
  refine ⟨r, fun K => splice hO.1 hd he ?_⟩
  simpa only [cu.subst] using hr (cont E K)

-- A one-step β-expansion of the inner operator: never normalize the seed!
def mutant := wrap Krivine.churchStore late enumTerm

theorem positive : ∃ W, Beta mutant W ∧ IsStorageOperator family W ∧
    (∀ n, ExactAt W enumTerm (family n) (swap n + 1)) ∧
    ¬ HeadRed (W ⬝ tricky ⬝ var 1) (var 1 ⬝ family 0) := by
  obtain ⟨O, hO, step⟩ := Krivine.churchStore_expands_proper
  have ok (n : Nat) : ExactAt (wrap O late enumTerm) enumTerm (family n) (swap n + 1) :=
    fixed hO late_closed enum_ok.1 (late_run n) (enum_run _)
  refine ⟨_, .lam (.lam (.appL _ (.appL _ step))), ⟨?_, ?_⟩, ok, ?_⟩
  · intro f
    exact ⟨⟨hO.1 _, flipArgs_closed _, late_closed _, by simp [Fresh]⟩,
      by simp [cont, rename, payload, Fresh, enum_ok.1 _, flipArgs_closed _]⟩
  · intro n
    obtain ⟨u, _, _, cu, vu, _, run⟩ := ok n
    refine ⟨_, cu, vu, fun θ hθ f _ => ?_⟩
    obtain ⟨_, rθ⟩ := run θ hθ
    exact (rθ (var f)).erase
  · obtain ⟨u, _, _, _, _, notNormal, run⟩ := ok 0
    obtain ⟨_, rθ⟩ := run tricky trap.2.2.2.1
    intro h
    exact notNormal (h.output_unique (rθ (var 1)).erase ▸ normal.normal 0)

-- For family 1 = Church 0 the later index is 1. The seed carries BOTH
-- the presentation and the continuation all the way to the frozen argument.
def leaked (θ K : Term) := payload enumTerm (churchSucc ⬝
    (lam (church 0) ⬝ (input late θ ⬝ cont enumTerm K)))

theorem mutant_run {θ : Term} (hc : θ.Closed) (hv : Conv θ (family 1)) (K : Term) :
    HeadRed (mutant ⬝ θ ⬝ K) (K ⬝ leaked θ K) := by
  have cx : (input late θ).Closed := fun f => ⟨flipArgs_closed f, late_closed f, hc f⟩
  have hx : Conv (input late θ) (church 1) :=
    (arg flipArgs ((arg late hv).trans (late_run 1))).trans (flip_c 1)
  have co := Krivine.churchStore_krivine.1
  obtain ⟨r, run⟩ := plug co (cx 0) (Krivine.churchStore_run hx 0)
  apply Trace.erase (r := r+3)
  apply splice co late_closed enum_ok.1
  simpa only [iter, Term.subst, cx.subst, church_successor.1.subst,
    (church_closed 0).subst, replace, ite_true] using run (cont enumTerm K)

theorem fake_payload (θ K : Term) : Conv (leaked θ K) (family 1) := by
  have v : Conv (lam (church 0) ⬝ (input late θ ⬝ cont enumTerm K)) (church 0) :=
    (Beta.root _ _).conv
  exact (arg enumTerm ((arg flipArgs ((arg churchSucc v).trans (church_successor.2 0))).trans
    (flip_church 1))).trans (enum_run 1)

theorem not_proper : ¬ IsStorageOperator family mutant := by
  intro h
  obtain ⟨τ, closed, _, run⟩ := h.2 1
  have hc := normal.closed 1
  have eq := (run _ (.refl _) 0 (hc 0)).output_unique (mutant_run hc (.refl _) (var 0))
  rw [eq] at closed
  exact (closed 0).2.2.2.2.2.1 rfl

-- Still fails if the common payload is allowed to be open. Both presentations
-- are closed and convertible and the continuation is identical in both tests.
def other := lam (church 0) ⬝ i

theorem no_common_payload : ¬ ∃ τ,
    HeadRed (mutant ⬝ family 1 ⬝ var 0) (var 0 ⬝ τ) ∧
    HeadRed (mutant ⬝ other ⬝ var 0) (var 0 ⬝ τ) := by
  have hc : other.Closed := by simp [other, i, church, iter, Closed, Fresh]
  have hv : Conv other (family 1) := (Beta.root _ _).conv
  rintro ⟨τ, h1, h2⟩
  have a := (mutant_run (normal.closed 1) (.refl _) (var 0)).output_unique h1
  have b := h2.output_unique (mutant_run hc hv (var 0))
  have eq := a.trans b
  simp [leaked, payload, input, family, swap, church, other] at eq

#print axioms Trace.erase
#print axioms plug
#print axioms splice
#print axioms fixed
#print axioms positive
#print axioms mutant_run
#print axioms fake_payload
#print axioms not_proper
#print axioms no_common_payload
end Stress
