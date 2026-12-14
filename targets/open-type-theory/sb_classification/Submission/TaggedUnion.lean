import Support.StatmanBarendregt
import Submission.Basic
import Submission.Church

/-!
# A tagged union of normal families

A discriminator restricts to the left summand. An enumerator projects to the
right summand by sending the entire left summand to the first right element.
These two operations need no way of computing the original family indices.
-/

namespace SBProfiles
open Tronci Tronci.Term StatmanBarendregt

/-- Statman–Barendregt, Def. 1(v). Both components are written under the binder. -/
private def pair (t x : Term) : Term := lam (var 0 ⬝ t ⬝ x)

def union (a b : Nat → Term) (k : Nat) : Term :=
  if k % 2 = 0 then pair T (a (k / 2)) else pair F (b (k / 2))

variable {a b : Nat → Term}

private theorem even (n : Nat) : union a b (2 * n) = pair T (a n) := by
  rw [union, ite_eq_left (by omega), show 2 * n / 2 = n by omega]

private theorem odd (n : Nat) : union a b (2 * n + 1) = pair F (b n) := by
  rw [union, ite_eq_right (by omega), show (2 * n + 1) / 2 = n by omega]

private theorem parity (k : Nat) : ∃ n, k = 2 * n ∨ k = 2 * n + 1 :=
  ⟨k / 2, by omega⟩

private theorem even_eq {m n : Nat} : 2 * m = 2 * n ↔ m = n := by omega

private theorem pair_normal (i : Nat) {x : Term} (hx : x.Normal) :
    (pair (lam (lam (var i))) x).Normal := by
  intro _ h
  cases h with | lam h => cases h with
    | appR _ e => exact hx _ e
    | appL _ e => cases e with
      | appL _ k => cases k
      | appR _ k => cases k with | lam k => cases k with | lam k => cases k

theorem union_normal (ha : IsNormalFamily a) (hb : IsNormalFamily b) :
    IsNormalFamily (union a b) := by
  constructor
  · intro k
    obtain ⟨n, rfl | rfl⟩ := parity k
    · rw [even]; exact pair_normal 1 (ha.normal n)
    · rw [odd]; exact pair_normal 0 (hb.normal n)
  · intro k f
    obtain ⟨n, rfl | rfl⟩ := parity k
    · rw [even]; exact ⟨⟨Nat.zero_ne_add_one f, Machine.tc _⟩, ha.closed n _⟩
    · rw [odd]; exact ⟨⟨Nat.zero_ne_add_one f, Machine.fc _⟩, hb.closed n _⟩
  · intro i j
    obtain ⟨m, rfl | rfl⟩ := parity i <;> obtain ⟨n, rfl | rfl⟩ := parity j <;>
      simp [even, odd, even_eq, pair, T, F, ha.distinct.eq_iff, hb.distinct.eq_iff]

/-- Restrict `Δ` via `λx y. Δ ⟨T,x⟩ ⟨T,y⟩`. -/
theorem delta_left (ha : IsNormalFamily a) (h : ∃ Δ, IsDiscriminator (union a b) Δ) :
    ∃ Δ, IsDiscriminator a Δ := by
  obtain ⟨Δ, hc, test⟩ := h
  let D := lam (lam (Δ ⬝ pair T (var 2) ⬝ pair T (var 1)))
  refine ⟨D, ?_, fun m n => ?_⟩
  · simp [D, pair, T, Closed, Fresh, hc _]
  · apply Conv.trans (Queries.toHead (Storage.beta₂ _ _ _)).conv
    simpa only [even, even_eq, pair, subst, up, Storage.args, hc.subst, Machine.tc.subst,
      (ha.closed m).rename, (ha.closed n).rename] using test (2 * m) (2 * n)

/-- Postcompose with `λp. p (λt y. t b₀ y)`. Left outputs give repeats of `b₀`,
not junk, while every right output still occurs at its original position. -/
theorem enumerable_right (ha : IsNormalFamily a) (hb : IsNormalFamily b)
    (h : LambdaEnumerable (union a b)) : LambdaEnumerable b := by
  obtain ⟨E, hc, into, onto⟩ := h
  let select := lam (lam (var 1 ⬝ b 0 ⬝ var 0))
  have cs : select.Closed := by simp [select, Closed, Fresh, hb.closed 0 _]
  let G := lam (E ⬝ var 0 ⬝ select)
  have run {k : Nat} {t x : Term} (ht : t.Closed) (hx : x.Closed)
      (e : Conv (E ⬝ c k) (pair t x)) : Conv (G ⬝ c k) (t ⬝ b 0 ⬝ x) := by
    apply Conv.trans (Beta.root _ _).conv
    simp only [inst, subst, single, hc.subst, cs.subst]
    apply Conv.trans (Machine.l e select)
    apply Conv.trans (Beta.root _ _).conv
    simp only [inst, subst, single, ht.subst, hx.subst]
    simpa only [select, subst, Storage.args, (hb.closed 0).subst] using
      (Queries.toHead (Storage.beta₂ (var 1 ⬝ b 0 ⬝ var 0) t x)).conv
  have right (n k : Nat) (e : Conv (E ⬝ c k) (union a b (2 * n + 1))) :
      Conv (G ⬝ c k) (b n) := by
    rw [odd] at e
    exact (run Machine.fc (hb.closed n) e).trans (Machine.no _ _)
  refine ⟨G, fun i => ⟨⟨hc _, Nat.zero_ne_add_one i⟩, cs _⟩, fun k => ?_, fun n => ?_⟩
  · obtain ⟨i, e⟩ := into k
    obtain ⟨n, rfl | rfl⟩ := parity i
    · rw [even] at e
      exact ⟨0, (run Machine.tc (ha.closed n) e).trans (Machine.yes _ _)⟩
    · exact ⟨n, right n k e⟩
  · obtain ⟨k, e⟩ := onto (2 * n + 1)
    exact ⟨k, right n k e⟩

end SBProfiles
