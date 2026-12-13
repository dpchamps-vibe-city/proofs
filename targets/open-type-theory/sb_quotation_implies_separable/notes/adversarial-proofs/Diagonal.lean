import Support.StatmanBarendregt
import Mathlib.Tactic.DeriveCountable

/- No Submission import. Simultaneously prevent any λ-enumerator of the set
   and any λ-term returning the supplied indices. A single familiar quoter
   and a single familiar separator nevertheless work on the entire family. -/
open Tronci Tronci.Term StatmanBarendregt
namespace QuotationDiagonal
open scoped Classical

deriving instance Countable for Tronci.Term

variable (e : Nat → Term)

/- Block i uses indices 2i, 2i+1. The middle numeral 3i+1 goes to the
   position where candidate e i does not give the right index. The other
   numeral is 3i iff e i misses 3i; otherwise it is 3i+2. -/
noncomputable def pos (i : Nat) : Nat :=
  if Conv (e i ⬝ church (3*i+1)) (c (2*i)) then 1 else 0

noncomputable def side (i : Nat) : Nat :=
  if ∃ k, Conv (e i ⬝ c k) (church (3*i)) then 2 else 0

noncomputable def label (n : Nat) : Nat :=
  3*(n/2) + if n%2 = pos e (n/2) then 1 else side e (n/2)

theorem bounds (i : Nat) : pos e i ≤ 1 ∧ (side e i = 0 ∨ side e i = 2) := by
  constructor
  · unfold pos; split <;> decide
  · unfold side; split <;> simp

theorem block (n : Nat) : label e n / 3 = n / 2 := by
  have := bounds e (n/2)
  unfold label
  split <;> omega

theorem distinct : Function.Injective (label e) := by
  intro m n eq
  have h : m/2 = n/2 := (block e m).symm.trans ((congrArg (· / 3) eq).trans (block e n))
  have := bounds e (n/2)
  unfold label at eq
  rw [h] at eq
  split at eq <;> split at eq <;> omega

theorem no_enum (i : Nat) : ¬ IsEnumerator (church ∘ label e) (e i) := by
  intro h
  by_cases hit : ∃ k, Conv (e i ⬝ c k) (church (3*i))
  · have hs : side e i = 2 := ite_eq_left hit
    obtain ⟨k,hk⟩ := hit
    obtain ⟨n,hn⟩ := h.2.1 k
    have eq := (church_normalFamily.conv_iff (3*i) (label e n)).mp (hk.symm.trans hn)
    have := block e n
    have b : n/2 = i := by omega
    unfold label at eq
    rw [b, hs] at eq
    split at eq <;> omega
  · have hs : side e i = 0 := ite_eq_right hit
    let n := 2*i + (1 - pos e i)
    have hp := (bounds e i).1
    have b : n/2 = i := by unfold n; omega
    have other : n%2 ≠ pos e i := by unfold n; omega
    have eq : label e n = 3*i := by simp [label, b, other, hs]
    obtain ⟨k,hk⟩ := h.2.2 n
    apply hit
    exact ⟨k, by simpa only [Function.comp_apply, eq] using hk⟩

theorem no_reader (i : Nat) : ¬ ∀ n, Conv (e i ⬝ church (label e n)) (c n) := by
  intro h
  let n := 2*i + pos e i
  have hp := (bounds e i).1
  have b : n/2 = i := by unfold n; omega
  have mid : n%2 = pos e i := by unfold n; omega
  have eq : label e n = 3*i+1 := by simp [label, b, mid]
  have hn := h n
  rw [eq] at hn
  by_cases left : Conv (e i ⬝ church (3*i+1)) (c (2*i))
  · have p : pos e i = 1 := ite_eq_left left
    have := (c_conv_iff _ _).mp (left.symm.trans hn)
    unfold n at this
    omega
  · have p : pos e i = 0 := ite_eq_right left
    exact left (by simpa only [n, p, Nat.add_zero] using hn)

theorem hostile_family : ∃ d : Nat → Term,
    IsNormalFamily d ∧ IsQuoter d churchQuoter ∧ IsSeparator d flipArgs ∧
    ¬LambdaEnumerable d ∧ ¬∃ R : Term, ∀ n, Conv (R ⬝ d n) (c n) := by
  let _ : Nonempty Term := ⟨var 0⟩
  obtain ⟨f, onto⟩ := exists_surjective_nat Term
  refine ⟨church ∘ label f,
    ⟨fun _ => church_normal _, fun _ => church_closed _, church_injective.comp (distinct f)⟩,
    ⟨church_quoter.1, fun _ => church_quoter.2 _⟩,
    ⟨flipArgs_closed, label f, distinct f, fun _ => flip_church _⟩, ?_, ?_⟩
  · rintro ⟨E,h⟩
    obtain ⟨i,rfl⟩ := onto E
    exact no_enum f i h
  · rintro ⟨R,h⟩
    obtain ⟨i,rfl⟩ := onto R
    exact no_reader f i h

#print axioms bounds
#print axioms block
#print axioms distinct
#print axioms no_enum
#print axioms no_reader
#print axioms hostile_family
end QuotationDiagonal
