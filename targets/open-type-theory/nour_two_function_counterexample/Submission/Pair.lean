import Support.Nour

/-! The effective three-map lemma of catalogue #17, with Sierpiński's words. -/
namespace Nour

theorem weave_even (a b : ℕ → ℕ) (n : ℕ) : weave a b (2*n) = a n := by
  rw [weave, ite_eq_left (by omega), show 2*n / 2 = n by omega]

theorem weave_odd (a b : ℕ → ℕ) (n : ℕ) : weave a b (2*n+1) = b n := by
  rw [weave, ite_eq_right (by omega), show (2*n+1) / 2 = n by omega]

theorem g_eight (n : ℕ) : g (8*n) = 2*n+1 := by
  rw [g, show 8*n = 2*(2*(2*n)) by omega, weave_even, weave_even, weave_even]; rfl

theorem g_odd (n : ℕ) : g (2*n+1) = n+1 := weave_odd _ _ n

theorem g_two (n : ℕ) : g (4*n+2) = n-1 := by
  rw [g, show 4*n+2 = 2*(2*n+1) by omega, weave_even, weave_odd]

theorem g_four (n : ℕ) : g (8*n+4) = numericZero n := by
  rw [g, show 8*n+4 = 2*(2*(2*n+1)) by omega, weave_even, weave_even, weave_odd]

theorem prim_f : Primrec f := Primrec.nat_mul.comp (.const 2) .id

private theorem prim_weave {a b : ℕ → ℕ} (ha : Primrec a) (hb : Primrec b) :
    Primrec (weave a b) := by
  have half : Primrec (fun n : ℕ => n / 2) := Primrec.nat_div.comp .id (.const 2)
  exact Primrec.ite (Primrec.eq.comp (Primrec.nat_mod.comp .id (.const 2)) (.const 0))
    (ha.comp half) (hb.comp half)

theorem prim_g : Primrec g := by
  have hz : Primrec numericZero := Primrec.ite (Primrec.eq.comp .id (.const 0)) (.const 0) (.const 1)
  exact prim_weave (prim_weave (prim_weave (Primrec.succ.comp prim_f) hz)
    (Primrec.nat_sub.comp .id (.const 1))) Primrec.succ

/-- Common suffix of all three composition words. -/
def t := g ∘ f ∘ f ∘ f

theorem t_eq (n : ℕ) : t n = 2*n+1 := by
  change g (2*(2*(2*n))) = _
  rw [show 2*(2*(2*n)) = 8*n by omega, g_eight]

theorem word_succ : g ∘ t = Nat.succ := by
  funext n; rw [Function.comp_apply, t_eq, g_odd]

theorem word_pred : g ∘ f ∘ t = fun n => n-1 := by
  funext n
  simp only [Function.comp_apply, t_eq, f]
  rw [show 2*(2*n+1) = 4*n+2 by omega, g_two]

theorem word_zero : g ∘ f ∘ f ∘ t = numericZero := by
  funext n
  simp only [Function.comp_apply, t_eq, f]
  rw [show 2*(2*(2*n+1)) = 8*n+4 by omega, g_four]

end Nour
