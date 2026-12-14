import Support.Tronci

/-! A free tag on a β-expansion, shared by the query and paint simulations. -/

namespace Tronci.Queries
open Term

def tag (t : Term) (i : Nat) := lam (t.rename Nat.succ) ⬝ var i

theorem tag_conv (t : Term) (i : Nat) : Conv (tag t i) t := by
  unfold tag
  have h := (Beta.root (t.rename Nat.succ) (var i)).conv
  rwa [inst_shift] at h

theorem sh_ren (t : Term) (ρ : Nat → Nat) :
    (t.rename Nat.succ).rename (upRen ρ) = (t.rename ρ).rename Nat.succ := by
  rw [rename_rename, rename_rename]; rfl

theorem sh_sub (t : Term) (σ : Nat → Term) :
    (t.rename Nat.succ).subst (up σ) = (t.subst σ).rename Nat.succ := by
  rw [subst_rename, rename_subst]; rfl

theorem tag_ren (t : Term) (i : Nat) (ρ : Nat → Nat) :
    (tag t i).rename ρ = tag (t.rename ρ) (ρ i) := by
  simp only [tag, rename, sh_ren]

end Tronci.Queries
