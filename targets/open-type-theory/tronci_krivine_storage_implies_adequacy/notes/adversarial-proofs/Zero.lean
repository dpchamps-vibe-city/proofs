import Submission

namespace Tronci.Review
open Machine Machine.Expr Machine.Meter Machine.Window Term

-- At width zero each trusted push overwrites the very next argument.
theorem pushZero (g a b u : V) : look 0 ⊙ g ⊙ a ⊙ b ⊙ u = a ⊙ b ⊙ g := by
  simpa only [spine, List.foldl, List.set_cons_zero] using look_eq 0 g a b [u] (by simp)

-- Independent of both the first continuation K (which would start pass B) and the bottom flag.
theorem loses_K (F x g K flag : V) : invoke ⊙ F ⊙ (look 0 ⊙ g) ⊙ x ⊙ K ⊙ flag = F ⊙ (look 0 ⊙ g) ⊙ x ⊙ g ⊙ g := by
  simp only [invoke,fn,apply_bind,eval0,eval,push,pushZero]

theorem outer (F x g : V) : trial F 0 ⊙ x ⊙ g = F ⊙ (look 0 ⊙ g) ⊙ x ⊙ g ⊙ g := by
  simp only [trial,fn,apply_bind,eval0,eval,push,post_eq,List.replicate_zero,scons,snil,loses_K]

theorem firstHit (F : V) (loadF : Loads Krivine.churchStore F) (g : V) :
    trial F 0 ⊙ v (church 0) ⊙ g = g ⊙ g ⊙ g := by
  rw [outer, loadF, Krivine.churchStore, loaded_lam, loaded_lam]
  simp only [loaded,instrument,eval,push,pushZero,count_church 0 _ _,iterV]

#print axioms firstHit
end Tronci.Review
