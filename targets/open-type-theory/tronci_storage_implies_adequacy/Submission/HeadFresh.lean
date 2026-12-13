import Submission.Traverse

/-! Storage implies adequacy for arbitrary branching and λ-prefixes if
each variable-headed spine omits its own head in all its arguments. -/
noncomputable section
namespace Tronci.Machine.Replay
open Term Queries Twice Expr Window Guards

def extract (O : Term) := fn 1 (val (src O (fun _ => halt)) ◇ val code ◇
  (val cell ◇ (val proxy ◇ val (supply 0) ◇ (val (v T) ◇ arg 0)) ◇
    (val cell ◇ val halt ◇ val (v T))))

theorem extract_eq {O t u : Term} (co : O.Closed) (ct : t.Closed) (free : FreeHead t)
    (cu : u.Closed) (store : ∀ θ, Conv θ t → HeadRed (O ⬝ θ ⬝ var 0) (var 0 ⬝ u)) :
    Replay.extract O ⊙ v t = Quote.text u := by
  let e := fun _ : Nat => endPt
  let b := fun i : Nat => 2*i+1
  have env : ∀ i, Sound (e i) := fun _ => .stop
  have sb : Supply 0 b := by
    constructor
    · intro i j h; unfold b at h; omega
    · intro i j _; unfold b; omega
  let H := v T ⊙ v t
  let x := paint 1 (syn e) t
  have gx : Sound (suspend 0 x H) := by
    apply Sound.raw 0 e b t H env sb free
    intro f; rw [view,sclosed ct]; exact kt _ _
  let s := [suspend 0 x H,endPt]
  have gs : GoodStack s := by
    intro i hi; simp only [s,List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with rfl|rfl; exact gx; exact .stop
  have a := paint_conv t 1 (syn e)
  rw [ct.subst] at a
  obtain ⟨p,hp⟩ := Run.of_steps (steps_of_head (store x a))
  have h := simulation u cu p _ (.src e O env) s gs
  simp only [known,co.subst,s,terms,List.map_cons,List.map_nil,suspend,endPt,values] at h
  simp only [Replay.extract,fn,apply_bind,eval0,eval,push]
  exact h hp

theorem adequate {d : Nat → Term} (hd : IsNumeralSystem d) (hs : HasStorageOperator d)
    (free : ∀ n, FreeHead (d n)) : IsAdequate d := by
  obtain ⟨O,hO⟩ := hs
  obtain ⟨co,run⟩ := (isStorageOperator_iff _ _).mp hO
  let E := fn 2 (val Quote.eq ◇ (val (Replay.extract O) ◇ arg 1) ◇
    (val (Replay.extract O) ◇ arg 0))
  apply Machine.adequate hd E
  intro m n
  obtain ⟨t,ct,ht,k⟩ := run m
  obtain ⟨u,cu,hu,l⟩ := run n
  have a := Replay.extract_eq co (hd.closed m) (free m) ct (fun θ h => k θ h _)
  have b := Replay.extract_eq co (hd.closed n) (free n) cu (fun θ h => l θ h _)
  have iff : Quote.lit t = Quote.lit u ↔ m = n := by
    constructor
    · intro eq
      have eq' := Quote.lit_inj eq
      exact (hd.conv_iff m n).mp (ht.symm.trans (eq'.symm ▸ hu))
    · intro eq; subst n
      apply congrArg Quote.lit
      exact (k _ (Conv.refl _) (var 0)).output_unique (l _ (Conv.refl _) (var 0))
  simp only [E,fn,apply_bind,eval0,eval,push,a,b,Quote.text,Quote.equal,iff]

end Tronci.Machine.Replay
