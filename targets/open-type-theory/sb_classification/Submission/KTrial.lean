import Submission.KSim

/-! Both passes use precisely the trial term of `MeterTrial`. Pass B
can receive an open argument, and its result need not agree with A's. -/
noncomputable section
namespace Tronci.Machine.KRead
open Term Queries Window Meter Expr Relation

theorem paint_congr (t : Term) (i : Nat) (σ ξ : Nat → Term)
    (e : ∀ j, ¬t.Fresh j → σ j = ξ j) : paint i σ t = paint i ξ t := by
  induction t generalizing i σ ξ with
  | var j => rw [paint,paint,e _ (fun h => h rfl)]
  | app _ _ ih ik =>
    rw [paint,paint,ih _ _ ξ (fun j h => e j (fun z => h z.1)),
      ik _ _ ξ (fun j h => e j (fun z => h z.2))]
  | lam _ ih =>
    rw [paint,paint,ih _ _ (up ξ)]
    rintro (_|j) h; rfl; rw [up,up,e j h]

/-- Use identity environments in `Sim.box`: it is the *normal form*,
not the second presentation, whose closedness we exploit. -/
theorem boundA {t u O : Term} {p : Nat} (nt : t.Normal) (ct : t.Closed) (c : Conv u t)
    (b : Bound p (O ⬝ u ⬝ var 0)) : Bound (p+1) (initial O t) := by
  have a := Sim.box (i := 1) (StdRed.of_conv c nt) (σ := var) (ξ := var) (fun k => Sim.var 1 k)
  rw [subst_id,paint_congr t 1 var (syn (fun _ => endSlot)) (fun j h => (h (ct j)).elim)] at a
  have start : Sim 1 (initial O t) (O ⬝ u ⬝ var 0) := .app (.app (.same _ _) a) (.var _ _)
  intro y e
  suffices ∃ z, Steps (O ⬝ u ⬝ var 0) z ∧ Sim 1 y z by
    obtain ⟨z,h,k⟩ := this
    exact Nat.le_trans (painted_height k) (Nat.succ_le_succ (b _ h))
  induction e with
  | refl => exact ⟨_,.refl,start⟩
  | tail _ s ih =>
    obtain ⟨z,h,k⟩ := ih
    obtain ⟨v,l,m⟩ := k.step s
    exact ⟨_,h.trans l,m⟩

variable {O u : Term} {p w : Nat} {dirty : Prop} {f : V → V} {F : V}

theorem stage (co : O.Closed) (loadF : Loads O F) (a : Port) (ga : Safe p w dirty f a)
    (b : Bottom p w) (r : HeadRed (O ⬝ a.x ⬝ var 0) (var 0 ⬝ u))
    (bd : Bound (p+1) (O ⬝ a.x ⬝ var 0)) :
    End dirty f u (O ⬝ a.x ⬝ var 0) b
      (fun g => spine (invoke ⊙ F ⊙ (look w ⊙ g) ⊙ a.a g ⊙ f g) (b.slots g)) := by
  let base : Nat → Port := fun _ => ⟨var 0,f⟩
  -- The loader defaults to I; compile that constant as a safe closure.
  let e : Nat → Port := fun _ => src w base I
  let j := src w e O
  have gj : Safe p w dirty f j := .prog e O (fun _ => .prog base I (fun _ => .halt))
  have xj : j.x = O := co.subst _
  let k : Port := ⟨O ⬝ a.x,fun g => look w ⊙ g ⊙ j.a g ⊙ a.a g⟩
  let l : Port := ⟨O ⬝ a.x ⬝ var 0,fun g => look w ⊙ g ⊙ k.a g ⊙ f g⟩
  obtain ⟨n,rn⟩ := Run.of_steps (steps_of_head r)
  have sk : Simulates p w dirty f u n k := pushSlot a ga (j := j) (by rw [xj])
    (fun g => rfl) (measure n j gj)
  have sl : Simulates p w dirty f u n l := pushSlot _ .halt (j := k) rfl (fun _ => rfl) sk
  have eq : (fun g => spine (invoke ⊙ F ⊙ (look w ⊙ g) ⊙ a.a g ⊙ f g) (b.slots g)) =
      (fun g => spine (l.a g) (whole [] b g)) := by
    funext g; simp only [invoke,fn,apply_bind,eval0,eval,push,loadF _]
    rfl
  rw [eq]
  exact sl [] b (by simp [Good]) (by simp [FitsStack]) rn bd

theorem passes (co : O.Closed) (loadF : Loads O F) {t x y : Term} (ct : t.Closed)
    (cut : Strip 0 x u) (r : HeadRed (initial O t) (var 0 ⬝ x)) (bd : Bound (p+1) (initial O t))
    (s : HeadRed (O ⬝ u ⬝ var 0) (var 0 ⬝ y)) (bs : Bound p (O ⬝ u ⬝ var 0))
    (least : ∀ k, Bound k (O ⬝ u ⬝ var 0) → p ≤ k) (w : Nat) :
    Outcome p w (trial F w ⊙ v t) := by
  let f := next F w
  let e : Nat → Port := fun _ => ⟨var 0,f⟩
  let a := foreign e t
  have ga : Safe p w True f a := .raw _ _ trivial (fun _ => .halt)
  let M := trial F w ⊙ v t
  have first : End True f x (initial O t) (blank p w) (M ⊙ ·) := by
    have h := stage co loadF _ ga (blank p w) r bd
    refine h.pre (fun g => ?_) (fun k => ⟨k,fun _ => id⟩)
    simp only [M,trial,fn,apply_bind,eval0,eval,push,post_eq,a,foreign,sclosed ct]; rfl
  rcases first with h|⟨i,c,gi,xi,_,m⟩
  · exact .inr h
  obtain ⟨j,erased,unchanged,gj⟩ := gi.erase (fun _ => finish w)
  rw [xi] at erased
  have xj := erased.unique cut
  have second : End False (fun _ => finish w) y (O ⬝ u ⬝ var 0) c (M ⊙ ·) := by
    have a' : HeadRed (O ⬝ j.x ⬝ var 0) (var 0 ⬝ y) := by rw [xj]; exact s
    have b' : Bound (p+1) (O ⬝ j.x ⬝ var 0) := by
      rw [xj]; exact fun y e => Nat.le_succ_of_le (bs y e)
    have h := stage co loadF _ gj c a' b'
    rw [xj,unchanged] at h
    refine h.pre (fun g => ?_) (fun k => ⟨k,fun _ => id⟩)
    apply (m g).trans; simp only [f,next,again,fn,apply_bind,eval0,eval,push]
  rcases second with h|⟨_,d,_,_,ok,out⟩
  · exact .inr h
  have eq (g : V) : M ⊙ g = if d.hit then g else v (church w) := by
    apply (out g).trans
    simp only [finish,kt,Bottom.slots,scons]
    simpa only [d.len] using ignore_eq (if d.hit then g else v (church w)) (d.junk g)
  cases h : d.hit with
  | false => exact .inl ⟨least w ((ok h).2 id),fun g => by rw [eq,h]; rfl⟩
  | true => exact .inr ⟨d.small h,0,Nat.zero_le _,fun g => ⟨[],rfl,by simpa [h] using eq g⟩⟩
end Tronci.Machine.KRead
