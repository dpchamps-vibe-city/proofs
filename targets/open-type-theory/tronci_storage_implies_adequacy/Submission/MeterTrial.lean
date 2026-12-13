import Submission.MeterSim

/-! The data argument is native in the first trial, but the *exact*
stored result passed to the second trial is built entirely by trusted
code, except for possible gate replacements. -/
noncomputable section
namespace Tronci.Machine.Meter
open Term Queries Twice Guards Window Expr

def Loads (O : Term) (F : V) := ∀ a, F ⊙ a = loaded a O (fun _ => v I)
def invoke := fn 4 (arg 2 ◇ (arg 2 ◇ (arg 3 ◇ arg 2) ◇ arg 1) ◇ arg 0)
def finish (w : Nat) := v T ⊙ Window.ignore w
def again := fn 4 (val invoke ◇ arg 3 ◇ arg 2 ◇ arg 0 ◇ arg 1)
def next (F : V) (w : Nat) (g : V) := again ⊙ F ⊙ (look w ⊙ g) ⊙ finish w

def blank (p w : Nat) : Bottom p w := ⟨false,by simp,fun _ => List.replicate w (v I),by simp⟩

def trial (F : V) (w : Nat) := fn 2 (val (post (v (church w) :: List.replicate w (v I))) ◇
  (val invoke ◇ val F ◇ (val (look w) ◇ arg 0) ◇ arg 1 ◇
    (val again ◇ val F ◇ (val (look w) ◇ arg 0) ◇ val (finish w))))

theorem succ_eq (n) : v churchSucc ⊙ v (church n) = v (church (n+1)) :=
  veq.mpr (church_successor.2 n)

theorem numbers : Family (fun w => v (church w)) := by
  have h : (fun w => v (church w)) = iterV (v (church 0)) (v churchSucc) := by
    funext w
    induction w with
    | zero => rfl
    | succ w ih => rw [iterV,← ih,succ_eq]
  rw [h]; exact (Family.const _).repeatV (Family.const _)

theorem trials (F : V) : Family (trial F) := by
  have ps : Family (fun w => post (v (church w) :: List.replicate w (v I))) := by
    have empty (w) : post (List.replicate w (v I)) = iterV (post []) (Family.addPost ⊙ v I) w := by
      simpa using Family.post_iter w (v I) []
    simp only [← Family.addPost_eq,empty]
    exact ((Family.const _).ap numbers).ap ((Family.const _).repeatV (Family.const _))
  have lk : Family look := by
    unfold look; apply Family.build
    refine .both (.both (.value Family.gathered) ?_) ?_
    all_goals repeat' first | apply Family.Uniform.both | exact Family.Uniform.index _ |
      exact Family.Uniform.value (Family.const _)
  have ender : Family finish := by
    unfold finish Window.ignore; apply Family.ap (Family.const _); apply Family.build
    refine .both (.both (.value Family.gathered) ?_) (.value (Family.const _))
    exact .both (.value (Family.const _)) (.index _)
  unfold trial; apply Family.build
  repeat' first | apply Family.Uniform.both | exact Family.Uniform.index _ |
    exact Family.Uniform.value ps | exact Family.Uniform.value lk | exact Family.Uniform.value ender |
    exact Family.Uniform.value (Family.const _)

variable {O u : Term} {p w : Nat} {dirty : Prop} {f : V → V} {F : V}

theorem call (co : O.Closed) (loadF : Loads O F) (a : Port) (ga : Alive p w dirty f a)
    (b : Bottom p w) (r : HeadRed (O ⬝ a.x ⬝ var 0) (var 0 ⬝ u))
    (bd : Bound (p+1) (O ⬝ a.x ⬝ var 0)) :
    Result dirty f u (O ⬝ a.x ⬝ var 0) b
      (fun g => spine (invoke ⊙ F ⊙ (look w ⊙ g) ⊙ a.a g ⊙ f g) (b.slots g)) := by
  let e : Nat → Port := fun _ => ⟨var 0,fun _ => v I⟩
  let j := src w e O
  have gj : Alive p w dirty f j := .prog e O (fun i h => (h (co i)).elim)
  have xj : j.x = O := co.subst _
  let k : Port := ⟨O ⬝ a.x,fun g => look w ⊙ g ⊙ j.a g ⊙ a.a g⟩
  let l : Port := ⟨O ⬝ a.x ⬝ var 0,fun g => look w ⊙ g ⊙ k.a g ⊙ f g⟩
  obtain ⟨n,rn⟩ := Run.of_steps (steps_of_head r)
  have sk : Simulates p w dirty f u n k := pushing a ga (j := j) (by rw [xj])
    (fun g => rfl) (simulation n j gj)
  have sl : Simulates p w dirty f u n l := pushing _ .halt (j := k) rfl (fun _ => rfl) sk
  have eq : (fun g => spine (invoke ⊙ F ⊙ (look w ⊙ g) ⊙ a.a g ⊙ f g) (b.slots g)) =
      (fun g => spine (l.a g) (whole [] b g)) := by
    funext g; simp only [invoke,fn,apply_bind,eval0,eval,push,loadF _]; rfl
  rw [eq]
  exact sl [] b (by simp [SafeStack]) (by simp [FitsStack]) rn bd

def Outcome (p w : Nat) (M : V) :=
  (p ≤ w ∧ ∀ g, M ⊙ g = v (church w)) ∨ Hit p w (M ⊙ ·)

theorem two (co : O.Closed) (loadF : Loads O F) {t : Term} (ct : t.Closed) (cu : u.Closed)
    (r : HeadRed (initial O t) (var 0 ⬝ u)) (bd : Bound (p+1) (initial O t))
    (s : HeadRed (O ⬝ u ⬝ var 0) (var 0 ⬝ u)) (bs : Bound p (O ⬝ u ⬝ var 0))
    (least : ∀ k, Bound k (O ⬝ u ⬝ var 0) → p ≤ k) (w : Nat) :
    Outcome p w (trial F w ⊙ v t) := by
  let f := next F w
  let e : Nat → Port := fun _ => ⟨var 0,f⟩
  let a := foreign e t
  have ga : Alive p w True f a := .raw _ _ trivial (fun _ => .halt)
  let M := trial F w ⊙ v t
  have first : Result True f u (initial O t) (blank p w) (M ⊙ ·) := by
    have h := call co loadF _ ga (blank p w) r bd
    refine h.pre (fun g => ?_) (fun k => ⟨k,fun _ => id⟩)
    simp only [M,trial,fn,apply_bind,eval0,eval,push,post_eq,a,foreign,sclosed ct]; rfl
  rcases first with h|⟨i,c,gi,xi,_,m⟩
  · exact .inr h
  have gi' := gi.clean (xi.symm ▸ cu) (fun _ => finish w)
  have second : Result False (fun _ => finish w) u (O ⬝ u ⬝ var 0) c (M ⊙ ·) := by
    have a' : HeadRed (O ⬝ i.x ⬝ var 0) (var 0 ⬝ u) := by rw [xi]; exact s
    have b' : Bound (p+1) (O ⬝ i.x ⬝ var 0) := by
      rw [xi]; exact fun y e => Nat.le_succ_of_le (bs y e)
    have h := call co loadF _ gi' c a' b'
    rw [xi] at h
    refine h.pre (fun g => ?_) (fun k => ⟨k,fun _ => id⟩)
    apply (m g).trans; simp only [f,next,again,fn,apply_bind,eval0,eval,push]
  rcases second with h|⟨j,d,_,_,ok,out⟩
  · exact .inr h
  have eq (g : V) : M ⊙ g = if d.hit then g else v (church w) := by
    apply (out g).trans
    simp only [finish,kt,Bottom.slots,scons]
    simpa only [d.len] using ignore_eq (if d.hit then g else v (church w)) (d.junk g)
  cases h : d.hit with
  | false => exact .inl ⟨least w ((ok h).2 id),fun g => by rw [eq,h]; rfl⟩
  | true => exact .inr ⟨d.small h,0,Nat.zero_le _,fun g => ⟨[],rfl,by simpa [h] using eq g⟩⟩

end Tronci.Machine.Meter
