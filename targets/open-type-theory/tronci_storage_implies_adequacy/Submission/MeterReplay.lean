import Submission.MeterTrial

/-! A gate need not recognize any of the arguments which follow it.
Recursive search at the next width supplies a bound for a replay of the
current trial. The replay measures the number of arguments at the first
hit, so the original gate can discard exactly that many. -/
noncomputable section
namespace Tronci.Machine.Meter
open Term Queries Twice Guards Window Expr

def byTwo := fn 1 (val (v churchSucc) ◇ (val (v churchSucc) ◇ arg 0))
def room := fn 1 (arg 0 ◇ val (v (church 2)) ◇ val byTwo)

theorem room_eq (b : Nat) : room ⊙ v (church b) = v (church (2*b+2)) := by
  simp only [room,fn,apply_bind,eval0,eval,push,count_church b _ _]
  induction b with
  | zero => rfl
  | succ b ih =>
    rw [iterV,ih]
    simp only [byTwo,fn,apply_bind,eval0,eval,push,succ_eq]
    rw [show 2*(b+1)+2 = 2*b+2+1+1 by omega]

/-- The first dummy slot compensates for `count` starting at one. -/
def discard := fn 2 (val count ◇ arg 1 ◇ (val (v T) ◇ arg 0) ◇ val (v I) ◇ val (v I))

theorem discard_eq (x : V) (l r : List V) (eq : l.length = r.length) :
    spine (discard ⊙ stack l ⊙ x) r = x := by
  simp only [discard,fn,apply_bind,eval0,eval,push,count_eq,eq]
  exact (gather_eq (v I :: r) (v T ⊙ x) (v I)).trans (kt _ _)

def replay (S P : V) := fn 2 (val discard ◇
  (val P ◇ (val room ◇ arg 0) ◇ (arg 1 ◇ (val S ◇ (val room ◇ arg 0) ◇ val (v I))) ◇
    val right) ◇ arg 0)

theorem gate : ∃ G : V, ∀ (p w b : Nat) (M : V), Hit p w (M ⊙ ·) → p ≤ b →
    M ⊙ (G ⊙ M ⊙ v (church b)) = v (church b) := by
  obtain ⟨S,hs⟩ := Family.selector
  obtain ⟨P,hp⟩ := Family.padding
  refine ⟨replay S P,?_⟩
  rintro p w b M ⟨le,k,hk,h⟩ big
  let n := 2*b+2
  let x := v (church b)
  obtain ⟨r,lr,er⟩ := h (replay S P ⊙ M ⊙ x)
  obtain ⟨l,ll,el⟩ := h (sel n ⊙ v I)
  have rd : Ready n l := by intro i hi a; unfold n at a; omega
  have run' : spine (spine (sel n ⊙ v I) l) (pad n) ⊙ right = stack l := by
    have a := Window.run n (v I) l [] rd
    simp only [List.map_nil,List.append_nil,scat] at a
    rw [a,snd]
  apply er.trans
  have e : replay S P ⊙ M ⊙ x = discard ⊙ stack l ⊙ x := by
    change replay S P ⊙ M ⊙ v (church b) = _
    have sc := hs n _ (count_church n)
    have pc := hp n _ (count_church n)
    simp only [replay,fn,apply_bind,eval0,eval,push,room_eq,show 2*b+2 = n from rfl,sc,pc,
      post_eq,el,run']
    rfl
  rw [e]; exact discard_eq x l r (ll.trans lr.symm)

-- R m w = trial(w,m) (G trial(w,m) (R m (succ w))).
def repeatTrial (A G : V) := fix (fn 3
  (val A ◇ arg 0 ◇ arg 1 ◇ (val G ◇ (val A ◇ arg 0 ◇ arg 1) ◇
    (arg 2 ◇ arg 1 ◇ (val (v churchSucc) ◇ arg 0)))))

theorem repeat_eq (A G x : V) (w : Nat) :
    repeatTrial A G ⊙ x ⊙ v (church w) =
    A ⊙ v (church w) ⊙ x ⊙ (G ⊙ (A ⊙ v (church w) ⊙ x) ⊙
      (repeatTrial A G ⊙ x ⊙ v (church (w+1)))) := by
  conv => lhs; unfold repeatTrial; rw [fix_eq]
  simp only [repeatTrial,fn,apply_bind,eval0,eval,push,succ_eq]

theorem search (F : V) : ∃ W : V, ∀ (x : V) (p : Nat),
    (∀ w, Outcome p w (trial F w ⊙ x)) → ∃ b, p ≤ b ∧ W ⊙ x = v (church b) := by
  obtain ⟨G,hg⟩ := gate
  obtain ⟨A,ha⟩ := trials F
  refine ⟨fn 1 (val (repeatTrial A G) ◇ arg 0 ◇ val (v (church 0))),fun x p ok => ?_⟩
  simp only [fn,apply_bind,eval0,eval,push]
  suffices ∀ j w : Nat, j+w = p+1 → ∃ b, p ≤ b ∧
      repeatTrial A G ⊙ x ⊙ v (church w) = v (church b) from this (p+1) 0 rfl
  intro j
  induction j with
  | zero =>
    intro w e
    rw [repeat_eq,ha _ _ (count_church w)]
    rcases ok w with ⟨le,h⟩|⟨le,_⟩
    · exact ⟨w,le,h _⟩
    · omega
  | succ j ih =>
    intro w e
    rw [repeat_eq,ha _ _ (count_church w)]
    rcases ok w with ⟨le,h⟩|h
    · exact ⟨w,le,h _⟩
    obtain ⟨b,le,eq⟩ := ih (w+1) (by omega)
    rw [eq]; exact ⟨b,le,hg p w b _ h le⟩

theorem sufficient {d : Nat → Term} (hd : IsNumeralSystem d) (hs : HasStorageOperator d) :
    IsAdequate d := by
  obtain ⟨O,ho⟩ := hs
  obtain ⟨co,store⟩ := (isStorageOperator_iff _ _).mp ho
  obtain ⟨F,hf⟩ := load O
  obtain ⟨W,hw⟩ := search F
  apply Window.width_bound hd ho W
  intro n
  obtain ⟨u,cu,c,r⟩ := store n
  have first := initial_run (hd.closed n) (O := O) (u := u) (fun θ h => r θ h _)
  have second := r u c (var 0)
  obtain ⟨_,run⟩ := Run.of_steps (steps_of_head second)
  obtain ⟨p,bs,least⟩ := peak run
  have bd := bound_first (hd.normal n) cu c bs
  obtain ⟨w,le,eq⟩ := hw _ p (two co hf (hd.closed n) cu first bd second bs least)
  exact ⟨w,eq.symm ▸ count_church w, Meter.observed bd le first⟩

end Tronci.Machine.Meter
