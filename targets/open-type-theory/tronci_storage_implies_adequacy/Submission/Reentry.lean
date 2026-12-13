import Submission.Labels

/-! The reply to a replay query. Pending arguments left over after the
leading lambdas are indistinguishable from actual data children. They
have their own labels too and replay as aliases of the old closures. -/
noncomputable section
namespace Tronci.Machine.Replay
open Term Queries Twice Expr Window Guards

structure Supply (k : Nat) (b : Nat → Nat) : Prop where
  inj : Function.Injective b
  fresh : ∀ i j, k ≤ j → b i ≠ 2*j

theorem Supply.push {k : Nat} {b : Nat → Nat} (h : Supply k b) :
    Supply (k+1) (Machine.push (2*k) b) := by
  constructor
  · rintro (_|i) (_|j) e
    · rfl
    · exact (h.fresh j k (Nat.le_refl _) e.symm).elim
    · exact (h.fresh i k (Nat.le_refl _) e).elim
    · exact congrArg Nat.succ (h.inj e)
  · rintro (_|i) j le
    · change 2*k ≠ 2*j; omega
    · exact h.fresh i j (by omega)

theorem Supply.more {k m : Nat} {b : Nat → Nat} (h : Supply k b) (le : k ≤ m) :
    Supply m b := ⟨h.inj,fun i j hj => h.fresh i j (by omega)⟩

def aliasFn (j : Nat) (a f : V) := f ⊙ tagOf j a

def forwarded (k : Nat) (s : List Slot) : List (V → V) :=
  (label k (values s)).map (fun t f => f ⊙ t)

theorem fw_cons (k : Nat) (i : Slot) (s : List Slot) :
    forwarded k (i::s) = aliasFn (2*k) i.a :: forwarded (k+1) s := rfl

theorem fw_map (k : Nat) (s : List Slot) (f : V) :
    (forwarded k s).map (· f) = (label k (values s)).map (f ⊙ ·) := by
  rw [forwarded,List.map_map]; rfl

theorem fw_replace (k j : Nat) (a x f : V) (s : List Slot) (avoid : ∀ i, k ≤ i → j ≠ 2*i) :
    (forwarded k s).map (· (replace ⊙ tagOf j a ⊙ x ⊙ f)) = (forwarded k s).map (· f) := by
  induction s generalizing k with
  | nil => simp [forwarded,values,label]
  | cons i s ih =>
    rw [fw_cons,List.map_cons,List.map_cons,ih (k+1) (fun i h => avoid i (by omega))]
    simp only [aliasFn,replace_eq,ite_eq_right (avoid k (Nat.le_refl _))]

inductive Sound : Slot → Prop
  | stop : Sound endPt
  | src (e t) : (∀ i, Sound (e i)) → Sound (known e t)
  | raw (k e b t H) : (∀ i, Sound (e i)) → Supply k b → FreeHead t →
      (∀ f, H ⊙ f = view e b t f) → Sound (suspend k (paint 1 (syn e) t) H)
  | ref (k j i H) : Sound i → j < 2*k → (∀ f, H ⊙ f = aliasFn j i.a f) → Sound (suspend k i.x H)

def GoodStack (s : List Slot) := ∀ i ∈ s, Sound i

theorem Sound.projections {i : Slot} (a : Sound i) :
    i.a ⊙ right = base i.x ∧ (i.x.Closed → i.a ⊙ left = Quote.text i.x) := by
  induction a with
  | stop =>
    change halt ⊙ right = base (var 0) ∧ (Closed (var 0) → _)
    rw [halt,snd]; exact ⟨rfl,fun c => (c 0 rfl).elim⟩
  | src e t _ ih =>
    exact ⟨src_base t (syn e) (sem e) (fun i => (ih i).1),
      src_quote t (syn e) (sem e) (fun i => (ih i).2)⟩
  | raw k e b t H _ _ _ eq ih =>
    simp only [suspend,proxy_eq,snd,fst,eq]
    refine ⟨view_base (fun i => (ih i).1) b t,fun c => ?_⟩
    have h := c 1; obtain ⟨_,u⟩ := paint_tag t 1 (syn e); rw [u] at h; exact (h.2 rfl).elim
  | ref k j i H _ _ eq ih =>
    simp only [suspend,proxy_eq,snd,fst,eq,aliasFn,get_eq]; exact ih

theorem GoodStack.tail {i s} (h : GoodStack (i::s)) : GoodStack s :=
  fun j hj => h j (List.mem_cons_of_mem _ hj)

theorem fw_drain (k : Nat) {s : List Slot} (gs : GoodStack s) :
    (forwarded k s).map (· (get ⊙ right)) = (terms s).map base := by
  induction s generalizing k with
  | nil => rfl
  | cons i s ih =>
    rw [fw_cons,List.map_cons,ih (k+1) gs.tail]
    simp only [aliasFn,get_eq,(gs i (by simp)).projections.1]; rfl

/-- The list of functions found by replay also has an interpretation as
an ordinary stack of terms. No relation between their *length* and the
number of lambdas is required. -/
inductive Chain (N : Nat) : List Term → List (V → V) → Prop
  | nil : Chain N [] []
  | cons {t g ts gs} : (∀ H, (∀ f, H ⊙ f = g f) → Sound (suspend N t H)) →
      Chain N ts gs → Chain N (t::ts) (g::gs)

theorem Chain.realize {N ts gs cs} (h : Chain N ts gs) (impl : Implements cs gs) :
    ∃ s, GoodStack s ∧ terms s = ts ∧ values s = cs.map (proxy ⊙ supply N ⊙ ·) := by
  induction h generalizing cs with
  | nil => cases impl; exact ⟨[],by simp [GoodStack],rfl,rfl⟩
  | @cons t g ts gs a _ ih =>
    cases impl with
    | @cons H _ _ _ e z =>
      obtain ⟨s,gs,rfl,v⟩ := ih z
      refine ⟨suspend N t H :: s,?_,rfl,?_⟩
      case refine_2 =>
        simp only [values,List.map_cons,suspend] at v ⊢
        rw [v]
      intro i hi; rcases List.mem_cons.mp hi with rfl|b
      · exact a _ e
      · exact gs _ b

theorem fw_chain (k N : Nat) {s : List Slot} (gs : GoodStack s) (le : k+s.length ≤ N) :
    Chain N (terms s) (forwarded k s) := by
  induction s generalizing k with
  | nil => exact .nil
  | cons i s ih =>
    rw [List.length_cons] at le
    rw [fw_cons]; exact .cons (fun H e => .ref N (2*k) i H (gs i (by simp)) (by omega) e)
      (ih (k+1) gs.tail (by omega))

theorem view_spine (e : Nat → Slot) (b : Nat → Nat) (i : Nat) (l : List Term) (f : V) :
    view e b (apps (var i) l) f = spine (f ⊙ tagOf (b i) (e i).a) ((l.map (view e b)).map (· f)) := by
  induction l using revInd with
  | nil => exact svar _ _
  | snoc l t ih => rw [cat,List.map_append,List.map_append,scat,← ih]; rfl

theorem view_replace {e : Nat → Slot} {b : Nat → Nat} (inj : Function.Injective b)
    {i : Nat} {l : List Term} (sep : ∀ t ∈ l, t.Fresh i) (x f : V) :
    (l.map (view e b)).map (· (replace ⊙ tagOf (b i) (e i).a ⊙ x ⊙ f)) =
      (l.map (view e b)).map (· f) := by
  rw [List.map_map,List.map_map]
  apply List.map_congr_left; intro t ht
  apply sub_congr; intro j hj
  have ne : b i ≠ b j := fun h => hj (inj h ▸ sep t ht)
  simp only [points,replace_eq,ite_eq_right ne]

theorem raw_chain {e : Nat → Slot} (ge : ∀ i, Sound (e i)) {b : Nat → Nat}
    {N : Nat} (supply : Supply N b) (l : List Term) (ok : ∀ t ∈ l, FreeHead t)
    {ts gs} (tail : Chain N ts gs) :
    Chain N (l.map (paint 1 (syn e)) ++ ts) (l.map (view e b) ++ gs) := by
  induction l with
  | nil => exact tail
  | cons t l ih =>
    exact .cons (fun H h => .raw N e b t H ge supply (ok t (by simp)) h)
      (ih (fun j hj => ok j (List.mem_cons_of_mem _ hj)))

/-- If a reachable neutral term ends in a clean answer, its native
projection consumes the stack. -/
theorem reply_of_drain {k : Nat} {e : Nat → Slot} {b : Nat → Nat} {l : List Term}
    {i : Nat} {s : List Slot} {p : Nat} {u : Term} {H : V} (ge : ∀ j, Sound (e j))
    (gs : GoodStack s) (sb : Supply k b) (sep : ∀ t ∈ l, t.Fresh i)
    (run : Run p (apps (e i).x (l.map (paint 1 (syn e)) ++ terms s)) (var 0 ⬝ u))
    (eq : ∀ f, H ⊙ f = spine (view e b (apps (var i) l) f) ((forwarded k s).map (· f))) :
    let gs' := l.map (view e b) ++ forwarded k s
    Reply H (tagOf (b i) (e i).a) (fun f => gs'.map (· f)) gs'.length := by
  have call (f) := eq f
  simp only [view_spine,← scat] at call
  constructor
  · exact fun _ => List.length_map _
  · intro f; rw [call,List.map_append]
  · intro x f
    rw [call,replace_eq,ite_eq_left rfl,view_replace sb.inj sep,
      fw_replace _ _ _ _ _ _ (sb.fresh i),List.map_append]
  · have a := drain (run_head run)
    have same : (l.map (view e b)).map (· (get ⊙ right)) =
        (l.map (paint 1 (syn e))).map base := by
      rw [List.map_map,List.map_map]
      exact List.map_congr_left (fun t _ => view_base (fun j => (ge j).projections.1) b t)
    rw [get_eq,(ge i).projections.1,List.map_append,fw_drain k gs,same,← List.map_append]
    exact a

end Tronci.Machine.Replay
