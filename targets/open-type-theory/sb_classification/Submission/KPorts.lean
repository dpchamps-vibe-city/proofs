import Submission.KMask
import Submission.MeterReplay

/-!
Open-payload version of the meter's closure invariant and padding lemmas
(`MeterCode`, `MeterPad`). Keep the *provenance* of a replaced slot and
allow any implementation of the stuck variable in the second pass. This
way the pass boundary can erase tags even underneath a gate, without
changing any of the actual data flowing through the machine.
-/
noncomputable section
namespace Tronci.Machine.KRead
open Term Queries Window Meter Expr

inductive Safe (p w : Nat) (dirty : Prop) (f : V → V) : Port → Prop
  | halt : Safe p w dirty f ⟨var 0,f⟩
  | prog (e) (t) : (∀ i, Safe p w dirty f (e i)) → Safe p w dirty f (src w e t)
  | raw (e) (t) : dirty → (∀ i, Safe p w dirty f (e i)) → Safe p w dirty f (foreign e t)
  | gate {i} : Safe p w dirty f i → w ≤ p → Safe p w dirty f (marker i.x)
  | dead (a) : ¬dirty → Safe p w dirty f ⟨var 1,a⟩

variable {p w : Nat} {dirty : Prop} {f : V → V}

/-- The second observer may change freely. Unlike `Alive.clean`, change
only the syntax half of each port, keeping the runtime function exactly. -/
theorem Safe.erase {i : Port} (h : Safe p w True f i) (f' : V → V) :
    ∃ j : Port, Strip 0 i.x j.x ∧ j.a = i.a ∧ Safe p w False f' j := by
  generalize he : True = D at h
  induction h with
  | halt => exact ⟨⟨var 1,f⟩,.halt,rfl,.dead _ id⟩
  | dead _ k => exact (k (he ▸ trivial)).elim
  | raw e t _ _ =>
    obtain ⟨_,k⟩ := paint_tag t 1 (syntaxOf e)
    refine ⟨⟨var 1,_⟩,?_,rfl,.dead _ id⟩
    simp only [foreign,k]; exact .box
  | gate _ le ih =>
    obtain ⟨j,g,_,k⟩ := ih
    exact ⟨marker j.x,g,rfl,.gate k le⟩
  | prog e t _ ih =>
    obtain ⟨e',ok⟩ := Classical.axiomOfChoice ih
    refine ⟨src w e' t,Strip.program t (σ := syntaxOf e) (ξ := syntaxOf e') (fun i => (ok i).1),
      ?_,.prog _ _ (fun i => (ok i).2.2)⟩
    have eq : runtimeOf e' = runtimeOf e := by
      funext g i; exact congrFun (ok i).2.1 g
    simp only [src,eq]

def Good (p w : Nat) (dirty : Prop) (f : V → V) (s : List Port) :=
  ∀ i ∈ s, Safe p w dirty f i

/-- `Meter.modify` with the stronger slot invariant. -/
theorem changeSlot (s : List Port) (b : Bottom p w) (a : Port)
    (gs : Good p w dirty f s) (valid : FitsStack dirty s b) (hp : s.length ≤ p) :
    ∃ s' b', Good p w dirty f s' ∧ ts s' = ts s ∧ FitsStack dirty (a::s') (p := p) (w := w) b' ∧
      (b'.hit = false → b.hit = false) ∧ ∀ g, (whole s b g).set w g = whole s' b' g := by
  by_cases lo : w < s.length
  · let i := marker (s[w].x)
    refine ⟨s.set w i,b,?_,?_,?_,id,?_⟩
    · intro j hj; rcases List.mem_or_eq_of_mem_set hj with h|rfl
      · exact gs _ h
      · exact .gate (gs _ (List.getElem_mem lo)) (by omega)
    · simp only [ts,List.map_set,i,marker]
      rw [← List.getElem_map (f := Port.x) (l := s) (i := w) (h := by simpa),List.set_getElem_self]
    · intro h k; have := valid h k; omega
    · intro g
      unfold whole vs
      rw [List.set_append_left _ _ (by simpa),List.map_set]; rfl
  · have le : s.length ≤ w := by omega
    have eq (g : V) : (whole s b g).set w g = vs s g ++ (b.slots g).set (w-s.length) g := by
      rw [whole,List.set_append_right _ _ (by simpa [vs]),show (vs s g).length = s.length by simp [vs]]
    by_cases same : s.length = w
    · let b' : Bottom p w := ⟨true,fun _ => by omega,b.junk,b.len⟩
      refine ⟨s,b',gs,rfl,(fun h => by cases h),(fun h => by cases h),fun g => ?_⟩
      rw [eq,same,Nat.sub_self]; rfl
    · obtain ⟨k,hk⟩ : ∃ k, w-s.length = k+1 := ⟨w-s.length-1,by omega⟩
      let b' : Bottom p w := ⟨b.hit,b.small,fun g => (b.junk g).set k g,by simp [b.len]⟩
      refine ⟨s,b',gs,rfl,fun _ _ => by simp; omega,id,fun g => ?_⟩
      rw [eq,hk]; rfl

def End (dirty : Prop) (f : V → V) (u x : Term) (b : Bottom p w) (M : V → V) :=
  Hit p w M ∨ ∃ i : Port, ∃ c : Bottom p w, Safe p w dirty f i ∧ i.x = u ∧
    (c.hit = false → b.hit = false ∧ (¬dirty → Bound w x)) ∧
    ∀ g, M g = spine (f g ⊙ i.a g) (c.slots g)

theorem End.pre {u x y : Term} {b c : Bottom p w} {M N : V → V}
    (r : End dirty f u y c N) (eq : ∀ g, M g = N g)
    (k : c.hit = false → b.hit = false ∧ (¬dirty → Bound w y → Bound w x)) :
    End dirty f u x b M := by
  rw [funext eq]
  rcases r with r|⟨i,d,h,a,m,n⟩
  · exact .inl r
  refine .inr ⟨i,d,h,a,fun hd => ?_,n⟩
  obtain ⟨hc,z⟩ := m hd
  exact ⟨(k hc).1,fun clean => (k hc).2 clean (z clean)⟩

theorem End.raw {u x y : Term} {b : Bottom p w} {M N : V → V}
    (r : End dirty f u y b N) (eq : ∀ g, M g = N g) (d : dirty) :
    End dirty f u x b M := r.pre eq (fun h => ⟨h,fun n => (n d).elim⟩)

def Simulates (p w : Nat) (dirty : Prop) (f : V → V) (u : Term) (n : Nat) (i : Port) :=
  ∀ s (b : Bottom p w), Good p w dirty f s → FitsStack dirty s b →
    Run n (apps i.x (ts s)) (var 0 ⬝ u) → Bound (p+1) (apps i.x (ts s)) →
    End dirty f u (apps i.x (ts s)) b (fun g => spine (i.a g) (whole s b g))

theorem pushSlot {u : Term} {n : Nat} {i j : Port} (a : Port) (h : Safe p w dirty f a)
    (e : i.x = j.x ⬝ a.x) (v : ∀ g, i.a g = look w ⊙ g ⊙ j.a g ⊙ a.a g)
    (k : Simulates p w dirty f u n j) : Simulates p w dirty f u n i := by
  intro s b gs fs r bd
  have now := bd.here
  rw [e,height_apps,height,ts,List.length_map] at now
  obtain ⟨z,c,gz,ez,fz,back,eq⟩ := changeSlot s b a gs fs (by omega)
  have live : Good p w dirty f (a::z) := by
    intro j hj; rcases List.mem_cons.mp hj with rfl|m; exact h; exact gz _ m
  have ee : apps i.x (ts s) = apps j.x (ts (a::z)) := by
    change _ = apps (j.x ⬝ a.x) (ts z); rw [e,ez]
  rw [ee] at r bd ⊢
  refine (k _ c live fz r bd).pre (fun g => ?_) (fun hc => ⟨back hc,fun _ => id⟩)
  rw [v,look_eq _ _ _ _ _ (by rw [size]; omega),eq]; rfl

end Tronci.Machine.KRead
