import Submission.MeterCode

/-! The first padding cell is a persistent overflow flag. The others
are arbitrary, since the final observer will discard them. -/
noncomputable section
namespace Tronci.Machine.Meter
open Term Queries Twice Guards Window Expr

def ts (s : List Port) := s.map Port.x
def vs (s : List Port) (g : V) := s.map (fun i => i.a g)
def SafeStack (p w : Nat) (dirty : Prop) (f : V → V) (s : List Port) :=
  ∀ i ∈ s, Alive p w dirty f i

structure Bottom (p w : Nat) where
  hit : Bool
  small : hit = true → w ≤ p
  junk : V → List V
  len : ∀ g, (junk g).length = w

variable {p w : Nat} {dirty : Prop} {f : V → V}

def Bottom.slots (b : Bottom p w) (g : V) :=
  (if b.hit then g else v (church w)) :: b.junk g

def whole (s : List Port) (b : Bottom p w) (g : V) := vs s g ++ b.slots g

theorem size (s : List Port) (b : Bottom p w) (g : V) :
    (whole s b g).length = s.length + (w+1) := by
  simp only [whole,vs,Bottom.slots,List.length_append,List.length_map,List.length_cons,b.len]

def FitsStack (dirty : Prop) (s : List Port) (b : Bottom p w) :=
  b.hit = false → ¬dirty → s.length ≤ w

theorem modify (s : List Port) (b : Bottom p w) (a : Port)
    (gs : SafeStack p w dirty f s) (valid : FitsStack dirty s b) (hp : s.length ≤ p) :
    ∃ s' b', SafeStack p w dirty f s' ∧ ts s' = ts s ∧ FitsStack dirty (a::s') (p := p) (w := w) b' ∧
      (b'.hit = false → b.hit = false) ∧ ∀ g, (whole s b g).set w g = whole s' b' g := by
  by_cases lo : w < s.length
  · let i := marker (s[w].x)
    refine ⟨s.set w i,b,?_,?_,?_,id,?_⟩
    · intro j hj; rcases List.mem_or_eq_of_mem_set hj with h|rfl
      · exact gs _ h
      · exact .gate _ (by omega)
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

def Hit (p w : Nat) (M : V → V) : Prop := w ≤ p ∧ ∃ k, k ≤ p+1+(w+1) ∧
  ∀ g, ∃ l : List V, l.length = k ∧ M g = spine g l

def Result (dirty : Prop) (f : V → V) (u x : Term) (b : Bottom p w) (M : V → V) :=
  Hit p w M ∨ ∃ i : Port, ∃ c : Bottom p w, Alive p w dirty f i ∧ i.x = u ∧
    (c.hit = false → b.hit = false ∧ (¬dirty → Bound w x)) ∧
    ∀ g, M g = spine (f g ⊙ i.a g) (c.slots g)

theorem Result.pre {u x y : Term} {b c : Bottom p w} {M N : V → V}
    (r : Result dirty f u y c N) (eq : ∀ g, M g = N g)
    (k : c.hit = false → b.hit = false ∧ (¬dirty → Bound w y → Bound w x)) :
    Result dirty f u x b M := by
  rw [funext eq]
  rcases r with r|⟨i,d,h,a,m,n⟩
  · exact .inl r
  refine .inr ⟨i,d,h,a,fun hd => ?_,n⟩
  obtain ⟨hc,z⟩ := m hd
  exact ⟨(k hc).1,fun clean => (k hc).2 clean (z clean)⟩

theorem Result.raw {u x y : Term} {b : Bottom p w} {M N : V → V}
    (r : Result dirty f u y b N) (eq : ∀ g, M g = N g) (d : dirty) :
    Result dirty f u x b M := r.pre eq (fun h => ⟨h,fun n => (n d).elim⟩)

def Simulates (p w : Nat) (dirty : Prop) (f : V → V) (u : Term) (n : Nat) (i : Port) :=
  ∀ s (b : Bottom p w), SafeStack p w dirty f s → FitsStack dirty s b →
    Run n (apps i.x (ts s)) (var 0 ⬝ u) → Bound (p+1) (apps i.x (ts s)) →
    Result dirty f u (apps i.x (ts s)) b (fun g => spine (i.a g) (whole s b g))

theorem pushing {u : Term} {n : Nat} {i j : Port} (a : Port) (h : Alive p w dirty f a)
    (e : i.x = j.x ⬝ a.x) (v : ∀ g, i.a g = look w ⊙ g ⊙ j.a g ⊙ a.a g)
    (k : Simulates p w dirty f u n j) : Simulates p w dirty f u n i := by
  intro s b gs fs r bd
  have now := bd.here
  rw [e,height_apps,height,ts,List.length_map] at now
  obtain ⟨z,c,gz,ez,fz,back,eq⟩ := modify s b a gs fs (by omega)
  have live : SafeStack p w dirty f (a::z) := by
    intro j hj; rcases List.mem_cons.mp hj with rfl|m; exact h; exact gz _ m
  have ee : apps i.x (ts s) = apps j.x (ts (a::z)) := by
    change _ = apps (j.x ⬝ a.x) (ts z); rw [e,ez]
  rw [ee] at r bd ⊢
  refine (k _ c live fz r bd).pre (fun g => ?_) (fun hc => ⟨back hc,fun _ => id⟩)
  rw [v,look_eq _ _ _ _ _ (by rw [size]; omega),eq]; rfl

end Tronci.Machine.Meter
