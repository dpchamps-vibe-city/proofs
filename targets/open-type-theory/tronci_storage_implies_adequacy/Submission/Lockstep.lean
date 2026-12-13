import Submission.Compile

/-! Soundness of compiling a storage operator with an oracle for its
input. The logical relation need not be functional or even total: it
only has to be stable on stacks on which both computations succeed. -/
noncomputable section
namespace Tronci.Machine
open Term Queries Twice Guards Expr Relation

theorem steps_of_head {s t : Term} (h : HeadRed s (var 0 ⬝ t)) : Steps s (var 0 ⬝ t) := by
  induction h using ReflTransGen.head_induction_on with
  | refl => exact .refl
  | head e k ih =>
    cases e with
    | lam => exact (no_lam k).elim
    | spine a => exact .head a ih

theorem run_head {p : Nat} {x y : Term} (h : Run p x y) : HeadRed x y := by
  induction h with
  | done => exact .refl
  | step a _ ih => exact .head (.spine a) ih

theorem reduce {p : Nat} {x y z : Term} (h : Run p x (var 0 ⬝ z)) (e : SpineStep x y) :
    ∃ q, q < p ∧ Run q y (var 0 ⬝ z) := by
  cases h with
  | done => exact (rigid 0 [z] _ (.spine e)).elim
  | step b k => rw [e.deterministic b]; exact ⟨_,Nat.lt_succ_self _,k⟩

theorem step_stack {x y : Term} (h : SpineStep x y) (l : List Term) :
    SpineStep (apps x l) (apps y l) := by
  induction l generalizing x y with
  | nil => exact h
  | cons a l ih => exact ih (.app a h)

/-- The third coordinate is a closure in the implementation. -/
structure Item where
  x : Term
  y : Term
  a : V

def xs (s : List Item) := s.map Item.x
def ys (s : List Item) := s.map Item.y
def vals (s : List Item) := s.map Item.a

def observer := pack ⊙ v F ⊙ v F ⊙ (v T ⊙ v T)

def Correct (i : Item) := i.a ⊙ left = base i.x ∧ i.a ⊙ right = base i.y ∧
  (i.x.Fresh 1 → i.x = i.y)

def Safe (P : Item → Prop) (s : List Item) := ∀ i ∈ s, P i

def Goal (d : Nat → Term) (m n : Nat) (p : Nat) (i : Item) (s : List Item) :=
  ∀ t u, t.Closed → Conv t (d m) → Conv u (d n) →
    Run p (apps i.x (xs s)) (var 0 ⬝ t) → HeadRed (apps i.y (ys s)) (var 0 ⬝ u) →
    i.a ⊙ code ⊙ stack (vals s) = if m = n then v T else v F

/-- Assume a local response rule for opaque inputs. This is the only
part of the compiler proof specific to the input representation. -/
structure Oracle (d : Nat → Term) (m n : Nat) (P : Item → Prop) : Prop where
  valid : ∀ i, P i → Correct i
  reply : ∀ (G : Item → Prop), (∀ i, G i → Correct i) → (∀ i, P i → G i) →
    ∀ p, (∀ q < p, ∀ j, G j → ∀ r, Safe G r → Goal d m n q j r) →
    ∀ i, P i → ∀ s, Safe G s → Goal d m n p i s

def build (t : Term) (e : Nat → Item) : Item :=
  ⟨t.subst (fun k => (e k).x),t.subst (fun k => (e k).y),clos t (fun k => (e k).a)⟩

inductive Good (P : Item → Prop) : Item → Prop
  | ext {i} : P i → Good P i
  | stop : Good P ⟨var 0,var 0,observer⟩
  | prog (t : Term) (e : Nat → Item) : (∀ k, Good P (e k)) → Good P (build t e)

theorem build_correct (t : Term) (e : Nat → Item) (h : ∀ k, Correct (e k)) : Correct (build t e) := by
  unfold Correct build
  dsimp only
  refine ⟨?_,?_,unpainted t (fun k => (h k).2.2)⟩
  · rw [runtime _ _ (.inl rfl),base,inst,subst_subst]
    exact sub_eq _ _ _ (fun k => (h k).1.symm)
  · rw [runtime _ _ (.inr rfl),base,inst,subst_subst]
    exact sub_eq _ _ _ (fun k => (h k).2.1.symm)

variable {d : Nat → Term} {m n : Nat} {P : Item → Prop}

theorem correct (o : Oracle d m n P) (i) (h : Good P i) : Correct i := by
  induction h with
  | ext e => exact o.valid _ e
  | stop => exact ⟨fst (v F) (v F) (v T ⊙ v T),snd (v F) (v F) (v T ⊙ v T),fun _ => rfl⟩
  | prog t e _ ih => exact build_correct t e ih

theorem finish (hd : IsNumeralSystem d) {s : List Item} (h : Safe Correct s) (p : Nat) :
    Goal d m n p ⟨var 0,var 0,observer⟩ s := by
  intro t u ct a b k l
  have e : xs s = [t] := (apps_inj (j := 0) (m := [t])
    (k.no_spine (fun _ z => rigid 0 (xs s) _ (.spine z)))).2
  have f : ys s = [u] := (apps_inj (i := 0) (j := 0) (m := [u])
    ((reflTransGen_iff_eq (rigid 0 (ys s))).mp l).symm).2
  have eq : xs s = ys s := by
    cases s with
    | nil => rfl
    | cons i s =>
      have ht : i.x = t := (List.cons.inj e).1
      have hs : s = [] := List.map_eq_nil_iff.mp (List.cons.inj e).2
      subst s
      have he := (h i (by simp)).2.2 (ht.symm ▸ ct 1)
      simp [xs,ys,he]
  have tu := (List.cons.inj (e.symm.trans (eq.trans f))).1
  have mn := (hd.conv_iff m n).mp (a.symm.trans (tu.symm ▸ b))
  change observer ⊙ code ⊙ _ = _
  rw [observer,sim,kt,ite_eq_left mn]

theorem lockstep (hd : IsNumeralSystem d) (o : Oracle d m n P) (p : Nat) :
    ∀ i, Good P i → ∀ s, Safe (Good P) s → Goal d m n p i s := by
  induction p using Nat.strongRecOn with
  | ind p ih =>
    intro i gi
    induction gi with
    | ext e => exact o.reply _ (correct o) (fun _ => Good.ext) p ih _ e
    | stop => exact fun _ hs => finish hd (fun _ hi => correct o _ (hs _ hi)) p
    | prog t e ge recu =>
      induction t with
      | var k => exact recu k
      | app t u it _ =>
        intro s hs x y cx a b h k
        let j := build u e
        have gs : Safe (Good P) (j::s) := by
          intro i hi; rcases List.mem_cons.mp hi with rfl|hi
          · exact .prog _ _ ge
          · exact hs _ hi
        exact (capp t u _ _).trans (it _ gs x y cx a b h k)
      | lam t _ =>
        intro s hs x y cx a b h k
        cases s with
        | nil => exact (no_lam (run_head h)).elim
        | cons j s =>
          let f := push j e
          have gf : ∀ i, Good P (f i) := by
            rintro (_|i); exact hs j (by simp); exact ge i
          have gs : Safe (Good P) s := fun _ hi => hs _ (List.mem_cons_of_mem _ hi)
          have enter_x : SpineStep (apps (build (lam t) e).x (xs (j::s)))
              (apps (build t f).x (xs s)) := by
            have r := SpineStep.root (t.subst (up (fun i => (e i).x))) j.x
            rw [enter] at r
            have eq : push j.x (fun i => (e i).x) = (fun i => (f i).x) := by
              funext i; cases i <;> rfl
            rw [eq] at r; exact step_stack r _
          have enter_y : SpineStep (apps (build (lam t) e).y (ys (j::s)))
              (apps (build t f).y (ys s)) := by
            have r := SpineStep.root (t.subst (up (fun i => (e i).y))) j.y
            rw [enter] at r
            have eq : push j.y (fun i => (e i).y) = (fun i => (f i).y) := by
              funext i; cases i <;> rfl
            rw [eq] at r; exact step_stack r _
          obtain ⟨q,lt,hq⟩ := reduce h enter_x
          have out := ih q lt _ (.prog t f gf) s gs x y cx a b hq (cancel enter_y.headRed k)
          have eq : push j.a (fun i => (e i).a) = (fun i => (f i).a) := by
            funext i; cases i <;> rfl
          change clos (lam t) (fun i => (e i).a) ⊙ code ⊙ stack (j.a :: vals s) = _
          rw [clam,eq]; exact out

def machine (O decoder : V) := fn 2 (val O ◇ val code ◇
  (val cell ◇ (val decoder ◇ arg 1 ◇ arg 0) ◇ (val cell ◇ val observer ◇ val (v T))))

theorem sufficient (hd : IsNumeralSystem d) (hs : HasStorageOperator d) (decoder : V)
    (h : ∀ m n, ∃ P, Oracle d m n P ∧ ∃ x y, Conv x (d m) ∧ Conv y (d n) ∧
      P ⟨x,y,decoder ⊙ v (d m) ⊙ v (d n)⟩) : IsAdequate d := by
  obtain ⟨O,hO⟩ := hs
  obtain ⟨c,store⟩ := (isStorageOperator_iff _ _).mp hO
  let stop : Item := ⟨var 0,var 0,observer⟩
  let prog := build O (fun _ => stop)
  apply Machine.adequate hd (machine prog.a decoder)
  intro m n
  obtain ⟨P,o,x,y,a,b,hxy⟩ := h m n
  let input : Item := ⟨x,y,decoder ⊙ v (d m) ⊙ v (d n)⟩
  obtain ⟨t,ct,ht,k⟩ := store m
  obtain ⟨u,_,hu,l⟩ := store n
  obtain ⟨p,run⟩ := Run.of_steps (steps_of_head (k x a (var 0)))
  have gs : Safe (Good P) [input,stop] := by
    intro i hi; simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with rfl|rfl; exact .ext hxy; exact .stop
  have e := lockstep hd o p prog (.prog O _ (fun _ => .stop)) _ gs t u ct ht hu
  have ex : prog.x = O := c.subst _
  have ey : prog.y = O := c.subst _
  rw [ex,ey] at e
  simp only [machine,fn,apply_bind,eval0,eval,push]
  exact e run (l y b (var 0))
end Tronci.Machine
