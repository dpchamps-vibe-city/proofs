import Submission.Lockstep

/-! Tronci's implication for arbitrarily deep and arbitrarily branching
finite trees, without an arity bound or an injectivity condition at any
fixed depth. The user of storage need not know the enumeration. -/
noncomputable section
namespace Tronci.Machine
open Term Queries Twice Guards

def tree (l : List Term) := lam (apps (var 0) (l.map (rename Nat.succ)))

inductive Tree : Term → Prop
  | mk (l : List Term) : (∀ x ∈ l, Tree x) → Tree (tree l)

def marked (l : List Term) := tag (tree l) 1

inductive Marked : Term → Prop
  | mk (l : List Term) : (∀ x ∈ l, Marked x) → Marked (marked l)

theorem decorate {t : Term} (h : Tree t) : ∃ u, Marked u ∧ Conv u t := by
  induction h with
  | mk l _ ih =>
    have tr : ∀ k : List Term, (∀ x ∈ k, ∃ u, Marked u ∧ Conv u x) →
        ∃ r : List Term, (∀ x ∈ r, Marked x) ∧ ∀ a, Conv (apps a (r.map (rename Nat.succ)))
          (apps a (k.map (rename Nat.succ))) := by
      intro k; induction k with
      | nil => exact fun _ => ⟨[],by simp,fun _ => Conv.refl _⟩
      | cons x k ik =>
        intro h
        obtain ⟨y,hy,c⟩ := h x (by simp)
        obtain ⟨r,hr,a⟩ := ik (fun _ e => h _ (List.mem_cons_of_mem _ e))
        have sc : Conv (y.rename Nat.succ) (x.rename Nat.succ) := by
          apply c.map
          intro v w e
          suffices ∀ ρ, Beta (v.rename ρ) (w.rename ρ) from this _
          induction e with
          | root => intro ρ; rw [rename_inst]; exact .root _ _
          | lam _ z => exact fun _ => .lam (z _)
          | appL _ _ z => exact fun _ => .appL _ (z _)
          | appR _ _ z => exact fun _ => .appR _ (z _)
        refine ⟨y::r,?_,fun b => (a (b ⬝ y.rename Nat.succ)).trans
          (Append.congr_apps (Search.r b sc) _)⟩
        intro i hi; rcases List.mem_cons.mp hi with rfl|hi; exact hy; exact hr i hi
    obtain ⟨r,hr,e⟩ := tr l ih
    exact ⟨_,.mk r hr,(tag_conv _ _).trans ((e (var 0)).map lam Beta.lam)⟩

theorem unwrap (l : List Term) : SpineStep (marked l) (tree l) := by
  have e := SpineStep.root ((tree l).rename Nat.succ) (var 1)
  rw [inst_shift] at e; exact e

theorem emit (l : List Term) (x : Term) : SpineStep (tree l ⬝ x) (apps x l) := by
  have e := SpineStep.root (apps (var 0) (l.map (rename Nat.succ))) x
  rw [inst,apps_subst,List.map_map] at e
  have a : Term.subst (single x) ∘ rename Nat.succ = id := funext (fun t => inst_shift t x)
  rw [a,List.map_id] at e; exact e

theorem inject {l r : List Term} (h : marked l = marked r) : l = r := by
  have e := unwrap l
  rw [h] at e
  have z := emit l (var 0)
  rw [e.deterministic (unwrap r)] at z
  exact (apps_inj (z.deterministic (emit r _))).2

theorem makes (l : List Term) : Makes (base (marked l)) (l.map base) := by
  intro x
  have e := (((SpineStep.app ((raw x).rename Nat.succ) (unwrap l)).headRed).trans
    (emit l _).headRed).subst (single F)
  rw [Term.subst,apps_subst] at e
  have b := veq.mpr e.conv
  have fix : ((raw x).rename Nat.succ).subst (single F) = raw x := inst_shift _ _
  rw [vapp,fix,vapps,List.map_map,rep] at b
  exact b

def box (x y : Term) : Item := ⟨x,y,node ⊙ base x ⊙ base y⟩

def Boxes (m n : Nat) (i : Item) := ∃ x y, Marked x ∧ Marked y ∧ (m = n → x = y) ∧ i = box x y

theorem children {m n : Nat} (l r : List Term) (hl : ∀ x ∈ l, Marked x)
    (hr : ∀ x ∈ r, Marked x) (h : m = n → l = r) (len : l.length = r.length) :
    ∃ s, Safe (Boxes m n) s ∧ xs s = l ∧ ys s = r ∧
      vals s = zipped (l.map base) (r.map base) := by
  induction l generalizing r with
  | nil =>
    cases r with
    | nil => exact ⟨[],by simp [Safe],rfl,rfl,rfl⟩
    | cons => contradiction
  | cons x l ih =>
    cases r with
    | nil => contradiction
    | cons y r =>
      obtain ⟨s,b,e,f,g⟩ := ih r (fun _ hz => hl _ (List.mem_cons_of_mem _ hz))
        (fun _ hz => hr _ (List.mem_cons_of_mem _ hz))
        (fun eq => (List.cons.inj (h eq)).2) (Nat.succ.inj len)
      refine ⟨box x y :: s,?_,congrArg (List.cons x) e,congrArg (List.cons y) f,?_⟩
      case refine_2 =>
        simp only [vals, List.map_cons, zipped, List.zipWith_cons_cons,box] at g ⊢
        rw [g]
      intro i hi; rcases List.mem_cons.mp hi with rfl|hi
      · exact ⟨x,y,hl x (by simp),hr y (by simp),fun a => (List.cons.inj (h a)).1,rfl⟩
      · exact b _ hi

theorem projected {s : List Item} (h : Safe Correct s) :
    (vals s).map (· ⊙ left) = (xs s).map base ∧ (vals s).map (· ⊙ right) = (ys s).map base := by
  simp only [vals,xs,ys,List.map_map]
  exact ⟨List.map_congr_left (fun _ e => (h _ e).1),List.map_congr_left (fun _ e => (h _ e).2.1)⟩

theorem boxes_oracle (d : Nat → Term) (m n : Nat) : Oracle d m n (Boxes m n) := by
  constructor
  · rintro _ ⟨x,y,hx,_,_,rfl⟩
    unfold Correct box
    dsimp only
    refine ⟨nl (base x) (base y),nr (base x) (base y),?_⟩
    cases hx; intro e; exact (e.2 rfl).elim
  · rintro G valid incl p ih _ ⟨x,y,hx,hy,same,rfl⟩ s gs t u ct ht hu h k
    cases hx with | mk l hl =>
    cases hy with | mk r hr =>
    have eq : m = n → l = r := fun e => inject (same e)
    obtain ⟨q,lt,hq⟩ := reduce h (step_stack (unwrap l) (xs s))
    have kq := cancel (step_stack (unwrap r) (ys s)).headRed k
    cases s with
    | nil => exact (no_lam (run_head hq)).elim
    | cons a s =>
      have ga := valid a (gs _ (by simp))
      have rest : Safe G s := fun _ e => gs _ (List.mem_cons_of_mem _ e)
      obtain ⟨pl,pr⟩ := projected (s := s) (fun _ e => valid _ (rest _ e))
      have dl : spine (base (marked l) ⊙ (a.a ⊙ left)) ((vals s).map (· ⊙ left)) = v I := by
        rw [ga.1,pl]; exact Machine.drain (run_head h)
      have dr : spine (base (marked r) ⊙ (a.a ⊙ right)) ((vals s).map (· ⊙ right)) = v I := by
        rw [ga.2.1,pr]; exact Machine.drain k
      simp only [box,vals,List.map_cons]
      apply (branch (makes l) (makes r) dl dr).trans
      simp only [List.length_map]
      split
      · rename_i len
        obtain ⟨b,safe,ex,ey,ev⟩ := children l r hl hr eq len
        have g : Safe G (b ++ s) := by
          intro i hi; rcases List.mem_append.mp hi with hi|hi
          · exact incl _ (safe _ hi)
          · exact rest _ hi
        obtain ⟨w,lt',run⟩ := reduce hq (step_stack (emit l a.x) (xs s))
        have out := ih w (Nat.lt_trans lt' lt) _ (gs a (by simp)) _ g t u ct ht hu
        have xx : xs (b ++ s) = l ++ xs s := by simp [xs] at ex ⊢; rw [ex]
        have yy : ys (b ++ s) = r ++ ys s := by simp [ys] at ey ⊢; rw [ey]
        have vv : vals (b ++ s) = zipped (l.map base) (r.map base) ++ vals s :=
          (List.map_append ..).trans (congrArg (· ++ vals s) ev)
        rw [xx,yy,vv,cat,cat] at out
        exact out run (cancel (step_stack (emit r a.y) (ys s)).headRed kq)
      · rename_i ne; rw [ite_eq_right (fun z => ne (congrArg List.length (eq z)))]

/-- Every numeral is a finite tree, but neither the degree nor the depth
of a tree, nor even how deep the storage operator will go, is fixed. -/
theorem trees {d : Nat → Term} (hd : IsNumeralSystem d) (hs : HasStorageOperator d)
    (shape : ∀ n, Tree (d n)) : IsAdequate d := by
  let f := fun n => Classical.choose (decorate (shape n))
  have paint (n) : Marked (f n) := (Classical.choose_spec (decorate (shape n))).1
  have conv (n) : Conv (f n) (d n) := (Classical.choose_spec (decorate (shape n))).2
  apply sufficient hd hs node
  intro m n
  have proj (i : Nat) : base (f i) = v (d i) := by
    have e := cv_sub (conv i) (single F)
    rw [(hd.closed i).subst] at e; exact veq.mpr e
  refine ⟨_,boxes_oracle d m n,f m,f n,conv m,conv n,_,_,paint m,paint n,congrArg f,?_⟩
  rw [box,proj,proj]
end Tronci.Machine
