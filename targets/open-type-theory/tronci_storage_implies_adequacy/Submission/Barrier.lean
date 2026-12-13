import Submission.Bridge

/-! A nonlinear stack can be consumed uniformly without its length being
observable. However the same example is an obstruction to proper storage,
even as a component inside some common context. -/
namespace Tronci.Guards
open Term Search Queries Twice Relation

theorem rigid_end {t : Term} {j : Nat} {l : List Term} {v : Term}
    (h : HeadRed t (apps (var j) l)) (e : HeadRed t v) (r : ∀ u, ¬ HeadStep v u) :
    apps (var j) l = v := by
  rcases ReflTransGen.total_of_right_unique (r := HeadStep)
    (fun _ _ _ s t => HeadStep.deterministic s t) h e with a | a
  · exact ((reflTransGen_iff_eq (rigid _ _)).mp a).symm
  · exact (reflTransGen_iff_eq r).mp a

theorem tall_excludes {v : Term} {j : Nat} {l : List Term} {p : Nat} (h : Tall p v)
    (pos : 0 < p) (a : Conv v (apps (var j) l)) : False := by
  obtain ⟨u,c,e⟩ := h
  obtain ⟨m,_,s⟩ := to_apps (c.symm.trans a)
  cases u with
  | var | app => simp [arity] at e; omega
  | lam u =>
    obtain ⟨k,hk⟩ := Run.of_steps s
    have eq := hk.no_spine (by intro _ f; cases f)
    cases m using revInd with
    | nil => contradiction
    | snoc _ _ _ => rw [cat] at eq; contradiction

theorem Answer.small {n c : Nat} {P : Prop} {t : Term} (a : Answer n c P t) (le : c ≤ n)
    {j : Nat} {l : List Term} (e : Conv t (apps (var j) l)) (len : l.length < n) : P := by
  rcases a with h | ⟨i,m,h,_,ok⟩
  · have b := Nat.mul_le_mul_right (n+1) le
    exact (tall_excludes h (by unfold cap big; omega) e).elim
  · obtain ⟨u,hu,s⟩ := to_apps e
    obtain ⟨v,hv,k⟩ := to_apps h
    have eq := (apps_inj (rigid_end (toHead s) (toHead k) (rigid i v))).2
    apply ok; rw [← hv,← eq,hu]; exact len

theorem limit {t : Term} {j : Nat} {l : List Term}
    (h : Conv (t.inst I) (apps (var j) l)) :
    ∃ N, ∀ n ≥ N, ∀ i r, Conv (t.inst (Q n)) (apps (var i) r) → r.length < n → Bridge n t := by
  obtain ⟨_,_,s⟩ := to_apps h
  obtain ⟨_,a⟩ := Run.of_steps s
  obtain ⟨c,e⟩ := simulation a
  exact ⟨c,fun n le _ _ b h => (e n le).small le b h⟩

theorem inseparable {t : Term} {j : Nat} (h : Conv (t.inst I) (var j)) :
    ∃ N, ∀ n ≥ N, ∀ i, Conv (t.inst (Q n)) (var i) → i = j := by
  obtain ⟨N,hn⟩ := limit (l := []) (j := j) h
  refine ⟨N+1,fun n le i e => ?_⟩
  obtain ⟨a,l,b,c⟩ := hn n (by omega) i [] e (by simp; omega)
  have base := rigid_end (toHead b) (toHead (StdRed.to_var h)) (rigid j [])
  have next := rigid_end (toHead (c _ .refl)) (toHead (StdRed.to_var e)) (rigid i [])
  exact (apps_inj (m := []) (j := i) next).1.symm.trans (apps_inj (m := []) (j := j) base).1

theorem invariant {t a : Term} {j : Nat} (h : HeadRed (t.inst I) (var j ⬝ a)) :
    ∃ N, ∀ n ≥ N, ∀ b, (∀ y, Conv y (Q n) → HeadRed (t.inst y) (var j ⬝ b)) → b = a := by
  obtain ⟨N,hn⟩ := limit (l := [a]) (j := j) h.conv
  refine ⟨N+2, fun n le b e => ?_⟩
  obtain ⟨i,l,u,v⟩ := hn n (by omega) j [b] (e _ (Conv.refl _)).conv (by simp; omega)
  let s := apps (var (i+1)) l
  have sub (y : Term) : s.inst y = apps (var i) (l.map (Term.subst (single y))) := by
    unfold s; rw [inst,apps_subst]; rfl
  have base : s.inst I = var j ⬝ a := (sub _).trans (rigid_end (toHead u) h (rigid j [a]))
  have next (z : Nat) : s.inst (tag (Q n) z) = var j ⬝ b := by
    have d := SpineStep.root ((Q n).rename Nat.succ) (var z)
    rw [inst_shift] at d
    exact (sub _).trans (rigid_end (toHead (v _ (.single d))) (e _ (tag_conv _ _)) (rigid j [b]))
  have eq := agree (σ := single (tag (Q n) 0)) (ξ := single (tag (Q n) 1)) (ζ := single I) s
    ((next 0).trans (next 1).symm) (by
      rintro (_|k) d
      · simp [single,tag] at d
      · rfl)
  exact (app.inj ((next 0).symm.trans (eq.trans base))).2

/-- Proper storage rules out a common context with I in the limit and
arbitrarily many guarded presentations away from that limit. -/
theorem obstruction {d : Nat → Term} (hd : IsNumeralSystem d) (hs : HasStorageOperator d)
    {t : Term} {i : Nat} (e : Conv (t.inst I) (d i)) :
    ∃ N, ∀ n ≥ N, ∀ j, Conv (t.inst (Q n)) (d j) → j = i := by
  obtain ⟨O,ho⟩ := hs
  obtain ⟨hc,h⟩ := (isStorageOperator_iff _ _).mp ho
  obtain ⟨a,_,ca,ha⟩ := h i
  let w := O ⬝ t ⬝ var 1
  have sub (x : Term) : w.inst x = O ⬝ t.inst x ⬝ var 0 := by
    simp only [w,inst,Term.subst,hc.subst,single]
  have base : HeadRed (w.inst I) (var 0 ⬝ a) := by rw [sub]; exact ha _ e _
  obtain ⟨N,g⟩ := invariant base
  refine ⟨N,fun n le j hj => ?_⟩
  obtain ⟨b,_,cb,hb⟩ := h j
  have eq := g n le b (fun y ey => by
    rw [sub]; exact hb _ ((single_cv ey t).trans hj) _)
  rw [eq] at cb
  exact (hd.conv_iff _ _).mp (cb.symm.trans ca)

theorem Q_closed (n : Nat) : (Q n).Closed := by
  intro i
  rw [← Q_sub n (fun _ => I)]
  exact fresh_sub (Q n) (fun _ => ic _)

theorem wait_normal {x : Term} (a : x.Normal) (k : Nat) : (wait k x).Normal := by
  have norm {u : Term} (h : u.Normal) : (u.rename Nat.succ).Normal := by
    intro t b
    -- Reflect a redex through renaming, preserving the contraction itself.
    have s {p q : Term} (r : Beta p q) (σ : Nat → Term) : Beta (p.subst σ) (q.subst σ) := by
      induction r generalizing σ with
      | root => rw [subst_inst]; exact .root _ _
      | appL _ _ ih => exact .appL _ (ih _)
      | appR _ _ ih => exact .appR _ (ih _)
      | lam _ ih => exact .lam (ih _)
    have z := s b (single I)
    change Beta ((u.rename Nat.succ).inst I) _ at z
    rw [inst_shift] at z
    exact h _ z
  induction k with
  | zero => exact a
  | succ k ih =>
    rw [wait]
    intro _ h; cases h with | lam e => exact norm ih _ e

theorem frame_normal (n w : Nat) {v : Term} (h : v.Normal) :
    (frame n w (var 0) v).Normal := by
  have j : (J n).Normal := wait_normal (x := I) (by intro _ b; cases b with | lam z => cases z) _
  let l := wait w v :: List.replicate w (J n)
  have norm : ∀ t ∈ l, t.Normal := by
    intro t ht
    rcases List.mem_cons.mp ht with rfl | tmem
    · exact wait_normal h _
    · have e := (List.mem_replicate.mp tmem).2
      exact e.symm ▸ j
  suffices ∀ s : List Term, (∀ t ∈ s, t.Normal) → (apps (var 0) s).Normal from this l norm
  intro s
  induction s using revInd with
  | nil => intro _ _ b; cases b
  | snoc s a ih =>
    intro e
    rw [cat]
    intro t b
    change Beta (apps (var 0) s ⬝ a) t at b
    generalize eq : apps (var 0) s = u at b
    cases b with
    | root =>
      have r := rigid 0 (s ++ [a]); rw [cat,eq] at r
      exact r _ (.spine (.root _ _))
    | appL _ k => subst u; exact ih (fun t ht => e t (List.mem_append_left _ ht)) _ k
    | appR _ k => exact e _ (by simp) _ k

theorem Q_normal (n : Nat) : (Q n).Normal := by
  have h (r : Nat) : (many n (var 0) r).Normal := by
    induction r with
    | zero => intro _ b; cases b
    | succ r ih => exact frame_normal _ _ ih
  intro t b
  cases b with | lam e => exact frame_normal n n (h _) _ e

theorem consumes (n : Nat) : Conv (Q n ⬝ I) I := by
  have first : First n 0 0 I := fun h => ⟨[],rfl,ident h⟩
  exact (Q_app n _).trans (first.ok (Nat.zero_le _))

/-- Even with a drain (I) known in advance, no term decides whether
the stack is empty on I versus all the Q_n. -/
theorem no_test : ¬ ∃ E, E.Closed ∧ Conv (E ⬝ I) T ∧ ∀ n, Conv (E ⬝ Q n) F := by
  rintro ⟨E,c,a,b⟩
  let t := E ⬝ var 0 ⬝ var 1 ⬝ var 2
  have sub (x : Term) : t.inst x = E ⬝ x ⬝ var 0 ⬝ var 1 := by
    simp only [t,inst,Term.subst,c.subst,single]
  have e : Conv (t.inst I) (var 0) := by
    rw [sub]; exact (l (l a _) _).trans (yes _ _)
  obtain ⟨N,g⟩ := inseparable e
  have bad : Conv (t.inst (Q N)) (var 1) := by
    rw [sub]; exact (l (l (b N) _) _).trans (no _ _)
  exact Nat.one_ne_zero (g N (Nat.le_refl _) 1 bad)
end Tronci.Guards
