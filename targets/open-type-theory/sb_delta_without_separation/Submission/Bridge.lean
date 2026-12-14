import Submission.Probes

/-! Small results must be obtained just by skipping the guards. When that
happens we recover actual spine reduction and keep the residual syntax,
including unevaluated instances of the input. -/
namespace Tronci.Guards
open Term Search Queries Twice Relation

theorem spine_apps {x y : Term} (h : Steps x y) (l : List Term) : Steps (apps x l) (apps y l) := by
  induction l generalizing x y with
  | nil => exact h
  | cons a l ih => exact ih (liftL h a)

theorem beta_rigid {j : Nat} {l : List Term} {t : Term} (a : Beta (apps (var j) l) t) :
    ∃ m : List Term, m.length = l.length ∧ t = apps (var j) m := by
  induction l using revInd generalizing t with
  | nil => change Beta (var j) _ at a; cases a
  | snoc l v ih =>
    rw [cat] at a
    change Beta (apps (var j) l ⬝ v) t at a
    generalize e : apps (var j) l = u at a
    cases a with
    | root =>
      have s := rigid j (l ++ [v])
      rw [cat,e] at s
      exact (s _ (.spine (.root _ _))).elim
    | appL _ k =>
      subst u
      obtain ⟨m,hm,rfl⟩ := ih k
      exact ⟨m ++ [v],by simp [hm],by rw [cat]; rfl⟩
    | @appR _ _ w _ => subst u; exact ⟨l ++ [w],by simp,by rw [cat]; rfl⟩

theorem to_apps {t : Term} {j : Nat} {l : List Term} (h : Conv t (apps (var j) l)) :
    ∃ m : List Term, m.length = l.length ∧ Steps t (apps (var j) m) := by
  obtain ⟨u,a,b⟩ := h.join
  have e : ∃ m : List Term, m.length = l.length ∧ u = apps (var j) m := by
    clear a
    induction b with
    | refl => exact ⟨_,rfl,rfl⟩
    | tail _ s ih =>
      obtain ⟨z,hz,rfl⟩ := ih
      obtain ⟨w,hw,rfl⟩ := beta_rigid s
      exact ⟨_,hw.trans hz,rfl⟩
  have k : StdRed t u := by
    clear e b
    induction a with
    | refl => exact .refl _
    | tail _ s ih => exact ih.tail s
  clear a b h
  obtain ⟨m,hm,rfl⟩ := e
  suffices ∃ r : List Term, r.length = m.length ∧ Steps t (apps (var j) r) by
    obtain ⟨r,e,s⟩ := this; exact ⟨_,e.trans hm,s⟩
  clear hm
  induction m using revInd generalizing t with
  | nil =>
    change StdRed t (var j) at k
    cases k with | var a => exact ⟨[],rfl,a⟩
  | snoc m v ih =>
    rw [cat] at k
    change StdRed t (apps (var j) m ⬝ v) at k
    cases k with
    | @app _ a b _ _ e s _ =>
      obtain ⟨r,h,d⟩ := ih s
      refine ⟨r ++ [b],by simp [h],?_⟩
      rw [cat]; exact e.trans (liftL d b)

theorem lock {x : Term} (l : List Term) : Steps (apps (wait l.length x) l) x := by
  induction l with
  | nil => exact .refl
  | cons a l ih =>
    have e := SpineStep.root ((wait l.length x).rename Nat.succ) a
    rw [inst_shift] at e
    exact (spine_apps (.single e) l).trans ih

theorem open_frame {n k w : Nat} {x : Term} {m : List Term}
    (run : Steps (test x (k+1)) (apps (var 0) m)) (hm : m.length = k)
    (le : k ≤ w) (y : Term) : Steps (frame n w x y) y := by
  let a := wait w y :: List.replicate k (J n)
  have e := liftσ run (put a)
  have eq : k+1 = a.length := by simp [a]
  rw [eq,test_sub,apps_subst,Term.subst] at e
  rw [split n w k le]
  apply (spine_apps e (List.replicate (w-k) (J n))).trans
  rw [← cat]
  have h := lock (x := y) (m.map (Term.subst (put a)) ++ List.replicate (w-k) (J n))
  rw [List.length_append,List.length_map,List.length_replicate,hm,Nat.add_sub_of_le le] at h
  exact h

theorem aligned {n k : Nat} {x : Term} (le : k ≤ n)
    (a : ∃ m : List Term, m.length = k ∧ Conv (test x (k+1)) (apps (var 0) m)) :
    Steps (Q n ⬝ x) x := by
  obtain ⟨m,hm,cv⟩ := a
  obtain ⟨l,hl,run⟩ := to_apps cv
  have len := hl.trans hm
  have e := SpineStep.root (shell n (var 0)) x
  simp only [inst,shell,frm_sub,many_sub,Term.subst,single] at e
  apply ReflTransGen.head e
  apply (open_frame run len le _).trans
  suffices ∀ r, Steps (many n x r) x from this _
  intro r
  induction r with
  | zero => exact .refl
  | succ r ih => exact (open_frame (w := big n) run len (by have := nt n; omega) _).trans ih

/-- The very same stack template is exposed at the same variable. -/
def Bridge (n : Nat) (t : Term) := ∃ (j : Nat) (l : List Term),
    Steps (t.inst I) (apps (var j) (l.map (Term.subst (single I)))) ∧
    ∀ y, Steps y (Q n) → Steps (t.inst y) (apps (var j) (l.map (Term.subst (single y))))

theorem Bridge.pre {n : Nat} {t u : Term} (h : Bridge n u)
    (a : Steps (t.inst I) (u.inst I))
    (b : ∀ y, Steps y (Q n) → Steps (t.inst y) (u.inst y)) : Bridge n t := by
  obtain ⟨j,l,c,d⟩ := h
  exact ⟨j,l,a.trans c,fun y hy => (b y hy).trans (d y hy)⟩

theorem single_cv {x y : Term} (h : Conv x y) (t : Term) : Conv (t.inst x) (t.inst y) := by
  apply Conv_subst
  rintro (_|i)
  · exact h
  · exact Conv.refl _

theorem align_sub {n : Nat} {x : Term} {l : List Term} (kl : l.length ≤ n)
    (ok : ∃ m : List Term, m.length = l.length ∧ Conv (test (x.inst (Q n)) (l.length+1)) (apps (var 0) m))
    (y : Term) (hy : Steps y (Q n)) :
    Steps ((apps (var 0) (x::l)).inst y) ((apps x l).inst y) := by
  obtain ⟨m,hm,cv⟩ := ok
  have a := single_cv (toHead hy).conv x
  have b : Conv (test (x.inst y) (l.length+1)) (test (x.inst (Q n)) (l.length+1)) := by
    apply Append.congr_apps
    apply a.map
    intro s t k
    suffices ∀ ρ, Beta (s.rename ρ) (t.rename ρ) from this _
    induction k with
    | root => intro ρ; rw [rename_inst]; exact .root _ _
    | appL _ _ ih => exact fun ρ => Beta.appL _ (ih ρ)
    | appR _ _ ih => exact fun ρ => Beta.appR _ (ih ρ)
    | lam _ ih => exact fun ρ => Beta.lam (ih _)
  rw [inst,inst,apps_subst,apps_subst]
  exact spine_apps ((liftL hy _).trans (aligned kl ⟨m,hm,b.trans cv⟩)) _

/-- Induct on the successful run at I. The probe subcall needs no more
steps than the rest of the run; the opening I consumes one step. -/
theorem simulation {t : Term} {j p : Nat} {r : List Term}
    (h : Run p (t.inst I) (apps (var j) r)) :
    ∃ c, ∀ n ≥ c, Answer n c (Bridge n t) (t.inst (Q n)) := by
  induction p using Nat.strongRecOn generalizing t j r with
  | ind p ih =>
    rcases classify t with ⟨i,l,rfl⟩ | ⟨u,rfl⟩ | ⟨u,a⟩
    · cases i with
      | succ i =>
        refine ⟨l.length+1,fun n _ => .inr ⟨i,l.map (Term.subst (single (Q n))),?_,?_,?_⟩⟩
        · rw [inst,apps_subst]; exact Conv.refl _
        · rw [List.length_map,Nat.mul_succ]; omega
        · intro _
          have step (x : Term) : Steps ((apps (var (i+1)) l).inst x)
              (apps (var i) (l.map (Term.subst (single x)))) := by rw [inst,apps_subst]; exact .refl
          exact ⟨i,l,step I,fun y _ => step y⟩
      | zero =>
        cases l with
        | nil =>
          have e : I = apps (var j) r := h.no_spine (by change ∀ z, ¬SpineStep (lam (var 0)) z; intro _ k; cases k)
          cases r using revInd with
          | nil => contradiction
          | snoc _ _ _ => rw [cat] at e; contradiction
        | cons x l =>
          have b : SpineStep (((apps (var 0) (x::l)).inst I)) ((apps x l).inst I) := by
            rw [inst,inst,apps_subst,apps_subst]
            exact spineStep_iff.mpr ⟨var 0,x.inst I,l.map (Term.subst (single I)),rfl,rfl⟩
          cases p with
          | zero =>
            rw [h.eq] at b
            exact (rigid _ _ _ (.spine b)).elim
          | succ p =>
            have tail : Run p ((apps x l).inst I) (apps (var j) r) := by
              cases h with | step a rest => rw [b.deterministic a]; exact rest
            obtain ⟨c,hc⟩ := ih p (Nat.lt_succ_self _) tail
            have e := tail
            rw [inst,apps_subst] at e
            obtain ⟨s,k,v,le,probe⟩ := mock_run (x := x) (l := l) e
            obtain ⟨d,hd⟩ := ih s (by omega) probe
            let D := c+d+l.length
            refine ⟨D+1,fun n hn => ?_⟩
            have kl : l.length ≤ n := by omega
            have u := (hd n (by omega)).mono (d := D) (by omega)
            rw [mock_eq x _ (Q_sub n)] at u
            have eQ : Conv ((apps (var 0) (x::l)).inst (Q n))
                (apps (shell n (x.inst (Q n))) (l.map (Term.subst (single (Q n))))) := by
              rw [inst,apps_subst]; exact Append.congr_apps (Q_app n _) _
            apply Answer.pre _ eQ
            apply transfer (c := D) (g := Bridge n (mock x (l.length+1))) (by omega)
              (by rw [List.length_map]; omega)
            · rw [List.length_map]
              intro ok
              have z := (hc n (by omega)).mono (d := D) (by omega)
              have v := z.imp (g := Bridge n (apps (var 0) (x::l)))
                (fun w => w.pre (.single b) (align_sub kl ok))
              rw [inst,apps_subst] at v
              exact v
            · rw [List.length_map]; exact u
    · have e := h.no_spine (by rw [inst,Term.subst]; intro _ a; cases a)
      rw [inst,Term.subst] at e
      cases r using revInd with
      | nil => contradiction
      | snoc _ _ _ => rw [cat] at e; contradiction
    · have b : SpineStep (t.inst I) (u.inst I) := a.subst _
      cases p with
      | zero => rw [h.eq] at b; exact (rigid _ _ _ (.spine b)).elim
      | succ p =>
        have tail : Run p (u.inst I) (apps (var j) r) := by
          cases h with | step k rest => rw [b.deterministic k]; exact rest
        obtain ⟨c,hc⟩ := ih p (Nat.lt_succ_self _) tail
        exact ⟨c,fun n hn => ((hc n hn).imp (fun w => w.pre (.single b)
          (fun _ _ => .single (a.subst _)))).pre (a.subst _).beta.conv⟩
end Tronci.Guards
