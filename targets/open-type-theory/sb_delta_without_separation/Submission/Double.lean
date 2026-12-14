import Submission.Wall

/-! Unobservable branching already occurs on a family with at most two
uses per binder. Retaining syntax through an aligned checkpoint also
rules out using the same family as a storage counterexample. -/
namespace Tronci.Guards.Checkpoint
open Term Search Queries Twice Relation

def Sync (n : Nat) (t : Term) := ∃ (j : Nat) (l : List Term),
    Steps (t.inst I) (apps (var j) (l.map (Term.subst (single I)))) ∧
    ∀ y, Steps y (D n) → Steps (t.inst y) (apps (var j) (l.map (Term.subst (single y))))

theorem Sync.pre {n : Nat} {t u : Term} (h : Sync n u)
    (a : Steps (t.inst I) (u.inst I))
    (b : ∀ y, Steps y (D n) → Steps (t.inst y) (u.inst y)) : Sync n t := by
  obtain ⟨j,l,c,d⟩ := h
  exact ⟨j,l,a.trans c,fun y hy => (b y hy).trans (d y hy)⟩

theorem cross {n : Nat} {x : Term} {l : List Term} (kl : l.length ≤ n)
    (ok : ∃ m : List Term, m.length = l.length ∧ Conv (test (x.inst (D n)) (l.length+1)) (apps (var 0) m))
    (y : Term) (hy : Steps y (D n)) :
    Steps ((apps (var 0) (x::l)).inst y) ((apps x l).inst y) := by
  obtain ⟨m,hm,cv⟩ := ok
  have a := single_cv (toHead hy).conv x
  have b := Append.congr_apps (a.map (rename (· + (l.length+1))) (by
    intro s t h
    suffices ∀ ρ, Beta (s.rename ρ) (t.rename ρ) from this _
    induction h with
    | root => intro ρ; rw [rename_inst]; exact .root _ _
    | appL _ _ ih => exact fun ρ => Beta.appL _ (ih ρ)
    | appR _ _ ih => exact fun ρ => Beta.appR _ (ih ρ)
    | lam _ ih => exact fun ρ => Beta.lam (ih _))) (vars (l.length+1))
  rw [inst,inst,apps_subst,apps_subst]
  exact spine_apps ((liftL hy _).trans (aligned kl ⟨m,hm,b.trans cv⟩)) _

theorem simulate {t : Term} {j p : Nat} {r : List Term}
    (h : Run p (t.inst I) (apps (var j) r)) :
    ∃ c, ∀ n ≥ c, Result n c (Sync n t) (t.inst (D n)) := by
  induction p using Nat.strongRecOn generalizing t j r with
  | ind p ih =>
    rcases classify t with ⟨i,l,rfl⟩ | ⟨u,rfl⟩ | ⟨u,a⟩
    · cases i with
      | succ i =>
        refine ⟨l.length,fun n _ => .inr ⟨i,l.map (Term.subst (single (D n))),?_,?_,.inr ⟨by simp,?_⟩⟩⟩
        · rw [inst,apps_subst]; exact Conv.refl _
        · rw [List.length_map,Nat.mul_succ]; omega
        · have step (x : Term) : Steps ((apps (var (i+1)) l).inst x)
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
            rw [inst,apps_subst] at tail
            obtain ⟨s,k,v,le,probe⟩ := mock_run (x := x) (l := l) tail
            obtain ⟨d,hd⟩ := ih s (by omega) probe
            let C := c+d+l.length
            refine ⟨C+1,fun n hn => ?_⟩
            have kl : l.length ≤ n := by omega
            have u := (hd n (by omega)).mono (d := C) (by omega) id
            rw [mock_eq x _ (D_sub n)] at u
            rw [inst,apps_subst,List.map_cons]
            change Result n (C+1) _ (apps (D n ⬝ x.inst (D n)) (l.map (Term.subst (single (D n)))))
            apply Checkpoint.transfer (c := C) (Q := Sync n (mock x (l.length+1))) (by omega)
              (by rw [List.length_map]; omega)
            · rw [List.length_map]
              intro ok
              have z := (hc n (by omega)).mono (d := C) (by omega)
                (Q := Sync n (apps (var 0) (x::l))) (fun a => a.pre (.single b) (cross kl ok))
              rw [inst,apps_subst] at z; exact z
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
        exact ⟨c,fun n le => ((hc n le).mono (Nat.le_refl c) (Q := Sync n t) (fun z => z.pre (.single b)
          (fun _ _ => .single (a.subst _)))).pre (a.subst _).beta.conv⟩

theorem limit {t : Term} {j : Nat} {l : List Term}
    (h : Conv (t.inst I) (apps (var j) l)) :
    ∃ N, ∀ n ≥ N, ∀ i r, Conv (t.inst (D n)) (apps (var i) r) → r.length ≤ n → Sync n t := by
  obtain ⟨_,_,s⟩ := to_apps h
  obtain ⟨_,a⟩ := Run.of_steps s
  obtain ⟨c,e⟩ := simulate a
  refine ⟨c,fun n le i r cv len => ?_⟩
  rcases e n le with tall|⟨j,m,k,_,wall|good⟩
  · exact (tall_excludes tall (by rw [cap_eq]; have := budget le; omega) cv).elim
  · obtain ⟨u,hu,s⟩ := to_apps cv
    obtain ⟨v,hv,k⟩ := to_apps k
    have eq := (apps_inj (rigid_end (toHead s) (toHead k) (rigid j v))).2
    have long := wall.long; rw [← hv,← eq,hu] at long; omega
  · exact good.2

theorem consumes (n : Nat) : Conv (D n ⬝ I) I := by
  apply HeadRed.conv; apply toHead
  apply aligned (Nat.zero_le n)
  exact ⟨[],rfl,ident _⟩

theorem no_test : ¬ ∃ E, E.Closed ∧ Conv (E ⬝ I) T ∧ ∀ n, Conv (E ⬝ D n) F := by
  rintro ⟨E,c,a,b⟩
  let t := E ⬝ var 0 ⬝ var 1 ⬝ var 2
  have sub (x : Term) : t.inst x = E ⬝ x ⬝ var 0 ⬝ var 1 := by
    simp only [t,inst,Term.subst,c.subst,single]
  have base : Conv (t.inst I) (var 0) := by
    rw [sub]; exact (l (l a _) _).trans (yes _ _)
  obtain ⟨N,g⟩ := Checkpoint.limit (j := 0) (l := []) base
  have bad : Conv (t.inst (D N)) (var 1) := by
    rw [sub]; exact (l (l (b N) _) _).trans (no _ _)
  obtain ⟨j,s,u,v⟩ := g N (Nat.le_refl _) 1 [] bad (Nat.zero_le _)
  have h := rigid_end (toHead u) (toHead (StdRed.to_var base)) (rigid 0 [])
  have k := rigid_end (toHead (v _ .refl)) (toHead (StdRed.to_var bad)) (rigid 1 [])
  exact Nat.zero_ne_one ((apps_inj (m := []) (j := 0) h).1.symm.trans (apps_inj (m := []) (j := 1) k).1)

end Tronci.Guards.Checkpoint
