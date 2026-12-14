import Submission.KLazy
import Submission.KTwin

/-! The same window machine as `Bounded`, now with a partial postcondition.
The program is unchanged, including how it forwards aliases. -/
noncomputable section
namespace Tronci.Machine.KRead
open Term Expr Queries Window Quote
variable {w : Nat} {g : Scope}

theorem program_part (t : Term) (σ : Nat → Term) (ρ : Nat → V)
    (env : ∀ i, Part 0 (σ i) (ρ i ⊙ left)) : Part 0 (t.subst σ) (prog t ρ ⊙ left) := by
  have h := Part.quote t σ ρ env 0
  cases t with
  | var => exact env _
  | app | lam => simp only [prog,program,eval,fst]; exact h

theorem partial_quote {i : Slot} (h : Live w g i) :
    ∃ y, Strip 0 i.x y ∧ Part 0 y (i.a ⊙ left) := by
  induction h with
  | halt => exact ⟨_,.halt,.hole (Nat.zero_le _)⟩
  | raw e t _ _ =>
    obtain ⟨_,k⟩ := paint_tag t 1 (syn e)
    simp only [box,k]; exact ⟨_,.box,.hole (Nat.zero_le _)⟩
  | ref _ ih =>
    obtain ⟨_,s,p⟩ := ih
    exact ⟨_,s,by rw [wrap,alias_quote]; exact p⟩
  | prog e t _ ih =>
    obtain ⟨σ,hσ⟩ := Classical.axiomOfChoice ih
    exact ⟨_,Strip.program t (σ := syn e) (ξ := σ) (fun i => (hσ i).1),
      program_part t σ (sem e) (fun i => (hσ i).2)⟩

/-- The end instruction reads the unique real argument's left projection.
All steps until then use only the execution component of the closures. -/
theorem simulate {u z : Term} (cut : Strip 0 u z) (p : Nat) :
    ∀ i, Live w g i → ∀ s, Valid w g s → Run p (apps i.x (terms s)) (var 0 ⬝ u) →
      g.holds (apps i.x (terms s)) → Part 0 z (i.a ⊙ code ⊙ stack (values s)) := by
  induction p using Nat.strongRecOn with
  | ind p ih =>
    intro i gi
    induction gi with
    | halt =>
      intro s gs r _
      have eq : terms s = [u] := (apps_inj (j := 0) (m := [u])
        (r.no_spine (fun _ z => rigid 0 (terms s) _ (.spine z)))).2
      cases s with
      | nil => contradiction
      | cons i s =>
        have a : i.x = u := (List.cons.inj eq).1
        have b : s = [] := List.map_eq_nil_iff.mp (List.cons.inj eq).2
        subst s
        obtain ⟨y,t,h⟩ := partial_quote (gs i (by simp))
        rw [a] at t
        rw [t.unique cut] at h
        change Part 0 z (stop ⊙ code ⊙ stack [i.a])
        simp only [stop,sim,fn,apply_bind,eval0,eval,push,more]; exact h
    | @ref i _ prev =>
      intro s gs r
      have forward := prev (s.map (wrap w)) gs.wraps
      rw [wrap_terms,wrap_values] at forward
      have z := call (w := w) (s := values s) (tail := values s) (a := i.a)
        (x := sel w ⊙ i.a) (rawArgs := []) rfl (by simp [Ready])
      rw [wrap,z]; exact forward r
    | raw e t ge ht _ =>
      intro s gs r scope
      obtain ⟨i,f,l,b,q,gi,gl,gb,lt,reach,vh,eq,ready⟩ := exposed e ge ht s gs r scope
      let next := l.map (box w f) ++ b.map (wrap w)
      have good : Valid w g next := by
        intro j hj; rcases List.mem_append.mp hj with h|h
        · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp h; exact gl _ hx
        · exact gb.wraps _ h
      have ts : terms next = l.map (paint 1 (syn f)) ++ terms b := by
        unfold next terms; rw [List.map_append,List.map_map,List.map_map]; rfl
      have vs : values next = (l.map (rawAt w (sem f)) ++
          (values b).map (sel w ⊙ ·)).map (adapt w ⊙ ·) := by
        unfold next values; simp only [List.map_append,List.map_map]; rfl
      have out := ih q lt i gi next good
      rw [ts,vs] at out
      rw [box,call eq ready]; exact out vh reach
    | prog e t ge recu =>
      induction t with
      | var i => exact recu i
      | app t v ht _ =>
        intro s gs r
        have fresh : Valid w g (trusted e v::s) := by
          intro j hj; rcases List.mem_cons.mp hj with rfl|h
          · exact .prog _ _ ge
          · exact gs _ h
        simp only [trusted,prog_app]; exact ht _ fresh r
      | lam t _ =>
        intro s gs r
        cases s with
        | nil => exact (no_lam (run_head r)).elim
        | cons a s =>
          have enter' := SpineStep.root (t.subst (up (syn e))) a.x
          rw [enter,← syn_push] at enter'
          obtain ⟨q,lt,vh⟩ := reduce r (step_stack enter' (terms s))
          intro scope
          have live : ∀ i, Live w g (push a e i) := by
            rintro (_|i); exact gs a (by simp); exact ge i
          have out := ih q lt _ (.prog (push a e) t live) s
            (fun _ h => gs _ (.tail _ h)) vh (g.next scope (step_stack enter' (terms s)))
          change Part 0 z (prog (lam t) (sem e) ⊙ code ⊙ stack (a.a :: values s))
          rw [prog_lam,← sem_push]; exact out

theorem extract_part {t O u z : Term} (co : O.Closed) (ct : t.Closed) (fit : FitsIn w g t)
    (cut : Strip 0 u z) (store : HeadRed (initial O t) (var 0 ⬝ u)) (start : g.holds (initial O t)) :
    Part 0 z (extract w O ⊙ v t) := by
  let e := fun _ : Nat => endSlot
  let s := [box w e t,endSlot]
  have env : ∀ i, Live w g (e i) := fun _ => .halt
  have gs : Valid w g s := by
    intro i hi
    simp only [s,List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with rfl|rfl; exact .raw e t env fit; exact .halt
  obtain ⟨p,r⟩ := Run.of_steps (steps_of_head store)
  have out := simulate cut p _ (.prog e O env) s gs
  change Run p (O.subst (syn e) ⬝ paint 1 (syn e) t ⬝ var 0) _ →
    g.holds (O.subst (syn e) ⬝ paint 1 (syn e) t ⬝ var 0) →
    Part 0 z (prog O (sem e) ⊙ code ⊙ stack [adapt w ⊙ rawAt w (sem e) t, stop]) at out
  rw [co.subst,rawAt,sclosed ct] at out
  simp only [extract,fn,apply_bind,eval0,eval,push]
  exact out r start
end Tronci.Machine.KRead
