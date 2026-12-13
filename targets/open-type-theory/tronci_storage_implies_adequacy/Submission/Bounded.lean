import Submission.Expose

/-! Recover the syntax of the exact representative by a single-sided
simulation. This is stronger than deciding a candidate pair. No bound is
imposed on the number of leading lambdas, on the execution stack length,
on the program, on variable multiplicity, or on the syntax of the answer. -/
noncomputable section
namespace Tronci.Machine.Window
open Term Queries Twice Guards Expr

variable {w : Nat} {g : Scope}

theorem Valid.wraps {s : List Slot} (gs : Valid w g s) : Valid w g (s.map (wrap w)) := by
  intro i hi; obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hi
  exact .ref (gs _ hj)

theorem wrap_terms (w : Nat) (s : List Slot) : terms (s.map (wrap w)) = terms s := by
  rw [terms,List.map_map]; rfl

theorem wrap_values (w : Nat) (s : List Slot) : values (s.map (wrap w)) =
    ((values s).map (sel w ⊙ ·)).map (adapt w ⊙ ·) := by
  simp only [values,List.map_map]; rfl

theorem simulation (u : Term) (cu : u.Closed) (p : Nat) :
    ∀ i, Live w g i → ∀ s, Valid w g s → Run p (apps i.x (terms s)) (var 0 ⬝ u) →
      g.holds (apps i.x (terms s)) →
      i.a ⊙ code ⊙ stack (values s) = Quote.text u := by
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
        have a := (List.cons.inj eq).1
        have b : s = [] := List.map_eq_nil_iff.mp (List.cons.inj eq).2
        subst s
        change i.x = u at a
        have q := (gs i (by simp)).quote (a.symm ▸ cu)
        rw [a] at q
        change stop ⊙ code ⊙ stack [i.a] = _
        simp only [stop,sim,fn,apply_bind,eval0,eval,push,more,q]
    | @ref i _ prev =>
      intro s gs r
      have forward := prev (s.map (wrap w)) gs.wraps
      rw [wrap_terms,wrap_values] at forward
      have z := call (w := w) (s := values s) (tail := values s) (a := i.a)
        (x := sel w ⊙ i.a) (rawArgs := []) rfl (by simp [Ready])
      exact fun scope => z.trans (forward r scope)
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
      exact (call eq ready).trans (out vh reach)
    | prog e t ge recu =>
      induction t with
      | var i => exact recu i
      | app t v ht _ =>
        intro s gs r
        have fresh : Valid w g (trusted e v::s) := by
          intro j hj; rcases List.mem_cons.mp hj with rfl|h
          · exact .prog _ _ ge
          · exact gs _ h
        exact fun scope => (prog_app t v (sem e) (values s)).trans (ht _ fresh r scope)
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
            (fun _ h => gs _ (List.mem_cons_of_mem _ h)) vh (g.next scope (step_stack enter' (terms s)))
          change prog (lam t) (sem e) ⊙ code ⊙ stack (a.a :: values s) = _
          rw [prog_lam,← sem_push]; exact out

def extract (w : Nat) (O : Term) := fn 1 (val (prog O (fun _ => stop)) ◇ val code ◇
  (val cell ◇ (val (adapt w) ◇ arg 0) ◇ (val cell ◇ val stop ◇ val (v T))))

def initial (O t : Term) := O ⬝ paint 1 (syn (fun _ => endSlot)) t ⬝ var 0

theorem extract_scoped {t O u : Term} (co : O.Closed) (ct : t.Closed) (fit : FitsIn w g t)
    (cu : u.Closed) (store : HeadRed (initial O t) (var 0 ⬝ u)) (start : g.holds (initial O t)) :
    extract w O ⊙ v t = Quote.text u := by
  let e := fun _ : Nat => endSlot
  let s := [box w e t,endSlot]
  have env : ∀ i, Live w g (e i) := fun _ => .halt
  have gs : Valid w g s := by
    intro i hi
    simp only [s,List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with rfl|rfl; exact .raw e t env fit; exact .halt
  obtain ⟨p,r⟩ := Run.of_steps (steps_of_head store)
  have out := simulation u cu p _ (.prog e O env) s gs
  change Run p (O.subst (syn e) ⬝ paint 1 (syn e) t ⬝ var 0) _ →
    g.holds (O.subst (syn e) ⬝ paint 1 (syn e) t ⬝ var 0) →
    prog O (sem e) ⊙ code ⊙ stack [adapt w ⊙ rawAt w (sem e) t, stop] = _ at out
  rw [co.subst,rawAt,sclosed ct] at out
  simp only [extract,fn,apply_bind,eval0,eval,push]
  exact out r start

theorem initial_run {t O u : Term} (ct : t.Closed)
    (store : ∀ θ, Conv θ t → HeadRed (O ⬝ θ ⬝ var 0) (var 0 ⬝ u)) :
    HeadRed (initial O t) (var 0 ⬝ u) := by
  apply store; simpa only [ct.subst] using paint_conv t 1 (syn (fun _ => endSlot))

theorem extract_eq {t O u : Term} (co : O.Closed) (ct : t.Closed) (fit : Fits w t)
    (cu : u.Closed) (store : ∀ θ, Conv θ t → HeadRed (O ⬝ θ ⬝ var 0) (var 0 ⬝ u)) :
    extract w O ⊙ v t = Quote.text u :=
  extract_scoped co ct fit cu (initial_run ct store) trivial

theorem fits {d : Nat → Term} (hd : IsNumeralSystem d) (hs : HasStorageOperator d)
    (shape : ∀ n, Fits w (d n)) : IsAdequate d := by
  obtain ⟨O,hO⟩ := hs
  obtain ⟨co,run⟩ := (isStorageOperator_iff _ _).mp hO
  let E := fn 2 (val Quote.eq ◇ (val (extract w O) ◇ arg 1) ◇ (val (extract w O) ◇ arg 0))
  apply Machine.adequate hd E
  intro m n
  obtain ⟨t,ct,ht,k⟩ := run m
  obtain ⟨u,cu,hu,l⟩ := run n
  have a := extract_eq co (hd.closed m) (shape m) ct (fun θ h => k θ h _)
  have b := extract_eq co (hd.closed n) (shape n) cu (fun θ h => l θ h _)
  have iff : Quote.lit t = Quote.lit u ↔ m = n := by
    constructor
    · intro eq
      have eq' := Quote.lit_inj eq
      exact (hd.conv_iff m n).mp (ht.symm.trans (eq'.symm ▸ hu))
    · intro eq; subst n
      apply congrArg Quote.lit
      exact (k _ (Conv.refl _) (var 0)).output_unique (l _ (Conv.refl _) (var 0))
  simp only [E,fn,apply_bind,eval0,eval,push,a,b,Quote.text,Quote.equal,iff]

/-- In particular, every storable system with a fixed bound on branching
is adequate, even those with arbitrarily many uses of a single binder. -/
theorem bounded {d : Nat → Term} (hd : IsNumeralSystem d) (hs : HasStorageOperator d)
    {b : Nat} (shape : ∀ n, Degree b (d n)) : IsAdequate d :=
  fits hd hs (fun n => (shape n).fits)

end Tronci.Machine.Window
