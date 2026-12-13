import Submission.Reentry

/-! Reachability of callbacks with their entire, possibly unknown,
argument list. The measured length includes untouched stack entries. -/
noncomputable section
namespace Tronci.Machine.Replay
open Term Queries Twice Expr Window Guards

theorem jump_eq {H : V} {k N : Nat} {i : Slot} {gs : List (V → V)} {ts : List Term}
    (rep : Reply H (tagOf k i.a) (fun f => gs.map (· f)) gs.length)
    (chain : Chain N ts gs) :
    ∃ r, GoodStack r ∧ terms r = ts ∧
      drive ⊙ (proxy ⊙ supply N) ⊙ H = i.a ⊙ code ⊙ stack (values r) := by
  obtain ⟨cs,imp,eq⟩ := Replay.advance (proxy ⊙ supply N) gs rep
  obtain ⟨r,h,t,e⟩ := chain.realize imp
  exact ⟨r,h,t,by rw [e,eq,tagOf,snd]⟩

theorem pass {H : V} {i : Slot} {k j : Nat} (gi : Sound i) (le : j < 2*k)
    (eq : ∀ f, H ⊙ f = aliasFn j i.a f) {s : List Slot} (gs : GoodStack s)
    {p u} (run : Run p (apps i.x (terms s)) (var 0 ⬝ u)) :
    ∃ r, GoodStack r ∧ terms r = terms s ∧ proxy ⊙ supply k ⊙ H ⊙ code ⊙ stack (values s) =
      i.a ⊙ code ⊙ stack (values r) := by
  let M := query ⊙ supply k ⊙ H ⊙ stack (values s)
  have call (f) : M ⊙ f = spine (f ⊙ tagOf j i.a) ((forwarded k s).map (· f)) := by
    rw [fw_map]; unfold M; rw [query_eq,eq]; rfl
  have rep : Reply M (tagOf j i.a) (fun f => (forwarded k s).map (· f)) (forwarded k s).length := by
    constructor
    · exact fun _ => List.length_map _
    · exact call
    · intro x f
      rw [call,replace_eq,ite_eq_left rfl,fw_replace k j _ _ _ _ (by intros; omega)]
    · rw [get_eq,gi.projections.1,fw_drain k gs]; exact drain (run_head run)
  rw [execute_eq]
  exact jump_eq (i := i) rep (fw_chain k _ gs (by simp [values]))

theorem pop_view (e : Nat → Slot) (b : Nat → Nat) (k : Nat) (i : Slot) (t : Term) (f : V) :
    view e b (lam t) f ⊙ (f ⊙ tagOf (2*k) i.a) = view (push i e) (push (2*k) b) t f := by
  unfold view; rw [slam]; congr 1; funext j; cases j <;> rfl

theorem move {k N : Nat} {e : Nat → Slot} {b : Nat → Nat} {t : Term} {H : V}
    (ge : ∀ j, Sound (e j)) (sb : Supply k b) (ok : FreeHead t)
    {s : List Slot} (gs : GoodStack s) (le : k+s.length ≤ N)
    (eq : ∀ f, H ⊙ f = spine (view e b t f) ((forwarded k s).map (· f)))
    {p u} (run : Run p (apps (paint 1 (syn e) t) (terms s)) (var 0 ⬝ u)) :
    ∃ i r q, Sound i ∧ GoodStack r ∧ q < p ∧ Run q (apps i.x (terms r)) (var 0 ⬝ u) ∧
      drive ⊙ (proxy ⊙ supply N) ⊙ H = i.a ⊙ code ⊙ stack (values r) := by
  induction ok generalizing k e b s p with
  | node i l kids sep =>
    obtain ⟨q,lt,tail,_⟩ := unspine i l _ _ run (g := all) trivial
    have rep := reply_of_drain ge gs sb sep tail eq
    have chain := raw_chain ge (sb.more (m := N) (by omega)) l kids (fw_chain k N gs le)
    obtain ⟨r,gr,a,z⟩ := jump_eq (i := e i) rep chain
    exact ⟨e i,r,q,ge _,gr,by omega,by rw [a]; exact tail,z⟩
  | @lam t _ ih =>
    rw [paint] at run
    obtain ⟨p',lt,r⟩ := reduce run (step_stack (untag _) _)
    cases s with
    | nil => exact (no_lam (run_head r)).elim
    | cons i s =>
      rw [List.length_cons] at le
      obtain ⟨p'',lt',z⟩ := reduce r (step_stack (unbind _ e i) (terms s))
      have live : ∀ j, Sound (push i e j) := by
        rintro (_|j); exact gs i (by simp); exact ge j
      have back (f) : H ⊙ f = spine (view (push i e) (push (2*k) b) t f)
          ((forwarded (k+1) s).map (· f)) := by
        rw [eq,fw_cons,List.map_cons,scons,aliasFn,pop_view]
      obtain ⟨a,r,q,ga,gr,hq,v,h⟩ := ih live sb.push gs.tail (by omega) back z
      exact ⟨a,r,q,ga,gr,by omega,v,h⟩

theorem simulation (u : Term) (cu : u.Closed) (p : Nat) :
    ∀ i, Sound i → ∀ s, GoodStack s → Run p (apps i.x (terms s)) (var 0 ⬝ u) →
      i.a ⊙ code ⊙ stack (values s) = Quote.text u := by
  induction p using Nat.strongRecOn with
  | ind p ih =>
    intro i gi
    induction gi with
    | stop =>
      intro s gs r
      have eq : terms s = [u] := (apps_inj (j := 0) (m := [u])
        (r.no_spine (fun _ z => rigid 0 (terms s) _ (.spine z)))).2
      cases s with
      | nil => contradiction
      | cons i s =>
        have a := (List.cons.inj eq).1
        have b : s = [] := List.map_eq_nil_iff.mp (List.cons.inj eq).2
        subst s
        change i.x = u at a
        have q := (gs i (by simp)).projections.2 (a.symm ▸ cu)
        rw [a] at q
        change halt ⊙ code ⊙ stack [i.a] = _
        simp only [halt,sim,fn,apply_bind,eval0,eval,push,more,q]
    | ref k j i H gi hj h prev =>
      intro s gs r
      simp only [suspend] at r ⊢
      obtain ⟨s',gs',eq,v⟩ := pass (k := k) (j := j) (H := H) gi hj h gs r
      exact v.trans (prev _ gs' (by rw [eq]; exact r))
    | raw k e b t H ge sb ok h _ =>
      intro s gs r
      simp only [suspend] at r ⊢
      have eq (f) : query ⊙ supply k ⊙ H ⊙ stack (values s) ⊙ f =
          spine (view e b t f) ((forwarded k s).map (· f)) := by
        rw [query_eq,h,fw_map]
      obtain ⟨a,r',q,ga,gr,lt,run,hq⟩ := move ge sb ok gs
        (N := k+(values s).length) (by simp [values]) eq r
      exact (execute_eq k H (values s)).trans (hq.trans (ih q lt a ga r' gr run))
    | src e t ge recu =>
      induction t with
      | var i => exact recu i
      | app t v ht _ =>
        intro s gs r
        have fresh : GoodStack (known e v::s) := by
          intro j hj; rcases List.mem_cons.mp hj with rfl|h
          · exact .src _ _ ge
          · exact gs _ h
        exact (src_app t v (sem e) (values s)).trans (ht _ fresh r)
      | lam t _ =>
        intro s gs r
        cases s with
        | nil => exact (no_lam (run_head r)).elim
        | cons a s =>
          have enter' := SpineStep.root (t.subst (up (syn e))) a.x
          rw [enter,← syn_push] at enter'
          obtain ⟨q,lt,vh⟩ := reduce r (step_stack enter' (terms s))
          have live : ∀ i, Sound (push a e i) := by
            rintro (_|i); exact gs a (by simp); exact ge i
          have out := ih q lt _ (.src (push a e) t live) s gs.tail vh
          change src (lam t) (sem e) ⊙ code ⊙ stack (a.a :: values s) = _
          rw [src_lam,← sem_push]; exact out

end Tronci.Machine.Replay
