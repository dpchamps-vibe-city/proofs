import Submission.MeterPad

/-! Simulation up to the first forced gate. The stack at a gate can
itself contain gates, but its length is uniform in the parameter g. -/
noncomputable section
namespace Tronci.Machine.Meter
open Term Queries Twice Guards Window Expr

variable {p w : Nat} {dirty : Prop} {f : V → V} {u : Term}

theorem simulation (n : Nat) : ∀ i, Alive p w dirty f i → Simulates p w dirty f u n i := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro i gi
    induction gi with
    | gate x le =>
      intro s b _ _ _ bd
      have sz := bd.here
      rw [height_apps,ts,List.length_map] at sz
      exact .inl ⟨le,s.length+(w+1),by omega,fun g => ⟨whole s b g,size _ _ _,rfl⟩⟩
    | halt =>
      intro s b gs fs r _
      have e : ts s = [u] := (apps_inj (j := 0) (m := [u])
        (r.no_spine (fun _ z => rigid 0 (ts s) _ (.spine z)))).2
      cases s with
      | nil => contradiction
      | cons i s =>
        have a : i.x = u := (List.cons.inj e).1
        have k : s = [] := List.map_eq_nil_iff.mp (List.cons.inj e).2
        subst s
        refine .inr ⟨i,b,gs _ (by simp),a,fun hb => ⟨hb,?_⟩,fun _ => rfl⟩
        intro nd y h
        have eq : y = apps (var 0) (ts [i]) :=
          (Relation.reflTransGen_iff_eq (fun _ k => rigid 0 (ts [i]) _ (.spine k))).mp h
        rw [eq,height_apps,height,Nat.zero_add,ts,List.length_map]; exact fs hb nd
    | raw e t d ge _ =>
      intro s b gs fs r bd
      change Run n (apps (paint 1 (syntaxOf e) t) (ts s)) _ at r
      change Bound (p+1) (apps (paint 1 (syntaxOf e) t) (ts s)) at bd
      cases t with
      | var j =>
        rw [paint] at r bd
        have z := step_stack (untag (e j).x) (ts s)
        obtain ⟨q,lt,k⟩ := reduce r z
        refine (ih q lt _ (ge j) s b gs fs k (bd.next z)).raw (fun g => ?_) d
        change spine (sub (var j) (runtimeOf e g)) _ = _
        rw [svar]; rfl
      | app t v =>
        rw [paint] at r bd
        have z := step_stack (untag ((foreign e t).x ⬝ (foreign e v).x)) (ts s)
        obtain ⟨q,lt,k⟩ := reduce r z
        have ok : SafeStack p w dirty f (foreign e v :: s) := by
          intro i hi; rcases List.mem_cons.mp hi with rfl|m
          · exact .raw _ _ d ge
          · exact gs _ m
        exact (ih q lt _ (.raw e t d ge) _ b ok (fun _ nd => (nd d).elim) k
          (bd.next z)).raw (fun _ => rfl) d
      | lam t =>
        rw [paint] at r bd
        have z := step_stack (untag (lam (paint 2 (up (syntaxOf e)) t))) (ts s)
        obtain ⟨q,lt,k⟩ := reduce r z
        have bd' := bd.next z
        cases s with
        | nil => exact (no_lam (run_head k)).elim
        | cons a s =>
          have z' := step_stack (foreign_enter t e a) (ts s)
          obtain ⟨q',lt',k'⟩ := reduce k z'
          have gv : ∀ i, Alive p w dirty f (push a e i) := by
            rintro (_|i); exact gs a (by simp); exact ge i
          have rest := ih q' (by omega) _ (.raw _ t d gv) s b
            (fun _ h => gs _ (.tail _ h)) (fun _ nd => (nd d).elim) k' (bd'.next z')
          refine rest.raw (fun g => ?_) d
          change spine (sub (lam t) (runtimeOf e g) ⊙ a.a g) (whole s b g) =
            spine (sub t (runtimeOf (push a e) g)) _
          rw [slam,runtime_push]
    | prog e t ge recu =>
      induction t with
      | var i => exact recu i (fun h => h rfl)
      | app t v ht _ =>
        have gv : Alive p w dirty f (src w e v) := .prog _ _ (fun i h => ge i (fun z => h z.2))
        apply pushing _ gv (j := src w e t) rfl (fun _ => rfl)
        exact ht (fun i h => ge i (fun z => h z.1)) (fun i h => recu i (fun z => h z.1))
      | lam t _ =>
        intro s b gs fs r bd
        cases s with
        | nil => exact (no_lam (run_head r)).elim
        | cons a s =>
          have step := SpineStep.root (t.subst (up (syntaxOf e))) a.x
          rw [enter,← syntax_push] at step
          have z := step_stack step (ts s)
          obtain ⟨q,lt,k⟩ := reduce r z
          have gv : ∀ i, ¬t.Fresh i → Alive p w dirty f (push a e i) := by
            rintro (_|i) h; exact gs a (by simp); exact ge i h
          have small : FitsStack dirty s b := by
            intro hb nd; have h := fs hb nd; simp at h; omega
          have rest := ih q lt _ (.prog _ t gv) s b (fun _ h => gs _ (.tail _ h)) small k (bd.next z)
          refine rest.pre (fun g => ?_) (fun hb => ⟨hb,fun nd after => Bound.prev after z ?_⟩)
          · change spine (loaded (look w ⊙ g) (lam t) (runtimeOf e g) ⊙ a.a g) (whole s b g) =
              spine (loaded (look w ⊙ g) t (runtimeOf (push a e) g)) _
            rw [loaded_lam,runtime_push]
          · simp only [height_apps,src,Term.subst,height,ts,List.length_map,Nat.zero_add]
            exact fs hb nd

end Tronci.Machine.Meter
