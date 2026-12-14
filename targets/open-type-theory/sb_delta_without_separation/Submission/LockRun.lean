import Submission.Interlock

/-! # Specialising one checkpoint to the stack balance of a key -/
namespace SBInterlock
open Tronci Tronci.Term Tronci.Queries Tronci.Twice Tronci.Guards

theorem emitI : Emits I 0 := by
  refine ⟨ic, ?_, ident _, fun h => ⟨[], rfl, ident h⟩⟩
  intro _ b; cases b with | lam b => cases b

theorem emitQ (n : Nat) : Emits (Q n) (n+1) := by
  refine ⟨Q_closed n, Q_normal n, Guards.consumes n, fun h => ?_⟩
  exact ⟨wait n (many n h (reps n)) :: List.replicate n (J n), by simp, Q_app n h⟩

theorem baseFits {p : Term} {r : Nat} (e : Emits p r) : SBHandshake.Fits base p := by
  refine ⟨fun _ => ⟨⟨Nat.zero_ne_add_one _, ic _⟩, tc _⟩, ?_, e.1, e.2.1, ?_⟩
  · intro _ a
    cases a with | lam a => cases a with
      | appL _ b => cases b with
        | appL _ b => cases b
        | appR _ b => exact emitI.2.1 _ b
      | appR _ b => cases b with | lam b => cases b with | lam b => cases b
  · apply Conv.trans (Beta.root _ _).conv
    exact (Search.l e.2.2.1 T).trans (ident T)

theorem wait_closed {u : Term} (hu : u.Closed) (k : Nat) : (wait k u).Closed := by
  intro i
  rw [← show (wait k u).subst (fun _ => I) = wait k u by rw [wait_sub,hu.subst]]
  exact fresh_sub _ (fun _ => ic _)

private theorem balanced_sub (r : Nat) (x : Term) (σ : Nat → Term) :
    (balanced r x).subst σ = balanced r (x.subst σ) := by
  simp only [balanced, subst, wait_sub, sh_sub, up]

private theorem finish_sub (r : Nat) (σ : Nat → Term) :
    (finish r).map (Term.subst σ) = finish r := by
  simp only [finish, List.map_cons, List.map_append, List.map_replicate, List.map_nil,
    ic.subst, tc.subst]

private theorem body_sub (r m : Nat) (u x : Term) (σ : Nat → Term) :
    (body r m u x).subst σ = body r m (u.subst σ) (x.subst σ) := by
  simp only [body, apps_subst, List.map_append, finish_sub, deck, List.map_replicate,
    List.map_cons, Checkpoint.key_sub, subst, wait_sub, Checkpoint.latch, sh_sub,
    balanced_sub, up]

theorem armed_sub (r m : Nat) (u : Term) (σ : Nat → Term) :
    (armed r m u).subst σ = armed r m (u.subst σ) := by
  simp only [armed, subst, body_sub, sh_sub, up]

theorem via_sub (r : Nat) (z : Term) (σ : Nat → Term) :
    (via r z).subst σ = via r (z.subst σ) := by
  simp only [via, subst, apps_subst, sh_sub, balanced_sub, finish_sub, up]

theorem armed_closed (r m : Nat) {u : Term} (hu : u.Closed) : (armed r m u).Closed := by
  intro i
  rw [← show (armed r m u).subst (fun _ => I) = armed r m u by rw [armed_sub,hu.subst]]
  exact fresh_sub _ (fun _ => ic _)

theorem armed_app (r m : Nat) (u x : Term) :
    Conv (armed r m u ⬝ x) (body r m u x) := by
  apply Conv.trans (Beta.root _ _).conv
  rw [inst, body_sub, show (u.rename Nat.succ).subst (single x) = u from inst_shift _ _]
  exact .refl _

private theorem clear {l : List Term} {n : Nat} (size : l.length = n) (t : Term) :
    Conv (apps (wait n t) l) t := by
  rw [← size]; exact (toHead (Guards.lock l)).conv

private theorem balance (r : Nat) (x h : Term) :
    Conv (apps (balanced r x ⬝ h) (List.replicate r I)) (x ⬝ h) := by
  apply Conv.trans (Append.congr_apps (Beta.root _ _).conv _)
  rw [inst, wait_sub, show (x.rename Nat.succ ⬝ var 0).subst (single h) = x ⬝ h from eta_inst _ _]
  exact clear (List.length_replicate ..) _

private theorem finish_balanced (r : Nat) (x : Term) :
    Conv (apps (balanced r x) (finish r)) (x ⬝ I ⬝ T) := by
  change Conv (apps (balanced r x ⬝ I) (List.replicate r I ++ [T])) _
  rw [cat]
  exact Search.l (balance r x I) _

theorem via_base (r : Nat) : Conv (via r I) base := by
  unfold via
  rw [ic.rename]
  exact ((Append.congr_apps (ident _) _).trans (finish_balanced r (var 0))).map lam Beta.lam

/-- The r slots withheld by `balanced` are supplied from the start of the
checkpoint row, not from the key's reply. -/
private theorem compensate {r b : Nat} (le : r ≤ b) (x z u : Term) (tail : List Term) :
    Conv (apps (balanced r x ⬝ z) (List.replicate b u ++ tail))
      (apps (x ⬝ z) (List.replicate (b-r) u ++ tail)) := by
  apply Conv.trans (Append.congr_apps (Beta.root _ _).conv _)
  rw [inst, wait_sub, show (x.rename Nat.succ ⬝ var 0).subst (single z) = x ⬝ z from eta_inst _ _]
  have split : List.replicate b u = List.replicate r u ++ List.replicate (b-r) u := by
    rw [List.replicate_append_replicate,Nat.add_sub_of_le le]
  rw [split,List.append_assoc,cat]
  exact Append.congr_apps (clear (List.length_replicate ..) _) _

theorem via_armed {r m : Nat} (le : r ≤ m) :
    Conv (via r (Checkpoint.D m)) (armed r m (Checkpoint.junk m)) := by
  have dc : (Checkpoint.D m).Closed := by
    intro i; rw [← Checkpoint.D_sub m (fun _ => I)]; exact fresh_sub _ (fun _ => ic _)
  have jc : (Checkpoint.junk m).Closed := wait_closed ic _
  unfold via armed body
  rw [dc.rename,jc.rename,cat]
  apply Conv.map _ lam Beta.lam
  apply Append.congr_apps
  apply Conv.trans (Checkpoint.D_app _ _).beta.conv
  rw [Checkpoint.outer, Checkpoint.row, Nat.sub_zero]
  exact compensate le _ _ _ _

/-- An actual key compensates the offset: the first b places are now exactly
its reply followed by the shortened prefix. The contents of both are ignored. -/
private theorem consume {p : Term} {r b : Nat} (e : Emits p r) (le : r ≤ b)
    (z u : Term) (tail : List Term) :
    Conv (apps (p ⬝ wait b z) (List.replicate (b-r) u ++ tail)) (apps z tail) := by
  obtain ⟨l,hl,run⟩ := e.2.2.2 (wait b z)
  apply Conv.trans (Append.congr_apps run _)
  rw [← cat, ← List.append_assoc, cat]
  exact Append.congr_apps (clear (by rw [List.length_append,hl,List.length_replicate]; omega) _) _

private theorem inner_ok {p : Term} {r m : Nat} (e : Emits p r) (le : r ≤ m) :
    Conv (Checkpoint.inner m (balanced r p)) (balanced r p) := by
  have big : r ≤ Checkpoint.B m := by have := Checkpoint.B_ge m; omega
  rw [Checkpoint.inner, Checkpoint.row, Nat.sub_zero]
  apply Conv.trans (compensate big _ _ _ _)
  apply Conv.trans (consume e big _ _ _)
  exact (Append.congr_apps (ident _) _).trans (clear (List.length_replicate ..) _)

/-- All u, without a freshness or normality restriction. -/
theorem right_body {p : Term} {r m : Nat} (e : Emits p r) (le : r ≤ m) (u : Term) :
    Conv (body r m u p) T := by
  have test : Conv (apps (p ⬝ wait m (Checkpoint.latch (balanced r p))) (deck r m u))
      (balanced r p) := by
    apply Conv.trans (consume e le _ _ _)
    apply Conv.trans (Append.congr_apps (Checkpoint.latch_app _ _).beta.conv _)
    apply Conv.trans (Append.congr_apps (Checkpoint.key_app _ _).beta.conv _)
    exact (clear (List.length_replicate ..) _).trans (inner_ok e le)
  rw [body,cat]
  exact (Append.congr_apps test _).trans ((finish_balanced r p).trans
    ((Search.l e.2.2.1 T).trans (ident T)))

end SBInterlock
