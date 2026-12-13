import Submission.Scale

/-! A bound is required only on the head spines actually exposed by the
storage operation. The run-length corollary uses the fact that the input
is marked at *every application*, without adding a cost model to the
trusted statement. -/
noncomputable section
namespace Tronci.Machine.Window
open Term Queries Twice Guards Expr

def Observed (w : Nat) (x : Term) : Prop := ∀ (i : Nat) (l : List Term) σ s,
  Steps x (apps (paint 1 σ (apps (var i) l)) s) → l.length ≤ w + 1

theorem scope_fit {t x : Term} {w : Nat} (n : t.Normal) (size : Observed w x) :
    FitsIn w (reachable x) t := by
  have make (i : Nat) (l : List Term) (h : ∀ u ∈ l, FitsIn w (reachable x) u) :
      FitsIn w (reachable x) (apps (var i) l) := by
    apply FitsIn.node _ _ h
    intro σ s k ρ j hj le
    have len := size i l σ s k
    rw [List.length_map] at hj; omega
  induction t with
  | var i => exact make i [] (by simp)
  | lam t ih => exact .lam (ih (fun _ b => n _ (.lam b)))
  | app t u ih ik =>
    have z := ih (fun _ b => n _ (.appL _ b))
    have y := ik (fun _ b => n _ (.appR _ b))
    cases z with
    | lam => exact (n _ (.root _ _)).elim
    | node i l h _ =>
      have e := make i (l ++ [u]) (by
        intro v hv; rcases List.mem_append.mp hv with hv|hv
        · exact h _ hv
        · rw [List.mem_singleton.mp hv]; exact y)
      rw [cat] at e; exact e

theorem suffix {x y u : Term} {p : Nat} (a : Steps x y)
    (b : Run p x (var 0 ⬝ u)) : ∃ q, q ≤ p ∧ Run q y (var 0 ⬝ u) := by
  induction a with
  | refl => exact ⟨p,Nat.le_refl _,b⟩
  | tail _ z ih =>
    obtain ⟨q,le,r⟩ := ih
    obtain ⟨k,lt,h⟩ := reduce r z
    exact ⟨k,by omega,h⟩

theorem observed_of_time {x u : Term} {p w : Nat} (h : Run p x (var 0 ⬝ u)) (le : p ≤ w) :
    Observed w x := by
  intro i l σ s reach
  obtain ⟨q,hq,k⟩ := suffix reach h
  obtain ⟨j,lt,_⟩ := unspine i l σ s k (g := all) trivial
  omega

/-- If one can compute a width for this particular observer, unused data
may have arbitrary degree. This includes arbitrary exact head traces
for which just the running time on the marked input is majorizable. -/
theorem observed {d : Nat → Term} (hd : IsNumeralSystem d) {O : Term} (ho : IsStorageOperator d O)
    (W : V) (ok : ∀ n, ∃ w, Counts (W ⊙ v (d n)) w ∧ FitsIn w (reachable (initial O (d n))) (d n)) :
    IsAdequate d := by
  obtain ⟨co,run⟩ := (isStorageOperator_iff _ _).mp ho
  obtain ⟨f,hf⟩ := Family.extractor O
  let q := fn 1 (val f ◇ (val W ◇ arg 0) ◇ arg 0)
  have extract (n : Nat) : ∃ t, Conv t (d n) ∧ q ⊙ v (d n) = Quote.text t ∧
      HeadRed (initial O (d n)) (var 0 ⬝ t) := by
    obtain ⟨w,count,fit⟩ := ok n
    obtain ⟨t,ct,ht,k⟩ := run n
    have r := initial_run (hd.closed n) (O := O) (u := t) (fun θ h => k θ h _)
    refine ⟨t,ht,?_,r⟩
    simp only [q,fn,apply_bind,eval0,eval,push,hf w _ count]
    exact extract_scoped co (hd.closed n) fit ct r (Relation.ReflTransGen.refl)
  apply Machine.adequate hd (fn 2 (val Quote.eq ◇ (val q ◇ arg 1) ◇ (val q ◇ arg 0)))
  intro m n
  obtain ⟨t,ht,k,et⟩ := extract m
  obtain ⟨u,hu,l,eu⟩ := extract n
  have iff : Quote.lit t = Quote.lit u ↔ m = n := by
    constructor
    · intro eq
      have eq' := Quote.lit_inj eq
      exact (hd.conv_iff m n).mp (ht.symm.trans (eq'.symm ▸ hu))
    · intro eq; subst n; exact congrArg _ (et.output_unique eu)
  simp only [fn,apply_bind,eval0,eval,push,k,l,Quote.text,Quote.equal,iff]

theorem width_bound {d : Nat → Term} (hd : IsNumeralSystem d) {O : Term}
    (ho : IsStorageOperator d O) (W : V)
    (ok : ∀ n, ∃ w, Counts (W ⊙ v (d n)) w ∧ Observed w (initial O (d n))) : IsAdequate d := by
  apply observed hd ho W
  intro n
  obtain ⟨w,c,h⟩ := ok n
  exact ⟨w,c,scope_fit (hd.normal n) h⟩

theorem time_bound {d : Nat → Term} (hd : IsNumeralSystem d) {O : Term}
    (ho : IsStorageOperator d O) (W : V)
    (ok : ∀ n, ∃ w p t, Counts (W ⊙ v (d n)) w ∧ p ≤ w ∧
      Run p (initial O (d n)) (var 0 ⬝ t)) : IsAdequate d := by
  apply width_bound hd ho W
  intro n
  obtain ⟨w,p,t,c,le,r⟩ := ok n
  exact ⟨w,c,observed_of_time r le⟩

end Tronci.Machine.Window
