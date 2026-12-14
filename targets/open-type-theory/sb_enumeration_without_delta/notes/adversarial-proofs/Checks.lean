import Support.StatmanBarendregt
import Submission.NonadequateNumeralSystem
import Submission.Runs

/-! Independent attacks on the concrete witness. No import of the target, storage
chain or first-hit search. The negative argument uses standardization to a variable
and elementary stack lemmas, not Nour.no_test or Nour.not_adequate. -/
namespace Review
open Tronci Tronci.Term Tronci.Nour Tronci.Machine Tronci.Queries StatmanBarendregt

/-! The literal successor from Nour (arXiv:0905.0551v1, English §3). -/
def printed := lam (lam (var 0 ⬝ F ⬝ lam (var 2)))

theorem sourceCheck : printed.Closed ∧ ¬ Conv (printed ⬝ num 0) (num 1) ∧
    IsSuccessor num nextNum := by
  refine ⟨by simp [printed, F, Closed, Fresh], ?_, successor⟩
  intro h
  -- Project the payload and feed it one ignored argument.
  have a : Conv (printed ⬝ num 0 ⬝ F ⬝ I) (num 0) := by
    apply Conv.trans (l (l (Beta.root _ _).conv _) _)
    apply Conv.trans (l (Beta.root _ _).conv _)
    exact (l (no F (lam (num 0))) I).trans (Beta.root _ _).conv
  have b := (l ((select 1 F).trans (no _ _)) I).trans (pad_app 0 I)
  have e := (a.symm.trans ((l (l h F) I).trans b)).eq_of_normal (num_normal 0) (pad_normal 0)
  contradiction

/-! Build both fields independently from the same step-first numeral.
The iterator T prepends one vacuous binder to a closed term. -/
def stream := lam (lam (var 0 ⬝ (var 1 ⬝ lam F ⬝ T) ⬝ (var 1 ⬝ T ⬝ I)))

theorem ordered (n : Nat) : Conv (stream ⬝ c n) (num n) := by
  have first : Conv (iter (lam F) T n) (flag n) := by
    cases n with
    | zero => exact .refl _
    | succ n => exact (Beta.root F _).conv
  have second : Conv (iter T I n) (pad n) := by
    clear first
    induction n with
    | zero => exact .refl _
    | succ n ih =>
      apply Conv.trans (r T ih)
      have e := (Beta.root (lam (var 1)) (pad n)).conv
      simpa only [T, pad, inst, subst, up, single, (pad_closed n).rename] using e
  apply Conv.trans (Beta.root _ _).conv
  simp only [inst, subst, up, single, (c_closed n).rename, tc.subst, fc.subst, ic.subst]
  exact (both (r (var 0) ((c_iter n _ _).trans first))
    ((c_iter n _ _).trans second)).map lam Beta.lam

theorem fullRange : IsEnumerator num stream ∧ betaRange num = betaRange (fun k => stream ⬝ c k) := by
  have e : IsEnumerator num stream := ⟨by simp [stream, T, F, I, Closed, Fresh],
    fun k => ⟨k, ordered k⟩, fun n => ⟨n, ordered n⟩⟩
  exact ⟨e, ((isEnumerator_iff num_closed stream).mp e).2⟩

/-! A different route to the obstruction: if arbitrarily long pads allow a
variable answer, the *unfilled* term must itself reach a free answer other than
the hole. No restriction on how often, or under how many binders, it uses slot 0. -/
private def Often (t : Term) := ∀ b, ∃ n ≥ b, ∃ j, Conv (t.inst (pad n)) (var j)

private theorem stuck {t : Term} (h : ∀ u, ¬ SpineStep t u) :
    (∃ a, t = lam a) ∨ ∃ i xs, t = apps (var i) xs := by
  induction t with
  | var i => exact .inr ⟨i, [], rfl⟩
  | lam a => exact .inl ⟨a, rfl⟩
  | app a b ih _ =>
    rcases ih (fun _ e => h _ (.app b e)) with ⟨_, rfl⟩ | ⟨i, xs, rfl⟩
    · exact (h _ (.root _ _)).elim
    · exact .inr ⟨i, xs ++ [b], by rw [cat]; rfl⟩

private theorem plugApps (t y : Term) (xs : List Term) :
    (apps t xs).inst y = apps (t.inst y) (xs.map (·.inst y)) := by
  induction xs generalizing t with
  | nil => rfl
  | cons a xs ih => exact ih (t ⬝ a)

private theorem residual (xs : List Term) (n : Nat) (h : xs.length ≤ n) :
    Steps (apps (pad n) xs) (pad (n - xs.length)) := by
  induction xs generalizing n with
  | nil => exact .refl
  | cons a xs ih =>
    cases n with
    | zero => simp at h
    | succ n =>
      have s : SpineStep (pad (n+1) ⬝ a) (pad n) := by
        simpa only [pad, inst, (pad_closed n).subst] using SpineStep.root (pad n) a
      rw [List.length_cons, Nat.succ_sub_succ_eq_sub]
      exact .head (step_stack s xs) (ih n (Nat.le_of_succ_le_succ h))

private theorem answer {t : Term} (often : Often t) (stop : ∀ u, ¬ SpineStep t u) :
    ∃ i, t = var (i+1) := by
  rcases stuck stop with ⟨a, rfl⟩ | ⟨i, xs, rfl⟩
  · obtain ⟨_, _, j, h⟩ := often 0
    cases StdRed.to_var h using Relation.ReflTransGen.head_induction_on with
    | head s _ => cases s
  obtain ⟨n, hn, j, h⟩ := often xs.length
  rw [plugApps] at h
  let ys := xs.map (·.inst (pad n))
  have len : ys.length = xs.length := List.length_map _
  cases i with
  | zero =>
    have e := (toHead (residual ys n (by omega))).conv.symm.trans h
    have bad := e.eq_of_normal (pad_normal _) (by intro _ z; cases z)
    generalize n - ys.length = q at bad
    cases q <;> cases bad
  | succ i =>
    have run : Steps (apps (var i) ys) (var j) := StdRed.to_var h
    have e := (Relation.reflTransGen_iff_eq (fun _ k => rigid i ys _ (.spine k))).mp run
    have empty : ys = [] := (apps_inj (j := j) (m := []) e.symm).2
    have : xs = [] := List.map_eq_nil_iff.mp empty
    exact ⟨i, by rw [this]; rfl⟩

private theorem openAnswer {t : Term} (often : Often t) : ∃ j, Steps t (var (j+1)) := by
  obtain ⟨n, _, i, h⟩ := often 0
  have run := StdRed.to_var h
  clear h
  generalize eq : t.inst (pad n) = a at run
  induction run using Relation.ReflTransGen.head_induction_on generalizing t with
  | refl =>
    have stop : ∀ u, ¬ SpineStep t u := by
      intro u s
      have z : SpineStep (t.inst (pad n)) (u.inst (pad n)) := s.subst _
      rw [eq] at z; cases z
    obtain ⟨j, rfl⟩ := answer often stop
    exact ⟨j, .refl⟩
  | head step _ ih =>
    by_cases active : ∃ u, SpineStep t u
    · obtain ⟨u, s⟩ := active
      have next : Often u := by
        intro b
        obtain ⟨k, hk, j, e⟩ := often b
        exact ⟨k, hk, j, (s.subst (single (pad k))).beta.conv.symm.trans e⟩
      rw [← eq] at step
      obtain ⟨j, r⟩ := ih next ((s.subst (single (pad n))).deterministic step)
      exact ⟨j, .head s r⟩
    · obtain ⟨j, rfl⟩ := answer often (fun u s => active ⟨u,s⟩)
      exact ⟨j, .refl⟩

/-- Even an open unary test that distinguishes two positives ceases to return
*either* boolean on all sufficiently large positive inputs. -/
theorem cutoff (R : Term) {m n : Nat} (ht : Conv (R ⬝ num (m+1)) T)
    (hf : Conv (R ⬝ num (n+1)) F) :
    ∃ b, ∀ k ≥ b, ¬ Conv (R ⬝ num (k+1)) T ∧ ¬ Conv (R ⬝ num (k+1)) F := by
  let t := R.rename Nat.succ ⬝ lam (var 0 ⬝ F ⬝ var 1) ⬝ var 1 ⬝ var 2
  have plug (k) : t.inst (pad (k+1)) = R ⬝ num (k+1) ⬝ var 0 ⬝ var 1 := by
    simp only [t, inst, subst, single, up, subst_rename, subst_id, (pad_closed _).rename, fc.subst]
    rfl
  have leftAns (k) (e : Conv (R ⬝ num (k+1)) T) : Conv (t.inst (pad (k+1))) (var 0) := by
    rw [plug]; exact (l (l e _) _).trans (yes _ _)
  have rightAns (k) (e : Conv (R ⬝ num (k+1)) F) : Conv (t.inst (pad (k+1))) (var 1) := by
    rw [plug]; exact (l (l e _) _).trans (no _ _)
  have finite : ¬ Often t := by
    intro many
    obtain ⟨j, r⟩ := openAnswer many
    have fixed (k) : Conv (t.inst (pad (k+1))) (var j) := (toHead (liftσ r (single _))).conv
    have bad := ((leftAns m ht).symm.trans (fixed m)).trans ((fixed n).symm.trans (rightAns n hf))
    have norm (i) : (var i).Normal := by intro _ e; cases e
    cases bad.eq_of_normal (norm _) (norm _)
  obtain ⟨b, fail⟩ := Classical.not_forall.mp finite
  exact ⟨b, fun k h => ⟨fun e => fail ⟨k+1, by omega, 0, leftAns k e⟩,
    fun e => fail ⟨k+1, by omega, 1, rightAns k e⟩⟩⟩

/-- A would-be discriminator already fails in row one, on canonical inputs. -/
theorem noRow (R : Term) : ¬ ∀ k, Conv (R ⬝ num (k+1)) (if k = 0 then T else F) := by
  intro row
  obtain ⟨b, h⟩ := cutoff R (m := 0) (n := 1) (row 0) (row 1)
  exact (h (b+1) (Nat.le_succ b)).2 (by simpa using row (b+1))

theorem direct : IsNumeralSystem num ∧ LambdaEnumerable num ∧ ¬ ∃ Δ, IsDiscriminator num Δ := by
  refine ⟨Nour.system, ⟨stream, fullRange.1⟩, ?_⟩
  rintro ⟨Δ, _, eq⟩
  exact noRow (Δ ⬝ num 1) (fun k => by simpa [eq_comm] using eq 1 (k+1))

/-! Now try to defeat the obstruction with a finite table. A pad at index i
selects entry i; that entry ignores exactly the arguments still to come. -/
private def skip : Nat → Term → Term
  | 0, x => x
  | k+1, x => lam (skip k x)

private theorem skipClosed {x} (cx : Term.Closed x) (k) : (skip k x).Closed := by
  induction k with
  | zero => exact cx
  | succ k ih => exact fun i => ih (i+1)

private theorem dropOne {x} (cx : Term.Closed x) (k) (a) :
    Conv (skip (k+1) x ⬝ a) (skip k x) := by
  have e := (Beta.root (skip k x) a).conv
  rw [inst, (skipClosed cx k).subst] at e
  exact e

private def table : Nat → (Nat → Term) → Term → Term
  | 0, f, t => t ⬝ f 0
  | b+1, f, t => table b (fun i => f (i+1)) (t ⬝ skip (b+1) (f 0))

private theorem tableMap (b) (f) {t u} (e : Conv t u) :
    Conv (table b f t) (table b f u) := by
  induction b generalizing t u f with
  | zero => exact l e _
  | succ b ih => exact ih _ (l e _)

private theorem drain (b) (f) {x} (cx : Term.Closed x) :
    Conv (table b f (skip (b+1) x)) x := by
  induction b generalizing f with
  | zero => exact dropOne cx 0 _
  | succ b ih =>
    rw [table]
    exact (tableMap _ _ (dropOne cx (b+1) _)).trans (ih _)

private theorem runTable (b i) (f : Nat → Term) (cf : ∀ j, (f j).Closed) :
    Conv (table b f (pad i)) (if i ≤ b then f i else pad (i - (b+1))) := by
  induction b generalizing f i with
  | zero =>
    cases i with
    | zero => exact ident _
    | succ i =>
      rw [ite_eq_right (Nat.not_succ_le_zero _), Nat.succ_sub_succ_eq_sub]
      exact pad_app i _
  | succ b ih =>
    rw [table]
    cases i with
    | zero =>
      rw [ite_eq_left (Nat.zero_le _)]
      exact (tableMap _ _ (ident _)).trans (drain _ _ (cf 0))
    | succ i =>
      simp only [Nat.succ_le_succ_iff, Nat.succ_sub_succ_eq_sub]
      exact (tableMap _ _ (pad_app i _)).trans (ih i (fun j => f (j+1)) (fun j => cf _))

private def lookup (b : Nat) (f : Nat → Term) := lam (table b f (var 0 ⬝ F))

private theorem lookupClosed (b) (f : Nat → Term) (cf : ∀ j, (f j).Closed) :
    (lookup b f).Closed := by
  intro i
  suffices ∀ t : Term, t.Fresh (i+1) → (table b f t).Fresh (i+1) from
    this _ ⟨Nat.zero_ne_add_one _, fc _⟩
  induction b generalizing f with
  | zero => exact fun _ ht => ⟨ht, cf _ _⟩
  | succ b ih => exact fun _ ht => ih _ (fun j => cf (j+1)) _ ⟨ht, skipClosed (cf 0) _ _⟩

private theorem runLookup (b i) (f : Nat → Term) (cf : ∀ j, (f j).Closed) :
    Conv (lookup b f ⬝ num i) (if i ≤ b then f i else pad (i - (b+1))) := by
  have plug (t : Term) : (table b f t).inst (num i) = table b f (t.inst (num i)) := by
    induction b generalizing t f with
    | zero => simp only [table, inst, subst, (cf 0).subst]
    | succ b ih =>
      rw [table, table, ih (fun j => f (j+1)) (fun j => cf _)]
      simp only [inst, subst, (skipClosed (cf 0) (b+1)).subst]
  apply Conv.trans (Beta.root _ _).conv
  rw [plug]
  exact (tableMap _ _ ((select i F).trans (no _ _))).trans (runTable b i f cf)

private def entry (m n : Nat) := if m = n then T else F
private theorem entryClosed (m n) : (entry m n).Closed := by
  unfold entry; split <;> first | exact tc | exact fc

def finiteDelta (b) := lookup b (fun m => lookup b (entry m))

/-- One term for the whole square [0,b]². In the next column it returns I. -/
theorem finiteSquare (b : Nat) : (finiteDelta b).Closed ∧ ∀ m ≤ b,
    (∀ n ≤ b, Conv (finiteDelta b ⬝ num m ⬝ num n) (if m = n then T else F)) ∧
    Conv (finiteDelta b ⬝ num m ⬝ num (b+1)) I ∧
    ¬ Conv (finiteDelta b ⬝ num m ⬝ num (b+1)) F := by
  have rows (m) := lookupClosed b (entry m) (entryClosed m)
  refine ⟨lookupClosed b _ rows, fun m hm => ?_⟩
  have row := runLookup b m _ rows
  rw [ite_eq_left hm] at row
  have get (n) := (l row (num n)).trans (runLookup b n (entry m) (entryClosed m))
  constructor
  · intro n hn
    have e := get n
    rw [ite_eq_left hn] at e
    exact e
  · have e := get (b+1)
    rw [ite_eq_right (Nat.not_succ_le_self b), Nat.sub_self] at e
    refine ⟨e, fun bad => ?_⟩
    have norm : F.Normal := by intro _ h; cases h with | lam h => cases h with | lam h => cases h
    have eq := (e.symm.trans bad).eq_of_normal (pad_normal 0) norm
    contradiction

/-! Infinite positive control. Fold one base-first Church input to a test and
the other to Scott data. No equality oracle, predecessor, search or storage. -/
private def cons := lam (lam (lam (var 0 ⬝ var 2)))
private def qz := lam (var 0 ⬝ T ⬝ lam F)
private def qs := lam (lam (var 0 ⬝ F ⬝ var 1))
def compareChurch := lam (lam (var 1 ⬝ qz ⬝ qs ⬝ (var 0 ⬝ T ⬝ cons)))

private theorem pop {a : Term} (ha : a.Closed) (z s : Term) :
    Conv (cons ⬝ a ⬝ z ⬝ s) (s ⬝ a) := by
  apply Conv.trans (l (l (Beta.root _ _).conv _) _)
  simp only [inst, subst, up, single, ha.rename]
  apply Conv.trans (l (Beta.root _ _).conv _)
  simp only [inst, subst, up, ha.subst]
  have e := (Beta.root (var 0 ⬝ a) s).conv
  simpa only [inst, subst, single, ha.subst] using e

private theorem testData (m n : Nat) : Conv (iter qs qz m ⬝ iter cons T n)
    (if m = n then T else F) := by
  have data := iter_closed (S := cons) (by simp [cons, Closed, Fresh]) tc
  have tests := iter_closed (S := qs) (O := qz) (by simp [qs, F, Closed, Fresh])
    (by simp [qz, T, F, Closed, Fresh])
  induction m generalizing n with
  | zero =>
    apply Conv.trans (Beta.root _ _).conv
    change Conv (iter cons T n ⬝ T ⬝ lam F) _
    cases n with
    | zero => exact yes _ _
    | succ n =>
      rw [ite_eq_right (Nat.zero_ne_add_one _)]
      exact (pop (data n) _ _).trans (Beta.root F _).conv
  | succ m ih =>
    have e := (Beta.root (lam (var 0 ⬝ F ⬝ var 1)) (iter qs qz m)).conv
    simp only [inst, subst, up, single, (tests m).rename, fc.subst] at e
    apply Conv.trans (l e _)
    apply Conv.trans (Beta.root _ _).conv
    simp only [inst, subst, single, fc.subst, (tests m).subst]
    cases n with
    | zero => exact (yes F _).trans (by simp only [Nat.succ_ne_zero, ite_false]; exact .refl _)
    | succ n => simp only [Nat.succ.injEq]; exact (pop (data n) _ _).trans (ih n)

theorem positive : IsNumeralSystem church ∧ LambdaEnumerable church ∧
    IsDiscriminator church compareChurch := by
  have a : qz.Closed := by simp [qz, T, F, Closed, Fresh]
  have b : qs.Closed := by simp [qs, F, Closed, Fresh]
  have d : cons.Closed := by simp [cons, Closed, Fresh]
  refine ⟨church_numeralSystem, church_enumerable,
    by simp [compareChurch, qz, qs, cons, T, F, Closed, Fresh], fun m n => ?_⟩
  apply Conv.trans (l (Beta.root _ _).conv _)
  simp only [inst, subst, up, single, (church_closed m).rename, a.subst, b.subst, tc.subst, d.subst]
  apply Conv.trans (Beta.root _ _).conv
  simp only [inst, subst, single, (church_closed m).subst, a.subst, b.subst, tc.subst, d.subst]
  exact (both (church_headRed m _ _).conv (church_headRed n _ _).conv).trans (testData m n)

#print axioms positive
#print axioms finiteSquare
#print axioms sourceCheck
#print axioms ordered
#print axioms fullRange
#print axioms openAnswer
#print axioms cutoff
#print axioms noRow
#print axioms direct

end Review
