import Submission.LockForm
import Submission.Delta

/-! Independent checks. No import of Blind, LockMiss, Unpaintable,
HandshakeDiagonal, or the submitted theorem. -/
namespace DeltaReview
open Tronci Tronci.Term Tronci.Queries Tronci.Guards Tronci.Twice
open StatmanBarendregt SBInterlock SBHandshake

/-! Two different numerical answers put a *uniform upper bound* on the
leading arities of **all** successful fillings. Use the older one-argument
head query API, not Run.pull or either guard simulation. -/

def ask (t : Term) (k : Nat) := SBDelta.eqNum ⬝ t ⬝ c k ⬝ var 1 ⬝ var 2 ⬝ I

theorem ask_run {t a : Term} {j : Nat} (h : Conv (t.inst a) (c j)) (k : Nat) :
    HeadRed ((ask t k).inst a) (var (if j = k then 0 else 1) ⬝ I) := by
  have q := (Search.l (Search.r SBDelta.eqNum h) (c k)).trans (SBDelta.eqNum_conv j k)
  have b : Conv (SBDelta.eqNum ⬝ t.inst a ⬝ c k ⬝ var 0 ⬝ var 1)
      (var (if j = k then 0 else 1)) := by
    apply Conv.trans (Search.l (Search.l q _) _)
    split
    · exact Search.yes _ _
    · exact Search.no _ _
  have e : (ask t k).inst a = SBDelta.eqNum ⬝ t.inst a ⬝ c k ⬝ var 0 ⬝ var 1 ⬝ I := by
    simp only [ask, inst, subst, (c_closed k).subst, single, ic.subst]; rfl
  rw [e]; exact toHead (liftL (StdRed.to_var b) I)

theorem numeric_bound {t a b : Term} {j k : Nat} (ha : Conv (t.inst a) (c j))
    (hb : Conv (t.inst b) (c k)) (ne : k ≠ j) :
    ∃ B, ∀ x : Term, ∀ i, Conv (t.inst x) (c i) → arity x ≤ B := by
  obtain ⟨p,l,h⟩ := expose (t := ask t j) (σ := single a) (ask_run ha j)
  have run {x : Term} {i : Nat} (hx : Conv (t.inst x) (c i)) :
      HeadRed (apps (single x p) (l.map (Term.subst (single x)))) (var (if i = j then 0 else 1) ⬝ I) := by
    simpa only [apps_subst, subst] using cancel (h.subst (single x)) (ask_run hx j)
  cases p with
  | zero => exact ⟨l.length, fun x i hx => by simpa [single] using arity_bound (run hx)⟩
  | succ p =>
    have fixed {x : Term} {i : Nat} (hx : Conv (t.inst x) (c i)) : p = if i = j then 0 else 1 := by
      have e := (Relation.reflTransGen_iff_eq (rigid p _)).mp (run hx)
      exact (apps_inj (m := [I]) e.symm).1
    have same := (fixed ha).symm.trans (fixed hb)
    simp [ne] at same

/-- Totality alone, without Paints or its edge inequality. Only the tall
identity pads are needed, and the two compared fillings need not be normal. -/
theorem pad_rigidity {P p : Term} (cp : P.Closed)
    (total : ∀ M N, Fits M N → ∃ j, Conv (P ⬝ M ⬝ N) (c j))
    {r m : Nat} (e : Emits p r) (le : r ≤ m) {u v : Term} {j k : Nat}
    (a : Conv (P ⬝ armed r m u ⬝ p) (c j)) (b : Conv (P ⬝ armed r m v ⬝ p) (c k)) : j = k := by
  let t := P ⬝ armed r m (var 0) ⬝ p
  have plug (x) : t.inst x = P ⬝ armed r m x ⬝ p := by
    simp only [t, inst, subst, cp.subst, armed_sub, single, e.1.subst]
  apply Classical.byContradiction
  intro ne
  obtain ⟨B,hB⟩ := numeric_bound (t := t) (a := u) (b := v) (j := j) (k := k)
    (by rwa [plug]) (by rwa [plug]) (Ne.symm ne)
  let x := wait (B+1) I
  have fit : Fits (armed r m x) p :=
    ⟨armed_closed _ _ (wait_closed ic _), armed_normal _ _ (wait_normal emitI.2.1 _),
      e.1, e.2.1, (armed_app _ _ _ _).trans (right_body e le _)⟩
  obtain ⟨i,hi⟩ := total _ _ fit
  have high (n) : n ≤ arity (wait n I) := by
    induction n with
    | zero => exact Nat.zero_le _
    | succ n ih => rw [wait, arity, ar_ren]; exact Nat.succ_le_succ ih
  exact Nat.not_succ_le_self B (Nat.le_trans (high _) (hB x i (by rwa [plug])))

/-! Attack the choice of the cutoff. At each *fixed* n we can label I
and any key of excess n+1 differently, even ignoring the lock entirely. -/

def tailArgs (n : Nat) := List.replicate n I ++ [lam (c 1), c 0]
def reader (n : Nat) := lam (apps (var 0 ⬝ wait (n+1) I) (tailArgs n))

theorem reader_run (n : Nat) (p : Term) :
    Conv (reader n ⬝ p) (apps (p ⬝ wait (n+1) I) (tailArgs n)) := by
  apply Conv.trans (Beta.root _ _).conv
  simp only [inst, tailArgs, apps_subst, subst, single, wait_sub, ic.subst,
    List.map_append, List.map_replicate, List.map_cons, List.map_nil, (c_closed _).subst]
  exact .refl _

theorem reader_closed (n : Nat) : (reader n).Closed := by
  intro i
  rw [← show (reader n).subst (fun _ => I) = reader n by
    simp only [reader, tailArgs, subst, apps_subst, wait_sub, ic.subst, up,
      List.map_append, List.map_replicate, List.map_cons, List.map_nil, (c_closed _).subst]]
  exact fresh_sub _ (fun _ => ic _)

theorem erase {l : List Term} {m : Nat} (e : l.length = m) (x : Term) :
    Conv (apps (wait m x) l) x := by
  subst m
  induction l with
  | nil => exact .refl _
  | cons a l ih =>
    have b := (Beta.root ((wait l.length x).rename Nat.succ) a).conv
    rw [inst_shift] at b
    exact (Append.congr_apps b l).trans ih

theorem reader_zero (n : Nat) : Conv (reader n ⬝ I) (c 0) := by
  apply (reader_run _ _).trans
  apply (Append.congr_apps (ident _) _).trans
  have split : tailArgs n = (List.replicate n I ++ [lam (c 1)]) ++ [c 0] := by simp [tailArgs]
  rw [split, cat]
  exact (Search.l (erase (by simp) _) _).trans (ident _)

theorem reader_hit (n : Nat) {p : Term} (h : Conv (p ⬝ wait (n+1) I) I) :
    Conv (reader n ⬝ p) (c 1) := by
  apply (reader_run _ _).trans
  apply (Append.congr_apps h _).trans
  rw [tailArgs,cat]
  have skip (k : Nat) : Conv (apps I (List.replicate k I)) I := by
    induction k with
    | zero => exact .refl _
    | succ k ih =>
      rw [List.replicate_succ]; exact (Append.congr_apps (ident _) _).trans ih
  apply (Append.congr_apps (skip n) _).trans
  exact (Search.l (ident _) _).trans (Beta.root _ _).conv

theorem reader_one (n : Nat) {p : Term} (e : Emits p (n+1)) :
    Conv (reader n ⬝ p) (c 1) := by
  obtain ⟨l,hl,h⟩ := e.2.2.2 (wait (n+1) I)
  exact reader_hit n (h.trans (erase hl I))

theorem reader_checkpoint (n : Nat) : Conv (reader (2*n+1) ⬝ Checkpoint.D n) (c 1) := by
  let z := wait (2*n+1+1) I
  apply reader_hit
  apply (Checkpoint.D_app n z).beta.conv.trans
  exact erase (l := wait n (Checkpoint.latch z) :: Checkpoint.row n n 0 (Checkpoint.key n))
    (by rw [List.length_cons, Checkpoint.row_length]; omega) I

theorem ident_not_num (j : Nat) : ¬ Conv I (c j) := by
  have h : (iter (var 1) (var 0) j).Normal := by
    induction j with
    | zero => intro _ e; cases e
    | succ j ih =>
      intro _ e
      cases e with
      | appL _ a => cases a
      | appR _ a => exact ih _ a
  have hn : (c j).Normal := by
    intro _ a; cases a with | lam a => cases a with | lam a => exact h _ a
  intro e
  cases lam.inj (e.eq_of_normal emitI.2.1 hn)

theorem moving_probe (n : Nat) :
    ∃ P, P.Closed ∧ Fits base I ∧ Fits base (Q n) ∧
      Conv (P ⬝ base ⬝ I) (c 0) ∧ Conv (P ⬝ base ⬝ Q n) (c 1) ∧
      Fits (lam T) (wait (n+3) I) ∧ ∀ j, ¬ Conv (P ⬝ lam T ⬝ wait (n+3) I) (c j) := by
  have ignore (M p : Term) : Conv (lam (reader n) ⬝ M ⬝ p) (reader n ⬝ p) := by
    have b := (Beta.root (reader n) M).conv
    rw [inst, (reader_closed n).subst] at b; exact Search.l b p
  have tn : T.Normal := by intro _ a; cases a with | lam a => cases a with | lam a => cases a
  refine ⟨lam (reader n), fun _ => reader_closed n _, baseFits emitI, baseFits (emitQ n),
    (ignore _ _).trans (reader_zero n), (ignore _ _).trans (reader_one n (emitQ n)),
    ⟨fun _ => tc _, ?_, wait_closed ic _, wait_normal emitI.2.1 _, (Beta.root _ _).conv⟩, ?_⟩
  · intro _ a; cases a with | lam a => exact tn _ a
  · have drop : Conv (reader n ⬝ wait (n+3) I) I :=
      (reader_run _ _).trans (erase (l := wait (n+1) I :: tailArgs n) (by simp [tailArgs]) I)
    exact fun j h => ident_not_num j (((ignore _ _).trans drop).symm.trans h)

/-! Recompute the two extremal misses at the minimum common width m = n+1.
Allow an arbitrary payload z; changing F to T on just one side will
produce a non-edge, with both diagonal applications still T. -/

def leftLock (n : Nat) (z : Term) := armed 0 (n+1) (wait ((n+1)+(n+1)+3) z)
def rightLock (n : Nat) (z : Term) := armed (n+1) (n+1) (wait ((n+1)+3) z)

theorem left_cross (n : Nat) {p : Term} (e : Emits p (n+1)) (z : Term) :
    Conv (leftLock n z ⬝ p) z := by
  let u := wait ((n+1)+(n+1)+3) z
  let x := balanced 0 p
  let tail := (List.replicate n u ++ Checkpoint.key (n+1) :: List.replicate (n+1) u) ++ finish 0
  have deck' : deck 0 (n+1) u ++ finish 0 = u :: tail := by
    simp [deck, tail, List.replicate_succ]
  obtain ⟨l,hl,h⟩ := e.2.2.2 (wait (n+1) (Checkpoint.latch x))
  apply (armed_app 0 (n+1) u p).trans
  rw [body, deck']
  apply (Append.congr_apps (h.trans (erase hl _)) _).trans
  apply (Append.congr_apps (Checkpoint.latch_app x u).beta.conv tail).trans
  exact erase (l := x :: tail) (by simp [tail, finish]; omega) z

theorem right_cross (n : Nat) (z : Term) : Conv (rightLock n z ⬝ I) z := by
  let u := wait ((n+1)+3) z
  let x := balanced (n+1) I
  let first := Checkpoint.key (n+1) :: List.replicate n u
  have deck' : deck (n+1) (n+1) u = first ++ [u] := by
    have h : List.replicate n u ++ [u] = List.replicate (n+1) u :=
      List.replicate_append_replicate (n := n) (m := 1) (a := u)
    simp [deck, first, h]
  apply (armed_app (n+1) (n+1) u I).trans
  rw [body, deck', List.append_assoc]
  apply (Append.congr_apps (ident _) _).trans
  rw [cat]
  apply (Append.congr_apps (erase (l := first) (m := n+1) (by simp [first]) _) _).trans
  apply (Append.congr_apps (Checkpoint.latch_app x u).beta.conv (finish (n+1))).trans
  exact erase (l := x :: finish (n+1)) (by simp [finish]) z

theorem vertices (n : Nat) {z : Term} (cz : z.Closed) (nz : z.Normal) :
    Fits (leftLock n z) I ∧ Fits (rightLock n z) (Q n) := by
  have ok {r m : Nat} {p : Term} (e : Emits p r) (le : r ≤ m) (k : Nat) :
      Fits (armed r m (wait k z)) p :=
    ⟨armed_closed _ _ (wait_closed cz _), armed_normal _ _ (wait_normal nz _),
      e.1, e.2.1, (armed_app _ _ _ _).trans (right_body e le _)⟩
  exact ⟨ok emitI (Nat.zero_le _) _, ok (emitQ n) (Nat.le_refl _) _⟩

theorem boundary (n : Nat) :
    Fits (leftLock n F) I ∧ Fits (rightLock n F) (Q n) ∧
    Conv (leftLock n F ⬝ Q n) F ∧ Conv (rightLock n F ⬝ I) F ∧
    Fits (rightLock n T) (Q n) ∧ ¬ Conv (rightLock n T ⬝ I) F := by
  have f := vertices n fc (by intro _ a; cases a with | lam a => cases a with | lam a => cases a)
  have t := vertices n tc (by intro _ a; cases a with | lam a => cases a with | lam a => cases a)
  exact ⟨f.1, f.2, left_cross _ (emitQ _) _, right_cross _ _, t.2,
    fun h => not_conv_T_F ((right_cross n T).symm.trans h)⟩

/-- The totality premise of pad_rigidity is inhabited. A program that
actually calls the lock can return numerals, but loses on a real edge. -/
def applyTest := lam (lam (var 1 ⬝ var 0 ⬝ c 1 ⬝ c 0))

theorem total_control : applyTest.Closed ∧
    (∀ M N, Fits M N → ∃ j, Conv (applyTest ⬝ M ⬝ N) (c j)) ∧ ¬ Paints applyTest := by
  have out (M N) (h : Fits M N) : Conv (applyTest ⬝ M ⬝ N) (c 1) := by
    apply Conv.trans (Beta.appL _ (.root _ _)).conv
    simp only [inst, subst, up, single, h.1.rename, (c_closed _).subst]
    apply Conv.trans (Beta.root _ _).conv
    simp only [inst, subst, single, h.1.subst, (c_closed _).subst]
    exact (Search.l (Search.l h.2.2.2.2 _) _).trans (Search.yes _ _)
  refine ⟨by simp [applyTest, c, iter, Closed, Fresh], fun M N h => ⟨1, out M N h⟩, ?_⟩
  intro good
  obtain ⟨a,b,f,g,_⟩ := boundary 0
  exact good.2.2 _ _ _ _ a b f g ((out _ _ a).trans (out _ _ b).symm)

/-! Can a noncomputable selection of payloads or labels defeat projection?
The answer depends exactly on tag collisions, not on enumerability. -/

def pack (k : Nat) (x y : Term) := lam (var 0 ⬝ c k ⬝ x ⬝ y)
def project := lam (var 0 ⬝ lam (lam (lam (var 2))))

theorem projection_iff (tag : Nat → Nat) (M N : Nat → Term) (v : ∀ i, Fits (M i) (N i)) :
    IsSeparator (fun i => pack (tag i) (M i) (N i)) project ↔ Function.Injective tag := by
  have run (i) : Conv (project ⬝ pack (tag i) (M i) (N i)) (c (tag i)) := by
    have h := v i
    apply Conv.trans (Beta.root _ _).conv
    change Conv (pack _ _ _ ⬝ lam (lam (lam (var 2)))) _
    apply Conv.trans (Beta.root _ _).conv
    simp only [inst, subst, single, (c_closed _).subst, h.1.subst, h.2.2.1.subst]
    apply Conv.trans (Beta.appL _ (.appL _ (.root _ _))).conv
    simp only [inst, subst, up, single, (c_closed _).rename]
    apply Conv.trans (Beta.appL _ (.root _ _)).conv
    simp only [inst, subst, (c_closed _).subst]
    simpa only [inst, (c_closed _).subst] using (Beta.root (c (tag i)) (N i)).conv
  constructor
  · rintro ⟨_, f, inj, out⟩ i j e
    apply inj
    apply (c_conv_iff _ _).mp
    exact (out i).symm.trans ((run i).trans (((c_conv_iff _ _).mpr e).trans
      ((run j).symm.trans (out j))))
  · exact fun inj => ⟨by simp [project, Closed, Fresh], tag, inj, run⟩

#print axioms ask_run
#print axioms numeric_bound
#print axioms pad_rigidity
#print axioms reader_run
#print axioms reader_closed
#print axioms erase
#print axioms reader_zero
#print axioms reader_hit
#print axioms reader_one
#print axioms reader_checkpoint
#print axioms ident_not_num
#print axioms moving_probe
#print axioms left_cross
#print axioms right_cross
#print axioms vertices
#print axioms boundary
#print axioms total_control
#print axioms projection_iff

end DeltaReview
