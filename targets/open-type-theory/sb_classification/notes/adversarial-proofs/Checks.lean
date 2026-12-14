import Support.StatmanBarendregt
import Submission.Basic
import Submission.Standard
import Submission.Delta
import Mathlib.Tactic.DeriveCountable

/-!
Independent profile probes. The only submission dependencies are generic
substitution/booleans, spine factorization and a Church numeral comparator
(for the positive control). No classification, application-graph, submitted
storage construction or negative witness.
-/
namespace ProfileProbe
open Tronci Tronci.Term Tronci.Machine Tronci.Queries StatmanBarendregt Relation

def pad : Nat → Term
  | 0 => I
  | k+1 => lam (pad k)

theorem closed (k) : (pad k).Closed := by
  induction k with
  | zero => exact ic
  | succ k ih => exact fun i => ih (i+1)

theorem normal (k) : (pad k).Normal := by
  induction k with
  | zero => intro _ h; cases h with | lam e => cases e
  | succ k ih => intro _ h; cases h with | lam e => exact ih _ e

theorem injective : Function.Injective pad := by
  intro m n e
  induction m generalizing n with
  | zero => cases n with
    | zero => rfl
    | succ n => cases n <;> simp [pad, I] at e
  | succ m ih => cases n with
    | zero => cases m <;> simp [pad, I] at e
    | succ n => exact congrArg Nat.succ (ih (lam.inj e))

theorem family : IsNormalFamily pad := ⟨normal,closed,injective⟩

-- If evaluation ever demands the unknown input, it does so with a fixed
-- finite stack. A pad at least that deep consumes it, leaving a lambda.
def Demand (t : Term) := ∃ k, ∀ n, Steps (t.inst (pad (n+k))) (pad n)

theorem push {a : Term} (d : Demand a) (b : Term) : Demand (a ⬝ b) := by
  obtain ⟨k,h⟩ := d
  refine ⟨k+1, fun n => ?_⟩
  rw [← Nat.add_assoc, Nat.add_right_comm n k 1]
  apply (liftL (h (n+1)) _).tail
  have s := SpineStep.root (pad n) (b.inst (pad (n+1+k)))
  simp only [inst, (closed n).subst] at s
  exact s

-- An open spine step either exists already, or was enabled by the filling.
theorem pull {t x y : Term} (h : SpineStep (t.inst x) y) :
    Demand t ∨ ∃ u, SpineStep t u := by
  induction t generalizing y with
  | var i => cases i with
    | zero => exact .inl ⟨0, fun _ => .refl⟩
    | succ i => cases h
  | lam => cases h
  | app a b ih _ =>
    change SpineStep (a.inst x ⬝ b.inst x) y at h
    generalize e : a.inst x = v at h
    cases h with
    | app _ s =>
      rw [← e] at s
      rcases ih s with d | ⟨u,k⟩
      · exact .inl (push d b)
      · exact .inr ⟨_,.app b k⟩
    | root =>
      cases a with
      | app => contradiction
      | lam => exact .inr ⟨_,.root _ _⟩
      | var i => cases i with
        | zero => exact .inl (push ⟨0, fun _ => .refl⟩ b)
        | succ i => contradiction

inductive Tip : Term → Prop
  | bare (i) : Tip (var i)
  | arg (i) (a) : Tip (var i ⬝ a)

theorem Tip.stop {z} (h : Tip z) : ∀ y, ¬HeadStep z y := by
  intro _ e
  cases h with
  | bare => cases e with | spine s => cases s
  | arg => cases e with | spine s => cases s with | app _ s => cases s

theorem peel {t x z : Term} (r : HeadRed (t.inst x) z) (o : Tip z) :
    Demand t ∨ ∃ u, HeadRed t u ∧ u.inst x = z := by
  generalize eq : t.inst x = a at r
  induction r using ReflTransGen.head_induction_on generalizing t with
  | refl => exact .inr ⟨_,.refl,eq⟩
  | head e rest ih =>
    cases e with
    | lam =>
      have stay {u v} (h : HeadRed u v) (l : ∃ a, u = lam a) : ∃ b, v = lam b := by
        induction h with
        | refl => exact l
        | tail _ s ih =>
          obtain ⟨a,rfl⟩ := ih
          cases s with
          | spine k => cases k
          | lam => exact ⟨_,rfl⟩
      obtain ⟨b,rfl⟩ := stay rest ⟨_,rfl⟩
      cases o
    | spine s =>
      rw [← eq] at s
      rcases pull s with d | ⟨u,h⟩
      · exact .inl d
      rcases ih (t := u) ((h.subst (single x)).deterministic s) with ⟨k,d⟩ | ⟨v,p,q⟩
      · exact .inl ⟨k, fun n => .head (h.subst _) (d n)⟩
      · exact .inr ⟨v,h.headRed.trans p,q⟩

variable {f : Nat → Nat}

theorem ends {x a b} (e : HeadRed x a) (u : Tip a) (h : HeadRed x b) (v : Tip b) : a = b := by
  rcases ReflTransGen.total_of_right_unique (r := HeadStep)
    (fun _ _ _ p q => p.deterministic q) e h with s | s
  · exact ((reflTransGen_iff_eq u.stop).mp s).symm
  · exact (reflTransGen_iff_eq v.stop).mp s

theorem expose {t : Term} (big : ∀ n, n ≤ f n)
    (all : ∀ n, ∃ z, HeadRed (t.inst (pad (f n))) z ∧ Tip z)
    {z} (run : HeadRed (t.inst (pad (f 0))) z) (tip : Tip z) :
    ∃ u, HeadRed t u ∧ u.inst (pad (f 0)) = z := by
  rcases peel run tip with ⟨k,d⟩ | ok
  · obtain ⟨z,h,o⟩ := all k
    have s := d (f k - k)
    rw [Nat.sub_add_cancel (big k)] at s
    have stop : ∀ v, ¬HeadStep (pad (f k - k)) v := fun v e => normal _ v e.beta
    have impossible (i) : ¬Tip (pad i) := by
      cases i <;> intro e <;> simp only [pad,I] at e <;> cases e
    rcases ReflTransGen.total_of_right_unique (r := HeadStep)
      (fun _ _ _ p q => p.deterministic q) (toHead s) h with e | e
    · rw [(reflTransGen_iff_eq stop).mp e] at o; exact (impossible _ o).elim
    · rw [← (reflTransGen_iff_eq o.stop).mp e] at o; exact (impossible _ o).elim
  · exact ok

theorem atom {a i k} (e : a.inst (pad k) = var i) : a = var (i+1) := by
  cases a with
  | var j => cases j with
    | zero => cases k <;> cases e
    | succ j => exact congrArg (fun n => var (n+1)) (var.inj e)
  | app | lam => contradiction

theorem cell {a i k b} (e : a.inst (pad k) = var i ⬝ b) :
    ∃ u, a = var (i+1) ⬝ u := by
  cases a with
  | var j => cases j with
    | zero => cases k <;> cases e
    | succ j => contradiction
  | app l r => exact ⟨r,congrArg (· ⬝ r) (atom (app.inj e).1)⟩
  | lam => contradiction

-- Fuse two outputs. Mismatched constructors are replaced by I. The
-- construction commutes with plugging a *common* template, even if its
-- variables are repeated or the two substitutions contain the observer.
def fuse : Term → Term → Term
  | var i, var _ => var i
  | app a b, app c d => fuse a c ⬝ fuse b d
  | lam a, lam b => lam (fuse a b)
  | _, _ => I

theorem fuse_rename (s t : Term) (ρ) :
    fuse (s.rename ρ) (t.rename ρ) = (fuse s t).rename ρ := by
  induction s generalizing t ρ with
  | var => cases t <;> rfl
  | app _ _ h k => cases t <;> simp [rename, fuse, ic.rename, h, k]
  | lam _ h => cases t <;> simp [rename, fuse, ic.rename, h]

theorem fuse_subst (s : Term) (σ ξ) :
    fuse (s.subst σ) (s.subst ξ) = s.subst (fun i => fuse (σ i) (ξ i)) := by
  induction s generalizing σ ξ with
  | var => rfl
  | app _ _ h k => simp only [subst, fuse, h, k]
  | lam _ h =>
    simp only [subst, fuse, h]
    congr 2
    funext i; cases i with
    | zero => rfl
    | succ => exact fuse_rename _ _ _

theorem fuse_pair (a : Term) (k) :
    fuse (a.inst (pad k)) (a.inst (I ⬝ pad k)) = a.inst I := by
  unfold inst
  rw [fuse_subst]
  congr 1
  funext i; cases i with
  | zero => cases k <;> rfl
  | succ => rfl

-- One output context cannot give Krivine templates for two different pads.
theorem noK (big : ∀ n, n ≤ f n) (inj : Function.Injective f) :
    ¬HasKrivineStorageOperator (pad ∘ f) := by
  rintro ⟨O,h⟩
  obtain ⟨co,store⟩ := (isKrivineStorageOperator_iff _ _).mp h
  let t := O ⬝ var 0 ⬝ var 1
  have plug (x) : t.inst x = O ⬝ x ⬝ var 0 := by
    simp only [t, inst, subst, co.subst, single]
  have all (n) : ∃ z, HeadRed (t.inst (pad (f n))) z ∧ Tip z := by
    obtain ⟨_,_,h⟩ := store n
    obtain ⟨_,e⟩ := h _ (.refl _)
    rw [plug]; exact ⟨_,e (var 0),.arg _ _⟩
  obtain ⟨_,_,r⟩ := store 0
  obtain ⟨_,r⟩ := r _ (.refl _)
  have run := r (var 0)
  rw [← plug] at run
  obtain ⟨a,ra,ea⟩ := expose big all run (.arg _ _)
  obtain ⟨u,rfl⟩ := cell ea
  have same (n) : Conv (u.inst I) (pad (f n)) := by
    obtain ⟨τ,ct,hτ⟩ := store n
    have matchAt (x : Term) (cx : Conv x (pad (f n))) : ∃ σ, u.inst x = τ.subst σ := by
      obtain ⟨_,p⟩ := hτ x cx
      have q : HeadRed (t.inst x) (var 0 ⬝ u.inst x) := ra.subst (single x)
      rw [plug] at q
      exact ⟨_,q.output_unique (p (var 0))⟩
    obtain ⟨σ,s⟩ := matchAt _ (.refl _)
    obtain ⟨ξ,x⟩ := matchAt _ (ident _)
    rw [← fuse_pair u (f n),s,x,fuse_subst]
    simpa only [Function.comp_apply, (closed (f n)).subst] using
      cv_sub ct (fun i => fuse (σ i) (ξ i))
  exact Nat.zero_ne_one (inj ((family.conv_iff _ _).mp ((same 0).symm.trans (same 1))))

-- To evade the obstruction a separator might encode *all* the information
-- below the head of a Church numeral. Inspect the successive tails too.
def word (k) := iter (var 0) (var 1) k

theorem word_normal (k) : (word k).Normal := by
  induction k with
  | zero => intro _ s; cases s
  | succ k ih =>
    intro _ e; cases e with
    | appL _ s => cases s
    | appR _ s => exact ih _ s

theorem view0 {t} (h : Conv t (word 0)) : HeadRed t (var 1) := toHead (StdRed.to_var h)

theorem view1 {t k} (h : Conv t (word (k+1))) :
    ∃ a, HeadRed t (var 0 ⬝ a) ∧ Conv a (word k) := by
  have e : StdRed t (var 0 ⬝ word k) := StdRed.of_conv h (word_normal (k+1))
  cases e with | app p q r =>
    cases q with | var s => exact ⟨_, toHead (p.trans (liftL s _)), r.conv⟩

theorem word_tip {t k} (a : Conv t (word k)) : ∃ z, HeadRed t z ∧ Tip z := by
  cases k with
  | zero => exact ⟨_,view0 a,.bare _⟩
  | succ => obtain ⟨_,r,_⟩ := view1 a; exact ⟨_,r,.arg _ _⟩

theorem constant (big : ∀ n, n ≤ f n) {g : Nat → Nat} {t : Term}
    (h : ∀ n, Conv (t.inst (pad (f n))) (word (g n))) : ∀ n, g n = g 0 := by
  suffices ∀ k, g 0 = k → ∀ n, g n = k from this _ rfl
  intro k
  induction k generalizing g t with
  | zero =>
      intro e n
      have base := h 0
      rw [e] at base
      obtain ⟨a,p,q⟩ := expose big (fun j => word_tip (h j)) (view0 base) (.bare _)
      rw [atom q] at p
      have out : HeadRed (t.inst (pad (f n))) (var 1) := p.subst (single _)
      have v := h n
      cases j : g n with
      | zero => rfl
      | succ m =>
        rw [j] at v
        obtain ⟨_,s,_⟩ := view1 v
        cases ends out (.bare _) s (.arg _ _)
  | succ k ih =>
      intro e n
      have base := h 0
      rw [e] at base
      obtain ⟨_,r,_⟩ := view1 base
      obtain ⟨a,p,q⟩ := expose big (fun j => word_tip (h j)) r (.arg _ _)
      obtain ⟨u,rfl⟩ := cell q
      have tail (j) : g j = (g j).pred+1 ∧ Conv (u.inst (pad (f j))) (word (g j).pred) := by
        have out : HeadRed (t.inst (pad (f j))) (var 0 ⬝ u.inst (pad (f j))) := p.subst (single _)
        have v := h j
        cases d : g j with
        | zero => rw [d] at v; cases ends out (.arg _ _) (view0 v) (.bare _)
        | succ m =>
          rw [d] at v
          obtain ⟨_,s,c⟩ := view1 v
          rw [out.output_unique s]
          exact ⟨rfl,c⟩
      have z := ih (g := fun j => (g j).pred) (t := u) (fun j => (tail j).2) (by simp [e]) n
      exact (tail n).1.trans (congrArg Nat.succ z)

theorem noSep (big : ∀ n, n ≤ f n) : ¬Separable (pad ∘ f) := by
  rintro ⟨D,hD,g,inj,out⟩
  let t := D ⬝ var 0 ⬝ var 1 ⬝ var 2
  have h (n) : Conv (t.inst (pad (f n))) (word (g n)) := by
    simp only [t,inst,subst,hD.subst,single]
    exact (l (l (out n) _) _).trans (c_iter _ _ _)
  exact Nat.one_ne_zero (inj (constant big h 1))

theorem noZero (big : ∀ n, n ≤ f n) : ¬ ∃ Z, IsZeroTest (pad ∘ f) Z := by
  rintro ⟨Z,hZ,zero,pos⟩
  let t := Z ⬝ var 0 ⬝ var 2 ⬝ (var 1 ⬝ var 2)
  let g := fun n : Nat => if n = 0 then 0 else 1
  have h (n) : Conv (t.inst (pad (f n))) (word (g n)) := by
    simp only [t,inst,subst,hZ.subst,single]
    cases n with
    | zero => exact (l (l zero _) _).trans (yes _ _)
    | succ n => exact (l (l (pos n) _) _).trans (no _ _)
  exact Nat.one_ne_zero (constant big h 1)

theorem noDelta (big : ∀ n, n ≤ f n) : ¬ ∃ Δ, IsDiscriminator (pad ∘ f) Δ := by
  rintro ⟨_,h⟩
  exact noZero big ⟨_,h.zeroTest (closed _)⟩

-- Count the lambda nodes directly with the three handlers. The payload at
-- the variable node is ignored, so this tests depth, not the numeral code.
theorem countCode (k) : Conv (syntaxCode (pad k) ⬝ lam (var 2) ⬝ I ⬝ var 0) (word (k+1)) := by
  let h := lam (var 2)
  let b := ((codeBody (pad k)).subst (up (up (single h)))).subst (up (single I))
  apply (l (l (Beta.root _ h).conv I) (var 0)).trans
  apply (l (Beta.root _ I).conv (var 0)).trans
  apply (Beta.root b (var 0)).conv.trans
  unfold b
  induction k with
  | zero => exact r (var 0) (Beta.root (var 2) (church 0)).conv
  | succ k ih => exact r (var 0) ih

theorem noQuote (big : ∀ n, n ≤ f n) (inj : Function.Injective f) :
    ¬ ∃ Q, IsQuoter (pad ∘ f) Q := by
  rintro ⟨Q,cQ,q⟩
  let t := Q ⬝ var 0 ⬝ lam (var 3) ⬝ I ⬝ var 1
  have out (n) : Conv (t.inst (pad (f n))) (word (f n + 1)) := by
    simp only [t,inst,subst,cQ.subst,ic.subst,single,up,rename]
    exact (l (l (l (q n _ (.refl _)) _) _) _).trans (countCode _)
  exact Nat.one_ne_zero (inj (Nat.succ.inj (constant big (g := fun n => f n+1) out 1)))

-- A genuine 0001, with successor AND predecessor. Dropping only zero test
-- from the numeral-system premise of the last iff would make it false.
theorem fullPads : IsNormalFamily pad ∧ IsSuccessor pad T ∧ IsAdequate pad ∧
    ¬(∃ Z, IsZeroTest pad Z) ∧ ¬HasStorageOperator pad ∧ ¬Separable pad ∧
    ¬(∃ Δ, IsDiscriminator pad Δ) ∧ LambdaEnumerable pad := by
  have s : IsSuccessor pad T := by
    refine ⟨tc,fun k => ?_⟩
    have step := (Beta.root (lam (var 1)) (pad k)).conv
    simp only [inst,subst,up,single,(closed k).rename] at step
    exact step
  let P := lam (var 0 ⬝ I)
  have pred : IsPredecessor pad P := by
    refine ⟨fun i => ⟨Nat.zero_ne_add_one _, ic _⟩, fun n => ?_⟩
    apply (Beta.root (var 0 ⬝ I) (pad (n+1))).conv.trans
    have a := (Beta.root (pad n) I).conv
    simp only [inst,(closed n).subst] at a
    exact a
  have big : ∀ k, k ≤ id k := fun _ => Nat.le_refl _
  let E := lam (var 0 ⬝ T ⬝ I)
  have atK (k) : Conv (E ⬝ c k) (pad k) := by
    apply (Beta.root _ _).conv.trans
    exact (c_iter k T I).trans (s.iter ic k).2
  exact ⟨family, s, ⟨_,pred⟩, noZero big, fun a => noK big Function.injective_id a.krivine,
    noSep big, noDelta big, E, fun i => ⟨⟨Nat.zero_ne_add_one _,tc _⟩,ic _⟩,
    fun k => ⟨k,atK k⟩, fun k => ⟨k,atK k⟩⟩

deriving instance Countable for Tronci.Term

theorem listing : ∃ p : Nat → Term, Function.Surjective p := by
  let _ : Nonempty Term := ⟨I⟩
  exact exists_surjective_nat Term

-- No tagged union: diagonalize *inside* the same unbounded observation
-- obstruction. The subset of the enumerable fullPads is not enumerable:
-- being covered and admitting a stream with no junk do not suffice.
theorem sparsePads : ∃ d, IsNormalFamily d ∧ (∀ n, ∃ k, d n = pad k) ∧
    ¬HasStorageOperator d ∧ ¬Separable d ∧
    ¬(∃ Δ, IsDiscriminator d Δ) ∧ ¬LambdaEnumerable d ∧
    ¬HasKrivineStorageOperator d ∧ ¬(∃ Q, IsQuoter d Q) ∧
    (∃ E, E.Closed ∧ ∀ n, ∃ k, Conv (E ⬝ c k) (d n)) ∧
    (∃ E, E.Closed ∧ ∀ k, ∃ n, Conv (E ⬝ c k) (d n)) := by
  classical
  obtain ⟨p,hp⟩ := listing
  let hit i := ∃ k, Conv (p i ⬝ c k) (pad (2*i))
  let f i := if hit i then 2*i+1 else 2*i
  have row (i) : f i / 2 = i := by unfold f; split <;> omega
  have big (i) : i ≤ f i := by have := row i; omega
  have inj : Function.Injective f := fun i j e =>
    (row i).symm.trans ((congrArg (· / 2) e).trans (row j))
  have bad : ¬LambdaEnumerable (pad ∘ f) := by
    rintro ⟨E,_,into,onto⟩
    obtain ⟨i,rfl⟩ := hp E
    by_cases h : hit i
    · obtain ⟨k,yes⟩ := h
      obtain ⟨j,a⟩ := into k
      have eq : f j = 2*i := (family.conv_iff _ _).mp (a.symm.trans yes)
      have ji : j = i := by have := row j; omega
      subst j
      have hits : hit i := ⟨k,yes⟩
      simp [f,hits] at eq
    · obtain ⟨k,a⟩ := onto i
      exact h ⟨k,by simpa only [Function.comp_apply,f,ite_eq_right h] using a⟩
  obtain ⟨E,ce,_,onto⟩ := fullPads.2.2.2.2.2.2.2
  refine ⟨pad ∘ f, ⟨fun _ => normal _,fun _ => closed _,injective.comp inj⟩,
    fun n => ⟨f n,rfl⟩, fun h => noK big inj h.krivine, noSep big, noDelta big, bad,
    noK big inj, noQuote big inj,
    ⟨E,ce,fun n => onto (f n)⟩,lam (pad (f 0)),fun _ => closed _ _,fun k => ⟨0,?_⟩⟩
  have e := (Beta.root (pad (f 0)) (c k)).conv
  simp only [inst,(closed _).subst] at e
  exact e

-- Positive control and attack on the order quantifier. In each block of
-- four, keep position 1 fixed. If the ith program sends it to a neighbour,
-- move that neighbour to slot 3. It now fails in BOTH directions.
def swap (u v : Prop) [Decidable u] [Decidable v] (r : Nat) :=
  if u then (if r = 0 then 3 else if r = 3 then 0 else r)
  else if v then (if r = 2 then 3 else if r = 3 then 2 else r)
  else r

theorem hostileOrder : ∃ d, IsNormalFamily d ∧ HasStorageOperator d ∧ Separable d ∧
    (∃ Δ, IsDiscriminator d Δ) ∧ LambdaEnumerable d ∧ HasAdequateEnumeration d ∧
    (∃ Z, IsZeroTest d Z) ∧ ¬(∃ S, IsSuccessor d S) ∧ ¬IsAdequate d := by
  classical
  obtain ⟨p,hp⟩ := listing
  let sends (i r : Nat) := Conv (p i ⬝ church (4*i+1)) (church (4*i+r))
  let s i := swap (sends i 0) (sends i 2)
  let g n := 4*(n/4) + s (n/4) (n%4)
  have slot (i r : Nat) (hr : r < 4) : g (4*i+r) = 4*i + s i r := by
    unfold g
    rw [show (4*i+r)/4 = i by omega, show (4*i+r)%4 = r by omega]
  have rev (i r : Nat) (hr : r < 4) : s i r < 4 ∧ s i (s i r) = r := by
    have cases4 : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by omega
    rcases cases4 with rfl | rfl | rfl | rfl <;>
      by_cases u : sends i 0 <;> by_cases v : sends i 2 <;> simp [s,swap,u,v]
  have inv (n) : g (g n) = n := by
    change g (4*(n/4) + s (n/4) (n%4)) = n
    obtain ⟨a,b⟩ := rev (n/4) (n%4) (by omega)
    rw [slot _ _ a,b]; omega
  have inj : Function.Injective g := fun i j e => (inv i).symm.trans ((congrArg g e).trans (inv j))
  let d := church ∘ g
  have miss (i r : Nat) (a : r = 0 ∨ r = 2) : ¬Conv (p i ⬝ d (4*i+1)) (d (4*i+r)) := by
    have anchor : s i 1 = 1 := by simp [s,swap]
    simp only [d,Function.comp_apply,slot i 1 (by omega),slot i r (by omega),anchor]
    change ¬sends i (s i r)
    have unique {x y} (hx : sends i x) (hy : sends i y) : x = y := by
      have := (church_normalFamily.conv_iff _ _).mp (hx.symm.trans hy)
      omega
    intro out
    by_cases u : sends i 0
    · have := unique u out
      rcases a with rfl | rfl <;> simp [s,swap,u] at this
    · by_cases v : sends i 2
      · have := unique v out
        rcases a with rfl | rfl <;> simp [s,swap,u,v] at this
      · rcases a with rfl | rfl <;> simp [s,swap,u,v] at out
  have hd : IsNormalFamily d := ⟨fun _ => church_normal _,fun _ => church_closed _,church_injective.comp inj⟩
  have de : LambdaEnumerable d := ⟨flipArgs,flipArgs_closed,
    fun k => ⟨g k,by simpa only [d,Function.comp_apply,inv] using flip_c k⟩,
    fun n => ⟨g n,flip_c _⟩⟩
  have ae : HasAdequateEnumeration d := by
    obtain ⟨O,S,Z,P,ho,hs,e,h⟩ := church_adequate
    have same : betaRange d = betaRange church := by
      apply (betaRange_eq_iff hd.closed church_closed).mpr
      exact ⟨fun k => ⟨g k,by simp only [d,Function.comp_apply,inv]; exact .refl _⟩,
        fun n => ⟨g n,.refl _⟩⟩
    exact ⟨O,S,Z,P,ho,hs,same.trans e,h⟩
  obtain ⟨O,⟨co,store⟩,_⟩ := Krivine.churchStore_expands_proper
  let D := lam (lam (SBDelta.eqNum ⬝ (flipArgs ⬝ var 1) ⬝ (flipArgs ⬝ var 0)))
  have checkD : IsDiscriminator d D := by
    have ce := SBDelta.eqNum_closed
    refine ⟨fun i => ⟨⟨ce _,flipArgs_closed _,by simp [Fresh]⟩,flipArgs_closed _,by simp [Fresh]⟩,fun i j => ?_⟩
    apply (l (Beta.root _ _).conv _).trans
    simp only [inst,subst,up,single,flipArgs_closed.subst,(hd.closed i).rename]
    apply (Beta.root _ _).conv.trans
    simp only [inst,subst,single,flipArgs_closed.subst,(hd.closed i).subst]
    apply (both (r SBDelta.eqNum (flip_church (g i))) (flip_church (g j))).trans
    simpa only [inj.eq_iff] using SBDelta.eqNum_conv (g i) (g j)
  refine ⟨d,hd,⟨O,co,fun n => store (g n)⟩,⟨flipArgs,flipArgs_closed,g,inj,fun n => flip_church _⟩,
    ⟨D,checkD⟩,de,ae,⟨_,checkD.zeroTest (hd.closed _)⟩,?_,?_⟩
  · rintro ⟨S,_,hs⟩
    obtain ⟨i,rfl⟩ := hp S
    exact miss i 2 (.inr rfl) (hs (4*i+1))
  · rintro ⟨P,_,pr⟩
    obtain ⟨i,rfl⟩ := hp P
    exact miss i 0 (.inl rfl) (pr (4*i))

-- Moving conversion of the template to AFTER substitution makes the
-- pass-through program qualify even on fullPads, where noK rules out K.
theorem postOnly (d : Nat → Term) : ∃ O : Term, O.Closed ∧ ∀ n, ∃ τ : Term,
    ∀ θ, Conv θ (d n) → ∀ f, θ.Fresh f → τ.Fresh f → ∃ σ,
      Conv (τ.subst σ) (d n) ∧ HeadRed (O ⬝ θ ⬝ var f) (var f ⬝ τ.subst σ) := by
  exact ⟨passThrough,passThrough_conv.1,fun _ => ⟨var 0,fun θ e f _ _ =>
    ⟨fun _ => θ,e,passThrough_headRed θ (var f)⟩⟩⟩

-- Dropping beta-normality alone, even keeping distinct beta-classes and
-- the very same closed beta-range as Church, breaks K -> quotation.
theorem offNormal : ∃ d, (∀ n, (d n).Closed ∧ ¬(d n).Normal) ∧ Function.Injective d ∧
    (∀ i j, Conv (d i) (d j) ↔ i = j) ∧ betaRange d = betaRange church ∧
    HasStorageOperator d ∧ HasKrivineStorageOperator d ∧ ¬(∃ Q, IsQuoter d Q) := by
  classical
  obtain ⟨p,hp⟩ := listing
  let tag i x := lam (church i) ⬝ x
  let hit i := Conv (p i ⬝ church i) (syntaxCode (tag i T))
  let d i := tag i (if hit i then F else T)
  have cd (i) : (d i).Closed := by
    intro j
    exact ⟨church_closed i _, by split; exact fc _; exact tc _⟩
  have red (i) : Beta (d i) (church i) := by
    have h := Beta.root (church i) (if hit i then F else T)
    rw [inst, (church_closed i).subst] at h
    exact h
  have eq (i j) : Conv (d i) (d j) ↔ i = j := by
    refine ⟨fun e => (church_normalFamily.conv_iff _ _).mp ?_,fun e => e ▸ .refl _⟩
    exact (red i).conv.symm.trans (e.trans (red j).conv)
  have s : HasStorageOperator d := by
    obtain ⟨O,⟨co,h⟩,_⟩ := Krivine.churchStore_expands_proper
    refine ⟨O,co,fun n => ?_⟩
    obtain ⟨τ,b,c,r⟩ := h n
    exact ⟨τ,b,c.trans (red n).conv.symm,fun θ e => r θ (e.trans (red n).conv)⟩
  refine ⟨d,fun n => ⟨cd n,fun h => h _ (red n)⟩,fun i j e => (eq i j).mp (e ▸ .refl _),
    eq,(betaRange_eq_iff cd church_closed).mpr ?_,s,s.krivine,?_⟩
  · exact ⟨fun i => ⟨i,(red i).conv.symm⟩,fun i => ⟨i,(red i).conv.symm⟩⟩
  · rintro ⟨Q,_,q⟩
    obtain ⟨i,rfl⟩ := hp Q
    have out := q i _ (red i).conv.symm
    by_cases h : hit i
    · rw [show d i = tag i F by simp [d,h]] at out
      have e := syntaxCode_conv_iff.mp (h.symm.trans out)
      cases (app.inj e).2
    · exact h (by simpa only [d,ite_eq_right h] using out)

-- Only a propositional check, not a way of proving realizability.
theorem truthTable : ∀ s p δ e : Bool,
    ((s → p) ∧ (p → δ) ∧ (e → δ → s)) ↔
    (s,p,δ,e) ∈ [(false,false,false,false),(false,false,false,true),
      (false,false,true,false),(false,true,true,false),
      (true,true,true,false),(true,true,true,true)] := by decide

#print axioms Tronci.Queries.StdRed.of_conv
#print axioms Tronci.Machine.cv_sub
#print axioms Tronci.Krivine.churchStore_expands_proper
#print axioms SBDelta.eqNum_conv
#print axioms pull
#print axioms peel
#print axioms expose
#print axioms fuse_subst
#print axioms noK
#print axioms constant
#print axioms noSep
#print axioms noZero
#print axioms noDelta
#print axioms noQuote
#print axioms fullPads
#print axioms sparsePads
#print axioms hostileOrder
#print axioms postOnly
#print axioms offNormal
#print axioms truthTable
end ProfileProbe
