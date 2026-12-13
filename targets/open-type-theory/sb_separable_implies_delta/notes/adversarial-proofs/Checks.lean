import Submission.Delta
import Mathlib.Data.Nat.Pairing

/-!
Independent checks for sb_separable_implies_delta. From Submission.Delta use only
its λ-terms, never its theorems. The top-level submission is not imported.
-/
namespace DeltaReview
open Tronci Tronci.Term StatmanBarendregt
open SBDelta (cG cK cI cPred cZ eqNum)

/- Directed reduction checks, not just convertibility. -/
abbrev Steps := Relation.ReflTransGen Beta

theorem both {s t u v : Term} (h : Steps s t) (k : Steps u v) : Steps (s ⬝ u) (t ⬝ v) :=
  (Relation.ReflTransGen.lift (p := Beta) (· ⬝ u) (fun _ _ => Beta.appL u) _ _ h).trans
    (Relation.ReflTransGen.lift (p := Beta) (app t) (fun _ _ => Beta.appR t) _ _ k)

theorem run (n : Nat) (s z : Term) : Steps (c n ⬝ s ⬝ z) (iter s z n) := by
  refine .head (.appL z (.root _ _)) ?_
  rw [inst, subst, subst_iter]
  have h := Beta.root (iter (s.rename Nat.succ) (var 0) n) z
  rw [inst, subst_iter] at h
  change Beta _ (iter ((s.rename Nat.succ).inst z) z n) at h
  rw [inst_shift] at h
  exact .single h

-- Arbitrary continuation (even open), rather than fixing it to f or I.
theorem drive (n : Nat) (k : Term) :
    Steps (iter cG cK (n+1) ⬝ k) (k ⬝ iter (var 1) (var 0) n) := by
  have push (t u : Term) : Steps (cG ⬝ t ⬝ u) (u ⬝ (t ⬝ var 1)) := by
    refine .head (.appL u (.root _ _)) ?_
    have h := Beta.root (var 0 ⬝ (t.rename Nat.succ ⬝ var 2)) u
    change Beta _ (u ⬝ ((t.rename Nat.succ).inst u ⬝ var 1)) at h
    rw [inst_shift] at h
    exact .single h
  induction n generalizing k with
  | zero => exact (push cK k).tail (.appR k (.root (var 1) (var 1)))
  | succ n ih => exact (push _ k).trans (both .refl (ih (var 1)))

theorem saturated (n : Nat) : Steps (cPred ⬝ c n) (c (n-1)) := by
  have h : Steps (iter cG cK n ⬝ cI) (iter (var 1) (var 0) (n-1)) := by
    cases n with
    | zero => exact .single (.root (var 1) cI)
    | succ n => exact (drive n cI).tail (.root (var 0) _)
  refine .head (.root _ _) ?_
  simp only [inst, subst, up, single, (c_closed n).rename]
  exact Relation.ReflTransGen.lift (p := Beta) (fun t => lam (lam t))
    (fun _ _ e => .lam (.lam e)) _ _ ((both (run n cG cK) .refl).trans h)

theorem difference (a b : Nat) : Steps (c b ⬝ cPred ⬝ c a) (c (a-b)) := by
  refine (run b cPred (c a)).trans ?_
  induction b with
  | zero => exact .refl
  | succ b ih =>
    rw [show a - (b+1) = a - b - 1 by omega]
    exact (both (.refl (a := cPred)) ih).trans (saturated _)

def side (a b : Nat) := cZ ⬝ (c b ⬝ cPred ⬝ c a)

theorem order (a b : Nat) : Steps (side a b) (if a ≤ b then T else F) := by
  refine (both (.refl (a := cZ)) (difference a b)).trans (.head (.root _ _) ?_)
  refine (run (a-b) (lam F) T).trans ?_
  cases h : a-b with
  | zero => rw [ite_eq_left (by omega : a ≤ b)]; exact .refl
  | succ n => rw [ite_eq_right (by omega : ¬a ≤ b)]; exact .single (.root F _)

-- Base-first zero is T, not c 0. Feeding it unchanged to this zero test
-- gives λ_.F, not the required true projection.
theorem wrongOrder : Steps (cZ ⬝ church 0) (lam F) ∧ ¬ Conv (cZ ⬝ church 0) T := by
  have h : Steps (cZ ⬝ church 0) (lam F) :=
    .head (.root _ _) (.head (.appL _ (.root _ _)) (.single (.root _ _)))
  refine ⟨h, fun k => ?_⟩
  have bad := (show Conv _ _ from Relation.reflTransGen_le_eqvGen Beta _ _ h).symm.trans k
  have nf : (lam F).Normal := by
    intro _ r
    cases r with | lam a => cases a with | lam b => cases b with | lam e => cases e
  cases bad.eq_of_normal nf (church_normal 0)

-- Either one-sided test would yield a false positive in one orientation.
theorem oneSidedFails : Steps (side 0 2) T ∧ Steps (side 2 0) F ∧ ¬ Conv (side 0 2) F := by
  have h : Steps (side 0 2) T := order 0 2
  exact ⟨h, order 2 0, fun k => not_conv_T_F
    ((show Conv _ _ from Relation.reflTransGen_le_eqvGen Beta _ _ h).symm.trans k)⟩

theorem compare (a b : Nat) : Steps (eqNum ⬝ c a ⬝ c b) (if a = b then T else F) := by
  have ab := order a b
  have all := both (both ab (order b a)) ab
  refine .head (.appL _ (.root _ _)) ?_
  simp only [inst, subst, up, single, (c_closed a).rename]
  refine .head (.root _ _) ?_
  simp only [inst, subst, up, single, (c_closed a).subst]
  refine all.trans ?_
  split_ifs <;> first | omega | exact .head (.appL _ (.root _ _)) (.single (.root _ _))

/- The actual composite on sets, with no presentation, enumerator or normal forms. -/
def delta (D : Term) := lam (lam (eqNum ⬝ (D ⬝ var 1) ⬝ (D ⬝ var 0)))

theorem afterD {D M N : Term} {i j : Nat} (hd : D.Closed)
    (x : Conv (D ⬝ M) (c i)) (y : Conv (D ⬝ N) (c j)) :
    Conv (delta D ⬝ M ⬝ N) (if i = j then T else F) := by
  have h : Steps (delta D ⬝ M ⬝ N) (eqNum ⬝ (D ⬝ M) ⬝ (D ⬝ N)) := by
    refine .head (.appL N (.root _ _)) ?_
    simp only [inst, subst, up, single, hd.subst]
    refine .head (.root _ _) ?_
    simp only [inst, subst, single, hd.subst, subst_rename, subst_id]
    exact .refl
  have r : Conv _ _ := Relation.reflTransGen_le_eqvGen Beta _ _ h
  refine r.trans ((x.map (fun t => eqNum ⬝ t ⬝ (D ⬝ N)) (fun e => .appL _ (.appR _ e))).trans ?_)
  exact (y.map (app _) (Beta.appR _)).trans (Relation.reflTransGen_le_eqvGen Beta _ _ (compare i j))

theorem onSet (V : Term → Prop) (D : Term) (hd : D.Closed)
    (num : ∀ M, V M → ∃ i, Conv (D ⬝ M) (c i))
    (reflects : ∀ M N, V M → V N → (Conv (D ⬝ M) (D ⬝ N) ↔ Conv M N)) :
    (delta D).Closed ∧ ∀ M N, V M → V N →
      (Conv M N → Conv (delta D ⬝ M ⬝ N) T) ∧ (¬ Conv M N → Conv (delta D ⬝ M ⬝ N) F) := by
  refine ⟨fun f => ?_, ?_⟩
  · simp [delta, Fresh, F, T, hd (f+2)]
  intro M N hm hn
  obtain ⟨i, x⟩ := num M hm
  obtain ⟨j, y⟩ := num N hn
  have e : i = j ↔ Conv M N := by
    rw [← reflects M N hm hn, ← c_conv_iff]
    exact ⟨fun k => x.trans (k.trans y.symm), fun k => x.symm.trans (k.trans y)⟩
  have out := afterD hd x y
  exact ⟨fun h => by simpa only [ite_eq_left (e.mpr h)] using out,
    fun h => by simpa only [ite_eq_right (mt e.mp h)] using out⟩

/- A sparse, out-of-order, genuinely non-λ-enumerable family. Diagonalize on
syntax, not on equivalence classes; code need only be injective. -/
def code : Term → Nat
  | var i => 3*i
  | lam t => 3*code t + 1
  | app s t => 3*Nat.pair (code s) (code t) + 2

theorem code_inj : Function.Injective code := by
  intro s w e
  induction s generalizing w with
  | var i => cases w <;> simp only [code] at e <;> first | omega | congr 1; omega
  | lam s ih =>
    cases w <;> simp only [code] at e <;> try omega
    exact congrArg lam (ih (by omega))
  | app s t ih ik =>
    cases w <;> simp only [code] at e <;> try omega
    rename_i u v
    have h := Nat.pair_eq_pair.mp (show Nat.pair (code s) (code t) = Nat.pair (code u) (code v) by omega)
    exact congrArg₂ app (ih h.1) (ik h.2)

def hit (k : Nat) := ∃ E, code E = k ∧ ∃ j, Conv (E ⬝ c j) (church (2*k+4))

open Classical in
noncomputable def label : Nat → Nat
  | 0 => 2
  | 1 => 0
  | k+2 => if hit k then 2*k+5 else 2*k+4

theorem sparse : Function.Injective label ∧ label 1 < label 0 ∧ (∀ n, label n ≠ 1) := by
  refine ⟨?_, by rw [label, label]; decide, ?_⟩
  · rintro (_|_|m) (_|_|n) h <;> simp only [label] at h <;> first | omega | split_ifs at h <;> omega
  · rintro (_|_|k) <;> simp only [label] <;> first | omega | split <;> omega

noncomputable def family (n : Nat) := church (label n)

theorem noEnumeration : ¬ LambdaEnumerable family := by
  rintro ⟨E, _, into, onto⟩
  by_cases h : hit (code E)
  · obtain ⟨E', he, j, hj⟩ := h
    obtain rfl := code_inj he
    obtain ⟨n, hn⟩ := into j
    have equal := (church_normalFamily.conv_iff _ _).mp (hn.symm.trans hj)
    change label n = 2*code E'+4 at equal
    have bit : hit (code E') := ⟨E', rfl, j, hj⟩
    rcases n with _|_|k <;> simp only [label] at equal <;> try omega
    split at equal
    · omega
    · have eq : k = code E' := by omega
      subst k
      contradiction
  · obtain ⟨j, hj⟩ := onto (code E + 2)
    exact h ⟨E, rfl, j, by simpa only [family, label, ite_eq_right h] using hj⟩

theorem diagonal : IsNormalFamily family ∧ IsSeparator family flipArgs ∧
    ¬ LambdaEnumerable family ∧ IsDiscriminator family (delta flipArgs) := by
  have nf : IsNormalFamily family := ⟨fun _ => church_normal _, fun _ => church_closed _,
    church_injective.comp sparse.1⟩
  have sep : IsSeparator family flipArgs := ⟨flipArgs_closed, label, sparse.1, fun _ => flip_church _⟩
  obtain ⟨cl, num, inj⟩ := (isSeparator_iff nf _).mp sep
  exact ⟨nf, sep, noEnumeration, (discriminator_iff nf _).mpr (onSet _ _ cl num inj)⟩

-- Numeralhood without reflection: a collision breaks this composite, not
-- existence of a discriminator for the very same family.
theorem collision : (∀ n, Conv (lam (c 0) ⬝ family n) (c 0)) ∧
    ¬ IsSeparator family (lam (c 0)) ∧ ¬ IsDiscriminator family (delta (lam (c 0))) := by
  have out (n) : Conv (lam (c 0) ⬝ family n) (c 0) := (Beta.root _ _).conv
  refine ⟨out, not_constant_separator diagonal.1 _, fun h => ?_⟩
  have yes : Conv _ T := afterD (D := lam (c 0)) (fun i => c_closed 0 (i+1)) (out 0) (out 1)
  exact not_conv_T_F (yes.symm.trans (h.2 0 1))

noncomputable def noise (n : Nat) (u : Term) := lam (family n) ⬝ u

-- Both arguments may hide a discarded Ω, or even a free variable. The
-- latter still converts but is not in the paper's domain of combinators.
theorem presentations (m n : Nat) (u v : Term) :
    (betaRange family (noise m u) ↔ u.Closed) ∧ noise m u ≠ family m ∧
    Conv (delta flipArgs ⬝ noise m u ⬝ noise n v) (if m = n then T else F) := by
  have eq (i w) : Conv (noise i w) (family i) := by
    simpa only [noise, inst, (diagonal.1.closed i).subst] using (Beta.root (family i) w).conv
  refine ⟨⟨fun h f => (h.1 f).2, fun h =>
    ⟨fun f => ⟨diagonal.1.closed m _, h f⟩, m, eq m u⟩⟩, ?_, ?_⟩
  · intro h; cases h
  apply Conv.trans ((eq m u).map (fun t => delta flipArgs ⬝ t ⬝ noise n v)
    (fun e => .appL _ (.appR _ e)))
  exact ((eq n v).map (app _) (Beta.appR _)).trans (diagonal.2.2.2.2 m n)

/- The other scope boundary: an enumerable separable set for which no
reordering or choice of β-equivalent terms gives a normal presentation. -/
def spin := lam (var 0 ⬝ var 0)
def loop := spin ⬝ spin
def tag (n : Nat) := lam (var 0 ⬝ loop ⬝ c n)
def second := lam (var 0 ⬝ F)

theorem trapped (u : Term) (h : Steps (tag 0) u) : u = tag 0 := by
  have fixed {v} (e : Beta loop v) : v = loop := by
    cases e with
    | root => rfl
    | appL _ a | appR _ a =>
      cases a with | lam b => cases b with
        | appL _ r | appR _ r => cases r
  have step {v} (e : Beta (tag 0) v) : v = tag 0 := by
    cases e with | lam b =>
      cases b with
      | appL _ r => cases r with
        | appL _ k => cases k
        | appR _ k => rw [fixed k]; rfl
      | appR _ r => cases r with | lam k => cases k with | lam a => cases a
  induction h with
  | refl => rfl
  | tail _ e ih => exact step (ih ▸ e)

theorem outside : LambdaEnumerable tag ∧ IsSeparator tag second ∧
    ∀ d, IsNormalFamily d → betaRange tag ≠ betaRange d := by
  have cl : loop.Closed := by simp [loop, spin, Closed, Fresh]
  let E := lam (lam (var 0 ⬝ loop ⬝ var 1))
  have out (n) : Conv (E ⬝ c n) (tag n) := by
    simpa only [tag, E, inst, subst, single, up, cl.subst, (c_closed n).rename] using
      (Beta.root (lam (var 0 ⬝ loop ⬝ var 1)) (c n)).conv
  refine ⟨⟨E, by simp [E, Closed, Fresh, loop, spin], fun n => ⟨n, out n⟩, fun n => ⟨n, out n⟩⟩,
    ⟨by simp [second, F, Closed, Fresh], id, Function.injective_id, ?_⟩, ?_⟩
  · intro n
    refine (Beta.root (var 0 ⬝ F) _).conv.trans ((Beta.root (var 0 ⬝ loop ⬝ c n) F).conv.trans ?_)
    simp only [inst, subst, single, (c_closed n).subst, id]
    exact (Beta.appL _ (.root _ _)).conv.trans (Beta.root _ _).conv
  intro d hd same
  have mem : betaRange tag (tag 0) :=
    ⟨fun f => ⟨⟨Nat.zero_ne_add_one f, cl _⟩, c_closed _ _⟩, 0, .refl _⟩
  rw [same] at mem
  obtain ⟨n, eq⟩ := mem.2
  obtain ⟨u, left, right⟩ := eq.join
  have hn := hd.normal n
  rw [← (Relation.reflTransGen_iff_eq hn).mp right, trapped u left] at hn
  exact hn _ (.lam (.appL _ (.appR _ (.root _ _))))

#print axioms both
#print axioms run
#print axioms drive
#print axioms saturated
#print axioms difference
#print axioms order
#print axioms wrongOrder
#print axioms oneSidedFails
#print axioms compare
#print axioms afterD
#print axioms onSet
#print axioms code_inj
#print axioms sparse
#print axioms noEnumeration
#print axioms diagonal
#print axioms collision
#print axioms presentations
#print axioms trapped
#print axioms outside
end DeltaReview
