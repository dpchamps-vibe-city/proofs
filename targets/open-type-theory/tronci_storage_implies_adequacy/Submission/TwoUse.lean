import Submission.Double

/-! Check normality and the two-occurrence restriction, and separate
this obstruction to replay from the actual storage question. -/
namespace Tronci.Guards.Checkpoint
open Term Search Queries Twice Relation

def occ : Term → Nat → Nat
  | var i,j => if i = j then 1 else 0
  | app t u,j => occ t j + occ u j
  | lam t,j => occ t (j+1)

def Two : Term → Prop
  | var _ => True
  | app t u => Two t ∧ Two u
  | lam t => Two t ∧ occ t 0 ≤ 2

theorem occ_ren (t : Term) (ρ : Nat → Nat) (j k : Nat)
    (e : ∀ i, ρ i = k ↔ i = j) : occ (t.rename ρ) k = occ t j := by
  induction t generalizing ρ j k with
  | var i => simp only [rename,occ,e]
  | app t u ih ik => rw [rename,occ,occ,ih _ _ _ e,ik _ _ _ e]
  | lam t ih =>
    rw [rename,occ,occ]; apply ih
    rintro (_|i); simp [upRen]; simp [upRen,e]

theorem Two.ren {t : Term} (ht : Two t) (ρ : Nat → Nat) : Two (t.rename ρ) := by
  induction t generalizing ρ with
  | var => trivial
  | app t u ih ik => exact ⟨ih ht.1 _,ik ht.2 _⟩
  | lam t ih =>
    refine ⟨ih ht.1 _,?_⟩
    rw [occ_ren _ _ 0 0 (by rintro (_|i) <;> simp [upRen])]; exact ht.2

theorem occ_fresh {t : Term} {j : Nat} (h : t.Fresh j) : occ t j = 0 := by
  induction t generalizing j with
  | var i => exact ite_eq_right h
  | app t u ih ik => rw [occ,ih h.1,ik h.2]
  | lam t ih => exact ih h

theorem occ_wait (n : Nat) (t : Term) (i : Nat) : occ (wait n t) i = occ t i := by
  induction n with
  | zero => rfl
  | succ n ih => rw [wait,occ,occ_ren _ _ i (i+1) (by simp),ih]

theorem Two.delay {t : Term} (h : Two t) (n : Nat) : Two (wait n t) := by
  induction n with
  | zero => exact h
  | succ n ih =>
    refine ⟨ih.ren _,?_⟩
    have e (x : Term) (ρ : Nat → Nat) (j : Nat) (hρ : ∀ i, ρ i ≠ j) : (x.rename ρ).Fresh j := by
      induction x generalizing ρ j with
      | var i => exact hρ _
      | app _ _ ix iy => exact ⟨ix _ _ hρ,iy _ _ hρ⟩
      | lam _ ix => apply ix; rintro (_|i) <;> simp [upRen,hρ]
    rw [occ_fresh (e _ _ _ (fun i => Nat.succ_ne_zero i))]; decide

def Nice (x : Term) := x.Normal ∧ Two x

theorem nice_I : Nice I := by
  refine ⟨?_,by simp [Two,I,occ]⟩
  intro _ e; cases e with | lam a => cases a

theorem Nice.delay {x : Term} (h : Nice x) (k : Nat) : Nice (wait k x) :=
  ⟨wait_normal h.1 k,h.2.delay _⟩

theorem Nice.abs {x : Term} (h : Nice x) (b : occ x 0 ≤ 2) : Nice (lam x) :=
  ⟨by intro _ e; cases e with | lam a => exact h.1 _ a, h.2,b⟩

theorem Nice.app {p q : Term} (hp : Nice p) (hq : Nice q) (n : ∀ t, p ≠ lam t) : Nice (p ⬝ q) := by
  refine ⟨?_,hp.2,hq.2⟩
  intro _ e
  cases e with
  | root => exact n _ rfl
  | appL _ e => exact hp.1 _ e
  | appR _ e => exact hq.1 _ e

theorem nice_var (i : Nat) : Nice (var i) := ⟨(by intro _ a; cases a),trivial⟩

theorem pad (n b : Nat) (x : Term) (h : Nice x) (ne : ∀ t, x ≠ lam t) :
    Nice (apps x (List.replicate b (junk n))) ∧
    (∀ t, apps x (List.replicate b (junk n)) ≠ lam t) ∧
    occ (apps x (List.replicate b (junk n))) 0 = occ x 0 := by
  have j : Nice (junk n) := nice_I.delay _
  induction b generalizing x with
  | zero => exact ⟨h,ne,rfl⟩
  | succ b ih =>
    rw [List.replicate_succ]
    obtain ⟨a,z,r⟩ := ih (x ⬝ junk n) (h.app j ne) (by intro _ e; cases e)
    rw [occ,show occ (junk n) 0 = 0 by unfold junk J; rw [occ_wait,occ_fresh (ic 0)]] at r
    exact ⟨a,z,r⟩

theorem form (n b : Nat) {x y : Term} (a : Nice x) (h : Nice y) :
    let t := apps (var 0 ⬝ x) (row n b 0 y)
    Nice t ∧ occ t 0 = 1 + occ x 0 + occ y 0 := by
  dsimp only [row,Nat.sub_zero]; rw [cat]
  obtain ⟨g,ne,r⟩ := pad n b _ ((nice_var 0).app a (by intro _ e; cases e)) (by intro _ e; cases e)
  obtain ⟨g',_,r'⟩ := pad n b _ (g.app h ne) (by intro _ e; cases e)
  refine ⟨g',r'.trans ?_⟩; rw [occ,r]; rfl

theorem closed (n : Nat) : (D n).Closed := by
  intro i; rw [← D_sub n (fun _ => I)]; exact fresh_sub _ (fun _ => ic _)

theorem nice (n : Nat) : Nice (D n) := by
  have ki : Nice (key n) := by
    have g : Nice (inner n (var 0)) ∧ occ (inner n (var 0)) 0 =
        1 + occ (wait (B n) I) 0 + occ (wait (B n) (var 0)) 0 :=
      form n (B n) (nice_I.delay _) ((nice_var 0).delay _)
    apply (g.1.delay n).abs
    rw [occ_wait,g.2,occ_wait,occ_wait,occ_fresh (ic 0)]; decide
  have kc : (key n).Closed := by
    intro i; rw [← key_sub n (fun _ => I)]; exact fresh_sub _ (fun _ => ic _)
  have lat : Nice (latch (var 0)) :=
    ((nice_var 0).app (nice_var 1) (by intro _ e; cases e)).abs (by decide)
  have g := form n n (lat.delay n) ki
  apply g.1.abs
  rw [g.2,occ_wait,occ_fresh (kc 0)]; decide

theorem obstruction {d : Nat → Term} (hd : IsNumeralSystem d) (hs : HasStorageOperator d)
    {t : Term} {i : Nat} (e : Conv (t.inst I) (d i)) :
    ∃ N, ∀ n ≥ N, ∀ j, Conv (t.inst (D n)) (d j) → j = i := by
  obtain ⟨O,ho⟩ := hs
  obtain ⟨hc,h⟩ := (isStorageOperator_iff _ _).mp ho
  obtain ⟨a,_,ca,ha⟩ := h i
  let w := O ⬝ t ⬝ var 1
  have sub (x : Term) : w.inst x = O ⬝ t.inst x ⬝ var 0 := by
    simp only [w,inst,Term.subst,hc.subst,single]
  have base : HeadRed (w.inst I) (var 0 ⬝ a) := by rw [sub]; exact ha _ e _
  obtain ⟨N,g⟩ := Checkpoint.limit (j := 0) (l := [a]) base.conv
  refine ⟨N+1,fun n le j hj => ?_⟩
  obtain ⟨b,_,cb,hb⟩ := h j
  have atD (y : Term) (hy : Conv y (D n)) : HeadRed (w.inst y) (var 0 ⬝ b) := by
    rw [sub]; exact hb _ ((single_cv hy t).trans hj) _
  obtain ⟨k,l,u,v⟩ := g n (by omega) 0 [b] (atD _ (Conv.refl _)).conv (by simp; omega)
  let s := apps (var (k+1)) l
  have spec (y : Term) : s.inst y = apps (var k) (l.map (Term.subst (single y))) := by
    unfold s; rw [inst,apps_subst]; rfl
  have eq : s.inst I = var 0 ⬝ a := (spec _).trans (rigid_end (toHead u) base (rigid 0 [a]))
  have next (z : Nat) : s.inst (tag (D n) z) = var 0 ⬝ b := by
    have r := SpineStep.root ((D n).rename Nat.succ) (var z)
    rw [inst_shift] at r
    exact (spec _).trans (rigid_end (toHead (v _ (.single r))) (atD _ (tag_conv _ _)) (rigid 0 [b]))
  have same := agree (σ := single (tag (D n) 0)) (ξ := single (tag (D n) 1)) (ζ := single I) s
    ((next 0).trans (next 1).symm) (by
      rintro (_|p) d
      · simp [single,tag] at d
      · rfl)
  have ba := (app.inj ((next 0).symm.trans (same.trans eq))).2
  rw [ba] at cb
  exact (hd.conv_iff _ _).mp (cb.symm.trans ca)
end Tronci.Guards.Checkpoint
