import Support.StatmanBarendregt

/-!
# Replacing a discriminator by a single application of two normal forms

A lock M and key N are a vertex when M N = T. Two vertices are adjacent
when both crossed applications give F. A computable colouring of just this
one graph would prove the positive target, uniformly for all discriminators.
In particular, the discriminator itself need not be normalizable.
-/
namespace SBHandshake
open Tronci Tronci.Term StatmanBarendregt

def Fits (M N : Term) : Prop :=
  M.Closed ∧ M.Normal ∧ N.Closed ∧ N.Normal ∧ Conv (M ⬝ N) T

def Paints (D : Term) : Prop :=
  D.Closed ∧ (∀ M N, Fits M N → ∃ n, Conv (D ⬝ M ⬝ N) (c n)) ∧
  ∀ M N M' N', Fits M N → Fits M' N' → Conv (M ⬝ N') F → Conv (M' ⬝ N) F →
    ¬ Conv (D ⬝ M ⬝ N) (D ⬝ M' ⬝ N')

private def ident := lam (var 0)

/-- Put a variable at the head of every application. Used only at a fresh index. -/
private def mask (i : Nat) : Term → Term
  | var j => var j
  | app u v => var i ⬝ mask i u ⬝ mask i v
  | lam u => lam (mask (i+1) u)

private theorem normal2 {u v : Term} (i : Nat) (hu : u.Normal) (hv : v.Normal) :
    (var i ⬝ u ⬝ v).Normal := by
  intro _ h
  cases h with
  | appL _ e => cases e with
    | appL _ a => cases a
    | appR _ a => exact hu _ a
  | appR _ e => exact hv _ e

private theorem normalLam {u : Term} (h : u.Normal) : (lam u).Normal := by
  intro _ a; cases a with | lam a => exact h _ a

private theorem mask_normal (t : Term) (i : Nat) : (mask i t).Normal := by
  induction t generalizing i with
  | var => intro _ e; cases e
  | app _ _ ih ik => exact normal2 _ (ih _) (ik _)
  | lam _ ih => exact normalLam (ih _)

private theorem mask_fresh {t : Term} {i j : Nat} (h : t.Fresh j) (ne : i ≠ j) :
    (mask i t).Fresh j := by
  induction t generalizing i j with
  | var => exact h
  | app _ _ ih ik => exact ⟨⟨ne, ih h.1 ne⟩, ik h.2 ne⟩
  | lam _ ih => exact ih (i := i+1) (j := j+1) h (mt Nat.succ.inj ne)

private theorem recover (t : Term) {i : Nat} {σ : Nat → Term} (h : σ i = ident) :
    Conv ((mask i t).subst σ) (t.subst σ) := by
  induction t generalizing i σ with
  | var => exact .refl _
  | lam u ih =>
    exact (ih (i := i+1) (σ := up σ) (by rw [up,h]; rfl)).map lam Beta.lam
  | app u v ih ik =>
    simp only [mask, subst, h]
    apply Conv.trans (Beta.appL _ (.root (var 0) _)).conv
    exact ((ih h).map (· ⬝ _) (Beta.appL _)).trans ((ik h).map (app _) (Beta.appR _))

/-- Every closed term is the application of a normal form to I. -/
def shell (t : Term) : Term := lam (mask 0 t)

theorem shell_closed {t : Term} (ht : t.Closed) : (shell t).Closed :=
  fun i => mask_fresh (ht (i+1)) (Nat.zero_ne_add_one _)

theorem shell_normal (t : Term) : (shell t).Normal := normalLam (mask_normal _ _)

private theorem unpack {t : Term} (ht : t.Closed) : Conv (shell t ⬝ ident) t := by
  have e := recover t (σ := single ident) (i := 0) rfl
  rw [ht.subst] at e
  exact (Beta.root _ _).conv.trans e

/-- N(y) = λk. k y I; M(x) = λq. q (λy i. i ⌜Δ⌝ i x y). -/
def key (y : Term) := lam (var 0 ⬝ y ⬝ ident)
private def receiver (Δ x : Term) := lam (lam (var 0 ⬝ shell Δ ⬝ var 0 ⬝ x ⬝ var 1))
def lock (Δ x : Term) := lam (var 0 ⬝ receiver Δ x)

private theorem locked {Δ x y : Term} (hd : Δ.Closed) (hx : x.Closed) (hy : y.Closed) :
    Conv (lock Δ x ⬝ key y) (Δ ⬝ x ⬝ y) := by
  have hc : (receiver Δ x).Closed := fun i =>
    ⟨⟨⟨⟨Nat.zero_ne_add_one _, shell_closed hd _⟩, Nat.zero_ne_add_one _⟩, hx _⟩, by simp [Fresh]⟩
  apply Conv.trans (Beta.root _ _).conv
  simp only [inst, subst, single, hc.subst]
  apply Conv.trans (Beta.root _ _).conv
  simp only [inst, subst, single, hy.subst, ident, up]
  apply Conv.trans (Beta.appL _ (.root _ _)).conv
  simp only [inst, subst, up, single, (shell_closed hd).subst, hx.subst, hy.rename]
  apply Conv.trans (Beta.root _ _).conv
  simp only [inst, subst, single, (shell_closed hd).subst, hx.subst, hy.subst]
  apply Conv.trans (Beta.appL _ (.appL _ (.appL _ (.root (var 0) _)))).conv
  exact (unpack hd).map (· ⬝ x ⬝ y) (fun e => .appL _ (.appL _ e))

private theorem lock_normal (Δ : Term) {x : Term} (hx : x.Normal) : (lock Δ x).Normal := by
  have h : (var 0 ⬝ shell Δ ⬝ var 0).Normal := normal2 _ (shell_normal _) (by intro _ a; cases a)
  apply normalLam
  intro _ e
  cases e with
  | appL _ e => cases e
  | appR _ e =>
    cases e with | lam e => cases e with | lam e => cases e with
      | appR _ e => cases e
      | appL _ e => cases e with
        | appL _ e => exact h _ e
        | appR _ e => exact hx _ e

/-- A single two-input program for application-vertices suffices. -/
theorem separate {D : Term} (paint : Paints D) {d : Nat → Term} (hd : IsNormalFamily d)
    {Δ : Term} (test : IsDiscriminator d Δ) : Separable d := by
  have cross (i j) : Conv (lock Δ (d i) ⬝ key (d j)) (if i = j then T else F) :=
    (locked test.1 (hd.closed _) (hd.closed _)).trans (test.2 i j)
  have fit (i) : Fits (lock Δ (d i)) (key (d i)) := by
    refine ⟨?_, lock_normal Δ (hd.normal i), ?_, normalLam (normal2 0 (hd.normal i) ?_), ?_⟩
    · intro f; simp only [lock, receiver, Fresh]; exact ⟨Nat.zero_ne_add_one _,
        ⟨⟨⟨⟨Nat.zero_ne_add_one _, shell_closed test.1 _⟩, Nat.zero_ne_add_one _⟩, hd.closed i _⟩,
          by omega⟩⟩
    · exact fun f => ⟨⟨Nat.zero_ne_add_one _, hd.closed i _⟩, Nat.zero_ne_add_one _⟩
    · intro _ a; cases a with | lam a => cases a
    · simpa using cross i i
  obtain ⟨labels,out⟩ := Classical.skolem.mp (fun i => paint.2.1 _ _ (fit i))
  -- The input variables will be replaced by closed terms. Use explicit shifts
  -- inside the binders for the two copies of this parameter.
  let body := D ⬝ lock Δ (var 3) ⬝ key (var 1)
  refine ⟨lam body, ?_, labels, ?_, ?_⟩
  · intro i
    simp only [body, lock, receiver, key, ident, Fresh]
    exact ⟨⟨paint.1 _, ⟨by omega, ⟨⟨⟨⟨by omega, shell_closed test.1 _⟩, by omega⟩,
      by omega⟩, by omega⟩⟩⟩, ⟨⟨by omega, by omega⟩, by omega⟩⟩
  · intro i j eq
    apply Classical.byContradiction
    intro ne
    apply paint.2.2 _ _ _ _ (fit i) (fit j) (by simpa [ne] using cross i j)
      (by simpa [Ne.symm ne] using cross j i)
    have a := out i
    rw [eq] at a
    exact a.trans (out j).symm
  · intro i
    apply Conv.trans (Beta.root _ _).conv
    simpa only [body, inst, subst, paint.1.subst, lock, receiver, key, ident, up, single,
      (shell_closed test.1).subst, (hd.closed i).rename, rename] using out i

end SBHandshake
