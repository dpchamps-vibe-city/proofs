import Support.Tronci

/-! The remaining comparison problem is one-sided. To recover a predecessor
we can visit candidates in increasing order and stop at the first hit, so
an oracle need not answer at all for candidates past the correct index. -/
namespace Tronci.Search
open Term

def Test (d : Nat → Term) (E : Term) : Prop :=
  E.Closed ∧ (∀ n, Conv (E ⬝ d (n+1) ⬝ d n) T) ∧
    ∀ n k, k < n → Conv (E ⬝ d (n+1) ⬝ d k) F

theorem l {a b : Term} (h : Conv a b) (c : Term) : Conv (a ⬝ c) (b ⬝ c) :=
  h.map (· ⬝ c) (Beta.appL _)

theorem r (a : Term) {b c : Term} (h : Conv b c) : Conv (a ⬝ b) (a ⬝ c) :=
  h.map (Term.app _) (Beta.appR _)

theorem yes (x y : Term) : Conv (T ⬝ x ⬝ y) x := by
  have h := (l (Beta.root (lam (var 1)) x).conv y).trans
    (Beta.root (x.rename Nat.succ) y).conv
  rwa [inst_shift] at h

theorem no (x y : Term) : Conv (F ⬝ x ⬝ y) y :=
  (l (Beta.root (lam (var 0)) x).conv y).trans (Beta.root (var 0) y).conv

/-- `W W v x = E v x x (W W v (S x))`. -/
def W (S E : Term) : Term :=
  lam (lam (lam (E ⬝ var 1 ⬝ var 0 ⬝ var 0 ⬝ (var 2 ⬝ var 2 ⬝ var 1 ⬝ (S ⬝ var 0)))))

theorem W_closed {S E : Term} (hs : S.Closed) (he : E.Closed) : (W S E).Closed := by
  intro i
  simp [W, Fresh, hs _, he _]

theorem unfoldW {S E v : Term} (hs : S.Closed) (he : E.Closed) (hv : v.Closed) (x : Term) :
    Conv (W S E ⬝ W S E ⬝ v ⬝ x) (E ⬝ v ⬝ x ⬝ x ⬝ (W S E ⬝ W S E ⬝ v ⬝ (S ⬝ x))) := by
  have hw := W_closed hs he
  let w := W S E
  have h₁ := (Beta.root (lam (lam (E ⬝ var 1 ⬝ var 0 ⬝ var 0 ⬝
    (var 2 ⬝ var 2 ⬝ var 1 ⬝ (S ⬝ var 0))))) w).conv
  have h₂ := (Beta.root (lam (E ⬝ var 1 ⬝ var 0 ⬝ var 0 ⬝
    (w ⬝ w ⬝ var 1 ⬝ (S ⬝ var 0)))) v).conv
  have h₃ := (Beta.root (E ⬝ v ⬝ var 0 ⬝ var 0 ⬝ (w ⬝ w ⬝ v ⬝ (S ⬝ var 0))) x).conv
  have hc : w.Closed := hw
  simp only [inst, Term.subst, up, single, hs.subst, he.subst, hc.rename, hc.subst,
    hv.rename, hv.subst] at h₁ h₂ h₃
  exact (l ((l h₁ v).trans h₂) x).trans h₃

/-- Search with an auxiliary state. In particular the comparator may
use a Church counter or a varying-length stack of dummy binders. -/
theorem scan {d q : Nat → Term} (hd : IsNumeralSystem d) (h₀ : (q 0).Closed)
    {S E : Term} (hsuc : IsSuccessor q S) (he : E.Closed)
    (hit : ∀ n, Conv (E ⬝ d (n+1) ⬝ q n) T)
    (miss : ∀ n k, k < n → Conv (E ⬝ d (n+1) ⬝ q k) F) :
    ∃ P, P.Closed ∧ ∀ n, Conv (P ⬝ d (n+1)) (q n) := by
  obtain ⟨hs,step⟩ := hsuc
  let w := W S E
  let P := lam (w ⬝ w ⬝ var 0 ⬝ q 0)
  have hw : w.Closed := W_closed hs he
  refine ⟨P,?_,fun n => ?_⟩
  · intro i
    exact ⟨⟨⟨hw _,hw _⟩,Nat.zero_ne_add_one i⟩,h₀ _⟩
  have start := (Beta.root (w ⬝ w ⬝ var 0 ⬝ q 0) (d (n+1))).conv
  simp only [inst, Term.subst, hw.subst, h₀.subst, single] at start
  apply start.trans
  suffices ∀ m k, k + m = n → Conv (w ⬝ w ⬝ d (n+1) ⬝ q k) (q n) from
    this n 0 (Nat.zero_add _)
  intro m
  induction m with
  | zero =>
    intro k eq
    simp only [Nat.add_zero] at eq
    subst k
    exact (unfoldW hs he (hd.closed _) _).trans
      ((l (l (hit n) _) _).trans (yes _ _))
  | succ m ih =>
    intro k eq
    apply (unfoldW hs he (hd.closed _) _).trans
    apply (l (l (miss n k (by omega)) _) _).trans
    exact (no _ _).trans ((r _ (step k)).trans (ih (k+1) (by omega)))

theorem enough {d : Nat → Term} (hd : IsNumeralSystem d)
    {E : Term} (he : Test d E) : IsAdequate d := by
  obtain ⟨_,hs⟩ := hd.successor
  exact scan hd (hd.closed 0) hs he.1 he.2.1 he.2.2

end Tronci.Search
