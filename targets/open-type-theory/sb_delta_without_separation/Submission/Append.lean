import Submission.Search
import Submission.Queries

/-! An unbounded number of arguments can be handled if the spines grow by
appending arguments to a common prefix and a fixed probe R returns control
with one argument. The contents of the arguments need not be recognizable. -/
namespace Tronci.Append
open Term Search Queries

def B := lam (lam (lam (var 2 ⬝ var 1)))

def skip : Nat → Term
  | 0 => lam (var 0)
  | n+1 => B ⬝ skip n

theorem sc (k : Nat) : (skip k).Closed := by
  induction k with
  | zero => simp [skip, Closed, Fresh]
  | succ k ih => exact fun i => ⟨by simp [B, Fresh],ih _⟩

theorem pop (k : Nat) {x : Term} (cx : x.Closed) (y : Term) :
    Conv (skip (k+1) ⬝ x ⬝ y) (skip k ⬝ x) := by
  have a := (Beta.root (lam (lam (var 2 ⬝ var 1))) (skip k)).conv
  have b := (Beta.root (lam (skip k ⬝ var 1)) x).conv
  have c := (Beta.root (skip k ⬝ x) y).conv
  simp only [inst, Term.subst, up, single, (sc k).rename, (sc k).subst,
    cx.rename, cx.subst] at a b c
  exact (l ((l a x).trans b) y).trans c

theorem congr_apps {u v : Term} (h : Conv u v) (args : List Term) :
    Conv (apps u args) (apps v args) := by
  induction args generalizing u v with
  | nil => exact h
  | cons a _ ih => exact ih (l h a)

theorem drop (k : Nat) {x : Term} (cx : x.Closed) (args : List Term) :
    Conv (apps (skip (k+args.length) ⬝ x) args) (skip k ⬝ x) := by
  induction args with
  | nil => exact Conv.refl _
  | cons a args ih => exact (congr_apps (pop (k+args.length) cx a) args).trans ih

def state (d : Nat → Term) (b n : Nat) := lam (var 0 ⬝ d n ⬝ skip (b+n+2))

def next (S : Term) := lam (lam (var 0 ⬝ (S ⬝ (var 1 ⬝ T)) ⬝ (B ⬝ (var 1 ⬝ F))))

def hit := lam T
def miss := lam (lam F)

def check (S R : Term) := lam (lam (var 1 ⬝
    (var 0 ⬝ F ⬝ (S ⬝ (S ⬝ (var 0 ⬝ T)) ⬝ R)) ⬝ miss ⬝ hit))

variable {d : Nat → Term} {R S : Term}

theorem stc (hd : IsNumeralSystem d) (b n : Nat) : (state d b n).Closed :=
  fun i => ⟨⟨Nat.zero_ne_add_one i,hd.closed _ _⟩,sc _ _⟩

theorem get (hd : IsNumeralSystem d) (b n : Nat) (c : Term) :
    Conv (state d b n ⬝ c) (c ⬝ d n ⬝ skip (b+n+2)) := by
  have h := (Beta.root (var 0 ⬝ d n ⬝ skip (b+n+2)) c).conv
  simp only [inst, Term.subst, single, (hd.closed n).subst, (sc _).subst] at h
  exact h

theorem left (hd : IsNumeralSystem d) (b n : Nat) : Conv (state d b n ⬝ T) (d n) :=
  (get hd b n T).trans (yes _ _)

theorem right (hd : IsNumeralSystem d) (b n : Nat) :
    Conv (state d b n ⬝ F) (skip (b+n+2)) :=
  (get hd b n F).trans (no _ _)

theorem advance (hd : IsNumeralSystem d) (hs : IsSuccessor d S) (b : Nat) :
    IsSuccessor (state d b) (next S) := by
  refine ⟨by intro i; simp [next, T, F, B, Fresh, hs.1 _],fun k => ?_⟩
  have a := (Beta.root (lam (var 0 ⬝ (S ⬝ (var 1 ⬝ T)) ⬝
    (B ⬝ (var 1 ⬝ F)))) (state d b k)).conv
  simp only [inst, Term.subst, up, single, hs.1.subst, (stc hd b k).rename] at a
  have h := (r S (left hd b k)).trans (hs.2 k)
  exact a.trans (((l (r (var 0) h) _).trans (r _ (r B (right hd b k)))).map Term.lam Beta.lam)

theorem compare (hd : IsNumeralSystem d) (hs : IsSuccessor d S) (cr : R.Closed)
    (b n k : Nat) : Conv (check S R ⬝ d n ⬝ state d b k)
      (d n ⬝ (skip (b+k+2) ⬝ (d (k+2) ⬝ R)) ⬝ miss ⬝ hit) := by
  have a := (Beta.root (lam (var 1 ⬝
    (var 0 ⬝ F ⬝ (S ⬝ (S ⬝ (var 0 ⬝ T)) ⬝ R)) ⬝ miss ⬝ hit)) (d n)).conv
  have c := (Beta.root (d n ⬝
    (var 0 ⬝ F ⬝ (S ⬝ (S ⬝ (var 0 ⬝ T)) ⬝ R)) ⬝ miss ⬝ hit) (state d b k)).conv
  simp only [inst, Term.subst, single, up, hs.1.subst, cr.subst, (hd.closed n).rename,
    (hd.closed n).subst] at a c
  have h := (r S ((r S (left hd b k)).trans (hs.2 k))).trans (hs.2 (k+1))
  have g := (l (right hd b k) _).trans (r _ (l h R))
  exact ((l a _).trans c).trans (l (l (r _ g) _) _)

/-- No bound is assumed on any subterm of the spine. For testing n=k,
consume *one more* than the expected arguments, then restart at index k+1.
If n>k, the untouched suffix restores the original call exactly; if n=k,
the first marker has been swallowed. -/
theorem adequate (hd : IsNumeralSystem d) (args : Nat → List Term)
    (shape : ∀ n x, Conv (d n ⬝ x) (apps x (args n)))
    (grow : ∀ n, ∃ u, args (n+1) = args n ++ [u]) (cr : R.Closed)
    (probe : ∀ n, ∃ a, ∀ f, Conv (d n ⬝ R ⬝ f) (f ⬝ a)) : IsAdequate d := by
  let b := (args 0).length
  have len (n : Nat) : (args n).length = b+n := by
    induction n with
    | zero => rfl
    | succ n ih => obtain ⟨_,e⟩ := grow n; simp [e, ih, Nat.add_assoc]
  have restore (k n : Nat) (le : k ≤ n) :
      Conv (d n ⬝ (skip (b+k) ⬝ (d k ⬝ R))) (d n ⬝ R) := by
    induction le with
    | refl =>
      have a := drop 0 (x := d k ⬝ R) (fun i => ⟨hd.closed _ i,cr i⟩) (args k)
      rw [Nat.zero_add, len] at a
      exact (shape k _).trans (a.trans (Beta.root (var 0) _).conv)
    | @step n _ ih =>
      obtain ⟨u,e⟩ := grow n
      have append (x : Term) : Conv (d (n+1) ⬝ x) (d n ⬝ x ⬝ u) := by
        have h := shape (n+1) x
        rw [e,apps,List.foldl_append] at h
        exact h.trans (l (shape n x).symm u)
      exact (append _).trans ((l ih u).trans (append R).symm)
  obtain ⟨S,hs⟩ := hd.successor
  have c : (check S R).Closed := by
    intro i; simp [check, T, F, miss, hit, Fresh, hs.1 _, cr _]
  have h₁ (n : Nat) : Conv (check S R ⬝ d (n+1) ⬝ state d b n) T := by
    apply (compare hd hs cr b (n+1) n).trans
    let x := d (n+2) ⬝ R
    have cx : x.Closed := fun i => ⟨hd.closed _ _,cr i⟩
    have a := drop 1 cx (args (n+1))
    rw [len, show 1+(b+(n+1)) = b+n+2 by omega] at a
    have p := ((l ((shape (n+1) _).trans a) miss).trans (pop 0 cx miss)).trans
      (Beta.root (var 0) x).conv
    obtain ⟨u,e⟩ := probe (n+2)
    exact (l p hit).trans ((e hit).trans (Beta.root T u).conv)
  have h₂ (n k : Nat) (lt : k < n) : Conv (check S R ⬝ d (n+1) ⬝ state d b k) F := by
    apply (compare hd hs cr b (n+1) k).trans
    have a := restore (k+2) (n+1) (by omega)
    rw [← Nat.add_assoc] at a
    obtain ⟨u,e⟩ := probe (n+1)
    exact (l ((l a miss).trans (e miss)) hit).trans
      ((l (Beta.root (lam F) u).conv hit).trans (Beta.root F hit).conv)
  obtain ⟨P,hp,g⟩ := scan hd (stc hd b 0) (advance hd hs b) c h₁ h₂
  refine ⟨lam (P ⬝ var 0 ⬝ T), by intro i; simp [T,Fresh,hp _],fun n => ?_⟩
  have a := (Beta.root (P ⬝ var 0 ⬝ T) (d (n+1))).conv
  simp only [inst, Term.subst, single, hp.subst] at a
  exact a.trans ((l (g n) T).trans (left hd b n))
end Tronci.Append
