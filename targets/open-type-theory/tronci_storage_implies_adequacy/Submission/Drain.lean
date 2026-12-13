import Submission.Arity
import Submission.Twice

/-! Get a uniform stack consumer from the first query of a storage
operator. The argument expressions can refer back to the input. -/
namespace Tronci.Twice
open Term Search Queries

theorem fresh_shift (t : Term) {i : Nat} (h : t.Fresh i) :
    (t.rename Nat.succ).Fresh (i+1) := by
  suffices ∀ {j : Nat} {ρ : Nat → Nat}, (∀ x, ρ x = j → x = i) → (t.rename ρ).Fresh j from
    this (fun _ => Nat.succ.inj)
  induction t generalizing i with
  | var k => exact fun e v => h (e _ v)
  | app u v ih ik => exact fun e => ⟨ih h.1 e,ik h.2 e⟩
  | lam t ih =>
    intro j ρ e
    apply ih (i := i+1) h (ρ := upRen ρ)
    rintro (_|x) eq
    · contradiction
    · exact congrArg Nat.succ (e x (Nat.succ.inj eq))

theorem fresh_sub (t : Term) {σ : Nat → Term} {i : Nat} (h : ∀ k, (σ k).Fresh i) :
    (t.subst σ).Fresh i := by
  induction t generalizing σ i with
  | var => exact h _
  | app _ _ ih ik => exact ⟨ih h, ik h⟩
  | lam _ ih =>
    apply ih (σ := up σ) (i := i+1)
    rintro (_|k)
    · exact Nat.zero_ne_add_one _
    · exact fresh_shift _ (h k)

/-- Close the observer with `F`, leaving the input as the only parameter. -/
def close (t : Term) := lam (t.subst (fun k => if k = 0 then F else var 0))

theorem close_c (t : Term) : (close t).Closed := by
  intro i
  apply fresh_sub t (i := i+1)
  intro k
  split
  · exact fc _
  · exact Nat.zero_ne_add_one _

theorem close_eval (t : Term) {x : Term} (cx : x.Closed) :
    Conv (close t ⬝ x) ((t.subst (fill (fun _ => x))).subst (single F)) := by
  have h := (Beta.root (t.subst (fun k => if k = 0 then F else var 0)) x).conv
  rw [inst,subst_subst] at h
  rw [subst_subst]
  apply h.trans
  apply Conv_subst
  rintro (_|k)
  · exact Conv.refl _
  · change Conv x (x.subst (single F))
    rw [cx.subst]; exact Conv.refl _

def evals (b : List Term) (x : Term) := b.map (· ⬝ x)

theorem eval_apps (l : List Term) {x : Term} (cx : x.Closed) (a : Term) :
    Conv (apps a (evals (l.map close) x))
      (apps a ((l.map (Term.subst (fill (fun _ => x)))).map (Term.subst (single F)))) := by
  induction l generalizing a with
  | nil => exact Conv.refl _
  | cons t l ih =>
    apply (ih (a ⬝ (close t ⬝ x))).trans
    exact Append.congr_apps (r _ (close_eval t cx)) _

/-- The first query cannot just be a naked numeral: a closed normal term
at the head is a lambda, and cannot get to `var 0 ⬝ τ`. -/
theorem closed_lam {x : Term} (cx : x.Closed) (hn : x.Normal) : ∃ b, x = lam b := by
  rcases classify x with ⟨i,L,rfl⟩ | h | ⟨_,s⟩
  · exfalso
    suffices ∀ y, (apps y L).Fresh i → y.Fresh i from this _ (cx i) rfl
    clear cx hn
    induction L with
    | nil => exact fun _ h => h
    | cons a l ih => exact fun y h => (ih (y ⬝ a) h).1
  · exact h
  · exact (hn _ s.beta).elim

theorem drain {d : Nat → Term} (hd : IsNumeralSystem d) (hs : HasStorageOperator d) :
    ∃ a b, a.Closed ∧ (∀ t ∈ b, t.Closed) ∧
      ∀ n, Conv (apps (d n ⬝ (a ⬝ d n)) (evals b (d n))) I := by
  obtain ⟨_,τ,_,_,ne,run⟩ := template hd hs (var 0) (fun n _ => d n) id
    (by decide) (fun _ => Conv.refl _)
  obtain ⟨i,L,_,h⟩ := run.query ne
  have query (n : Nat) := h n (fun _ => d n) (fun _ => Conv.refl _)
  simp only [apps_subst, Term.subst, fill] at query
  cases L with
  | nil =>
    obtain ⟨b,hb⟩ := closed_lam (hd.closed 0) (hd.normal 0)
    have e : HeadRed (d 0) (var 0 ⬝ τ 0) := query 0
    rw [hb] at e
    exact (no_lam e).elim
  | cons a b =>
    refine ⟨close a,b.map close,close_c _,?_,?_⟩
    · intro t ht
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp ht
      exact close_c _
    · intro n
      have e := (query n).subst (single F)
      rw [apps_subst, (hd.closed n).subst] at e
      apply (eval_apps (a::b) (hd.closed n) (d n)).trans
      apply e.conv.trans
      exact (Beta.root (lam (var 0)) _).conv

/-- Construct a producer that includes the trailing arguments expected at
the first query. They too are computed from the very same input. -/
def feed : List Term → Term
  | [] => F
  | a :: b => lam (lam (feed b ⬝ var 1 ⬝ (var 0 ⬝ (a ⬝ var 1))))

theorem feedc {b : List Term} (cb : ∀ t ∈ b, t.Closed) : (feed b).Closed := by
  induction b with
  | nil => exact fc
  | cons a b ih =>
    have ha := cb a (by simp)
    have hb := ih (fun t h => cb t (by simp [h]))
    intro i
    simp [feed, Fresh, ha _, hb _]

theorem feede {b : List Term} (cb : ∀ t ∈ b, t.Closed) {x : Term} (cx : x.Closed)
    (v : Term) : Conv (feed b ⬝ x ⬝ v) (apps v (evals b x)) := by
  induction b generalizing v with
  | nil => exact no _ _
  | cons a b ih =>
    have ha := cb a (by simp)
    have c : ∀ t ∈ b, t.Closed := fun t h => cb t (by simp [h])
    have hb := feedc c
    have e := (Beta.root (lam (feed b ⬝ var 1 ⬝ (var 0 ⬝ (a ⬝ var 1)))) x).conv
    have f := (Beta.root (feed b ⬝ x ⬝ (var 0 ⬝ (a ⬝ x))) v).conv
    simp only [inst, Term.subst, up, single, cx.subst, cx.rename, ha.subst,hb.subst] at e f
    exact ((l e _).trans f).trans (ih c _)

def extend (b : List Term) := lam (lam (feed b ⬝ var 1 ⬝ (var 1 ⬝ var 0)))

theorem extc {b : List Term} (cb : ∀ t ∈ b, t.Closed) : (extend b).Closed := by
  intro i; simp [extend, Fresh, feedc cb _]

theorem exte {b : List Term} (cb : ∀ t ∈ b, t.Closed) {x : Term} (cx : x.Closed)
    (v : Term) : Conv (extend b ⬝ x ⬝ v) (apps (x ⬝ v) (evals b x)) := by
  have e := (Beta.root (lam (feed b ⬝ var 1 ⬝ (var 1 ⬝ var 0))) x).conv
  have f := (Beta.root (feed b ⬝ x ⬝ (x ⬝ var 0)) v).conv
  simp only [inst, Term.subst, up, single, cx.subst, cx.rename, (feedc cb).subst] at e f
  exact ((l e _).trans f).trans (feede cb cx _)
end Tronci.Twice
