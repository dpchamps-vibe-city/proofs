import Support.Tronci

/-! Pull back a successful run through a simultaneous substitution. A storage
computation over any family of templates with varying outputs must make a
uniform, bounded first query to one of the holes. -/

namespace Tronci.Queries
open Term Relation

def apps (t : Term) (l : List Term) : Term := l.foldl app t

theorem apps_subst (t : Term) (l : List Term) (σ : Nat → Term) :
    (apps t l).subst σ = apps (t.subst σ) (l.map (Term.subst σ)) := by
  induction l generalizing t with
  | nil => rfl
  | cons a _ ih => exact ih (t ⬝ a)

theorem classify (t : Term) :
    (∃ i l, t = apps (var i) l) ∨ (∃ u, t = lam u) ∨ ∃ u, SpineStep t u := by
  induction t with
  | var i => exact .inl ⟨i, [], rfl⟩
  | lam t => exact .inr (.inl ⟨t, rfl⟩)
  | app t a ih _ =>
    rcases ih with ⟨i,l,rfl⟩ | ⟨u,rfl⟩ | ⟨u,h⟩
    · exact .inl ⟨i,l ++ [a], by rw [apps, apps, List.foldl_append]; rfl⟩
    · exact .inr (.inr ⟨_, .root u a⟩)
    · exact .inr (.inr ⟨_, .app a h⟩)

theorem rigid (i : Nat) (l : List Term) : ∀ u, ¬HeadStep (apps (var i) l) u := by
  suffices ∀ t, (∀ a, t ≠ lam a) → (∀ u, ¬SpineStep t u) →
      ∀ u, ¬HeadStep (apps t l) u by
    exact this (var i) (by intro _ e; cases e) (by intro u h; cases h)
  induction l with
  | nil =>
    intro t h e u s
    cases s with
    | spine k => exact e _ k
    | lam => exact h _ rfl
  | cons a l ih =>
    intro t h e
    apply ih (t ⬝ a) (by intro _ e; cases e)
    intro u k
    cases k with
    | root => exact h _ rfl
    | app _ k => exact e _ k

theorem no_lam {a b : Term} {i : Nat} : ¬HeadRed (lam a) (var i ⬝ b) := by
  intro h
  have remains : ∀ t, HeadRed (lam a) t → ∃ u, t = lam u := by
    intro t ht
    induction ht with
    | refl => exact ⟨a,rfl⟩
    | tail _ s ih =>
      obtain ⟨u,rfl⟩ := ih
      cases s with
      | spine e => cases e
      | lam => exact ⟨_,rfl⟩
  obtain ⟨_,e⟩ := remains _ h
  contradiction

/-- If filling the holes leads to an answer, the unfilled program reaches a
variable with a finite stack, without taking a step under a lambda. -/
theorem expose {t v : Term} {σ : Nat → Term} {f : Nat}
    (h : HeadRed (t.subst σ) (var f ⬝ v)) :
    ∃ i l, HeadRed t (apps (var i) l) := by
  generalize eq : t.subst σ = a at h
  induction h using ReflTransGen.head_induction_on generalizing t with
  | refl =>
    rcases classify t with ⟨i,l,rfl⟩ | ⟨_,rfl⟩ | ⟨u,s⟩
    · exact ⟨i,l,.refl⟩
    · contradiction
    · have k := s.subst σ
      rw [eq] at k
      exact (rigid f [v] _ (.spine k)).elim
  | head step rest ih =>
    rcases classify t with ⟨i,l,rfl⟩ | ⟨_,rfl⟩ | ⟨u,s⟩
    · exact ⟨i,l,.refl⟩
    · subst_eqs
      exact (no_lam (ReflTransGen.head step rest)).elim
    · have k := s.subst σ
      rw [eq] at k
      obtain ⟨i,l,e⟩ := ih (t := u) ((HeadStep.spine k).deterministic step)
      exact ⟨i,l,s.headRed.trans e⟩

theorem cancel {a b c : Term} {i : Nat} (h : HeadRed a b)
    (k : HeadRed a (var i ⬝ c)) : HeadRed b (var i ⬝ c) := by
  rcases ReflTransGen.total_of_right_unique (r := HeadStep)
    (fun _ _ _ s t => HeadStep.deterministic s t) h k with e | e
  · exact e
  · rw [headRed_var_app_iff.mp e]; exact .refl

/-- Syntactic agreement after two different substitutions means that the
term only used variables on which the substitutions already agreed. -/
theorem agree {σ ξ ζ : Nat → Term} (t : Term) (h : t.subst σ = t.subst ξ)
    (e : ∀ i, σ i = ξ i → σ i = ζ i) : t.subst σ = t.subst ζ := by
  induction t generalizing σ ξ ζ with
  | var i => exact e i h
  | app u v hu hv =>
    exact congrArg₂ app (hu (app.inj h).1 e) (hv (app.inj h).2 e)
  | lam u ih =>
    apply congrArg lam
    apply ih (lam.inj h)
    rintro (_|i) k
    · rfl
    · have eq := congrArg (fun t => t.inst T) k
      simp only [up, inst_shift] at eq
      rw [up, up, e i eq]

/-- Slot 0 is the observer; all other slots are data. -/
def fill (σ : Nat → Term) : Nat → Term
  | 0 => var 0
  | i+1 => σ i

/-- A residual uniform computation. The first index of `p` is the case,
the second is the hole. We allow arbitrary independent presentations. -/
def Runs (t : Term) (p : Nat → Nat → Term) (τ : Nat → Term) : Prop :=
  ∀ n σ, (∀ i, Conv (σ i) (p n i)) → HeadRed (t.subst (fill σ)) (var 0 ⬝ τ n)

theorem Runs.after {s t : Term} {p : Nat → Nat → Term} {τ : Nat → Term}
    (h : Runs s p τ) (e : HeadRed s t) : Runs t p τ :=
  fun n σ k => cancel (e.subst (fill σ)) (h n σ k)

def tag (t : Term) (i : Nat) := lam (t.rename Nat.succ) ⬝ var i

theorem tag_conv (t : Term) (i : Nat) : Conv (tag t i) t := by
  unfold tag
  have h := (Beta.root (t.rename Nat.succ) (var i)).conv
  rwa [inst_shift] at h

theorem Runs.stop {l : List Term} {p : Nat → Nat → Term} {τ : Nat → Term}
    (h : Runs (apps (var 0) l) p τ) (n m : Nat) : τ n = τ m := by
  have ans (k z : Nat) :
      (apps (var 0) l).subst (fill (fun i => tag (p k i) z)) = var 0 ⬝ τ k := by
    have a := h k _ (fun i => tag_conv (p k i) z)
    rw [apps_subst] at a ⊢
    exact ((reflTransGen_iff_eq (rigid 0 _)).mp a).symm
  have same := agree (ζ := fill (fun i => tag (p m i) 0)) _
    ((ans n 0).trans (ans n 1).symm) (by
      rintro (_|i) q
      · rfl
      · simp [fill, tag] at q)
  rw [ans, ans] at same
  exact (app.inj same).2

theorem Runs.query {t : Term} {p : Nat → Nat → Term} {τ : Nat → Term}
    (h : Runs t p τ) (diff : τ 0 ≠ τ 1) :
    ∃ i l, HeadRed t (apps (var (i+1)) l) ∧ Runs (apps (var (i+1)) l) p τ := by
  obtain ⟨i,l,e⟩ := expose (h 0 (p 0) (fun _ => Conv.refl _))
  cases i with
  | zero => exact (diff ((h.after e).stop 0 1)).elim
  | succ i => exact ⟨i,l,e,h.after e⟩

end Tronci.Queries
