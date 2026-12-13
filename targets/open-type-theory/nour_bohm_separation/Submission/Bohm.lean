import Support.Nour

/-!
# Böhm separation (Nour §2)

Substitute for every variable a collector of the same arity k. It passes a tag and
its k arguments to the *next* argument, a selector. Thus repeated visits to one
variable need not use the same projection. Tags and the distinguishing stack may
be open: a single closing substitution at the end suffices.
-/

namespace Nour.Bohm
open Tronci Tronci.Term

private def apps (u : Term) (xs : List Term) := xs.foldl app u

private theorem append (u : Term) (xs ys : List Term) :
    apps u (xs ++ ys) = apps (apps u xs) ys := List.foldl_append

private theorem congrApps {u v : Term} (e : Conv u v) (xs : List Term) :
    Conv (apps u xs) (apps v xs) := by
  induction xs generalizing u v with
  | nil => exact e
  | cons a _ ih => exact ih (e.map (· ⬝ a) (Beta.appL a))

private theorem substApps (σ : ℕ → Term) (u : Term) (xs : List Term) :
    (apps u xs).subst σ = apps (u.subst σ) (xs.map (subst σ)) := by
  induction xs generalizing u with
  | nil => rfl
  | cons a _ ih => exact ih (u ⬝ a)

private def shift := rename Nat.succ

private theorem up_shift (σ : ℕ → Term) (t : Term) :
    (shift t).subst (up σ) = shift (t.subst σ) := by
  unfold shift
  rw [subst_rename, rename_subst]; rfl

private def skip : ℕ → Term → Term
  | 0, t => t
  | n+1, t => lam (shift (skip n t))

private theorem skip_run (t : Term) (xs : List Term) : Conv (apps (skip xs.length t) xs) t := by
  induction xs with
  | nil => exact Conv.refl _
  | cons a xs ih =>
    have e := (Beta.root (shift (skip xs.length t)) a).conv
    rw [shift, inst_shift] at e
    exact (congrApps e xs).trans ih

private theorem skip_subst (σ : ℕ → Term) (n : ℕ) (t : Term) :
    (skip n t).subst σ = skip n (t.subst σ) := by
  induction n generalizing σ with
  | zero => rfl
  | succ n ih => rw [skip, subst, up_shift, ih, skip]

private def select (m n : ℕ) := skip m (lam (skip n (var 0)))

private theorem select_run (xs : List Term) (t : Term) (ys : List Term) :
    Conv (apps (select xs.length ys.length) (xs ++ t :: ys)) t := by
  rw [append]
  refine (congrApps (skip_run _ xs) _).trans ?_
  have e := (Beta.root (skip ys.length (var 0)) t).conv
  rw [inst, skip_subst] at e
  exact (congrApps e ys).trans (skip_run t ys)

/-- A partly filled tuple, still waiting for k entries and then its selector. -/
private def pack : ℕ → List Term → Term
  | 0, xs => lam (apps (var 0) (xs.map shift))
  | k+1, xs => lam (pack k (xs.map shift ++ [var 0]))

private theorem pack_subst (σ : ℕ → Term) (k : ℕ) (xs : List Term) :
    (pack k xs).subst σ = pack k (xs.map (subst σ)) := by
  induction k generalizing σ xs with
  | zero => simp [pack, subst, substApps, up, List.map_map, Function.comp_def, up_shift]
  | succ k ih => simp [pack, subst, ih, up, List.map_map, Function.comp_def, up_shift]

private theorem unshift (t : Term) (xs : List Term) :
    (xs.map shift).map (subst (single t)) = xs := by
  induction xs with
  | nil => rfl
  | cons a _ ih =>
    rw [List.map_cons, List.map_cons, ih]
    exact congrArg (· :: _) (inst_shift a t)

private theorem deliver (xs ys : List Term) (p : Term) :
    Conv (apps (pack ys.length xs) ys ⬝ p) (apps p (xs ++ ys)) := by
  induction ys generalizing xs with
  | nil =>
    have e := (Beta.root (apps (var 0) (xs.map shift)) p).conv
    rw [inst, substApps, unshift] at e
    rw [List.append_nil]; exact e
  | cons a ys ih =>
    have e := (Beta.root (pack ys.length (xs.map shift ++ [var 0])) a).conv
    rw [inst, pack_subst, List.map_append, unshift] at e
    rw [← List.singleton_append, ← List.append_assoc]
    exact ((congrApps e ys).map (· ⬝ p) (Beta.appL p)).trans (ih (xs ++ [a]))

private def env (k : ℕ) (tags : ℕ → Term) (i : ℕ) := pack k [tags i]

private def Apart (k : ℕ) (u v : Term) : Prop :=
  ∀ a b : Term, ∃ tags xs, Conv (apps (u.subst (env k tags)) xs) a ∧
                         Conv (apps (v.subst (env k tags)) xs) b

private theorem flip {k : ℕ} {u v : Term} (h : Apart k v u) : Apart k u v := by
  intro a b
  obtain ⟨tags, xs, e, d⟩ := h b a
  exact ⟨tags, xs, d, e⟩

private theorem call {k : ℕ} (tags : ℕ → Term) (i : ℕ) (xs pad : List Term)
    (full : xs.length + pad.length = k) (p : Term) (tail : List Term) :
    Conv (apps ((apps (var i) xs).subst (env k tags)) (pad ++ [p] ++ tail))
      (apps (apps p (tags i :: (xs.map (subst (env k tags)) ++ pad))) tail) := by
  rw [substApps, append, append, ← append _ _ pad, subst, env]
  apply congrApps
  have e := deliver [tags i] (xs.map (subst (env k tags)) ++ pad) p
  rw [List.length_append, List.length_map, full] at e
  exact e

private theorem constant_call {k : ℕ} (tags : ℕ → Term) (i : ℕ) (xs pad : List Term)
    (full : xs.length + pad.length = k) (a : Term) (tail : List Term) :
    Conv (apps ((apps (var i) xs).subst (env k tags))
      (pad ++ [skip (k + 1 + tail.length) a] ++ tail)) a := by
  refine (call tags i xs pad full _ tail).trans ?_
  rw [← append]
  have e := skip_run a ((tags i :: (xs.map (subst (env k tags)) ++ pad)) ++ tail)
  rw [List.length_append, List.length_cons, List.length_append, List.length_map, full] at e
  exact e

/-- The longer spine asks for its selector first. It swallows the rest of the
stack; the shorter spine treats this selector as just another tuple entry. -/
private theorem arity {k : ℕ} (i j : ℕ) (xs ys : List Term) (le : xs.length ≤ k)
    (lt : ys.length < xs.length) : Apart k (apps (var i) xs) (apps (var j) ys) := by
  intro a b
  let tags := fun _ : ℕ => T
  let pad := List.replicate (k - xs.length) T
  let extra := List.replicate (xs.length - ys.length - 1) T
  let tail := extra ++ [skip (k+1) b]
  let p := skip (k + 1 + tail.length) a
  have h₁ : xs.length + pad.length = k := by simp [pad]; omega
  have h₂ : ys.length + (pad ++ [p] ++ extra).length = k := by
    simp only [List.length_append, List.length_cons, List.length_nil, extra, List.length_replicate]
    omega
  refine ⟨tags, _, constant_call tags i xs pad h₁ a tail, ?_⟩
  simpa only [tail, p, List.append_nil, List.append_assoc, List.length_nil, Nat.add_zero] using
    constant_call tags j ys (pad ++ [p] ++ extra) h₂ b []

private theorem proj_call {k : ℕ} (tags : ℕ → Term) (i : ℕ) (xs pad : List Term)
    (full : xs.length + pad.length = k) (tail : List Term) (l : List Term) (t : Term)
    (r : List Term) (e : tags i :: (xs.map (subst (env k tags)) ++ pad) = l ++ t :: r) :
    Conv (apps ((apps (var i) xs).subst (env k tags))
      (pad ++ [select l.length r.length] ++ tail)) (apps t tail) := by
  refine (call tags i xs pad full _ tail).trans ?_
  rw [e]; exact congrApps (select_run l t r) tail

private theorem heads {k : ℕ} {i j : ℕ} (ne : i ≠ j) (xs ys : List Term)
    (le : xs.length ≤ k) (len : xs.length = ys.length) :
    Apart k (apps (var i) xs) (apps (var j) ys) := by
  intro a b
  let tags (x : ℕ) := if x = i then a else b
  let pad := List.replicate (k - xs.length) T
  have h₁ : xs.length + pad.length = k := by simp [pad]; omega
  have h₂ : ys.length + pad.length = k := len ▸ h₁ -- same padding
  have u := proj_call tags i xs pad h₁ [] [] (tags i) _ rfl
  have v := proj_call tags j ys pad h₂ [] [] (tags j) _ rfl
  rw [List.length_append, List.length_map, h₁] at u
  rw [List.length_append, List.length_map, h₂] at v
  refine ⟨tags, pad ++ [select 0 k], ?_, ?_⟩
  · simpa [apps, tags] using u
  · simpa [apps, tags, Ne.symm ne] using v

private theorem branch {k : ℕ} (i : ℕ) (l l' : List Term) (u v : Term) (r r' : List Term)
    (hl : l.length = l'.length) (hr : r.length = r'.length)
    (le : (l ++ u :: r).length ≤ k) (h : Apart k u v) :
    Apart k (apps (var i) (l ++ u :: r)) (apps (var i) (l' ++ v :: r')) := by
  intro a b
  obtain ⟨tags, tail, ha, hb⟩ := h a b
  let pad := List.replicate (k - (l ++ u :: r).length) T
  have h₁ : (l ++ u :: r).length + pad.length = k := by
    rw [show pad.length = k - (l ++ u :: r).length from List.length_replicate]; omega
  have h₂ : (l' ++ v :: r').length + pad.length = k := by
    simpa only [List.length_append, List.length_cons, hl, hr] using h₁
  let m := subst (env k tags)
  have x := proj_call tags i _ pad h₁ tail (tags i :: l.map m) (m u) (r.map m ++ pad)
    (by simp [m])
  have y := proj_call tags i _ pad h₂ tail (tags i :: l'.map m) (m v) (r'.map m ++ pad)
    (by simp [m])
  simp only [List.length_cons, List.length_map, List.length_append, hl, hr] at x y
  exact ⟨tags, _, x.trans ha, y.trans hb⟩

/-! ## Decomposing normal forms -/

/-- Removing a lambda pays for adding an application and a variable on the other side. -/
private def weight : Term → ℕ
  | var _ => 1
  | app s t => weight s + weight t + 1
  | lam t => weight t + 3

private theorem weight_rename (ρ : ℕ → ℕ) (t : Term) : weight (t.rename ρ) = weight t := by
  induction t generalizing ρ <;> simp_all [weight, rename]

private def Neutral (t : Term) := ∀ u, t ≠ lam u

private theorem app_parts {s t : Term} (h : BetaEtaNormal (s ⬝ t)) :
    BetaEtaNormal s ∧ BetaEtaNormal t ∧ Neutral s := by
  refine ⟨⟨fun _ e => h.1 _ (.appL _ e), h.2.1⟩, ⟨fun _ e => h.1 _ (.appR _ e), h.2.2⟩, ?_⟩
  rintro u rfl; exact h.1 _ (.root _ _)

private theorem app_ok {s t : Term} (hs : BetaEtaNormal s) (ht : BetaEtaNormal t)
    (e : Neutral s) : BetaEtaNormal (s ⬝ t) := by
  refine ⟨?_, hs.2, ht.2⟩
  intro _ h
  cases h with
  | root => exact e _ rfl
  | appL _ h => exact hs.1 _ h
  | appR _ h => exact ht.1 _ h

private theorem body_ok {s : Term} (h : BetaEtaNormal (lam s)) : BetaEtaNormal s :=
  ⟨fun _ e => h.1 _ (.lam e), h.2.1⟩

private theorem spine {t : Term} (h : BetaEtaNormal t) (e : Neutral t) :
    ∃ i xs, t = apps (var i) xs ∧ xs.length ≤ weight t ∧
      ∀ x ∈ xs, BetaEtaNormal x ∧ weight x < weight t := by
  induction t with
  | var i => exact ⟨i, [], rfl, Nat.zero_le _, by simp⟩
  | lam => exact (e _ rfl).elim
  | app s t ih _ =>
    obtain ⟨hs, ht, ns⟩ := app_parts h
    obtain ⟨i, xs, he, le, sub⟩ := ih hs ns
    refine ⟨i, xs ++ [t], by rw [append, ← he]; rfl, ?_, ?_⟩
    · simp [weight]; omega
    · intro x hx
      rw [weight]
      rcases List.mem_append.mp hx with hx | hx
      · exact ⟨(sub x hx).1, by have := (sub x hx).2; omega⟩
      · obtain rfl := List.mem_singleton.mp hx
        exact ⟨ht, by omega⟩

private theorem mismatch {xs ys : List Term} (len : xs.length = ys.length) (ne : xs ≠ ys) :
    ∃ l l' u v r r', xs = l ++ u :: r ∧ ys = l' ++ v :: r' ∧
      l.length = l'.length ∧ r.length = r'.length ∧ u ≠ v := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all
  | cons x xs ih =>
    cases ys with
    | nil => simp at len
    | cons y ys =>
      simp only [List.length_cons, Nat.succ.injEq] at len
      by_cases e : x = y
      · subst y
        obtain ⟨l, l', u, v, r, r', rfl, rfl, h, h', d⟩ := ih len (fun e => ne (e ▸ rfl))
        exact ⟨x :: l, x :: l', u, v, r, r', rfl, rfl, congrArg Nat.succ h, h', d⟩
      · exact ⟨[], [], x, y, xs, ys, rfl, rfl, rfl, len, e⟩

private theorem neutral_rename {t : Term} (ht : Neutral t) (ρ : ℕ → ℕ) :
    Neutral (t.rename ρ) := by
  cases t with
  | lam => exact (ht _ rfl).elim
  | var | app => intro _; simp [rename]

private theorem fresh_pull (t : Term) (ρ : ℕ → ℕ) (i : ℕ) :
    (t.rename ρ).Fresh (ρ i) → t.Fresh i := by
  induction t generalizing ρ i with
  | var => exact fun h e => h (congrArg ρ e)
  | app _ _ ih ik => exact fun h => ⟨ih ρ i h.1, ik ρ i h.2⟩
  | lam _ ih => exact ih (upRen ρ) (i+1)

private theorem fresh_shift (t : Term) : (shift t).Fresh 0 := by
  suffices ∀ (ρ : ℕ → ℕ) (i : ℕ), (∀ j, ρ j ≠ i) → (t.rename ρ).Fresh i from
    this _ _ Nat.succ_ne_zero
  induction t with
  | var j => exact fun _ _ h => h j
  | app _ _ ih ik => exact fun ρ i h => ⟨ih ρ i h, ik ρ i h⟩
  | lam _ ih =>
    intro ρ i h
    apply ih (upRen ρ) (i+1)
    rintro (_ | j)
    · exact Nat.zero_ne_add_one _
    · exact fun e => h j (Nat.succ.inj e)

private theorem rename_ok {t : Term} (h : BetaEtaNormal t) (ρ : ℕ → ℕ) :
    BetaEtaNormal (t.rename ρ) := by
  induction t generalizing ρ with
  | var => exact ⟨(by intro _ e; cases e), trivial⟩
  | app _ _ ih ik =>
    obtain ⟨hs, ht, ns⟩ := app_parts h
    exact app_ok (ih hs ρ) (ik ht ρ) (neutral_rename ns ρ)
  | lam s ih =>
    have hb := ih (body_ok h) (upRen ρ)
    refine ⟨?_, hb.2, ?_⟩
    · intro _ e; cases e with | lam e => exact hb.1 _ e
    · intro u e hf
      cases s with
      | var | lam => contradiction
      | app x y =>
        obtain ⟨rfl, hy⟩ := app.inj e
        have ey : y = var 0 := by
          cases y with
          | var j => cases j <;> simp_all only [rename, upRen, var.injEq, Nat.succ_ne_zero]
          | app | lam => contradiction
        exact h.2.2 x (by rw [ey]) (fresh_pull x (upRen ρ) 0 hf)

/-! ## Crossing binders -/

private def Opens (t body : Term) := ∀ (k : ℕ) (tags : ℕ → Term),
  Conv (t.subst (env k (tags ∘ Nat.succ)) ⬝ env k tags 0) (body.subst (env k tags))

private theorem opens_lam (t : Term) : Opens (lam t) t := by
  intro k tags
  have e := (Beta.root (t.subst (up (env k (tags ∘ Nat.succ)))) (env k tags 0)).conv
  rw [inst, subst_subst] at e
  suffices (fun i => (up (env k (tags ∘ Nat.succ)) i).subst (single (env k tags 0))) =
      env k tags by rw [this] at e; exact e
  funext i
  cases i with
  | zero => rfl
  | succ i => exact inst_shift (env k tags (i+1)) _

private theorem opens_app (t : Term) : Opens t (shift t ⬝ var 0) := by
  intro k tags
  rw [subst, shift, subst_rename]
  exact Conv.refl _

private theorem lift {k : ℕ} {s t u v : Term} (hs : Opens s u) (ht : Opens t v)
    (h : Apart k u v) : Apart k s t := by
  intro a b
  obtain ⟨tags, xs, ha, hb⟩ := h a b
  exact ⟨tags ∘ Nat.succ, env k tags 0 :: xs,
    (congrApps (hs k tags) xs).trans ha, (congrApps (ht k tags) xs).trans hb⟩

private def Separates (k n : ℕ) := ∀ u v, weight u + weight v ≤ n →
  BetaEtaNormal u → BetaEtaNormal v → u ≠ v → Apart k u v

private theorem lam_left {k n : ℕ} (ih : Separates k n) {u v : Term}
    (le : weight (lam u) + weight v ≤ n+1) (hu : BetaEtaNormal (lam u))
    (hv : BetaEtaNormal v) (ne : lam u ≠ v) : Apart k (lam u) v := by
  rw [weight] at le
  by_cases h : ∃ t, v = lam t
  · obtain ⟨t, rfl⟩ := h
    rw [weight] at le
    exact lift (opens_lam u) (opens_lam t)
      (ih _ _ (by omega) (body_ok hu) (body_ok hv) (fun e => ne (congrArg lam e)))
  · have ht : Neutral v := fun t e => h ⟨t, e⟩
    apply lift (opens_lam u) (opens_app v)
    refine ih _ _ ?_ (body_ok hu) ?_ ?_
    · simp only [weight, shift, weight_rename]; omega
    · exact app_ok (rename_ok hv _) ⟨(by intro _ e; cases e), trivial⟩ (neutral_rename ht _)
    · exact fun e => hu.2.2 _ e (fresh_shift v)

private theorem separates (k n : ℕ) (bound : n ≤ k) : Separates k n := by
  induction n with
  | zero =>
    intro u v le
    cases u <;> simp [weight] at le
  | succ n ih =>
    specialize ih (by omega)
    intro u v le hu hv ne
    by_cases eu : ∃ s, u = lam s
    · obtain ⟨s, rfl⟩ := eu; exact lam_left ih le hu hv ne
    by_cases ev : ∃ t, v = lam t
    · obtain ⟨t, rfl⟩ := ev; exact flip (lam_left ih (by omega) hv hu (Ne.symm ne))
    obtain ⟨i, xs, rfl, hx, subx⟩ := spine hu (fun s e => eu ⟨s, e⟩)
    obtain ⟨j, ys, rfl, hy, suby⟩ := spine hv (fun t e => ev ⟨t, e⟩)
    rcases lt_trichotomy xs.length ys.length with lt | len | gt
    · exact flip (arity _ _ _ _ (by omega) lt)
    · by_cases e : i = j
      · subst j
        obtain ⟨l, l', a, b, r, r', rfl, rfl, hl, hr, d⟩ :=
          mismatch len (fun h => ne (congrArg (apps (var i)) h))
        obtain ⟨ha, wa⟩ := subx a (by simp)
        obtain ⟨hb, wb⟩ := suby b (by simp)
        exact branch i l l' a b r r' hl hr (by omega) (ih a b (by omega) ha hb d)
      · exact heads e xs ys (by omega) len
    · exact arity _ _ _ _ (by omega) gt

/-- Böhm's theorem. Abstract the head of the stack, then close any remaining
free variables. The two observations use β-conversion only. -/
theorem separate (U V : Term) (cu : U.Closed) (cv : V.Closed)
    (nu : BetaEtaNormal U) (nv : BetaEtaNormal V) (ne : U ≠ V) :
    ∃ B : Term, B.Closed ∧ Conv (B ⬝ U) T ∧ Conv (B ⬝ V) F := by
  obtain ⟨tags, xs, e, d⟩ := separates _ _ (Nat.le_refl _) U V (Nat.le_refl _) nu nv ne T F
  rw [cu.subst] at e
  rw [cv.subst] at d
  let W := lam (apps (var 0) (xs.map shift))
  have run (x : Term) : Conv (W ⬝ x) (apps x xs) := by
    have h := (Beta.root (apps (var 0) (xs.map shift)) x).conv
    rw [inst, substApps, unshift] at h; exact h
  let σ := fun _ : ℕ => T
  refine ⟨_, subst_closed W (σ := σ) (by simp [σ, T, Closed, Fresh]), ?_, ?_⟩
  · have h := conv_subst ((run U).trans e) σ
    rw [subst, cu.subst] at h; exact h
  · have h := conv_subst ((run V).trans d) σ
    rw [subst, cv.subst] at h; exact h

end Nour.Bohm
