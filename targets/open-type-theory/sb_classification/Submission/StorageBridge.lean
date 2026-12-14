import Support.StatmanBarendregt

/-!
# From a first-hit indexer to a proper storage operator

`FirstHit` provides, for a normal family `d` with discriminator `Δ` and enumerator `E`,
a closed term `D` that β-converts `D ⬝ d n` to `c (label n)`, with `E ⬝ c (label n)`
β-convertible to `d n`. This module turns any such indexer into a **proper** storage
operator for `d` (Nour 1997, §3.1). The operator sends `flipArgs (D θ)` to the proper
Church storage operator supplied by `Krivine.churchStore_expands_proper`. Its continuation
applies `E ∘ flipArgs` to the fixed closed Church representative, leaving the reconstructed
term unevaluated as an argument of the final continuation. `isStorageOperator_iff` gives
the arbitrary-continuation rule, including for open presentations.
-/

namespace StatmanBarendregt
open Tronci Term

private theorem applyConv (f : Term) {x y : Term} (h : Conv x y) :
    Conv (f ⬝ x) (f ⬝ y) :=
  h.map (Term.app f) (fun e => Beta.appR f e)

/-- The storage operator for `d` built from the Church operator `O`, the enumerator `E`
and the indexer `D`: `λθ.λK. O (flipArgs (D θ)) (λu. K (E (flipArgs u)))`. -/
def Bridge (O D E : Term) : Term :=
  lam (lam (O ⬝ (flipArgs ⬝ (D ⬝ var 1)) ⬝ (lam (var 1 ⬝ (E ⬝ (flipArgs ⬝ var 0))))))

theorem Bridge_closed {O D E : Term} (hO : O.Closed) (hD : D.Closed) (hE : E.Closed) :
    (Bridge O D E).Closed := by
  intro f
  change (O ⬝ (flipArgs ⬝ (D ⬝ var 1)) ⬝ (lam (var 1 ⬝ (E ⬝ (flipArgs ⬝ var 0))))).Fresh (f + 2)
  simp [Fresh, hO (f + 2), hD (f + 2), hE (f + 2), hE (f + 3),
    flipArgs_closed (f + 2), flipArgs_closed (f + 3)]

private theorem bridge_eq1 {O D E : Term} (hO : O.Closed) (hD : D.Closed) (hE : E.Closed)
    (θ : Term) :
    (lam (O ⬝ (flipArgs ⬝ (D ⬝ var 1)) ⬝ (lam (var 1 ⬝ (E ⬝ (flipArgs ⬝ var 0)))))).inst θ =
      lam (O ⬝ (flipArgs ⬝ (D ⬝ (θ.rename Nat.succ))) ⬝
        (lam (var 1 ⬝ (E ⬝ (flipArgs ⬝ var 0))))) := by
  change (lam (O ⬝ (flipArgs ⬝ (D ⬝ var 1)) ⬝
    (lam (var 1 ⬝ (E ⬝ (flipArgs ⬝ var 0)))))).subst (single θ) =
      lam (O ⬝ (flipArgs ⬝ (D ⬝ (θ.rename Nat.succ))) ⬝
        (lam (var 1 ⬝ (E ⬝ (flipArgs ⬝ var 0)))))
  simp [Term.subst, up, single, rename, hO.subst, hD.subst, hE.subst, flipArgs_closed.subst]

private theorem bridge_eq2 {O D E K θ : Term} (hO : O.Closed) (hD : D.Closed) (hE : E.Closed) :
    (O ⬝ (flipArgs ⬝ (D ⬝ (θ.rename Nat.succ))) ⬝
      (lam (var 1 ⬝ (E ⬝ (flipArgs ⬝ var 0))))).inst K =
      O ⬝ (flipArgs ⬝ (D ⬝ θ)) ⬝ (lam (K.rename Nat.succ ⬝ (E ⬝ (flipArgs ⬝ var 0)))) := by
  change (O ⬝ (flipArgs ⬝ (D ⬝ (θ.rename Nat.succ))) ⬝
    (lam (var 1 ⬝ (E ⬝ (flipArgs ⬝ var 0))))).subst (single K) =
      O ⬝ (flipArgs ⬝ (D ⬝ θ)) ⬝ (lam (K.rename Nat.succ ⬝ (E ⬝ (flipArgs ⬝ var 0))))
  simp [Term.subst, up, single, rename, subst_rename, subst_id, hO.subst, hD.subst, hE.subst,
    flipArgs_closed.subst]

private theorem bridge_eq3 {E K u : Term} (hE : E.Closed) :
    (K.rename Nat.succ ⬝ (E ⬝ (flipArgs ⬝ var 0))).inst u = K ⬝ (E ⬝ (flipArgs ⬝ u)) := by
  change (K.rename Nat.succ ⬝ (E ⬝ (flipArgs ⬝ var 0))).subst (single u) =
    K ⬝ (E ⬝ (flipArgs ⬝ u))
  simp [Term.subst, single, rename, subst_rename, subst_id, hE.subst, flipArgs_closed.subst]

/-- The two β-head steps of `Bridge`: from the operator applied to `θ` and `K` to the
application of the inner Church operator. -/
theorem bridge_steps {O D E : Term} (hO : O.Closed) (hD : D.Closed) (hE : E.Closed)
    (θ K : Term) :
    HeadRed (Bridge O D E ⬝ θ ⬝ K)
      (O ⬝ (flipArgs ⬝ (D ⬝ θ)) ⬝ (lam (K.rename Nat.succ ⬝ (E ⬝ (flipArgs ⬝ var 0))))) := by
  let mid : Term := O ⬝ (flipArgs ⬝ (D ⬝ (θ.rename Nat.succ))) ⬝
    (lam (var 1 ⬝ (E ⬝ (flipArgs ⬝ var 0))))
  let fin : Term := O ⬝ (flipArgs ⬝ (D ⬝ θ)) ⬝
    (lam (K.rename Nat.succ ⬝ (E ⬝ (flipArgs ⬝ var 0))))
  have hstep1 : HeadRed (Bridge O D E ⬝ θ ⬝ K)
      ((lam (O ⬝ (flipArgs ⬝ (D ⬝ var 1)) ⬝ (lam (var 1 ⬝ (E ⬝ (flipArgs ⬝ var 0)))))).inst θ ⬝ K) :=
    (SpineStep.app K (SpineStep.root (lam (O ⬝ (flipArgs ⬝ (D ⬝ var 1)) ⬝
      (lam (var 1 ⬝ (E ⬝ (flipArgs ⬝ var 0)))))) θ)).headRed
  have hmid1 : HeadRed (Bridge O D E ⬝ θ ⬝ K) (lam mid ⬝ K) := by
    exact hstep1.trans (by
      rw [show (lam (O ⬝ (flipArgs ⬝ (D ⬝ var 1)) ⬝ (lam (var 1 ⬝ (E ⬝ (flipArgs ⬝ var 0)))))).inst θ =
        lam mid by
        dsimp [mid]
        exact bridge_eq1 hO hD hE θ]
      exact Relation.ReflTransGen.refl)
  have hmid2 : HeadRed ((lam mid) ⬝ K) fin := by
    exact ((SpineStep.root mid K).headRed).trans (by
      rw [show mid.inst K = fin by
        dsimp [mid, fin]
        exact bridge_eq2 hO hD hE]
      exact Relation.ReflTransGen.refl)
  exact hmid1.trans hmid2

/-- Any first-hit indexer with an enumerator witness yields a proper storage operator. -/
theorem storage_from_firstHit (d : Nat → Term) {D E : Term} {label : Nat → Nat}
    (hE : E.Closed) (hD : D.Closed)
    (hRep : ∀ n, Conv (D ⬝ d n) (c (label n)))
    (hLbl : ∀ n, Conv (E ⬝ c (label n)) (d n)) :
    HasStorageOperator d := by
  obtain ⟨O, hO, _⟩ := Krivine.churchStore_expands_proper
  have hcO := (isStorageOperator_iff church O).mp hO
  let O_d : Term := Bridge O D E
  refine ⟨O_d, (isStorageOperator_iff d O_d).mpr ?_⟩
  refine ⟨Bridge_closed hcO.1 hD hE, fun n => ?_⟩
  obtain ⟨τ₀, hτ₀, hcτ₀, hrun₀⟩ := hcO.2 (label n)
  let τ : Term := E ⬝ (flipArgs ⬝ τ₀)
  refine ⟨τ, ?_, ?_, ?_⟩
  · intro f
    exact ⟨hE f, ⟨flipArgs_closed f, hτ₀ f⟩⟩
  · have h1 : Conv (E ⬝ (flipArgs ⬝ τ₀)) (E ⬝ (flipArgs ⬝ (church (label n)))) :=
      applyConv E (applyConv flipArgs hcτ₀)
    have h2 : Conv (E ⬝ (flipArgs ⬝ (church (label n)))) (E ⬝ (c (label n))) :=
      applyConv E (flip_church (label n))
    dsimp [τ]
    exact h1.trans (h2.trans (hLbl n))
  · intro θ hθ K
    have hRepθ : Conv (D ⬝ θ) (c (label n)) := (applyConv D hθ).trans (hRep n)
    have hθ' : Conv (flipArgs ⬝ (D ⬝ θ)) (church (label n)) :=
      (applyConv flipArgs hRepθ).trans (flip_c (label n))
    let θ' : Term := flipArgs ⬝ (D ⬝ θ)
    let C : Term := lam (K.rename Nat.succ ⬝ (E ⬝ (flipArgs ⬝ var 0)))
    have hrun := hrun₀ θ' (by simpa [θ'] using hθ') C
    have hbr := bridge_steps hcO.1 hD hE θ K
    have hfin : HeadRed (C ⬝ τ₀) (K ⬝ τ) := by
      have e : (K.rename Nat.succ ⬝ (E ⬝ (flipArgs ⬝ var 0))).inst τ₀ =
          K ⬝ (E ⬝ (flipArgs ⬝ τ₀)) :=
        bridge_eq3 hE
      change HeadRed ((K.rename Nat.succ ⬝ (E ⬝ (flipArgs ⬝ var 0))).lam ⬝ τ₀) (K ⬝ τ)
      exact (SpineStep.root (K.rename Nat.succ ⬝ (E ⬝ (flipArgs ⬝ var 0))) τ₀).headRed.trans (by
        rw [e]
        dsimp [τ]
        exact Relation.ReflTransGen.refl)
    exact (hbr.trans hrun).trans hfin

end StatmanBarendregt
