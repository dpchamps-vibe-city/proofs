import Submission

set_option pp.fullNames true in
set_option pp.privateNames true in
#print sb_quotation_implies_separable
#print axioms sb_quotation_implies_separable
#print Tronci.IsNormalFamily
#print Tronci.IsQuoter
#print Tronci.Conv
#print Tronci.Beta
#print equations Tronci.codeBody
#print Tronci.syntaxCode
#print Tronci.church
#print StatmanBarendregt.c
#print StatmanBarendregt.flipArgs
#print StatmanBarendregt.Separable
#print StatmanBarendregt.IsSeparator
#print StatmanBarendregt.betaRange
#print axioms Tronci.Conv.eq_of_normal
#print axioms Tronci.church_headRed
#print axioms Tronci.church_successor
#print axioms Tronci.church_quoter
#print axioms Tronci.syntaxCode_conv_iff
#print axioms StatmanBarendregt.c_iter
#print axioms StatmanBarendregt.flip_church
#print axioms StatmanBarendregt.c_conv_iff
#print axioms StatmanBarendregt.isSeparator_iff

open Tronci Tronci.Term StatmanBarendregt
namespace QuotationReview

/- A bounded evaluator for small concrete tests. Fuel bounds call depth, not
   β steps; there is no assertion that an arbitrary result is a normal form. -/
def run : Nat → Term → Term
  | 0, t => t
  | _+1, var i => var i
  | n+1, lam t => lam (run n t)
  | n+1, app s t =>
    match run n s with
    | lam b => run n (b.inst (run n t))
    | g => g ⬝ run n t

theorem run_ok (n : Nat) (t : Term) : Conv t (run n t) := by
  induction n generalizing t with
  | zero => exact .refl _
  | succ n ih =>
    cases t with
    | var => exact .refl _
    | lam t => exact (ih t).map lam Beta.lam
    | app s t =>
      apply Conv.trans ((ih s).map (· ⬝ t) (Beta.appL t))
      apply Conv.trans ((ih t).map (app (run n s)) (Beta.appR _))
      rw [run]
      cases run n s with
      | lam b => exact (Beta.root _ _).conv.trans (ih _)
      | _ => exact .refl _

theorem trace (n : Nat) (s t : Term) (h : run n s = t) : Conv s t := h ▸ run_ok n s

/- Deliberately use open handlers overlapping the code's binder indices.
   A lambda *in the input tree* does not bind an output variable. -/
def sample := lam (var 0 ⬝ var 3)
def marked := var 2 ⬝ (var 1 ⬝ (var 0 ⬝ church 0) ⬝ (var 0 ⬝ church 3))

theorem open_markers :
    Conv (syntaxCode sample ⬝ var 0 ⬝ var 1 ⬝ var 2) marked ∧
    SBQuote.foldBody (var 2) (var 1) (var 0) sample = marked ∧
    (codeBody sample).subst (SBQuote.sub3 (var 0) (var 1) (var 2)) = marked :=
  ⟨trace 16 _ _ rfl, rfl, rfl⟩

/- Now put a real extra binder in the triple body. Index 0 must stay
   bound, the three arguments must be lifted, and 7 must drop to 4. -/
def trap := lam (var 0 ⬝ var 1 ⬝ var 2 ⬝ var 3 ⬝ var 7)
def safe := lam (var 0 ⬝ var 3 ⬝ var 2 ⬝ var 1 ⬝ var 4)

theorem no_capture :
    Conv (lam (lam (lam trap)) ⬝ var 0 ⬝ var 1 ⬝ var 2) safe ∧
    trap.subst (SBQuote.sub3 (var 0) (var 1) (var 2)) = safe :=
  ⟨trace 16 _ _ rfl, rfl⟩

set_option maxHeartbeats 2000000 in
theorem pair_cases :
    Conv (SBQuote.pairN ⬝ church 0 ⬝ church 0) (church 1) ∧
    Conv (SBQuote.pairN ⬝ church 0 ⬝ church 3) (church 7) ∧
    Conv (SBQuote.pairN ⬝ church 3 ⬝ church 0) (church 8) := by
  exact ⟨trace 18 _ _ rfl, trace 18 _ _ rfl, trace 18 _ _ rfl⟩

set_option maxHeartbeats 4000000 in
theorem on_zero : Conv (SBQuote.sepD churchQuoter ⬝ church 0) (c 31) :=
  trace 32 _ _ rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem on_one : Conv (SBQuote.sepD churchQuoter ⬝ church 1) (c 211) :=
  trace 48 _ _ rfl

/- Put a redex *under both lambdas*; the discarded argument mentions
   all three variables 0,1,2 free. The first two bound indices survive. -/
def theta : Term :=
  lam (lam (lam (var 1 ⬝ var 2) ⬝ (var 2 ⬝ var 3 ⬝ var 4)))

theorem presentation : ¬theta.Closed ∧ Conv theta (church 1) := by
  refine ⟨fun h => (h 0).2.1.1 rfl, ?_⟩
  exact (Beta.lam (.lam (.root (var 1 ⬝ var 2) (var 2 ⬝ var 3 ⬝ var 4)))).conv

theorem fixed_not_raw : Conv (churchQuoter ⬝ theta) (syntaxCode (church 1)) ∧
    ¬Conv (churchQuoter ⬝ theta) (syntaxCode theta) := by
  have h := church_quoter.2 1 theta presentation.2
  refine ⟨h, fun raw => ?_⟩
  have e := syntaxCode_conv_iff.mp (raw.symm.trans h)
  exact presentation.1 (e.symm ▸ church_closed 1)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem open_run : Conv (SBQuote.sepD churchQuoter ⬝ theta) (c 211) :=
  trace 48 _ _ rfl

/- Additional unit tests: check Q's output by reduction alone, then feed
   the opposite tree from a constant source (not a quoter for this family). -/
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem source_checks : Conv (churchQuoter ⬝ theta) (syntaxCode (church 1)) ∧
    Conv (SBQuote.sepD (lam (syntaxCode (c 1))) ⬝ theta) (c 238) :=
  ⟨trace 18 _ _ rfl, trace 48 _ _ rfl⟩

/- Cross the two children with a second genuine family and quoter: the
   *inputs* are now step-first, but indices in their codes remain base-first. -/
def stepQ := lam (lam (lam (lam (var 0 ⬝ (var 0 ⬝
  (var 3 ⬝ (var 1 ⬝ codeBody (var 1)) ⬝ codeBody (var 0)))))))

theorem step_normal (n : Nat) : (c n).Normal := by
  suffices (iter (var 1) (var 0) n).Normal by
    intro t h
    cases h with | lam h => cases h with | lam h => exact this _ h
  induction n with
  | zero => intro t h; cases h
  | succ n ih =>
    intro t h
    cases h with
    | appL _ e => cases e
    | appR _ e => exact ih _ e

theorem step_family : IsNormalFamily c ∧ IsQuoter c stepQ := by
  refine ⟨⟨step_normal, c_closed, fun _ _ e => (c_conv_iff _ _).mp (e ▸ Conv.refl _)⟩,
    (isQuoter_iff _ _).mpr ⟨by simp [stepQ, codeBody, Closed, Fresh, church, iter], ?_⟩⟩
  intro n
  let s := var 1 ⬝ codeBody (var 1)
  let z := codeBody (var 0)
  have shape : codeBody (iter (var 1) (var 0) n) = iter s z n := by
    induction n with
    | zero => rfl
    | succ n ih => rw [iter, codeBody, ih]; rfl
  change Conv _ (lam (lam (lam (var 0 ⬝ (var 0 ⬝ codeBody (iter (var 1) (var 0) n))))))
  rw [shape]
  apply Conv.trans (Beta.root _ _).conv
  simp only [inst, Term.subst, up, single, (c_closed n).rename, codeBody, (church_closed _).subst]
  exact (c_iter n s z).map (fun t => lam (lam (lam (var 0 ⬝ (var 0 ⬝ t)))))
    (fun e => .lam (.lam (.lam (.appR _ (.appR _ e)))))

set_option maxRecDepth 16384 in
set_option maxHeartbeats 6000000 in
theorem crossed : Conv (SBQuote.sepD stepQ ⬝ c 0) (c 4) ∧
    Conv (SBQuote.sepD stepQ ⬝ c 1) (c 238) :=
  ⟨trace 32 _ _ rfl, trace 64 _ _ rfl⟩

/- Omitting flipArgs would not merely select a different labelling. -/
theorem unflipped_fails (n m : Nat) : ¬ Conv (church n) (c m) := by
  intro h
  have eq := h.eq_of_normal (church_normal n) (step_normal m)
  cases n <;> cases m <;> simp [church, c, iter] at eq

theorem flip_edges : Conv (flipArgs ⬝ church 0) (c 0) ∧ Conv (flipArgs ⬝ church 1) (c 1) :=
  ⟨trace 12 _ _ rfl, trace 12 _ _ rfl⟩

/- A quoter can tolerate repeats. The indexed conclusion cannot, so this
   negative control fails exactly the family's injectivity requirement. -/
theorem repeated : IsQuoter (fun _ => church 0) churchQuoter ∧
    ¬ Separable (fun _ => church 0) := by
  refine ⟨⟨church_quoter.1, fun _ => church_quoter.2 0⟩, ?_⟩
  rintro ⟨D, _, label, inj, out⟩
  exact Nat.zero_ne_one (inj ((c_conv_iff _ _).mp ((out 0).symm.trans (out 1))))

#print axioms run_ok
#print axioms trace
#print axioms open_markers
#print axioms no_capture
#print axioms pair_cases
#print axioms on_zero
#print axioms on_one
#print axioms presentation
#print axioms fixed_not_raw
#print axioms open_run
#print axioms source_checks
#print axioms step_normal
#print axioms step_family
#print axioms crossed
#print axioms unflipped_fails
#print axioms flip_edges
#print axioms repeated
end QuotationReview
