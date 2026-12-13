import Submission.Bounded

/-! The width is itself a runtime parameter. It suffices to extract *an
upper bound* on branching, possibly many-to-one and wildly inexact, not
the numeral, its index, or the arguments of any unbounded call. -/
noncomputable section
namespace Tronci.Machine.Window
open Term Queries Twice Expr

def iterV (z s : V) : Nat → V
  | 0 => z
  | k+1 => s ⊙ iterV z s k

def Counts (a : V) (k : Nat) := ∀ z s : V, a ⊙ z ⊙ s = iterV z s k

theorem count_church (n : Nat) : Counts (v (church n)) n := by
  intro z s
  have r := veq.mpr (church_headRed n (raw z) (raw s)).conv
  rw [vapp,vapp,rep,rep] at r
  apply r.trans
  clear r
  induction n with
  | zero => exact rep _
  | succ k ih => rw [iter,vapp,rep,ih,iterV]

/-- Uniform construction on a Church input, up to *beta* only. -/
def Family (f : Nat → V) := ∃ F : V, ∀ w x, Counts x w → F ⊙ x = f w

namespace Family
variable {a b : Nat → V}

theorem const (z : V) : Family (fun _ => z) := ⟨v T ⊙ z,fun _ _ _ => kt _ _⟩

theorem ap (ha : Family a) (hb : Family b) : Family (fun w => a w ⊙ b w) := by
  obtain ⟨p,hp⟩ := ha
  obtain ⟨q,hq⟩ := hb
  exact ⟨v comb ⊙ p ⊙ q,fun w x h => by rw [sc,hp w _ h,hq w _ h]⟩

theorem repeatV (ha : Family a) (hb : Family b) : Family (fun w => iterV (a w) (b w) w) := by
  obtain ⟨p,hp⟩ := ha
  obtain ⟨q,hq⟩ := hb
  refine ⟨fn 1 (arg 0 ◇ (val p ◇ arg 0) ◇ (val q ◇ arg 0)),fun w x h => ?_⟩
  simp only [fn,apply_bind,eval0,eval,push,hp w _ h,hq w _ h,h _ _]

theorem recursor (h : Family a) : Family (fun w => fix (a w)) :=
  ((const loopAux).ap h).ap ((const loopAux).ap h)

/-- Syntax construction before bracket abstraction. -/
inductive Uniform : (Nat → Expr) → Prop
  | index (i) : Uniform (fun _ => arg i)
  | value {g : Nat → V} : Family g → Uniform (fun w => val (g w))
  | both {x y} : Uniform x → Uniform y → Uniform (fun w => x w ◇ y w)

theorem Uniform.abstract {f} (h : Uniform f) : Uniform (fun w => (f w).abs) := by
  induction h with
  | index i =>
    cases i with
    | zero => exact .value (const _)
    | succ i => exact .both (.value (const _)) (.index i)
  | value a => exact .value ((const _).ap a)
  | both _ _ ih ik => exact .both (.both (.value (const _)) ih) ik

theorem Uniform.compile {f} (h : Uniform f) (ρ : Nat → V) : Family (fun w => (f w).eval ρ) := by
  induction h with
  | index i => exact const _
  | value h => exact h
  | both _ _ a b => exact a.ap b

theorem build (k : Nat) {f} (h : Uniform f) : Family (fun w => fn k (f w)) := by
  have a : Uniform (fun w => bind k (f w)) := by
    induction k with
    | zero => exact h
    | succ k ih => exact ih.abstract
  exact a.compile _

theorem gathered : Family (fun w => v (gather w)) := by
  have eq : (fun w => v (gather w)) = iterV (v I) (v grow) := by
    funext w
    induction w with
    | zero => rfl
    | succ w ih => rw [gather,vapp,ih,iterV]
  rw [eq]; exact (const _).repeatV (const _)

theorem wait : Family (fun w => ignore (w+1)) := by
  unfold ignore
  apply build
  exact .both (.both (.value ((const (v grow)).ap gathered))
    (.both (.value (const _)) (.index _))) (.value (const _))

theorem decoder : Family D := by
  unfold D; apply build
  exact .both (.value wait) (.both (.both (.index _) (.value (const _))) (.value (const _)))

theorem ending : Family E := by
  unfold E; apply build
  exact .both (.value wait) (.both (.index _) (.value (const _)))

def addPost := fn 2 (val (v comb) ◇ (val (v T) ◇ arg 0) ◇
  (val (v comb) ◇ val (v I) ◇ (val (v T) ◇ arg 1)))

theorem addPost_eq (a : V) (l : List V) : addPost ⊙ a ⊙ post l = post (a::l) := by
  simp only [addPost,fn,apply_bind,eval0,eval,push]; rfl

theorem post_iter (k : Nat) (x : V) (l : List V) :
    post (List.replicate k x ++ l) = iterV (post l) (addPost ⊙ x) k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [List.replicate_succ,List.cons_append,iterV,← ih,addPost_eq]

theorem single (ha : Family a) : Family (fun w => post [a w]) := by
  simp only [← addPost_eq]
  exact ((const addPost).ap ha).ap (const _)

theorem trailer : Family (fun w => post (trail w)) := by
  simp only [trail,post_iter]
  exact (single decoder).repeatV (const _)

theorem sender : Family send := by
  unfold send; apply build
  apply Uniform.both (.value trailer)
  repeat' first | apply Uniform.both | exact Uniform.index _ | exact Uniform.value (const _)

theorem slider : Family slide := by
  unfold slide; apply recursor; unfold body; apply build
  refine .both (.both (.value gathered) (.both (.both (.value sender) (.index 0)) (.index 1))) ?_
  repeat' first | apply Uniform.both | exact Uniform.index _ | exact Uniform.value (const _)

theorem selector : Family sel := by
  unfold sel; apply build
  exact .both (.value slider) (.both (.value (const _)) (.index 0))

theorem padding : Family (fun w => post (pad w)) := by
  simp only [pad,post_iter,iterV]
  have h := (const addPost).ap (selector.ap (const (v I)))
  exact h.ap ((single ending).repeatV h)

theorem runner : Family execute := by
  unfold execute; apply build
  exact .both (.both (.value (const _)) (.index _)) (.both (.value padding)
    (.both (.both (.both (.value (const _)) (.value selector)) (.index _)) (.index _)))

theorem adapter : Family adapt := by
  unfold adapt; apply recursor; unfold adaptBody; apply build
  repeat' first | apply Uniform.both | exact Uniform.index _ | exact Uniform.value padding |
    exact Uniform.value runner | exact Uniform.value (const _)

theorem extractor (O : Term) : Family (fun w => extract w O) := by
  unfold extract; apply build
  repeat' first | apply Uniform.both | exact Uniform.index _ | exact Uniform.value adapter |
    exact Uniform.value (const _)
end Family

end Tronci.Machine.Window
