import Submission.Dynamic

/-! A reduction of the general question to re-encoding the numerals with
observable bounds on branching. The re-encoding need not support any
specific operations (not even a zero-test), and the bound need not
separate inputs. The old storage operator is run on decoded data. -/
noncomputable section
namespace Tronci.Machine.Window
open Term Queries Twice Guards Expr

def Readable (d : Nat → Term) := ∃ A B W : V, ∀ n, ∃ t w,
  t.Closed ∧ Fits w t ∧ A ⊙ v (d n) = v t ∧ B ⊙ v t = v (d n) ∧ Counts (W ⊙ v (d n)) w

/-- Compose storage with a decoder before compiling. -/
def comp (O B : Term) := lam (O ⬝ (B ⬝ var 0))

theorem comp_run {O B t u : Term} (co : O.Closed) (cb : B.Closed)
    (store : ∀ θ, Conv θ t → HeadRed (O ⬝ θ ⬝ var 0) (var 0 ⬝ u))
    {q : Term} (dec : Conv (B ⬝ q) t) :
    ∀ θ, Conv θ q → HeadRed (comp O B ⬝ θ ⬝ var 0) (var 0 ⬝ u) := by
  intro θ h
  have p := (SpineStep.app (var 0) (.root (O ⬝ (B ⬝ var 0)) θ)).headRed
  simp only [inst,Term.subst,co.subst,cb.subst,single] at p
  exact p.trans (store _ ((Search.r B h).trans dec))

theorem readable {d : Nat → Term} (hd : IsNumeralSystem d) (hs : HasStorageOperator d)
    (condition : Readable d) : IsAdequate d := by
  obtain ⟨A,B,W,shape⟩ := condition
  obtain ⟨O,hO⟩ := hs
  obtain ⟨co,run⟩ := (isStorageOperator_iff _ _).mp hO
  let b := (raw B).subst (fun _ => I)
  have cb : b.Closed := fun _ => fresh_sub _ (fun _ => ic _)
  let U := comp O b
  have cu : U.Closed := fun _ => ⟨co _,cb _,Nat.zero_ne_add_one _⟩
  obtain ⟨f,hf⟩ := Family.extractor U
  let q := fn 1 (val f ◇ (val W ◇ arg 0) ◇ (val A ◇ arg 0))
  have extracted (n : Nat) : ∃ t, Conv t (d n) ∧ q ⊙ v (d n) = Quote.text t ∧
      HeadRed (O ⬝ d n ⬝ var 0) (var 0 ⬝ t) := by
    obtain ⟨x,w,cx,hx,a,hb,c⟩ := shape n
    obtain ⟨t,ct,ht,k⟩ := run n
    have hb' : Conv (raw B ⬝ x) (d n) := veq.mp (by rw [vapp,rep,hb])
    have dec : Conv (b ⬝ x) (d n) := by
      simpa only [Term.subst,cx.subst,(hd.closed n).subst] using cv_sub hb' (fun _ => I)
    refine ⟨t,ht,?_,k _ (Conv.refl _) _⟩
    simp only [q,fn,apply_bind,eval0,eval,push,hf w _ c,a]
    exact extract_eq cu cx hx ct (comp_run co cb (fun θ h => k θ h _) dec)
  apply Machine.adequate hd (fn 2 (val Quote.eq ◇ (val q ◇ arg 1) ◇ (val q ◇ arg 0)))
  intro m n
  obtain ⟨t,ht,k,et⟩ := extracted m
  obtain ⟨u,hu,l,eu⟩ := extracted n
  have iff : Quote.lit t = Quote.lit u ↔ m = n := by
    constructor
    · intro eq
      have eq' := Quote.lit_inj eq
      exact (hd.conv_iff m n).mp (ht.symm.trans (eq'.symm ▸ hu))
    · intro eq; subst n; exact congrArg _ (et.output_unique eu)
  simp only [fn,apply_bind,eval0,eval,push,k,l,Quote.text,Quote.equal,iff]

theorem dynamic {d : Nat → Term} (hd : IsNumeralSystem d) (hs : HasStorageOperator d)
    (W : V) (bound : ∀ n, ∃ w, Fits w (d n) ∧ Counts (W ⊙ v (d n)) w) : IsAdequate d := by
  apply readable hd hs
  refine ⟨v I, v I, W, fun n => ?_⟩
  obtain ⟨w,h,c⟩ := bound n
  exact ⟨_,w,hd.closed _,h,it _,it _,c⟩

theorem church_degree (n : Nat) : Degree 1 (church n) := by
  apply Degree.lam; apply Degree.lam
  induction n with
  | zero => exact .node 1 [] (by simp) (Nat.zero_le _)
  | succ n ih =>
    apply Degree.node 0 [iter (var 0) (var 1) n] _ (Nat.le_refl _)
    simpa using ih

def numberBody (Z P : V) := fn 2 (val Z ◇ arg 0 ◇ val (v (church 0)) ◇
  (val (v churchSucc) ◇ (arg 1 ◇ (val P ◇ arg 0))))

theorem from_predecessor {d : Nat → Term} (hd : IsNumeralSystem d) (ha : IsAdequate d) :
    Readable d := by
  obtain ⟨P,_,pred⟩ := ha
  obtain ⟨Z,_,base,step⟩ := hd.zeroTest
  obtain ⟨S,_,succ⟩ := hd.successor
  let A := fix (numberBody (v Z) (v P))
  have expand (x : V) : A ⊙ x = v Z ⊙ x ⊙ v (church 0) ⊙
      (v churchSucc ⊙ (A ⊙ (v P ⊙ x))) := by
    conv => lhs; unfold A; rw [fix_eq]
    simp only [numberBody,A,fn,apply_bind,eval0,eval,push]
  have translate (n : Nat) : A ⊙ v (d n) = v (church n) := by
    induction n with
    | zero => rw [expand,← vapp,veq.mpr base,kt]
    | succ n ih =>
      rw [expand,← vapp,veq.mpr (step n),kf,← vapp P,veq.mpr (pred n),ih]
      exact veq.mpr (church_successor.2 n)
  let B := fn 1 (arg 0 ◇ val (v (d 0)) ◇ val (v S))
  refine ⟨A,B,v T ⊙ v (church 1),fun n =>
    ⟨_,1,church_closed n,(church_degree n).fits,translate n,?_,by rw [kt]; exact count_church 1⟩⟩
  simp only [B,fn,apply_bind,eval0,eval,push,count_church n _ _]
  induction n with
  | zero => rfl
  | succ n ih => rw [iterV,ih]; exact veq.mpr (succ n)

theorem readable_iff {d : Nat → Term} (hd : IsNumeralSystem d) (hs : HasStorageOperator d) :
    Readable d ↔ IsAdequate d := ⟨readable hd hs,from_predecessor hd⟩

end Tronci.Machine.Window
