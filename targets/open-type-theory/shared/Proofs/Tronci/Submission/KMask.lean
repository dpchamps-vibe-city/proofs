import Submission.Quote
import Submission.Paint

/-!An open template can be instantiated independently at each free occurrence.
We can even replace a whole application of two free variables by a hole:
that application has no redex and cannot acquire one by popping a binder.
-/
namespace Tronci.Machine.KRead
open Term Queries

inductive Mask : Nat → Term → Term → Prop
  | var {n i} : Mask n (.var i) (.var i)
  | free {n i x} : n ≤ i → Mask n (.var i) x
  | pair {n i j x} : n ≤ i → n ≤ j → Mask n (.var i ⬝ .var j) x
  | app {n a b x y} : Mask n a x → Mask n b y → Mask n (a ⬝ b) (x ⬝ y)
  | lam {n a x} : Mask (n+1) a x → Mask n (.lam a) (.lam x)

namespace Mask
open Quote
variable {m n : Nat} {a b x y : Term}

theorem ren (h : Mask n a x) (ρ : Nat → Nat) (f : ∀ i, n ≤ i → m ≤ ρ i) :
    Mask m (a.rename ρ) (x.rename ρ) := by
  induction h generalizing m ρ with
  | var => exact .var
  | free e => exact .free (f _ e)
  | pair e d => exact .pair (f _ e) (f _ d)
  | app _ _ ih ik => exact .app (ih _ f) (ik _ f)
  | lam _ ih =>
    apply Mask.lam (ih (upRen ρ) ?_)
    rintro (_|i) hi
    · omega
    · exact Nat.succ_le_succ (f i (by omega))

theorem sub (h : Mask n a x) {σ ξ : Nat → Term}
    (g : ∀ i, Mask m (σ i) (ξ i)) (f : ∀ i, n ≤ i → ∃ j, m ≤ j ∧ σ i = Term.var j) :
    Mask m (a.subst σ) (x.subst ξ) := by
  induction h generalizing m σ ξ with
  | var => exact g _
  | free e =>
    obtain ⟨j,l,w⟩ := f _ e
    rw [Term.subst,w]; exact .free l
  | pair e d =>
    obtain ⟨j,l,w⟩ := f _ e
    obtain ⟨k,o,v⟩ := f _ d
    rw [Term.subst,Term.subst,Term.subst,w,v]; exact .pair l o
  | app _ _ ih ik => exact .app (ih g f) (ik g f)
  | lam _ ih =>
    apply Mask.lam
    apply ih (σ := up σ) (ξ := up ξ)
    · rintro (_|i)
      · exact .var
      · exact (g i).ren Nat.succ (fun _ => Nat.succ_le_succ)
    · rintro (_|i) hi
      · omega
      obtain ⟨j,l,w⟩ := f i (by omega)
      exact ⟨j+1,by omega,by rw [up,w]; rfl⟩

theorem inst (h : Mask (n+1) a x) (g : Mask n b y) : Mask n (a.inst b) (x.inst y) := by
  apply h.sub (σ := single b) (ξ := single y)
  · rintro (_|i); exact g; exact .var
  · rintro (_|i) hi; omega; exact ⟨i,by omega,rfl⟩

theorem step (e : Beta a b) (h : Mask n a x) : ∃ y, Conv x y ∧ Mask n b y := by
  induction e generalizing n x with
  | root =>
    cases h with | app l r => cases l with | lam k => exact ⟨_,(Beta.root _ _).conv,k.inst r⟩
  | lam _ ih =>
    cases h with | lam k =>
      obtain ⟨_,c,g⟩ := ih k
      exact ⟨_,c.map Term.lam Beta.lam,.lam g⟩
  | appL _ e ih =>
    cases h with
    | pair => cases e
    | app g k =>
      obtain ⟨_,c,g⟩ := ih g
      exact ⟨_,l c _,.app g k⟩
  | appR _ e ih =>
    cases h with
    | pair => cases e
    | app g k =>
      obtain ⟨_,c,k⟩ := ih k
      exact ⟨_,r _ c,.app g k⟩

theorem exact_of_small (h : Mask n a x) (c : small n a) : x = a := by
  induction h with
  | var => rfl
  | @free n i _ e => exact (c (i-n) (by omega)).elim
  | @pair n i _ _ e _ => exact ((c (i-n)).1 (by omega)).elim
  | app _ _ ih ik => exact congrArg₂ Term.app (ih fun i => (c i).1) (ik fun i => (c i).2)
  | lam _ ih => exact congrArg Term.lam (ih fun i => c i)

theorem preserves (h : Mask 0 a x) (e : Conv a b) (c : b.Closed) (normal : b.Normal) : Conv x b := by
  obtain ⟨u,p,q⟩ := e.join
  have eq := (Relation.reflTransGen_iff_eq normal).mp q
  subst u
  suffices ∃ y, Conv x y ∧ Mask 0 b y by
    obtain ⟨y,hc,k⟩ := this
    rwa [k.exact_of_small c] at hc
  clear e q c normal
  induction p with
  | refl => exact ⟨_,.refl _,h⟩
  | tail _ s ih =>
    obtain ⟨_,j,k⟩ := ih
    obtain ⟨_,m,t⟩ := step s k
    exact ⟨_,j.trans m,t⟩
end Mask

/-- At depth n the observer is n and the marker is n+1. They both
become a single new variable, different from the next observer. -/
inductive Strip : Nat → Term → Term → Prop
  | var {n i} : i < n → Strip n (.var i) (.var i)
  | halt {n} : Strip n (.var n) (.var (n+1))
  | box {n t} : Strip n (tag t (n+1)) (.var (n+1))
  | lam {n s t} : Strip (n+1) s t → Strip n (.lam s) (.lam t)
  | app {n s t u v} : Strip n s t → Strip n u v → Strip n (s ⬝ u) (t ⬝ v)

namespace Strip
variable {n m : Nat} {s t u : Term}

theorem noTag : ¬ Strip n (Term.var (n+1)) t := by
  intro h; cases h with | var e => omega

theorem unique (h : Strip n s t) (g : Strip n s u) : t = u := by
  induction h generalizing u with
  | var e => cases g <;> first | rfl | omega
  | halt => cases g <;> first | rfl | omega
  | @box n t =>
    generalize eq : tag t (n+1) = z at g
    cases g with
    | var | halt | lam => contradiction
    | box => rfl
    | app _ a => cases (Term.app.inj eq).2; exact (noTag a).elim
  | lam _ ih => cases g with | lam k => rw [ih k]
  | app _ b ih ik => cases g with
    | box => exact (noTag b).elim
    | app a c => rw [ih a,ik c]

theorem ren (h : Strip n s t) (ρ : Nat → Nat) (a : ρ n = m) (b : ρ (n+1) = m+1)
    (k : ∀ i, i < n → ρ i < m) : Strip m (s.rename ρ) (t.rename ρ) := by
  induction h generalizing ρ m with
  | var e => exact .var (k _ e)
  | halt => rw [rename,rename,a,b]; exact .halt
  | box => rw [tag_ren,rename,b]; exact .box
  | app _ _ ih ik => exact .app (ih _ a b k) (ik _ a b k)
  | lam _ ih =>
    apply Strip.lam (ih (upRen ρ) (by rw [upRen,a]) (by rw [upRen,b]) ?_)
    rintro (_|i) hi
    · exact Nat.zero_lt_succ _
    · exact Nat.succ_lt_succ (k _ (by omega))

theorem shift (h : Strip n s t) : Strip (n+1) (s.rename Nat.succ) (t.rename Nat.succ) :=
  h.ren _ rfl rfl (fun _ => Nat.succ_lt_succ)

theorem program (t : Term) {σ ξ : Nat → Term} (h : ∀ i, Strip n (σ i) (ξ i)) :
    Strip n (t.subst σ) (t.subst ξ) := by
  induction t generalizing σ ξ n with
  | var => exact h _
  | app _ _ ih ik => exact .app (ih h) (ik h)
  | lam _ ih =>
    apply Strip.lam
    apply ih (σ := up σ) (ξ := up ξ)
    rintro (_|i)
    · exact .var (Nat.zero_lt_succ _)
    · exact (h i).shift
end Strip
end Tronci.Machine.KRead
