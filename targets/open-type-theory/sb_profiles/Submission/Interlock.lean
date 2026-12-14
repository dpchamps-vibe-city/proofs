import Submission.Double
import Submission.Handshake

/-!
# Locks with adjustable stack balance

`Emits p s` describes a key with an excess of s arguments, not necessarily
fixed arguments: they can depend on the receiver. In particular we can use
both I and a nonlinear guard Q. We compensate for the excess by inserting
s ignored inputs on the way to the outer checkpoint of `Checkpoint.D`.
-/
namespace SBInterlock
open Tronci Tronci.Term Tronci.Queries Tronci.Twice Tronci.Guards

def Emits (p : Term) (s : Nat) : Prop :=
  p.Closed ∧ p.Normal ∧ Conv (p ⬝ I) I ∧
  ∀ h : Term, ∃ l : List Term, l.length = s ∧ Conv (p ⬝ h) (apps h l)

def base : Term := lam (var 0 ⬝ I ⬝ T)

def balanced (r : Nat) (x : Term) := lam (wait r (x.rename Nat.succ ⬝ var 0))

def finish (r : Nat) := I :: (List.replicate r I ++ [T])

def via (r : Nat) (z : Term) :=
  lam (apps (z.rename Nat.succ ⬝ balanced r (var 0)) (finish r))

def deck (r m : Nat) (u : Term) :=
  List.replicate (m-r) u ++ Checkpoint.key m :: List.replicate m u

def body (r m : Nat) (u x : Term) :=
  apps (x ⬝ wait m (Checkpoint.latch (balanced r x))) (deck r m u ++ finish r)

/-- Normal form of `via r (Checkpoint.D m)` with arbitrary *outer* junk. -/
def armed (r m : Nat) (u : Term) := lam (body r m (u.rename Nat.succ) (var 0))

end SBInterlock
