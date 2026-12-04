import Erdos708W1.Replay.Assembly
import Erdos708W1.Replay.Ord00

namespace Erdos708W1.Replay
open FiniteGeometry FiniteBudget TailArithmetic

def window {α} (xs : List α) (p : α → Bool) (i n : Nat) : Prop :=
  ((xs.drop i).take n).all p = true

theorem join {α} {xs : List α} {p : α → Bool} {i m n : Nat}
    (left : window xs p i m) (right : window xs p (i+m) n) : window xs p i (m+n) := by
  unfold window at *
  rw [List.take_add, List.all_append, List.drop_drop, left, right]
  rfl

theorem finish {α} {xs : List α} {p : α → Bool} {n : Nat} (len : xs.length = n)
    (done : window xs p 0 n) : xs.all p = true := by
  simpa only [window, List.drop_zero, ← len, List.take_length] using done

def extraJobs := (anchor.zip bandMeshes).zip buckets.tail
def extraJobOK (a : (AnchorRow × List (Fin 125)) × Bucket) : Bool :=
  compatibleBills a.1.1.lo a.1.1.hi a.2 && bucketExtras a.1.1 a.1.2 a.2

end Erdos708W1.Replay
