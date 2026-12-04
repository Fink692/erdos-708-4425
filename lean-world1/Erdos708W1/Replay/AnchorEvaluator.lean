import Erdos708W1.Replay.FastGrid
import Erdos708W1.Replay.FastPeak

namespace Erdos708W1.Replay
open FiniteGeometry

/-- Derive the executable predicate and its equality from the original checker. -/
private def evaluator : { f : AnchorJob → Bool // anchorJobOK = f } := by
  have h : anchorJobOK = anchorJobOK := rfl
  conv_rhs at h =>
    unfold anchorJobOK
    simp only [checkAnchorBox, checkAnchorCount, checkAnchorMarkov,
      peak_eq_fast, gridPeak_eq_fast, gridCheck_eq_fast]
  exact ⟨_, h⟩

def fastJobOK : AnchorJob → Bool := evaluator.val

theorem anchorJob_eq : anchorJobOK = fastJobOK := evaluator.property

end Erdos708W1.Replay
