import Erdos708W1.Replay.AncBlock176

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt2961 : window anchorJobs fastJobOK 2961 8 := by
  unfold window
  decide +kernel

private theorem AncAt2969 : window anchorJobs fastJobOK 2969 8 := by
  unfold window
  decide +kernel

theorem AncSlice185 : window anchorJobs anchorJobOK 2961 16 := by
  rw [anchorJob_eq]
  exact join AncAt2961 AncAt2969

end Erdos708W1.Replay
