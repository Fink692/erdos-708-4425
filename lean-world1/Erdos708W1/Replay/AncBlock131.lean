import Erdos708W1.Replay.AncBlock122

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt2097 : window anchorJobs fastJobOK 2097 8 := by
  unfold window
  decide +kernel

private theorem AncAt2105 : window anchorJobs fastJobOK 2105 8 := by
  unfold window
  decide +kernel

theorem AncSlice131 : window anchorJobs anchorJobOK 2097 16 := by
  rw [anchorJob_eq]
  exact join AncAt2097 AncAt2105

end Erdos708W1.Replay
