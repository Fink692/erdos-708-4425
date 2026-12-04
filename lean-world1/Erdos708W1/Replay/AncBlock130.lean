import Erdos708W1.Replay.AncBlock121

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt2081 : window anchorJobs fastJobOK 2081 8 := by
  unfold window
  decide +kernel

private theorem AncAt2089 : window anchorJobs fastJobOK 2089 8 := by
  unfold window
  decide +kernel

theorem AncSlice130 : window anchorJobs anchorJobOK 2081 16 := by
  rw [anchorJob_eq]
  exact join AncAt2081 AncAt2089

end Erdos708W1.Replay
