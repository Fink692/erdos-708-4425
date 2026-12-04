import Erdos708W1.Replay.AncBlock152

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt2577 : window anchorJobs fastJobOK 2577 8 := by
  unfold window
  decide +kernel

private theorem AncAt2585 : window anchorJobs fastJobOK 2585 8 := by
  unfold window
  decide +kernel

theorem AncSlice161 : window anchorJobs anchorJobOK 2577 16 := by
  rw [anchorJob_eq]
  exact join AncAt2577 AncAt2585

end Erdos708W1.Replay
