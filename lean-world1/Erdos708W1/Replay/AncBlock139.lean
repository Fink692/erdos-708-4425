import Erdos708W1.Replay.AncBlock130

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt2225 : window anchorJobs fastJobOK 2225 8 := by
  unfold window
  decide +kernel

private theorem AncAt2233 : window anchorJobs fastJobOK 2233 8 := by
  unfold window
  decide +kernel

theorem AncSlice139 : window anchorJobs anchorJobOK 2225 16 := by
  rw [anchorJob_eq]
  exact join AncAt2225 AncAt2233

end Erdos708W1.Replay
