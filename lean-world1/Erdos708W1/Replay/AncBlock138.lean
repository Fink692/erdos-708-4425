import Erdos708W1.Replay.AncBlock129

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt2209 : window anchorJobs fastJobOK 2209 8 := by
  unfold window
  decide +kernel

private theorem AncAt2217 : window anchorJobs fastJobOK 2217 8 := by
  unfold window
  decide +kernel

theorem AncSlice138 : window anchorJobs anchorJobOK 2209 16 := by
  rw [anchorJob_eq]
  exact join AncAt2209 AncAt2217

end Erdos708W1.Replay
