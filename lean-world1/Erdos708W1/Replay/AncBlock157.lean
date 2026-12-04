import Erdos708W1.Replay.AncBlock148

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt2513 : window anchorJobs fastJobOK 2513 8 := by
  unfold window
  decide +kernel

private theorem AncAt2521 : window anchorJobs fastJobOK 2521 8 := by
  unfold window
  decide +kernel

theorem AncSlice157 : window anchorJobs anchorJobOK 2513 16 := by
  rw [anchorJob_eq]
  exact join AncAt2513 AncAt2521

end Erdos708W1.Replay
