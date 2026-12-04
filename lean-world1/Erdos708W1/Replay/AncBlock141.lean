import Erdos708W1.Replay.AncBlock132

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt2257 : window anchorJobs fastJobOK 2257 8 := by
  unfold window
  decide +kernel

private theorem AncAt2265 : window anchorJobs fastJobOK 2265 8 := by
  unfold window
  decide +kernel

theorem AncSlice141 : window anchorJobs anchorJobOK 2257 16 := by
  rw [anchorJob_eq]
  exact join AncAt2257 AncAt2265

end Erdos708W1.Replay
