import Erdos708W1.Replay.AncBlock160

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt2705 : window anchorJobs fastJobOK 2705 8 := by
  unfold window
  decide +kernel

private theorem AncAt2713 : window anchorJobs fastJobOK 2713 8 := by
  unfold window
  decide +kernel

theorem AncSlice169 : window anchorJobs anchorJobOK 2705 16 := by
  rw [anchorJob_eq]
  exact join AncAt2705 AncAt2713

end Erdos708W1.Replay
