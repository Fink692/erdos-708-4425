import Erdos708W1.Replay.AncBlock059

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt1025 : window anchorJobs fastJobOK 1025 8 := by
  unfold window
  decide +kernel

private theorem AncAt1033 : window anchorJobs fastJobOK 1033 8 := by
  unfold window
  decide +kernel

theorem AncSlice064 : window anchorJobs anchorJobOK 1025 16 := by
  rw [anchorJob_eq]
  exact join AncAt1025 AncAt1033

end Erdos708W1.Replay
