import Erdos708W1.Replay.AncBlock045

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt801 : window anchorJobs fastJobOK 801 8 := by
  unfold window
  decide +kernel

private theorem AncAt809 : window anchorJobs fastJobOK 809 8 := by
  unfold window
  decide +kernel

theorem AncSlice050 : window anchorJobs anchorJobOK 801 16 := by
  rw [anchorJob_eq]
  exact join AncAt801 AncAt809

end Erdos708W1.Replay
