import Erdos708W1.Replay.AncBlock023

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt449 : window anchorJobs fastJobOK 449 8 := by
  unfold window
  decide +kernel

private theorem AncAt457 : window anchorJobs fastJobOK 457 8 := by
  unfold window
  decide +kernel

theorem AncSlice028 : window anchorJobs anchorJobOK 449 16 := by
  rw [anchorJob_eq]
  exact join AncAt449 AncAt457

end Erdos708W1.Replay
