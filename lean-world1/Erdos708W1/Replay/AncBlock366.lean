import Erdos708W1.Replay.AncBlock357

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt5857 : window anchorJobs fastJobOK 5857 8 := by
  unfold window
  decide +kernel

private theorem AncAt5865 : window anchorJobs fastJobOK 5865 8 := by
  unfold window
  decide +kernel

theorem AncSlice366 : window anchorJobs anchorJobOK 5857 16 := by
  rw [anchorJob_eq]
  exact join AncAt5857 AncAt5865

end Erdos708W1.Replay
