import Erdos708W1.Replay.AncBlock236

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt3921 : window anchorJobs fastJobOK 3921 8 := by
  unfold window
  decide +kernel

private theorem AncAt3929 : window anchorJobs fastJobOK 3929 8 := by
  unfold window
  decide +kernel

theorem AncSlice245 : window anchorJobs anchorJobOK 3921 16 := by
  rw [anchorJob_eq]
  exact join AncAt3921 AncAt3929

end Erdos708W1.Replay
