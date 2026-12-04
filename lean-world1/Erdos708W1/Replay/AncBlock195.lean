import Erdos708W1.Replay.AncBlock186

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt3121 : window anchorJobs fastJobOK 3121 8 := by
  unfold window
  decide +kernel

private theorem AncAt3129 : window anchorJobs fastJobOK 3129 8 := by
  unfold window
  decide +kernel

theorem AncSlice195 : window anchorJobs anchorJobOK 3121 16 := by
  rw [anchorJob_eq]
  exact join AncAt3121 AncAt3129

end Erdos708W1.Replay
