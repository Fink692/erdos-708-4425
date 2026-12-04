import Erdos708W1.Replay.AncBlock202

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt3377 : window anchorJobs fastJobOK 3377 8 := by
  unfold window
  decide +kernel

private theorem AncAt3385 : window anchorJobs fastJobOK 3385 8 := by
  unfold window
  decide +kernel

theorem AncSlice211 : window anchorJobs anchorJobOK 3377 16 := by
  rw [anchorJob_eq]
  exact join AncAt3377 AncAt3385

end Erdos708W1.Replay
