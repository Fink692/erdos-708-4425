import Erdos708W1.Replay.AncBlock200

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt3345 : window anchorJobs fastJobOK 3345 8 := by
  unfold window
  decide +kernel

private theorem AncAt3353 : window anchorJobs fastJobOK 3353 8 := by
  unfold window
  decide +kernel

theorem AncSlice209 : window anchorJobs anchorJobOK 3345 16 := by
  rw [anchorJob_eq]
  exact join AncAt3345 AncAt3353

end Erdos708W1.Replay
