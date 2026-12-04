import Erdos708W1.Replay.AncBlock204

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt3409 : window anchorJobs fastJobOK 3409 8 := by
  unfold window
  decide +kernel

private theorem AncAt3417 : window anchorJobs fastJobOK 3417 8 := by
  unfold window
  decide +kernel

theorem AncSlice213 : window anchorJobs anchorJobOK 3409 16 := by
  rw [anchorJob_eq]
  exact join AncAt3409 AncAt3417

end Erdos708W1.Replay
