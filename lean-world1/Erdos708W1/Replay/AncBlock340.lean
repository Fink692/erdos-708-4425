import Erdos708W1.Replay.AncBlock331

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt5441 : window anchorJobs fastJobOK 5441 8 := by
  unfold window
  decide +kernel

private theorem AncAt5449 : window anchorJobs fastJobOK 5449 8 := by
  unfold window
  decide +kernel

theorem AncSlice340 : window anchorJobs anchorJobOK 5441 16 := by
  rw [anchorJob_eq]
  exact join AncAt5441 AncAt5449

end Erdos708W1.Replay
