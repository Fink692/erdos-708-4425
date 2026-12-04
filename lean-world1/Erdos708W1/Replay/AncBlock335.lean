import Erdos708W1.Replay.AncBlock326

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt5361 : window anchorJobs fastJobOK 5361 8 := by
  unfold window
  decide +kernel

private theorem AncAt5369 : window anchorJobs fastJobOK 5369 8 := by
  unfold window
  decide +kernel

theorem AncSlice335 : window anchorJobs anchorJobOK 5361 16 := by
  rw [anchorJob_eq]
  exact join AncAt5361 AncAt5369

end Erdos708W1.Replay
