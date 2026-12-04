import Erdos708W1.Replay.AncBlock327

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt5377 : window anchorJobs fastJobOK 5377 8 := by
  unfold window
  decide +kernel

private theorem AncAt5385 : window anchorJobs fastJobOK 5385 8 := by
  unfold window
  decide +kernel

theorem AncSlice336 : window anchorJobs anchorJobOK 5377 16 := by
  rw [anchorJob_eq]
  exact join AncAt5377 AncAt5385

end Erdos708W1.Replay
