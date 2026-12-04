import Erdos708W1.Replay.AncBlock216

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt3601 : window anchorJobs fastJobOK 3601 8 := by
  unfold window
  decide +kernel

private theorem AncAt3609 : window anchorJobs fastJobOK 3609 8 := by
  unfold window
  decide +kernel

theorem AncSlice225 : window anchorJobs anchorJobOK 3601 16 := by
  rw [anchorJob_eq]
  exact join AncAt3601 AncAt3609

end Erdos708W1.Replay
