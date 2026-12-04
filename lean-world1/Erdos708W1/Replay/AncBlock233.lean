import Erdos708W1.Replay.AncBlock224

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt3729 : window anchorJobs fastJobOK 3729 8 := by
  unfold window
  decide +kernel

private theorem AncAt3737 : window anchorJobs fastJobOK 3737 8 := by
  unfold window
  decide +kernel

theorem AncSlice233 : window anchorJobs anchorJobOK 3729 16 := by
  rw [anchorJob_eq]
  exact join AncAt3729 AncAt3737

end Erdos708W1.Replay
