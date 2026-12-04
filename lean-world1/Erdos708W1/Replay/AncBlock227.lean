import Erdos708W1.Replay.AncBlock218

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt3633 : window anchorJobs fastJobOK 3633 8 := by
  unfold window
  decide +kernel

private theorem AncAt3641 : window anchorJobs fastJobOK 3641 8 := by
  unfold window
  decide +kernel

theorem AncSlice227 : window anchorJobs anchorJobOK 3633 16 := by
  rw [anchorJob_eq]
  exact join AncAt3633 AncAt3641

end Erdos708W1.Replay
