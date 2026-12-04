import Erdos708W1.Replay.AncBlock093

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt1633 : window anchorJobs fastJobOK 1633 8 := by
  unfold window
  decide +kernel

private theorem AncAt1641 : window anchorJobs fastJobOK 1641 8 := by
  unfold window
  decide +kernel

theorem AncSlice102 : window anchorJobs anchorJobOK 1633 16 := by
  rw [anchorJob_eq]
  exact join AncAt1633 AncAt1641

end Erdos708W1.Replay
