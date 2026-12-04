import Erdos708W1.Replay.AncBlock092

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt1617 : window anchorJobs fastJobOK 1617 8 := by
  unfold window
  decide +kernel

private theorem AncAt1625 : window anchorJobs fastJobOK 1625 8 := by
  unfold window
  decide +kernel

theorem AncSlice101 : window anchorJobs anchorJobOK 1617 16 := by
  rw [anchorJob_eq]
  exact join AncAt1617 AncAt1625

end Erdos708W1.Replay
