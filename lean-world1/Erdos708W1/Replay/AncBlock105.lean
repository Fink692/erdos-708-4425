import Erdos708W1.Replay.AncBlock096

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt1681 : window anchorJobs fastJobOK 1681 8 := by
  unfold window
  decide +kernel

private theorem AncAt1689 : window anchorJobs fastJobOK 1689 8 := by
  unfold window
  decide +kernel

theorem AncSlice105 : window anchorJobs anchorJobOK 1681 16 := by
  rw [anchorJob_eq]
  exact join AncAt1681 AncAt1689

end Erdos708W1.Replay
