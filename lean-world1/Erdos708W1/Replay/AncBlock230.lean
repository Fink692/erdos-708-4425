import Erdos708W1.Replay.AncBlock221

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt3681 : window anchorJobs fastJobOK 3681 8 := by
  unfold window
  decide +kernel

private theorem AncAt3689 : window anchorJobs fastJobOK 3689 8 := by
  unfold window
  decide +kernel

theorem AncSlice230 : window anchorJobs anchorJobOK 3681 16 := by
  rw [anchorJob_eq]
  exact join AncAt3681 AncAt3689

end Erdos708W1.Replay
