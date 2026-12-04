import Erdos708W1.Replay.AncBlock158

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt2673 : window anchorJobs fastJobOK 2673 8 := by
  unfold window
  decide +kernel

private theorem AncAt2681 : window anchorJobs fastJobOK 2681 8 := by
  unfold window
  decide +kernel

theorem AncSlice167 : window anchorJobs anchorJobOK 2673 16 := by
  rw [anchorJob_eq]
  exact join AncAt2673 AncAt2681

end Erdos708W1.Replay
