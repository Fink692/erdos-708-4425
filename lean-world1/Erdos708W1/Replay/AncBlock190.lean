import Erdos708W1.Replay.AncBlock181

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt3041 : window anchorJobs fastJobOK 3041 8 := by
  unfold window
  decide +kernel

private theorem AncAt3049 : window anchorJobs fastJobOK 3049 8 := by
  unfold window
  decide +kernel

theorem AncSlice190 : window anchorJobs anchorJobOK 3041 16 := by
  rw [anchorJob_eq]
  exact join AncAt3041 AncAt3049

end Erdos708W1.Replay
