import Erdos708W1.Replay.AncBlock060

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt1041 : window anchorJobs fastJobOK 1041 8 := by
  unfold window
  decide +kernel

private theorem AncAt1049 : window anchorJobs fastJobOK 1049 8 := by
  unfold window
  decide +kernel

theorem AncSlice065 : window anchorJobs anchorJobOK 1041 16 := by
  rw [anchorJob_eq]
  exact join AncAt1041 AncAt1049

end Erdos708W1.Replay
