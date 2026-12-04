import Erdos708W1.Replay.AncBlock368

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt6033 : window anchorJobs fastJobOK 6033 8 := by
  unfold window
  decide +kernel

private theorem AncAt6041 : window anchorJobs fastJobOK 6041 8 := by
  unfold window
  decide +kernel

theorem AncSlice377 : window anchorJobs anchorJobOK 6033 16 := by
  rw [anchorJob_eq]
  exact join AncAt6033 AncAt6041

end Erdos708W1.Replay
