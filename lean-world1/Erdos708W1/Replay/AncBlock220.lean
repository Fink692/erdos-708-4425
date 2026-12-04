import Erdos708W1.Replay.AncBlock211

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt3521 : window anchorJobs fastJobOK 3521 8 := by
  unfold window
  decide +kernel

private theorem AncAt3529 : window anchorJobs fastJobOK 3529 8 := by
  unfold window
  decide +kernel

theorem AncSlice220 : window anchorJobs anchorJobOK 3521 16 := by
  rw [anchorJob_eq]
  exact join AncAt3521 AncAt3529

end Erdos708W1.Replay
