import Erdos708W1.Replay.AncBlock185

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt3105 : window anchorJobs fastJobOK 3105 8 := by
  unfold window
  decide +kernel

private theorem AncAt3113 : window anchorJobs fastJobOK 3113 8 := by
  unfold window
  decide +kernel

theorem AncSlice194 : window anchorJobs anchorJobOK 3105 16 := by
  rw [anchorJob_eq]
  exact join AncAt3105 AncAt3113

end Erdos708W1.Replay
