import Erdos708W1.Replay.AncBlock173

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt2913 : window anchorJobs fastJobOK 2913 8 := by
  unfold window
  decide +kernel

private theorem AncAt2921 : window anchorJobs fastJobOK 2921 8 := by
  unfold window
  decide +kernel

theorem AncSlice182 : window anchorJobs anchorJobOK 2913 16 := by
  rw [anchorJob_eq]
  exact join AncAt2913 AncAt2921

end Erdos708W1.Replay
