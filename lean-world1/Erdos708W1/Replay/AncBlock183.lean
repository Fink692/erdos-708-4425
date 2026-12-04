import Erdos708W1.Replay.AncBlock174

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt2929 : window anchorJobs fastJobOK 2929 8 := by
  unfold window
  decide +kernel

private theorem AncAt2937 : window anchorJobs fastJobOK 2937 8 := by
  unfold window
  decide +kernel

theorem AncSlice183 : window anchorJobs anchorJobOK 2929 16 := by
  rw [anchorJob_eq]
  exact join AncAt2929 AncAt2937

end Erdos708W1.Replay
