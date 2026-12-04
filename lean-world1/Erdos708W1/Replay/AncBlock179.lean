import Erdos708W1.Replay.AncBlock170

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt2865 : window anchorJobs fastJobOK 2865 8 := by
  unfold window
  decide +kernel

private theorem AncAt2873 : window anchorJobs fastJobOK 2873 8 := by
  unfold window
  decide +kernel

theorem AncSlice179 : window anchorJobs anchorJobOK 2865 16 := by
  rw [anchorJob_eq]
  exact join AncAt2865 AncAt2873

end Erdos708W1.Replay
