import Erdos708W1.Replay.AncBlock171

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt2881 : window anchorJobs fastJobOK 2881 8 := by
  unfold window
  decide +kernel

private theorem AncAt2889 : window anchorJobs fastJobOK 2889 8 := by
  unfold window
  decide +kernel

theorem AncSlice180 : window anchorJobs anchorJobOK 2881 16 := by
  rw [anchorJob_eq]
  exact join AncAt2881 AncAt2889

end Erdos708W1.Replay
