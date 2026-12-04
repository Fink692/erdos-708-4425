import Erdos708W1.Replay.AncBlock124

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt2129 : window anchorJobs fastJobOK 2129 8 := by
  unfold window
  decide +kernel

private theorem AncAt2137 : window anchorJobs fastJobOK 2137 8 := by
  unfold window
  decide +kernel

theorem AncSlice133 : window anchorJobs anchorJobOK 2129 16 := by
  rw [anchorJob_eq]
  exact join AncAt2129 AncAt2137

end Erdos708W1.Replay
