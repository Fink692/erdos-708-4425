import Erdos708W1.Replay.AncBlock359

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt5889 : window anchorJobs fastJobOK 5889 8 := by
  unfold window
  decide +kernel

private theorem AncAt5897 : window anchorJobs fastJobOK 5897 8 := by
  unfold window
  decide +kernel

theorem AncSlice368 : window anchorJobs anchorJobOK 5889 16 := by
  rw [anchorJob_eq]
  exact join AncAt5889 AncAt5897

end Erdos708W1.Replay
