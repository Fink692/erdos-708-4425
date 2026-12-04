import Erdos708W1.Replay.AncBlock358

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt5873 : window anchorJobs fastJobOK 5873 8 := by
  unfold window
  decide +kernel

private theorem AncAt5881 : window anchorJobs fastJobOK 5881 8 := by
  unfold window
  decide +kernel

theorem AncSlice367 : window anchorJobs anchorJobOK 5873 16 := by
  rw [anchorJob_eq]
  exact join AncAt5873 AncAt5881

end Erdos708W1.Replay
