import Erdos708W1.Replay.AncBlock028

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt529 : window anchorJobs fastJobOK 529 8 := by
  unfold window
  decide +kernel

private theorem AncAt537 : window anchorJobs fastJobOK 537 8 := by
  unfold window
  decide +kernel

theorem AncSlice033 : window anchorJobs anchorJobOK 529 16 := by
  rw [anchorJob_eq]
  exact join AncAt529 AncAt537

end Erdos708W1.Replay
