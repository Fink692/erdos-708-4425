import Erdos708W1.Replay.AncBlock290

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt4785 : window anchorJobs fastJobOK 4785 8 := by
  unfold window
  decide +kernel

private theorem AncAt4793 : window anchorJobs fastJobOK 4793 8 := by
  unfold window
  decide +kernel

theorem AncSlice299 : window anchorJobs anchorJobOK 4785 16 := by
  rw [anchorJob_eq]
  exact join AncAt4785 AncAt4793

end Erdos708W1.Replay
