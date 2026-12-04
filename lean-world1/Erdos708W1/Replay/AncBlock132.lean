import Erdos708W1.Replay.AncBlock123

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt2113 : window anchorJobs fastJobOK 2113 8 := by
  unfold window
  decide +kernel

private theorem AncAt2121 : window anchorJobs fastJobOK 2121 8 := by
  unfold window
  decide +kernel

theorem AncSlice132 : window anchorJobs anchorJobOK 2113 16 := by
  rw [anchorJob_eq]
  exact join AncAt2113 AncAt2121

end Erdos708W1.Replay
