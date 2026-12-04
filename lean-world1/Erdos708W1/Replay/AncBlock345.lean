import Erdos708W1.Replay.AncBlock336

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt5521 : window anchorJobs fastJobOK 5521 8 := by
  unfold window
  decide +kernel

private theorem AncAt5529 : window anchorJobs fastJobOK 5529 8 := by
  unfold window
  decide +kernel

theorem AncSlice345 : window anchorJobs anchorJobOK 5521 16 := by
  rw [anchorJob_eq]
  exact join AncAt5521 AncAt5529

end Erdos708W1.Replay
