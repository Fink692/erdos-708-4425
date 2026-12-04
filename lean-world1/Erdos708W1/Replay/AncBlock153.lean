import Erdos708W1.Replay.AncBlock144

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt2449 : window anchorJobs fastJobOK 2449 8 := by
  unfold window
  decide +kernel

private theorem AncAt2457 : window anchorJobs fastJobOK 2457 8 := by
  unfold window
  decide +kernel

theorem AncSlice153 : window anchorJobs anchorJobOK 2449 16 := by
  rw [anchorJob_eq]
  exact join AncAt2449 AncAt2457

end Erdos708W1.Replay
