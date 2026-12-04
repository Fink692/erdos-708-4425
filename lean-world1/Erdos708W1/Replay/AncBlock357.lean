import Erdos708W1.Replay.AncBlock348

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt5713 : window anchorJobs fastJobOK 5713 8 := by
  unfold window
  decide +kernel

private theorem AncAt5721 : window anchorJobs fastJobOK 5721 8 := by
  unfold window
  decide +kernel

theorem AncSlice357 : window anchorJobs anchorJobOK 5713 16 := by
  rw [anchorJob_eq]
  exact join AncAt5713 AncAt5721

end Erdos708W1.Replay
