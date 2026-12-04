import Erdos708W1.Replay.AncBlock078

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt1393 : window anchorJobs fastJobOK 1393 8 := by
  unfold window
  decide +kernel

private theorem AncAt1401 : window anchorJobs fastJobOK 1401 8 := by
  unfold window
  decide +kernel

theorem AncSlice087 : window anchorJobs anchorJobOK 1393 16 := by
  rw [anchorJob_eq]
  exact join AncAt1393 AncAt1401

end Erdos708W1.Replay
