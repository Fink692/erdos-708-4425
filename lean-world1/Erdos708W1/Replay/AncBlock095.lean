import Erdos708W1.Replay.AncBlock086

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt1521 : window anchorJobs fastJobOK 1521 8 := by
  unfold window
  decide +kernel

private theorem AncAt1529 : window anchorJobs fastJobOK 1529 8 := by
  unfold window
  decide +kernel

theorem AncSlice095 : window anchorJobs anchorJobOK 1521 16 := by
  rw [anchorJob_eq]
  exact join AncAt1521 AncAt1529

end Erdos708W1.Replay
