import Erdos708W1.Replay.AncBlock082

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt1457 : window anchorJobs fastJobOK 1457 8 := by
  unfold window
  decide +kernel

private theorem AncAt1465 : window anchorJobs fastJobOK 1465 8 := by
  unfold window
  decide +kernel

theorem AncSlice091 : window anchorJobs anchorJobOK 1457 16 := by
  rw [anchorJob_eq]
  exact join AncAt1457 AncAt1465

end Erdos708W1.Replay
