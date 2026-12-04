import Erdos708W1.Replay.AncBlock087

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt1537 : window anchorJobs fastJobOK 1537 8 := by
  unfold window
  decide +kernel

private theorem AncAt1545 : window anchorJobs fastJobOK 1545 8 := by
  unfold window
  decide +kernel

theorem AncSlice096 : window anchorJobs anchorJobOK 1537 16 := by
  rw [anchorJob_eq]
  exact join AncAt1537 AncAt1545

end Erdos708W1.Replay
