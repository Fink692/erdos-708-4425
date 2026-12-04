import Erdos708W1.Replay.AncBlock057

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt993 : window anchorJobs fastJobOK 993 8 := by
  unfold window
  decide +kernel

private theorem AncAt1001 : window anchorJobs fastJobOK 1001 8 := by
  unfold window
  decide +kernel

theorem AncSlice062 : window anchorJobs anchorJobOK 993 16 := by
  rw [anchorJob_eq]
  exact join AncAt993 AncAt1001

end Erdos708W1.Replay
