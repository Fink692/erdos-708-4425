import Erdos708W1.Replay.AncBlock341

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt5601 : window anchorJobs fastJobOK 5601 8 := by
  unfold window
  decide +kernel

private theorem AncAt5609 : window anchorJobs fastJobOK 5609 8 := by
  unfold window
  decide +kernel

theorem AncSlice350 : window anchorJobs anchorJobOK 5601 16 := by
  rw [anchorJob_eq]
  exact join AncAt5601 AncAt5609

end Erdos708W1.Replay
