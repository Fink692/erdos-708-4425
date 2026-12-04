import Erdos708W1.Replay.AncBlock039

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt705 : window anchorJobs fastJobOK 705 8 := by
  unfold window
  decide +kernel

private theorem AncAt713 : window anchorJobs fastJobOK 713 8 := by
  unfold window
  decide +kernel

theorem AncSlice044 : window anchorJobs anchorJobOK 705 16 := by
  rw [anchorJob_eq]
  exact join AncAt705 AncAt713

end Erdos708W1.Replay
