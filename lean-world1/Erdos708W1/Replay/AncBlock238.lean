import Erdos708W1.Replay.AncBlock229

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt3809 : window anchorJobs fastJobOK 3809 8 := by
  unfold window
  decide +kernel

private theorem AncAt3817 : window anchorJobs fastJobOK 3817 8 := by
  unfold window
  decide +kernel

theorem AncSlice238 : window anchorJobs anchorJobOK 3809 16 := by
  rw [anchorJob_eq]
  exact join AncAt3809 AncAt3817

end Erdos708W1.Replay
