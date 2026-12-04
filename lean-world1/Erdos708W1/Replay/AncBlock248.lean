import Erdos708W1.Replay.AncBlock239

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt3969 : window anchorJobs fastJobOK 3969 8 := by
  unfold window
  decide +kernel

private theorem AncAt3977 : window anchorJobs fastJobOK 3977 8 := by
  unfold window
  decide +kernel

theorem AncSlice248 : window anchorJobs anchorJobOK 3969 16 := by
  rw [anchorJob_eq]
  exact join AncAt3969 AncAt3977

end Erdos708W1.Replay
