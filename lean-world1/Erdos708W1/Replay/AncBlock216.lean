import Erdos708W1.Replay.AncBlock207

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt3457 : window anchorJobs fastJobOK 3457 8 := by
  unfold window
  decide +kernel

private theorem AncAt3465 : window anchorJobs fastJobOK 3465 8 := by
  unfold window
  decide +kernel

theorem AncSlice216 : window anchorJobs anchorJobOK 3457 16 := by
  rw [anchorJob_eq]
  exact join AncAt3457 AncAt3465

end Erdos708W1.Replay
