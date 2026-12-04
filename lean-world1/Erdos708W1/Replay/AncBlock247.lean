import Erdos708W1.Replay.AncBlock238

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt3953 : window anchorJobs fastJobOK 3953 8 := by
  unfold window
  decide +kernel

private theorem AncAt3961 : window anchorJobs fastJobOK 3961 8 := by
  unfold window
  decide +kernel

theorem AncSlice247 : window anchorJobs anchorJobOK 3953 16 := by
  rw [anchorJob_eq]
  exact join AncAt3953 AncAt3961

end Erdos708W1.Replay
