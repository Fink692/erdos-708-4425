import Erdos708W1.Replay.AncBlock198

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt3313 : window anchorJobs fastJobOK 3313 8 := by
  unfold window
  decide +kernel

private theorem AncAt3321 : window anchorJobs fastJobOK 3321 8 := by
  unfold window
  decide +kernel

theorem AncSlice207 : window anchorJobs anchorJobOK 3313 16 := by
  rw [anchorJob_eq]
  exact join AncAt3313 AncAt3321

end Erdos708W1.Replay
