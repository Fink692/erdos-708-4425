import Erdos708W1.Replay.AncBlock199

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt3329 : window anchorJobs fastJobOK 3329 8 := by
  unfold window
  decide +kernel

private theorem AncAt3337 : window anchorJobs fastJobOK 3337 8 := by
  unfold window
  decide +kernel

theorem AncSlice208 : window anchorJobs anchorJobOK 3329 16 := by
  rw [anchorJob_eq]
  exact join AncAt3329 AncAt3337

end Erdos708W1.Replay
