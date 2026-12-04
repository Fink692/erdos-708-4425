import Erdos708W1.Replay.AncBlock205

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt3425 : window anchorJobs fastJobOK 3425 8 := by
  unfold window
  decide +kernel

private theorem AncAt3433 : window anchorJobs fastJobOK 3433 8 := by
  unfold window
  decide +kernel

theorem AncSlice214 : window anchorJobs anchorJobOK 3425 16 := by
  rw [anchorJob_eq]
  exact join AncAt3425 AncAt3433

end Erdos708W1.Replay
