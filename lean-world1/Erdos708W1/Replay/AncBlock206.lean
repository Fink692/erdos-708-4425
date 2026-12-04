import Erdos708W1.Replay.AncBlock197

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt3297 : window anchorJobs fastJobOK 3297 8 := by
  unfold window
  decide +kernel

private theorem AncAt3305 : window anchorJobs fastJobOK 3305 8 := by
  unfold window
  decide +kernel

theorem AncSlice206 : window anchorJobs anchorJobOK 3297 16 := by
  rw [anchorJob_eq]
  exact join AncAt3297 AncAt3305

end Erdos708W1.Replay
