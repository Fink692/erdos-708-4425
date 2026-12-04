import Erdos708W1.Replay.AncBlock027

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt513 : window anchorJobs fastJobOK 513 8 := by
  unfold window
  decide +kernel

private theorem AncAt521 : window anchorJobs fastJobOK 521 8 := by
  unfold window
  decide +kernel

theorem AncSlice032 : window anchorJobs anchorJobOK 513 16 := by
  rw [anchorJob_eq]
  exact join AncAt513 AncAt521

end Erdos708W1.Replay
