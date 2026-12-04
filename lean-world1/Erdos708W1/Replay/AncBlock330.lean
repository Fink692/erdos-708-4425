import Erdos708W1.Replay.AncBlock321

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt5281 : window anchorJobs fastJobOK 5281 8 := by
  unfold window
  decide +kernel

private theorem AncAt5289 : window anchorJobs fastJobOK 5289 8 := by
  unfold window
  decide +kernel

theorem AncSlice330 : window anchorJobs anchorJobOK 5281 16 := by
  rw [anchorJob_eq]
  exact join AncAt5281 AncAt5289

end Erdos708W1.Replay
