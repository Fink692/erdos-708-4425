import Erdos708W1.Replay.AncBlock347

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt5697 : window anchorJobs fastJobOK 5697 8 := by
  unfold window
  decide +kernel

private theorem AncAt5705 : window anchorJobs fastJobOK 5705 8 := by
  unfold window
  decide +kernel

theorem AncSlice356 : window anchorJobs anchorJobOK 5697 16 := by
  rw [anchorJob_eq]
  exact join AncAt5697 AncAt5705

end Erdos708W1.Replay
