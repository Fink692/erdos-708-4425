import Erdos708W1.Replay.AncBlock330

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt5425 : window anchorJobs fastJobOK 5425 8 := by
  unfold window
  decide +kernel

private theorem AncAt5433 : window anchorJobs fastJobOK 5433 8 := by
  unfold window
  decide +kernel

theorem AncSlice339 : window anchorJobs anchorJobOK 5425 16 := by
  rw [anchorJob_eq]
  exact join AncAt5425 AncAt5433

end Erdos708W1.Replay
