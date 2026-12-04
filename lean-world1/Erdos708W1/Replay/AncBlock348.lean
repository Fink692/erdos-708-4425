import Erdos708W1.Replay.AncBlock339

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt5569 : window anchorJobs fastJobOK 5569 8 := by
  unfold window
  decide +kernel

private theorem AncAt5577 : window anchorJobs fastJobOK 5577 8 := by
  unfold window
  decide +kernel

theorem AncSlice348 : window anchorJobs anchorJobOK 5569 16 := by
  rw [anchorJob_eq]
  exact join AncAt5569 AncAt5577

end Erdos708W1.Replay
