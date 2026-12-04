import Erdos708W1.Replay.AncBlock364

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt5969 : window anchorJobs fastJobOK 5969 8 := by
  unfold window
  decide +kernel

private theorem AncAt5977 : window anchorJobs fastJobOK 5977 8 := by
  unfold window
  decide +kernel

theorem AncSlice373 : window anchorJobs anchorJobOK 5969 16 := by
  rw [anchorJob_eq]
  exact join AncAt5969 AncAt5977

end Erdos708W1.Replay
