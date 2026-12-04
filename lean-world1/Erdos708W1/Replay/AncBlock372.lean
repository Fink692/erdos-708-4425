import Erdos708W1.Replay.AncBlock363

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt5953 : window anchorJobs fastJobOK 5953 8 := by
  unfold window
  decide +kernel

private theorem AncAt5961 : window anchorJobs fastJobOK 5961 8 := by
  unfold window
  decide +kernel

theorem AncSlice372 : window anchorJobs anchorJobOK 5953 16 := by
  rw [anchorJob_eq]
  exact join AncAt5953 AncAt5961

end Erdos708W1.Replay
