import Erdos708W1.Replay.AncBlock244

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt4049 : window anchorJobs fastJobOK 4049 8 := by
  unfold window
  decide +kernel

private theorem AncAt4057 : window anchorJobs fastJobOK 4057 8 := by
  unfold window
  decide +kernel

theorem AncSlice253 : window anchorJobs anchorJobOK 4049 16 := by
  rw [anchorJob_eq]
  exact join AncAt4049 AncAt4057

end Erdos708W1.Replay
