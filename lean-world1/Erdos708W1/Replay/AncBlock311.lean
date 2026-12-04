import Erdos708W1.Replay.AncBlock302

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt4977 : window anchorJobs fastJobOK 4977 8 := by
  unfold window
  decide +kernel

private theorem AncAt4985 : window anchorJobs fastJobOK 4985 8 := by
  unfold window
  decide +kernel

theorem AncSlice311 : window anchorJobs anchorJobOK 4977 16 := by
  rw [anchorJob_eq]
  exact join AncAt4977 AncAt4985

end Erdos708W1.Replay
