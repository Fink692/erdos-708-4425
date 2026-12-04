import Erdos708W1.Replay.AncBlock258

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt4273 : window anchorJobs fastJobOK 4273 8 := by
  unfold window
  decide +kernel

private theorem AncAt4281 : window anchorJobs fastJobOK 4281 8 := by
  unfold window
  decide +kernel

theorem AncSlice267 : window anchorJobs anchorJobOK 4273 16 := by
  rw [anchorJob_eq]
  exact join AncAt4273 AncAt4281

end Erdos708W1.Replay
