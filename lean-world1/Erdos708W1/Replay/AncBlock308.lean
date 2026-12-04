import Erdos708W1.Replay.AncBlock299

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt4929 : window anchorJobs fastJobOK 4929 8 := by
  unfold window
  decide +kernel

private theorem AncAt4937 : window anchorJobs fastJobOK 4937 8 := by
  unfold window
  decide +kernel

theorem AncSlice308 : window anchorJobs anchorJobOK 4929 16 := by
  rw [anchorJob_eq]
  exact join AncAt4929 AncAt4937

end Erdos708W1.Replay
