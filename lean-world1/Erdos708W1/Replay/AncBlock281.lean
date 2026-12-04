import Erdos708W1.Replay.AncBlock272

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt4497 : window anchorJobs fastJobOK 4497 8 := by
  unfold window
  decide +kernel

private theorem AncAt4505 : window anchorJobs fastJobOK 4505 8 := by
  unfold window
  decide +kernel

theorem AncSlice281 : window anchorJobs anchorJobOK 4497 16 := by
  rw [anchorJob_eq]
  exact join AncAt4497 AncAt4505

end Erdos708W1.Replay
