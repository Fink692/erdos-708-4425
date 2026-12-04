import Erdos708W1.Replay.AncBlock286

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt4721 : window anchorJobs fastJobOK 4721 8 := by
  unfold window
  decide +kernel

private theorem AncAt4729 : window anchorJobs fastJobOK 4729 8 := by
  unfold window
  decide +kernel

theorem AncSlice295 : window anchorJobs anchorJobOK 4721 16 := by
  rw [anchorJob_eq]
  exact join AncAt4721 AncAt4729

end Erdos708W1.Replay
