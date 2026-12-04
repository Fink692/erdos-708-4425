import Erdos708W1.Replay.AncBlock274

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt4529 : window anchorJobs fastJobOK 4529 8 := by
  unfold window
  decide +kernel

private theorem AncAt4537 : window anchorJobs fastJobOK 4537 8 := by
  unfold window
  decide +kernel

theorem AncSlice283 : window anchorJobs anchorJobOK 4529 16 := by
  rw [anchorJob_eq]
  exact join AncAt4529 AncAt4537

end Erdos708W1.Replay
