import Erdos708W1.Replay.AncBlock018

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt369 : window anchorJobs fastJobOK 369 8 := by
  unfold window
  decide +kernel

private theorem AncAt377 : window anchorJobs fastJobOK 377 8 := by
  unfold window
  decide +kernel

theorem AncSlice023 : window anchorJobs anchorJobOK 369 16 := by
  rw [anchorJob_eq]
  exact join AncAt369 AncAt377

end Erdos708W1.Replay
