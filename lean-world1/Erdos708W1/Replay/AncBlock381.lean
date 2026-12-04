import Erdos708W1.Replay.AncBlock372

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt6097 : window anchorJobs fastJobOK 6097 8 := by
  unfold window
  decide +kernel

private theorem AncAt6105 : window anchorJobs fastJobOK 6105 8 := by
  unfold window
  decide +kernel

theorem AncSlice381 : window anchorJobs anchorJobOK 6097 16 := by
  rw [anchorJob_eq]
  exact join AncAt6097 AncAt6105

end Erdos708W1.Replay
