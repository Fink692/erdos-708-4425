import Erdos708W1.Replay.AncBlock366

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt6001 : window anchorJobs fastJobOK 6001 8 := by
  unfold window
  decide +kernel

private theorem AncAt6009 : window anchorJobs fastJobOK 6009 8 := by
  unfold window
  decide +kernel

theorem AncSlice375 : window anchorJobs anchorJobOK 6001 16 := by
  rw [anchorJob_eq]
  exact join AncAt6001 AncAt6009

end Erdos708W1.Replay
