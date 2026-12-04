import Erdos708W1.Replay.AncBlock367

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt6017 : window anchorJobs fastJobOK 6017 8 := by
  unfold window
  decide +kernel

private theorem AncAt6025 : window anchorJobs fastJobOK 6025 8 := by
  unfold window
  decide +kernel

theorem AncSlice376 : window anchorJobs anchorJobOK 6017 16 := by
  rw [anchorJob_eq]
  exact join AncAt6017 AncAt6025

end Erdos708W1.Replay
