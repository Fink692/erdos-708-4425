import Erdos708W1.Replay.AncBlock048

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt849 : window anchorJobs fastJobOK 849 8 := by
  unfold window
  decide +kernel

private theorem AncAt857 : window anchorJobs fastJobOK 857 8 := by
  unfold window
  decide +kernel

theorem AncSlice053 : window anchorJobs anchorJobOK 849 16 := by
  rw [anchorJob_eq]
  exact join AncAt849 AncAt857

end Erdos708W1.Replay
