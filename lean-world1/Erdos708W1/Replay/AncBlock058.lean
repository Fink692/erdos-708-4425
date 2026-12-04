import Erdos708W1.Replay.AncBlock053

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt929 : window anchorJobs fastJobOK 929 8 := by
  unfold window
  decide +kernel

private theorem AncAt937 : window anchorJobs fastJobOK 937 8 := by
  unfold window
  decide +kernel

theorem AncSlice058 : window anchorJobs anchorJobOK 929 16 := by
  rw [anchorJob_eq]
  exact join AncAt929 AncAt937

end Erdos708W1.Replay
