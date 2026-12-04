import Erdos708W1.Replay.AncBlock188

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt3153 : window anchorJobs fastJobOK 3153 8 := by
  unfold window
  decide +kernel

private theorem AncAt3161 : window anchorJobs fastJobOK 3161 8 := by
  unfold window
  decide +kernel

theorem AncSlice197 : window anchorJobs anchorJobOK 3153 16 := by
  rw [anchorJob_eq]
  exact join AncAt3153 AncAt3161

end Erdos708W1.Replay
