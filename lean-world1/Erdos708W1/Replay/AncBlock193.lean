import Erdos708W1.Replay.AncBlock184

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt3089 : window anchorJobs fastJobOK 3089 8 := by
  unfold window
  decide +kernel

private theorem AncAt3097 : window anchorJobs fastJobOK 3097 8 := by
  unfold window
  decide +kernel

theorem AncSlice193 : window anchorJobs anchorJobOK 3089 16 := by
  rw [anchorJob_eq]
  exact join AncAt3089 AncAt3097

end Erdos708W1.Replay
