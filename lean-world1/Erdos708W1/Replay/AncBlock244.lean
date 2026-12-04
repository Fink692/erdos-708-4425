import Erdos708W1.Replay.AncBlock235

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt3905 : window anchorJobs fastJobOK 3905 8 := by
  unfold window
  decide +kernel

private theorem AncAt3913 : window anchorJobs fastJobOK 3913 8 := by
  unfold window
  decide +kernel

theorem AncSlice244 : window anchorJobs anchorJobOK 3905 16 := by
  rw [anchorJob_eq]
  exact join AncAt3905 AncAt3913

end Erdos708W1.Replay
