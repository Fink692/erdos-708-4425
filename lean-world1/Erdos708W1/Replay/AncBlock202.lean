import Erdos708W1.Replay.AncBlock193

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt3233 : window anchorJobs fastJobOK 3233 8 := by
  unfold window
  decide +kernel

private theorem AncAt3241 : window anchorJobs fastJobOK 3241 8 := by
  unfold window
  decide +kernel

theorem AncSlice202 : window anchorJobs anchorJobOK 3233 16 := by
  rw [anchorJob_eq]
  exact join AncAt3233 AncAt3241

end Erdos708W1.Replay
