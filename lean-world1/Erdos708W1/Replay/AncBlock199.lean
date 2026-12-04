import Erdos708W1.Replay.AncBlock190

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt3185 : window anchorJobs fastJobOK 3185 8 := by
  unfold window
  decide +kernel

private theorem AncAt3193 : window anchorJobs fastJobOK 3193 8 := by
  unfold window
  decide +kernel

theorem AncSlice199 : window anchorJobs anchorJobOK 3185 16 := by
  rw [anchorJob_eq]
  exact join AncAt3185 AncAt3193

end Erdos708W1.Replay
