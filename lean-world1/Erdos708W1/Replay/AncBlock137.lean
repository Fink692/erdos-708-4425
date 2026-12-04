import Erdos708W1.Replay.AncBlock128

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt2193 : window anchorJobs fastJobOK 2193 8 := by
  unfold window
  decide +kernel

private theorem AncAt2201 : window anchorJobs fastJobOK 2201 8 := by
  unfold window
  decide +kernel

theorem AncSlice137 : window anchorJobs anchorJobOK 2193 16 := by
  rw [anchorJob_eq]
  exact join AncAt2193 AncAt2201

end Erdos708W1.Replay
