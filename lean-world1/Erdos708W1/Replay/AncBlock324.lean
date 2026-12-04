import Erdos708W1.Replay.AncBlock315

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt5185 : window anchorJobs fastJobOK 5185 8 := by
  unfold window
  decide +kernel

private theorem AncAt5193 : window anchorJobs fastJobOK 5193 8 := by
  unfold window
  decide +kernel

theorem AncSlice324 : window anchorJobs anchorJobOK 5185 16 := by
  rw [anchorJob_eq]
  exact join AncAt5185 AncAt5193

end Erdos708W1.Replay
