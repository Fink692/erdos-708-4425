import Erdos708W1.Replay.AncBlock069

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt1185 : window anchorJobs fastJobOK 1185 8 := by
  unfold window
  decide +kernel

private theorem AncAt1193 : window anchorJobs fastJobOK 1193 8 := by
  unfold window
  decide +kernel

theorem AncSlice074 : window anchorJobs anchorJobOK 1185 16 := by
  rw [anchorJob_eq]
  exact join AncAt1185 AncAt1193

end Erdos708W1.Replay
