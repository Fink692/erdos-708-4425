import Erdos708W1.Replay.AncBlock080

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt1425 : window anchorJobs fastJobOK 1425 8 := by
  unfold window
  decide +kernel

private theorem AncAt1433 : window anchorJobs fastJobOK 1433 8 := by
  unfold window
  decide +kernel

theorem AncSlice089 : window anchorJobs anchorJobOK 1425 16 := by
  rw [anchorJob_eq]
  exact join AncAt1425 AncAt1433

end Erdos708W1.Replay
