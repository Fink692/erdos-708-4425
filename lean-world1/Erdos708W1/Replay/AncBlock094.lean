import Erdos708W1.Replay.AncBlock085

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt1505 : window anchorJobs fastJobOK 1505 8 := by
  unfold window
  decide +kernel

private theorem AncAt1513 : window anchorJobs fastJobOK 1513 8 := by
  unfold window
  decide +kernel

theorem AncSlice094 : window anchorJobs anchorJobOK 1505 16 := by
  rw [anchorJob_eq]
  exact join AncAt1505 AncAt1513

end Erdos708W1.Replay
