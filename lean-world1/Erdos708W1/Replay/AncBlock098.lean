import Erdos708W1.Replay.AncBlock089

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt1569 : window anchorJobs fastJobOK 1569 8 := by
  unfold window
  decide +kernel

private theorem AncAt1577 : window anchorJobs fastJobOK 1577 8 := by
  unfold window
  decide +kernel

theorem AncSlice098 : window anchorJobs anchorJobOK 1569 16 := by
  rw [anchorJob_eq]
  exact join AncAt1569 AncAt1577

end Erdos708W1.Replay
