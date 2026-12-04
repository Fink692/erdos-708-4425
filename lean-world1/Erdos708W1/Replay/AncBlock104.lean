import Erdos708W1.Replay.AncBlock095

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt1665 : window anchorJobs fastJobOK 1665 8 := by
  unfold window
  decide +kernel

private theorem AncAt1673 : window anchorJobs fastJobOK 1673 8 := by
  unfold window
  decide +kernel

theorem AncSlice104 : window anchorJobs anchorJobOK 1665 16 := by
  rw [anchorJob_eq]
  exact join AncAt1665 AncAt1673

end Erdos708W1.Replay
