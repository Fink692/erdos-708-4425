import Erdos708W1.Replay.AncBlock100

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt1745 : window anchorJobs fastJobOK 1745 8 := by
  unfold window
  decide +kernel

private theorem AncAt1753 : window anchorJobs fastJobOK 1753 8 := by
  unfold window
  decide +kernel

theorem AncSlice109 : window anchorJobs anchorJobOK 1745 16 := by
  rw [anchorJob_eq]
  exact join AncAt1745 AncAt1753

end Erdos708W1.Replay
