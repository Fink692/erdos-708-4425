import Erdos708W1.Replay.AncBlock105

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt1825 : window anchorJobs fastJobOK 1825 8 := by
  unfold window
  decide +kernel

private theorem AncAt1833 : window anchorJobs fastJobOK 1833 8 := by
  unfold window
  decide +kernel

theorem AncSlice114 : window anchorJobs anchorJobOK 1825 16 := by
  rw [anchorJob_eq]
  exact join AncAt1825 AncAt1833

end Erdos708W1.Replay
