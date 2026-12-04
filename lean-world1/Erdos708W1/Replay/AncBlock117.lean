import Erdos708W1.Replay.AncBlock108

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt1873 : window anchorJobs fastJobOK 1873 8 := by
  unfold window
  decide +kernel

private theorem AncAt1881 : window anchorJobs fastJobOK 1881 8 := by
  unfold window
  decide +kernel

theorem AncSlice117 : window anchorJobs anchorJobOK 1873 16 := by
  rw [anchorJob_eq]
  exact join AncAt1873 AncAt1881

end Erdos708W1.Replay
