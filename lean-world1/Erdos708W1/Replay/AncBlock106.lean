import Erdos708W1.Replay.AncBlock097

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt1697 : window anchorJobs fastJobOK 1697 8 := by
  unfold window
  decide +kernel

private theorem AncAt1705 : window anchorJobs fastJobOK 1705 8 := by
  unfold window
  decide +kernel

theorem AncSlice106 : window anchorJobs anchorJobOK 1697 16 := by
  rw [anchorJob_eq]
  exact join AncAt1697 AncAt1705

end Erdos708W1.Replay
