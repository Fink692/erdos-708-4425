import Erdos708W1.Replay.AncBlock120

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt2065 : window anchorJobs fastJobOK 2065 8 := by
  unfold window
  decide +kernel

private theorem AncAt2073 : window anchorJobs fastJobOK 2073 8 := by
  unfold window
  decide +kernel

theorem AncSlice129 : window anchorJobs anchorJobOK 2065 16 := by
  rw [anchorJob_eq]
  exact join AncAt2065 AncAt2073

end Erdos708W1.Replay
