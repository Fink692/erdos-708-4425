import Erdos708W1.Replay.AncBlock110

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt1905 : window anchorJobs fastJobOK 1905 8 := by
  unfold window
  decide +kernel

private theorem AncAt1913 : window anchorJobs fastJobOK 1913 8 := by
  unfold window
  decide +kernel

theorem AncSlice119 : window anchorJobs anchorJobOK 1905 16 := by
  rw [anchorJob_eq]
  exact join AncAt1905 AncAt1913

end Erdos708W1.Replay
