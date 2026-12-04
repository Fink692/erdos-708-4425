import Erdos708W1.Replay.AncBlock161

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt2721 : window anchorJobs fastJobOK 2721 8 := by
  unfold window
  decide +kernel

private theorem AncAt2729 : window anchorJobs fastJobOK 2729 8 := by
  unfold window
  decide +kernel

theorem AncSlice170 : window anchorJobs anchorJobOK 2721 16 := by
  rw [anchorJob_eq]
  exact join AncAt2721 AncAt2729

end Erdos708W1.Replay
