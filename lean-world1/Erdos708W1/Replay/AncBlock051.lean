import Erdos708W1.Replay.AncBlock046

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt817 : window anchorJobs fastJobOK 817 8 := by
  unfold window
  decide +kernel

private theorem AncAt825 : window anchorJobs fastJobOK 825 8 := by
  unfold window
  decide +kernel

theorem AncSlice051 : window anchorJobs anchorJobOK 817 16 := by
  rw [anchorJob_eq]
  exact join AncAt817 AncAt825

end Erdos708W1.Replay
