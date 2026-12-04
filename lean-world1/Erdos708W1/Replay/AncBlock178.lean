import Erdos708W1.Replay.AncBlock169

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt2849 : window anchorJobs fastJobOK 2849 8 := by
  unfold window
  decide +kernel

private theorem AncAt2857 : window anchorJobs fastJobOK 2857 8 := by
  unfold window
  decide +kernel

theorem AncSlice178 : window anchorJobs anchorJobOK 2849 16 := by
  rw [anchorJob_eq]
  exact join AncAt2849 AncAt2857

end Erdos708W1.Replay
