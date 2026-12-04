import Erdos708W1.Replay.AncBlock305

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt5025 : window anchorJobs fastJobOK 5025 8 := by
  unfold window
  decide +kernel

private theorem AncAt5033 : window anchorJobs fastJobOK 5033 8 := by
  unfold window
  decide +kernel

theorem AncSlice314 : window anchorJobs anchorJobOK 5025 16 := by
  rw [anchorJob_eq]
  exact join AncAt5025 AncAt5033

end Erdos708W1.Replay
