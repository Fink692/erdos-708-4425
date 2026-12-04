import Erdos708W1.Replay.AncBlock109

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt1889 : window anchorJobs fastJobOK 1889 8 := by
  unfold window
  decide +kernel

private theorem AncAt1897 : window anchorJobs fastJobOK 1897 8 := by
  unfold window
  decide +kernel

theorem AncSlice118 : window anchorJobs anchorJobOK 1889 16 := by
  rw [anchorJob_eq]
  exact join AncAt1889 AncAt1897

end Erdos708W1.Replay
