import Erdos708W1.Replay.AncBlock310

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt5105 : window anchorJobs fastJobOK 5105 8 := by
  unfold window
  decide +kernel

private theorem AncAt5113 : window anchorJobs fastJobOK 5113 8 := by
  unfold window
  decide +kernel

theorem AncSlice319 : window anchorJobs anchorJobOK 5105 16 := by
  rw [anchorJob_eq]
  exact join AncAt5105 AncAt5113

end Erdos708W1.Replay
