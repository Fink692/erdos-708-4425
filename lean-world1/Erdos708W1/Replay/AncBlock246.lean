import Erdos708W1.Replay.AncBlock237

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt3937 : window anchorJobs fastJobOK 3937 8 := by
  unfold window
  decide +kernel

private theorem AncAt3945 : window anchorJobs fastJobOK 3945 8 := by
  unfold window
  decide +kernel

theorem AncSlice246 : window anchorJobs anchorJobOK 3937 16 := by
  rw [anchorJob_eq]
  exact join AncAt3937 AncAt3945

end Erdos708W1.Replay
