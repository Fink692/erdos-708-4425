import Erdos708W1.Replay.AncBlock243

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt4033 : window anchorJobs fastJobOK 4033 8 := by
  unfold window
  decide +kernel

private theorem AncAt4041 : window anchorJobs fastJobOK 4041 8 := by
  unfold window
  decide +kernel

theorem AncSlice252 : window anchorJobs anchorJobOK 4033 16 := by
  rw [anchorJob_eq]
  exact join AncAt4033 AncAt4041

end Erdos708W1.Replay
