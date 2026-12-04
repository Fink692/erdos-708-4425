import Erdos708W1.Replay.AncBlock289

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt4769 : window anchorJobs fastJobOK 4769 8 := by
  unfold window
  decide +kernel

private theorem AncAt4777 : window anchorJobs fastJobOK 4777 8 := by
  unfold window
  decide +kernel

theorem AncSlice298 : window anchorJobs anchorJobOK 4769 16 := by
  rw [anchorJob_eq]
  exact join AncAt4769 AncAt4777

end Erdos708W1.Replay
