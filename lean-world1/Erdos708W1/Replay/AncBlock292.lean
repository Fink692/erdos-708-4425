import Erdos708W1.Replay.AncBlock283

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt4673 : window anchorJobs fastJobOK 4673 8 := by
  unfold window
  decide +kernel

private theorem AncAt4681 : window anchorJobs fastJobOK 4681 8 := by
  unfold window
  decide +kernel

theorem AncSlice292 : window anchorJobs anchorJobOK 4673 16 := by
  rw [anchorJob_eq]
  exact join AncAt4673 AncAt4681

end Erdos708W1.Replay
