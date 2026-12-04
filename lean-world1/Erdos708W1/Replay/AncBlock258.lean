import Erdos708W1.Replay.AncBlock249

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt4129 : window anchorJobs fastJobOK 4129 8 := by
  unfold window
  decide +kernel

private theorem AncAt4137 : window anchorJobs fastJobOK 4137 8 := by
  unfold window
  decide +kernel

theorem AncSlice258 : window anchorJobs anchorJobOK 4129 16 := by
  rw [anchorJob_eq]
  exact join AncAt4129 AncAt4137

end Erdos708W1.Replay
