import Erdos708W1.Replay.AncBlock285

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt4705 : window anchorJobs fastJobOK 4705 8 := by
  unfold window
  decide +kernel

private theorem AncAt4713 : window anchorJobs fastJobOK 4713 8 := by
  unfold window
  decide +kernel

theorem AncSlice294 : window anchorJobs anchorJobOK 4705 16 := by
  rw [anchorJob_eq]
  exact join AncAt4705 AncAt4713

end Erdos708W1.Replay
