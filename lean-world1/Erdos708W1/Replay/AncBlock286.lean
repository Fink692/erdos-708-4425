import Erdos708W1.Replay.AncBlock277

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt4577 : window anchorJobs fastJobOK 4577 8 := by
  unfold window
  decide +kernel

private theorem AncAt4585 : window anchorJobs fastJobOK 4585 8 := by
  unfold window
  decide +kernel

theorem AncSlice286 : window anchorJobs anchorJobOK 4577 16 := by
  rw [anchorJob_eq]
  exact join AncAt4577 AncAt4585

end Erdos708W1.Replay
