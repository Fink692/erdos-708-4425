import Erdos708W1.Replay.AncBlock222

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt3697 : window anchorJobs fastJobOK 3697 8 := by
  unfold window
  decide +kernel

private theorem AncAt3705 : window anchorJobs fastJobOK 3705 8 := by
  unfold window
  decide +kernel

theorem AncSlice231 : window anchorJobs anchorJobOK 3697 16 := by
  rw [anchorJob_eq]
  exact join AncAt3697 AncAt3705

end Erdos708W1.Replay
