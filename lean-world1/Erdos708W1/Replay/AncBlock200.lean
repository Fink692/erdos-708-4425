import Erdos708W1.Replay.AncBlock191

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt3201 : window anchorJobs fastJobOK 3201 8 := by
  unfold window
  decide +kernel

private theorem AncAt3209 : window anchorJobs fastJobOK 3209 8 := by
  unfold window
  decide +kernel

theorem AncSlice200 : window anchorJobs anchorJobOK 3201 16 := by
  rw [anchorJob_eq]
  exact join AncAt3201 AncAt3209

end Erdos708W1.Replay
