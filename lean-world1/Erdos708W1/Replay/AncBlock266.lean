import Erdos708W1.Replay.AncBlock257

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt4257 : window anchorJobs fastJobOK 4257 8 := by
  unfold window
  decide +kernel

private theorem AncAt4265 : window anchorJobs fastJobOK 4265 8 := by
  unfold window
  decide +kernel

theorem AncSlice266 : window anchorJobs anchorJobOK 4257 16 := by
  rw [anchorJob_eq]
  exact join AncAt4257 AncAt4265

end Erdos708W1.Replay
