import Erdos708W1.Replay.AncBlock017

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt353 : window anchorJobs fastJobOK 353 8 := by
  unfold window
  decide +kernel

private theorem AncAt361 : window anchorJobs fastJobOK 361 8 := by
  unfold window
  decide +kernel

theorem AncSlice022 : window anchorJobs anchorJobOK 353 16 := by
  rw [anchorJob_eq]
  exact join AncAt353 AncAt361

end Erdos708W1.Replay
