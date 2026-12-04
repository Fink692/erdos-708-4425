import Erdos708W1.Replay.AncBlock324

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt5329 : window anchorJobs fastJobOK 5329 8 := by
  unfold window
  decide +kernel

private theorem AncAt5337 : window anchorJobs fastJobOK 5337 8 := by
  unfold window
  decide +kernel

theorem AncSlice333 : window anchorJobs anchorJobOK 5329 16 := by
  rw [anchorJob_eq]
  exact join AncAt5329 AncAt5337

end Erdos708W1.Replay
