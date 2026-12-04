import Erdos708W1.Replay.AncBlock350

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt5745 : window anchorJobs fastJobOK 5745 8 := by
  unfold window
  decide +kernel

private theorem AncAt5753 : window anchorJobs fastJobOK 5753 8 := by
  unfold window
  decide +kernel

theorem AncSlice359 : window anchorJobs anchorJobOK 5745 16 := by
  rw [anchorJob_eq]
  exact join AncAt5745 AncAt5753

end Erdos708W1.Replay
