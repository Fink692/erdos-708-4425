import Erdos708W1.Replay.AncBlock361

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt5921 : window anchorJobs fastJobOK 5921 8 := by
  unfold window
  decide +kernel

private theorem AncAt5929 : window anchorJobs fastJobOK 5929 8 := by
  unfold window
  decide +kernel

theorem AncSlice370 : window anchorJobs anchorJobOK 5921 16 := by
  rw [anchorJob_eq]
  exact join AncAt5921 AncAt5929

end Erdos708W1.Replay
