import Erdos708W1.Replay.AncBlock032

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt593 : window anchorJobs fastJobOK 593 8 := by
  unfold window
  decide +kernel

private theorem AncAt601 : window anchorJobs fastJobOK 601 8 := by
  unfold window
  decide +kernel

theorem AncSlice037 : window anchorJobs anchorJobOK 593 16 := by
  rw [anchorJob_eq]
  exact join AncAt593 AncAt601

end Erdos708W1.Replay
