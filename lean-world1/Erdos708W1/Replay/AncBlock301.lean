import Erdos708W1.Replay.AncBlock292

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt4817 : window anchorJobs fastJobOK 4817 8 := by
  unfold window
  decide +kernel

private theorem AncAt4825 : window anchorJobs fastJobOK 4825 8 := by
  unfold window
  decide +kernel

theorem AncSlice301 : window anchorJobs anchorJobOK 4817 16 := by
  rw [anchorJob_eq]
  exact join AncAt4817 AncAt4825

end Erdos708W1.Replay
