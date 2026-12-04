import Erdos708W1.Replay.AncBlock250

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt4145 : window anchorJobs fastJobOK 4145 8 := by
  unfold window
  decide +kernel

private theorem AncAt4153 : window anchorJobs fastJobOK 4153 8 := by
  unfold window
  decide +kernel

theorem AncSlice259 : window anchorJobs anchorJobOK 4145 16 := by
  rw [anchorJob_eq]
  exact join AncAt4145 AncAt4153

end Erdos708W1.Replay
