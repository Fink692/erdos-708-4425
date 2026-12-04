import Erdos708W1.Replay.AncBlock253

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt4193 : window anchorJobs fastJobOK 4193 8 := by
  unfold window
  decide +kernel

private theorem AncAt4201 : window anchorJobs fastJobOK 4201 8 := by
  unfold window
  decide +kernel

theorem AncSlice262 : window anchorJobs anchorJobOK 4193 16 := by
  rw [anchorJob_eq]
  exact join AncAt4193 AncAt4201

end Erdos708W1.Replay
