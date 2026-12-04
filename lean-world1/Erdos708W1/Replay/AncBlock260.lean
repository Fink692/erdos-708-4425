import Erdos708W1.Replay.AncBlock251

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt4161 : window anchorJobs fastJobOK 4161 8 := by
  unfold window
  decide +kernel

private theorem AncAt4169 : window anchorJobs fastJobOK 4169 8 := by
  unfold window
  decide +kernel

theorem AncSlice260 : window anchorJobs anchorJobOK 4161 16 := by
  rw [anchorJob_eq]
  exact join AncAt4161 AncAt4169

end Erdos708W1.Replay
