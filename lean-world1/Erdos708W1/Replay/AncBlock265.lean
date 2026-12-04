import Erdos708W1.Replay.AncBlock256

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt4241 : window anchorJobs fastJobOK 4241 8 := by
  unfold window
  decide +kernel

private theorem AncAt4249 : window anchorJobs fastJobOK 4249 8 := by
  unfold window
  decide +kernel

theorem AncSlice265 : window anchorJobs anchorJobOK 4241 16 := by
  rw [anchorJob_eq]
  exact join AncAt4241 AncAt4249

end Erdos708W1.Replay
