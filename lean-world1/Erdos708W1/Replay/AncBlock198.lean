import Erdos708W1.Replay.AncBlock189

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt3169 : window anchorJobs fastJobOK 3169 8 := by
  unfold window
  decide +kernel

private theorem AncAt3177 : window anchorJobs fastJobOK 3177 8 := by
  unfold window
  decide +kernel

theorem AncSlice198 : window anchorJobs anchorJobOK 3169 16 := by
  rw [anchorJob_eq]
  exact join AncAt3169 AncAt3177

end Erdos708W1.Replay
