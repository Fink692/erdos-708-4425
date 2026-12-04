import Erdos708W1.Replay.AncBlock248

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt4113 : window anchorJobs fastJobOK 4113 8 := by
  unfold window
  decide +kernel

private theorem AncAt4121 : window anchorJobs fastJobOK 4121 8 := by
  unfold window
  decide +kernel

theorem AncSlice257 : window anchorJobs anchorJobOK 4113 16 := by
  rw [anchorJob_eq]
  exact join AncAt4113 AncAt4121

end Erdos708W1.Replay
