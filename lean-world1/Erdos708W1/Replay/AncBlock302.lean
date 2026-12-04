import Erdos708W1.Replay.AncBlock293

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt4833 : window anchorJobs fastJobOK 4833 8 := by
  unfold window
  decide +kernel

private theorem AncAt4841 : window anchorJobs fastJobOK 4841 8 := by
  unfold window
  decide +kernel

theorem AncSlice302 : window anchorJobs anchorJobOK 4833 16 := by
  rw [anchorJob_eq]
  exact join AncAt4833 AncAt4841

end Erdos708W1.Replay
