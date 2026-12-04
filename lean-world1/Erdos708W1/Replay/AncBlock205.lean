import Erdos708W1.Replay.AncBlock196

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt3281 : window anchorJobs fastJobOK 3281 8 := by
  unfold window
  decide +kernel

private theorem AncAt3289 : window anchorJobs fastJobOK 3289 8 := by
  unfold window
  decide +kernel

theorem AncSlice205 : window anchorJobs anchorJobOK 3281 16 := by
  rw [anchorJob_eq]
  exact join AncAt3281 AncAt3289

end Erdos708W1.Replay
