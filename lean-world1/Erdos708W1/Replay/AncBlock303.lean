import Erdos708W1.Replay.AncBlock294

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt4849 : window anchorJobs fastJobOK 4849 8 := by
  unfold window
  decide +kernel

private theorem AncAt4857 : window anchorJobs fastJobOK 4857 8 := by
  unfold window
  decide +kernel

theorem AncSlice303 : window anchorJobs anchorJobOK 4849 16 := by
  rw [anchorJob_eq]
  exact join AncAt4849 AncAt4857

end Erdos708W1.Replay
