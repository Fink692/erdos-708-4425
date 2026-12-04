import Erdos708W1.Replay.AncBlock280

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt4625 : window anchorJobs fastJobOK 4625 8 := by
  unfold window
  decide +kernel

private theorem AncAt4633 : window anchorJobs fastJobOK 4633 8 := by
  unfold window
  decide +kernel

theorem AncSlice289 : window anchorJobs anchorJobOK 4625 16 := by
  rw [anchorJob_eq]
  exact join AncAt4625 AncAt4633

end Erdos708W1.Replay
