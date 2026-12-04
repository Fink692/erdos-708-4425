import Erdos708W1.Replay.AncBlock316

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt5201 : window anchorJobs fastJobOK 5201 8 := by
  unfold window
  decide +kernel

private theorem AncAt5209 : window anchorJobs fastJobOK 5209 8 := by
  unfold window
  decide +kernel

theorem AncSlice325 : window anchorJobs anchorJobOK 5201 16 := by
  rw [anchorJob_eq]
  exact join AncAt5201 AncAt5209

end Erdos708W1.Replay
