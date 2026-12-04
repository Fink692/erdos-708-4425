import Erdos708W1.Replay.AncBlock011

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt257 : window anchorJobs fastJobOK 257 8 := by
  unfold window
  decide +kernel

private theorem AncAt265 : window anchorJobs fastJobOK 265 8 := by
  unfold window
  decide +kernel

theorem AncSlice016 : window anchorJobs anchorJobOK 257 16 := by
  rw [anchorJob_eq]
  exact join AncAt257 AncAt265

end Erdos708W1.Replay
