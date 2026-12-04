import Erdos708W1.Replay.AncBlock323

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt5313 : window anchorJobs fastJobOK 5313 8 := by
  unfold window
  decide +kernel

private theorem AncAt5321 : window anchorJobs fastJobOK 5321 8 := by
  unfold window
  decide +kernel

theorem AncSlice332 : window anchorJobs anchorJobOK 5313 16 := by
  rw [anchorJob_eq]
  exact join AncAt5313 AncAt5321

end Erdos708W1.Replay
