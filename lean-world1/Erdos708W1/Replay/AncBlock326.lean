import Erdos708W1.Replay.AncBlock317

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt5217 : window anchorJobs fastJobOK 5217 8 := by
  unfold window
  decide +kernel

private theorem AncAt5225 : window anchorJobs fastJobOK 5225 8 := by
  unfold window
  decide +kernel

theorem AncSlice326 : window anchorJobs anchorJobOK 5217 16 := by
  rw [anchorJob_eq]
  exact join AncAt5217 AncAt5225

end Erdos708W1.Replay
