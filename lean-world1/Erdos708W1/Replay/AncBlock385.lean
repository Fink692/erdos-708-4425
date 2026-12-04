import Erdos708W1.Replay.AncBlock376

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt6161 : window anchorJobs fastJobOK 6161 8 := by
  unfold window
  decide +kernel

private theorem AncAt6169 : window anchorJobs fastJobOK 6169 8 := by
  unfold window
  decide +kernel

theorem AncSlice385 : window anchorJobs anchorJobOK 6161 16 := by
  rw [anchorJob_eq]
  exact join AncAt6161 AncAt6169

end Erdos708W1.Replay
