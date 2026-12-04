import Erdos708W1.Replay.AncBlock374

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt6129 : window anchorJobs fastJobOK 6129 8 := by
  unfold window
  decide +kernel

private theorem AncAt6137 : window anchorJobs fastJobOK 6137 8 := by
  unfold window
  decide +kernel

theorem AncSlice383 : window anchorJobs anchorJobOK 6129 16 := by
  rw [anchorJob_eq]
  exact join AncAt6129 AncAt6137

end Erdos708W1.Replay
