import Erdos708W1.Replay.AncBlock370

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt6065 : window anchorJobs fastJobOK 6065 8 := by
  unfold window
  decide +kernel

private theorem AncAt6073 : window anchorJobs fastJobOK 6073 8 := by
  unfold window
  decide +kernel

theorem AncSlice379 : window anchorJobs anchorJobOK 6065 16 := by
  rw [anchorJob_eq]
  exact join AncAt6065 AncAt6073

end Erdos708W1.Replay
