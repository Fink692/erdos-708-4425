import Erdos708W1.Replay.AncBlock024

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt465 : window anchorJobs fastJobOK 465 8 := by
  unfold window
  decide +kernel

private theorem AncAt473 : window anchorJobs fastJobOK 473 8 := by
  unfold window
  decide +kernel

theorem AncSlice029 : window anchorJobs anchorJobOK 465 16 := by
  rw [anchorJob_eq]
  exact join AncAt465 AncAt473

end Erdos708W1.Replay
