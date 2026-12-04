import Erdos708W1.Replay.AncBlock034

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt625 : window anchorJobs fastJobOK 625 8 := by
  unfold window
  decide +kernel

private theorem AncAt633 : window anchorJobs fastJobOK 633 8 := by
  unfold window
  decide +kernel

theorem AncSlice039 : window anchorJobs anchorJobOK 625 16 := by
  rw [anchorJob_eq]
  exact join AncAt625 AncAt633

end Erdos708W1.Replay
