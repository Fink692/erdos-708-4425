import Erdos708W1.Replay.AncBlock007

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt193 : window anchorJobs fastJobOK 193 8 := by
  unfold window
  decide +kernel

private theorem AncAt201 : window anchorJobs fastJobOK 201 8 := by
  unfold window
  decide +kernel

theorem AncSlice012 : window anchorJobs anchorJobOK 193 16 := by
  rw [anchorJob_eq]
  exact join AncAt193 AncAt201

end Erdos708W1.Replay
