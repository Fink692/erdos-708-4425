import Erdos708W1.Replay.AncBlock006

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt177 : window anchorJobs fastJobOK 177 8 := by
  unfold window
  decide +kernel

private theorem AncAt185 : window anchorJobs fastJobOK 185 8 := by
  unfold window
  decide +kernel

theorem AncSlice011 : window anchorJobs anchorJobOK 177 16 := by
  rw [anchorJob_eq]
  exact join AncAt177 AncAt185

end Erdos708W1.Replay
