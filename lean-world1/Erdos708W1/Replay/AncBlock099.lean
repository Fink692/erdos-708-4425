import Erdos708W1.Replay.AncBlock090

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt1585 : window anchorJobs fastJobOK 1585 8 := by
  unfold window
  decide +kernel

private theorem AncAt1593 : window anchorJobs fastJobOK 1593 8 := by
  unfold window
  decide +kernel

theorem AncSlice099 : window anchorJobs anchorJobOK 1585 16 := by
  rw [anchorJob_eq]
  exact join AncAt1585 AncAt1593

end Erdos708W1.Replay
