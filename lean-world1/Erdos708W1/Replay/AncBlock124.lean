import Erdos708W1.Replay.AncBlock115

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt1985 : window anchorJobs fastJobOK 1985 8 := by
  unfold window
  decide +kernel

private theorem AncAt1993 : window anchorJobs fastJobOK 1993 8 := by
  unfold window
  decide +kernel

theorem AncSlice124 : window anchorJobs anchorJobOK 1985 16 := by
  rw [anchorJob_eq]
  exact join AncAt1985 AncAt1993

end Erdos708W1.Replay
