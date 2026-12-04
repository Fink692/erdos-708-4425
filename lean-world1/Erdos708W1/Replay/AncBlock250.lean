import Erdos708W1.Replay.AncBlock241

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt4001 : window anchorJobs fastJobOK 4001 8 := by
  unfold window
  decide +kernel

private theorem AncAt4009 : window anchorJobs fastJobOK 4009 8 := by
  unfold window
  decide +kernel

theorem AncSlice250 : window anchorJobs anchorJobOK 4001 16 := by
  rw [anchorJob_eq]
  exact join AncAt4001 AncAt4009

end Erdos708W1.Replay
