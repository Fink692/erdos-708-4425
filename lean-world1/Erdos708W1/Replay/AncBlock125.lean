import Erdos708W1.Replay.AncBlock116

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt2001 : window anchorJobs fastJobOK 2001 8 := by
  unfold window
  decide +kernel

private theorem AncAt2009 : window anchorJobs fastJobOK 2009 8 := by
  unfold window
  decide +kernel

theorem AncSlice125 : window anchorJobs anchorJobOK 2001 16 := by
  rw [anchorJob_eq]
  exact join AncAt2001 AncAt2009

end Erdos708W1.Replay
