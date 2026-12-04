import Erdos708W1.Replay.AncBlock365

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt5985 : window anchorJobs fastJobOK 5985 8 := by
  unfold window
  decide +kernel

private theorem AncAt5993 : window anchorJobs fastJobOK 5993 8 := by
  unfold window
  decide +kernel

theorem AncSlice374 : window anchorJobs anchorJobOK 5985 16 := by
  rw [anchorJob_eq]
  exact join AncAt5985 AncAt5993

end Erdos708W1.Replay
