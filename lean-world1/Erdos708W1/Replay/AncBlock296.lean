import Erdos708W1.Replay.AncBlock287

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt4737 : window anchorJobs fastJobOK 4737 8 := by
  unfold window
  decide +kernel

private theorem AncAt4745 : window anchorJobs fastJobOK 4745 8 := by
  unfold window
  decide +kernel

theorem AncSlice296 : window anchorJobs anchorJobOK 4737 16 := by
  rw [anchorJob_eq]
  exact join AncAt4737 AncAt4745

end Erdos708W1.Replay
