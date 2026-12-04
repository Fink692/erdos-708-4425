import Erdos708W1.Replay.AncBlock296

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt4881 : window anchorJobs fastJobOK 4881 8 := by
  unfold window
  decide +kernel

private theorem AncAt4889 : window anchorJobs fastJobOK 4889 8 := by
  unfold window
  decide +kernel

theorem AncSlice305 : window anchorJobs anchorJobOK 4881 16 := by
  rw [anchorJob_eq]
  exact join AncAt4881 AncAt4889

end Erdos708W1.Replay
