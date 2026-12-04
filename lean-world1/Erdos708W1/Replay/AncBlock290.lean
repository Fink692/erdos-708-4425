import Erdos708W1.Replay.AncBlock281

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt4641 : window anchorJobs fastJobOK 4641 8 := by
  unfold window
  decide +kernel

private theorem AncAt4649 : window anchorJobs fastJobOK 4649 8 := by
  unfold window
  decide +kernel

theorem AncSlice290 : window anchorJobs anchorJobOK 4641 16 := by
  rw [anchorJob_eq]
  exact join AncAt4641 AncAt4649

end Erdos708W1.Replay
