import Erdos708W1.Replay.AncBlock300

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt4945 : window anchorJobs fastJobOK 4945 8 := by
  unfold window
  decide +kernel

private theorem AncAt4953 : window anchorJobs fastJobOK 4953 8 := by
  unfold window
  decide +kernel

theorem AncSlice309 : window anchorJobs anchorJobOK 4945 16 := by
  rw [anchorJob_eq]
  exact join AncAt4945 AncAt4953

end Erdos708W1.Replay
