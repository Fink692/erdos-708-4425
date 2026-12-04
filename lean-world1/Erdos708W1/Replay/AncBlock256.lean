import Erdos708W1.Replay.AncBlock247

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt4097 : window anchorJobs fastJobOK 4097 8 := by
  unfold window
  decide +kernel

private theorem AncAt4105 : window anchorJobs fastJobOK 4105 8 := by
  unfold window
  decide +kernel

theorem AncSlice256 : window anchorJobs anchorJobOK 4097 16 := by
  rw [anchorJob_eq]
  exact join AncAt4097 AncAt4105

end Erdos708W1.Replay
