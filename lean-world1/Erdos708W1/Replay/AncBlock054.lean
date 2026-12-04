import Erdos708W1.Replay.AncBlock049

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt865 : window anchorJobs fastJobOK 865 8 := by
  unfold window
  decide +kernel

private theorem AncAt873 : window anchorJobs fastJobOK 873 8 := by
  unfold window
  decide +kernel

theorem AncSlice054 : window anchorJobs anchorJobOK 865 16 := by
  rw [anchorJob_eq]
  exact join AncAt865 AncAt873

end Erdos708W1.Replay
