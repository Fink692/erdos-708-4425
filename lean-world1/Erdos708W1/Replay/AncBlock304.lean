import Erdos708W1.Replay.AncBlock295

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt4865 : window anchorJobs fastJobOK 4865 8 := by
  unfold window
  decide +kernel

private theorem AncAt4873 : window anchorJobs fastJobOK 4873 8 := by
  unfold window
  decide +kernel

theorem AncSlice304 : window anchorJobs anchorJobOK 4865 16 := by
  rw [anchorJob_eq]
  exact join AncAt4865 AncAt4873

end Erdos708W1.Replay
