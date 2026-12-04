import Erdos708W1.Replay.AncBlock263

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt4353 : window anchorJobs fastJobOK 4353 8 := by
  unfold window
  decide +kernel

private theorem AncAt4361 : window anchorJobs fastJobOK 4361 8 := by
  unfold window
  decide +kernel

theorem AncSlice272 : window anchorJobs anchorJobOK 4353 16 := by
  rw [anchorJob_eq]
  exact join AncAt4353 AncAt4361

end Erdos708W1.Replay
