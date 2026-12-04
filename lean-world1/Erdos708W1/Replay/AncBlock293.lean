import Erdos708W1.Replay.AncBlock284

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt4689 : window anchorJobs fastJobOK 4689 8 := by
  unfold window
  decide +kernel

private theorem AncAt4697 : window anchorJobs fastJobOK 4697 8 := by
  unfold window
  decide +kernel

theorem AncSlice293 : window anchorJobs anchorJobOK 4689 16 := by
  rw [anchorJob_eq]
  exact join AncAt4689 AncAt4697

end Erdos708W1.Replay
