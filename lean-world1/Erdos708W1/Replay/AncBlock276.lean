import Erdos708W1.Replay.AncBlock267

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt4417 : window anchorJobs fastJobOK 4417 8 := by
  unfold window
  decide +kernel

private theorem AncAt4425 : window anchorJobs fastJobOK 4425 8 := by
  unfold window
  decide +kernel

theorem AncSlice276 : window anchorJobs anchorJobOK 4417 16 := by
  rw [anchorJob_eq]
  exact join AncAt4417 AncAt4425

end Erdos708W1.Replay
