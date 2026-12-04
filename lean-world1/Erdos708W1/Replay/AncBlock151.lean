import Erdos708W1.Replay.AncBlock142

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt2417 : window anchorJobs fastJobOK 2417 8 := by
  unfold window
  decide +kernel

private theorem AncAt2425 : window anchorJobs fastJobOK 2425 8 := by
  unfold window
  decide +kernel

theorem AncSlice151 : window anchorJobs anchorJobOK 2417 16 := by
  rw [anchorJob_eq]
  exact join AncAt2417 AncAt2425

end Erdos708W1.Replay
