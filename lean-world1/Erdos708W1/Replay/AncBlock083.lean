import Erdos708W1.Replay.AncBlock074

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt1329 : window anchorJobs fastJobOK 1329 8 := by
  unfold window
  decide +kernel

private theorem AncAt1337 : window anchorJobs fastJobOK 1337 8 := by
  unfold window
  decide +kernel

theorem AncSlice083 : window anchorJobs anchorJobOK 1329 16 := by
  rw [anchorJob_eq]
  exact join AncAt1329 AncAt1337

end Erdos708W1.Replay
