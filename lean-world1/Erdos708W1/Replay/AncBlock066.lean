import Erdos708W1.Replay.AncBlock061

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt1057 : window anchorJobs fastJobOK 1057 8 := by
  unfold window
  decide +kernel

private theorem AncAt1065 : window anchorJobs fastJobOK 1065 8 := by
  unfold window
  decide +kernel

theorem AncSlice066 : window anchorJobs anchorJobOK 1057 16 := by
  rw [anchorJob_eq]
  exact join AncAt1057 AncAt1065

end Erdos708W1.Replay
