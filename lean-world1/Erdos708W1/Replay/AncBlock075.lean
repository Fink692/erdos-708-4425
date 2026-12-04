import Erdos708W1.Replay.AncBlock065

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt1201 : window anchorJobs fastJobOK 1201 8 := by
  unfold window
  decide +kernel

private theorem AncAt1209 : window anchorJobs fastJobOK 1209 8 := by
  unfold window
  decide +kernel

theorem AncSlice075 : window anchorJobs anchorJobOK 1201 16 := by
  rw [anchorJob_eq]
  exact join AncAt1201 AncAt1209

end Erdos708W1.Replay
