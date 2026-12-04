import Erdos708W1.Replay.AncBlock103

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt1793 : window anchorJobs fastJobOK 1793 8 := by
  unfold window
  decide +kernel

private theorem AncAt1801 : window anchorJobs fastJobOK 1801 8 := by
  unfold window
  decide +kernel

theorem AncSlice112 : window anchorJobs anchorJobOK 1793 16 := by
  rw [anchorJob_eq]
  exact join AncAt1793 AncAt1801

end Erdos708W1.Replay
