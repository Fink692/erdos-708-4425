import Erdos708W1.Replay.AncBlock035

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt641 : window anchorJobs fastJobOK 641 8 := by
  unfold window
  decide +kernel

private theorem AncAt649 : window anchorJobs fastJobOK 649 8 := by
  unfold window
  decide +kernel

theorem AncSlice040 : window anchorJobs anchorJobOK 641 16 := by
  rw [anchorJob_eq]
  exact join AncAt641 AncAt649

end Erdos708W1.Replay
