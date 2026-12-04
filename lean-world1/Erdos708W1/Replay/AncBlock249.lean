import Erdos708W1.Replay.AncBlock240

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt3985 : window anchorJobs fastJobOK 3985 8 := by
  unfold window
  decide +kernel

private theorem AncAt3993 : window anchorJobs fastJobOK 3993 8 := by
  unfold window
  decide +kernel

theorem AncSlice249 : window anchorJobs anchorJobOK 3985 16 := by
  rw [anchorJob_eq]
  exact join AncAt3985 AncAt3993

end Erdos708W1.Replay
