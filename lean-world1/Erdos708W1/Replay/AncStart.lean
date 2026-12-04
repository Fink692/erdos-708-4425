import Erdos708W1.Replay.Ranges
import Erdos708W1.Replay.Anc00

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem AncSeed : window anchorJobs anchorJobOK 0 1 := by
  have h := anchor_first
  exact h

end Erdos708W1.Replay
