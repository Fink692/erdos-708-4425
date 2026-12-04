import Erdos708W1.Replay.Ranges

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem OrdSeed : window ordinaryJobs tableJobOK 0 20 := by
  have h := ordinary_first_twenty
  rw [ordinaryJob_eq] at h
  exact h

end Erdos708W1.Replay
