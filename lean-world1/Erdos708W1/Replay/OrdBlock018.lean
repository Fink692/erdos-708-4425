import Erdos708W1.Replay.OrdBlock016

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem OrdAt380 : window ordinaryJobs tableJobOK 380 5 := by
  unfold window
  decide +kernel

private theorem OrdAt385 : window ordinaryJobs tableJobOK 385 5 := by
  unfold window
  decide +kernel

private theorem OrdAt390 : window ordinaryJobs tableJobOK 390 5 := by
  unfold window
  decide +kernel

private theorem OrdAt395 : window ordinaryJobs tableJobOK 395 5 := by
  unfold window
  decide +kernel

theorem OrdSlice018 : window ordinaryJobs tableJobOK 380 20 :=
  (join (join OrdAt380 OrdAt385) (join OrdAt390 OrdAt395))

end Erdos708W1.Replay
