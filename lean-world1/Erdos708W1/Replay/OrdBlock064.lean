import Erdos708W1.Replay.OrdBlock062

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem OrdAt1300 : window ordinaryJobs tableJobOK 1300 5 := by
  unfold window
  decide +kernel

private theorem OrdAt1305 : window ordinaryJobs tableJobOK 1305 5 := by
  unfold window
  decide +kernel

private theorem OrdAt1310 : window ordinaryJobs tableJobOK 1310 5 := by
  unfold window
  decide +kernel

private theorem OrdAt1315 : window ordinaryJobs tableJobOK 1315 5 := by
  unfold window
  decide +kernel

theorem OrdSlice064 : window ordinaryJobs tableJobOK 1300 20 :=
  (join (join OrdAt1300 OrdAt1305) (join OrdAt1310 OrdAt1315))

end Erdos708W1.Replay
