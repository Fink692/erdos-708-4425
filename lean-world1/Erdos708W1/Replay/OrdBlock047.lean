import Erdos708W1.Replay.OrdBlock045

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem OrdAt960 : window ordinaryJobs tableJobOK 960 5 := by
  unfold window
  decide +kernel

private theorem OrdAt965 : window ordinaryJobs tableJobOK 965 5 := by
  unfold window
  decide +kernel

private theorem OrdAt970 : window ordinaryJobs tableJobOK 970 5 := by
  unfold window
  decide +kernel

private theorem OrdAt975 : window ordinaryJobs tableJobOK 975 5 := by
  unfold window
  decide +kernel

theorem OrdSlice047 : window ordinaryJobs tableJobOK 960 20 :=
  (join (join OrdAt960 OrdAt965) (join OrdAt970 OrdAt975))

end Erdos708W1.Replay
