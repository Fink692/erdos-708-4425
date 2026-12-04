import Erdos708W1.Replay.OrdBlock066

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem OrdAt1380 : window ordinaryJobs tableJobOK 1380 5 := by
  unfold window
  decide +kernel

private theorem OrdAt1385 : window ordinaryJobs tableJobOK 1385 5 := by
  unfold window
  decide +kernel

private theorem OrdAt1390 : window ordinaryJobs tableJobOK 1390 5 := by
  unfold window
  decide +kernel

private theorem OrdAt1395 : window ordinaryJobs tableJobOK 1395 5 := by
  unfold window
  decide +kernel

theorem OrdSlice068 : window ordinaryJobs tableJobOK 1380 20 :=
  (join (join OrdAt1380 OrdAt1385) (join OrdAt1390 OrdAt1395))

end Erdos708W1.Replay
