import Erdos708W1.Replay.OrdBlock065

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem OrdAt1360 : window ordinaryJobs tableJobOK 1360 5 := by
  unfold window
  decide +kernel

private theorem OrdAt1365 : window ordinaryJobs tableJobOK 1365 5 := by
  unfold window
  decide +kernel

private theorem OrdAt1370 : window ordinaryJobs tableJobOK 1370 5 := by
  unfold window
  decide +kernel

private theorem OrdAt1375 : window ordinaryJobs tableJobOK 1375 5 := by
  unfold window
  decide +kernel

theorem OrdSlice067 : window ordinaryJobs tableJobOK 1360 20 :=
  (join (join OrdAt1360 OrdAt1365) (join OrdAt1370 OrdAt1375))

end Erdos708W1.Replay
