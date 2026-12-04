import Erdos708W1.Replay.OrdBlock071

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem OrdAt1480 : window ordinaryJobs tableJobOK 1480 5 := by
  unfold window
  decide +kernel

private theorem OrdAt1485 : window ordinaryJobs tableJobOK 1485 5 := by
  unfold window
  decide +kernel

private theorem OrdAt1490 : window ordinaryJobs tableJobOK 1490 5 := by
  unfold window
  decide +kernel

private theorem OrdAt1495 : window ordinaryJobs tableJobOK 1495 5 := by
  unfold window
  decide +kernel

theorem OrdSlice073 : window ordinaryJobs tableJobOK 1480 20 :=
  (join (join OrdAt1480 OrdAt1485) (join OrdAt1490 OrdAt1495))

end Erdos708W1.Replay
