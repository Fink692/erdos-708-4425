import Erdos708W1.Replay.OrdBlock070

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem OrdAt1460 : window ordinaryJobs tableJobOK 1460 5 := by
  unfold window
  decide +kernel

private theorem OrdAt1465 : window ordinaryJobs tableJobOK 1465 5 := by
  unfold window
  decide +kernel

private theorem OrdAt1470 : window ordinaryJobs tableJobOK 1470 5 := by
  unfold window
  decide +kernel

private theorem OrdAt1475 : window ordinaryJobs tableJobOK 1475 5 := by
  unfold window
  decide +kernel

theorem OrdSlice072 : window ordinaryJobs tableJobOK 1460 20 :=
  (join (join OrdAt1460 OrdAt1465) (join OrdAt1470 OrdAt1475))

end Erdos708W1.Replay
