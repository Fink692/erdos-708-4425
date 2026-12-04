import Erdos708W1.Replay.OrdBlock075

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem OrdAt1560 : window ordinaryJobs tableJobOK 1560 5 := by
  unfold window
  decide +kernel

private theorem OrdAt1565 : window ordinaryJobs tableJobOK 1565 5 := by
  unfold window
  decide +kernel

private theorem OrdAt1570 : window ordinaryJobs tableJobOK 1570 5 := by
  unfold window
  decide +kernel

private theorem OrdAt1575 : window ordinaryJobs tableJobOK 1575 5 := by
  unfold window
  decide +kernel

theorem OrdSlice077 : window ordinaryJobs tableJobOK 1560 20 :=
  (join (join OrdAt1560 OrdAt1565) (join OrdAt1570 OrdAt1575))

end Erdos708W1.Replay
