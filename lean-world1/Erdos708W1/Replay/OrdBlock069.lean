import Erdos708W1.Replay.OrdBlock067

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem OrdAt1400 : window ordinaryJobs tableJobOK 1400 5 := by
  unfold window
  decide +kernel

private theorem OrdAt1405 : window ordinaryJobs tableJobOK 1405 5 := by
  unfold window
  decide +kernel

private theorem OrdAt1410 : window ordinaryJobs tableJobOK 1410 5 := by
  unfold window
  decide +kernel

private theorem OrdAt1415 : window ordinaryJobs tableJobOK 1415 5 := by
  unfold window
  decide +kernel

theorem OrdSlice069 : window ordinaryJobs tableJobOK 1400 20 :=
  (join (join OrdAt1400 OrdAt1405) (join OrdAt1410 OrdAt1415))

end Erdos708W1.Replay
