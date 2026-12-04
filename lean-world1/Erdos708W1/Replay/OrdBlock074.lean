import Erdos708W1.Replay.OrdBlock072

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem OrdAt1500 : window ordinaryJobs tableJobOK 1500 5 := by
  unfold window
  decide +kernel

private theorem OrdAt1505 : window ordinaryJobs tableJobOK 1505 5 := by
  unfold window
  decide +kernel

private theorem OrdAt1510 : window ordinaryJobs tableJobOK 1510 5 := by
  unfold window
  decide +kernel

private theorem OrdAt1515 : window ordinaryJobs tableJobOK 1515 5 := by
  unfold window
  decide +kernel

theorem OrdSlice074 : window ordinaryJobs tableJobOK 1500 20 :=
  (join (join OrdAt1500 OrdAt1505) (join OrdAt1510 OrdAt1515))

end Erdos708W1.Replay
