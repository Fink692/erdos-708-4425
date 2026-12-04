import Erdos708W1.Replay.OrdBlock079

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem OrdAt1640 : window ordinaryJobs tableJobOK 1640 5 := by
  unfold window
  decide +kernel

private theorem OrdAt1645 : window ordinaryJobs tableJobOK 1645 5 := by
  unfold window
  decide +kernel

private theorem OrdAt1650 : window ordinaryJobs tableJobOK 1650 5 := by
  unfold window
  decide +kernel

private theorem OrdAt1655 : window ordinaryJobs tableJobOK 1655 5 := by
  unfold window
  decide +kernel

theorem OrdSlice081 : window ordinaryJobs tableJobOK 1640 20 :=
  (join (join OrdAt1640 OrdAt1645) (join OrdAt1650 OrdAt1655))

end Erdos708W1.Replay
