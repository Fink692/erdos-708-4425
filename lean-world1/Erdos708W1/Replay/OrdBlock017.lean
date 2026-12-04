import Erdos708W1.Replay.OrdBlock015

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem OrdAt360 : window ordinaryJobs tableJobOK 360 5 := by
  unfold window
  decide +kernel

private theorem OrdAt365 : window ordinaryJobs tableJobOK 365 5 := by
  unfold window
  decide +kernel

private theorem OrdAt370 : window ordinaryJobs tableJobOK 370 5 := by
  unfold window
  decide +kernel

private theorem OrdAt375 : window ordinaryJobs tableJobOK 375 5 := by
  unfold window
  decide +kernel

theorem OrdSlice017 : window ordinaryJobs tableJobOK 360 20 :=
  (join (join OrdAt360 OrdAt365) (join OrdAt370 OrdAt375))

end Erdos708W1.Replay
