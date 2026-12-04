import Erdos708W1.Replay.OrdBlock012

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem OrdAt300 : window ordinaryJobs tableJobOK 300 5 := by
  unfold window
  decide +kernel

private theorem OrdAt305 : window ordinaryJobs tableJobOK 305 5 := by
  unfold window
  decide +kernel

private theorem OrdAt310 : window ordinaryJobs tableJobOK 310 5 := by
  unfold window
  decide +kernel

private theorem OrdAt315 : window ordinaryJobs tableJobOK 315 5 := by
  unfold window
  decide +kernel

theorem OrdSlice014 : window ordinaryJobs tableJobOK 300 20 :=
  (join (join OrdAt300 OrdAt305) (join OrdAt310 OrdAt315))

end Erdos708W1.Replay
