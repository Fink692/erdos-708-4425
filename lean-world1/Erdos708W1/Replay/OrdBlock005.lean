import Erdos708W1.Replay.OrdBlock003

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem OrdAt120 : window ordinaryJobs tableJobOK 120 5 := by
  unfold window
  decide +kernel

private theorem OrdAt125 : window ordinaryJobs tableJobOK 125 5 := by
  unfold window
  decide +kernel

private theorem OrdAt130 : window ordinaryJobs tableJobOK 130 5 := by
  unfold window
  decide +kernel

private theorem OrdAt135 : window ordinaryJobs tableJobOK 135 5 := by
  unfold window
  decide +kernel

theorem OrdSlice005 : window ordinaryJobs tableJobOK 120 20 :=
  (join (join OrdAt120 OrdAt125) (join OrdAt130 OrdAt135))

end Erdos708W1.Replay
