import Erdos708W1.Replay.OrdStart

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem OrdAt20 : window ordinaryJobs tableJobOK 20 5 := by
  unfold window
  decide +kernel

private theorem OrdAt25 : window ordinaryJobs tableJobOK 25 5 := by
  unfold window
  decide +kernel

private theorem OrdAt30 : window ordinaryJobs tableJobOK 30 5 := by
  unfold window
  decide +kernel

private theorem OrdAt35 : window ordinaryJobs tableJobOK 35 5 := by
  unfold window
  decide +kernel

theorem OrdSlice000 : window ordinaryJobs tableJobOK 20 20 :=
  (join (join OrdAt20 OrdAt25) (join OrdAt30 OrdAt35))

end Erdos708W1.Replay
