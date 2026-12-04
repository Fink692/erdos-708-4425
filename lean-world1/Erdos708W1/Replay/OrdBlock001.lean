import Erdos708W1.Replay.OrdStart

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem OrdAt40 : window ordinaryJobs tableJobOK 40 5 := by
  unfold window
  decide +kernel

private theorem OrdAt45 : window ordinaryJobs tableJobOK 45 5 := by
  unfold window
  decide +kernel

private theorem OrdAt50 : window ordinaryJobs tableJobOK 50 5 := by
  unfold window
  decide +kernel

private theorem OrdAt55 : window ordinaryJobs tableJobOK 55 5 := by
  unfold window
  decide +kernel

theorem OrdSlice001 : window ordinaryJobs tableJobOK 40 20 :=
  (join (join OrdAt40 OrdAt45) (join OrdAt50 OrdAt55))

end Erdos708W1.Replay
