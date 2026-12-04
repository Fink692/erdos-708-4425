import Erdos708W1.Replay.OrdBlock008

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem OrdAt220 : window ordinaryJobs tableJobOK 220 5 := by
  unfold window
  decide +kernel

private theorem OrdAt225 : window ordinaryJobs tableJobOK 225 5 := by
  unfold window
  decide +kernel

private theorem OrdAt230 : window ordinaryJobs tableJobOK 230 5 := by
  unfold window
  decide +kernel

private theorem OrdAt235 : window ordinaryJobs tableJobOK 235 5 := by
  unfold window
  decide +kernel

theorem OrdSlice010 : window ordinaryJobs tableJobOK 220 20 :=
  (join (join OrdAt220 OrdAt225) (join OrdAt230 OrdAt235))

end Erdos708W1.Replay
