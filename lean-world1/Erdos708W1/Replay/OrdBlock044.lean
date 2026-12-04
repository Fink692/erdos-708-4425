import Erdos708W1.Replay.OrdBlock042

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem OrdAt900 : window ordinaryJobs tableJobOK 900 5 := by
  unfold window
  decide +kernel

private theorem OrdAt905 : window ordinaryJobs tableJobOK 905 5 := by
  unfold window
  decide +kernel

private theorem OrdAt910 : window ordinaryJobs tableJobOK 910 5 := by
  unfold window
  decide +kernel

private theorem OrdAt915 : window ordinaryJobs tableJobOK 915 5 := by
  unfold window
  decide +kernel

theorem OrdSlice044 : window ordinaryJobs tableJobOK 900 20 :=
  (join (join OrdAt900 OrdAt905) (join OrdAt910 OrdAt915))

end Erdos708W1.Replay
