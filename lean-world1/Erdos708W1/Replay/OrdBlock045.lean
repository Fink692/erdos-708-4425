import Erdos708W1.Replay.OrdBlock043

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem OrdAt920 : window ordinaryJobs tableJobOK 920 5 := by
  unfold window
  decide +kernel

private theorem OrdAt925 : window ordinaryJobs tableJobOK 925 5 := by
  unfold window
  decide +kernel

private theorem OrdAt930 : window ordinaryJobs tableJobOK 930 5 := by
  unfold window
  decide +kernel

private theorem OrdAt935 : window ordinaryJobs tableJobOK 935 5 := by
  unfold window
  decide +kernel

theorem OrdSlice045 : window ordinaryJobs tableJobOK 920 20 :=
  (join (join OrdAt920 OrdAt925) (join OrdAt930 OrdAt935))

end Erdos708W1.Replay
