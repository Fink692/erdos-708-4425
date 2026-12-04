import Erdos708W1.Replay.OrdBlock039

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem OrdAt840 : window ordinaryJobs tableJobOK 840 5 := by
  unfold window
  decide +kernel

private theorem OrdAt845 : window ordinaryJobs tableJobOK 845 5 := by
  unfold window
  decide +kernel

private theorem OrdAt850 : window ordinaryJobs tableJobOK 850 5 := by
  unfold window
  decide +kernel

private theorem OrdAt855 : window ordinaryJobs tableJobOK 855 5 := by
  unfold window
  decide +kernel

theorem OrdSlice041 : window ordinaryJobs tableJobOK 840 20 :=
  (join (join OrdAt840 OrdAt845) (join OrdAt850 OrdAt855))

end Erdos708W1.Replay
