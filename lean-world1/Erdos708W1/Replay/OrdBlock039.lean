import Erdos708W1.Replay.OrdBlock037

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem OrdAt800 : window ordinaryJobs tableJobOK 800 5 := by
  unfold window
  decide +kernel

private theorem OrdAt805 : window ordinaryJobs tableJobOK 805 5 := by
  unfold window
  decide +kernel

private theorem OrdAt810 : window ordinaryJobs tableJobOK 810 5 := by
  unfold window
  decide +kernel

private theorem OrdAt815 : window ordinaryJobs tableJobOK 815 5 := by
  unfold window
  decide +kernel

theorem OrdSlice039 : window ordinaryJobs tableJobOK 800 20 :=
  (join (join OrdAt800 OrdAt805) (join OrdAt810 OrdAt815))

end Erdos708W1.Replay
