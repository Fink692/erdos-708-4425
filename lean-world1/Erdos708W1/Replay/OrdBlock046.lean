import Erdos708W1.Replay.OrdBlock044

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem OrdAt940 : window ordinaryJobs tableJobOK 940 5 := by
  unfold window
  decide +kernel

private theorem OrdAt945 : window ordinaryJobs tableJobOK 945 5 := by
  unfold window
  decide +kernel

private theorem OrdAt950 : window ordinaryJobs tableJobOK 950 5 := by
  unfold window
  decide +kernel

private theorem OrdAt955 : window ordinaryJobs tableJobOK 955 5 := by
  unfold window
  decide +kernel

theorem OrdSlice046 : window ordinaryJobs tableJobOK 940 20 :=
  (join (join OrdAt940 OrdAt945) (join OrdAt950 OrdAt955))

end Erdos708W1.Replay
