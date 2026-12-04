import Erdos708W1.Replay.OrdBlock028

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem OrdAt620 : window ordinaryJobs tableJobOK 620 5 := by
  unfold window
  decide +kernel

private theorem OrdAt625 : window ordinaryJobs tableJobOK 625 5 := by
  unfold window
  decide +kernel

private theorem OrdAt630 : window ordinaryJobs tableJobOK 630 5 := by
  unfold window
  decide +kernel

private theorem OrdAt635 : window ordinaryJobs tableJobOK 635 5 := by
  unfold window
  decide +kernel

theorem OrdSlice030 : window ordinaryJobs tableJobOK 620 20 :=
  (join (join OrdAt620 OrdAt625) (join OrdAt630 OrdAt635))

end Erdos708W1.Replay
