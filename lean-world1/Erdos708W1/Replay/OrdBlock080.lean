import Erdos708W1.Replay.OrdBlock078

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem OrdAt1620 : window ordinaryJobs tableJobOK 1620 5 := by
  unfold window
  decide +kernel

private theorem OrdAt1625 : window ordinaryJobs tableJobOK 1625 5 := by
  unfold window
  decide +kernel

private theorem OrdAt1630 : window ordinaryJobs tableJobOK 1630 5 := by
  unfold window
  decide +kernel

private theorem OrdAt1635 : window ordinaryJobs tableJobOK 1635 5 := by
  unfold window
  decide +kernel

theorem OrdSlice080 : window ordinaryJobs tableJobOK 1620 20 :=
  (join (join OrdAt1620 OrdAt1625) (join OrdAt1630 OrdAt1635))

end Erdos708W1.Replay
