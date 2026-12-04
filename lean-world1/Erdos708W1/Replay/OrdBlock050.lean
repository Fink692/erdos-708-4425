import Erdos708W1.Replay.OrdBlock048

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem OrdAt1020 : window ordinaryJobs tableJobOK 1020 5 := by
  unfold window
  decide +kernel

private theorem OrdAt1025 : window ordinaryJobs tableJobOK 1025 5 := by
  unfold window
  decide +kernel

private theorem OrdAt1030 : window ordinaryJobs tableJobOK 1030 5 := by
  unfold window
  decide +kernel

private theorem OrdAt1035 : window ordinaryJobs tableJobOK 1035 5 := by
  unfold window
  decide +kernel

theorem OrdSlice050 : window ordinaryJobs tableJobOK 1020 20 :=
  (join (join OrdAt1020 OrdAt1025) (join OrdAt1030 OrdAt1035))

end Erdos708W1.Replay
