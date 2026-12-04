import Erdos708W1.Replay.OrdBlock063

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem OrdAt1320 : window ordinaryJobs tableJobOK 1320 5 := by
  unfold window
  decide +kernel

private theorem OrdAt1325 : window ordinaryJobs tableJobOK 1325 5 := by
  unfold window
  decide +kernel

private theorem OrdAt1330 : window ordinaryJobs tableJobOK 1330 5 := by
  unfold window
  decide +kernel

private theorem OrdAt1335 : window ordinaryJobs tableJobOK 1335 5 := by
  unfold window
  decide +kernel

theorem OrdSlice065 : window ordinaryJobs tableJobOK 1320 20 :=
  (join (join OrdAt1320 OrdAt1325) (join OrdAt1330 OrdAt1335))

end Erdos708W1.Replay
