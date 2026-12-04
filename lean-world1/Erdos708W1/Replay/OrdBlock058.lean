import Erdos708W1.Replay.OrdBlock056

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem OrdAt1180 : window ordinaryJobs tableJobOK 1180 5 := by
  unfold window
  decide +kernel

private theorem OrdAt1185 : window ordinaryJobs tableJobOK 1185 5 := by
  unfold window
  decide +kernel

private theorem OrdAt1190 : window ordinaryJobs tableJobOK 1190 5 := by
  unfold window
  decide +kernel

private theorem OrdAt1195 : window ordinaryJobs tableJobOK 1195 5 := by
  unfold window
  decide +kernel

theorem OrdSlice058 : window ordinaryJobs tableJobOK 1180 20 :=
  (join (join OrdAt1180 OrdAt1185) (join OrdAt1190 OrdAt1195))

end Erdos708W1.Replay
