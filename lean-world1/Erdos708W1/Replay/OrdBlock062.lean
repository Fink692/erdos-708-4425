import Erdos708W1.Replay.OrdBlock060

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem OrdAt1260 : window ordinaryJobs tableJobOK 1260 5 := by
  unfold window
  decide +kernel

private theorem OrdAt1265 : window ordinaryJobs tableJobOK 1265 5 := by
  unfold window
  decide +kernel

private theorem OrdAt1270 : window ordinaryJobs tableJobOK 1270 5 := by
  unfold window
  decide +kernel

private theorem OrdAt1275 : window ordinaryJobs tableJobOK 1275 5 := by
  unfold window
  decide +kernel

theorem OrdSlice062 : window ordinaryJobs tableJobOK 1260 20 :=
  (join (join OrdAt1260 OrdAt1265) (join OrdAt1270 OrdAt1275))

end Erdos708W1.Replay
