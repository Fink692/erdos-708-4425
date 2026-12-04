import Erdos708W1.Replay.OrdBlock057

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem OrdAt1200 : window ordinaryJobs tableJobOK 1200 5 := by
  unfold window
  decide +kernel

private theorem OrdAt1205 : window ordinaryJobs tableJobOK 1205 5 := by
  unfold window
  decide +kernel

private theorem OrdAt1210 : window ordinaryJobs tableJobOK 1210 5 := by
  unfold window
  decide +kernel

private theorem OrdAt1215 : window ordinaryJobs tableJobOK 1215 5 := by
  unfold window
  decide +kernel

theorem OrdSlice059 : window ordinaryJobs tableJobOK 1200 20 :=
  (join (join OrdAt1200 OrdAt1205) (join OrdAt1210 OrdAt1215))

end Erdos708W1.Replay
