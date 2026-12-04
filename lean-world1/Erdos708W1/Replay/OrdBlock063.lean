import Erdos708W1.Replay.OrdBlock061

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem OrdAt1280 : window ordinaryJobs tableJobOK 1280 5 := by
  unfold window
  decide +kernel

private theorem OrdAt1285 : window ordinaryJobs tableJobOK 1285 5 := by
  unfold window
  decide +kernel

private theorem OrdAt1290 : window ordinaryJobs tableJobOK 1290 5 := by
  unfold window
  decide +kernel

private theorem OrdAt1295 : window ordinaryJobs tableJobOK 1295 5 := by
  unfold window
  decide +kernel

theorem OrdSlice063 : window ordinaryJobs tableJobOK 1280 20 :=
  (join (join OrdAt1280 OrdAt1285) (join OrdAt1290 OrdAt1295))

end Erdos708W1.Replay
