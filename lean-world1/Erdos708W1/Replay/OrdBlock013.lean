import Erdos708W1.Replay.OrdBlock011

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem OrdAt280 : window ordinaryJobs tableJobOK 280 5 := by
  unfold window
  decide +kernel

private theorem OrdAt285 : window ordinaryJobs tableJobOK 285 5 := by
  unfold window
  decide +kernel

private theorem OrdAt290 : window ordinaryJobs tableJobOK 290 5 := by
  unfold window
  decide +kernel

private theorem OrdAt295 : window ordinaryJobs tableJobOK 295 5 := by
  unfold window
  decide +kernel

theorem OrdSlice013 : window ordinaryJobs tableJobOK 280 20 :=
  (join (join OrdAt280 OrdAt285) (join OrdAt290 OrdAt295))

end Erdos708W1.Replay
