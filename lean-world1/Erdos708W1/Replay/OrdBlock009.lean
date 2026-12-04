import Erdos708W1.Replay.OrdBlock007

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem OrdAt200 : window ordinaryJobs tableJobOK 200 5 := by
  unfold window
  decide +kernel

private theorem OrdAt205 : window ordinaryJobs tableJobOK 205 5 := by
  unfold window
  decide +kernel

private theorem OrdAt210 : window ordinaryJobs tableJobOK 210 5 := by
  unfold window
  decide +kernel

private theorem OrdAt215 : window ordinaryJobs tableJobOK 215 5 := by
  unfold window
  decide +kernel

theorem OrdSlice009 : window ordinaryJobs tableJobOK 200 20 :=
  (join (join OrdAt200 OrdAt205) (join OrdAt210 OrdAt215))

end Erdos708W1.Replay
