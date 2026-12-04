import Erdos708W1.Replay.OrdBlock004

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem OrdAt140 : window ordinaryJobs tableJobOK 140 5 := by
  unfold window
  decide +kernel

private theorem OrdAt145 : window ordinaryJobs tableJobOK 145 5 := by
  unfold window
  decide +kernel

private theorem OrdAt150 : window ordinaryJobs tableJobOK 150 5 := by
  unfold window
  decide +kernel

private theorem OrdAt155 : window ordinaryJobs tableJobOK 155 5 := by
  unfold window
  decide +kernel

theorem OrdSlice006 : window ordinaryJobs tableJobOK 140 20 :=
  (join (join OrdAt140 OrdAt145) (join OrdAt150 OrdAt155))

end Erdos708W1.Replay
