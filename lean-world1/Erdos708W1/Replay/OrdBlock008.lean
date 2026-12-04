import Erdos708W1.Replay.OrdBlock006

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem OrdAt180 : window ordinaryJobs tableJobOK 180 5 := by
  unfold window
  decide +kernel

private theorem OrdAt185 : window ordinaryJobs tableJobOK 185 5 := by
  unfold window
  decide +kernel

private theorem OrdAt190 : window ordinaryJobs tableJobOK 190 5 := by
  unfold window
  decide +kernel

private theorem OrdAt195 : window ordinaryJobs tableJobOK 195 5 := by
  unfold window
  decide +kernel

theorem OrdSlice008 : window ordinaryJobs tableJobOK 180 20 :=
  (join (join OrdAt180 OrdAt185) (join OrdAt190 OrdAt195))

end Erdos708W1.Replay
