import Erdos708W1.Replay.OrdBlock068

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem OrdAt1420 : window ordinaryJobs tableJobOK 1420 5 := by
  unfold window
  decide +kernel

private theorem OrdAt1425 : window ordinaryJobs tableJobOK 1425 5 := by
  unfold window
  decide +kernel

private theorem OrdAt1430 : window ordinaryJobs tableJobOK 1430 5 := by
  unfold window
  decide +kernel

private theorem OrdAt1435 : window ordinaryJobs tableJobOK 1435 5 := by
  unfold window
  decide +kernel

theorem OrdSlice070 : window ordinaryJobs tableJobOK 1420 20 :=
  (join (join OrdAt1420 OrdAt1425) (join OrdAt1430 OrdAt1435))

end Erdos708W1.Replay
