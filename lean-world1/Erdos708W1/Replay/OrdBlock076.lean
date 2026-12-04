import Erdos708W1.Replay.OrdBlock074

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem OrdAt1540 : window ordinaryJobs tableJobOK 1540 5 := by
  unfold window
  decide +kernel

private theorem OrdAt1545 : window ordinaryJobs tableJobOK 1545 5 := by
  unfold window
  decide +kernel

private theorem OrdAt1550 : window ordinaryJobs tableJobOK 1550 5 := by
  unfold window
  decide +kernel

private theorem OrdAt1555 : window ordinaryJobs tableJobOK 1555 5 := by
  unfold window
  decide +kernel

theorem OrdSlice076 : window ordinaryJobs tableJobOK 1540 20 :=
  (join (join OrdAt1540 OrdAt1545) (join OrdAt1550 OrdAt1555))

end Erdos708W1.Replay
