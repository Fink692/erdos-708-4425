import Erdos708W1.Replay.OrdBlock024

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem OrdAt540 : window ordinaryJobs tableJobOK 540 5 := by
  unfold window
  decide +kernel

private theorem OrdAt545 : window ordinaryJobs tableJobOK 545 5 := by
  unfold window
  decide +kernel

private theorem OrdAt550 : window ordinaryJobs tableJobOK 550 5 := by
  unfold window
  decide +kernel

private theorem OrdAt555 : window ordinaryJobs tableJobOK 555 5 := by
  unfold window
  decide +kernel

theorem OrdSlice026 : window ordinaryJobs tableJobOK 540 20 :=
  (join (join OrdAt540 OrdAt545) (join OrdAt550 OrdAt555))

end Erdos708W1.Replay
