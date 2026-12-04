import Erdos708W1.Replay.OrdBlock080

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem OrdAt1660 : window ordinaryJobs tableJobOK 1660 3 := by
  unfold window
  decide +kernel

theorem OrdSlice082 : window ordinaryJobs tableJobOK 1660 3 :=
  OrdAt1660

end Erdos708W1.Replay
