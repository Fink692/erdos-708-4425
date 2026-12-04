import Erdos708W1.Replay.OrdBlock001

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem OrdAt80 : window ordinaryJobs tableJobOK 80 5 := by
  unfold window
  decide +kernel

private theorem OrdAt85 : window ordinaryJobs tableJobOK 85 5 := by
  unfold window
  decide +kernel

private theorem OrdAt90 : window ordinaryJobs tableJobOK 90 5 := by
  unfold window
  decide +kernel

private theorem OrdAt95 : window ordinaryJobs tableJobOK 95 5 := by
  unfold window
  decide +kernel

theorem OrdSlice003 : window ordinaryJobs tableJobOK 80 20 :=
  (join (join OrdAt80 OrdAt85) (join OrdAt90 OrdAt95))

end Erdos708W1.Replay
