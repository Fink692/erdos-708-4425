import Erdos708W1.Replay.OrdBlock026

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem OrdAt580 : window ordinaryJobs tableJobOK 580 5 := by
  unfold window
  decide +kernel

private theorem OrdAt585 : window ordinaryJobs tableJobOK 585 5 := by
  unfold window
  decide +kernel

private theorem OrdAt590 : window ordinaryJobs tableJobOK 590 5 := by
  unfold window
  decide +kernel

private theorem OrdAt595 : window ordinaryJobs tableJobOK 595 5 := by
  unfold window
  decide +kernel

theorem OrdSlice028 : window ordinaryJobs tableJobOK 580 20 :=
  (join (join OrdAt580 OrdAt585) (join OrdAt590 OrdAt595))

end Erdos708W1.Replay
