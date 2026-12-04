import Erdos708W1.Replay.OrdBlock076

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem OrdAt1580 : window ordinaryJobs tableJobOK 1580 5 := by
  unfold window
  decide +kernel

private theorem OrdAt1585 : window ordinaryJobs tableJobOK 1585 5 := by
  unfold window
  decide +kernel

private theorem OrdAt1590 : window ordinaryJobs tableJobOK 1590 5 := by
  unfold window
  decide +kernel

private theorem OrdAt1595 : window ordinaryJobs tableJobOK 1595 5 := by
  unfold window
  decide +kernel

theorem OrdSlice078 : window ordinaryJobs tableJobOK 1580 20 :=
  (join (join OrdAt1580 OrdAt1585) (join OrdAt1590 OrdAt1595))

end Erdos708W1.Replay
