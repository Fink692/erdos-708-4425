import Erdos708W1.Replay.OrdBlock047

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem OrdAt1000 : window ordinaryJobs tableJobOK 1000 5 := by
  unfold window
  decide +kernel

private theorem OrdAt1005 : window ordinaryJobs tableJobOK 1005 5 := by
  unfold window
  decide +kernel

private theorem OrdAt1010 : window ordinaryJobs tableJobOK 1010 5 := by
  unfold window
  decide +kernel

private theorem OrdAt1015 : window ordinaryJobs tableJobOK 1015 5 := by
  unfold window
  decide +kernel

theorem OrdSlice049 : window ordinaryJobs tableJobOK 1000 20 :=
  (join (join OrdAt1000 OrdAt1005) (join OrdAt1010 OrdAt1015))

end Erdos708W1.Replay
