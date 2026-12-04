import Erdos708W1.Replay.OrdBlock054

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem OrdAt1140 : window ordinaryJobs tableJobOK 1140 5 := by
  unfold window
  decide +kernel

private theorem OrdAt1145 : window ordinaryJobs tableJobOK 1145 5 := by
  unfold window
  decide +kernel

private theorem OrdAt1150 : window ordinaryJobs tableJobOK 1150 5 := by
  unfold window
  decide +kernel

private theorem OrdAt1155 : window ordinaryJobs tableJobOK 1155 5 := by
  unfold window
  decide +kernel

theorem OrdSlice056 : window ordinaryJobs tableJobOK 1140 20 :=
  (join (join OrdAt1140 OrdAt1145) (join OrdAt1150 OrdAt1155))

end Erdos708W1.Replay
