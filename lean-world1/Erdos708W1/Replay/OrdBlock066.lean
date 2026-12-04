import Erdos708W1.Replay.OrdBlock064

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem OrdAt1340 : window ordinaryJobs tableJobOK 1340 5 := by
  unfold window
  decide +kernel

private theorem OrdAt1345 : window ordinaryJobs tableJobOK 1345 5 := by
  unfold window
  decide +kernel

private theorem OrdAt1350 : window ordinaryJobs tableJobOK 1350 5 := by
  unfold window
  decide +kernel

private theorem OrdAt1355 : window ordinaryJobs tableJobOK 1355 5 := by
  unfold window
  decide +kernel

theorem OrdSlice066 : window ordinaryJobs tableJobOK 1340 20 :=
  (join (join OrdAt1340 OrdAt1345) (join OrdAt1350 OrdAt1355))

end Erdos708W1.Replay
