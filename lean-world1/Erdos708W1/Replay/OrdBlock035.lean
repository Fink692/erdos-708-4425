import Erdos708W1.Replay.OrdBlock033

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem OrdAt720 : window ordinaryJobs tableJobOK 720 5 := by
  unfold window
  decide +kernel

private theorem OrdAt725 : window ordinaryJobs tableJobOK 725 5 := by
  unfold window
  decide +kernel

private theorem OrdAt730 : window ordinaryJobs tableJobOK 730 5 := by
  unfold window
  decide +kernel

private theorem OrdAt735 : window ordinaryJobs tableJobOK 735 5 := by
  unfold window
  decide +kernel

theorem OrdSlice035 : window ordinaryJobs tableJobOK 720 20 :=
  (join (join OrdAt720 OrdAt725) (join OrdAt730 OrdAt735))

end Erdos708W1.Replay
