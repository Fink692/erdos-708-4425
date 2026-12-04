import Erdos708W1.Replay.OrdBlock040

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem OrdAt860 : window ordinaryJobs tableJobOK 860 5 := by
  unfold window
  decide +kernel

private theorem OrdAt865 : window ordinaryJobs tableJobOK 865 5 := by
  unfold window
  decide +kernel

private theorem OrdAt870 : window ordinaryJobs tableJobOK 870 5 := by
  unfold window
  decide +kernel

private theorem OrdAt875 : window ordinaryJobs tableJobOK 875 5 := by
  unfold window
  decide +kernel

theorem OrdSlice042 : window ordinaryJobs tableJobOK 860 20 :=
  (join (join OrdAt860 OrdAt865) (join OrdAt870 OrdAt875))

end Erdos708W1.Replay
