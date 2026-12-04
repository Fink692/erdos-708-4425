import Erdos708W1.Replay.OrdBlock038

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem OrdAt820 : window ordinaryJobs tableJobOK 820 5 := by
  unfold window
  decide +kernel

private theorem OrdAt825 : window ordinaryJobs tableJobOK 825 5 := by
  unfold window
  decide +kernel

private theorem OrdAt830 : window ordinaryJobs tableJobOK 830 5 := by
  unfold window
  decide +kernel

private theorem OrdAt835 : window ordinaryJobs tableJobOK 835 5 := by
  unfold window
  decide +kernel

theorem OrdSlice040 : window ordinaryJobs tableJobOK 820 20 :=
  (join (join OrdAt820 OrdAt825) (join OrdAt830 OrdAt835))

end Erdos708W1.Replay
