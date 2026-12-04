import Erdos708W1.Replay.OrdBlock030

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem OrdAt660 : window ordinaryJobs tableJobOK 660 5 := by
  unfold window
  decide +kernel

private theorem OrdAt665 : window ordinaryJobs tableJobOK 665 5 := by
  unfold window
  decide +kernel

private theorem OrdAt670 : window ordinaryJobs tableJobOK 670 5 := by
  unfold window
  decide +kernel

private theorem OrdAt675 : window ordinaryJobs tableJobOK 675 5 := by
  unfold window
  decide +kernel

theorem OrdSlice032 : window ordinaryJobs tableJobOK 660 20 :=
  (join (join OrdAt660 OrdAt665) (join OrdAt670 OrdAt675))

end Erdos708W1.Replay
