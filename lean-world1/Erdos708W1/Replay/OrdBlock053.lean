import Erdos708W1.Replay.OrdBlock051

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem OrdAt1080 : window ordinaryJobs tableJobOK 1080 5 := by
  unfold window
  decide +kernel

private theorem OrdAt1085 : window ordinaryJobs tableJobOK 1085 5 := by
  unfold window
  decide +kernel

private theorem OrdAt1090 : window ordinaryJobs tableJobOK 1090 5 := by
  unfold window
  decide +kernel

private theorem OrdAt1095 : window ordinaryJobs tableJobOK 1095 5 := by
  unfold window
  decide +kernel

theorem OrdSlice053 : window ordinaryJobs tableJobOK 1080 20 :=
  (join (join OrdAt1080 OrdAt1085) (join OrdAt1090 OrdAt1095))

end Erdos708W1.Replay
