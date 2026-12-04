import Erdos708W1.Replay.AncBlock002

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt81 : window anchorJobs anchorJobOK 81 1 := by
  unfold window
  decide +kernel

private theorem AncAt82 : window anchorJobs anchorJobOK 82 1 := by
  unfold window
  decide +kernel

private theorem AncAt83 : window anchorJobs anchorJobOK 83 1 := by
  unfold window
  decide +kernel

private theorem AncAt84 : window anchorJobs anchorJobOK 84 1 := by
  unfold window
  decide +kernel

private theorem AncAt85 : window anchorJobs anchorJobOK 85 1 := by
  unfold window
  decide +kernel

private theorem AncAt86 : window anchorJobs anchorJobOK 86 1 := by
  unfold window
  decide +kernel

private theorem AncAt87 : window anchorJobs anchorJobOK 87 1 := by
  unfold window
  decide +kernel

private theorem AncAt88 : window anchorJobs anchorJobOK 88 1 := by
  unfold window
  decide +kernel

private theorem AncAt89 : window anchorJobs anchorJobOK 89 1 := by
  unfold window
  decide +kernel

private theorem AncAt90 : window anchorJobs anchorJobOK 90 1 := by
  unfold window
  decide +kernel

private theorem AncAt91 : window anchorJobs anchorJobOK 91 1 := by
  unfold window
  decide +kernel

private theorem AncAt92 : window anchorJobs anchorJobOK 92 1 := by
  unfold window
  decide +kernel

private theorem AncAt93 : window anchorJobs anchorJobOK 93 1 := by
  unfold window
  decide +kernel

private theorem AncAt94 : window anchorJobs anchorJobOK 94 1 := by
  unfold window
  decide +kernel

private theorem AncAt95 : window anchorJobs anchorJobOK 95 1 := by
  unfold window
  decide +kernel

private theorem AncAt96 : window anchorJobs anchorJobOK 96 1 := by
  unfold window
  decide +kernel

theorem AncSlice005 : window anchorJobs anchorJobOK 81 16 :=
  (join (join (join (join AncAt81 AncAt82) (join AncAt83 AncAt84)) (join (join AncAt85 AncAt86) (join AncAt87 AncAt88))) (join (join (join AncAt89 AncAt90) (join AncAt91 AncAt92)) (join (join AncAt93 AncAt94) (join AncAt95 AncAt96))))

end Erdos708W1.Replay
