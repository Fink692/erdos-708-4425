import Erdos708W1.Replay.AncStart

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt1 : window anchorJobs anchorJobOK 1 1 := by
  unfold window
  decide +kernel

private theorem AncAt2 : window anchorJobs anchorJobOK 2 1 := by
  unfold window
  decide +kernel

private theorem AncAt3 : window anchorJobs anchorJobOK 3 1 := by
  unfold window
  decide +kernel

private theorem AncAt4 : window anchorJobs anchorJobOK 4 1 := by
  unfold window
  decide +kernel

private theorem AncAt5 : window anchorJobs anchorJobOK 5 1 := by
  unfold window
  decide +kernel

private theorem AncAt6 : window anchorJobs anchorJobOK 6 1 := by
  unfold window
  decide +kernel

private theorem AncAt7 : window anchorJobs anchorJobOK 7 1 := by
  unfold window
  decide +kernel

private theorem AncAt8 : window anchorJobs anchorJobOK 8 1 := by
  unfold window
  decide +kernel

private theorem AncAt9 : window anchorJobs anchorJobOK 9 1 := by
  unfold window
  decide +kernel

private theorem AncAt10 : window anchorJobs anchorJobOK 10 1 := by
  unfold window
  decide +kernel

private theorem AncAt11 : window anchorJobs anchorJobOK 11 1 := by
  unfold window
  decide +kernel

private theorem AncAt12 : window anchorJobs anchorJobOK 12 1 := by
  unfold window
  decide +kernel

private theorem AncAt13 : window anchorJobs anchorJobOK 13 1 := by
  unfold window
  decide +kernel

private theorem AncAt14 : window anchorJobs anchorJobOK 14 1 := by
  unfold window
  decide +kernel

private theorem AncAt15 : window anchorJobs anchorJobOK 15 1 := by
  unfold window
  decide +kernel

private theorem AncAt16 : window anchorJobs anchorJobOK 16 1 := by
  unfold window
  decide +kernel

theorem AncSlice000 : window anchorJobs anchorJobOK 1 16 :=
  (join (join (join (join AncAt1 AncAt2) (join AncAt3 AncAt4)) (join (join AncAt5 AncAt6) (join AncAt7 AncAt8))) (join (join (join AncAt9 AncAt10) (join AncAt11 AncAt12)) (join (join AncAt13 AncAt14) (join AncAt15 AncAt16))))

end Erdos708W1.Replay
