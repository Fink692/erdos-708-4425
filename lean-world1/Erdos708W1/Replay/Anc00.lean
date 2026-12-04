import Erdos708W1.Replay.Cells

namespace Erdos708W1.Replay

set_option maxRecDepth 10000 in
theorem anchor_first : (anchorJobs.take 1).all anchorJobOK = true := by decide +kernel

end Erdos708W1.Replay
