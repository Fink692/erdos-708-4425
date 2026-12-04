import Erdos708W1.FiniteCellCovering
import Erdos708W1.Replay.Header
import Erdos708W1.Replay.OrdComplete
import Erdos708W1.Replay.AncComplete
import Erdos708W1.Replay.AuxComplete

namespace Erdos708W1

theorem finite_cell_soundness : FiniteCellSoundness :=
  Replay.of_replays Replay.OrdDone Replay.AncDone Replay.AuxDone

theorem erdos708_world1_unconditional : CoveringStatement :=
  covering_world1_of_finite_cells finite_cell_soundness

end Erdos708W1
