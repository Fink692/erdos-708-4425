import Erdos708W1.Replay.PrimeTable

namespace Erdos708W1.Replay
open FiniteGeometry

def tableJobOK (a : OrdinaryJob) :=
  ordinaryBatchRow primeTable a.1 a.2.1 a.2.2.1 a.2.2.2

theorem ordinaryJob_eq : ordinaryJobOK = tableJobOK := by
  funext a
  unfold ordinaryJobOK tableJobOK
  rw [primes_eq_table]

set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

theorem ordinary_first_twenty : (ordinaryJobs.take 20).all ordinaryJobOK = true := by
  rw [ordinaryJob_eq]
  decide +kernel

end Erdos708W1.Replay
