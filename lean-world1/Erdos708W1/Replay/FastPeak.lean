import Erdos708W1.Replay.Ranges
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset

namespace Erdos708W1.Replay
open Finset LowMass FiniteGeometry

private def coefficient (n j : Nat) : ℚ :=
  (∑ S ∈ (range n).powersetCard j, ∏ i ∈ S, (1 / ((i:ℚ)+1))) *
    (j:ℚ)^j / ((j:ℚ)+1)^(j+1)

private def coefficients : List (List ℚ) := [
  [1],
  [1,1/4],
  [1,3/8,2/27],
  [1,11/24,4/27,9/512],
  [1,25/48,35/162,45/1024,32/9375],
  [1,137/240,5/18,153/2048,32/3125,625/1119744],
  [1,49/80,406/1215,441/4096,112/5625,4375/2239488,324/4117715],
  [1,363/560,469/1215,2901/20480,896/28125,14375/3359232,1296/4117715,117649/12079595520],
  [1,761/1120,29531/68040,7209/40960,2138/46875,625/82944,3159/4117715,117649/2684354560,131072/122037454035],
  [1,7129/10080,6515/13608,4523/21504,38/625,1883125/161243136,1215/823543,3411821/28991029248,131072/24407490807,4782969/44800000000000],
  [1,7381/10080,177133/340200,84095/344064,683386/8859375,5369375/322486272,202851/82354300,14235529/57982058496,5767168/366112362105,52612659/89600000000000,1562500/161771717236437],
  [1,83711/110880,190553/340200,341747/1228800,278762/2953125,151585625/6772211712,154143/41177150,1274256319/2899102924800,1441792/40679151345,4782969/2560000000000,3125000/53923905745479,25937424601/32354745306631372800]]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem coefficients_spec : coefficients =
    (List.range 12).map (fun n => (List.range (n+1)).map (coefficient n)) := by decide +kernel

private theorem poly_identity (n : Nat) (l T : ℚ) :
    (∑ S ∈ (range n).powerset, (∏ i ∈ S, 1/rationalRate l i) *
      (T^S.card*(S.card:ℚ)^S.card/((S.card:ℚ)+1)^(S.card+1))) =
    ∑ j ∈ range (n+1), coefficient n j * (T/l)^j := by
  rw [sum_powerset, card_range]
  apply sum_congr rfl
  intro j _
  unfold coefficient
  simp only [div_eq_mul_inv, mul_assoc, ← sum_mul]
  rw [Finset.sum_mul]
  apply sum_congr rfl
  intro S hS
  have card := (mem_powersetCard.mp hS).2
  simp only [rationalRate, mul_inv_rev, one_mul, prod_mul_distrib, prod_const,
    card, mul_pow]
  ring

def fastPeak (n : Nat) (l T : ℚ) : ℚ :=
  if n = 1 ∧ l < T then (T+l)^2/(4*T*l) else
    match coefficients[n]? with
    | none => fixedRacePeak n l T
    | some row => ∑ j ∈ range (n+1), row.getD j 0 * (T/l)^j

theorem peak_eq_fast (n : Nat) (l T : ℚ) : fixedRacePeak n l T = fastPeak n l T := by
  unfold fastPeak
  split
  next h => simp [fixedRacePeak,h]
  next h =>
    split
    next => rfl
    next row hr =>
      simp only [fixedRacePeak,if_neg h,poly_identity]
      rw [coefficients_spec] at hr
      by_cases hn : n < 12
      · simp [hn] at hr
        subst row
        apply sum_congr rfl
        intro j hj
        have hj' := mem_range.mp hj
        simp [List.getD, List.getElem?_eq_getElem, hj']
      · have miss : (List.range 12)[n]? = none := List.getElem?_eq_none (by simpa using Nat.le_of_not_gt hn)
        simp [List.getElem?_map,miss] at hr

end Erdos708W1.Replay
