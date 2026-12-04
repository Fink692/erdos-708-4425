import Erdos708W1.AnchorBandPayment
import Erdos708W1.FiniteRacePayment
import Erdos708W1.FixedAnchor

namespace Erdos708W1.LowMass
open Finset Carrier

/-- Sum the individual monomial envelopes in the inverse-race polynomial.
For one companion the quadratic has an exact interior maximum. -/
def fixedRacePeak (n : ℕ) (l T : ℚ) : ℚ :=
  if n = 1 ∧ l < T then (T+l)^2/(4*T*l)
  else ∑ S ∈ (range n).powerset, (∏ i ∈ S, 1/rationalRate l i) *
    (T^S.card*(S.card:ℚ)^S.card/((S.card:ℚ)+1)^(S.card+1))

theorem fixedRacePeak_sound (n : ℕ) {l T : ℚ} (hl : 0 < l) (ht : 0 < T) {y : ℝ} (hy : 0 ≤ y) :
    (1-y/(T:ℝ))*invRace (range n) (keyRaceRate (l:ℝ)) y ≤ (fixedRacePeak n l T:ℝ) := by
  have tp : 0 < (T:ℝ) := by exact_mod_cast ht
  have lp : 0 < (l:ℝ) := by exact_mod_cast hl
  unfold fixedRacePeak
  split
  next cond =>
    obtain ⟨rfl,_⟩ := cond
    simp [invRace,keyRaceRate]
    field_simp
    conv_rhs => rw [show (4*(T:ℝ)*l) = 4*(T*l) by ring,← div_div]
    apply div_le_div_of_nonneg_right _ (mul_nonneg tp.le lp.le)
    nlinarith [sq_nonneg (2*y-((T:ℝ)-l))]
  next _ =>
    simp only [invRace,prod_one_add,mul_sum,Rat.cast_sum,Rat.cast_mul,Rat.cast_prod,
      Rat.cast_div,Rat.cast_one,Rat.cast_pow,Rat.cast_natCast,Rat.cast_add,rationalRate]
    apply sum_le_sum
    intro S _
    have eqn : (∏ i ∈ S, y/keyRaceRate (l:ℝ) i) = y^S.card*(∏ i ∈ S, 1/keyRaceRate (l:ℝ) i) := by
      simp only [div_eq_mul_inv,one_mul,prod_mul_distrib,prod_const]
    rw [eqn]
    have rates (i : ℕ) : 0 < keyRaceRate (l:ℝ) i := by unfold keyRaceRate; positivity
    have z := mul_le_mul_of_nonneg_right (fixed_race_monomial_peak S.card tp hy)
      (prod_nonneg (s := S) fun i _ => one_div_nonneg.mpr (rates i).le)
    simpa [keyRaceRate,mul_comm,mul_left_comm,mul_assoc] using z

/-- Signed payment for the fixed-count race, allowing a pivot lower bound
different from the scale used for companion rates. -/
theorem fixed_anchor_race_payment (P : Profile) (key : Choice × CarrierLabel) (z : ℤ) (M W : ℕ)
    (l T lo g peak : ℚ) (μ price : ℝ) (hl : 0 < l) (ht : 0 < T) (pivot : 0 < lo)
    (hg : 0 < g) (pc : 0 < peak) (hp : 0 ≤ price)
    (mean : ∑ x ∈ matchingTargets key z M, raceExterior P key W x ≤ (matchingTargets key z M).card*μ)
    (inc : ∀ x ∈ matchingTargets key z M, min (lo:ℝ) ((g:ℝ)+raceExterior P key W x) ≤
      primeIncrement P x key.2.terminal)
    (peakBound : fixedRacePeak (companions key).card l T ≤ peak*lo)
    (early : g < lo → 1 ≤ peak*g ∧ 1 ≤ peak*lo*rationalRace (companions key).card l lo) :
    price*((matchingTargets key z M).card*((1-μ/(T:ℝ))/(peak:ℝ))) ≤
      ∑ x ∈ interval z M, keyPayment P key ⟨.race l,W,price⟩ x := by
  classical
  let I := range (companions key).card
  let r := keyRaceRate (l:ℝ)
  have lp : 0 < (l:ℝ) := by exact_mod_cast hl
  have rp (i : ℕ) : 0 < r i := mul_pos (by exact_mod_cast Nat.succ_pos i) lp
  have pk : 0 < (peak:ℝ) := by exact_mod_cast pc
  have tp : 0 < (T:ℝ) := by exact_mod_cast ht
  have gp : 0 < (g:ℝ) := by exact_mod_cast hg
  rw [race_payment_sum]
  apply mul_le_mul_of_nonneg_left _ hp
  apply signed_markov_sum _ (raceExterior P key W) _ tp pk mean
  intro x hx
  let y := raceExterior P key W x
  have yp : 0 ≤ y := raceExterior_nonneg ..
  have prob : 0 ≤ race I r y := prod_nonneg fun i _ => div_nonneg (rp i).le (add_nonneg (rp i).le yp)
  have hInc := mul_le_mul_of_nonneg_left (inc x hx) prob
  apply le_trans _ (mul_le_mul_of_nonneg_left hInc pk.le)
  change 1-y/(T:ℝ) ≤ (peak:ℝ)*(race I r y*min (lo:ℝ) ((g:ℝ)+y))
  by_cases sat : (lo:ℝ) ≤ (g:ℝ)+y
  · rw [min_eq_left sat]
    have cap := (fixedRacePeak_sound (companions key).card hl ht yp).trans
      ((Rat.cast_le (K := ℝ)).mpr peakBound)
    push_cast at cap
    have h := mul_le_mul_of_nonneg_right cap prob
    have eqn := race_mul_inverse I r (fun i _ => rp i) yp
    change (1-y/(T:ℝ))*invRace I r y*race I r y ≤ _ at h
    rwa [mul_assoc,mul_comm (invRace ..),eqn,mul_one,mul_assoc,mul_comm (lo:ℝ)] at h
  · have mid := lt_of_not_ge sat
    have gap : g < lo := by exact_mod_cast (show (g:ℝ) < lo by linarith)
    have q := early gap
    have loNN : 0 ≤ (lo:ℝ) := by exact_mod_cast pivot.le
    have c := before_saturation I r (fun i _ => rp i) gp.le (by exact_mod_cast gap : (g:ℝ) < lo) yp (by linarith)
    have anti := race_antitone_at I r (fun i _ => rp i) (sub_nonneg.mpr
      (by exact_mod_cast gap.le : (g:ℝ) ≤ lo)) (sub_le_self (lo:ℝ) gp.le)
    have a1 : (1:ℝ) ≤ (peak:ℝ)*(g:ℝ) := by exact_mod_cast q.1
    have a2 := (Rat.cast_le (K := ℝ)).mpr q.2
    simp only [Rat.cast_one,Rat.cast_mul,rationalRace,race,keyRaceRate,rationalRate,Rat.cast_prod,
      Rat.cast_div,Rat.cast_add,Rat.cast_natCast] at a2
    have e : (1:ℝ) ≤ peak*((lo:ℝ)*race I r ((lo:ℝ)-g)) := by
      apply le_trans _ (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left anti loNN) pk.le)
      simpa [I,r,race,keyRaceRate,mul_assoc] using a2
    rw [min_eq_right mid.le,mul_comm (race I r y)]
    apply (sub_le_self 1 (div_nonneg yp tp.le)).trans
    apply le_trans _ (mul_le_mul_of_nonneg_left c pk.le)
    rw [mul_min_of_nonneg _ _ pk.le]
    exact le_min a1 e

end Erdos708W1.LowMass
