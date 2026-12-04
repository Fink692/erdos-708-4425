import Erdos708W1.VariablePayment

namespace Erdos708W1.LowMass
open Finset Carrier

def rationalRate (l : ℚ) (i : ℕ) : ℚ := (i+1)*l

def rationalRace (n : ℕ) (l y : ℚ) : ℚ :=
  ∏ i ∈ range n, rationalRate l i/(rationalRate l i+y)

private theorem cast_race (n : ℕ) (l y : ℚ) :
    (rationalRace n l y:ℝ) = race (range n) (keyRaceRate (l:ℝ)) y := by
  simp [rationalRace,rationalRate,race,keyRaceRate]

inductive RaceWitness where
  | mean
  | staircase (knots heights : Fin 4 → ℚ)
  | affine (point : ℚ)

/-- All tests depend only on rational row data and the companion count. -/
def raceCheck (n : ℕ) (l g μ floor : ℚ) : RaceWitness → Bool
  | .mean => decide (floor ≤ min l g * rationalRace n l μ)
  | .staircase X d => decide (g < l ∧ (∀ j, 0 < X j ∧ 0 ≤ d j ∧
      (∑ i, if X j ≤ X i then d i else 0) ≤
        min g (min l (g+X j)*rationalRace n l (X j))) ∧ floor ≤ ∑ j, d j*(1-μ/X j))
  | .affine z =>
    let f := l*rationalRace n l z
    let slope := f*∑ i ∈ range n, 1/(rationalRate l i+z)
    let intercept := f+slope*z
    decide (g < l ∧ 0 ≤ z ∧ floor ≤ min 1 (min g (l*rationalRace n l (l-g))/intercept) *
      (intercept-slope*μ))

theorem raceCheck_sound (P : Profile) (K : Choice × CarrierLabel) (z : ℤ) (M W : ℕ)
    (l g μ floor : ℚ) (hl : 0 < (l:ℝ)) (hg : 0 ≤ (g:ℝ)) (hm : 0 ≤ (μ:ℝ))
    (price : ℝ) (hp : 0 ≤ price) (w : RaceWitness)
    (ok : raceCheck (companions K).card l g μ floor w = true)
    (mean : ∑ x ∈ matchingTargets K z M, raceExterior P K W x ≤
      (matchingTargets K z M).card*(μ:ℝ))
    (inc : ∀ x ∈ matchingTargets K z M, min (l:ℝ) ((g:ℝ)+raceExterior P K W x) ≤
      primeIncrement P x K.2.terminal) :
    price*((matchingTargets K z M).card*(floor:ℝ)) ≤
      ∑ x ∈ interval z M, keyPayment P K ⟨.race l,W,price⟩ x := by
  classical
  let T := matchingTargets K z M
  let n := (companions K).card
  cases w with
  | mean =>
    have bound := of_decide_eq_true ok
    change floor ≤ min l g * rationalRace n l μ at bound
    have b := (Rat.cast_le (K := ℝ)).mpr bound
    push_cast at b
    rw [cast_race] at b
    have prob := race_mean (range n) (keyRaceRate (l:ℝ))
      (fun i _ => by unfold keyRaceRate; positivity) T (raceExterior P K W)
      (fun x _ => raceExterior_nonneg ..) hm mean
    rw [race_payment_sum]
    apply mul_le_mul_of_nonneg_left _ hp
    calc
      _ ≤ (T.card:ℝ)*(min (l:ℝ) (g:ℝ)*race (range n) (keyRaceRate (l:ℝ)) μ) :=
        mul_le_mul_of_nonneg_left b (Nat.cast_nonneg _)
      _ = min (l:ℝ) (g:ℝ)*(T.card*race (range n) (keyRaceRate (l:ℝ)) μ) := by ring
      _ ≤ min (l:ℝ) (g:ℝ)* ∑ x ∈ T, race (range n) (keyRaceRate (l:ℝ)) (raceExterior P K W x) :=
        mul_le_mul_of_nonneg_left prob (le_min hl.le hg)
      _ ≤ _ := by
        rw [mul_sum]
        apply sum_le_sum
        intro x hx
        rw [mul_comm]
        apply mul_le_mul_of_nonneg_left ((min_le_min_left (l:ℝ)
          (le_add_of_nonneg_right (raceExterior_nonneg P K W x))).trans (inc x hx))
        apply prod_nonneg
        intro i _
        have rpos : 0 < keyRaceRate (l:ℝ) i := by unfold keyRaceRate; positivity
        exact div_nonneg rpos.le (add_nonneg rpos.le (raceExterior_nonneg ..))
  | staircase X d =>
    obtain ⟨gap,knots,bound⟩ := of_decide_eq_true ok
    have floorB := (Rat.cast_le (K := ℝ)).mpr bound
    push_cast at floorB
    have pay := staircase_payment_sum P K z M W (univ : Finset (Fin 4))
      (fun j => (X j:ℝ)) (fun j => (d j:ℝ)) hg (by exact_mod_cast gap) hp mean
      (fun j _ => by dsimp only; exact_mod_cast (knots j).1) (fun j _ => by dsimp only; exact_mod_cast (knots j).2.1) (by
        intro j _
        have c := (Rat.cast_le (K := ℝ)).mpr (knots j).2.2
        push_cast at c
        simpa only [apply_ite (fun q : ℚ => (q:ℝ)),Rat.cast_zero,Rat.cast_le,cast_race] using c) inc
    apply le_trans _ pay
    apply mul_le_mul_of_nonneg_left _ hp
    apply (mul_le_mul_of_nonneg_left floorB (Nat.cast_nonneg T.card)).trans_eq
    rw [mul_sum]
    apply sum_congr rfl
    intro i _
    ring
  | affine point =>
    obtain ⟨gap,nonneg,bound⟩ := of_decide_eq_true ok
    have b := (Rat.cast_le (K := ℝ)).mpr bound
    push_cast at b
    simp only [cast_race,rationalRate,Rat.cast_mul,Rat.cast_add,Rat.cast_one,Rat.cast_natCast] at b
    have pay := affine_payment_sum P K z M W hg (by exact_mod_cast gap) hp (by exact_mod_cast nonneg :
      0 ≤ (point:ℝ)) mean inc
    apply le_trans _ pay
    apply mul_le_mul_of_nonneg_left _ hp
    apply (mul_le_mul_of_nonneg_left b (Nat.cast_nonneg T.card)).trans_eq
    dsimp only [T,keyRaceRate]
    push_cast
    ring

end Erdos708W1.LowMass
