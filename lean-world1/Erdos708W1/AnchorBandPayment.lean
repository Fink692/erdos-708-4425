import Erdos708W1.AnchorCells
import Mathlib.Analysis.MeanInequalities

namespace Erdos708W1.LowMass
open Finset Carrier

/-- Linear interpolation between successive integer powers, as used in the
anchor verifier. The exponent is dimensionless (exterior mass divided by b). -/
def powerUpper (v t : ℚ) : ℚ :=
  let n := ⌊t⌋₊
  let f := t-n
  v^n*((1-f)+f*v)

theorem fractional_power_chord {v f : ℝ} (hv : 0 ≤ v) (hf : 0 ≤ f) (hf1 : f ≤ 1) :
    v^f ≤ (1-f)+f*v := by
  simpa using Real.geom_mean_le_arith_mean2_weighted (sub_nonneg.mpr hf1) hf
    (zero_le_one : (0:ℝ) ≤ 1) hv (by ring)

theorem powerUpper_sound {v t : ℚ} (hv : 0 < v) (ht : 0 ≤ t) :
    (v:ℝ)^(t:ℝ) ≤ (powerUpper v t:ℝ) := by
  let n := ⌊t⌋₊
  let f := t-n
  have fn : 0 ≤ f := sub_nonneg.mpr (Nat.floor_le ht)
  have fu : f ≤ 1 := by dsimp [f,n]; linarith [Nat.lt_floor_add_one t]
  have vpos : 0 < (v:ℝ) := by exact_mod_cast hv
  have eqn : (t:ℝ) = (n:ℝ)+(f:ℝ) := by dsimp [f]; push_cast; ring
  calc
    _ = (v:ℝ)^n*(v:ℝ)^(f:ℝ) := by conv_lhs => rw [eqn,Real.rpow_add vpos,Real.rpow_natCast]
    _ ≤ (v:ℝ)^n*((1-(f:ℝ))+(f:ℝ)*v) := mul_le_mul_of_nonneg_left
      (fractional_power_chord vpos.le (by exact_mod_cast fn) (by exact_mod_cast fu)) (pow_nonneg vpos.le _)
    _ = _ := by dsimp only [powerUpper,n,f]; push_cast; ring

/-- Test the signed Markov factor on the verifier's eighth-band grid. -/
def bandGridCheck (v b K lo peak : ℚ) : Bool :=
  (List.range ⌈8*K/b⌉₊).all fun i =>
    let left := (i:ℚ)*b/8
    decide ((1-left/K)*powerUpper v ((left+b/8)/b) ≤ peak*lo)

theorem bandGridCheck_sound {v b K lo peak : ℚ} (hv : 1 ≤ v) (hb : 0 < b) (hk : 0 < K)
    (ok : bandGridCheck v b K lo peak = true) {y : ℝ} (hy : 0 ≤ y) (hyk : y < (K:ℝ)) :
    (1-y/(K:ℝ))*(v:ℝ)^(y/(b:ℝ)) ≤ (peak:ℝ)*lo := by
  let i := ⌊8*y/(b:ℝ)⌋₊
  have bp : 0 < (b:ℝ) := by exact_mod_cast hb
  have kp : 0 < (K:ℝ) := by exact_mod_cast hk
  have h8 : 0 ≤ 8*y/(b:ℝ) := by positivity
  have f := Nat.floor_le h8
  have next := Nat.lt_floor_add_one (8*y/(b:ℝ))
  change (i:ℝ) ≤ _ at f
  change _ < (i:ℝ)+1 at next
  have lt : (i:ℝ) < ↑(⌈8*K/b⌉₊:ℕ) := by
    apply lt_of_le_of_lt f
    apply lt_of_lt_of_le (div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hyk (by norm_num : (0:ℝ)<8)) bp)
    exact_mod_cast (Nat.le_ceil (8*K/b))
  have cell := of_decide_eq_true (List.all_eq_true.mp ok i (List.mem_range.mpr (by exact_mod_cast lt)))
  let L := (i:ℚ)*b/8
  have lb : (L:ℝ) ≤ y := by
    have h := (le_div_iff₀ bp).mp f
    dsimp [L]; push_cast; linarith
  have ub : y ≤ ((L+b/8:ℚ):ℝ) := by
    have h := (div_lt_iff₀ bp).mp next
    dsimp [L]; push_cast; linarith
  have vp : 0 < v := zero_lt_one.trans_le hv
  have Lnn : 0 ≤ L := by dsimp [L]; positivity
  have bounded := powerUpper_sound vp (by positivity : 0 ≤ (L+b/8)/b)
  rw [Rat.cast_div] at bounded
  have expBound := (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hv : 1 ≤ (v:ℝ))
    (div_le_div_of_nonneg_right ub bp.le)).trans bounded
  change (1-L/K)*powerUpper v ((L+b/8)/b) ≤ peak*lo at cell
  have castCell := (Rat.cast_le (K := ℝ)).mpr cell
  push_cast at castCell
  apply le_trans _ castCell
  apply mul_le_mul (sub_le_sub_left (div_le_div_of_nonneg_right lb kp.le) _) expBound
    (Real.rpow_nonneg (by exact_mod_cast vp.le) _) _
  exact sub_nonneg.mpr ((div_le_one kp).mpr (lb.trans hyk.le))

private theorem band_before_saturation {v b lo g y cap : ℝ}
    (hv : 1 ≤ v) (hb : 0 < b) (hg : 0 ≤ g) (gap : g < lo) (hy : 0 ≤ y) (before : y ≤ lo-g)
    (early : v^(lo/b) ≤ cap*lo) (start : 1 ≤ cap*g) :
    v^(y/b) ≤ cap*(g+y) := by
  let t := y/(lo-g)
  have t0 : 0 ≤ t := div_nonneg hy (sub_nonneg.mpr gap.le)
  have t1 : t ≤ 1 := (div_le_one (sub_pos.mpr gap)).mpr before
  have tgap : t*(lo-g) = y := div_mul_cancel₀ y (sub_ne_zero.mpr gap.ne')
  have vp := zero_lt_one.trans_le hv
  have chord := fractional_power_chord (Real.rpow_nonneg vp.le ((lo-g)/b)) t0 t1
  rw [← Real.rpow_mul vp.le,show (lo-g)/b*t = y/b by rw [div_mul_eq_mul_div, mul_comm (lo-g),tgap]] at chord
  have later := (Real.rpow_le_rpow_of_exponent_le hv (div_le_div_of_nonneg_right
    (sub_le_self lo hg) hb.le)).trans early
  apply chord.trans
  have h₁ := mul_le_mul_of_nonneg_left start (sub_nonneg.mpr t1)
  have h₂ := mul_le_mul_of_nonneg_left later t0
  have id : (1-t)*(cap*g)+t*(cap*lo) = cap*(g+y) := by rw [← tgap]; ring
  rw [← id]
  linarith only [h₁,h₂]

/-- The before-saturation estimate and finite grid together cover every
nonnegative exterior mass, including the region above the Markov cutoff. -/
theorem band_signed_point {v b K lo peak g : ℚ}
    (hv : 1 ≤ v) (hb : 0 < b) (hk : 0 < K) (hl : 0 < lo) (hg : 0 < g) (pc : 0 ≤ peak)
    (grid : bandGridCheck v b K lo peak = true)
    (early : g < lo → powerUpper v (lo/b) ≤ peak*lo ∧ 1 ≤ peak*g)
    {y : ℝ} (hy : 0 ≤ y) :
    (1-y/(K:ℝ))*(v:ℝ)^(y/(b:ℝ)) ≤ (peak:ℝ)*min (lo:ℝ) ((g:ℝ)+y) := by
  have vp : 0 < v := zero_lt_one.trans_le hv
  have vnn : 0 ≤ (v:ℝ) := by exact_mod_cast vp.le
  have bp : 0 < (b:ℝ) := by exact_mod_cast hb
  have kp : 0 < (K:ℝ) := by exact_mod_cast hk
  have gp : 0 < (g:ℝ) := by exact_mod_cast hg
  by_cases hit : (lo:ℝ) ≤ (g:ℝ)+y
  · rw [min_eq_left hit]
    by_cases inside : y < (K:ℝ)
    · exact bandGridCheck_sound hv hb hk grid hy inside
    · apply le_trans (mul_nonpos_of_nonpos_of_nonneg
        (sub_nonpos.mpr ((one_le_div kp).mpr (le_of_not_gt inside))) (Real.rpow_nonneg vnn _))
      exact_mod_cast mul_nonneg pc hl.le
  · have mid := lt_of_not_ge hit
    have gap : g < lo := by exact_mod_cast (show (g:ℝ) < lo by linarith)
    obtain ⟨e,start⟩ := early gap
    have ec := (powerUpper_sound vp (div_nonneg hl.le hb.le)).trans ((Rat.cast_le (K := ℝ)).mpr e)
    push_cast at ec
    rw [min_eq_right mid.le]
    apply le_trans _ (band_before_saturation (by exact_mod_cast hv) bp gp.le (by exact_mod_cast gap)
      hy (by linarith) ec (by exact_mod_cast start))
    simpa only [one_mul] using mul_le_mul_of_nonneg_right
      (sub_le_self 1 (div_nonneg hy kp.le)) (Real.rpow_nonneg vnn (y/(b:ℝ)))

/-- Sum an affine lower bound obtained from a signed Markov cutoff. -/
theorem signed_markov_sum {ι : Type*} (S : Finset ι) (Y pay : ι → ℝ)
    {K μ cap : ℝ} (hk : 0 < K) (hc : 0 < cap)
    (mean : ∑ i ∈ S, Y i ≤ S.card*μ) (point : ∀ i ∈ S, 1-Y i/K ≤ cap*pay i) :
    S.card*((1-μ/K)/cap) ≤ ∑ i ∈ S, pay i := by
  rw [← mul_div_assoc,div_le_iff₀ hc,mul_comm _ cap,mul_sum]
  apply le_trans _ (sum_le_sum point)
  rw [sum_sub_distrib,← sum_div]
  simp only [sum_const,nsmul_eq_mul,mul_one]
  have bound := div_le_div_of_nonneg_right mean hk.le
  linarith only [bound, mul_sub (S.card:ℝ) 1 (μ/K), mul_div_assoc (S.card:ℝ) μ K]

/-- A checked rational envelope gives a payment lower bound on every signed
translate. The geometric share uses the truncated exterior mass at each site. -/
theorem band_grid_payment (P : Profile) (key : Choice × CarrierLabel) (z : ℤ) (M W : ℕ)
    {b K lo g peak α : ℚ} {d μ price : ℝ} (hb : 0 < b) (hk : 0 < K)
    (hl : 0 < lo) (hg : 0 < g) (pc : 0 < peak) (ha : 0 < α) (ha1 : α < 1)
    (hd : 0 ≤ d) (hp : 0 ≤ price)
    (mean : ∑ x ∈ matchingTargets key z M, raceExterior P key W x ≤ (matchingTargets key z M).card*μ)
    (inc : ∀ x ∈ matchingTargets key z M, min (lo:ℝ) ((g:ℝ)+raceExterior P key W x) ≤
      primeIncrement P x key.2.terminal) :
    let v := 1/(1-α)
    bandGridCheck v b K lo peak = true →
    (g < lo → powerUpper v (lo/b) ≤ peak*lo ∧ 1 ≤ peak*g) →
    price*(α:ℝ)^(companions key).card*((matchingTargets key z M).card*((1-μ/K)/peak)) ≤
      ∑ x ∈ interval z M, keyPayment P key ⟨.band b d α,W,price⟩ x := by
  classical
  intro v grid early
  let S := matchingTargets key z M
  let Y := fun x => ∑ p ∈ targetExterior P key W x, min (component P x p) d
  have v1 : 1 ≤ v := (one_le_div (sub_pos.mpr ha1)).mpr (by linarith)
  have vpos := zero_lt_one.trans_le v1
  have compNN (x : ℤ) (p : ℕ) : 0 ≤ component P x p := sum_nonneg fun i _ => by
    split <;> first | exact P.nonneg p i | rfl
  have yPos (x : ℤ) : 0 ≤ Y x := sum_nonneg fun p _ => le_min (compNN x p) hd
  have yLe (x : ℤ) : Y x ≤ raceExterior P key W x := sum_le_sum fun p _ => min_le_left .. 
  let prod := fun x => (1-(α:ℝ))^(Y x/(b:ℝ))*primeIncrement P x key.2.terminal
  have pay := signed_markov_sum S Y prod (by exact_mod_cast hk : 0 < (K:ℝ))
    (by exact_mod_cast pc : 0 < (peak:ℝ)) ((sum_le_sum fun x _ => yLe x).trans mean) (by
      intro x hx
      have bound := band_signed_point v1 hb hk hl hg pc.le grid early (yPos x)
      have lower := ((min_le_min_left (lo:ℝ) (add_le_add_left (yLe x) (g:ℝ))).trans (inc x hx))
      have cost := bound.trans (mul_le_mul_of_nonneg_left lower (by exact_mod_cast pc.le))
      have prob : 0 < (v:ℝ)^(Y x/(b:ℝ)) := Real.rpow_pos_of_pos (by exact_mod_cast vpos) _
      have ident : ((v:ℝ)^(Y x/(b:ℝ)))⁻¹ = (1-(α:ℝ))^(Y x/(b:ℝ)) := by
        rw [← Real.inv_rpow (by exact_mod_cast vpos.le)]
        congr 1
        dsimp [v]; push_cast; simp
      have result := (le_div_iff₀ prob).mpr cost
      rw [div_eq_mul_inv (peak*primeIncrement P x key.2.terminal),ident] at result
      simpa only [prod,mul_assoc,mul_left_comm,mul_comm] using result)
  have factor := mul_nonneg hp (pow_nonneg (by exact_mod_cast ha.le : 0 ≤ (α:ℝ)) (companions key).card)
  apply (mul_le_mul_of_nonneg_left pay factor).trans_eq
  rw [mul_sum]
  dsimp only [S,matchingTargets]
  rw [sum_filter]
  apply sum_congr rfl
  intro x _
  by_cases hit : exactClass key.2.members key.2.exponent x = 1 <;>
    simp [keyPayment,keyShare,Y,prod,hit,mul_assoc]

end Erdos708W1.LowMass
