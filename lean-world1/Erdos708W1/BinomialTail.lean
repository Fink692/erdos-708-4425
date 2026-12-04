import Erdos708W1.TailDensity
import Erdos708W1.Tail
import Mathlib.Analysis.Calculus.Deriv.MeanValue

namespace Erdos708W1.LowMass

private theorem kernel_increases (q b : ℕ) {x t : ℝ} (hx : 0 ≤ x) (hxt : x ≤ t)
    (ht : t ≤ 1) (mode : (q+b+2 : ℝ)*t ≤ q+1) :
    x^(q+1)*(1-x)^(b+1) ≤ t^(q+1)*(1-t)^(b+1) := by
  apply monotoneOn_of_deriv_nonneg (f := fun y : ℝ => y^(q+1)*(1-y)^(b+1))
    (convex_Icc x t) (by fun_prop) (by fun_prop) _ ⟨le_rfl,hxt⟩ ⟨hxt,le_rfl⟩ hxt
  intro y hy
  have hy' := interior_subset hy
  have a : 0 ≤ y := hx.trans hy'.1
  have b' : 0 ≤ 1-y := by linarith [hy'.2]
  have hd := (((hasDerivAt_id y).pow (q+1)).mul
    (((hasDerivAt_const y (1:ℝ)).sub (hasDerivAt_id y)).pow (b+1))).deriv
  simp only [id_eq,Nat.add_one_sub_one,Nat.cast_add,Nat.cast_one,zero_sub,mul_one] at hd
  change 0 ≤ deriv (fun y : ℝ => y^(q+1)*(1-y)^(b+1)) y
  rw [show deriv (fun y : ℝ => y^(q+1)*(1-y)^(b+1)) y =
      y^q*(1-y)^b*((q+1)-(q+b+2 : ℝ)*y) by convert hd using 1; simp [pow_succ]; ring]
  apply mul_nonneg (mul_nonneg (pow_nonneg a _) (pow_nonneg b' _))
  exact sub_nonneg.mpr ((mul_le_mul_of_nonneg_left hy'.2 (by positivity)).trans mode)

private theorem binomial_central_majorant (q b : ℕ) (qb : q ≤ b) (x : ℝ)
    (hx : 0 ≤ x) (hx1 : x ≤ 1) :
    ((q+b).choose q : ℝ)*x^q*(1-x)^b ≤ q.centralBinom*(1/4 : ℝ)^q := by
  induction b, qb using Nat.le_induction generalizing x with
  | base =>

    simp only [Nat.centralBinom,two_mul]
    rw [mul_assoc,← mul_pow]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact pow_le_pow_left₀ (mul_nonneg hx (sub_nonneg.mpr hx1)) (by nlinarith [sq_nonneg (x-1/2)]) _
  | succ b qb ih =>
    let n : ℝ := q+b+1
    have hn : 0 < n := by dsimp [n]; positivity
    let t := (q:ℝ)/n
    have ht : 0 ≤ t := div_nonneg (Nat.cast_nonneg _) hn.le
    have ht1 : t ≤ 1 := (div_le_one hn).mpr (by dsimp [n]; linarith)
    let y := max x t
    have hy := hx.trans (le_max_left x t)
    have hy1 := max_le hx1 ht1
    have step : x^q*(1-x)^(b+1) ≤ y^q*(1-y)^(b+1) := by
      rcases le_total t x with h | h
      · simp [y,max_eq_left h]
      · rw [show y = t from max_eq_right h]
        cases q with
        | zero => have ht0 : t = 0 := by simp [t]
                  have := h.trans_eq ht0
                  simp [le_antisymm this hx,ht0]
        | succ q =>
          apply kernel_increases q b hx h ht1
          have eqn := div_mul_cancel₀ (q+1 : ℝ) hn.ne'
          dsimp [t,n] at *
          push_cast at *
          convert eqn.le using 1; ring
    have coeff := Nat.choose_mul_succ_eq (q+b) q
    rw [show q+b+1-q = b+1 by omega] at coeff
    have coeff' : (((q+b+1).choose q : ℕ):ℝ)*(b+1) = ((q+b).choose q : ℝ)*n := by
      dsimp [n]; exact_mod_cast coeff.symm
    have scale : n*(1-y) ≤ b+1 := by
      have h := (div_le_iff₀ hn).mp (le_max_right x t)
      dsimp [n,y] at *; nlinarith
    have red : ((q+b+1).choose q : ℝ)*(1-y) ≤ (q+b).choose q := by
      apply le_of_mul_le_mul_right (a := n) _ hn
      nlinarith [mul_le_mul_of_nonneg_left scale (Nat.cast_nonneg ((q+b+1).choose q))]
    calc
      _ ≤ ((q+b+1).choose q : ℝ)*(y^q*(1-y)^(b+1)) := by
        rw [mul_assoc]; exact mul_le_mul_of_nonneg_left step (by positivity)
      _ = (((q+b+1).choose q : ℝ)*(1-y))*(y^q*(1-y)^b) := by rw [pow_succ]; ring
      _ ≤ _ := (mul_le_mul_of_nonneg_right red (mul_nonneg (pow_nonneg hy _)
        (pow_nonneg (sub_nonneg.mpr hy1) _))).trans (by simpa [mul_assoc] using ih y hy hy1)

/-- A binomial atom times the square root of its carrier size is at most one. -/
theorem off_center_binomial (j v : ℕ) (balance : j ≤ 2*v) (x : ℝ)
    (hx : 0 ≤ x) (hx1 : x ≤ 1) :
    ((j+v).choose j : ℝ)*x^j*(1-x)^v * Real.sqrt (j+1) ≤ 1 := by
  let q := min j v
  have atom : ((j+v).choose j : ℝ)*x^j*(1-x)^v ≤ q.centralBinom*(1/4 : ℝ)^q := by
    rcases le_total j v with h | h
    · simpa [q,min_eq_left h] using binomial_central_majorant j v h x hx hx1
    · have h' := binomial_central_majorant v j h (1-x) (sub_nonneg.mpr hx1) (by linarith)
      rw [add_comm v j, ← Nat.choose_symm_add (a := j) (b := v)] at h'
      simpa [q,min_eq_right h,mul_assoc,mul_left_comm,
        mul_comm] using h'
  have sizes : j ≤ 2*q := by dsimp [q]; omega
  have sizes' : (j:ℝ)+1 ≤ 2*q+1 := by exact_mod_cast Nat.succ_le_succ sizes
  have cs : (2*(q:ℝ)+1)*(q.centralBinom:ℝ)^2 ≤ (16:ℝ)^q := by
    exact_mod_cast central_binomial_square q
  have four : (16:ℝ)^q = ((4:ℝ)^q)^2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have root := Real.sq_sqrt (by positivity : 0 ≤ (j:ℝ)+1)
  have squares := (mul_le_mul_of_nonneg_right sizes' (sq_nonneg (q.centralBinom:ℝ))).trans cs
  rw [four] at squares
  have bound : (q.centralBinom:ℝ)*Real.sqrt (j+1) ≤ 4^q := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,root]; linarith
  apply (mul_le_mul_of_nonneg_right atom (Real.sqrt_nonneg _)).trans
  rw [div_pow,one_pow]
  calc
    _ = ((q.centralBinom:ℝ)*Real.sqrt (j+1))/4^q := by ring
    _ ≤ 1 := (div_le_one (by positivity)).mpr bound

theorem density_binomial_bound (C : Finset ℕ) (ne : C.Nonempty) (pr : ∀ p ∈ C, p.Prime)
    (j v : ℕ) (size : C.card = j+1) (balance : j ≤ 2*v) (x : ℝ) (hx : 0 ≤ x) (hx1 : x ≤ 1) :
    (1/(∏ p ∈ C, (1-1/(p:ℝ)))) * (((j+v).choose j : ℝ)*x^j*(1-x)^v) ≤ 3 := by
  have den := carrier_density_sqrt C ne pr
  rw [size,Nat.cast_add,Nat.cast_one] at den
  have mass := off_center_binomial j v balance x hx hx1
  have h := mul_le_mul_of_nonneg_right den.le
    (mul_nonneg (mul_nonneg (Nat.cast_nonneg ((j+v).choose j)) (pow_nonneg hx j))
      (pow_nonneg (sub_nonneg.mpr hx1) v))
  linarith

/-- Rounding the outsider mass upward gives an integral binomial coefficient. -/
theorem inverse_race_choose (j v : ℕ) {θ Y : ℝ} (hθ : 0 < θ) (hY : 0 ≤ Y)
    (rounded : Y ≤ v*θ) :
    Carrier.invRace (Finset.range j) (fun i => ((i+1 : ℕ):ℝ)*θ) Y ≤ (j+v).choose j := by
  unfold Carrier.invRace
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Finset.prod_range_succ]
    have hstep := Nat.succ_mul_choose_eq (j+v) j
    have eqn : (((j+1+v).choose (j+1):ℕ):ℝ)*(j+1) =
        ((j+v).choose j : ℝ)*(j+v+1) := by
      rw [show j+1+v = (j+v)+1 by omega]
      exact_mod_cast hstep.symm.trans (Nat.mul_comm ..)
    have pos : 0 < ((j:ℝ)+1)*θ := by positivity
    simp only [Nat.cast_add,Nat.cast_one] at ih ⊢
    apply (mul_le_mul_of_nonneg_right ih (by positivity : 0 ≤ 1+Y/(((j:ℝ)+1)*θ))).trans
    apply le_of_mul_le_mul_right (a := (j:ℝ)+1) _ (by positivity)
    rw [eqn,mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    have scaled : (Y/(((j:ℝ)+1)*θ))*((j:ℝ)+1) ≤ v := by
      calc
        _ = Y/θ := by field_simp; ring
        _ ≤ _ := (div_le_iff₀ hθ).mpr rounded
    linarith

theorem ordinary_tail_weighted_bill (s : TailArithmetic.Slab) (hs : s ∈ TailArithmetic.ordinary)
    (C : Finset ℕ) (ne : C.Nonempty) (pr : ∀ p ∈ C, p.Prime)
    (j v : ℕ) (size : C.card = j+1) (balance : j ≤ 2*v) {θ Y : ℝ}
    (hθ : 0 < θ) (hsml : θ ≤ 1/64) (hY : 0 ≤ Y) (rounded : Y ≤ v*θ) :
    let α : ℝ := s.alpha
    let ρ := ∏ p ∈ C, (1-1/(p:ℝ))
    let L : ℝ := ((if 31/10 ≤ s.z then 3 else 1 : ℚ):ℝ)
    (1/ρ * (Carrier.invRace (Finset.range j) (fun i => ((i+1 : ℕ):ℝ)*θ) Y *
      α^j*(1-α)^v)) * (s.radius:ℝ)^(1/θ) / (L*(1-α)*(1-(TailArithmetic.err:ℝ))) ≤
      s.bill/10^9 := by
  dsimp only
  have check := of_decide_eq_true (List.all_eq_true.mp TailArithmetic.ordinary_checked s hs)
  obtain ⟨_,_,ha,ha1,hR,_,_,_⟩ := check
  have ha' : 0 ≤ (s.alpha:ℝ) := by exact_mod_cast ha.le
  have ha1' : (s.alpha:ℝ) < 1 := by exact_mod_cast ha1
  have hR' : 0 ≤ (s.radius:ℝ) := by exact_mod_cast hR.le
  apply le_trans _ (Tail.ordinary_tail_bill s hs hθ hsml)
  apply div_le_div_of_nonneg_right
  · apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hR' _)
    apply le_trans _ (density_binomial_bound C ne pr j v size balance _ ha' ha1'.le)
    apply mul_le_mul_of_nonneg_left
    · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (inverse_race_choose j v hθ hY rounded) (pow_nonneg ha' j))
        (pow_nonneg (sub_nonneg.mpr ha1'.le) v)
    · refine div_nonneg zero_le_one (Finset.prod_nonneg ?_)
      intro p hp
      exact sub_nonneg.mpr ((div_le_one (by exact_mod_cast (pr p hp).pos)).mpr
        (by exact_mod_cast (pr p hp).one_le))

  · split <;> norm_num [TailArithmetic.err] <;> linarith

end Erdos708W1.LowMass