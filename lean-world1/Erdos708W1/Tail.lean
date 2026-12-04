import Erdos708W1.Defs
import Erdos708W1.FiniteBudget
import Erdos708W1.TailArithmetic
import Mathlib.Data.Complex.ExponentialBounds
import Mathlib.Tactic

namespace Erdos708W1.Tail

theorem exponential_prefactor {z : ℝ} (hz : 31/10 ≤ z) (y : ℝ) :
    y * z ^ (-y) ≤ 1 / (Real.exp 1 * Real.log z) ∧
    1 / (Real.exp 1 * Real.log z) < 1/3 := by
  have hz0 : 0 < z := by linarith
  have hexp : Real.exp (111/100) < z := by
    rw [show (111/100 : ℝ) = 1 + 11/100 by norm_num, Real.exp_add]
    have hu := Real.exp_bound_div_one_sub_of_interval (by norm_num : (0:ℝ) ≤ 11/100)
      (by norm_num : (11:ℝ)/100 < 1)
    calc Real.exp 1 * Real.exp (11/100) ≤ Real.exp 1 * (1 / (1-11/100)) :=
           mul_le_mul_of_nonneg_left hu (Real.exp_pos _).le
         _ < z := by linarith [Real.exp_one_lt_d9]
  have hl := Real.lt_log_iff_exp_lt hz0 |>.mpr hexp
  have hd : 0 < Real.exp 1 * Real.log z := mul_pos (Real.exp_pos _) (by linarith)
  constructor
  · rw [Real.rpow_def_of_pos hz0, le_div_iff₀ hd]
    have he := Real.add_one_le_exp (Real.log z * y - 1)
    have hp := mul_le_mul_of_nonneg_right he
      (show 0 ≤ Real.exp (Real.log z * -y) * Real.exp 1 by positivity)
    rw [← mul_assoc, ← Real.exp_add, ← Real.exp_add] at hp
    ring_nf at hp ⊢
    simpa using hp
  · rw [div_lt_div_iff₀ hd (by norm_num)]
    nlinarith [mul_le_mul_of_nonneg_left hl.le (Real.exp_pos 1).le, Real.exp_one_gt_d9]

/-- The compiled bucket bills are the exact projections of the checked tail tables. -/
theorem bills_match :
    FiniteBudget.buckets.map (fun b => (b.tail, b.anchorTail)) =
      (((0,0) :: TailArithmetic.anchor.map (fun s => (s.lo,s.bill))).map fun (lo, bill) =>
        ((TailArithmetic.ordinary.filter fun s => lo < s.right).map (·.bill), bill)) := by
  decide +kernel

theorem ordinary_cutoff {R θ : ℝ} (hR : 0 < R) (h1 : R < 1)
    (hθ : 0 < θ) (hsmall : θ ≤ 1/64) : R^(1/θ) ≤ R^64 := by
  have h : (64 : ℝ) ≤ 1/θ := (le_div_iff₀ hθ).mpr (by linarith)
  exact (Real.rpow_le_rpow_of_exponent_ge hR h1.le h).trans_eq (Real.rpow_natCast R 64)

/-- Total charge for any sequence of inverse scales at least n + pitch*j. -/
theorem geometric_tail {R : ℝ} {n pitch : ℕ} (hR : 0 < R) (h1 : R < 1)
    (hp : 0 < pitch) (scale : ℕ → ℝ)
    (hs : ∀ j, ((n+pitch*j : ℕ) : ℝ) ≤ scale j) :
    ∑' j, R^(scale j) ≤ R^n / (1-R^pitch) := by
  have hq : R^pitch < 1 := pow_lt_one₀ hR.le h1 hp.ne'
  have hg := (summable_geometric_of_lt_one (pow_nonneg hR.le pitch) hq).mul_left (R^n)
  have bound (j : ℕ) : R^(scale j) ≤ R^n * (R^pitch)^j := by
    simpa only [Real.rpow_natCast, pow_add, pow_mul] using
      Real.rpow_le_rpow_of_exponent_ge hR h1.le (hs j)
  have hf := Summable.of_nonneg_of_le (fun j => (Real.rpow_pos_of_pos hR (scale j)).le) bound hg
  apply (hf.tsum_le_tsum bound hg).trans_eq
  rw [tsum_mul_left, tsum_geometric_of_lt_one (pow_nonneg hR.le _) hq, div_eq_mul_inv]

/-- Exponential Taylor majorant used by both tail tables, with first omitted
term of degree N and ratio bounded by x/(N+1). -/
theorem exp_upper (N : ℕ) {x : ℝ} (hx : 0 ≤ x) (hxN : x < N+1) :
    Real.exp x ≤ (∑ j ∈ Finset.range N, x^j / j.factorial) +
      x^N / N.factorial / (1-x/(N+1)) := by
  let f := fun j : ℕ => x^j / j.factorial
  let q : ℝ := x/(N+1)
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have h1 : q < 1 := (div_lt_one (by positivity)).mpr hxN
  have hsum : HasSum f (Real.exp x) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp ℝ x
  have step (j : ℕ) : f (j+1) = f j * (x/(j+1)) := by
    simp [f, pow_succ, Nat.factorial_succ, mul_div_mul_comm, mul_comm]
    ring
  have bound (j : ℕ) : f (j+N) ≤ f N * q^j := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [show j+1+N = (j+N)+1 by omega, step, pow_succ, ← mul_assoc]
      apply mul_le_mul ih _ (by positivity) (by dsimp [f]; positivity)
      exact div_le_div_of_nonneg_left hx (by positivity) (by push_cast; linarith)
  have htail := (summable_nat_add_iff N).mpr hsum.summable
  have hg := (summable_geometric_of_lt_one hq h1).mul_left (f N)
  have h := htail.tsum_le_tsum bound hg
  rw [tsum_mul_left, tsum_geometric_of_lt_one hq h1, ← div_eq_mul_inv] at h
  rw [← hsum.tsum_eq, ← hsum.summable.sum_add_tsum_nat_add N]
  exact add_le_add_left h _

theorem exp_le_table_taylor (n : ℕ) (x : ℚ) (hx : 0 ≤ x) (hn : x < n+2) :
    Real.exp x ≤ (TailArithmetic.taylor x n : ℝ) := by
  have hn' : (x:ℝ) < n+2 := by exact_mod_cast hn
  have h := exp_upper (n+1) (show (0:ℝ) ≤ x by exact_mod_cast hx)
    (by push_cast; linarith)
  unfold TailArithmetic.taylor
  push_cast at h ⊢
  convert h using 1
  ring_nf

open TailArithmetic

/-- Recover a real exponential inequality from the directed rational rounding
used by both the ordinary and anchor certificates. -/
theorem radius_of_powers {m : ℕ} (hm : m ≠ 0) {x R z p D K V : ℚ}
    (hR : 0 ≤ R) (hz : 1 ≤ z) (hp : 0 < p) (hp1 : p < 1) (hD : 0 ≤ D)
    {U : ℚ} (hU : Real.exp x ≤ U)
    (h : U^m ≤ R^m*z^⌊m*D⌋.toNat*p^⌈m*K⌉.toNat*(1-p)^⌈m*V⌉.toNat) :
    Real.exp x ≤ (R:ℝ) * (z:ℝ)^(D:ℝ) * (p:ℝ)^(K:ℝ) * (1-(p:ℝ))^(V:ℝ) := by
  have hp' : (0:ℝ) < p := by exact_mod_cast hp
  have hp1' : (p:ℝ) < 1 := by exact_mod_cast hp1
  have hz' : (1:ℝ) ≤ z := by exact_mod_cast hz
  have hR' : (0:ℝ) ≤ R := by exact_mod_cast hR
  have unit {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) (s : ℚ) :
      a^⌈(m:ℚ)*s⌉.toNat ≤ (a^(s:ℝ))^m := by
    have hcs : (m:ℚ)*s ≤ (⌈(m:ℚ)*s⌉.toNat : ℚ) :=
      (Int.le_ceil _).trans (by exact_mod_cast Int.self_le_toNat _)
    rw [← Real.rpow_natCast a, ← Real.rpow_natCast (a^(s:ℝ)), ← Real.rpow_mul ha.le]
    apply Real.rpow_le_rpow_of_exponent_ge ha ha1
    rw [mul_comm]
    exact_mod_cast hcs
  have hfloor : (⌊(m:ℚ)*D⌋.toNat : ℚ) ≤ m*D := by
    exact_mod_cast Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) hD)
  have hlarge : (z:ℝ)^⌊(m:ℚ)*D⌋.toNat ≤ ((z:ℝ)^(D:ℝ))^m := by
    rw [← Real.rpow_natCast (z:ℝ), ← Real.rpow_natCast ((z:ℝ)^(D:ℝ)),
      ← Real.rpow_mul (by linarith : (0:ℝ) ≤ z)]
    apply Real.rpow_le_rpow_of_exponent_le hz'
    rw [mul_comm (D:ℝ)]
    exact_mod_cast hfloor
  have hcomp : 0 < 1-(p:ℝ) := sub_pos.mpr hp1'
  have hz0 : 0 < (z:ℝ) := by linarith
  apply le_of_pow_le_pow_left₀ hm (by positivity)
  simp only [mul_pow]
  apply (pow_le_pow_left₀ (Real.exp_pos _).le hU m).trans
  have hh : (U:ℝ)^m ≤ (R:ℝ)^m*(z:ℝ)^⌊(m:ℚ)*D⌋.toNat*(p:ℝ)^⌈(m:ℚ)*K⌉.toNat*
      (1-(p:ℝ))^⌈(m:ℚ)*V⌉.toNat := by exact_mod_cast h
  apply hh.trans
  have hk := unit hp' hp1'.le K
  have hv := unit hcomp (by linarith) V
  gcongr

def slabD (s : Slab) := threshold-1-eta-max (6/25) s.right
def slabK (s : Slab) := 1+eta-max 0 (s.left-1/64)

theorem ordinary_radius (s : Slab) (hs : s ∈ ordinary) :
    Real.exp (((s.z-1)*mass : ℚ) : ℝ) ≤
      (s.radius:ℝ)*(s.z:ℝ)^(slabD s:ℝ)*(s.alpha:ℝ)^(slabK s:ℝ)*
        (1-(s.alpha:ℝ))^(conditional err:ℝ) := by
  have h := List.all_eq_true.mp ordinary_checked s hs
  have hc := of_decide_eq_true h
  obtain ⟨hz,hx,hp,hp1,hR,_,hT,hpow,_⟩ := hc
  have hd : ordinary.all (fun t => decide (0 ≤ slabD t)) = true := by decide +kernel
  apply radius_of_powers (m := 1024) (by decide) hR.le (by linarith) hp hp1
    (of_decide_eq_true (List.all_eq_true.mp hd s hs)) _ hpow
  exact (exp_le_table_taylor 24 _ (mul_nonneg (by linarith) (by norm_num [mass]))
    (by norm_num at hx ⊢; linarith)).trans (by exact_mod_cast hT)

def anchorD (s : AnchorRow) := threshold-s.hi-1-eta
def anchorE (s : AnchorRow) := 1+eta-s.lo
def anchorErr (s : AnchorRow) : ℚ :=
  max err (12/(⌊(anchorD s-anchorE s)/s.tau⌋.toNat-2+3).factorial)

theorem anchor_radius (s : AnchorRow) (hs : s ∈ anchor) :
    Real.exp ((2*mass : ℚ) : ℝ) ≤
      (s.radius:ℝ)*(3:ℝ)^(anchorD s:ℝ)*(s.alpha:ℝ)^(anchorE s:ℝ)*
        (1-(s.alpha:ℝ))^((conditional (anchorErr s)/(9/10) : ℚ):ℝ) := by
  have h := List.all_eq_true.mp anchor_checked s hs
  have hc := of_decide_eq_true h
  obtain ⟨_,_,_,_,hp,hp1,hR,_,hpow,_⟩ := hc
  have hd : anchor.all (fun t => decide (0 ≤ anchorD t)) = true := by decide +kernel
  apply radius_of_powers (m := 200) (z := 3) (U := taylor (2*mass) 20)
    (by decide) hR.le (by norm_num) hp hp1 (of_decide_eq_true (List.all_eq_true.mp hd s hs))
    (exp_le_table_taylor 20 _ (by norm_num [mass]) (by norm_num [mass]))
  let e := anchorErr s
  let A := s.alpha^⌈200*anchorE s⌉.toNat
  let B := (1-s.alpha)^⌈200*conditional e/(9/10)⌉.toNat
  let Z := (3:ℚ)^⌊200*anchorD s⌋.toNat
  change _ < s.radius^200*A*B*Z at hpow
  rw [← mul_div_assoc]
  change _ ≤ s.radius^200*Z*A*B
  exact hpow.le.trans_eq (by ac_rfl)

/-- At any fine ordinary scale the contracted expression fits the stored bill. -/
theorem ordinary_tail_bill (s : Slab) (hs : s ∈ ordinary) {θ : ℝ}
    (hθ : 0 < θ) (hsmall : θ ≤ 1/64) :
    3 * (s.radius:ℝ)^(1/θ) /
      (((if 31/10 ≤ s.z then 3 else 1 : ℚ):ℝ)*(1-(s.alpha:ℝ))*(1-(err:ℝ))) ≤
      s.bill/10^9 := by
  have h := of_decide_eq_true (List.all_eq_true.mp ordinary_checked s hs)
  obtain ⟨_,_,_,hp1,hr,hr1,_,_,hb⟩ := h
  let L : ℚ := if 31/10 ≤ s.z then 3 else 1
  have hL : 0 < L := by dsimp [L]; split <;> norm_num
  have he : (0:ℝ) < 1-(err:ℝ) := by norm_num [err]
  have hp : 0 < 1-(s.alpha:ℝ) := by exact_mod_cast sub_pos.mpr hp1
  have hc := ordinary_cutoff (R := (s.radius:ℝ)) (by exact_mod_cast hr)
    (by exact_mod_cast hr1) hθ hsmall
  change 3*_/((L:ℝ)*_*_) ≤ _
  apply (div_le_div_iff₀ (mul_pos (mul_pos (by exact_mod_cast hL) hp) he) (by norm_num)).mpr
  change _ ≤ (s.bill:ℚ)*L*(1-s.alpha)*(1-err) at hb
  have hb' : 3*10^9*(s.radius:ℝ)^64 ≤ s.bill*(L:ℝ)*(1-(s.alpha:ℝ))*(1-(err:ℝ)) := by
    exact_mod_cast hb
  nlinarith

def edge (s : AnchorRow) := s.tau * (9/10 : ℚ)^s.bands

/-- Sum over all smaller bands, starting at the actual edge in the witness. -/
theorem anchor_tail_bill (s : AnchorRow) (hs : s ∈ anchor) :
    (∑' j : ℕ, (s.radius:ℝ)^((1/(edge s:ℝ))*(10/9:ℝ)^j)) /
      ((s.alpha:ℝ)*(eta:ℝ)*(1-(anchorErr s:ℝ))) ≤ s.bill/10^9 := by
  have h := of_decide_eq_true (List.all_eq_true.mp anchor_checked s hs)
  obtain ⟨_,he,_,hpitch,ha,_,hR,h1,_,hb⟩ := h
  let n := ⌊1/edge s⌋.toNat
  let pitch := ⌊(n:ℚ)*(1/(9/10)-1)⌋.toNat
  have edges : anchor.all (fun t => decide (0 < edge t)) = true := by decide +kernel
  have hed : 0 < edge s := of_decide_eq_true (List.all_eq_true.mp edges s hs)
  have hn : (n:ℚ) ≤ 1/edge s := Nat.floor_le (by positivity)
  have hp : (pitch:ℚ) ≤ n*(1/(9/10)-1) := Nat.floor_le (mul_nonneg (by positivity) (by norm_num))
  have hed' : (0:ℝ) < edge s := by exact_mod_cast hed
  have hn' : (n:ℝ) ≤ 1/(edge s:ℝ) := by exact_mod_cast hn
  have hp' : (pitch:ℝ) ≤ n*(1/(9/10)-1) := by
    have hc := (Rat.cast_le (K := ℝ)).mpr hp
    push_cast at hc
    exact hc
  have hr : 0 < (s.radius:ℝ) := by exact_mod_cast hR
  have hr1 : (s.radius:ℝ) < 1 := by exact_mod_cast h1
  have hh := geometric_tail (n := n) (pitch := pitch) hr hr1 hpitch
    (fun j => (1/(edge s:ℝ))*(10/9:ℝ)^j) (by
      intro j
      push_cast
      have hber := one_add_mul_le_pow (by norm_num : (-2:ℝ) ≤ 1/9) j
      norm_num at hber
      have ht := mul_le_mul_of_nonneg_left hber (show (0:ℝ) ≤ n by positivity)
      have hu := mul_le_mul_of_nonneg_right hn' (show (0:ℝ) ≤ (10/9)^j by positivity)
      have hv := mul_le_mul_of_nonneg_right hp' (show (0:ℝ) ≤ j by positivity)
      nlinarith)
  have hq := sub_pos.mpr (pow_lt_one₀ hr.le hr1 (show pitch ≠ 0 from Nat.ne_of_gt hpitch))
  have ha' : (0:ℝ) < s.alpha := by exact_mod_cast ha
  have he' : (0:ℝ) < 1-(anchorErr s:ℝ) := by exact_mod_cast sub_pos.mpr he
  have hh' := (le_div_iff₀ hq).mp hh
  have hb' : (10:ℝ)^9*(s.radius:ℝ)^n ≤
      s.bill*(1-(s.radius:ℝ)^pitch)*(s.alpha:ℝ)*(eta:ℝ)*(1-(anchorErr s:ℝ)) := by exact_mod_cast hb
  apply (div_le_div_iff₀ (mul_pos (mul_pos ha' (by norm_num [eta])) he') (by norm_num)).mpr
  apply (mul_le_mul_right hq).mp
  nlinarith

end Erdos708W1.Tail
