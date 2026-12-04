import Erdos708W1.HighMass
import Erdos708W1.Tail
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic

namespace Erdos708W1.LowMass
open Finset

/-- Generating product on a prefix, retaining an auxiliary divisibility constraint. -/
theorem exterior_product (P : Profile) (N : ℕ) (S : Finset ℕ) (pr : ∀ p ∈ S, p.Prime)
    {z : ℝ} (hz : 0 ≤ z) (d : ℕ) (hd : 0 < d) (cop : ∀ p ∈ S, d.Coprime p) :
    ∑ x ∈ multiples N d, ∏ p ∈ S, (1 + z * component P x p) ≤
      ((N:ℝ)/d) * ∏ p ∈ S, (1 + z * baseMass P p) := by
  classical
  induction S using Finset.induction_on generalizing d with
  | empty =>
    have h : (multiples N d).card = N/d := by
      simpa [multiples, Int.natCast_dvd] using prefix_multiples N d hd
    simp only [prod_empty, sum_const, nsmul_eq_mul, mul_one, h]
    exact (le_div_iff₀ (by exact_mod_cast hd : (0:ℝ)<d)).mpr (by exact_mod_cast Nat.div_mul_le_self N d)
  | @insert p S hp ih =>
    have pp := pr p (mem_insert_self _ _)
    have primes : ∀ i ∈ S, Nat.Prime i := fun i hi => pr i (mem_insert_of_mem hi)
    have rem := ih primes d hd (fun i hi => cop i (mem_insert_of_mem hi))
    let F := fun x => ∏ j ∈ S, (1 + z * component P x j)
    let B := ∏ j ∈ S, (1 + z * baseMass P j)
    have term (i : ℕ) : ∑ x ∈ multiples N d, (if p^(i+1) ∣ x.natAbs then P.weight p i else 0) * F x
        ≤ (P.weight p i/(p:ℝ)^(i+1))*((N:ℝ)/d*B) := by
      let q := p^(i+1)
      have cp := (cop p (mem_insert_self _ _)).pow_right (i+1)
      have eq : (multiples N d).filter (fun x => q ∣ x.natAbs) = multiples N (d*q) := by
        ext x
        simp only [multiples,mem_filter]
        constructor
        · rintro ⟨⟨hx,hdx⟩,hqx⟩
          exact ⟨hx,cp.mul_dvd_of_dvd_of_dvd hdx hqx⟩
        · rintro ⟨hx,hx'⟩
          exact ⟨⟨hx,(dvd_mul_right _ _).trans hx'⟩,(dvd_mul_left _ _).trans hx'⟩
      have step := ih primes (d*q) (Nat.mul_pos hd (pow_pos pp.pos _)) (fun j hj =>
        Nat.coprime_mul_iff_left.mpr ⟨cop j (mem_insert_of_mem hj),
          ((Nat.coprime_primes pp (primes j hj)).mpr (fun h => hp (h ▸ hj))).pow_left _⟩)
      simp_rw [ite_mul,zero_mul]
      rw [← sum_filter, eq, ← mul_sum]
      apply (mul_le_mul_of_nonneg_left step (P.nonneg p i)).trans_eq
      simp [B,q,div_eq_mul_inv,mul_assoc,mul_comm,mul_left_comm]
    have wt : ∑ x ∈ multiples N d, component P x p * F x ≤ baseMass P p * ((N:ℝ)/d*B) := by
      simp only [component,baseMass,sum_mul]
      rw [sum_comm]
      exact sum_le_sum (fun i _ => term i)
    simp only [prod_insert hp,add_mul,one_mul,mul_add]
    simp_rw [mul_assoc, sum_add_distrib, ← mul_sum]
    change _ ≤ (N:ℝ)/d * B + _
    apply add_le_add rem
    exact (mul_le_mul_of_nonneg_left wt hz).trans_eq (by ring)

/-- Exponential moment after dropping the source coprimality condition. -/
theorem exterior_chernoff (P : Profile) (N : ℕ) (S : Finset ℕ)
    (pr : ∀ p ∈ S, p.Prime) {z : ℝ} (hz : 1 ≤ z)
    (cap : ∀ x ∈ interval 0 N, ∀ p ∈ S, component P x p ≤ 1) :
    ∑ x ∈ interval 0 N, z ^ (∑ p ∈ S, component P x p) ≤
      N * Real.exp ((z-1) * ∑ p ∈ S, baseMass P p) := by
  have zp : 0 < z := lt_of_lt_of_le zero_lt_one hz
  have h := exterior_product P N S pr (sub_nonneg.mpr hz) 1 (by decide) (by simp)
  simp [multiples] at h
  apply le_trans _ (le_trans h _)
  · apply sum_le_sum
    intro x hx
    rw [Real.rpow_sum_of_pos zp]
    apply prod_le_prod (fun _ _ => (Real.rpow_pos_of_pos zp _).le)
    intro p hp
    have hn : 0 ≤ component P x p := sum_nonneg (fun i _ => by split_ifs <;> simp_all [P.nonneg])
    simpa only [show 1 + (z-1) = z by ring, mul_comm (component P x p)] using rpow_one_add_le_one_add_mul_self (s := z-1) (by linarith) hn (cap x hx p hp)
  · apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    rw [mul_sum,Real.exp_sum]
    apply prod_le_prod
    · intro p _
      have nn : 0 ≤ baseMass P p := sum_nonneg fun i _ => div_nonneg (P.nonneg p i) (by positivity)
      exact add_nonneg zero_le_one (mul_nonneg (sub_nonneg.mpr hz) nn)
    · intro p _
      linarith [Real.add_one_le_exp ((z-1)*baseMass P p)]

/-- The prefactor for a positive-part Chernoff charge at every permitted base. -/
theorem chernoff_prefactor {z : ℝ} (hz : 2 ≤ z) (y : ℝ) :
    y * z ^ (-y) ≤ (if 31/10 ≤ z then 1/3 else 1) := by
  split_ifs with h
  · exact (Tail.exponential_prefactor h y).1.trans (Tail.exponential_prefactor h y).2.le
  · have hl := (Real.log_le_log (by norm_num : (0:ℝ)<2) hz)
    have hl' : 1/2 ≤ Real.log z := by linarith [Real.log_two_gt_d9]
    have he : 2 ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have hd : 1 ≤ Real.exp 1 * Real.log z := by nlinarith [mul_le_mul he hl' (by norm_num) (Real.exp_pos 1).le]
    have hp := Real.exp_one_mul_le_exp (x := Real.log z*y)
    rw [Real.rpow_def_of_pos (by linarith : 0 < z),mul_neg,Real.exp_neg,← div_eq_mul_inv,
      div_le_iff₀ (Real.exp_pos _),one_mul]
    by_cases hy : 0 ≤ y
    · nlinarith [mul_le_mul_of_nonneg_right hd hy]
    · exact (le_of_not_ge hy).trans (Real.exp_pos _).le

theorem exterior_charge (P : Profile) (N : ℕ) (S : Finset ℕ)
    (pr : ∀ p ∈ S, p.Prime) {z u a ρ : ℝ} (hz : 2 ≤ z) (hu : 0 < u) (hr : 0 < ρ)
    (hn : 0 < N) (X : Finset ℤ) (sub : X ⊆ interval 0 N)
    (cap : ∀ x ∈ interval 0 N, ∀ p ∈ S, component P x p ≤ 1)
    (fee : ℤ → ℝ) (charge : ∀ x ∈ X, fee x ≤ u*((∑ p ∈ S, component P x p)-a)) :
    (∑ x ∈ X, fee x)/(N*ρ) ≤ u/ρ * (if 31/10 ≤ z then 1/3 else 1) * z^(-a) *
      Real.exp ((z-1)*(∑ p ∈ S, baseMass P p)) := by
  let L : ℝ := if 31/10 ≤ z then 1/3 else 1
  have hL : 0 ≤ L := by unfold L; split_ifs <;> norm_num
  have zp : 0 < z := by linarith
  let W := fun x => ∑ p ∈ S, component P x p
  let K := u*L*z^(-a)
  have hK : 0 ≤ K := mul_nonneg (mul_nonneg hu.le hL) (Real.rpow_pos_of_pos zp _).le
  have per (x : ℤ) (hx : x ∈ X) : fee x ≤ K*z^(W x) := by
    have h := chernoff_prefactor hz (W x-a)
    rw [Real.rpow_neg zp.le,← div_eq_mul_inv,div_le_iff₀ (Real.rpow_pos_of_pos zp _)] at h
    apply (charge x hx).trans ((mul_le_mul_of_nonneg_left h hu.le).trans_eq ?_)
    dsimp only [K,L]
    rw [sub_eq_add_neg, Real.rpow_add zp]; ring
  have sumW := sum_le_sum_of_subset_of_nonneg (f := fun x => z^(W x)) sub
    (fun x _ _ => (Real.rpow_pos_of_pos zp _).le)
  have hb := (sum_le_sum per).trans_eq (mul_sum X _ _).symm
  have ext := exterior_chernoff P N S pr (by linarith : 1 ≤ z) cap
  have est := hb.trans (mul_le_mul_of_nonneg_left (sumW.trans ext) hK)
  apply (div_le_iff₀ (mul_pos (by exact_mod_cast hn) hr)).mpr
  apply est.trans_eq
  dsimp [K,L]
  field_simp
  ring

end Erdos708W1.LowMass
