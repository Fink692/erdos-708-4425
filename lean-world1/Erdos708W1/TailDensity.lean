import Erdos708W1.LowMass
import Mathlib.Data.Nat.Choose.Central

namespace Erdos708W1.LowMass
open Finset

theorem odd_prime_index_bound (i : ℕ) : 2*i+1 ≤ Nat.nth Nat.Prime i := by
  cases i with
  | zero => simp
  | succ i =>
    induction i with
    | zero => simp
    | succ i ih =>
      have h := Nat.nth_strictMono Nat.infinite_setOf_prime (Nat.lt_succ_self (i+1))
      have odd (k : ℕ) : Odd (Nat.nth Nat.Prime (k+1)) :=
        (Nat.prime_nth_prime _).odd_of_ne_two (by have := Nat.add_two_le_nth_prime (k+1); omega)
      obtain ⟨a,ha⟩ := odd i
      obtain ⟨b,hb⟩ := odd (i+1)
      change Nat.nth Nat.Prime (i+1) < Nat.nth Nat.Prime (i+1+1) at h
      omega

/-- A square-root Euler loss from the odd-prime gaps. -/
theorem densityProduct_sq (h : ℕ) :
    1 ≤ (8*(h:ℝ)+4) * (densityProduct 0 (h+1))^2 := by
  induction h with
  | zero => norm_num [densityProduct,primeAt]
  | succ h ih =>
    let x : ℝ := (h:ℝ)+1
    have hx : 1 ≤ x := by dsimp [x]; linarith [Nat.cast_nonneg (α := ℝ) h]
    have prime : 2*x+1 ≤ primeAt (h+1) := by
      dsimp [x,primeAt]; exact_mod_cast odd_prime_index_bound (h+1)
    have pd : 0 < 2*x+1 := by linarith
    have loss : 2*x/(2*x+1) ≤ 1-1/primeAt (h+1) := by
      have inv := one_div_le_one_div_of_le pd prime
      have eqn : 2*x/(2*x+1) = 1-1/(2*x+1) := by field_simp
      linarith
    let d := densityProduct 0 (h+1)
    have h0 : 1 ≤ (8*x-4)*d^2 := by dsimp [x,d]; linarith
    have scale : 8*x-4 ≤ (8*x+4)*(2*x/(2*x+1))^2 := by
      rw [div_pow,← mul_div_assoc,le_div_iff₀ (sq_pos_of_pos pd)]
      nlinarith
    have factor := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity : 0 ≤ 2*x/(2*x+1)) loss 2)
      (by linarith : 0 ≤ 8*x+4)
    have final := h0.trans (mul_le_mul_of_nonneg_right (scale.trans factor) (sq_nonneg d))
    have step : densityProduct 0 (h+1+1) = d * (1-1/primeAt (h+1)) := by
      simp [d,densityProduct,prod_range_succ]
    rw [step]
    push_cast
    dsimp [x] at final
    nlinarith only [final]

theorem carrier_density_sqrt (C : Finset ℕ) (ne : C.Nonempty) (pr : ∀ p ∈ C, p.Prime) :
    1/(∏ p ∈ C, (1-1/(p:ℝ))) < 3*Real.sqrt C.card := by
  have ex := prime_exchange C ∅ (by simp) (by simpa using pr)
  simp [exchangeBound] at ex
  obtain ⟨h,hh⟩ := Nat.exists_eq_succ_of_ne_zero ne.card_pos.ne'
  have ds := densityProduct_sq h
  have dp := densityProduct_lower 0 C.card
  have pos : 0 < densityProduct 0 C.card := (by positivity : 0 < 1/((C.card:ℝ)+1)).trans_le dp
  simp only [one_div] at *
  apply lt_of_le_of_lt (inv_anti₀ pos ex)
  rw [← one_div]
  rw [div_lt_iff₀ pos]
  have sq := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) C.card)
  rw [show h+1 = C.card from hh.symm] at ds
  have hh' : (C.card:ℝ) = h+1 := by exact_mod_cast hh
  nlinarith [mul_self_nonneg (3*Real.sqrt C.card * densityProduct 0 C.card - 1),
    mul_pos (Real.sqrt_pos_of_pos (Nat.cast_pos.mpr ne.card_pos)) pos,
    mul_pos (by linarith [Nat.cast_nonneg (α := ℝ) h] : 0 < 9*(C.card:ℝ)-(8*h+4))
      (sq_pos_of_pos pos),
    show (3*Real.sqrt C.card * densityProduct 0 C.card)^2 =
      9*(C.card:ℝ)*(densityProduct 0 C.card)^2 by rw [mul_pow,mul_pow,sq]; ring]

theorem central_binomial_square (n : ℕ) : (2*n+1)*n.centralBinom^2 ≤ 16^n := by
  induction n with
  | zero => decide
  | succ n ih =>
    have pos : 0 < (n+1)^2 := by positivity
    apply Nat.le_of_mul_le_mul_left (c := (n+1)^2) _ pos
    calc
      _ = (2*(n+1)+1)*((n+1)*(n+1).centralBinom)^2 := by ring
      _ = ((2*n+3)*4*(2*n+1))*((2*n+1)*n.centralBinom^2) := by
        rw [Nat.succ_mul_centralBinom_succ]; ring
      _ ≤ (16*(n+1)^2)*16^n := Nat.mul_le_mul (by nlinarith) ih
      _ = _ := by rw [pow_succ]; ring

end Erdos708W1.LowMass