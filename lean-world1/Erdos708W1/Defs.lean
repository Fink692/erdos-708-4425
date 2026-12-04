import Mathlib.Data.Int.CardIntervalMod
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace Erdos708W1
open Finset

def coefficient : ℚ := 177 / 40
def bound (n : ℕ) := 177 * n / 40 + Nat.primeCounting (9 * n)
def interval (a : ℤ) (M : ℕ) := Ioc a (a + M)

def CoveringStatement : Prop :=
  ∀ (M : ℕ) (a : ℤ) (A : Finset ℕ), A ⊆ Icc 2 M →
    ∃ T ⊆ interval a M, T.card ≤ bound A.card ∧
      ((∏ i ∈ A, i : ℕ) : ℤ) ∣ ∏ x ∈ T, x

structure Profile where
  primes : Finset ℕ
  prime : ∀ p ∈ primes, Nat.Prime p
  depth : ℕ → ℕ
  weight : ℕ → ℕ → ℝ
  nonneg : ∀ p i, 0 ≤ weight p i
  capped : ∀ p ∈ primes, ∑ i ∈ range (depth p), weight p i ≤ 1

noncomputable def Profile.score (P : Profile) (x : ℤ) : ℝ :=
  ∑ p ∈ P.primes, ∑ i ∈ range (P.depth p),
    if (p : ℤ) ^ (i+1) ∣ x then P.weight p i else 0

theorem interval_multiples (a : ℤ) (M d : ℕ) (hd : 0 < d) :
    M / d ≤ ((interval a M).filter (fun x => (d : ℤ) ∣ x)).card := by
  have hd' : 0 < (d : ℤ) := by exact_mod_cast hd
  have h := Int.Ioc_filter_dvd_card a (a + M) hd'
  have hf := Int.floor_le ((a : ℚ) / d)
  have hg := Int.floor_le ((M : ℚ) / d)
  have hl : ⌊(a : ℚ) / d⌋ + ⌊(M : ℚ) / d⌋ ≤ ⌊((a : ℚ) + M) / d⌋ := by
    apply Int.le_floor.mpr
    push_cast
    rw [add_div]
    exact add_le_add hf hg
  rw [Rat.floor_natCast_div_natCast, ← Int.natCast_ediv] at hl
  push_cast at h
  unfold interval
  omega

def activation (p e : ℕ) (x : ℤ) : ℤ := if (p : ℤ)^e ∣ x then 1 else 0

theorem prefix_multiples (M d : ℕ) (hd : 0 < d) :
    ((interval 0 M).filter (fun x => (d : ℤ) ∣ x)).card = M/d := by
  have h := Int.Ioc_filter_dvd_card 0 (M : ℤ) (show 0 < (d : ℤ) by exact_mod_cast hd)
  simp only [Int.cast_zero, zero_div, Int.floor_zero, sub_zero, Int.cast_natCast,
    Rat.floor_natCast_div_natCast, ← Int.natCast_ediv, max_eq_left (Int.natCast_nonneg _)] at h
  simpa [interval] using (show ((Ioc (0 : ℤ) M).filter (fun x => (d : ℤ) ∣ x)).card = M/d by omega)

theorem profile_supply (P : Profile) (a : ℤ) (M : ℕ) :
    ∑ x ∈ interval 0 M, P.score x ≤ ∑ x ∈ interval a M, P.score x := by
  unfold Profile.score
  rw [sum_comm, sum_comm (s := interval a M)]
  apply sum_le_sum
  intro p hp
  rw [sum_comm, sum_comm (s := interval a M)]
  apply sum_le_sum
  intro i _
  simp only [← sum_filter, sum_const, nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_right _ (P.nonneg p i)
  have hpos := pow_pos (P.prime p hp).pos (i+1)
  have h := (prefix_multiples M _ hpos).le.trans (interval_multiples a M _ hpos)
  push_cast at h
  exact_mod_cast h

def exactClass (C : Finset ℕ) (e : ℕ → ℕ) (x : ℤ) : ℤ :=
  ∏ p ∈ C, (activation p (e p) x - activation p (e p + 1) x)

theorem exactClass_indicator (C : Finset ℕ) (e : ℕ → ℕ) (x : ℤ) :
    exactClass C e x = if ∀ p ∈ C, (p : ℤ)^(e p) ∣ x ∧ ¬(p : ℤ)^(e p+1) ∣ x
      then 1 else 0 := by
  classical
  unfold exactClass activation
  split_ifs with h
  · apply Finset.prod_eq_one
    intro p hp
    simp [(h p hp).1,(h p hp).2]
  · push_neg at h
    obtain ⟨p,hp,hn⟩ := h
    apply Finset.prod_eq_zero hp
    by_cases lo : (p : ℤ)^(e p) ∣ x
    · simp [lo,hn lo]
    · have hi : ¬(p : ℤ)^(e p+1) ∣ x :=
        fun hh => lo (dvd_trans (pow_dvd_pow _ (Nat.le_succ _)) hh)
      simp [lo,hi]

theorem exactClass_inclusion_exclusion (C : Finset ℕ) (e : ℕ → ℕ) (I : Finset ℤ) :
    ∑ x ∈ I, exactClass C e x =
      ∑ t ∈ C.powerset, (-1 : ℤ)^t.card *
        ∑ x ∈ I, (∏ p ∈ C \ t, activation p (e p) x) *
          ∏ p ∈ t, activation p (e p + 1) x := by
  unfold exactClass
  simp_rw [Finset.prod_sub]
  rw [sum_comm]
  apply sum_congr rfl
  intro t ht
  rw [mul_sum]
  simp only [mul_assoc]

noncomputable def Profile.reciprocalMass (P : Profile) : ℝ :=
  ∑ p ∈ P.primes, ∑ i ∈ range (P.depth p), P.weight p i / (p : ℝ)^(i+1)

def ProfileHinge (P : Profile) (a : ℤ) (M : ℕ) : Prop :=
  ∑ x ∈ interval 0 M, max (P.score x - (coefficient : ℝ)) 0 ≤
    ∑ x ∈ interval a M, max (P.score x - 1) 0

end Erdos708W1
