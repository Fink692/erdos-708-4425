import Erdos708W1.HighMass
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Analysis.NormedSpace.HahnBanach.Separation
import Mathlib.Data.Int.AbsoluteValue

open Finset
namespace Erdos708W1

noncomputable def excess (c x : ℝ) := max (x-c) 0

/-- Transfer a hinge through a nonnegative residual supported on saturated target sites. -/
theorem transfer_hinge {ι : Type*} (P T : Finset ι) (S D : ι → ℝ) (c : ℝ)
    (nonneg : ∀ x, 0 ≤ D x)
    (active : ∀ x ∈ T, 0 < D x → 1 ≤ S x)
    (mass : ∑ x ∈ P, D x ≤ ∑ x ∈ T, D x)
    (hinge : ∑ x ∈ P, excess c (S x) ≤ ∑ x ∈ T, excess 1 (S x)) :
    ∑ x ∈ P, excess c (S x + D x) ≤ ∑ x ∈ T, excess 1 (S x + D x) := by
  have source (x : ι) : excess c (S x + D x) ≤ excess c (S x) + D x := by
    unfold excess
    apply max_le
    · linarith [le_max_left (S x - c) 0]
    · linarith [le_max_right (S x - c) 0, nonneg x]
  have target (x : ι) (hx : x ∈ T) : excess 1 (S x + D x) = excess 1 (S x) + D x := by
    by_cases h : 0 < D x
    · have := active x hx h
      unfold excess
      rw [max_eq_left (by linarith), max_eq_left (by linarith)]
      ring
    · have : D x = 0 := by linarith [nonneg x]
      simp [this]
  calc
    _ ≤ ∑ x ∈ P, (excess c (S x) + D x) := sum_le_sum fun x _ => source x
    _ = _ := sum_add_distrib
    _ ≤ (∑ x ∈ T, excess 1 (S x)) + ∑ x ∈ T, D x := add_le_add hinge mass
    _ = _ := by rw [← sum_add_distrib]; exact sum_congr rfl fun x hx => (target x hx).symm

theorem restoration_budget (n r : ℕ) (hr : r ≤ n) :
    177 * (n-r) / 40 + Nat.primeCounting (9*n) + 2*r ≤ bound n := by
  unfold bound
  omega

theorem fresh_multiple (a : ℤ) (M d : ℕ) (hd : 0 < d) (used : Finset ℤ)
    (room : used.card < M / d) :
    ∃ x ∈ interval a M, (d : ℤ) ∣ x ∧ x ∉ used := by
  classical
  obtain ⟨x, hx, fresh⟩ := Finset.exists_mem_not_mem_of_card_lt_card
    (room.trans_le (interval_multiples a M d hd))
  exact ⟨x, (mem_filter.mp hx).1, (mem_filter.mp hx).2, fresh⟩

/-- For one base, assign distinct sites to all requested powers in the shifted interval. -/
theorem match_powers {ι : Type*} [Finite ι] (p M : ℕ) (hp : 0 < p) (a : ℤ)
    (input : ι → ℤ) (inj : Function.Injective input)
    (loc : ∀ i, input i ∈ interval 0 M) (e : ι → ℕ)
    (divides : ∀ i, (p : ℤ)^(e i) ∣ input i) :
    ∃ f : ι → ℤ, Function.Injective f ∧
      ∀ i, f i ∈ interval a M ∧ (p : ℤ)^(e i) ∣ f i := by
  classical
  let t := fun i => (interval a M).filter (fun x => (p : ℤ)^(e i) ∣ x)
  suffices hall : ∀ s : Finset ι, s.card ≤ (s.biUnion t).card by
    obtain ⟨f, hf, h⟩ := (all_card_le_biUnion_card_iff_existsInjective' t).mp hall
    exact ⟨f, hf, fun i => mem_filter.mp (h i)⟩
  intro s
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp
  obtain ⟨i, hi, hmin⟩ := s.exists_min_image e hs
  let d := p^(e i)
  have hd : 0 < d := pow_pos hp _
  have hcount := prefix_multiples M d hd
  simp only [interval, zero_add] at hcount
  have hsrc : s.card ≤ ((Finset.Ioc (0 : ℤ) M).filter (fun x => (d : ℤ) ∣ x)).card := by
    apply card_le_card_of_injOn input
    · intro k hk
      exact mem_filter.mpr ⟨by simpa [interval] using loc k, by
        simpa [d] using dvd_trans (pow_dvd_pow (p : ℤ) (hmin k hk)) (divides k)⟩
    · exact inj.injOn
  have hsd : s.card ≤ M / d := by omega
  apply (hsd.trans (interval_multiples a M d hd)).trans
  apply card_le_card
  intro x hx
  exact mem_biUnion.mpr ⟨i, hi, by simpa [t, d] using hx⟩

theorem primeCounting_nine (n : ℕ) (hn : 0 < n) :
    Nat.primeCounting (9*n) ≤ (9*n-1)/2 := by
  by_cases small : n ≤ 4
  · interval_cases n <;> decide
  have h := Nat.primeCounting'_add_le (a := 6) (k := 9) (by decide) (by decide) (9*n-8)
  have ht : Nat.totient 6 = 2 := by decide
  have hc : Nat.primeCounting' 9 = 4 := by decide
  rw [ht, hc, show 9+(9*n-8) = 9*n+1 by omega] at h
  unfold Nat.primeCounting
  omega

theorem budget_lt_nine (n : ℕ) (hn : 0 < n) : bound n < 9*n := by
  have := primeCounting_nine n hn
  unfold bound
  omega
/-- Clamping one dual coordinate to one increases the dual objective. -/
theorem clamp_price {ι : Type*} (T : Finset ι) (v : ι → ℕ) (other : ι → ℝ)
    (d z : ℝ) (hz : 1 ≤ z) (ho : ∀ x ∈ T, 0 ≤ other x)
    (hd : d ≤ ∑ x ∈ T, (v x : ℝ)) :
    z*d - (∑ x ∈ T, excess 1 (other x + z*v x)) ≤
      d - ∑ x ∈ T, excess 1 (other x + v x) := by
  have eq (x) (hx : x ∈ T) : excess 1 (other x + z*v x) =
      excess 1 (other x + v x) + (z-1)*v x := by
    by_cases h : v x = 0
    · simp [h]
    · have hv : (1 : ℝ) ≤ v x := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h
      have hzv := mul_le_mul_of_nonneg_right hz (show 0 ≤ (v x : ℝ) by positivity)
      unfold excess
      rw [max_eq_left (by linarith [ho x hx]), max_eq_left (by linarith [ho x hx])]
      ring
  rw [sum_congr rfl eq, sum_add_distrib, ← mul_sum]
  nlinarith [mul_le_mul_of_nonneg_left hd (sub_nonneg.mpr hz)]

/-- Rounding the positive coordinates of a cube point consumes at most one
additional site per strictly fractional coordinate. -/
theorem rounded_card {ι : Type*} (T : Finset ι) (l : ι → ℝ) (b rows : ℕ)
    (cube : ∀ x ∈ T, 0 ≤ l x ∧ l x ≤ 1)
    (cost : ∑ x ∈ T, l x < (b : ℝ)+1)
    (fractional : (T.filter (fun x => 0 < l x ∧ l x < 1)).card ≤ rows) :
    (T.filter (fun x => 0 < l x)).card ≤ b+rows := by
  classical
  have pt (x : ι) (hx : x ∈ T) :
      (if 0 < l x then (1 : ℝ) else 0) ≤
        l x + (if 0 < l x ∧ l x < 1 then 1 else 0) := by
    have := cube x hx
    by_cases h : 0 < l x <;> by_cases g : l x < 1 <;> simp [h,g] <;> linarith
  have hs := sum_le_sum pt
  rw [sum_add_distrib] at hs
  simp only [sum_boole] at hs
  have hfrac : (((T.filter (fun x => 0 < l x ∧ l x < 1)).card) : ℝ) ≤ rows := by exact_mod_cast fractional
  have hlt : (((T.filter (fun x => 0 < l x)).card) : ℝ) < ((b+rows+1 : ℕ) : ℝ) := by
    push_cast
    linarith
  exact Nat.le_of_lt_succ (by exact_mod_cast hlt)

/-- Finite cube feasibility with arbitrary signed columns. A budget row can
be encoded by a negative entry in each column. -/
theorem cube_duality {ι ρ : Type*} [Fintype ι] [Fintype ρ]
    (col : ι → ρ → ℝ) (b : ρ → ℝ)
    (dual : ∀ f : (ρ → ℝ) →L[ℝ] ℝ, Monotone f →
      f b ≤ ∑ i, max (f (col i)) 0) :
    ∃ l : ι → ℝ, l ∈ Set.Icc 0 1 ∧ b ≤ ∑ i, l i • col i := by
  classical
  let L : (ι → ℝ) →ₗ[ℝ] (ρ → ℝ) :=
    { toFun := fun l => ∑ i, l i • col i
      map_add' := by intro x y; simp [add_smul, sum_add_distrib]
      map_smul' := by intro r x; simp [Finset.smul_sum, smul_smul] }
  let S := L '' Set.Icc (0 : ι → ℝ) 1
  by_contra! h
  have dis : Disjoint S (Set.Ici b) := by
    apply Set.disjoint_left.mpr
    rintro _ ⟨l,hl,rfl⟩ hb
    exact h l hl hb
  have cv : Convex ℝ S := (convex_Icc _ _).linear_image L
  have cp : IsCompact S := isCompact_Icc.image L.continuous_of_finiteDimensional
  obtain ⟨f,u,v,hS,hu,hb⟩ := geometric_hahn_banach_compact_closed cv cp (convex_Ici b) isClosed_Ici dis
  have vb := hb b (Set.mem_Ici.mpr le_rfl)
  have pos (y : ρ → ℝ) (hy : 0 ≤ y) : 0 ≤ f y := by
    by_contra! hn
    let t := (f b-v+1)/(-f y)
    have ht : 0 ≤ t := div_nonneg (by linarith) (by linarith)
    have bb : b ≤ b + t • y := le_add_of_nonneg_right (smul_nonneg ht hy)
    have hh := hb _ (Set.mem_Ici.mpr bb)
    rw [map_add, map_smul, smul_eq_mul] at hh
    have eq : t * (-f y) = f b-v+1 := div_mul_cancel₀ _ (by linarith)
    linarith
  have mono : Monotone f := by
    intro x y hxy
    have hh := pos (y-x) (sub_nonneg.mpr hxy)
    rwa [map_sub, sub_nonneg] at hh
  let l := fun i => if 0 ≤ f (col i) then (1 : ℝ) else 0
  have hl : l ∈ Set.Icc (0 : ι → ℝ) 1 := by
    constructor <;> intro i <;> dsimp [l] <;> split_ifs <;> norm_num
  have hs := hS (L l) ⟨l,hl,rfl⟩
  have eq : f (L l) = ∑ i, max (f (col i)) 0 := by
    change f (∑ i, l i • col i) = _
    rw [map_sum]
    apply sum_congr rfl
    intro i _
    simp only [map_smul, smul_eq_mul, l]
    split_ifs with hh <;> simp [max_eq_left, max_eq_right, hh, le_of_not_ge]
  linarith [dual f mono]

noncomputable def fractional {ι : Type*} [Fintype ι] (l : ι → ℝ) :=
  univ.filter fun i => 0 < l i ∧ l i < 1

private theorem endpoint_step {ι : Type*} [Fintype ι] (l v : ι → ℝ)
    (cube : l ∈ Set.Icc 0 1) (moves : ∃ i, v i ≠ 0)
    (inside : ∀ i, v i ≠ 0 → i ∈ fractional l) :
    ∃ t : ℝ, 0 < t ∧ (fun i => l i+t*v i) ∈ Set.Icc 0 1 ∧
      (fractional (fun i => l i+t*v i)).card < (fractional l).card := by
  classical
  let active := univ.filter fun i => v i ≠ 0
  let stop := fun i => if 0 < v i then (1-l i)/v i else -l i/v i
  obtain ⟨i,hi⟩ := moves
  obtain ⟨j,hj,first⟩ := active.exists_min_image stop ⟨i,by simpa [active] using hi⟩
  have hh (i) (h : i ∈ active) : 0 < l i ∧ l i < 1 := by
    simpa [fractional] using inside i (by simpa [active] using h)
  have st (i) (h : i ∈ active) : 0 < stop i := by
    have hv : v i ≠ 0 := by simpa [active] using h
    obtain ⟨h₁,h₂⟩ := hh i h
    unfold stop
    split_ifs with hp
    · exact div_pos (by linarith) hp
    · exact div_pos_of_neg_of_neg (by linarith) (by rcases lt_or_gt_of_ne hv <;> linarith)
  let t := stop j
  have ht : 0 < t := st j hj
  have feasible (i) : 0 ≤ l i+t*v i ∧ l i+t*v i ≤ 1 := by
    have lo := cube.1 i
    have up := cube.2 i
    change 0 ≤ l i at lo
    change l i ≤ 1 at up
    by_cases hv : v i = 0
    · simpa [hv] using And.intro lo up
    have he : t ≤ stop i := first i (by simp [active,hv])
    unfold stop at he
    split_ifs at he with pos
    · have := (le_div_iff₀ pos).mp he
      constructor <;> nlinarith [mul_nonneg ht.le pos.le]
    · have neg : v i < 0 := lt_of_le_of_ne (le_of_not_gt pos) hv
      have := (le_div_iff_of_neg neg).mp he
      constructor <;> nlinarith [mul_nonpos_of_nonneg_of_nonpos ht.le neg.le]
  refine ⟨t,ht,⟨fun i => (feasible i).1,fun i => (feasible i).2⟩,card_lt_card ?_⟩
  apply Finset.ssubset_iff_subset_ne.mpr
  constructor
  · intro i hi
    by_cases hv : v i = 0
    · simpa [fractional,hv] using hi
    · exact inside i hv
  · intro eq
    have hold := inside j (by simpa [active] using hj)
    rw [← eq] at hold
    have hit : 0 < l j+t*v j ∧ l j+t*v j < 1 := by simpa [fractional] using hold
    have hv : v j ≠ 0 := by simpa [active] using hj
    dsimp [t,stop] at hit
    split_ifs at hit <;> rw [div_mul_cancel₀ _ hv] at hit <;> linarith

/-- Preserve every supplied row while reducing cost and leaving at most
as many fractional coordinates as rows. -/
theorem sparse_cube {ι ρ : Type*} [Fintype ι] [Fintype ρ] (col : ι → ρ → ℝ)
    (l : ι → ℝ) (cube : l ∈ Set.Icc 0 1) :
    ∃ y ∈ Set.Icc (0 : ι → ℝ) 1, (∑ i, y i • col i) = (∑ i, l i • col i) ∧
      (∑ i, y i) ≤ ∑ i, l i ∧ (fractional y).card ≤ Fintype.card ρ := by
  classical
  generalize he : (fractional l).card = n
  induction n using Nat.strong_induction_on generalizing l with
  | h n ih =>
    by_cases small : n ≤ Fintype.card ρ
    · exact ⟨l,cube,rfl,le_rfl,he.trans_le small⟩
    let s := fractional l
    have dep : ¬ LinearIndependent ℝ (fun j : s => col j) := by
      intro ind
      have hc := ind.fintype_card_le_finrank
      simp only [Fintype.card_coe, Module.finrank_fintype_fun_eq_card] at hc
      exact small (he ▸ hc)
    obtain ⟨g,hg,j,hj⟩ := Fintype.not_linearIndependent_iff.mp dep
    let v := fun i => if h : i ∈ s then g ⟨i,h⟩ else 0
    have nv : v j ≠ 0 := by simpa [v,j.property] using hj
    have null : ∑ i, v i • col i = 0 := by
      rw [← sum_subset (subset_univ s) (by intro i _ hi; simp [v,hi]), ← sum_finset_coe]
      simpa [v] using hg
    let w := fun i => if (∑ i, v i) ≤ 0 then v i else -(v i)
    have nw : w j ≠ 0 := by dsimp [w]; split_ifs <;> simp [nv]
    have slope : ∑ i, w i ≤ 0 := by
      by_cases h : (∑ i, v i) ≤ 0 <;> simp [w,h,le_of_not_ge]
    have zero : ∑ i, w i • col i = 0 := by
      by_cases h : (∑ i, v i) ≤ 0 <;> simp [w,h,null,neg_smul]
    have supported (i) (hi : w i ≠ 0) : i ∈ fractional l := by
      by_contra hh
      simp [w,v,show i ∉ s from hh] at hi
    obtain ⟨t,ht,hy,smaller⟩ := endpoint_step l w cube ⟨j,nw⟩ supported
    let y := fun i => l i+t*w i
    have heq : (∑ i, y i • col i) = ∑ i, l i • col i := by
      simp only [y, add_smul, mul_smul, sum_add_distrib, ← Finset.smul_sum, zero, smul_zero, add_zero]
    have cost : ∑ i, y i ≤ ∑ i, l i := by
      simp only [y,sum_add_distrib,← mul_sum]
      linarith [mul_nonpos_of_nonneg_of_nonpos ht.le slope]
    obtain ⟨z,hz,rows,cz,fz⟩ := ih (fractional y).card (smaller.trans_eq he) y hy rfl
    exact ⟨z,hz,rows.trans heq,cz.trans cost,fz⟩

noncomputable def value (primes : Finset ℕ) (z : ℕ → ℝ) (x : ℤ) :=
  ∑ p ∈ primes, z p * x.natAbs.factorization p

private noncomputable def layer (primes : Finset ℕ) (N : ℕ) (F : ℕ → ℕ → ℝ) (x : ℤ) :=
  ∑ p ∈ primes, ∑ i ∈ range N, if (p : ℤ)^(i+1) ∣ x then F p (i+1)-F p i else 0

private theorem layer_eval (primes : Finset ℕ) (pr : ∀ p ∈ primes, Nat.Prime p)
    (N : ℕ) (F : ℕ → ℕ → ℝ) (zero : ∀ p, F p 0 = 0) (x : ℤ) (hx : x ≠ 0)
    (depth : ∀ p ∈ primes, x.natAbs.factorization p ≤ N) :
    layer primes N F x = ∑ p ∈ primes, F p (x.natAbs.factorization p) := by
  apply sum_congr rfl
  intro p hp
  have eq : (range N).filter (fun i => (p : ℤ)^(i+1) ∣ x) = range (x.natAbs.factorization p) := by
    ext i
    rw [mem_filter, mem_range, mem_range, ← Nat.cast_pow, Int.natCast_dvd,
      (pr p hp).pow_dvd_iff_le_factorization (Int.natAbs_ne_zero.mpr hx)]
    have := depth p hp
    omega
  rw [← sum_filter, eq, sum_range_sub, zero, sub_zero]

private theorem layer_supply (primes : Finset ℕ) (pr : ∀ p ∈ primes, Nat.Prime p)
    (N : ℕ) (F : ℕ → ℕ → ℝ) (mono : ∀ p, Monotone (F p)) (a : ℤ) (M : ℕ) :
    ∑ x ∈ interval 0 M, layer primes N F x ≤ ∑ x ∈ interval a M, layer primes N F x := by
  unfold layer
  rw [sum_comm, sum_comm (s := interval a M)]
  apply sum_le_sum
  intro p hp
  rw [sum_comm, sum_comm (s := interval a M)]
  apply sum_le_sum
  intro i _
  simp only [← sum_filter, sum_const, nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_right _ (sub_nonneg.mpr (mono p (Nat.le_succ i)))
  have pos := pow_pos (pr p hp).pos (i+1)
  have h := (prefix_multiples M _ pos).le.trans (interval_multiples a M _ pos)
  push_cast at h
  exact_mod_cast h

theorem valuation_hinge (low : LowMassHinge) (primes : Finset ℕ)
    (pr : ∀ p ∈ primes, Nat.Prime p) (z : ℕ → ℝ) (hz : ∀ p, 0 ≤ z p)
    (a : ℤ) (M : ℕ) (away : 0 ∉ interval a M) :
    ∑ x ∈ interval 0 M, excess (coefficient : ℝ) (value primes z x) ≤
      ∑ x ∈ interval a M, excess 1 (value primes z x) := by
  classical
  let sites := interval 0 M ∪ interval a M
  let N := sites.sup fun x => primes.sup fun p => x.natAbs.factorization p
  let C := fun p (i : ℕ) => min (z p*i) 1
  let D := fun p (i : ℕ) => max (z p*i-1) 0
  have cm (p) : Monotone (C p) := fun i j h =>
    min_le_min_right _ (mul_le_mul_of_nonneg_left (by exact_mod_cast h) (hz p))
  have dm (p) : Monotone (D p) := fun i j h =>
    max_le_max_right _ (sub_le_sub_right (mul_le_mul_of_nonneg_left (by exact_mod_cast h) (hz p)) 1)
  let P : Profile :=
    { primes := primes, prime := pr, depth := fun _ => N, weight := fun p i => C p (i+1)-C p i
      nonneg := fun p i => sub_nonneg.mpr (cm p (Nat.le_succ i))
      capped := by intro p _; rw [sum_range_sub]; simp [C] }
  let R := layer primes N D
  have hh (x) (hx : x ∈ sites) :
      P.score x = ∑ p ∈ primes, C p (x.natAbs.factorization p) ∧
      R x = ∑ p ∈ primes, D p (x.natAbs.factorization p) := by
    have hn : x ≠ 0 := by
      rintro rfl
      rcases mem_union.mp hx with h | h
      · exact (lt_irrefl (0 : ℤ)) (mem_Ioc.mp h).1
      · exact away h
    have depth (p) (hp : p ∈ primes) : x.natAbs.factorization p ≤ N :=
      (le_sup (f := fun p => x.natAbs.factorization p) hp).trans
        (le_sup (f := fun (y : ℤ) => primes.sup fun p => y.natAbs.factorization p) hx)
    exact ⟨layer_eval _ pr _ C (by simp [C]) _ hn depth,layer_eval _ pr _ D (by simp [D]) _ hn depth⟩
  have decomp (x) (hx : x ∈ sites) : P.score x + R x = value primes z x := by
    rw [(hh x hx).1,(hh x hx).2,← sum_add_distrib]
    apply sum_congr rfl
    intro p _
    dsimp [C,D]
    rcases le_total (z p * (x.natAbs.factorization p : ℝ)) 1 with h | h
    · simp [min_eq_left h,max_eq_right (sub_nonpos.mpr h)]
    · simp [min_eq_right h,max_eq_left (sub_nonneg.mpr h)]
  have nonneg (x) : 0 ≤ R x := by
    apply sum_nonneg
    intro p _
    apply sum_nonneg
    intro i _
    split_ifs
    · exact sub_nonneg.mpr (dm p (Nat.le_succ i))
    · rfl
  have active (x) (hx : x ∈ interval a M) (pos : 0 < R x) : 1 ≤ P.score x := by
    have hx' : x ∈ sites := mem_union_right _ hx
    rw [(hh x hx').2] at pos
    obtain ⟨p,hp,hd⟩ : ∃ p ∈ primes, 0 < D p (x.natAbs.factorization p) := by
      by_contra! h
      exact (not_le_of_gt pos) (sum_nonpos h)
    have gt : 1 < z p*x.natAbs.factorization p := by
      simpa [D,lt_max_iff,sub_pos] using hd
    rw [(hh x hx').1]
    calc
      1 = C p (x.natAbs.factorization p) := (min_eq_right gt.le).symm
      _ ≤ _ := single_le_sum (fun q _ => le_min (mul_nonneg (hz q) (Nat.cast_nonneg _)) zero_le_one) hp
  have h := transfer_hinge (interval 0 M) (interval a M) P.score R (coefficient : ℝ) nonneg active
    (layer_supply _ pr _ D dm a M) (profile_hinge_of_low_mass low P a M)
  convert h using 1 <;> apply sum_congr rfl <;> intro x hx
  · rw [decomp x (mem_union_left _ hx)]
  · rw [decomp x (mem_union_right _ hx)]

/-- The normalized dual test with threshold one and a separate total-supply test. -/
theorem fractional_cover {ι ρ : Type*} [Fintype ι] [Fintype ρ]
    (u : ι → ρ → ℝ) (b : ρ → ℝ) (B : ℝ) (supply : b ≤ ∑ i, u i)
    (test : ∀ z : ρ → ℝ, (∀ p, 0 ≤ z p) →
      (∑ p, z p*b p) ≤ B + ∑ i, excess 1 (∑ p, z p*u i p)) :
    ∃ l ∈ Set.Icc (0 : ι → ℝ) 1, b ≤ ∑ i, l i • u i ∧ (∑ i, l i) ≤ B := by
  classical
  let lift := fun (x : ρ → ℝ) (c : ℝ) (p : Option ρ) => p.elim c x
  obtain ⟨l,hl,h⟩ := cube_duality (fun i => lift (u i) (-1)) (lift b (-B)) (by
    intro f mono
    let w := fun i : Option ρ => f (Pi.single i 1)
    have wpos (i) : 0 ≤ w i := by
      have hh := mono (show (0 : Option ρ → ℝ) ≤ Pi.single i 1 by
        intro j; simp [Pi.single_apply]; split_ifs <;> norm_num)
      simpa [w] using hh
    have expand (x : ρ → ℝ) (c : ℝ) :
        f (lift x c) = c*w none + ∑ p, x p*w (some p) := by
      have e : lift x c = ∑ j, (lift x c j) • (Pi.single j 1 : Option ρ → ℝ) := by
        ext i
        simp [Finset.sum_apply, Pi.single_apply, Function.update, smul_eq_mul, mul_ite]
      rw [e,map_sum,Fintype.sum_option]
      simp [lift,w]
    simp_rw [expand]
    rcases (wpos none).eq_or_lt with hz | hz
    · simp only [← hz,mul_zero,zero_add]
      calc
        _ ≤ ∑ p, (∑ i, u i p)*w (some p) := sum_le_sum fun p _ =>
          mul_le_mul_of_nonneg_right (by simpa [Finset.sum_apply] using supply p) (wpos _)
        _ = _ := by simp_rw [sum_mul]; rw [sum_comm]
        _ ≤ ∑ i, max (∑ p, u i p*w (some p)) 0 := sum_le_sum fun i _ => le_max_left _ _
    · let z := fun p => w (some p)/w none
      have eq (x : ρ → ℝ) : (∑ p, z p*x p)*w none = ∑ p, x p*w (some p) := by
        rw [sum_mul]
        apply sum_congr rfl
        intro p _
        dsimp [z]
        field_simp
        ring
      have t := mul_le_mul_of_nonneg_right (test z (fun p => div_nonneg (wpos _) hz.le)) hz.le
      rw [eq,add_mul,sum_mul] at t
      have each (i) : excess 1 (∑ p, z p*u i p)*w none =
          max (-1*w none + ∑ p, u i p*w (some p)) 0 := by
        unfold excess
        rw [max_mul_of_nonneg _ _ hz.le, zero_mul,sub_mul,one_mul,eq]
        congr 1
        ring
      simp_rw [each] at t
      linarith)
  refine ⟨l,hl,fun p => ?_,?_⟩
  · simpa [lift,Finset.sum_apply] using h (some p)
  · simpa [lift,Finset.sum_apply] using h none

private theorem valuation_supply (p : ℕ) (hp : p.Prime) (a : ℤ) (M : ℕ) (away : 0 ∉ interval a M) :
    ∑ x ∈ interval 0 M, (x.natAbs.factorization p : ℝ) ≤
      ∑ x ∈ interval a M, (x.natAbs.factorization p : ℝ) := by
  let s := interval 0 M ∪ interval a M
  let N := s.sup fun x => x.natAbs.factorization p
  have pr : ∀ q ∈ ({p} : Finset ℕ), Nat.Prime q := by simpa
  let F := fun (_ k : ℕ) => (k : ℝ)
  have hh (x) (hx : x ∈ s) : layer {p} N F x = (x.natAbs.factorization p : ℝ) := by
    have hn : x ≠ 0 := by
      rintro rfl
      rcases mem_union.mp hx with h | h
      · exact (lt_irrefl (0 : ℤ)) (mem_Ioc.mp h).1
      · exact away h
    have h := layer_eval {p} pr N F (by simp [F]) x hn (by
      intro q hq
      have eq := mem_singleton.mp hq
      subst q
      exact le_sup (f := fun (y : ℤ) => y.natAbs.factorization p) hx)
    simpa [F] using h
  have h := layer_supply {p} pr N F (fun _ _ _ hh => Nat.cast_le.mpr hh) a M
  convert h using 1 <;> apply sum_congr rfl <;> intro x hx
  · exact (hh x (mem_union_left _ hx)).symm
  · exact (hh x (mem_union_right _ hx)).symm

set_option maxHeartbeats 1000000 in
theorem cover_rows (low : LowMassHinge) (A primes : Finset ℕ) (a : ℤ) (M : ℕ)
    (sub : A ⊆ Icc 2 M) (pr : ∀ p ∈ primes, Nat.Prime p) (away : 0 ∉ interval a M) :
    ∃ T ⊆ interval a M, T.card ≤ 177*A.card/40 + primes.card ∧
      ∀ p ∈ primes, ∑ i ∈ A, i.factorization p ≤ ∑ x ∈ T, x.natAbs.factorization p := by
  classical
  let I := interval a M
  let u := fun (x : I) (p : primes) => ((x.val.natAbs.factorization p : ℕ) : ℝ)
  let b := fun p : primes => ∑ i ∈ A, (i.factorization p : ℝ)
  have prefixSum (f : ℤ → ℝ) (hn : ∀ x, 0 ≤ f x) :
      ∑ i ∈ A, f i ≤ ∑ x ∈ interval 0 M, f x := by
    change (∑ i ∈ A, f (Nat.castEmbedding i)) ≤ _
    rw [← sum_map]
    apply sum_le_sum_of_subset_of_nonneg _ fun x _ _ => hn x
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_map.mp hx
    obtain ⟨hl,hr⟩ := mem_Icc.mp (sub hi)
    apply mem_Ioc.mpr
    change 0 < (i : ℤ) ∧ (i : ℤ) ≤ 0+M
    omega
  have supply : b ≤ ∑ i, u i := by
    intro p
    have hh := (prefixSum (fun x => (x.natAbs.factorization p : ℝ)) (by intros; positivity)).trans
      (valuation_supply p (pr _ p.property) a M away)
    rw [Finset.sum_apply]
    change (∑ i ∈ A, (i.factorization p : ℝ)) ≤ ∑ x : I, (x.val.natAbs.factorization p : ℝ)
    rw [sum_coe_sort I (fun x : ℤ => (x.natAbs.factorization p : ℝ))]
    simpa using hh
  obtain ⟨l,hl,rows,cost⟩ := fractional_cover u b ((coefficient : ℝ)*A.card) supply (by
    intro z hz
    let z' := fun p => if h : p ∈ primes then z ⟨p,h⟩ else 0
    have hz' (p) : 0 ≤ z' p := by dsimp [z']; split_ifs; apply hz; rfl
    have val (x : ℤ) : value primes z' x = ∑ p : primes, z p*(x.natAbs.factorization p : ℝ) := by
      unfold value
      rw [← sum_finset_coe]
      simp [z']
    have lhs : ∑ p, z p*b p = ∑ i ∈ A, value primes z' i := by
      simp only [b,mul_sum,val,Int.natAbs_natCast]
      rw [sum_comm]
    rw [lhs]
    have h := valuation_hinge low primes pr z' hz' a M away
    calc
      _ ≤ ∑ i ∈ A, ((coefficient : ℝ)+excess coefficient (value primes z' i)) := by
        apply sum_le_sum
        intro i _
        unfold excess
        linarith [le_max_left (value primes z' i-(coefficient : ℝ)) 0]
      _ = _ := sum_add_distrib
      _ ≤ _ := by
        simp only [sum_const,nsmul_eq_mul]
        rw [mul_comm (A.card : ℝ)]
        apply add_le_add_left
        have hh := (prefixSum (fun x => excess coefficient (value primes z' x))
          (fun x => le_max_right _ _)).trans h
        change _ ≤ ∑ x : I, excess 1 (∑ p : primes, z p*(x.val.natAbs.factorization p : ℝ))
        rw [sum_coe_sort I (fun x : ℤ => excess 1 (∑ p : primes, z p*(x.natAbs.factorization p : ℝ)))]
        simpa only [val,I] using hh)
  obtain ⟨y,hy,eq,cy,fy⟩ := sparse_cube u l hl
  let T' := univ.filter fun x : I => 0 < y x
  let T := T'.map (Function.Embedding.subtype _)
  refine ⟨T,?_,?_,?_⟩
  · intro x hx
    obtain ⟨i,_,rfl⟩ := mem_map.mp hx
    exact i.property
  · have hc : (∑ i, y i) < ((177*A.card/40 : ℕ) : ℝ)+1 := by
      have hlt : 177*A.card < (177*A.card/40+1)*40 := by omega
      have := (show (177 : ℝ)*A.card < (((177*A.card/40 : ℕ) : ℝ)+1)*40 by exact_mod_cast hlt)
      have cc := cy.trans cost
      norm_num only [coefficient,Rat.cast_div,Rat.cast_ofNat] at cc
      linarith
    simpa [T,T',fractional] using rounded_card univ y (177*A.card/40) primes.card
      (fun i _ => ⟨hy.1 i,hy.2 i⟩) hc (by simpa [fractional] using fy)
  · intro p hp
    have hh := rows ⟨p,hp⟩
    rw [← eq] at hh
    have up (i : I) : y i * u i ⟨p,hp⟩ ≤ if 0 < y i then u i ⟨p,hp⟩ else 0 := by
      split_ifs with pos
      · exact mul_le_of_le_one_left (Nat.cast_nonneg _) (hy.2 i)
      · have hz : y i = 0 := le_antisymm (le_of_not_gt pos) (hy.1 i)
        simp [hz]
    have tot := sum_le_sum (s := univ) fun i _ => up i
    rw [← sum_filter] at tot
    have hs := hh.trans (by simpa [Finset.sum_apply] using tot)
    change (∑ i ∈ A, (i.factorization p : ℝ)) ≤ ∑ x ∈ T', (x.val.natAbs.factorization p : ℝ) at hs
    simpa [T,T',b,u] using (show (∑ i ∈ A, i.factorization p) ≤
      ∑ x ∈ T', x.val.natAbs.factorization p by exact_mod_cast hs)

private theorem fresh_family {ι : Type*} [Fintype ι] (d : ι → ℕ) (M : ℕ)
    (a : ℤ) (U : Finset ℤ) (hd : ∀ i, 0 < d i)
    (room : ∀ i, U.card + Fintype.card ι ≤ M / d i) :
    ∃ f : ι → ℤ, Function.Injective f ∧ ∀ i, f i ∈ interval a M ∧
      f i ∉ U ∧ (d i : ℤ) ∣ f i := by
  classical
  let t := fun i => ((interval a M).filter fun x => (d i : ℤ) ∣ x) \ U
  have hall (s : Finset ι) : s.card ≤ (s.biUnion t).card := by
    rcases s.eq_empty_or_nonempty with rfl | ⟨i,hi⟩
    · simp
    have h := (room i).trans (interval_multiples a M (d i) (hd i))
    have add := card_sdiff_add_card ((interval a M).filter fun x => (d i : ℤ) ∣ x) U
    have sub := card_le_card (subset_union_left (s₂ := U)
      (s₁ := (interval a M).filter fun x => (d i : ℤ) ∣ x))
    have hs := card_le_univ s
    apply le_trans (b := (t i).card) _ (card_le_card (subset_biUnion_of_mem t hi))
    unfold t
    omega
  obtain ⟨f,hf,h⟩ := (all_card_le_biUnion_card_iff_existsInjective' t).mp hall
  exact ⟨f,hf,fun i => ⟨(mem_filter.mp (mem_sdiff.mp (h i)).1).1,
    (mem_sdiff.mp (h i)).2,(mem_filter.mp (mem_sdiff.mp (h i)).1).2⟩⟩

private theorem head_sites (L : Finset ℕ) (M : ℕ) (a : ℤ) (hL : L ⊆ Icc 2 M)
    (p e : L → ℕ) (pr : ∀ i, (p i).Prime) (dvd : ∀ i, (p i)^(e i) ∣ i.val) :
    ∃ f : L → ℤ, (∀ i, f i ∈ interval a M ∧ ((p i : ℤ)^(e i)) ∣ f i) ∧
      ∀ i j, p i = p j → f i = f j → i = j := by
  classical
  let fiber := fun q : ℕ => {i : L // p i = q}
  have group (q : ℕ) (hq : q.Prime) :
      ∃ f : fiber q → ℤ, Function.Injective f ∧
        ∀ i, f i ∈ interval a M ∧ (q : ℤ)^(e i.val) ∣ f i := by
    apply match_powers q M hq.pos a (fun i => (i.val.val : ℤ))
    · intro i j h
      exact Subtype.ext (Subtype.ext (Int.ofNat_inj.mp h))
    · intro i
      have := mem_Icc.mp (hL i.val.property)
      apply mem_Ioc.mpr
      omega
    · intro i
      have d := dvd i.val
      rw [i.property] at d
      exact_mod_cast d
  choose f inj sites using group
  let g := fun i : L => f (p i) (pr i) ⟨i,rfl⟩
  refine ⟨g,fun i => sites _ _ ⟨i,rfl⟩,?_⟩
  intro i j h eq
  have comp (q : ℕ) (hq : q.Prime) (i : L) (hi : p i = q) :
      g i = f q hq ⟨i,hi⟩ := by subst q; rfl
  rw [comp (p j) (pr j) i h,comp (p j) (pr j) j rfl] at eq
  exact congrArg Subtype.val (inj _ _ eq)

private theorem core_divides {ι : Type*} [Fintype ι] (S primes : Finset ℕ)
    (U : Finset ℤ) (p e : ι → ℕ) (f : ι → ℤ)
    (nz : ∀ i ∈ S, i ≠ 0) (uz : 0 ∉ U) (good : ∀ i ∈ S, i.primeFactors ⊆ primes)
    (pr : ∀ i, (p i).Prime) (outside : ∀ i, p i ∉ primes)
    (rows : ∀ q ∈ primes, ∑ i ∈ S, i.factorization q ≤ ∑ x ∈ U, x.natAbs.factorization q)
    (site : ∀ i, f i ∈ U ∧ (p i : ℤ)^(e i) ∣ f i)
    (unique : ∀ i j, p i = p j → f i = f j → i = j) :
    (∏ i ∈ S, i) * (∏ i, (p i)^(e i)) ∣ ∏ x ∈ U, x.natAbs := by
  classical
  have hn (x) (hx : x ∈ U) : x.natAbs ≠ 0 :=
    Int.natAbs_ne_zero.mpr (by rintro rfl; exact uz hx)
  have heads (i : ι) (_ : i ∈ univ) : (p i)^(e i) ≠ 0 := pow_ne_zero _ (pr i).ne_zero
  have sn := prod_ne_zero_iff.mpr nz
  have ln := prod_ne_zero_iff.mpr heads
  apply (Nat.factorization_le_iff_dvd (mul_ne_zero sn ln) (prod_ne_zero_iff.mpr hn)).mp
  intro q
  rw [Nat.factorization_mul sn ln,Nat.factorization_prod nz,Nat.factorization_prod heads,
    Nat.factorization_prod hn]
  simp only [Finsupp.add_apply,Finsupp.finset_sum_apply]
  simp_rw [(pr _).factorization_pow, Finsupp.single_apply]
  by_cases hq : q ∈ primes
  · have h (i) : p i ≠ q := fun he => outside i (he ▸ hq)
    simpa [h] using rows q hq
  · have s0 (i) (hi : i ∈ S) : i.factorization q = 0 := by
      by_contra h
      have mem : q ∈ i.primeFactors := by
        change q ∈ i.factorization.support
        exact Finsupp.mem_support_iff.mpr h
      exact hq (good i hi mem)
    rw [sum_eq_zero s0, zero_add, ← sum_filter]
    let g := univ.filter (fun i => p i = q)
    have inj : Set.InjOn f (g : Set ι) := by
      intro i hi j hj
      exact unique i j ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm)
    have each (i) (hi : i ∈ g) : e i ≤ (f i).natAbs.factorization q := by
      have h := (pr i).pow_dvd_iff_le_factorization (k := e i) (hn _ (site i).1)
      rw [← (mem_filter.mp hi).2]
      apply h.mp
      exact Int.natCast_dvd.mp (by simpa using (site i).2)
    apply (sum_le_sum each).trans
    rw [← sum_image (f := fun x : ℤ => x.natAbs.factorization q) (fun _ hx _ hy he => inj hx hy he)]
    exact sum_le_sum_of_subset_of_nonneg (by
      intro x hx; obtain ⟨i,_,rfl⟩ := mem_image.mp hx; exact (site i).1) (by simp)

/-- The uniform product-covering bound, conditional only on the low-mass hinge. -/
theorem erdos708_world1_of_low_mass (low : LowMassHinge) : CoveringStatement := by
  classical
  intro M a A sub
  rcases A.eq_empty_or_nonempty with rfl | ne
  · exact ⟨∅,empty_subset _,by simp,by simp⟩
  have npos := card_pos.mpr ne
  by_cases zero : 0 ∈ interval a M
  · refine ⟨{0},singleton_subset_iff.mpr zero,?_,by simp⟩
    simp only [card_singleton,bound]
    omega
  let primes := (9*A.card+1).primesBelow
  have pm (p) : p ∈ primes ↔ p < 9*A.card+1 ∧ p.Prime := Nat.mem_primesBelow
  have pc : primes.card = Nat.primeCounting (9*A.card) := Nat.primesBelow_card_eq_primeCounting' _
  let S := A.filter fun i => i.primeFactors ⊆ primes
  let L := A \ S
  have sa : S ⊆ A := filter_subset _ _
  have la : L ⊆ A := sdiff_subset
  have part : S ∪ L = A := union_sdiff_of_subset sa
  have dis : Disjoint S L := disjoint_sdiff
  have counts : S.card+L.card = A.card := by rw [← card_union_of_disjoint dis,part]
  have nz (i) (hi : i ∈ A) : i ≠ 0 := by have := (mem_Icc.mp (sub hi)).1; omega
  have bad (i : L) : ∃ p ∈ i.val.primeFactors, p ∉ primes := by
    have h := (mem_sdiff.mp i.property).2
    by_contra! hh
    exact h (mem_filter.mpr ⟨la i.property,fun q hq => hh q hq⟩)
  choose p pf outside using bad
  have pr (i : L) := Nat.prime_of_mem_primeFactors (pf i)
  let e := fun i : L => i.val.factorization (p i)
  let q := fun i : L => (p i)^(e i)
  let d := fun i : L => i.val/q i
  have qpos (i) : 0 < q i := pow_pos (pr i).pos _
  have divides (i) : q i ∣ i.val :=
    ((pr i).pow_dvd_iff_le_factorization (nz _ (la i.property))).mpr le_rfl
  have split (i) : d i*q i = i.val := Nat.div_mul_cancel (divides i)
  have dpos (i) : 0 < d i := by
    by_contra! h
    have := split i
    rw [Nat.eq_zero_of_le_zero h,zero_mul] at this
    exact nz _ (la i.property) this.symm
  obtain ⟨T,hT,tc,rows⟩ := cover_rows low S primes a M (sa.trans sub)
    (fun p hp => ((pm p).mp hp).2) zero
  obtain ⟨f,hf,inj⟩ := head_sites L M a (la.trans sub) p e pr divides
  let U := T ∪ univ.image f
  have ui : U ⊆ interval a M := by
    apply union_subset hT
    intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact (hf i).1
  have cap : U.card + L.card ≤ bound A.card := by
    have hu : U.card ≤ T.card + L.card := (card_union_le _ _).trans
      (Nat.add_le_add_left (by simpa using card_image_le (s := univ) (f := f)) _)
    rw [pc] at tc
    have rest := restoration_budget A.card L.card (by omega)
    rw [show A.card-L.card = S.card by omega] at rest
    omega
  have cover : (∏ i ∈ S, i)*(∏ i, q i) ∣ ∏ x ∈ U, x.natAbs := by
    apply core_divides S primes U p e f (fun i hi => nz i (sa hi)) (fun h => zero (ui h))
      (fun i hi => (mem_filter.mp hi).2) pr outside _ _ inj
    · intro r hr
      exact (rows r hr).trans (sum_le_sum_of_subset_of_nonneg subset_union_left (by simp))
    · exact fun i => ⟨mem_union_right _ (mem_image_of_mem _ (mem_univ i)),(hf i).2⟩
  have room (i : L) : U.card + Fintype.card L ≤ M/d i := by
    have big : 9*A.card < p i := by
      by_contra! h
      exact outside i ((pm _).mpr ⟨by omega,pr i⟩)
    have ep : 0 < e i := ((pr i).dvd_iff_one_le_factorization (nz _ (la i.property))).mp
      (Nat.dvd_of_mem_primeFactors (pf i))
    have pq : p i ≤ q i := Nat.le_of_dvd (qpos i) (dvd_pow_self _ ep.ne')
    have avail : q i ≤ M/d i := (Nat.le_div_iff_mul_le (dpos i)).mpr (by
      rw [Nat.mul_comm,split]; exact (mem_Icc.mp (sub (la i.property))).2)
    simpa using cap.trans ((budget_lt_nine _ npos).le.trans (big.le.trans (pq.trans avail)))
  obtain ⟨g,gi,hg⟩ := fresh_family d M a U dpos room
  let F := univ.image g
  have uf : Disjoint U F := by
    apply disjoint_left.mpr
    intro x hx hy
    obtain ⟨i,_,rfl⟩ := mem_image.mp hy
    exact (hg i).2.1 hx
  have last : (∏ i, d i) ∣ ∏ x ∈ F, x.natAbs := by
    rw [show F = univ.image g from rfl,prod_image (fun _ _ _ _ he => gi he)]
    exact prod_dvd_prod_of_dvd _ _ fun i _ => Int.natCast_dvd.mp (hg i).2.2
  refine ⟨U ∪ F,union_subset ui ?_,?_,?_⟩
  · intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact (hg i).1
  · rw [card_union_of_disjoint uf]
    simpa [F,card_image_of_injective _ gi] using cap
  · apply Int.natCast_dvd.mpr
    rw [show (∏ x ∈ U ∪ F, x).natAbs = ∏ x ∈ U ∪ F, x.natAbs from
      map_prod Int.natAbsHom _ _,prod_union uf]
    have eq : (∏ i ∈ A, i) = ((∏ i ∈ S, i)*(∏ i, q i))*(∏ i, d i) := by
      rw [← part,prod_union dis,mul_assoc,← prod_mul_distrib]
      congr 1
      rw [← prod_coe_sort L (fun i : ℕ => i)]
      apply prod_congr rfl
      intro i _
      rw [mul_comm,split]
    rw [eq]
    exact Nat.mul_dvd_mul cover last

#print axioms endpoint_step
#print axioms layer_eval
#print axioms layer_supply
#print axioms valuation_supply
#print axioms fresh_family
#print axioms head_sites
#print axioms core_divides

end Erdos708W1
