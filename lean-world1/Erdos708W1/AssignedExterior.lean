import Erdos708W1.Crossing
import Erdos708W1.Exterior

namespace Erdos708W1.LowMass
open Finset

noncomputable def prefixWeight (P : Profile) (p n : ℕ) : ℝ :=
  ∑ i ∈ range n, P.weight p i

noncomputable def cappedIncrement (P : Profile) (d : ℝ) (p i : ℕ) : ℝ :=
  min d (prefixWeight P p (i+1)) - min d (prefixWeight P p i)

theorem cappedIncrement_bounds (P : Profile) (d : ℝ) (p i : ℕ) :
    0 ≤ cappedIncrement P d p i ∧ cappedIncrement P d p i ≤ P.weight p i := by
  simp only [cappedIncrement, prefixWeight, sum_range_succ]
  have := P.nonneg p i
  simp only [min_def]
  split_ifs <;> constructor <;> linarith

theorem sum_cappedIncrement (P : Profile) {d : ℝ} (hd : 0 ≤ d) (p n : ℕ) :
    ∑ i ∈ range n, cappedIncrement P d p i = min d (prefixWeight P p n) := by
  induction n with
  | zero => simp [prefixWeight,hd]
  | succ n ih => rw [sum_range_succ, ih, cappedIncrement]; ring

noncomputable def exteriorIncrement (P : Profile) (d : ℝ) (W p i : ℕ) : ℝ :=
  if p^(i+1) ≤ W then cappedIncrement P d p i else 0

theorem exteriorIncrement_bounds (P : Profile) (d : ℝ) (W p i : ℕ) :
    0 ≤ exteriorIncrement P d W p i ∧ exteriorIncrement P d W p i ≤ P.weight p i := by
  unfold exteriorIncrement
  split
  · exact cappedIncrement_bounds ..
  · exact ⟨le_rfl,P.nonneg ..⟩

theorem exteriorIncrement_mass (P : Profile) (d : ℝ) (W : ℕ) (S : Finset ℕ) :
    ∑ p ∈ S, ∑ i ∈ range (P.depth p), exteriorIncrement P d W p i / (p:ℝ)^(i+1)
      ≤ ∑ p ∈ S, baseMass P p := by
  apply sum_le_sum
  intro p _
  apply sum_le_sum
  intro i _
  exact div_le_div_of_nonneg_right (exteriorIncrement_bounds ..).2 (by positivity)

private theorem sum_active {p k n : ℕ} (pr : p.Prime) (hk : k ≠ 0) (w : ℕ → ℝ) :
    (∑ i ∈ range n, if p^(i+1) ∣ k then w i else 0) =
      ∑ i ∈ range (min n (k.factorization p)), w i := by
  rw [← sum_filter]
  congr 1
  ext i
  simp [pr.pow_dvd_iff_le_factorization hk]
  omega

theorem eligible_site_value (P : Profile) {d : ℝ} (hd : 0 ≤ d)
    {W p k : ℕ} (pr : p.Prime) (hk : k ≠ 0) (eligible : Carrier.fullPower k p ≤ W) :
    (∑ i ∈ range (P.depth p), if p^(i+1) ∣ k then exteriorIncrement P d W p i else 0) =
      min d (component P k p) := by
  simp only [component, Int.natAbs_natCast, sum_active pr hk]
  change _ = min d (prefixWeight P p _)
  rw [← sum_cappedIncrement P hd]
  apply sum_congr rfl
  intro i hi
  apply if_pos
  exact (Nat.pow_le_pow_right pr.pos (by have := mem_range.mp hi; omega :
    i+1 ≤ k.factorization p)).trans eligible

theorem matching_component (P : Profile) {k p : ℕ} {x : ℤ} (pr : p.Prime)
    (hk : k ≠ 0) (hx : x.natAbs ≠ 0) (eqn : x.natAbs.factorization p = k.factorization p) :
    component P x p = component P k p := by
  simp only [component, Int.natAbs_natCast, sum_active pr hk, sum_active pr hx, eqn]

theorem assigned_target_weight (P : Profile) {M k : ℕ} {c : Carrier.Choice} {A : CarrierLabel}
    (src : k ∈ assignedSources P M c A) {x : ℤ} (hit : exactClass A.members A.exponent x = 1)
    {p : ℕ} (hp : p ∈ members c) :
    Carrier.sourceWeight P x.natAbs p = Carrier.sourceWeight P k p := by
  classical
  obtain ⟨bounds,_,assign,rfl⟩ := mem_filter.mp src
  have pr := Nat.prime_of_mem_primeFactors (assigned_members P k c assign hp)
  obtain ⟨hx,val⟩ := matching_valuation _ _ hit hp pr
  simp only [CarrierLabel.atSource, if_pos hp] at val
  have eqn := matching_component P (x := (x.natAbs : ℤ)) pr
    (show k ≠ 0 by have := (mem_Icc.mp bounds).1; omega)
    (by simpa only [Int.natAbs_natCast] using hx) (by simpa only [Int.natAbs_natCast] using val)
  simp only [Carrier.sourceWeight, eqn]

theorem assigned_cofactor_site (P : Profile) {M k W p : ℕ} {c : Carrier.Choice} {A : CarrierLabel}
    (src : k ∈ assignedSources P M c A) (pr : p.Prime) (outside : p ∉ A.members)
    {d : ℝ} (hd : 0 ≤ d) (eligible : Carrier.fullPower k p ≤ W) :
    (∑ i ∈ range (P.depth p), if p^(i+1) ∣ k/A.modulus then exteriorIncrement P d W p i else 0)
      = min d (component P k p) := by
  classical
  obtain ⟨bounds,_,assign,he⟩ := mem_filter.mp src
  have hk : 0 < k := (mem_Icc.mp bounds).1
  have hm := congrArg CarrierLabel.members he
  change A.members = members c at hm
  have primes : ∀ q ∈ A.members, Nat.Prime q := fun q hq => Nat.prime_of_mem_primeFactors
    (assigned_members P k c assign (hm ▸ hq))
  have hit : exactClass A.members A.exponent k = 1 := by
    conv_lhs => rw [he]
    exact CarrierLabel.source_matches _ _ _ hk (hm ▸ primes)
  have val := A.cofactor_valuations primes hk hit p
  rw [if_neg outside] at val
  have hq := Nat.div_pos (Nat.le_of_dvd hk (A.modulus_dvd primes hk hit)) (A.modulus_pos primes)
  rw [eligible_site_value P hd pr hq.ne' (by simpa only [Carrier.fullPower,val] using eligible)]
  rw [matching_component P pr hk.ne' (by simpa only [Int.natAbs_natCast] using hq.ne')
    (by simpa only [Int.natAbs_natCast] using val)]

theorem assigned_target_minimal (P : Profile) {M k : ℕ} {c : Carrier.Choice} {A : CarrierLabel}
    (src : k ∈ assignedSources P M c A) {x : ℤ} (hit : exactClass A.members A.exponent x = 1) :
    let w := Carrier.sourceWeight P x.natAbs
    let initial := match c with
      | .ordinary _ => (0 : ℝ)
      | .anchor p _ => w p
    let labels := match c with
      | .ordinary ps | .anchor _ ps => ps
    let s := initial + (labels.map w).sum
    Carrier.crossingLevel < s ∧ ∀ p ∈ labels, s - w p ≤ Carrier.crossingLevel := by
  have source := assigned_crossing_minimal P c A src
  have eqn := fun p (hp : p ∈ members c) => assigned_target_weight P src hit hp
  cases c with
  | ordinary ps =>
    have eqw (p : ℕ) (hp : p ∈ ps) := eqn p (List.mem_toFinset.mpr hp)
    dsimp only at source ⊢
    rw [List.map_congr_left eqw]
    exact ⟨source.1,fun p hp => (eqw p hp) ▸ source.2 p hp⟩
  | anchor pivot ps =>
    have eqw (p : ℕ) (hp : p ∈ ps) := eqn p (mem_insert_of_mem (List.mem_toFinset.mpr hp))
    dsimp only at source ⊢
    rw [List.map_congr_left eqw, eqn pivot (mem_insert_self ..)]
    exact ⟨source.1,fun p hp => (eqw p hp) ▸ source.2 p hp⟩

theorem cutoff_of_active_count {k M p m : ℕ} (hk : 0 < k) (hM : k ≤ M)
    (C B : Finset ℕ) (disj : Disjoint C B) (pc : p ∉ C)
    (sub : insert p (C ∪ B) ⊆ k.primeFactors) (count : m+1 ≤ B.card) :
    Carrier.fullPower k p ≤ M/((∏ i ∈ C, Carrier.fullPower k i)*outsideProduct C m) := by
  classical
  have enough : m ≤ (B.erase p).card := by
    by_cases hp : p ∈ B
    · rw [card_erase_of_mem hp]; omega
    · rw [erase_eq_of_not_mem hp]; omega
  obtain ⟨S,hs,hcard⟩ := Finset.exists_subset_card_eq enough
  have inc : S ⊆ B := hs.trans (erase_subset ..)
  rw [← hcard]
  exact outside_cutoff k M hk hM C S p (disj.mono_right inc) pc
    (fun hp => (mem_erase.mp (hs hp)).1 rfl)
    ((insert_subset_insert _ (union_subset_union (Subset.refl C) inc)).trans sub)

theorem component_div_fullPower_le_baseMass (P : Profile) {k p : ℕ} (pr : p.Prime)
    (hk : k ≠ 0) : component P k p / (Carrier.fullPower k p : ℝ) ≤ baseMass P p := by
  unfold component baseMass Carrier.fullPower
  rw [Finset.sum_div]
  simp only [Int.natAbs_natCast, Nat.cast_pow]
  apply sum_le_sum
  intro i _
  split_ifs with h
  · exact div_le_div_of_nonneg_left (P.nonneg ..) (pow_pos (by exact_mod_cast pr.pos) _)
      (pow_le_pow_right₀ (by exact_mod_cast pr.one_le : (1:ℝ) ≤ p)
        ((pr.pow_dvd_iff_le_factorization hk).mp h))
  · simp [div_nonneg (P.nonneg p i) (by positivity : 0 ≤ (p:ℝ)^(i+1))]

theorem refined_exterior_mass (P : Profile) {k W : ℕ} (hk : k ≠ 0) (d : ℝ)
    (C : Finset ℕ) (sub : C ⊆ P.primes) :
    ∑ p ∈ P.primes \ C, ∑ i ∈ range (P.depth p), exteriorIncrement P d W p i / (p:ℝ)^(i+1)
      ≤ P.reciprocalMass - ∑ p ∈ C, component P k p / (Carrier.fullPower k p : ℝ) := by
  apply le_sub_iff_add_le.mpr
  apply (add_le_add (exteriorIncrement_mass ..) (sum_le_sum fun p hp =>
    component_div_fullPower_le_baseMass P (P.prime p (sub hp)) hk)).trans
  exact (sum_sdiff sub).le

theorem assigned_class_exterior_fee (P : Profile) {M k m : ℕ} {c : Carrier.Choice}
    {A : CarrierLabel} (src : k ∈ assignedSources P M c A)
    (many : m ≤ ((k/A.modulus).primeFactors \ A.members).card)
    (S : Finset ℕ) (exts : S ⊆ P.primes \ A.members) {d a : ℝ} (hd : 0 ≤ d)
    (fee : max (P.score k - coefficient) 0 ≤ max ((∑ p ∈ S, min d (component P k p)) - a) 0) :
    let W := (M/A.modulus) / outsideProduct A.members (m-1)
    max (P.score k - coefficient) 0 ≤ max ((∑ p ∈ S, ∑ i ∈ range (P.depth p),
      if p^(i+1) ∣ k/A.modulus then exteriorIncrement P d W p i else 0) - a) 0 := by
  classical
  have cof : ((k/A.modulus : ℕ) : ℤ) ∈ assignedCofactors P M c A := mem_image_of_mem _ src
  have reserve := (assigned_reserve P c A cof (by simpa only [Int.natAbs_natCast] using many)).2
  obtain ⟨bounds,_,assign,he⟩ := mem_filter.mp src
  have hk : 0 < k := (mem_Icc.mp bounds).1
  have hm := congrArg CarrierLabel.members he
  change A.members = members c at hm
  have primes : ∀ q ∈ A.members, Nat.Prime q := fun q hq => Nat.prime_of_mem_primeFactors
    (assigned_members P k c assign (hm ▸ hq))
  have hit : exactClass A.members A.exponent k = 1 := by
    conv_lhs => rw [he]
    exact CarrierLabel.source_matches _ _ _ hk (hm ▸ primes)
  have eqn (p : ℕ) (hp : p ∈ S) := by
    have hout := (mem_sdiff.mp (exts hp)).2
    have pr := P.prime p (mem_sdiff.mp (exts hp)).1
    have val := A.cofactor_valuations primes hk hit p
    rw [if_neg hout] at val
    have dv := Nat.ordProj_dvd (k/A.modulus) p
    change p^((k/A.modulus).factorization p) ∣ k/A.modulus at dv
    rw [val] at dv
    have elig := (Nat.le_div_iff_mul_le (outsideProduct_pos A.members (m-1))).mpr
      (reserve p (k.factorization p) pr (by simpa only [Int.natAbs_natCast] using dv))
    exact assigned_cofactor_site P src pr hout hd elig
  dsimp only
  simpa only [sum_congr rfl eqn] using fee

end Erdos708W1.LowMass
