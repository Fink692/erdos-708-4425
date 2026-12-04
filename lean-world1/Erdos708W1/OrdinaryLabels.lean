import Erdos708W1.OrdinaryStrips

namespace Erdos708W1.FiniteGeometry
open LowMass Carrier Finset

def smallPrimes : Finset ℕ := {2,3,5,7}

def mask (C : Finset ℕ) : ℕ :=
  (if 2 ∈ C then 1 else 0) + (if 3 ∈ C then 2 else 0) +
  (if 5 ∈ C then 4 else 0) + (if 7 ∈ C then 8 else 0)

def exactCode (C : Finset ℕ) (square : Bool) : ℤ :=
  ((C.prod fun p => if p = 2 ∧ square then 4 else p : ℕ) : ℤ)

def hasCode (t : Slice) (c : ℤ) : Bool := t.rows.any fun r => decide (r.code = c)

def labelsOK (h : ℕ) (s : Strip) (t : Slice) : Bool :=
  decide (∀ C ∈ smallPrimes.powerset,
    ((h ≤ 3 ∧ C.card = h) → hasCode t (exactCode C false) = true ∧ hasCode t (exactCode C true) = true) ∧
    (C.card ≤ h → hasCode t (if h ≤ 6 ∧ (1/8:ℚ) ≤ s.lo then -1-(mask C:ℤ) else 0) = true))

theorem small_power_options {p e : ℕ} (prime : p.Prime) (ep : 0 < e) (small : p^e ≤ 7) :
    p ∈ smallPrimes ∧ p^e = (if p = 2 ∧ p^e = 4 then 4 else p) := by
  have base : p ≤ p^e := by simpa using Nat.pow_le_pow_right prime.pos ep
  have tw : 2^e ≤ 7 := (Nat.pow_le_pow_left prime.two_le _).trans small
  have em : e ≤ 2 := by
    by_contra! h
    have := Nat.pow_le_pow_right (by decide : 0 < 2) (show 3 ≤ e by omega)
    omega
  have pu := base.trans small
  interval_cases p <;> interval_cases e <;> norm_num [smallPrimes] at *

theorem exact_small_label (A : CarrierLabel) (pr : ∀ p ∈ A.members, p.Prime)
    (active : ∀ p ∈ A.members, 0 < A.exponent p)
    (small : ∀ p ∈ A.members, p^(A.exponent p) ≤ 7) :
    A.members ⊆ smallPrimes ∧
      (A.modulus:ℤ) = exactCode A.members (decide (2^(A.exponent 2) = 4)) := by
  classical
  have opt := fun p (hp : p ∈ A.members) => small_power_options (pr p hp) (active p hp) (small p hp)
  refine ⟨fun p hp => (opt p hp).1,?_⟩
  unfold exactCode CarrierLabel.modulus
  congr 1
  apply prod_congr rfl
  intro p hp
  by_cases h : p = 2
  · subst p; simpa using (opt 2 hp).2
  · simpa [h] using (opt p hp).2

theorem select_label {h : ℕ} {s : Strip} {t : Slice} (valid : labelsOK h s t = true)
    (A : CarrierLabel) (card : A.members.card = h)
    (pr : ∀ p ∈ A.members, p.Prime) (active : ∀ p ∈ A.members, 0 < A.exponent p) :
    let C := A.members ∩ smallPrimes
    let code : ℤ := if h ≤ 3 ∧ ∀ p ∈ A.members, p^(A.exponent p) ≤ 7 then A.modulus
      else if h ≤ 6 ∧ (1/8:ℚ) ≤ s.lo then -1-(mask C:ℤ) else 0
    ∃ r ∈ t.rows, r.code = code := by
  classical
  intro C code
  have lookup (D : Finset ℕ) (sub : D ⊆ smallPrimes) :=
    (of_decide_eq_true valid) D (mem_powerset.mpr sub)
  have has : hasCode t code := by
    dsimp only [code]
    split
    next he =>
      obtain ⟨sub,eqn⟩ := exact_small_label A pr active he.2
      have ok := lookup A.members sub
      have yes : h ≤ 3 ∧ A.members.card = h := ⟨he.1,card⟩
      obtain ⟨noSquare,square⟩ := ok.1 yes
      rw [eqn]
      cases decide (2^A.exponent 2 = 4)
      · exact noSquare
      · exact square
    next =>
      have le : C.card ≤ h := card ▸ card_le_card inter_subset_left
      have ok := lookup C inter_subset_right
      exact ok.2 le
  obtain ⟨r,hr,eqn⟩ := List.any_eq_true.mp has
  exact ⟨r,hr,of_decide_eq_true eqn⟩

def stripsLabelsOK (h : ℕ) (strips : List Strip) : Bool :=
  strips.all fun s => s.slices.all (labelsOK h s)

private theorem labels2_checked : stripsLabelsOK 2 strips2 = true := by decide +kernel
private theorem labels3_checked : stripsLabelsOK 3 strips3 = true := by decide +kernel
private theorem labels4_checked : stripsLabelsOK 4 strips4 = true := by decide +kernel
private theorem labels5_checked : stripsLabelsOK 5 strips5 = true := by decide +kernel
private theorem labels6_checked : stripsLabelsOK 6 strips6 = true := by decide +kernel
private theorem labels7_checked : stripsLabelsOK 7 strips7 = true := by decide +kernel
private theorem labels8_checked : stripsLabelsOK 8 strips8 = true := by decide +kernel
private theorem labels9_checked : stripsLabelsOK 9 strips9 = true := by decide +kernel
private theorem labels10_checked : stripsLabelsOK 10 strips10 = true := by decide +kernel
private theorem labels11_checked : stripsLabelsOK 11 strips11 = true := by decide +kernel
private theorem labels12_checked : stripsLabelsOK 12 strips12 = true := by decide +kernel
private theorem labels13_checked : stripsLabelsOK 13 strips13 = true := by decide +kernel
private theorem labels14_checked : stripsLabelsOK 14 strips14 = true := by decide +kernel
private theorem labels15_checked : stripsLabelsOK 15 strips15 = true := by decide +kernel
private theorem labels16_checked : stripsLabelsOK 16 strips16 = true := by decide +kernel
private theorem labels17_checked : stripsLabelsOK 17 strips17 = true := by decide +kernel
private theorem labels18_checked : stripsLabelsOK 18 strips18 = true := by decide +kernel
private theorem labels19_checked : stripsLabelsOK 19 strips19 = true := by decide +kernel
private theorem labels20_checked : stripsLabelsOK 20 strips20 = true := by decide +kernel
private theorem labels21_checked : stripsLabelsOK 21 strips21 = true := by decide +kernel
private theorem labels22_checked : stripsLabelsOK 22 strips22 = true := by decide +kernel
private theorem labels23_checked : stripsLabelsOK 23 strips23 = true := by decide +kernel
private theorem labels24_checked : stripsLabelsOK 24 strips24 = true := by decide +kernel
private theorem labels25_checked : stripsLabelsOK 25 strips25 = true := by decide +kernel
private theorem labels26_checked : stripsLabelsOK 26 strips26 = true := by decide +kernel
private theorem labels27_checked : stripsLabelsOK 27 strips27 = true := by decide +kernel
private theorem labels28_checked : stripsLabelsOK 28 strips28 = true := by decide +kernel
private theorem labels29_checked : stripsLabelsOK 29 strips29 = true := by decide +kernel
private theorem labels30_checked : stripsLabelsOK 30 strips30 = true := by decide +kernel
private theorem labels31_checked : stripsLabelsOK 31 strips31 = true := by decide +kernel
private theorem labels32_checked : stripsLabelsOK 32 strips32 = true := by decide +kernel
private theorem labels33_checked : stripsLabelsOK 33 strips33 = true := by decide +kernel
private theorem labels34_checked : stripsLabelsOK 34 strips34 = true := by decide +kernel
private theorem labels35_checked : stripsLabelsOK 35 strips35 = true := by decide +kernel
private theorem labels36_checked : stripsLabelsOK 36 strips36 = true := by decide +kernel
private theorem labels37_checked : stripsLabelsOK 37 strips37 = true := by decide +kernel
private theorem labels38_checked : stripsLabelsOK 38 strips38 = true := by decide +kernel
private theorem labels39_checked : stripsLabelsOK 39 strips39 = true := by decide +kernel
private theorem labels40_checked : stripsLabelsOK 40 strips40 = true := by decide +kernel
private theorem labels41_checked : stripsLabelsOK 41 strips41 = true := by decide +kernel
private theorem labels42_checked : stripsLabelsOK 42 strips42 = true := by decide +kernel
private theorem labels43_checked : stripsLabelsOK 43 strips43 = true := by decide +kernel
private theorem labels44_checked : stripsLabelsOK 44 strips44 = true := by decide +kernel
private theorem labels45_checked : stripsLabelsOK 45 strips45 = true := by decide +kernel
private theorem labels46_checked : stripsLabelsOK 46 strips46 = true := by decide +kernel
private theorem labels47_checked : stripsLabelsOK 47 strips47 = true := by decide +kernel
private theorem labels48_checked : stripsLabelsOK 48 strips48 = true := by decide +kernel
private theorem labels49_checked : stripsLabelsOK 49 strips49 = true := by decide +kernel
private theorem labels50_checked : stripsLabelsOK 50 strips50 = true := by decide +kernel
private theorem labels51_checked : stripsLabelsOK 51 strips51 = true := by decide +kernel
private theorem labels52_checked : stripsLabelsOK 52 strips52 = true := by decide +kernel
private theorem labels53_checked : stripsLabelsOK 53 strips53 = true := by decide +kernel
private theorem labels54_checked : stripsLabelsOK 54 strips54 = true := by decide +kernel
private theorem labels55_checked : stripsLabelsOK 55 strips55 = true := by decide +kernel
private theorem labels56_checked : stripsLabelsOK 56 strips56 = true := by decide +kernel
private theorem labels57_checked : stripsLabelsOK 57 strips57 = true := by decide +kernel
private theorem labels58_checked : stripsLabelsOK 58 strips58 = true := by decide +kernel
private theorem labels59_checked : stripsLabelsOK 59 strips59 = true := by decide +kernel
private theorem labels60_checked : stripsLabelsOK 60 strips60 = true := by decide +kernel
private theorem labels61_checked : stripsLabelsOK 61 strips61 = true := by decide +kernel
private theorem labels62_checked : stripsLabelsOK 62 strips62 = true := by decide +kernel
private theorem labels63_checked : stripsLabelsOK 63 strips63 = true := by decide +kernel
private theorem labels64_checked : stripsLabelsOK 64 strips64 = true := by decide +kernel
private theorem labels65_checked : stripsLabelsOK 65 strips65 = true := by decide +kernel
private theorem labels66_checked : stripsLabelsOK 66 strips66 = true := by decide +kernel
private theorem labels67_checked : stripsLabelsOK 67 strips67 = true := by decide +kernel

theorem ordinary_labels_checked {h : ℕ} (lo : 2 ≤ h) (hi : h ≤ 67) :
    stripsLabelsOK h (ordinaryStrips h) = true := by
  interval_cases h
  · exact labels2_checked
  · exact labels3_checked
  · exact labels4_checked
  · exact labels5_checked
  · exact labels6_checked
  · exact labels7_checked
  · exact labels8_checked
  · exact labels9_checked
  · exact labels10_checked
  · exact labels11_checked
  · exact labels12_checked
  · exact labels13_checked
  · exact labels14_checked
  · exact labels15_checked
  · exact labels16_checked
  · exact labels17_checked
  · exact labels18_checked
  · exact labels19_checked
  · exact labels20_checked
  · exact labels21_checked
  · exact labels22_checked
  · exact labels23_checked
  · exact labels24_checked
  · exact labels25_checked
  · exact labels26_checked
  · exact labels27_checked
  · exact labels28_checked
  · exact labels29_checked
  · exact labels30_checked
  · exact labels31_checked
  · exact labels32_checked
  · exact labels33_checked
  · exact labels34_checked
  · exact labels35_checked
  · exact labels36_checked
  · exact labels37_checked
  · exact labels38_checked
  · exact labels39_checked
  · exact labels40_checked
  · exact labels41_checked
  · exact labels42_checked
  · exact labels43_checked
  · exact labels44_checked
  · exact labels45_checked
  · exact labels46_checked
  · exact labels47_checked
  · exact labels48_checked
  · exact labels49_checked
  · exact labels50_checked
  · exact labels51_checked
  · exact labels52_checked
  · exact labels53_checked
  · exact labels54_checked
  · exact labels55_checked
  · exact labels56_checked
  · exact labels57_checked
  · exact labels58_checked
  · exact labels59_checked
  · exact labels60_checked
  · exact labels61_checked
  · exact labels62_checked
  · exact labels63_checked
  · exact labels64_checked
  · exact labels65_checked
  · exact labels66_checked
  · exact labels67_checked

theorem assigned_ordinary_row (P : Profile) {M k : ℕ} {ps : List ℕ} {A : CarrierLabel}
    (src : k ∈ assignedSources P M (.ordinary ps) A)
    (finite : 1/64 < sourceWeight P k (ps.getLastD 0)) :
    let θ := sourceWeight P k (ps.getLastD 0)
    let h := ps.length
    let S := (ps.map (sourceWeight P k)).sum
    ∃ s ∈ ordinaryStrips h, (s.lo:ℝ) < θ ∧ θ ≤ (s.hi:ℝ) ∧
      let L := max crossingLevel (h*(s.lo:ℝ))
      let U := min (crossingLevel+(s.hi:ℝ)) (h-1+(s.hi:ℝ))
      ∃ t ∈ s.slices, L+(t.lo:ℝ)*(U-L) ≤ S ∧ S ≤ L+(t.hi:ℝ)*(U-L) ∧
        ∃ r ∈ t.rows, r.code =
          (if h ≤ 3 ∧ ∀ p ∈ A.members, p^(A.exponent p) ≤ 7 then (A.modulus:ℤ)
           else if h ≤ 6 ∧ (1/8:ℚ) ≤ s.lo then -1-(mask (A.members ∩ smallPrimes):ℤ) else 0) := by
  classical
  obtain ⟨s,hs,lo,hi,t,ht,fl,fu⟩ := assigned_ordinary_cell P src finite
  obtain ⟨h2,h67,_⟩ := ordinary_finite_domain P src finite
  have ok := List.all_eq_true.mp (List.all_eq_true.mp (ordinary_labels_checked h2 h67) s hs) t ht
  obtain ⟨_,_,assn,lab⟩ := mem_filter.mp src
  have eqn := congrArg CarrierLabel.members lab
  change A.members = ps.toFinset at eqn
  have subs (p : ℕ) (hp : p ∈ A.members) := assigned_members P k _ assn (eqn ▸ hp)
  have n := (ordinary_selected_weights P src).1
  have card : A.members.card = ps.length := by rw [eqn,List.toFinset_card_of_nodup n]
  refine ⟨s,hs,lo,hi,t,ht,fl,fu,select_label ok A card (fun p hp => Nat.prime_of_mem_primeFactors (subs p hp)) ?_⟩
  intro p hp
  have mem : p ∈ members (.ordinary ps) := by change p ∈ ps.toFinset; rwa [eqn] at hp
  have m := Nat.mem_primeFactors.mp (subs p hp)
  have pp := (m.1.factorization_pos_of_dvd m.2.2 m.2.1)
  simpa [lab,CarrierLabel.atSource,mem] using pp

end Erdos708W1.FiniteGeometry