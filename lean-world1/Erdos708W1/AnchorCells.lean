import Erdos708W1.AnchorMesh
import Erdos708W1.LabelSieve

namespace Erdos708W1.FiniteGeometry
open LowMass Carrier TailArithmetic Finset

private theorem band_counts :
    bandMeshes.map List.length = anchor.map AnchorRow.bands := by decide +kernel

private theorem finite_band {s : AnchorRow} {θ : ℝ} (positive : 0 < θ)
    (regular : θ ≤ (s.tau:ℝ)) (finite : (Tail.edge s:ℝ) < θ) :
    ∃ n < s.bands, (s.tau:ℝ)*(9/10:ℝ)^(n+1) < θ ∧ θ ≤ (s.tau:ℝ)*(9/10:ℝ)^n := by
  have tau := positive.trans_le regular
  obtain ⟨n,a,b⟩ := exists_nat_pow_near_of_lt_one (div_pos positive tau)
    ((div_le_one tau).mpr regular) (by norm_num : (0:ℝ) < 9/10) (by norm_num : (9:ℝ)/10 < 1)
  have hi : θ ≤ (s.tau:ℝ)*(9/10:ℝ)^n := by simpa [mul_comm] using (div_le_iff₀ tau).mp b
  refine ⟨n,?_,by simpa [mul_comm] using (lt_div_iff₀ tau).mp a,hi⟩
  by_contra! h
  have le := pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 9/10) (by norm_num : (9:ℝ)/10 ≤ 1) h
  exact (not_le_of_gt finite) (hi.trans (by simpa [Tail.edge] using mul_le_mul_of_nonneg_left le tau.le))

/-- Locate the actual last companion and crossing overshoot. The finite regular
branch indexes the same mesh as the anchor row and geometric band. -/
theorem assigned_anchor_cell (P : Profile) {M k pivot : ℕ} {ps : List ℕ} {A : CarrierLabel}
    (src : k ∈ assignedSources P M (.anchor pivot ps) A) :
    let w := sourceWeight P k
    let θ := w (ps.getLastD 0)
    let overshoot := w pivot + (ps.map w).sum - crossingLevel
    ∃ i : Fin anchor.length, let s := anchor.get i
      (s.lo:ℝ) < w pivot ∧ w pivot ≤ (s.hi:ℝ) ∧
      0 < overshoot ∧ overshoot ≤ θ ∧
      ((s.tau:ℝ) < θ ∨ θ ≤ (Tail.edge s:ℝ) ∨
        ∃ (row : Fin bandMeshes.length) (band : Fin (bandMeshes.get row).length),
          row.val = i.val ∧ band.val < s.bands ∧
          let u := (s.tau:ℝ)*(9/10:ℝ)^band.val
          let l := u*(9/10:ℝ)
          l < θ ∧ θ ≤ u ∧ ∃ b ∈ meshes.get ((bandMeshes.get row).get band),
            (b.xlo:ℝ) ≤ 32*((θ-l)/(u-l)) ∧ 32*((θ-l)/(u-l)) ≤ b.xhi ∧
            (b.ylo:ℝ) ≤ 8*(overshoot/θ) ∧ 8*(overshoot/θ) ≤ b.yhi) := by
  intro w θ overshoot
  obtain ⟨s,hs,sl,sr,_⟩ := assigned_anchor_source P src
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hs
  have cross := assigned_crossing_minimal P (.anchor pivot ps) A src
  change crossingLevel < w pivot + (ps.map w).sum ∧ _ at cross
  have nonempty : ps ≠ [] := by
    rintro rfl
    have := cross.1
    simp only [List.map_nil,List.sum_nil,add_zero] at this
    have cap : w pivot ≤ 1 := (sourceWeight_bounds P k pivot).2
    norm_num [crossingLevel] at this
    linarith
  have last : ps.getLastD 0 ∈ ps := by
    cases ps with
    | nil => contradiction
    | cons => rw [List.getLastD_cons]; exact List.getLastD_mem_cons
  have opos : 0 < overshoot := sub_pos.mpr cross.1
  have lastBound := cross.2 _ last
  change w pivot + (ps.map w).sum - θ ≤ crossingLevel at lastBound
  have ou : overshoot ≤ θ := by dsimp [overshoot]; linarith
  have pos := opos.trans_le ou
  refine ⟨i,sl,sr,opos,ou,?_⟩
  by_cases reg : θ ≤ ((anchor.get i).tau:ℝ)
  swap
  · exact Or.inl (lt_of_not_ge reg)
  by_cases tail : θ ≤ (Tail.edge (anchor.get i):ℝ)
  · exact Or.inr (Or.inl tail)
  obtain ⟨n,hn,lo,hi⟩ := finite_band pos reg (lt_of_not_ge tail)
  let row : Fin bandMeshes.length := ⟨i.val,by change i.val < 32; exact i.isLt⟩
  have eqn : (bandMeshes.get row).length = (anchor.get i).bands := by
    have eqn := congrArg (fun xs : List ℕ => xs[i.val]?) band_counts
    have idx : i.val < bandMeshes.length := row.isLt
    simpa [row,List.getElem?_eq_getElem,i.isLt,idx] using eqn
  let band : Fin (bandMeshes.get row).length := ⟨n,eqn ▸ hn⟩
  let u := ((anchor.get i).tau:ℝ)*(9/10:ℝ)^n
  let l := u*(9/10:ℝ)
  have lower : l < θ := by simpa [l,u,pow_succ,mul_assoc] using lo
  have upper : θ ≤ u := hi
  have width := sub_pos.mpr (lower.trans_le upper)
  have box := select_anchor_rectangle row band (div_nonneg (sub_nonneg.mpr lower.le) width.le)
    ((div_le_one width).mpr (sub_le_sub_right upper l)) (div_nonneg opos.le pos.le)
    ((div_le_one pos).mpr ou)
  exact Or.inr (Or.inr ⟨row,band,rfl,hn,lower,upper,box⟩)

/-- A regular rectangle supplies the normalized moment threshold
`delta / u + 1 - f`, where `f` bounds the fractional crossing overshoot. -/
theorem regular_anchor_cell_fee (P : Profile) {M k pivot reserve : ℕ}
    {ps bases : List ℕ} {A : CarrierLabel}
    (src : k ∈ assignedSources P M (.anchor pivot ps) A) (s : AnchorRow) (hs : s ∈ anchor)
    (order : (powerOrder k.primeFactors k).reverse = pivot :: reserve :: bases)
    (labels : ps = firstCross (sourceWeight P k) (sourceWeight P k pivot) (weightOrder P k bases))
    (cap : sourceWeight P k pivot ≤ (s.hi:ℝ))
    {u f : ℝ} (scale : sourceWeight P k (ps.getLastD 0) ≤ u)
    (frac : sourceWeight P k pivot + (ps.map (sourceWeight P k)).sum - crossingLevel ≤
      f * sourceWeight P k (ps.getLastD 0)) :
    let θ := sourceWeight P k (ps.getLastD 0)
    ∃ tail, weightOrder P k bases = ps ++ tail ∧
      (P.score k - coefficient)/θ ≤
        (∑ p ∈ (reserve :: tail).toFinset, min (sourceWeight P k p) θ)/θ -
          ((Tail.anchorD s:ℝ)/u + 1 - f) := by
  classical
  intro θ
  obtain ⟨hp,_⟩ := anchor_regular_source P src s hs order labels cap
  change 0 < θ at hp
  obtain ⟨bounds,pos,_,_⟩ := Finset.mem_filter.mp src
  have non : ps ≠ [] := by
    rintro rfl
    have h := (assigned_crossing_minimal P _ _ src).1
    simp [crossingLevel] at h
    linarith [(sourceWeight_bounds P k pivot).2]
  have last : ps.getLastD 0 ∈ ps := by
    cases ps with
    | nil => contradiction
    | cons => rw [List.getLastD_cons]; exact List.getLastD_mem_cons
  have lastBase := weightOrder_subset P k bases (firstCross_subset _ _ _ (labels ▸ last))
  rw [← labels] at lastBase
  have dom := anchor_dominates_rest P src order
  have hi : (s.hi:ℝ) ≤ 1 := by
    have tab : anchor.all (fun t => decide (t.hi ≤ 1)) := by decide +kernel
    exact_mod_cast of_decide_eq_true (List.all_eq_true.mp tab s hs)
  have delta : (Tail.anchorD s:ℝ) = (coefficient:ℝ)-(s.hi:ℝ)-crossingLevel := by
    simp [Tail.anchorD,coefficient,threshold,eta,crossingLevel]; ring
  have dpos : 0 ≤ (coefficient:ℝ)-(s.hi:ℝ)-crossingLevel := by
    norm_num [coefficient,crossingLevel]; linarith
  let w := sourceWeight P k
  obtain ⟨tail,hTail,fee,_⟩ := assigned_crossing_exterior P src [pivot] bases (reserve := reserve)
    order (s.hi:ℝ) θ θ (crossingLevel + f*θ) (w pivot) (by simp [w]) ps labels
    (by simp [members]) ((sourceWeight_bounds ..).2.trans (by norm_num [crossingLevel]))
    ((dom reserve (by simp)).trans cap) hp dpos
    ⟨le_rfl,le_rfl,(dom _ (List.mem_cons_of_mem _ lastBase)).trans cap⟩ (by dsimp [w,θ]; linarith)
  refine ⟨tail,hTail,?_⟩
  have hpos := sub_pos.mpr pos
  rw [max_eq_left hpos.le,le_max_iff] at fee
  have raw := fee.resolve_right (not_le_of_gt hpos)
  have relax := div_le_div_of_nonneg_left dpos hp scale
  rw [delta]
  apply le_trans _ (sub_le_sub_left (sub_le_sub_right (add_le_add_right relax 1) f) _)
  apply (div_le_iff₀ hp).mpr
  simp only [sub_mul, add_mul, div_mul_cancel₀ _ hp.ne', one_mul]
  linarith only [raw]

private theorem anchor_exterior_fee (P : Profile) {M k pivot reserve : ℕ} {ps bases tail : List ℕ}
    {A : CarrierLabel} (src : k ∈ assignedSources P M (.anchor pivot ps) A)
    (order : (powerOrder k.primeFactors k).reverse = pivot :: reserve :: bases)
    (parts : weightOrder P k bases = ps ++ tail) {d a : ℝ} (hd : 0 < d)
    (fee : (P.score k-coefficient)/d ≤
      (∑ p ∈ (reserve :: tail).toFinset, min (sourceWeight P k p) d)/d-a) :
    (P.score k-coefficient)/d ≤
      (∑ p ∈ P.primes \ A.members, min d (component P k p))/d-a := by
  classical
  have hp := sub_pos.mpr (mem_filter.mp src).2.1
  have eqn : a = a*d/d := (mul_div_cancel_right₀ a hd.ne').symm
  rw [eqn,← sub_div, div_le_div_iff_of_pos_right hd] at fee
  obtain ⟨S,sub,charged⟩ := anchor_charging_set P src order parts hd.le (max_le_max fee (le_refl 0))
  rw [max_eq_left hp.le, le_max_iff] at charged
  have raw := charged.resolve_right (not_le_of_gt hp)
  rw [eqn,← sub_div, div_le_div_iff_of_pos_right hd]
  apply raw.trans
  apply sub_le_sub_right
  exact sum_le_sum_of_subset_of_nonneg sub (fun p _ _ => le_min hd.le
    (sum_nonneg fun i _ => by split <;> first | exact P.nonneg p i | rfl))

/-- Either finite anchor source formula feeds the same partial-moment theorem.
Here the regular rectangle uses its upper scale and upper overshoot fraction. -/
theorem regular_anchor_class_moment (P : Profile) {M k pivot : ℕ} {ps : List ℕ} {A : CarrierLabel}
    (src : k ∈ assignedSources P M (.anchor pivot ps) A) (s : AnchorRow) (hs : s ∈ anchor)
    (cap : sourceWeight P k pivot ≤ (s.hi:ℝ)) {u f : ℝ}
    (scale : sourceWeight P k (ps.getLastD 0) ≤ u)
    (frac : sourceWeight P k pivot + (ps.map (sourceWeight P k)).sum - crossingLevel ≤
      f*sourceWeight P k (ps.getLastD 0)) {H D : ℝ} (r : ℕ)
    (hD : 0 < D) (mass : ∑ p ∈ P.primes \ A.members, baseMass P p ≤ H) :
    let θ := sourceWeight P k (ps.getLastD 0)
    let a := (Tail.anchorD s:ℝ)/u + 1 - f
    let ρ := ∏ p ∈ A.members, (1-1/(p:ℝ))
    let v := ⌊r*a/((r:ℝ)-1)⌋₊
    0 ≤ a → 2 ≤ r → r ≤ ⌊a⌋₊+1 → D ≤ ρ*(outsideProduct A.members (⌊a⌋₊+1-r):ℝ) →
      (∑ n ∈ assignedSources P M (.anchor pivot ps) A, (P.score n-coefficient)/θ) /
        (((M/A.modulus:ℕ):ℝ)*ρ) ≤ (v-a)*(H/θ)^r/(v.descFactorial r:ℝ)*(1+2^(A.members.card-1)/D) := by
  classical
  intro θ a ρ v ha hr hrm ex
  obtain ⟨_,_,_,_,reserve,bases,order,_,labels⟩ := assigned_anchor_row P src
  have positive := (anchor_regular_source P src s hs order labels cap).1
  have non : ps ≠ [] := by
    rintro rfl
    have h := (assigned_crossing_minimal P _ _ src).1
    simp [crossingLevel] at h
    linarith [(sourceWeight_bounds P k pivot).2]
  have last : ps.getLastD 0 ∈ ps := by
    cases ps with
    | nil => contradiction
    | cons => rw [List.getLastD_cons]; exact List.getLastD_mem_cons
  have cof : ((k/A.modulus:ℕ):ℤ) ∈ assignedCofactors P M (.anchor pivot ps) A := mem_image_of_mem _ src
  have pr := (assignedCofactors_properties P M _ _ cof).2.2
  have ρpos : 0 < ρ := prod_pos fun p hp => sub_pos.mpr
    ((div_lt_one (by exact_mod_cast (pr p hp).pos)).mpr (by exact_mod_cast (pr p hp).one_lt))
  have memEq := congrArg CarrierLabel.members (mem_filter.mp src).2.2.2
  change A.members = insert pivot ps.toFinset at memEq
  have mom := assigned_partial_moment P src A.members Subset.rfl (memEq ▸ insert_nonempty ..)
    positive ha r hr hrm hD ex mass (by
      intro n hn
      have sameP := assigned_key_weights_eq P src hn (mem_insert_self pivot ps.toFinset)
      have same (p : ℕ) (hp : p ∈ ps) : sourceWeight P n p = sourceWeight P k p := assigned_key_weights_eq P src hn
        (mem_insert_of_mem (List.mem_toFinset.mpr hp))
      have sameL := same _ last
      have eqMap := List.map_congr_left (f := sourceWeight P n) (g := sourceWeight P k) same
      obtain ⟨_,_,_,_,q,bs,o,_,ls⟩ := assigned_anchor_row P hn
      obtain ⟨tail,parts,fee⟩ := regular_anchor_cell_fee P hn s hs o ls (sameP ▸ cap)
        (sameL ▸ scale) (by rw [sameP,eqMap,sameL]; exact frac)
      simpa only [sameL] using anchor_exterior_fee P hn o parts (sameL ▸ positive) fee)
  change _ ≤ (v-a)*(H/θ)^r/(v.descFactorial r:ℝ)*min (1/ρ) (ρ/ρ+_) at mom
  rw [div_self ρpos.ne'] at mom
  apply mom.trans (mul_le_mul_of_nonneg_left (min_le_right ..) ?_)
  have vge := (source_floor_majorant a ha r hr hrm).2.1
  have hH : 0 ≤ H := (sum_nonneg fun p _ => sum_nonneg fun i _ =>
    div_nonneg (P.nonneg p i) (by positivity)).trans mass
  exact div_nonneg (mul_nonneg (sub_nonneg.mpr vge) (pow_nonneg (div_nonneg hH positive.le) _)) (Nat.cast_nonneg _)

theorem overflow_anchor_class_moment (P : Profile) {M k pivot : ℕ} {ps : List ℕ} {A : CarrierLabel}
    (src : k ∈ assignedSources P M (.anchor pivot ps) A) (s : AnchorRow) (hs : s ∈ anchor)
    (lo : (s.lo:ℝ) < sourceWeight P k pivot) (hi : sourceWeight P k pivot ≤ (s.hi:ℝ))
    (overflow : (s.tau:ℝ) < sourceWeight P k (ps.getLastD 0)) {H D : ℝ} (r : ℕ)
    (hD : 0 < D) (mass : ∑ p ∈ P.primes \ A.members, baseMass P p ≤ H) :
    let d := (s.tau:ℝ)
    let a := (Tail.anchorD s:ℝ)/d
    let ρ := ∏ p ∈ A.members, (1-1/(p:ℝ))
    let v := ⌊r*a/((r:ℝ)-1)⌋₊
    0 ≤ a → 2 ≤ r → r ≤ ⌊a⌋₊+1 → D ≤ ρ*(outsideProduct A.members (⌊a⌋₊+1-r):ℝ) →
      (∑ n ∈ assignedSources P M (.anchor pivot ps) A, (P.score n-coefficient)/d) /
        (((M/A.modulus:ℕ):ℝ)*ρ) ≤ (v-a)*(H/d)^r/(v.descFactorial r:ℝ) *
          min (1/ρ) (1+2^(A.members.card-1)/D) := by
  classical
  intro d a ρ v ha hr hrm ex
  have dpos : 0 < d := by
    have tab : anchor.all (fun t => decide (0 < t.tau)) := by decide +kernel
    change 0 < (s.tau:ℝ)
    exact_mod_cast of_decide_eq_true (List.all_eq_true.mp tab s hs)
  have non : ps ≠ [] := by
    rintro rfl
    have h := (assigned_crossing_minimal P _ _ src).1
    simp [crossingLevel] at h
    linarith [(sourceWeight_bounds P k pivot).2]
  have last : ps.getLastD 0 ∈ ps := by
    cases ps with
    | nil => contradiction
    | cons => rw [List.getLastD_cons]; exact List.getLastD_mem_cons
  have cof : ((k/A.modulus:ℕ):ℤ) ∈ assignedCofactors P M (.anchor pivot ps) A := mem_image_of_mem _ src
  have pr := (assignedCofactors_properties P M _ _ cof).2.2
  have ρpos : 0 < ρ := prod_pos fun p hp => sub_pos.mpr
    ((div_lt_one (by exact_mod_cast (pr p hp).pos)).mpr (by exact_mod_cast (pr p hp).one_lt))
  have memEq := congrArg CarrierLabel.members (mem_filter.mp src).2.2.2
  change A.members = insert pivot ps.toFinset at memEq
  have mom := assigned_partial_moment P src A.members Subset.rfl (memEq ▸ insert_nonempty ..)
    dpos ha r hr hrm hD ex mass (by
      intro n hn
      have sameP := assigned_key_weights_eq P src hn (mem_insert_self pivot ps.toFinset)
      have sameL := assigned_key_weights_eq P src hn (mem_insert_of_mem (List.mem_toFinset.mpr last))
      obtain ⟨t,ht,tl,tr,pos,q,bs,tail,order,parts,fee,_⟩ := assigned_anchor_source P hn
      rw [sameP] at tl tr
      obtain rfl := anchor_row_unique hs ht lo hi tl tr
      rw [min_eq_right (sameL ▸ overflow.le)] at fee
      apply anchor_exterior_fee P hn order parts dpos
      have positive := sub_pos.mpr (mem_filter.mp hn).2.1
      rw [max_eq_left positive.le,le_max_iff] at fee
      rw [← sub_div]
      exact div_le_div_of_nonneg_right (fee.resolve_right (not_le_of_gt positive)) dpos.le)
  change _ ≤ _ * min (1/ρ) (ρ/ρ+_) at mom
  simpa only [div_self ρpos.ne'] using mom

/-- Recover the companion-count cutoff and both terms in the regular
rectangle's target gap from the same normalized source coordinates. -/
theorem regular_anchor_count_gap (P : Profile) {M k pivot : ℕ} {ps : List ℕ} {A : CarrierLabel}
    (src : k ∈ assignedSources P M (.anchor pivot ps) A)
    {l lo fl fu : ℝ} (hl : 0 < l) (fl0 : 0 ≤ fl)
    (lower : l ≤ sourceWeight P k (ps.getLastD 0)) (pivotLo : lo ≤ sourceWeight P k pivot) :
    let θ := sourceWeight P k (ps.getLastD 0)
    let total := sourceWeight P k pivot + (ps.map (sourceWeight P k)).sum
    let n := ps.toFinset.card
    fl*θ ≤ total-crossingLevel → total-crossingLevel ≤ fu*θ →
      n ≤ ⌊(crossingLevel-lo)/l + fu⌋₊ ∧
      max ((eta:ℝ)+l*fl) (lo+n*l-1) ≤ total-1 := by
  classical
  intro θ total n bottom top
  let w := sourceWeight P k
  have hpos := (mem_filter.mp src).2.1
  have bounds := (mem_filter.mp src).1
  obtain ⟨_,_,_,_,r,bs,order,_,lab⟩ := assigned_anchor_row P src
  have stop := (both_crossings P (r :: bs) (mem_Icc.mp bounds).1 hpos order).2
  obtain ⟨pre,q,tl,parts,cross,_,_⟩ := firstCross_split w (w pivot) (weightOrder P k bs)
    ((sourceWeight_bounds ..).2.trans (by norm_num [crossingLevel])) stop
  have eqn := lab.trans cross
  have last : ps.getLastD 0 = q := by simp [eqn]
  have sorted := weightOrder_decreasing P k bs
  rw [parts] at sorted
  have least (p : ℕ) (hp : p ∈ ps) : θ ≤ w p := by
    change w (ps.getLastD 0) ≤ w p
    rw [last]
    rw [eqn] at hp
    rcases List.mem_append.mp hp with h | h
    · exact (List.pairwise_append.mp sorted).2.2 p h q (by simp)
    · rw [List.mem_singleton.mp h]
  have sumLower (xs : List ℕ) (h : ∀ p ∈ xs, θ ≤ w p) :
      (xs.length:ℝ)*θ ≤ (xs.map w).sum := by
    induction xs with
    | nil => simp
    | cons p xs ih =>
      have t := ih (fun i hi => h i (List.mem_cons_of_mem _ hi))
      have hp := h p (by simp)
      simp only [List.length_cons,Nat.cast_add,Nat.cast_one,add_mul,one_mul,List.map_cons,List.sum_cons]
      linarith
  have θp := hl.trans_le lower
  have countW := (mul_le_mul_of_nonneg_right
    (show (n:ℝ) ≤ ps.length by exact_mod_cast List.toFinset_card_le ps) θp.le).trans (sumLower ps least)
  have allowance : 0 ≤ crossingLevel-lo := sub_nonneg.mpr (pivotLo.trans
    ((sourceWeight_bounds ..).2.trans (by norm_num [crossingLevel])))
  have relax := div_le_div_of_nonneg_left allowance hl lower
  have upper : (n:ℝ) ≤ (crossingLevel-lo)/θ+fu := by
    rw [← sub_le_iff_le_add,le_div_iff₀ θp]
    dsimp [total,w] at top countW
    linarith
  refine ⟨Nat.le_floor (upper.trans (add_le_add_right relax _)),max_le ?_ ?_⟩
  · have := mul_le_mul_of_nonneg_left lower fl0
    norm_num [crossingLevel,eta] at bottom ⊢
    linarith
  · have h := (mul_le_mul_of_nonneg_left lower (Nat.cast_nonneg n)).trans countW
    dsimp [total,w] at *
    linarith

end Erdos708W1.FiniteGeometry
