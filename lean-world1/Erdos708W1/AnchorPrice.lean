import Erdos708W1.AnchorBucketSelection

namespace Erdos708W1.FiniteGeometry
open FiniteBudget TailArithmetic LowMass Carrier Finset

/-- Information used when adding an anchor's share to its paying bucket.
The index of a finite band is retained even for an overflow cell. -/
def AnchorPriceFits (s : AnchorRow) (b : Bucket) (A : CarrierLabel)
    (M n : ℕ) (θ : ℝ) (price : KeyPrice) : Prop :=
  let d := min θ (s.tau:ℝ)
  (∃ j : ℕ, let base := (Tail.edge s:ℝ)*(9/10:ℝ)^(j+1)
    base < d ∧ price = ⟨.band base d s.alpha,M/(A.modulus*outsideProduct A.members ⌊(Tail.anchorD s:ℝ)/d⌋₊),
      (s.radius:ℝ)^((1/(Tail.edge s:ℝ))*(10/9:ℝ)^j) /
        ((s.alpha:ℝ)*(eta:ℝ)*(1-(Tail.anchorErr s:ℝ)))⟩) ∨
  ∃ (j : ℕ) (band : Band) (packed : ℕ) (l : ℚ), b.bands[j]? = some band ∧
    packed ∈ band.cells ∧ let base := s.tau*(9/10)^j*(9/10)
    0 < base ∧ (base:ℝ) ≤ d ∧ 0 < l ∧ (l:ℝ) ≤ θ ∧
      price = anchorCellPrice s base l n b.races.length packed M A d

theorem assigned_anchor_price (P : Profile) {M k p : ℕ} {ps : List ℕ} {A : CarrierLabel}
    (src : k ∈ assignedSources P M (.anchor p ps) A) (z : ℤ)
    (low : P.reciprocalMass < (H:ℝ)) (cells : FiniteCellSoundness) :
    ∃ (price : KeyPrice) (i : Fin anchor.length) (b : Bucket),
      buckets[i.val+1]? = some b ∧ ((anchor.get i).lo:ℝ) < sourceWeight P k p ∧
      sourceWeight P k p ≤ ((anchor.get i).hi:ℝ) ∧
      AnchorPriceFits (anchor.get i) b A M ps.toFinset.card (sourceWeight P k (ps.getLastD 0)) price ∧
      (∑ x ∈ interval 0 M, if x.natAbs ∈ assignedSources P M (.anchor p ps) A then
        max (P.score x-coefficient) 0 else 0) ≤ ∑ x ∈ interval z M, keyPayment P (.anchor p ps,A) price x := by
  classical
  obtain ⟨i,plo,phi,_,_,reg⟩ := assigned_anchor_cell P src
  let s := anchor.get i
  have hs : s ∈ anchor := List.get_mem .. 
  obtain ⟨b,_,index,ids,idx,_,ok⟩ := checked_anchor_bucket cells i
  change anchorBucketCheck s ids b = true at ok
  have tab : ∀ a ∈ anchor, 0 < a.bands ∧ 0 < a.tau := by decide +kernel
  obtain ⟨bandsPos,tauPos⟩ := tab s hs
  let θ := sourceWeight P k (ps.getLastD 0)
  rcases reg with over | tail | ⟨row,j,same,_,lower,upper,box,mem,xl,xu,yl,yu⟩
  · have ok' := ok
    simp only [anchorBucketCheck,Bool.and_eq_true,decide_eq_true_eq] at ok'
    have first : 0 < ids.length := ok'.1.1 ▸ bandsPos
    obtain ⟨_,_,_,_,res,bases,order,_,labels⟩ := assigned_anchor_row P src
    have last : ps.getLastD 0 ∈ ps := by
      cases ps with
      | nil =>
        have cross := (assigned_crossing_minimal P _ _ src).1
        change crossingLevel < sourceWeight P k p + 0 at cross
        have := (sourceWeight_bounds P k p).2
        norm_num [crossingLevel] at cross
        linarith
      | cons => rw [List.getLastD_cons]; exact List.getLastD_mem_cons
    have dom := anchor_dominates_rest P src order _ (List.mem_cons_of_mem res
      (weightOrder_subset P k bases (firstCross_subset _ _ _ (labels ▸ last))))
    rw [← labels] at dom
    obtain ⟨band,_,bi,packed,pm,checked⟩ := checked_anchor_overflow ok first
      (by exact_mod_cast over.trans_le (dom.trans phi))
    have cost := checkAnchorOverflow_sound P src s hs plo phi low z _ _ _ checked over
    refine ⟨_,i,b,index,plo,phi,Or.inr ⟨0,band,packed,s.tau,bi,pm,?_⟩,cost⟩
    change (s.tau:ℝ) < θ at over
    change 0 < s.tau*1*(9/10) ∧ _
    simp only [pow_zero,mul_one,min_eq_right (show (s.tau:ℝ) ≤ sourceWeight P k (ps.getLastD 0) from over.le)]
    refine ⟨mul_pos tauPos (by norm_num),?_,tauPos,over.le,?_⟩
    · change ((s.tau*(9/10):ℚ):ℝ) ≤ min θ (s.tau:ℝ)
      rw [min_eq_right over.le]
      exact_mod_cast mul_le_of_le_one_right tauPos.le (by norm_num : (9:ℚ)/10 ≤ 1)
    · exact congrArg (anchorCellPrice s (s.tau*(9/10)) s.tau ps.toFinset.card b.races.length packed M A) (min_eq_right over.le).symm
  · obtain ⟨u,hu,ul,ur,_,_,small⟩ := anchor_tail_transfer P src low
    obtain rfl := anchor_row_unique hs hu plo phi ul ur
    obtain ⟨j,lb,_,transfer⟩ := small ((min_le_left ..).trans tail)
    exact ⟨_,i,b,index,plo,phi,Or.inl ⟨j,lb,rfl⟩,transfer z⟩
  · have idsEq : bandMeshes.get row = ids := by
      have e : bandMeshes[row.val]? = some (bandMeshes.get row) := List.getElem?_eq_getElem row.isLt
      rw [same,idx] at e
      exact Option.some.inj e.symm
    subst ids
    obtain ⟨band,_,bi,packed,pm,checked⟩ := checked_anchor_rectangle ok j mem
    let top := s.tau*(9/10)^j.val
    let base := top*(9/10)
    let l := base+(top-base)*box.xlo/32
    have low' : (base:ℝ) < θ := by simpa [base,top,s,θ] using lower
    have high' : θ ≤ (top:ℝ) := by simpa [top,s,θ] using upper
    have cost := checkAnchorBox_sound P src s hs plo phi low z j.val box _ _ _ checked low' high' 
      (by simpa [base,top,s,θ] using xl) (by simpa [base,top,s,θ] using xu) yl yu
    have regular : θ ≤ (s.tau:ℝ) := high'.trans (by exact_mod_cast
      (mul_le_of_le_one_right tauPos.le (pow_le_one₀ (by norm_num : 0 ≤ (9:ℚ)/10) (by norm_num)) :
        top ≤ s.tau))
    have tp : 0 < top := mul_pos tauPos (pow_pos (by norm_num) _)
    have bp : 0 < base := mul_pos tp (by norm_num)
    have width : 0 < (top:ℝ)-base := sub_pos.mpr (low'.trans_le high')
    have lp : 0 < l := add_pos_of_pos_of_nonneg bp (div_nonneg
      (mul_nonneg (by exact_mod_cast width.le) (Nat.cast_nonneg _)) (by norm_num))
    have xlow : (box.xlo:ℝ) ≤ 32*((θ-base)/(top-base)) := by simpa [base,top,s,θ] using xl
    rw [mul_div_assoc',le_div_iff₀ width] at xlow
    have ll : (l:ℝ) ≤ θ := by dsimp [l]; push_cast; linarith
    refine ⟨_,i,b,index,plo,phi,Or.inr ⟨j.val,band,packed,l,bi,pm,?_⟩,cost⟩
    change 0 < base ∧ (base:ℝ) ≤ min θ (s.tau:ℝ) ∧ 0 < l ∧ (l:ℝ) ≤ θ ∧ _
    rw [min_eq_left regular]
    exact ⟨bp,low'.le,lp,ll,rfl⟩

end Erdos708W1.FiniteGeometry