import Erdos708W1.AnchorFamily

namespace Erdos708W1.FiniteGeometry
open FiniteBudget TailArithmetic LowMass Carrier Finset

abbrev AnchorGroup (b : Bucket) := Option (Fin b.races.length ⊕ Fin b.bands.length)

private def bandBase (s : AnchorRow) (j : ℕ) : ℚ := s.tau*(9/10)^j*(9/10)
private noncomputable def tailBase (s : AnchorRow) (j : ℕ) : ℝ := (Tail.edge s:ℝ)*(9/10:ℝ)^(j+1)
private noncomputable def tailPrice (s : AnchorRow) (j : ℕ) : ℝ :=
  (s.radius:ℝ)^((1/(Tail.edge s:ℝ))*(10/9:ℝ)^j) / ((s.alpha:ℝ)*(eta:ℝ)*(1-(Tail.anchorErr s:ℝ)))

private def groupCap (b : Bucket) : AnchorGroup b → ℕ
  | none => b.anchorTail
  | some (.inl i) => b.races.get i
  | some (.inr i) => (b.bands.get i).cap

private def groupFits (P : Profile) (M p : ℕ) (s : AnchorRow) (b : Bucket)
    (K : Choice × CarrierLabel) (v : KeyPrice) (g : AnchorGroup b) : Prop :=
  ∃ k ps, K.1 = .anchor p ps ∧ k ∈ assignedSources P M K.1 K.2 ∧
    let θ := sourceWeight P k (ps.getLastD 0)
    let outside := ((k/K.2.modulus).primeFactors \ K.2.members).card
    match g with
    | none => ∃ j m d, m+1 ≤ outside ∧ tailBase s j ≤ d ∧ d ≤ θ ∧
        v = ⟨.band (tailBase s j) d s.alpha,M/(K.2.modulus*outsideProduct K.2.members m),tailPrice s j⟩
    | some (.inl i) =>
      let n := i.val+1
      let j := ⌊Tail.anchorD s/fixedScale s n⌋₊
      ∃ l, ps.toFinset.card = n ∧ v.rule = .race l ∧ 0 < l ∧ l ≤ θ ∧
        v.cutoff = M/(K.2.modulus*(j+1).factorial) ∧ j+1 ≤ outside ∧
        v.price ≤ (b.races.get i:ℝ)/10^9
    | some (.inr i) => ∃ m d, m+1 ≤ outside ∧ (bandBase s i:ℝ) ≤ d ∧ d ≤ θ ∧
        v.rule = .band (bandBase s i) d s.alpha ∧
        v.cutoff = M/(K.2.modulus*outsideProduct K.2.members m) ∧ v.price ≤ ((b.bands.get i).cap:ℝ)/10^9

private theorem group_of_price (P : Profile) {M k p : ℕ} {ps : List ℕ} {A : CarrierLabel}
    (src : k ∈ assignedSources P M (.anchor p ps) A) {s : AnchorRow} (hs : s ∈ anchor)
    (lo : (s.lo:ℝ) < sourceWeight P k p) (hi : sourceWeight P k p ≤ (s.hi:ℝ))
    {b : Bucket} (hb : b ∈ buckets) {v : KeyPrice}
    (fits : AnchorPriceFits s b A M ps.toFinset.card (sourceWeight P k (ps.getLastD 0)) v) :
    ∃ g : AnchorGroup b, groupFits P M p s b (.anchor p ps,A) v g := by
  classical
  let θ := sourceWeight P k (ps.getLastD 0)
  let d := min θ (s.tau:ℝ)
  let m := ⌊(Tail.anchorD s:ℝ)/d⌋₊
  have many : m+1 ≤ ((k/A.modulus).primeFactors \ A.members).card := by
    obtain ⟨u,hu,ul,uh,_,r,bs,tl,_,_,_,cnt⟩ := assigned_anchor_source P src
    obtain rfl := anchor_row_unique hs hu lo hi ul uh
    exact cnt
  rcases fits with ⟨j,base,rfl⟩ | ⟨j,band,packed,l,idx,pm,_,bd,lp,lower,rfl⟩
  · exact ⟨none,k,ps,rfl,src,j,m,d,many,base.le,min_le_left ..,rfl⟩
  · obtain ⟨bound,eqn⟩ := List.getElem?_eq_some_iff.mp idx
    have bm : band ∈ b.bands := eqn ▸ List.getElem_mem bound
    let n := ps.toFinset.card
    by_cases fixed : n ≤ b.races.length
    · have npos : 0 < n := by
        by_contra! empty
        have nil : ps = [] := by simpa using card_eq_zero.mp (Nat.eq_zero_of_le_zero empty)
        subst ps
        have cross := (assigned_crossing_minimal P _ _ src).1
        change crossingLevel < sourceWeight P k p + 0 at cross
        have := (sourceWeight_bounds P k p).2
        norm_num [crossingLevel] at cross
        linarith
      let i : Fin b.races.length := ⟨n-1,by omega⟩
      have ie : i.val+1 = n := Nat.sub_add_cancel npos
      have limb := anchorLimb_le_budget hb bm pm (⟨i.val+1,by simp⟩ : Fin (band.cap::b.races).length)
      have price : (anchorLimb packed n:ℝ) ≤ (b.races.get i:ℝ)/10^9 := by
        rw [← ie]
        have lh : anchorLimb packed (i.val+1) ≤ (b.races.get i:ℚ)/1000000000 := limb
        have cast := (Rat.cast_le (K := ℝ)).mpr lh
        simpa only [Rat.cast_div,Rat.cast_natCast,Rat.cast_ofNat,show (10:ℝ)^9 = 1000000000 by norm_num] using cast
      refine ⟨some (.inl i),k,ps,rfl,src,(l:ℝ),ie.symm,?_,by exact_mod_cast lp,lower,?_,?_,?_⟩
      · simp only [anchorCellPrice,show ps.toFinset.card ≤ b.races.length from fixed,decide_true,if_true,AnchorMarkov.rule]
      · simp only [anchorCellPrice,ie,fixed,decide_true,if_true,n]
      · rw [ie]; exact (anchor_fixed_reserve P src s hs lo hi).2
      · simpa only [anchorCellPrice,show ps.toFinset.card ≤ b.races.length from fixed,decide_true,
          if_true,AnchorMarkov.index] using price
    · let i : Fin b.bands.length := ⟨j,bound⟩
      have limb := anchorLimb_le_budget hb bm pm (⟨0,by simp⟩ : Fin (band.cap::b.races).length)
      have price : (anchorLimb packed 0:ℝ) ≤ (band.cap:ℝ)/10^9 := by
        have lh : anchorLimb packed 0 ≤ (band.cap:ℚ)/1000000000 := limb
        have cast := (Rat.cast_le (K := ℝ)).mpr lh
        simpa only [Rat.cast_div,Rat.cast_natCast,Rat.cast_ofNat,show (10:ℝ)^9 = 1000000000 by norm_num] using cast
      refine ⟨some (.inr i),k,ps,rfl,src,m,d,many,bd,min_le_left ..,?_,?_,?_⟩
      · simp only [anchorCellPrice,show ¬ps.toFinset.card ≤ b.races.length from fixed,decide_false,if_false,
          AnchorMarkov.rule]; rfl
      · simp only [anchorCellPrice,show ¬ps.toFinset.card ≤ b.races.length from fixed,decide_false,if_false]; rfl
      · simpa only [anchorCellPrice,show ¬ps.toFinset.card ≤ b.races.length from fixed,decide_false,if_false,
          AnchorMarkov.index,i,List.get_eq_getElem,eqn] using price

private theorem group_capacity (P : Profile) (M : ℕ) (x : ℤ) {p : ℕ} (hp : p ≠ 0)
    (s : AnchorRow) (hs : s ∈ anchor) (b : Bucket) (bill : s.bill ≤ b.anchorTail)
    (F : Finset (Choice × CarrierLabel)) (keys : F ⊆ matchingFamily P M x p (some p))
    (t : Choice × CarrierLabel → KeyPrice) (g : AnchorGroup b)
    (data : ∀ K ∈ F, groupFits P M p s b K (t K) g) :
    ∑ K ∈ F, keyShare P K (t K) x ≤ (groupCap b g:ℝ)/10^9 := by
  classical
  have tab : ∀ a ∈ anchor, 0 < a.tau ∧ 0 < a.alpha ∧ a.alpha < 1 := by decide +kernel
  obtain ⟨tau,ap,a1⟩ := tab s hs
  cases g with
  | none =>
    have witnesses (K) (h : K ∈ F) : ∃ (j m : ℕ) (d : ℝ),
        (∃ k ps, K.1 = .anchor p ps ∧ k ∈ assignedSources P M K.1 K.2 ∧
          m+1 ≤ ((k/K.2.modulus).primeFactors \ K.2.members).card ∧ d ≤ sourceWeight P k (ps.getLastD 0)) ∧
        tailBase s j ≤ d ∧ (t K) = ⟨.band (tailBase s j) d s.alpha,
          M/(K.2.modulus*outsideProduct K.2.members m),tailPrice s j⟩ := by
      obtain ⟨k,ps,br,src,j,m,d,count,bd,hi,val⟩ := data K h
      exact ⟨j,m,d,⟨k,ps,br,src,count,hi⟩,bd,val⟩
    choose! j m d prop using witnesses
    have bound := anchor_tail_family_bill P M x hp F keys s hs j m d (tailBase s) (fun K => tailPrice s (j K))
      (by intro n _; unfold tailBase Tail.edge; push_cast; positivity)
      (fun K h => (prop K h).2.1) (fun K h => (prop K h).1) (fun _ _ => le_rfl)
    apply le_trans _ (bound.trans (div_le_div_of_nonneg_right (by exact_mod_cast bill : (s.bill:ℝ) ≤ b.anchorTail)
      (by norm_num)))
    exact (sum_congr rfl fun K h => congrArg (fun v => keyShare P K v x) (prop K h).2.2).le
  | some id =>
    cases id with
    | inl i =>
      apply finite_fixed_family P M x hp F keys t s (i.val+1) _ (by unfold groupCap; positivity)
      intro K h
      obtain ⟨k,ps,br,src,l,info⟩ := data K h
      exact ⟨k,ps,l,br,src,info⟩
    | inr i =>
      apply finite_band_family P M x hp F keys t (bandBase s i) s.alpha _
        (by exact_mod_cast (mul_pos (mul_pos tau (pow_pos (by norm_num) _)) (by norm_num) : 0 < bandBase s i))
        (by exact_mod_cast ap) (by exact_mod_cast a1) (by unfold groupCap; positivity)
      intro K h
      obtain ⟨k,ps,br,src,m,d,count,bd,hi,rule,cut,price⟩ := data K h
      exact ⟨k,ps,m,d,br,src,count,bd,hi,rule,cut,price⟩

theorem anchor_family_of_prices (P : Profile) (M : ℕ) (x : ℤ) {p : ℕ} (hp : p ≠ 0)
    (s : AnchorRow) (hs : s ∈ anchor) (b : Bucket) (hb : b ∈ buckets) (bill : s.bill ≤ b.anchorTail)
    (t : Choice × CarrierLabel → KeyPrice)
    (data : ∀ K ∈ matchingFamily P M x p (some p), ∃ k ps,
      K.1 = .anchor p ps ∧ k ∈ assignedSources P M K.1 K.2 ∧ (s.lo:ℝ) < sourceWeight P k p ∧
      sourceWeight P k p ≤ (s.hi:ℝ) ∧
      AnchorPriceFits s b K.2 M ps.toFinset.card (sourceWeight P k (ps.getLastD 0)) (t K)) :
    ∑ K ∈ matchingFamily P M x p (some p), keyShare P K (t K) x ≤
      (b.anchorTail + b.races.sum + (b.bands.map Band.cap).sum:ℕ)/(10^9:ℝ) := by
  classical
  let F := matchingFamily P M x p (some p)
  have pick (K) (h : K ∈ F) : ∃ g : AnchorGroup b, groupFits P M p s b K (t K) g := by
    obtain ⟨k,ps,br,src,lo,hi,fits⟩ := data K h
    cases K with
    | mk c A =>
      change c = _ at br
      subst c
      exact group_of_price P src hs lo hi hb fits
  let g (K) := if h : K ∈ F then (pick K h).choose else none
  let share (K) := keyShare P K (t K) x
  have each (id : AnchorGroup b) : ∑ K ∈ F.filter (fun K => g K = id), share K ≤ (groupCap b id:ℝ)/10^9 := by
    apply group_capacity P M x hp s hs b bill _ (filter_subset ..) t id
    intro K h
    obtain ⟨hf,eqn⟩ := mem_filter.mp h
    rw [← eqn]
    change K ∈ F at hf
    dsimp only [g]
    rw [dif_pos hf]
    exact (pick K hf).choose_spec
  have bound := sum_le_sum (s := univ) (fun id _ => each id)
  rw [sum_fiberwise_of_maps_to (fun _ _ => mem_univ _) share,← sum_div,← Nat.cast_sum] at bound
  apply bound.trans_eq
  congr 2
  rw [Fintype.sum_option,Fintype.sum_sum_type]
  simp [groupCap,List.get_eq_getElem,add_assoc]

end Erdos708W1.FiniteGeometry