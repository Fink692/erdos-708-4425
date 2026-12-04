import Erdos708W1.AnchorGroups
import Erdos708W1.Covering

namespace Erdos708W1.FiniteGeometry
open FiniteBudget TailArithmetic LowMass Carrier Finset

private theorem ordinary_bucket_bound (P : Profile) (M : ℕ) (x : ℤ) {p : ℕ} (hp : p ∈ P.primes)
    (t : Choice × CarrierLabel → KeyPrice)
    (receipt : ∀ K ∈ activeKeys P M, ∃ k ∈ assignedSources P M K.1 K.2, SourcePriceFits P k M K (t K))
    (b : Bucket) (lo hi : ℚ) (ok : compatibleBills lo hi b = true)
    (left : (lo:ℝ) < sourceWeight P x.natAbs p ∨ lo = 0)
    (right : sourceWeight P x.natAbs p ≤ (hi:ℝ)) :
    ∑ K ∈ matchingFamily P M x p none, keyShare P K (t K) x ≤
      (max (10*b.ordinary.foldl max 0) (b.tail.foldl max 0):ℕ)/(10^9:ℝ) := by
  classical
  apply ordinary_family_of_prices P M x hp t (by positivity)
  intro K h
  obtain ⟨active,hit,payer,br⟩ := mem_filter.mp h
  obtain ⟨k,src,fits⟩ := receipt K active
  cases branch : K.1 with
  | anchor => simp [branch,anchorPrime] at br
  | ordinary ps =>
    have sel := src
    rw [branch] at sel
    simp only [SourcePriceFits,branch] at fits
    obtain ⟨l,rule,lp,lower,power,_,bills⟩ := fits
    have mem := ordinary_payer_mem P sel
    have val := assigned_target_weight P sel hit mem
    rw [← payer] at right left
    refine ⟨k,ps,l,rfl,sel,rule,lp,lower,payer ▸ power,bills lo hi b ok ?_ (val ▸ right)⟩
    rcases left with bound | rfl
    · exact val ▸ bound
    · simpa only [Rat.cast_zero] using ((ordinary_selected_weights P sel).2.2 _ (List.mem_toFinset.mp mem)).1

private theorem matching_anchor_receipt (P : Profile) {M : ℕ} {x : ℤ} {p : ℕ}
    {K : Choice × CarrierLabel} (hk : K ∈ matchingFamily P M x p (some p))
    {v : KeyPrice} (rec : ∃ k ∈ assignedSources P M K.1 K.2, SourcePriceFits P k M K v) :
    ∃ (k : ℕ) (ps : List ℕ) (i : Fin anchor.length) (b : Bucket), K.1 = .anchor p ps ∧
      k ∈ assignedSources P M K.1 K.2 ∧ buckets[i.val+1]? = some b ∧
      sourceWeight P x.natAbs p = sourceWeight P k p ∧
      ((anchor.get i).lo:ℝ) < sourceWeight P k p ∧ sourceWeight P k p ≤ ((anchor.get i).hi:ℝ) ∧
      AnchorPriceFits (anchor.get i) b K.2 M ps.toFinset.card (sourceWeight P k (ps.getLastD 0)) v := by
  classical
  obtain ⟨k,src,fits⟩ := rec
  obtain ⟨_,hit,_,br⟩ := mem_filter.mp hk
  cases branch : K.1 with
  | ordinary => simp [branch,anchorPrime] at br
  | anchor q ps =>
    have eqn : q = p := by simpa [branch,anchorPrime] using br
    subst q
    simp only [SourcePriceFits,branch] at fits
    obtain ⟨i,b,idx,lo,hi,fit⟩ := fits
    rw [branch] at src
    refine ⟨k,ps,i,b,rfl,src,idx,?_,lo,hi,fit⟩
    exact assigned_target_weight P src hit (mem_insert_self p ps.toFinset)

private theorem first_bucket_checked (cells : FiniteCellSoundness) :
    ∃ b ∈ buckets, compatibleBills 0 (6/25) b = true := by
  change checkFiniteCells = true at cells
  unfold checkFiniteCells at cells
  split at cells
  · contradiction
  next first rest eqn =>
    simp only [Bool.and_eq_true] at cells
    exact ⟨first,eqn ▸ List.mem_cons_self,cells.1.1.2⟩

theorem bucket_bounds_of_prices (P : Profile) (M : ℕ) (x : ℤ) (p : ℕ) (hp : p ∈ P.primes)
    (cells : FiniteCellSoundness) (t : Choice × CarrierLabel → KeyPrice)
    (rec : ∀ K ∈ activeKeys P M, ∃ k ∈ assignedSources P M K.1 K.2, SourcePriceFits P k M K (t K)) :
    ∃ b ∈ buckets,
      (∑ K ∈ matchingFamily P M x p none, keyShare P K (t K) x) ≤
        (max (10*b.ordinary.foldl max 0) (b.tail.foldl max 0):ℕ)/(10^9:ℝ) ∧
      (∑ K ∈ matchingFamily P M x p (some p), keyShare P K (t K) x) ≤
        (b.anchorTail + b.races.sum + (b.bands.map Band.cap).sum:ℕ)/(10^9:ℝ) := by
  classical
  let w := sourceWeight P x.natAbs p
  have fact {K} (h : K ∈ matchingFamily P M x p (some p)) :=
    matching_anchor_receipt P h (rec K (mem_filter.mp h).1)
  by_cases small : w ≤ 6/25
  · obtain ⟨b,hb,ok⟩ := first_bucket_checked cells
    refine ⟨b,hb,ordinary_bucket_bound P M x hp t rec b 0 (6/25) ok (Or.inr rfl)
      (by simpa only [Rat.cast_div,Rat.cast_ofNat] using small),?_⟩
    have empty : matchingFamily P M x p (some p) = ∅ := by
      apply Finset.eq_empty_of_forall_not_mem
      intro K h
      obtain ⟨k,ps,i,_,_,_,_,val,lo,_,_⟩ := fact h
      have tab : ∀ s ∈ anchor, (6/25:ℚ) ≤ s.lo := by decide +kernel
      have low : (6/25:ℝ) ≤ (anchor.get i).lo := by
        have cast := (Rat.cast_le (K := ℝ)).mpr (tab _ (List.get_mem anchor i))
        simpa only [Rat.cast_div,Rat.cast_ofNat] using cast
      exact (not_lt_of_ge small) (low.trans_lt (lo.trans_eq val.symm))
    rw [empty,sum_empty]
    positivity
  · obtain ⟨s,hs,wl,wu⟩ := anchor_row_exists (lt_of_not_ge small) (sourceWeight_bounds P x.natAbs p).2
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hs
    obtain ⟨b,hb,index,ids,_,comp,ok⟩ := checked_anchor_bucket cells i
    simp only [anchorBucketCheck,Bool.and_eq_true,decide_eq_true_eq] at ok
    refine ⟨b,hb,ordinary_bucket_bound P M x hp t rec b _ _ comp (Or.inl wl) wu,
      anchor_family_of_prices P M x (P.prime p hp).ne_zero _ (List.get_mem ..) b hb ok.1.2.2 t ?_⟩
    intro K h
    obtain ⟨k,ps,j,b',br,src,idx,val,lo,hi,fit⟩ := fact h
    have eqn := anchor_row_unique (List.get_mem anchor i) (List.get_mem anchor j) wl wu
      (lo.trans_eq val.symm) (val.trans_le hi)
    have distinct : (anchor.map AnchorRow.lo).Nodup := by decide +kernel
    have same : i = j := by
      apply Fin.ext
      exact (distinct.getElem_inj_iff (hi := by simp) (hj := by simp)).mp
        (by simpa using congrArg AnchorRow.lo eqn)
    subst j
    obtain rfl := Option.some.inj (index.symm.trans idx)
    exact ⟨k,ps,br,src,lo,hi,fit⟩

end Erdos708W1.FiniteGeometry

namespace Erdos708W1

theorem low_mass_of_finite_cells : FiniteCellSoundness → LowMassHinge := by
  intro cells P z M low
  obtain ⟨t,price⟩ := FiniteGeometry.finite_cell_prices P M z low cells
  exact LowMass.hinge_of_bucket_transfers P z M t (fun K hk => (price K hk).2)
    (fun x _ p hp => FiniteGeometry.bucket_bounds_of_prices P M x p hp cells t (fun K hk => (price K hk).1))

theorem covering_world1_of_finite_cells : FiniteCellSoundness → CoveringStatement :=
  fun cells => erdos708_world1_of_low_mass (low_mass_of_finite_cells cells)

end Erdos708W1