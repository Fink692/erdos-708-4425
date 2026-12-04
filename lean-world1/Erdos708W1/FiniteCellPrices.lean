import Erdos708W1.AnchorPrice
import Erdos708W1.OrdinaryPrice

namespace Erdos708W1.FiniteGeometry
open FiniteBudget TailArithmetic LowMass Carrier Finset

def SourcePriceFits (P : Profile) (k M : ℕ) (K : Choice × CarrierLabel) (v : KeyPrice) : Prop :=
  match K.1 with
  | .ordinary ps => ∃ l : ℝ, v.rule = .race l ∧ 0 < l ∧ l ≤ sourceWeight P k (ps.getLastD 0) ∧
      fullPower k K.2.terminal ≤ v.cutoff ∧ 0 ≤ v.price ∧
      ∀ (lo hi : ℚ) (b : Bucket), compatibleBills lo hi b = true →
        (lo:ℝ) < sourceWeight P k K.2.terminal → sourceWeight P k K.2.terminal ≤ (hi:ℝ) →
        v.price ≤ (max (10*b.ordinary.foldl max 0) (b.tail.foldl max 0):ℕ)/(10^9:ℝ)
  | .anchor p ps => ∃ (i : Fin anchor.length) (b : Bucket),
      buckets[i.val+1]? = some b ∧ ((anchor.get i).lo:ℝ) < sourceWeight P k p ∧
      sourceWeight P k p ≤ ((anchor.get i).hi:ℝ) ∧
      AnchorPriceFits (anchor.get i) b K.2 M ps.toFinset.card (sourceWeight P k (ps.getLastD 0)) v

theorem finite_cell_prices (P : Profile) (M : ℕ) (z : ℤ) (low : P.reciprocalMass < (H:ℝ))
    (cells : FiniteCellSoundness) :
    ∃ t : Choice × CarrierLabel → KeyPrice, ∀ K ∈ activeKeys P M,
      (∃ k ∈ assignedSources P M K.1 K.2, SourcePriceFits P k M K (t K)) ∧
      (∑ x ∈ interval 0 M, if x.natAbs ∈ assignedSources P M K.1 K.2 then
        max (P.score x-coefficient) 0 else 0) ≤ ∑ x ∈ interval z M, keyPayment P K (t K) x := by
  classical
  have select (K : Choice × CarrierLabel) (h : K ∈ activeKeys P M) : ∃ v : KeyPrice,
      (∃ k ∈ assignedSources P M K.1 K.2, SourcePriceFits P k M K v) ∧
      (∑ x ∈ interval 0 M, if x.natAbs ∈ assignedSources P M K.1 K.2 then
        max (P.score x-coefficient) 0 else 0) ≤ ∑ x ∈ interval z M, keyPayment P K v x := by
    obtain ⟨k,hk,e⟩ := mem_image.mp h
    obtain ⟨range,positive⟩ := mem_filter.mp hk
    have src := key_mem_sources P (mem_Icc.mp range).1 (mem_Icc.mp range).2 positive
    rw [e] at src
    rcases K with ⟨choice,A⟩
    cases choice with
    | ordinary ps =>
      obtain ⟨l,price,W,lp,lower,power,nn,bills,cost⟩ := assigned_ordinary_price P src z low cells
      exact ⟨_,⟨k,src,l,rfl,lp,lower,power,nn,bills⟩,cost⟩
    | anchor p ps =>
      obtain ⟨v,i,b,idx,lo,hi,fits,cost⟩ := assigned_anchor_price P src z low cells
      exact ⟨v,⟨k,src,i,b,idx,lo,hi,fits⟩,cost⟩
  refine ⟨fun K => if h : K ∈ activeKeys P M then (select K h).choose else ⟨.race 0,0,0⟩,?_⟩
  intro K h
  simpa only [dif_pos h] using (select K h).choose_spec

end Erdos708W1.FiniteGeometry