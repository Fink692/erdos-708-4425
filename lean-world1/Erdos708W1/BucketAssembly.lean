import Erdos708W1.AnchorEligibility

namespace Erdos708W1.LowMass
open Finset Carrier FiniteBudget

/-- An actual matching anchor has its pivot as its paying prime. -/
private theorem active_anchor_terminal (P : Profile) {M : ℕ} {K : Choice × CarrierLabel}
    (active : K ∈ activeKeys P M) {p : ℕ} {ps : List ℕ} (branch : K.1 = .anchor p ps) :
    K.2.terminal = p := by
  classical
  obtain ⟨k,hk,rfl⟩ := mem_image.mp active
  obtain ⟨h,pos⟩ := mem_filter.mp hk
  have src := key_mem_sources P (mem_Icc.mp h).1 (mem_Icc.mp h).2 pos
  obtain ⟨_,_,_,lab⟩ := mem_filter.mp src
  have eqn := congrArg CarrierLabel.terminal lab
  simpa only [branch,paymentPrime,CarrierLabel.atSource] using eqn

theorem bucket_share_partition (P : Profile) (M : ℕ) (x : ℤ) (p : ℕ)
    (t : Choice × CarrierLabel → KeyPrice) :
    (∑ K ∈ (activeKeys P M).filter (fun K => K.2.terminal = p), keyShare P K (t K) x) =
      (∑ K ∈ matchingFamily P M x p none, keyShare P K (t K) x) +
      ∑ K ∈ matchingFamily P M x p (some p), keyShare P K (t K) x := by
  classical
  simp only [matchingFamily,sum_filter,← sum_add_distrib]
  apply sum_congr rfl
  intro K h
  by_cases hit : exactClass K.2.members K.2.exponent x = 1
  · cases e : K.1 with
    | ordinary ps => simp [hit,e,anchorPrime]
    | anchor q ps =>
      have eqn := active_anchor_terminal P h e
      by_cases v : q = p <;> simp [hit,e,anchorPrime,eqn,v]
  · simp [keyShare,hit]

/-- Per-branch upper bounds at the same compiled bucket suffice for the
signed hinge. Both branches spend the same prime's increment. -/
theorem hinge_of_bucket_transfers (P : Profile) (a : ℤ) (M : ℕ)
    (t : Choice × CarrierLabel → KeyPrice)
    (transfer : ∀ K ∈ activeKeys P M,
      (∑ x ∈ interval 0 M, if x.natAbs ∈ assignedSources P M K.1 K.2 then
        max (P.score x-coefficient) 0 else 0) ≤ ∑ x ∈ interval a M, keyPayment P K (t K) x)
    (branches : ∀ x ∈ interval a M, ∀ p ∈ P.primes, ∃ b ∈ buckets,
      (∑ K ∈ matchingFamily P M x p none, keyShare P K (t K) x) ≤
        (max (10*b.ordinary.foldl max 0) (b.tail.foldl max 0) : ℕ)/ (10^9 : ℝ) ∧
      (∑ K ∈ matchingFamily P M x p (some p), keyShare P K (t K) x) ≤
        (b.anchorTail + b.races.sum + (b.bands.map Band.cap).sum : ℕ)/(10^9 : ℝ)) :
    ProfileHinge P a M := by
  classical
  apply hinge_of_assigned_transfers P a M _ transfer
  intro x hx
  apply keyPayment_capacity
  intro p hp
  obtain ⟨b,hb,ord,anc⟩ := branches x hx p hp
  rw [bucket_share_partition]
  apply (add_le_add ord anc).trans
  rw [← add_div,div_le_one (by norm_num)]
  rw [← Nat.cast_add]
  exact_mod_cast (show max (10*b.ordinary.foldl max 0) (b.tail.foldl max 0) +
    (b.anchorTail + b.races.sum + (b.bands.map Band.cap).sum) ≤ 10^9 by
    have := compiled_bucket_capacity b hb; omega)

end Erdos708W1.LowMass