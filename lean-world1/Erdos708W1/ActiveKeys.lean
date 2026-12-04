import Erdos708W1.AssignedExterior

namespace Erdos708W1.LowMass
open Carrier Finset

def selectedList : Choice → List ℕ
  | .ordinary ps | .anchor _ ps => ps

def anchorPrime : Choice → Option ℕ
  | .ordinary _ => none
  | .anchor p _ => some p

private def precedes (w : ℕ → ℝ) (p q : ℕ) : Prop :=
  w q < w p ∨ (w q = w p ∧ p ≤ q)

private theorem precedes_trans (w : ℕ → ℝ) (a b c : ℕ) :
    precedes w a b → precedes w b c → precedes w a c := by
  classical
  rintro (h | ⟨h,i⟩) (g | ⟨g,j⟩) <;> first | exact Or.inl (by linarith) | exact Or.inr ⟨g.trans h,i.trans j⟩

private theorem cross_sublist (w : ℕ → ℝ) (s : ℝ) (ps : List ℕ) :
    (firstCross w s ps).Sublist ps := by
  classical
  induction ps generalizing s with
  | nil => simp [firstCross]
  | cons p ps ih =>
    rw [firstCross]
    split
    · exact List.Sublist.cons₂ _ (List.nil_sublist _)
    · exact List.Sublist.cons₂ _ (ih _)

private theorem selected_order (P : Profile) {k : ℕ} {c : Choice}
    (hc : assign P k = some c) :
    (selectedList c).Nodup ∧ (selectedList c).Pairwise (precedes (sourceWeight P k)) := by
  classical
  let w := sourceWeight P k
  have ord (s : ℝ) (ps : List ℕ) (nd : ps.Nodup) :
      (firstCross w s (weightOrder P k ps)).Nodup ∧
      (firstCross w s (weightOrder P k ps)).Pairwise (precedes w) := by
    have sub := cross_sublist w s (weightOrder P k ps)
    refine ⟨((List.mergeSort_perm _ _).nodup_iff.mpr (nd.filter _)).sublist sub,?_⟩
    apply List.Pairwise.sublist sub
    unfold weightOrder
    apply List.Pairwise.imp _ (List.sorted_mergeSort _ _ _)
    · intro a b h
      simpa only [precedes,decide_eq_true_eq] using h
    · simpa only [decide_eq_true_eq] using precedes_trans w
    · intro a b
      simp only [Bool.or_eq_true,decide_eq_true_eq]
      rcases lt_trichotomy (w a) (w b) with h | h | h
      · exact Or.inr (Or.inl h)
      · rcases le_total a b with i | i
        · exact Or.inl (Or.inr ⟨h.symm,i⟩)
        · exact Or.inr (Or.inr ⟨h,i⟩)
      · exact Or.inl (Or.inl h)
  unfold assign at hc
  split at hc
  · contradiction
  next pivot rest eqn =>
    have perm : (powerOrder k.primeFactors k).reverse.Perm k.primeFactors.toList :=
      (List.reverse_perm _).trans (List.mergeSort_perm _ _)
    have nd := perm.nodup_iff.mpr k.primeFactors.nodup_toList
    rw [eqn] at nd
    dsimp only at hc
    split at hc
    · cases hc
      exact ord _ _ nd.tail
    · cases hc
      exact ord _ _ nd.tail.tail

private theorem active_source (P : Profile) {M : ℕ} {K : Choice × CarrierLabel}
    (h : K ∈ activeKeys P M) : ∃ k, k ∈ assignedSources P M K.1 K.2 := by
  classical
  obtain ⟨k,hk,rfl⟩ := mem_image.mp h
  obtain ⟨b,pos⟩ := mem_filter.mp hk
  exact ⟨k,key_mem_sources P (mem_Icc.mp b).1 (mem_Icc.mp b).2 pos⟩

private theorem matching_order (P : Profile) {M : ℕ} {K : Choice × CarrierLabel}
    (h : K ∈ activeKeys P M) {x : ℤ} (hit : exactClass K.2.members K.2.exponent x = 1) :
    (selectedList K.1).Nodup ∧ (selectedList K.1).Pairwise (precedes (sourceWeight P x.natAbs)) := by
  classical
  obtain ⟨k,hk⟩ := active_source P h
  obtain ⟨nd,ord⟩ := selected_order P (mem_filter.mp hk).2.2.1
  have eqw (p : ℕ) (hp : p ∈ selectedList K.1) := assigned_target_weight P hk hit
    (p := p) (by cases e : K.1 <;> simp_all [members,selectedList])
  exact ⟨nd,ord.imp_of_mem (fun ha hb => by simp only [precedes,eqw _ ha,eqw _ hb,imp_self])⟩

/-- Within one assignment branch the unordered selected bases determine the entire
active key at a matching target and payment prime. -/
theorem matching_key_eq (P : Profile) {M : ℕ} {K L : Choice × CarrierLabel}
    (hk : K ∈ activeKeys P M) (hl : L ∈ activeKeys P M) {x : ℤ}
    (hitK : exactClass K.2.members K.2.exponent x = 1)
    (hitL : exactClass L.2.members L.2.exponent x = 1)
    (terminal : K.2.terminal = L.2.terminal) (branch : anchorPrime K.1 = anchorPrime L.1)
    (sets : (selectedList K.1).toFinset = (selectedList L.1).toFinset) : K = L := by
  classical
  have a := matching_order P hk hitK
  have b := matching_order P hl hitL
  let w := sourceWeight P x.natAbs
  letI : IsAntisymm ℕ (precedes w) := ⟨by
    intro p q
    rintro (h | ⟨h,i⟩) (g | ⟨g,j⟩) <;> first | exact le_antisymm i j | linarith⟩
  have lists := List.eq_of_perm_of_sorted (r := precedes w)
    ((List.perm_ext_iff_of_nodup a.1 b.1).2 (fun p => by
      simpa only [List.mem_toFinset] using Finset.ext_iff.mp sets p)) a.2 b.2
  have choices : K.1 = L.1 := by
    cases e : K.1 <;> cases f : L.1 <;> simp_all [anchorPrime,selectedList]
  obtain ⟨k,sk⟩ := active_source P hk
  obtain ⟨l,sl⟩ := active_source P hl
  have mk := congrArg CarrierLabel.members (mem_filter.mp sk).2.2.2
  have ml := congrArg CarrierLabel.members (mem_filter.mp sl).2.2.2
  change K.2.members = members K.1 at mk
  change L.2.members = members L.1 at ml
  apply Prod.ext choices
  exact CarrierLabel.eq_of_matches _ _ _ hitK hitL (by rw [mk,ml,choices]) terminal
    (fun p hp => Nat.prime_of_mem_primeFactors (assigned_members P k _ (mem_filter.mp sk).2.2.1 (mk ▸ hp)))

def companions (K : Choice × CarrierLabel) : Finset ℕ :=
  match K.1 with
  | .ordinary ps => ps.toFinset.erase K.2.terminal
  | .anchor _ ps => ps.toFinset

private theorem ordinary_terminal_mem (P : Profile) {M : ℕ} {K : Choice × CarrierLabel}
    (hk : K ∈ activeKeys P M) {ps : List ℕ} (e : K.1 = .ordinary ps)
    (positive : K.2.terminal ≠ 0) : K.2.terminal ∈ ps.toFinset := by
  classical
  obtain ⟨k,src⟩ := active_source P hk
  have ht := congrArg CarrierLabel.terminal (mem_filter.mp src).2.2.2
  change K.2.terminal = paymentPrime k K.1 at ht
  rw [e] at ht
  change K.2.terminal = (powerOrder ps.toFinset k).getLastD 0 at ht
  have h := List.getLastD_mem_cons (a := 0) (l := powerOrder ps.toFinset k)
  rw [← ht] at h
  exact Finset.mem_toList.mp ((List.mergeSort_perm _ _).mem_iff.mp ((List.mem_cons.mp h).resolve_left positive))

/-- Erasing the common paying prime also preserves injectivity in each branch. -/
theorem matching_companions_injective (P : Profile) {M : ℕ} {K L : Choice × CarrierLabel}
    (hk : K ∈ activeKeys P M) (hl : L ∈ activeKeys P M) {x : ℤ}
    (hitK : exactClass K.2.members K.2.exponent x = 1)
    (hitL : exactClass L.2.members L.2.exponent x = 1)
    (terminal : K.2.terminal = L.2.terminal) (positive : K.2.terminal ≠ 0)
    (branch : anchorPrime K.1 = anchorPrime L.1) (sets : companions K = companions L) :
    K = L := by
  apply matching_key_eq P hk hl hitK hitL terminal branch
  cases e : K.1 with
  | ordinary ps =>
    cases f : L.1 with
    | ordinary qs =>
      have ha := ordinary_terminal_mem P hk e positive
      have hb := ordinary_terminal_mem P hl f (terminal ▸ positive)
      simp only [companions,e,f,← terminal] at sets
      have hs := congrArg (insert K.2.terminal) sets
      rw [insert_erase ha,insert_erase (terminal ▸ hb : K.2.terminal ∈ qs.toFinset)] at hs
      exact hs
    | anchor p qs => simp [e,f,anchorPrime] at branch
  | anchor p ps =>
    cases f : L.1 with
    | ordinary qs => simp [e,f,anchorPrime] at branch
    | anchor q qs => simpa only [companions,e,f,selectedList] using sets

private theorem companion_crossing (P : Profile) {M : ℕ} {K : Choice × CarrierLabel}
    (hk : K ∈ activeKeys P M) {x : ℤ} (hit : exactClass K.2.members K.2.exponent x = 1)
    (positive : K.2.terminal ≠ 0) :
    let w := sourceWeight P x.natAbs
    let s := w K.2.terminal + ∑ q ∈ companions K, w q
    crossingLevel < s ∧ ∀ q ∈ companions K, s - w q ≤ crossingLevel := by
  classical
  let w := sourceWeight P x.natAbs
  obtain ⟨k,src⟩ := active_source P hk
  have h := assigned_target_minimal P src hit
  have nd := (matching_order P hk hit).1
  have ht := congrArg CarrierLabel.terminal (mem_filter.mp src).2.2.2
  change K.2.terminal = paymentPrime k K.1 at ht
  cases e : K.1 with
  | ordinary ps =>
    have hp := ordinary_terminal_mem P hk e positive
    rw [e] at h nd
    change ps.Nodup at nd
    have mass := Finset.sum_erase_add ps.toFinset w hp
    rw [List.sum_toFinset _ nd] at mass
    simp only [zero_add] at h
    simp only [companions,e]
    change crossingLevel < w K.2.terminal + _ ∧ _
    rw [add_comm (w K.2.terminal),mass]
    exact ⟨h.1,fun q hq => h.2 q (List.mem_toFinset.mp (mem_of_mem_erase hq))⟩
  | anchor p ps =>
    rw [e] at ht h nd
    change K.2.terminal = p at ht
    change ps.Nodup at nd
    simp only [companions,e,ht,List.sum_toFinset _ nd]
    exact ⟨h.1,fun q hq => h.2 q (List.mem_toFinset.mp hq)⟩

/-- Minimal crossing makes the companion sets an antichain even if the keys
use different assignment branches. Equal sets can occur across branches. -/
theorem companions_antichain (P : Profile) {M : ℕ} {K L : Choice × CarrierLabel}
    (hk : K ∈ activeKeys P M) (hl : L ∈ activeKeys P M) {x : ℤ}
    (hitK : exactClass K.2.members K.2.exponent x = 1)
    (hitL : exactClass L.2.members L.2.exponent x = 1)
    (t : K.2.terminal = L.2.terminal) (hp : K.2.terminal ≠ 0)
    (sub : companions K ⊆ companions L) : companions K = companions L := by
  classical
  let w := sourceWeight P x.natAbs
  apply Finset.Subset.antisymm sub
  by_contra hn
  obtain ⟨q,hq,hout⟩ := Finset.not_subset.mp hn
  have ss : companions K ⊆ (companions L).erase q := fun r hr =>
    mem_erase.mpr ⟨fun eqn => hout (eqn ▸ hr),sub hr⟩
  have sumle := sum_le_sum_of_subset_of_nonneg (f := w) ss (fun r _ _ =>
    (sourceWeight_bounds P x.natAbs r).1)
  have part := sum_erase_add (companions L) w hq
  have lo := (companion_crossing P hk hitK hp).1
  have hi := (companion_crossing P hl hitL (t ▸ hp)).2 q hq
  change crossingLevel < w K.2.terminal + _ at lo
  change w L.2.terminal + _ - w q ≤ crossingLevel at hi
  rw [t] at lo
  linarith

end Erdos708W1.LowMass
