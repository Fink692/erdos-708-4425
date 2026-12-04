import Erdos708W1.AnchorTransfer

namespace Erdos708W1.LowMass
open Finset Carrier TailArithmetic

theorem anchor_companion_eligible (P : Profile) {M k pivot m : ℕ} {ps : List ℕ}
    {A : CarrierLabel} (src : k ∈ assignedSources P M (.anchor pivot ps) A) {x : ℤ}
    (hit : exactClass A.members A.exponent x = 1)
    (many : m+1 ≤ ((k/A.modulus).primeFactors \ A.members).card) {q : ℕ} (hq : q ∈ ps) :
    q ∈ (earlier P x pivot).toFinset ∧
      fullPower x.natAbs q ≤ M/(A.modulus * outsideProduct A.members m) ∧
      sourceWeight P k (ps.getLastD 0) ≤ component P x q := by
  classical
  obtain ⟨_,_,_,_,r,bases,order,_,labels⟩ := assigned_anchor_row P src
  obtain ⟨bounds,pos,assn,lab⟩ := mem_filter.mp src
  let w := sourceWeight P k
  have stop := (both_crossings P (r::bases) (mem_Icc.mp bounds).1 pos order).2
  obtain ⟨pre,t,tail,parts,cross,_,_⟩ := firstCross_split w (w pivot) (weightOrder P k bases)
    ((sourceWeight_bounds ..).2.trans (by norm_num [crossingLevel])) stop
  have eqn := labels.trans cross
  have sub {i} (hi : i ∈ ps) := weightOrder_subset P k bases
    (firstCross_subset _ _ _ (labels ▸ hi))
  have act : q ∈ P.primes := by
    have wr : (weightOrder P k bases).Perm _ := List.mergeSort_perm _ _
    have good := of_decide_eq_true (List.mem_filter.mp (wr.mem_iff.mp
      (firstCross_subset _ _ _ (labels ▸ hq)))).2
    by_contra h
    simp [sourceWeight,h] at good
  have perm : (powerOrder k.primeFactors k).reverse.Perm k.primeFactors.toList :=
    (List.reverse_perm _).trans (List.mergeSort_perm _ _)
  rw [order] at perm
  have nd := List.nodup_cons.mp (perm.nodup_iff.mpr k.primeFactors.nodup_toList)
  have rp : r.Prime := Nat.prime_of_mem_primeFactors (mem_toList.mp (perm.mem_iff.mp (by simp)))
  have outside : r ∉ A.members := by
    rw [lab]
    change r ∉ insert pivot ps.toFinset
    intro hr
    rcases mem_insert.mp hr with e | h
    · exact nd.1 (by simp [e])
    · exact (List.nodup_cons.mp nd.2).1 (sub (List.mem_toFinset.mp h))
  have sel : q ∈ members (.anchor pivot ps) := mem_insert_of_mem (List.mem_toFinset.mpr hq)
  have ip : pivot ∈ members (.anchor pivot ps) := mem_insert_self ..
  have qeq := assigned_power_eq P src hit sel
  have peq := assigned_power_eq P src hit ip
  have sorted := powerOrder_descending k.primeFactors k
  rw [order] at sorted
  have qb := sub hq
  have neq : q ≠ pivot := fun e => nd.1 (e ▸ List.mem_cons_of_mem _ qb)
  have lt := lt_of_le_of_ne ((List.pairwise_cons.mp sorted).1 q (List.mem_cons_of_mem _ qb))
    (fullPower_ne_of_primeFactors (assigned_members P k _ assn sel) (assigned_members P k _ assn ip) neq)
  have pivot_active : pivot ∈ P.primes := by
    have h := (anchor_dominates_rest P src order q (List.mem_cons_of_mem _ qb))
    have wr : (weightOrder P k bases).Perm _ := List.mergeSort_perm _ _
    have good := of_decide_eq_true (List.mem_filter.mp (wr.mem_iff.mp
      (firstCross_subset _ _ _ (labels ▸ hq)))).2
    by_contra hn
    simp [sourceWeight,hn] at h
    exact (not_lt_of_ge h) good
  refine ⟨List.mem_toFinset.mpr ?_,?_,?_⟩
  · apply mem_before_of_label_lt (fullPower x.natAbs) (powerOrder P.primes x.natAbs)
    · exact List.pairwise_reverse.mp (powerOrder_descending ..)
    · exact (List.mergeSort_perm _ _).mem_iff.mpr (mem_toList.mpr act)
    · simpa only [qeq,peq] using (show fullPower x.natAbs q < fullPower x.natAbs pivot by rwa [qeq,peq])
  · rw [qeq,← Nat.div_div_eq_div_mul]
    exact reserved_companion_cutoff P src many rp outside (ps := [pivot]) order qb
  · have val : component P x q = w q := by
      simpa only [w,sourceWeight,if_pos act,component,Int.natAbs_natCast] using assigned_target_weight P src hit sel
    rw [val,eqn,List.getLastD_concat]
    have sorted' := weightOrder_decreasing P k bases
    rw [parts] at sorted'
    rw [eqn,List.mem_append,List.mem_singleton] at hq
    rcases hq with h | rfl
    · exact (List.pairwise_append.mp sorted').2.2 q h t (by simp)
    · rfl

/-- The eligible sets for a matching anchor family are the nested cutoff
prefixes of the same paying prime's predecessors. -/
theorem anchor_tail_family_bill (P : Profile) (M : ℕ) (x : ℤ) {p : ℕ} (hp : p ≠ 0)
    (F : Finset (Choice × CarrierLabel)) (keys : F ⊆ matchingFamily P M x p (some p))
    (s : AnchorRow) (hs : s ∈ anchor) (j m : Choice × CarrierLabel → ℕ)
    (d : Choice × CarrierLabel → ℝ) (b : ℕ → ℝ) (price : Choice × CarrierLabel → ℝ)
    (hb : ∀ n ∈ F.image j, 0 < b n) (hd : ∀ K ∈ F, b (j K) ≤ d K)
    (source : ∀ K ∈ F, ∃ k ps, K.1 = .anchor p ps ∧ k ∈ assignedSources P M K.1 K.2 ∧
      m K+1 ≤ ((k/K.2.modulus).primeFactors \ K.2.members).card ∧
      d K ≤ sourceWeight P k (ps.getLastD 0))
    (priced : ∀ K ∈ F, price K ≤
      (s.radius:ℝ)^((1/(Tail.edge s:ℝ))*(10/9:ℝ)^(j K)) /
        ((s.alpha:ℝ)*(eta:ℝ)*(1-(Tail.anchorErr s:ℝ)))) :
    let W := fun K : Choice × CarrierLabel => M/(K.2.modulus * outsideProduct K.2.members (m K))
    ∑ K ∈ F, keyShare P K ⟨.band (b (j K)) (d K) s.alpha,W K,price K⟩ x ≤ s.bill/10^9 := by
  classical
  intro W
  let key (C : Finset ℕ) := if h : ∃ K ∈ F, companions K = C then h.choose else
    (Choice.ordinary [], CarrierLabel.atSource 1 0 ∅)
  have recover {K} (hK : K ∈ F) : key (companions K) = K := by
    have h : ∃ L ∈ F, companions L = companions K := ⟨K,hK,rfl⟩
    dsimp [key]
    rw [dif_pos h]
    obtain ⟨hk,hit,t,a⟩ := mem_filter.mp (keys h.choose_spec.1)
    obtain ⟨hl,hit',u,b'⟩ := mem_filter.mp (keys hK)
    exact matching_companions_injective P hk hl hit hit' (t.trans u.symm) (t ▸ hp)
      (a.trans b'.symm) h.choose_spec.2
  let S := (earlier P x p).toFinset
  let E := fun C => S.filter (fun i => fullPower x.natAbs i ≤ W (key C))
  have valid {K} (h : K ∈ F) {i} (hi : i ∈ companions K) :
      i ∈ E (companions K) ∧ b (j K) ≤ component P x i := by
    obtain ⟨k,ps,branch,src,many,floor'⟩ := source K h
    have hit := (mem_filter.mp (keys h)).2.1
    rw [branch] at src
    have sel : i ∈ ps := List.mem_toFinset.mp (by simpa only [companions,branch] using hi)
    obtain ⟨prior,power,weight⟩ := anchor_companion_eligible P src hit many sel
    exact ⟨mem_filter.mpr ⟨prior,by simpa only [recover h,W] using power⟩,
      (hd K h).trans (floor'.trans weight)⟩
  have bound := anchor_tail_share_sum P M x hp F keys s hs j W price b (fun C => d (key C))
    S E (component P x) (fun i _ => sum_nonneg fun t _ => by split <;> first | exact P.nonneg _ _ | rfl)
    hb (fun K h => by simpa only [recover h] using hd K h)
    (fun _ h => ⟨fun _ hi => (valid h hi).1,filter_subset ..⟩)
    (fun _ h _ hi => (valid h hi).2) (by
      intro K h L g _
      rcases le_total (W (key (companions K))) (W (key (companions L))) with le | le
      · exact Or.inl (fun i hi => mem_filter.mpr ⟨(mem_filter.mp hi).1,(mem_filter.mp hi).2.trans le⟩)
      · exact Or.inr (fun i hi => mem_filter.mpr ⟨(mem_filter.mp hi).1,(mem_filter.mp hi).2.trans le⟩))
    (by intro K h; simp only [E,S,targetExterior,(mem_filter.mp (keys h)).2.2.1,recover h]) priced
  convert bound using 1
  apply sum_congr rfl
  intro K h
  simp only [recover h]

end Erdos708W1.LowMass