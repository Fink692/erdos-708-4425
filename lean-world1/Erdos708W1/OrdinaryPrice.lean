import Erdos708W1.OrdinaryRowBounds
import Erdos708W1.CellSelection

namespace Erdos708W1.FiniteGeometry
open LowMass Carrier TailArithmetic FiniteBudget Finset

/-- Select a checked finite ordinary price once. Its transfer and its cap
for every compatible bucket refer to the same row. -/
theorem finite_ordinary_price (P : Profile) {M k : ℕ} {ps : List ℕ} {A : CarrierLabel}
    (src : k ∈ assignedSources P M (.ordinary ps) A) (z : ℤ)
    (finite : 1/64 < sourceWeight P k (ps.getLastD 0)) (low : P.reciprocalMass < (H:ℝ))
    (cells : FiniteCellSoundness) :
    ∃ (l price : ℝ) (W : ℕ), 0 < l ∧ l ≤ sourceWeight P k (ps.getLastD 0) ∧
      fullPower k A.terminal ≤ W ∧ 0 ≤ price ∧
      (∀ (lo hi : ℚ) (b : Bucket), compatibleBills lo hi b = true →
        (lo:ℝ) < sourceWeight P k A.terminal → sourceWeight P k A.terminal ≤ (hi:ℝ) →
        price ≤ (max (10*b.ordinary.foldl max 0) (b.tail.foldl max 0):ℕ)/(10^9:ℝ)) ∧
      (∑ x ∈ interval 0 M, if x.natAbs ∈ assignedSources P M (.ordinary ps) A then
        max (P.score x-coefficient) 0 else 0) ≤ ∑ x ∈ interval z M,
          keyPayment P (.ordinary ps,A) ⟨.race l,W,price⟩ x := by
  classical
  obtain ⟨s,hs,lower,high,t,ht,gap,total,row,hr,code,sift,pay,w,ok⟩ :=
    assigned_ordinary_witness P src finite cells
  obtain ⟨n,many,transfer⟩ := checkOrdinaryRow_sound P src z low.le s t row sift pay w
    lower.le high gap total code ok
  have chk := ok
  simp only [checkOrdinaryRow,Bool.and_eq_true,checkOrdinaryPayment,decide_eq_true_eq] at chk
  have eqn := congrArg CarrierLabel.members (mem_filter.mp src).2.2.2
  change A.members = ps.toFinset at eqn
  have power := ordinary_power_reserve P src many A.terminal (eqn ▸ ordinary_payer_mem P src)
  refine ⟨_,_,_,by exact_mod_cast chk.2.1.1,lower.le,by simpa only [Nat.div_div_eq_div_mul] using power,
    by positivity,?_,transfer⟩
  intro lo hi b comp pl pu
  obtain ⟨left,right⟩ := ordinary_payer_slice_bounds P src s t lower total
  obtain ⟨hlo,hhi,_⟩ := ordinary_finite_domain P src finite
  have sized : ps.length ∈ ordinarySizes := List.mem_map.mpr
    ⟨ps.length-2,List.mem_range.mpr (by omega),by omega⟩
  have cap := compatibleBills_ordinary comp sized hs ht hr (by exact_mod_cast left.trans_le pu)
    (by exact_mod_cast pl.trans_le right)
  have scaled : 10*row.bill ≤ max (10*b.ordinary.foldl max 0) (b.tail.foldl max 0) :=
    (Nat.mul_le_mul_left 10 cap).trans (le_max_left ..)
  push_cast
  exact (div_le_div_iff₀ (by norm_num) (by norm_num)).mpr (by
    have bound : 10*(row.bill:ℝ) ≤ (max (10*b.ordinary.foldl max 0) (b.tail.foldl max 0):ℕ) := by exact_mod_cast scaled
    push_cast at bound
    linarith)

theorem assigned_ordinary_price (P : Profile) {M k : ℕ} {ps : List ℕ} {A : CarrierLabel}
    (src : k ∈ assignedSources P M (.ordinary ps) A) (z : ℤ)
    (low : P.reciprocalMass < (H:ℝ))
    (cells : FiniteCellSoundness) :
    ∃ (l price : ℝ) (W : ℕ), 0 < l ∧ l ≤ sourceWeight P k (ps.getLastD 0) ∧
      fullPower k A.terminal ≤ W ∧ 0 ≤ price ∧
      (∀ (lo hi : ℚ) (b : Bucket), compatibleBills lo hi b = true →
        (lo:ℝ) < sourceWeight P k A.terminal → sourceWeight P k A.terminal ≤ (hi:ℝ) →
        price ≤ (max (10*b.ordinary.foldl max 0) (b.tail.foldl max 0):ℕ)/(10^9:ℝ)) ∧
      (∑ x ∈ interval 0 M, if x.natAbs ∈ assignedSources P M (.ordinary ps) A then
        max (P.score x-coefficient) 0 else 0) ≤ ∑ x ∈ interval z M,
          keyPayment P (.ordinary ps,A) ⟨.race l,W,price⟩ x := by
  classical
  by_cases finite : 1/64 < sourceWeight P k (ps.getLastD 0)
  · exact finite_ordinary_price P src z finite low cells
  have small := le_of_not_gt finite
  obtain ⟨s,hs,lo,hi,transfer⟩ := ordinary_tail_transfer P src small low
  obtain ⟨t,ht,tl,tr,pos,_,res,bases,tail,_,order,_,many⟩ := ordinary_tail_source P src small
  obtain rfl := ordinary_slab_unique hs ht lo hi tl tr
  have eqn := congrArg CarrierLabel.members (mem_filter.mp src).2.2.2
  change A.members = ps.toFinset at eqn
  have payer := ordinary_payer_mem P src
  have power := ordinary_power_reserve P src many A.terminal (eqn ▸ payer)
  have sorted := weightOrder_decreasing P k bases
  rw [order] at sorted
  have headBound : sourceWeight P k A.terminal ≤ sourceWeight P k (ps.headD 0) := by
    have paid := List.mem_toFinset.mp payer
    cases ps with
    | nil => exact (List.not_mem_nil paid).elim
    | cons a as =>
      rcases List.mem_cons.mp paid with same | rest
      · simp [same]
      · exact (List.pairwise_cons.mp (List.pairwise_append.mp sorted).1).1 _ rest
  refine ⟨_,_,_,pos,le_rfl,by simpa only [Nat.add_sub_cancel,Nat.div_div_eq_div_mul] using power,
    by positivity,?_,transfer z⟩
  intro a b bucket ok lower _
  have cap := compatibleBills_tail ok ht (by exact_mod_cast lower.trans_le (headBound.trans tr))
  exact div_le_div_of_nonneg_right (by exact_mod_cast cap.trans (le_max_right _ _)) (by norm_num)

private theorem earlier_power_le (P : Profile) (x : ℤ) {p : ℕ} (hp : p ∈ P.primes) :
    ∀ q ∈ (earlier P x p).toFinset, fullPower x.natAbs q ≤ fullPower x.natAbs p := by
  let xs := powerOrder P.primes x.natAbs
  have sorted := List.pairwise_reverse.mp (powerOrder_descending P.primes x.natAbs)
  have mem : p ∈ xs := (List.mergeSort_perm _ _).mem_iff.mpr (mem_toList.mpr hp)
  change xs.Pairwise (fun i j => fullPower x.natAbs i ≤ fullPower x.natAbs j) at sorted
  change ∀ q ∈ (xs.takeWhile (· != p)).toFinset, _
  generalize xs = ys at mem sorted ⊢
  induction ys with
  | nil => simp
  | cons a as ih =>
    by_cases eqn : a = p
    · simp [eqn]
    · have tail := (List.mem_cons.mp mem).resolve_left (Ne.symm eqn)
      simp only [List.takeWhile_cons, bne_iff_ne.mpr eqn, if_true,List.toFinset_cons,mem_insert]
      rintro q (rfl | h)
      · exact (List.pairwise_cons.mp sorted).1 _ tail
      · exact ih tail (List.pairwise_cons.mp sorted).2 _ h

/-- The terminal power cutoff includes all earlier labels. Finite and tail
ordinary keys can therefore use the same race capacity. -/
theorem ordinary_family_of_prices (P : Profile) (M : ℕ) (x : ℤ) {p : ℕ} (hp : p ∈ P.primes)
    (t : Choice × CarrierLabel → KeyPrice) {cap : ℝ} (capNN : 0 ≤ cap)
    (data : ∀ K ∈ matchingFamily P M x p none, ∃ k ps l,
      K.1 = .ordinary ps ∧ k ∈ assignedSources P M K.1 K.2 ∧ (t K).rule = .race l ∧
      0 < l ∧ l ≤ sourceWeight P k (ps.getLastD 0) ∧ fullPower k p ≤ (t K).cutoff ∧
      (t K).price ≤ cap) :
    ∑ K ∈ matchingFamily P M x p none, keyShare P K (t K) x ≤ cap := by
  classical
  let F := matchingFamily P M x p none
  have pn := (P.prime p hp).ne_zero
  let S := (earlier P x p).toFinset.filter (fun i => 0 < component P x i)
  let lookup (C : Finset ℕ) := if h : ∃ K ∈ F, companions K = C then h.choose else
    (Choice.ordinary [],CarrierLabel.atSource 1 0 ∅)
  have recover {K} (h : K ∈ F) : lookup (companions K) = K := by
    have e : ∃ L ∈ F, companions L = companions K := ⟨K,h,rfl⟩
    dsimp [lookup]
    rw [dif_pos e]
    obtain ⟨hk,hit,t1,a⟩ := mem_filter.mp e.choose_spec.1
    obtain ⟨hl,hit',t2,b⟩ := mem_filter.mp h
    exact matching_companions_injective P hk hl hit hit' (t1.trans t2.symm) (t1 ▸ pn) (a.trans b.symm) e.choose_spec.2
  let rate (C : Finset ℕ) := match (t (lookup C)).rule with | .race l => l | _ => 0
  let Y (C : Finset ℕ) := ∑ i ∈ S \ C, component P x i
  have facts {K} (hk : K ∈ F) :
      0 < rate (companions K) ∧ (∀ i ∈ companions K, i ∈ S ∧ rate (companions K) ≤ component P x i) ∧
      keyShare P K (t K) x ≤ cap * race (range (companions K).card)
        (fun j => ((j+1:ℕ):ℝ)*rate (companions K)) (Y (companions K)) := by
    obtain ⟨k,ps,l,branch,src,rule,lp,floor',power,price⟩ := data K hk
    obtain ⟨_,hit,term,_⟩ := mem_filter.mp hk
    have rEq : rate (companions K) = l := by simp only [rate,recover hk,rule]
    rw [branch] at src
    have payer : p ∈ ps.toFinset := term ▸ ordinary_payer_mem P src
    have active : ps.toFinset ⊆ P.primes := by
      intro i hi
      have pos := ((ordinary_selected_weights P src).2.2 _ (List.mem_toFinset.mp hi)).1
      by_contra absent
      simp [sourceWeight,absent] at pos
    have cutoff := (assigned_power_eq P src hit payer).le.trans power
    have prior := ordinary_prior P src hit active
    rw [term] at prior
    rw [rEq]
    refine ⟨lp,?_,?_⟩
    · intro i hi
      have h : i ∈ ps.toFinset.erase K.2.terminal := by simpa only [companions,branch] using hi
      have mem := (mem_erase.mp h).2
      have lower := floor'.trans (((ordinary_selected_weights P src).2.2 i (List.mem_toFinset.mp mem)).2)
      have val := assigned_target_weight P src hit mem
      simp only [sourceWeight,if_pos (active mem),component,Int.natAbs_natCast] at val
      have weight : l ≤ component P x i := lower.trans_eq (by simpa only [sourceWeight,if_pos (active mem),
        component,Int.natAbs_natCast] using val.symm)
      exact ⟨mem_filter.mpr ⟨prior (by exact h),lp.trans_le weight⟩,weight⟩
    · have yEq : raceExterior P K (t K).cutoff x = Y (companions K) := by
        unfold raceExterior targetExterior Y
        rw [term]
        have full : (earlier P x p).toFinset.filter (fun i => fullPower x.natAbs i ≤ (t K).cutoff) =
            (earlier P x p).toFinset := filter_true_of_mem (fun i hi => (earlier_power_le P x hp i hi).trans cutoff)
        rw [full]
        symm
        apply sum_subset_zero_on_sdiff (sdiff_subset_sdiff (filter_subset ..) Subset.rfl) _ (fun _ _ => rfl)
        intro i hi
        have m := mem_sdiff.mp hi
        have mem := mem_sdiff.mp m.1
        have non := m.2
        simp only [S,mem_sdiff,mem_filter,mem.1,mem.2,not_false_eq_true,and_true,true_and,not_lt] at non
        exact le_antisymm non (sum_nonneg fun j _ => by split <;> first | exact P.nonneg _ _ | rfl)
      have yn : 0 ≤ Y (companions K) := yEq ▸ raceExterior_nonneg P K (t K).cutoff x
      simp only [keyShare,if_pos hit,rule]
      change (t K).price * _ ≤ _
      rw [← yEq]
      exact mul_le_mul_of_nonneg_right price (prod_nonneg fun i _ => div_nonneg
        (mul_nonneg (Nat.cast_nonneg _) lp.le)
        (add_nonneg (mul_nonneg (Nat.cast_nonneg _) lp.le) (raceExterior_nonneg ..)))
  have bound := matching_ordinary_capacity P M x pn F Subset.rfl S (component P x)
    (fun i hi => (mem_filter.mp hi).2)
    (by rintro _ h; obtain ⟨K,hK,rfl⟩ := mem_image.mp h; exact fun i hi => ((facts hK).2.1 i hi).1)
    rate Y (by rintro _ h; obtain ⟨K,hK,rfl⟩ := mem_image.mp h; exact (facts hK).1)
    (by rintro _ h; obtain ⟨K,hK,rfl⟩ := mem_image.mp h; exact fun i hi => ((facts hK).2.1 i hi).2)
    (fun _ _ => le_rfl)
  apply (sum_le_sum fun K h => (facts h).2.2).trans
  rw [← mul_sum]
  exact (mul_le_mul_of_nonneg_left bound capNN).trans_eq (mul_one cap)

end Erdos708W1.FiniteGeometry