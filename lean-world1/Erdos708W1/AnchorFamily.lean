import Erdos708W1.FiniteCellPrices

namespace Erdos708W1.FiniteGeometry
open FiniteBudget TailArithmetic LowMass Carrier Finset

private noncomputable def companionKey (F : Finset (Choice × CarrierLabel)) (C : Finset ℕ) :=
  if h : ∃ K ∈ F, companions K = C then h.choose else (Choice.ordinary [],CarrierLabel.atSource 1 0 ∅)

private theorem companionKey_eq (P : Profile) {M p : ℕ} {x : ℤ} (hp : p ≠ 0)
    {F : Finset (Choice × CarrierLabel)} (keys : F ⊆ matchingFamily P M x p (some p))
    {K} (h : K ∈ F) : companionKey F (companions K) = K := by
  classical
  have ex : ∃ L ∈ F, companions L = companions K := ⟨K,h,rfl⟩
  simp only [companionKey,dif_pos ex]
  obtain ⟨hk,hit,a,b⟩ := mem_filter.mp (keys ex.choose_spec.1)
  obtain ⟨hl,hit',c,d⟩ := mem_filter.mp (keys h)
  exact matching_companions_injective P hk hl hit hit' (a.trans c.symm) (a ▸ hp)
    (b.trans d.symm) ex.choose_spec.2

theorem finite_band_family (P : Profile) (M : ℕ) (x : ℤ) {p : ℕ} (hp : p ≠ 0)
    (F : Finset (Choice × CarrierLabel)) (keys : F ⊆ matchingFamily P M x p (some p))
    (t : Choice × CarrierLabel → KeyPrice) (b a cap : ℝ) (bp : 0 < b) (ap : 0 < a)
    (a1 : a < 1) (nn : 0 ≤ cap) (data : ∀ K ∈ F, ∃ k ps m d,
      K.1 = .anchor p ps ∧ k ∈ assignedSources P M K.1 K.2 ∧
      m+1 ≤ ((k/K.2.modulus).primeFactors \ K.2.members).card ∧ b ≤ d ∧
      d ≤ sourceWeight P k (ps.getLastD 0) ∧ (t K).rule = .band b d a ∧
      (t K).cutoff = M/(K.2.modulus*outsideProduct K.2.members m) ∧ (t K).price ≤ cap) :
    ∑ K ∈ F, keyShare P K (t K) x ≤ cap := by
  classical
  let S := (earlier P x p).toFinset
  let E (C : Finset ℕ) := S.filter fun i => fullPower x.natAbs i ≤ (t (companionKey F C)).cutoff
  let d (C : Finset ℕ) := match (t (companionKey F C)).rule with | .band _ v _ => v | _ => 0
  let prob (C : Finset ℕ) := a^C.card * (1-a)^((∑ i ∈ E C \ C, min (component P x i) (d C))/b)
  have facts {K} (h : K ∈ F) : b ≤ d (companions K) ∧
      (∀ i ∈ companions K, i ∈ E (companions K) ∧ b ≤ component P x i) ∧
      keyShare P K (t K) x ≤ cap*prob (companions K) := by
    obtain ⟨k,ps,m,v,branch,src,count,bd,dθ,rule,cut,price⟩ := data K h
    rw [branch] at src
    obtain ⟨_,hit,payer,_⟩ := mem_filter.mp (keys h)
    have recov := companionKey_eq P hp keys h
    have val : d (companions K) = v := by simp only [d,recov,rule]
    refine ⟨val ▸ bd,?_,?_⟩
    · intro i hi
      have mem : i ∈ ps := List.mem_toFinset.mp (by simpa only [companions,branch] using hi)
      obtain ⟨prior,power,weight⟩ := anchor_companion_eligible P src hit count mem
      exact ⟨mem_filter.mpr ⟨prior,by simpa only [recov,cut] using power⟩,bd.trans (dθ.trans weight)⟩
    · simp only [keyShare,if_pos hit,rule,prob,d,recov,E,S,targetExterior,payer]
      apply mul_le_mul_of_nonneg_right price
      exact mul_nonneg (pow_nonneg ap.le _) (Real.rpow_nonneg (sub_nonneg.mpr a1.le) _)
  have cap' := matching_band_capacity P M x hp F keys S E (component P x)
    (fun i _ => sum_nonneg fun j _ => by split <;> first | exact P.nonneg _ _ | rfl)
    ap a1 bp d
    (by rintro _ h; obtain ⟨K,hK,rfl⟩ := mem_image.mp h; exact (facts hK).1)
    (by rintro _ h; obtain ⟨K,hK,rfl⟩ := mem_image.mp h; exact ⟨fun i hi => ((facts hK).2.1 i hi).1,filter_subset ..⟩)
    (by rintro _ h; obtain ⟨K,hK,rfl⟩ := mem_image.mp h; exact fun i hi => ((facts hK).2.1 i hi).2)
    (by intro C _ D _
        rcases le_total (t (companionKey F C)).cutoff (t (companionKey F D)).cutoff with le | le
        · exact Or.inl (fun _ hi => mem_filter.mpr ⟨(mem_filter.mp hi).1,(mem_filter.mp hi).2.trans le⟩)
        · exact Or.inr (fun _ hi => mem_filter.mpr ⟨(mem_filter.mp hi).1,(mem_filter.mp hi).2.trans le⟩))
  apply (sum_le_sum fun K h => (facts h).2.2).trans
  rw [← mul_sum]
  exact (mul_le_mul_of_nonneg_left cap' nn).trans_eq (mul_one cap)

theorem finite_fixed_family (P : Profile) (M : ℕ) (x : ℤ) {p : ℕ} (hp : p ≠ 0)
    (F : Finset (Choice × CarrierLabel)) (keys : F ⊆ matchingFamily P M x p (some p))
    (t : Choice × CarrierLabel → KeyPrice) (s : AnchorRow) (n : ℕ) (cap : ℝ) (nn : 0 ≤ cap)
    (data : ∀ K ∈ F, ∃ k ps l, K.1 = .anchor p ps ∧ k ∈ assignedSources P M K.1 K.2 ∧
      ps.toFinset.card = n ∧ (t K).rule = .race l ∧ 0 < l ∧ l ≤ sourceWeight P k (ps.getLastD 0) ∧
      (t K).cutoff = M/(K.2.modulus*(⌊Tail.anchorD s/fixedScale s n⌋₊+1).factorial) ∧
      ⌊Tail.anchorD s/fixedScale s n⌋₊+1 ≤ ((k/K.2.modulus).primeFactors \ K.2.members).card ∧
      (t K).price ≤ cap) : ∑ K ∈ F, keyShare P K (t K) x ≤ cap := by
  classical
  let j := ⌊Tail.anchorD s/fixedScale s n⌋₊
  let R := (j+1).factorial
  let W (K : Choice × CarrierLabel) := M/(K.2.modulus*R)
  let l (C : Finset ℕ) := match (t (companionKey F C)).rule with | .race v => v | _ => 0
  let prob (K : Choice × CarrierLabel) := race (range (companions K).card)
    (keyRaceRate (l (companions K))) (raceExterior P K (W K) x)
  have facts {K} (h : K ∈ F) : 0 < l (companions K) ∧ (companions K).card = n ∧
      (∃ k ps m, K.1 = .anchor p ps ∧ k ∈ assignedSources P M K.1 K.2 ∧
        m+1 ≤ ((k/K.2.modulus).primeFactors \ K.2.members).card ∧
        R ≤ outsideProduct K.2.members m ∧ l (companions K) ≤ sourceWeight P k (ps.getLastD 0)) ∧
      keyShare P K (t K) x ≤ cap*prob K := by
    obtain ⟨k,ps,v,branch,src,card,rule,lp,floor',cut,many,price⟩ := data K h
    have val : l (companions K) = v := by simp only [l,companionKey_eq P hp keys h,rule]
    refine ⟨val ▸ lp,by simpa only [companions,branch] using card,
      ⟨k,ps,j,branch,src,many,factorial_reserve_le ..,val ▸ floor'⟩,?_⟩
    have hit := (mem_filter.mp (keys h)).2.1
    simp only [keyShare,hit,if_true,rule,cut,prob,val]
    apply mul_le_mul_of_nonneg_right price
    apply prod_nonneg
    intro i _
    exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) lp.le)
      (add_nonneg (mul_nonneg (Nat.cast_nonneg _) lp.le) (raceExterior_nonneg ..))
  have cap' := fixed_anchor_actual_capacity P M x hp F keys R n (Nat.factorial_pos _) l
    (fun _ h => (facts h).1) (fun _ h => (facts h).2.1) (fun _ h => (facts h).2.2.1)
  apply (sum_le_sum fun K h => (facts h).2.2.2).trans
  rw [← mul_sum]
  exact (mul_le_mul_of_nonneg_left cap' nn).trans_eq (mul_one cap)

end Erdos708W1.FiniteGeometry