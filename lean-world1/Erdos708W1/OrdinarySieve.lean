import Erdos708W1.FiniteCells

namespace Erdos708W1.FiniteGeometry
open Finset LowMass

theorem densityQ_pos {xs : List ℕ} (prime : ∀ p ∈ xs, 1 < p) :
    0 < densityQ xs := by
  induction xs with
  | nil => simp [densityQ]
  | cons p ps ih =>
    have pp := prime p (by simp)
    exact mul_pos (sub_pos.mpr ((div_lt_one (by exact_mod_cast (Nat.zero_lt_of_lt pp))).mpr (by exact_mod_cast pp)))
      (ih fun q h => prime q (by simp [h]))

theorem rank_entries {xs ys : List ℕ}
    (rel : List.Forall₂ (fun p q : ℕ => p.Prime ∧ p ≤ q) xs ys) :
    (∀ p ∈ xs, 1 < p) ∧ (∀ q ∈ ys, 1 < q) := by
  induction rel with
  | nil => simp
  | cons h _ ih =>
    simpa only [List.forall_mem_cons] using
      And.intro (And.intro h.1.one_lt ih.1) (And.intro (h.1.one_lt.trans_le h.2) ih.2)

theorem densityQ_ordered {xs ys : List ℕ}
    (ranks : List.Forall₂ (fun p q : ℕ => p.Prime ∧ p ≤ q) xs ys) :
    densityQ xs ≤ densityQ ys := by
  induction ranks with
  | nil => rfl
  | @cons p q xs ys h rel ih =>
    have pp := h.1
    have ppos : 0 < (p:ℚ) := by exact_mod_cast pp.pos
    have qpos : 0 < (q:ℚ) := by exact_mod_cast pp.pos.trans_le h.2
    have tail := densityQ_pos (rank_entries rel).1
    apply mul_le_mul (sub_le_sub_left (one_div_le_one_div_of_le ppos (by exact_mod_cast h.2)) _) ih tail.le
    exact sub_nonneg.mpr ((div_le_one qpos).mpr (by exact_mod_cast pp.one_le.trans h.2))
/-- Sift the prefix of the actual carrier enumeration. Pointwise prime lower
bounds on the remaining entries control the unsifted density. -/
theorem ordinary_partial_sieve_suffix {lower actual : List ℕ} (sift : ℕ)
    (ranks : List.Forall₂ (fun p q : ℕ => p.Prime ∧ p ≤ q) lower actual)
    (nd : actual.Nodup) (len : sift ≤ actual.length) (pos : 0 < sift) :
    let C := actual.toFinset
    let ρ := ∏ p ∈ C, (1-1/(p:ℝ))
    ∃ S ⊆ C, S.Nonempty ∧ S.card = sift ∧
      (∏ p ∈ S, (1-1/(p:ℝ)))/ρ ≤ 1/(densityQ (lower.drop sift):ℝ) := by
  let pre := actual.take sift
  let post := actual.drop sift
  have splitList : pre ++ post = actual := List.take_append_drop .. 
  have parts := List.nodup_append.mp (splitList ▸ nd)
  have preLen : pre.length = sift := by simp [pre,min_eq_left len]
  have size : pre.toFinset.card = sift := (List.toFinset_card_of_nodup parts.1).trans preLen
  refine ⟨pre.toFinset,fun p hp => List.mem_toFinset.mpr (List.mem_of_mem_take (List.mem_toFinset.mp hp)),
    Finset.card_pos.mp (size ▸ pos),size,?_⟩
  have den (xs : List ℕ) (h : xs.Nodup) :
      (∏ p ∈ xs.toFinset, (1-1/(p:ℝ))) = (densityQ xs:ℝ) := by
    rw [List.prod_toFinset _ h]
    clear h
    induction xs with
    | nil => simp [densityQ]
    | cons p xs ih =>
      simp only [List.map_cons,List.prod_cons,densityQ,Rat.cast_mul,Rat.cast_sub,
        Rat.cast_one,Rat.cast_div,Rat.cast_natCast] at ih ⊢
      change (1-1/(p:ℝ))*_ = (((1-1/(p:ℚ))*densityQ xs:ℚ):ℝ)
      push_cast
      rw [ih]
      rfl
  have ⟨lowerP,actPos⟩ := rank_entries ranks
  have prePos : 0 < densityQ pre := densityQ_pos (fun p hp => actPos p (List.mem_of_mem_take hp))
  have prodEq : densityQ actual = densityQ pre * densityQ post := by
    conv_lhs => rw [← splitList]
    simp [densityQ]
  have tailPos := densityQ_pos (xs := lower.drop sift) (fun p hp => lowerP p (List.mem_of_mem_drop hp))
  have tailLe := densityQ_ordered (List.forall₂_drop sift ranks)
  rw [den _ parts.1, den _ nd,prodEq,Rat.cast_mul,← div_div,div_self (by exact_mod_cast prePos.ne' : (densityQ pre:ℝ) ≠ 0)]
  exact one_div_le_one_div_of_le (by exact_mod_cast tailPos) (by exact_mod_cast tailLe)

/-- Each checked rank bounds the corresponding entry of the sorted actual
set. Counting the first i+1 actual bases rules out a smaller i-th base. -/
theorem ranked_actual_list (C E : Finset ℕ) (lower : List ℕ) (len : lower.length = C.card)
    (valid : ∀ p ∈ C, p.Prime ∧ p ∉ E)
    (rows : ∀ i : Fin lower.length, (lower.get i).Prime ∧ rankCheck E i (lower.get i) = true) :
    List.Forall₂ (fun p q : ℕ => p.Prime ∧ p ≤ q) lower (C.sort (· ≤ ·)) := by
  apply List.forall₂_of_length_eq_of_get (by simpa using len)
  intro i hi hc
  obtain ⟨pr,chk⟩ := rows ⟨i,hi⟩
  refine ⟨pr,?_⟩
  let emb := C.orderEmbOfFin len.symm
  let init := Finset.Iic (⟨i,hi⟩ : Fin lower.length)
  have card : init.card = i+1 := Fin.card_Iic _
  change _ ≤ emb ⟨i,hi⟩
  by_contra hn
  have smaller := lt_of_not_ge hn
  let base := lower.get ⟨i,hi⟩
  have sub : init.map emb.toEmbedding ⊆ (range base).filter (fun p => p.Prime ∧ p ∉ E) := by
    intro p hp
    obtain ⟨j,hj,rfl⟩ := mem_map.mp hp
    exact mem_filter.mpr ⟨mem_range.mpr ((emb.monotone (Finset.mem_Iic.mp hj : j ≤ ⟨i,hi⟩)).trans_lt smaller),
      valid _ (C.orderEmbOfFin_mem _ j)⟩
  have count := card_le_card sub
  rw [card_map,card] at count
  have small := of_decide_eq_true chk
  change ((range base).filter (fun p => p.Prime ∧ p ∉ E)).card ≤ i at small
  omega

private def maskUnknownLower : List ℕ := [11,13,17,19,23,29]

set_option maxRecDepth 10000 in
private theorem compiled_mask_prefix (n : ℕ) (hn : n ≤ 6) :
    (((List.range 2048).filter Nat.Prime).drop 4).take n = maskUnknownLower.take n := by
  have tab : ∀ i : Fin 7, (((List.range 2048).filter Nat.Prime).drop 4).take i.val =
      maskUnknownLower.take i.val := by decide +kernel
  exact tab ⟨n,by omega⟩

theorem assigned_mask_ranks (C : Finset ℕ) (pr : ∀ p ∈ C, p.Prime) (size : C.card ≤ 6) :
    let c := -1-(mask (C ∩ smallPrimes):ℤ)
    let known := decodedBases c
    let internal := known ++ ((((List.range 2048).filter Nat.Prime).drop 4).take (C.card-known.length))
    ∃ actual : List ℕ, actual.Nodup ∧ actual.toFinset = C ∧
      List.Forall₂ (fun p q : ℕ => p.Prime ∧ p ≤ q) internal actual := by
  intro c known internal
  let rem := C \ smallPrimes
  let actual := known ++ rem.sort (· ≤ ·)
  have knownEq : known.toFinset = C ∩ smallPrimes := decode_mask inter_subset_right
  have tab : ∀ T ∈ smallPrimes.powerset, (decodedBases (-1-(mask T:ℤ))).Nodup := by decide +kernel
  have nd : known.Nodup := tab _ (mem_powerset.mpr inter_subset_right)
  have num : rem.card = C.card-known.length := by
    have cnt := card_sdiff_add_card_inter C smallPrimes
    rw [← knownEq,List.toFinset_card_of_nodup nd] at cnt
    dsimp [rem]; omega
  have six : rem.card ≤ 6 := num.trans_le ((Nat.sub_le ..).trans size)
  have tabRank : ∀ j : Fin 6, (maskUnknownLower.get ⟨j.val,j.isLt⟩).Prime ∧
      rankCheck smallPrimes j.val (maskUnknownLower.get ⟨j.val,j.isLt⟩) = true := by decide +kernel
  let qs := maskUnknownLower.take rem.card
  have length : qs.length = rem.card := by simp [qs,maskUnknownLower,List.length_take,min_eq_left six]
  have ranked := ranked_actual_list rem smallPrimes qs length
    (fun p hp => ⟨pr _ (mem_sdiff.mp hp).1,(mem_sdiff.mp hp).2⟩)
    (fun i => by
      obtain ⟨i,hi⟩ := i
      have less : i < 6 := (hi.trans_le length.le).trans_le six
      simpa [qs,List.get_eq_getElem] using tabRank ⟨i,less⟩)
  have self : List.Forall₂ (fun p q : ℕ => p.Prime ∧ p ≤ q) known known :=
    List.forall₂_of_length_eq_of_get rfl (fun i hi _ => ⟨pr _ (mem_inter.mp (knownEq ▸
      (List.mem_toFinset.mpr (List.get_mem known ⟨i,hi⟩)))).1,le_rfl⟩)
  have ranks : List.Forall₂ (fun p q : ℕ => p.Prime ∧ p ≤ q) internal actual := by
    dsimp only [internal,actual]
    rw [← num,compiled_mask_prefix _ six]
    exact List.rel_append self ranked
  have ndActual : actual.Nodup := List.nodup_append.mpr ⟨nd,Finset.sort_nodup _ _,by
    intro p h h'
    have inner := mem_inter.mp (knownEq ▸ List.mem_toFinset.mpr h)
    exact (mem_sdiff.mp ((Finset.mem_sort _).mp h')).2 inner.2⟩
  have act : actual.toFinset = C := by
    ext p
    simp only [actual,List.toFinset_append,knownEq,Finset.sort_toFinset,mem_union,mem_inter,rem,mem_sdiff]
    tauto
  exact ⟨actual,ndActual,act,ranks⟩

theorem assigned_mask_sieve (C : Finset ℕ) (pr : ∀ p ∈ C, p.Prime) (size : C.card ≤ 6)
    (sift : ℕ) (sp : 0 < sift) (sl : sift ≤ C.card) :
    let c := -1-(mask (C ∩ smallPrimes):ℤ)
    let known := decodedBases c
    let internal := known ++ ((((List.range 2048).filter Nat.Prime).drop 4).take (C.card-known.length))
    let ρ := ∏ p ∈ C, (1-1/(p:ℝ))
    ∃ S ⊆ C, S.Nonempty ∧ S.card = sift ∧
      (∏ p ∈ S, (1-1/(p:ℝ)))/ρ ≤ 1/(densityQ (internal.drop sift):ℝ) := by
  intro c known internal ρ
  obtain ⟨actual,ndActual,act,ranks⟩ := assigned_mask_ranks C pr size
  have card : actual.length = C.card := act ▸ (List.toFinset_card_of_nodup ndActual).symm
  simpa only [act] using ordinary_partial_sieve_suffix sift ranks ndActual (card ▸ sl) sp

end Erdos708W1.FiniteGeometry