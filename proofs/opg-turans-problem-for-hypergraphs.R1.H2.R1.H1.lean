import OMAReductions.R_opg_turans_problem_for_hypergraphs_R1_H2_R1

-- Credit: @BeiningWu
-- uses note #1361890 for the complement-covering reduction

open Finset
open scoped BigOperators

namespace TuranEight

variable {α β : Type*} [DecidableEq α]

private theorem card_intersecting_pairs_le_three {β : Type*} [DecidableEq β]
    (C : Finset β) (Q : Finset (Finset β)) (hC : C.card = 4)
    (hQ : ∀ S ∈ Q, S ⊆ C ∧ S.card = 2)
    (hIntersect : ∀ S ∈ Q, ∀ T ∈ Q, ∃ e ∈ S, e ∈ T) :
    Q.card ≤ 3 := by
  let Q' := Q.image fun S => C \ S
  have hcardImage : Q'.card = Q.card := by
    apply Finset.card_image_of_injOn
    intro S hS T hT hEq
    have hc := congrArg (fun A : Finset β => C \ A) hEq
    simpa only [Finset.sdiff_sdiff_eq_self (hQ S hS).1,
      Finset.sdiff_sdiff_eq_self (hQ T hT).1] using hc
  have hDisjoint : Disjoint Q Q' := by
    apply Finset.disjoint_left.mpr
    intro S hS hS'
    obtain ⟨T, hT, rfl⟩ := Finset.mem_image.mp hS'
    obtain ⟨e, he, heT⟩ := hIntersect (C \ T) hS T hT
    exact (Finset.mem_sdiff.mp he).2 heT
  have hSubset : Q ∪ Q' ⊆ C.powersetCard 2 := by
    intro S hS
    rcases Finset.mem_union.mp hS with hS | hS
    · exact Finset.mem_powersetCard.mpr (hQ S hS)
    · obtain ⟨T, hT, rfl⟩ := Finset.mem_image.mp hS
      refine Finset.mem_powersetCard.mpr ⟨Finset.sdiff_subset, ?_⟩
      rw [Finset.card_sdiff_of_subset (hQ T hT).1, hC, (hQ T hT).2]
  have hbound := Finset.card_le_card hSubset
  rw [Finset.card_union_of_disjoint hDisjoint, hcardImage,
    Finset.card_powersetCard, hC] at hbound
  change Q.card + Q.card ≤ 6 at hbound
  omega

private theorem cover_four_ge_five {α : Type*} [DecidableEq α]
    (W : Finset α) (B : Finset (Finset α))
    (hW : W.card = 7) (hB : ∀ K ∈ B, K ⊆ W ∧ K.card = 4)
    (hPair : ∀ x ∈ W, ∀ y ∈ W, x ≠ y → ∃ K ∈ B, x ∈ K ∧ y ∈ K) :
    5 ≤ B.card := by
  by_contra! hTooFew
  let through (v : α) := B.filter (fun K => v ∈ K)
  have hTogether (x : α) (hx : x ∈ W) (y : α) (hy : y ∈ W) :
      ∃ K ∈ B, x ∈ K ∧ y ∈ K := by
    by_cases heq : x = y
    · subst y
      have hPos : 0 < (W.erase x).card := by rw [Finset.card_erase_of_mem hx, hW]; decide
      obtain ⟨z, hz⟩ := Finset.card_pos.mp hPos
      obtain ⟨hne, hzW⟩ := Finset.mem_erase.mp hz
      obtain ⟨K, hKB, hxK, _⟩ := hPair x hx z hzW hne.symm
      exact ⟨K, hKB, hxK, hxK⟩
    · exact hPair x hx y hy heq
  have hUnion (v : α) (hv : v ∈ W) : (through v).biUnion id = W := by
    ext x
    constructor
    · intro hx
      obtain ⟨K, hK, hxK⟩ := Finset.mem_biUnion.mp hx
      exact (hB K (Finset.mem_filter.mp hK).1).1 hxK
    · intro hx
      obtain ⟨K, hKB, hvK, hxK⟩ := hTogether v hv x hx
      exact Finset.mem_biUnion.mpr ⟨K, Finset.mem_filter.mpr ⟨hKB, hvK⟩, hxK⟩
  have hTwo (v : α) (hv : v ∈ W) : 2 ≤ (through v).card := by
    have h := Finset.card_biUnion_le (s := through v) (t := id)
    rw [hUnion v hv, hW] at h
    change 7 ≤ ∑ K ∈ through v, K.card at h
    have hs : (∑ K ∈ through v, K.card) = (through v).card * 4 :=
      Finset.sum_const_nat (fun K hK => (hB K (Finset.mem_filter.mp hK).1).2)
    rw [hs] at h
    omega
  have hTotal : (∑ v ∈ W, (through v).card) = B.card * 4 := by
    have hSwap : (∑ v ∈ W, (through v).card) =
        ∑ K ∈ B, (W.filter fun v => v ∈ K).card := by
      simp only [through, Finset.card_filter]
      exact Finset.sum_comm
    rw [hSwap]
    apply Finset.sum_const_nat
    intro K hK
    have hFilter : W.filter (fun v => v ∈ K) = K := by
      ext x
      simp only [Finset.mem_filter, and_iff_right_iff_imp]
      exact fun hx => (hB K hK).1 hx
    rw [hFilter, (hB K hK).2]
  have hFour : B.card = 4 := by
    have hLower : W.card * 2 ≤ ∑ v ∈ W, (through v).card := by
      simpa only [Finset.sum_const, smul_eq_mul] using
        Finset.sum_le_sum (s := W) hTwo
    rw [hTotal, hW] at hLower
    omega
  let L := W.filter (fun v => (through v).card = 2)
  have hL : 5 ≤ L.card := by
    have hWeight : ∀ v ∈ W, 3 ≤ (through v).card + (if (through v).card = 2 then 1 else 0) := by
      intro v hv
      have h := hTwo v hv
      split <;> omega
    have h := Finset.sum_le_sum (s := W) hWeight
    rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, hW, hTotal, hFour,
      ← Finset.card_filter] at h
    change 7 * 3 ≤ 4 * 4 + L.card at h
    omega
  have hInjective : Set.InjOn through L := by
    intro x hx y hy hEq
    by_contra hne
    obtain ⟨hxW, hxCard⟩ := Finset.mem_filter.mp hx
    obtain ⟨K, M, hKM, hEqPair⟩ := Finset.card_eq_two.mp hxCard
    have hK : K ∈ through x := hEqPair.symm ▸ Finset.mem_insert_self K {M}
    have hM : M ∈ through x := hEqPair.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self M)
    have hUnionKM : K ∪ M = W := by
      have h := hUnion x hxW
      rw [hEqPair] at h
      simpa [Finset.biUnion_insert] using h
    have hInter := Finset.card_union_add_card_inter K M
    rw [hUnionKM, hW, (hB K (Finset.mem_filter.mp hK).1).2,
      (hB M (Finset.mem_filter.mp hM).1).2] at hInter
    have hxInter : x ∈ K ∩ M :=
      Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp hK).2, (Finset.mem_filter.mp hM).2⟩
    have hyK : K ∈ through y := hEq ▸ hK
    have hyM : M ∈ through y := hEq ▸ hM
    have hyInter : y ∈ K ∩ M := Finset.mem_inter.mpr
      ⟨(Finset.mem_filter.mp hyK).2, (Finset.mem_filter.mp hyM).2⟩
    have hCard : 1 < (K ∩ M).card := Finset.one_lt_card.mpr ⟨x, hxInter, y, hyInter, hne⟩
    omega
  let Q := L.image through
  have hQ (S : Finset (Finset α)) (hS : S ∈ Q) : S ⊆ B ∧ S.card = 2 := by
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hS
    exact ⟨Finset.filter_subset _ _, (Finset.mem_filter.mp hx).2⟩
  have hIntersect : ∀ S ∈ Q, ∀ T ∈ Q, ∃ K ∈ S, K ∈ T := by
    intro S hS T hT
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hS
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hT
    obtain ⟨K, hKB, hxK, hyK⟩ := hTogether x (Finset.mem_filter.mp hx).1 y (Finset.mem_filter.mp hy).1
    exact ⟨K, Finset.mem_filter.mpr ⟨hKB, hxK⟩, Finset.mem_filter.mpr ⟨hKB, hyK⟩⟩
  have hSmall := card_intersecting_pairs_le_three B Q hFour hQ hIntersect
  rw [show Q.card = L.card from Finset.card_image_of_injOn hInjective] at hSmall
  omega

def deleteAt (F : Finset (Finset α)) (x : α) : Finset (Finset α) :=
  F.filter (fun e => x ∉ e)

omit [DecidableEq α] in
theorem sum_filter_card_comm (s : Finset α) (t : Finset β) (p : α → β → Prop)
    [DecidableRel p] :
    (∑ x ∈ s, (t.filter (p x)).card) = ∑ y ∈ t, (s.filter (fun x => p x y)).card := by
  simp only [Finset.card_filter]
  exact Finset.sum_comm

theorem deletion_sum (W : Finset α) (F : Finset (Finset α))
    (hF : ∀ e ∈ F, e ⊆ W ∧ e.card = 3) :
    (∑ x ∈ W, (deleteAt F x).card) = F.card * (W.card - 3) := by
  unfold deleteAt
  rw [sum_filter_card_comm]
  calc
    _ = ∑ _e ∈ F, (W.card - 3) := by
      apply Finset.sum_congr rfl
      intro e he
      rw [← Finset.sdiff_eq_filter, Finset.card_sdiff_of_subset (hF e he).1, (hF e he).2]
    _ = _ := by simp

theorem delete_subsets (W : Finset α) (F : Finset (Finset α)) (x : α)
    (hF : ∀ e ∈ F, e ⊆ W ∧ e.card = 3) :
    ∀ e ∈ deleteAt F x, e ⊆ W.erase x ∧ e.card = 3 := by
  intro e he
  obtain ⟨hFe, hxe⟩ := Finset.mem_filter.mp he
  have hs := hF e hFe
  exact ⟨fun y hy => Finset.mem_erase.mpr ⟨fun eq => hxe (eq ▸ hy), hs.1 hy⟩, hs.2⟩

private theorem upper_bound
    (F : Finset (Finset (Fin 8)))
    (h3 : ∀ e ∈ F, e.card = 3)
    (hfree : ∀ K : Finset (Fin 8), K.card = 5 → ¬ K.powersetCard 3 ⊆ F) :
    F.card ≤ 48 := by
  let U : Finset (Fin 8) := univ
  let M := U.powersetCard 3 \ F
  have hU : U.card = 8 := by simp [U]
  have hsubF : F ⊆ U.powersetCard 3 := fun e he =>
    Finset.mem_powersetCard.mpr ⟨Finset.subset_univ e, h3 e he⟩
  have hM : ∀ e ∈ M, e ⊆ U ∧ e.card = 3 := fun e he =>
    Finset.mem_powersetCard.mp (Finset.mem_sdiff.mp he).1
  have havoid (x : Fin 8) : 5 ≤ (deleteAt M x).card := by
    let W := U.erase x
    let B := (deleteAt M x).image (fun e => W \ e)
    have hx : x ∈ U := Finset.mem_univ x
    have hW : W.card = 7 := by dsimp [W]; rw [Finset.card_erase_of_mem hx, hU]
    have heW : ∀ e ∈ deleteAt M x, e ⊆ W ∧ e.card = 3 :=
      delete_subsets U M x hM
    have hB : ∀ b ∈ B, b ⊆ W ∧ b.card = 4 := by
      intro b hb
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hb
      obtain ⟨he_sub, he_card⟩ := heW e he
      exact ⟨Finset.sdiff_subset, by rw [Finset.card_sdiff_of_subset he_sub, hW, he_card]⟩
    have hPair : ∀ a ∈ W, ∀ b ∈ W, a ≠ b → ∃ K ∈ B, a ∈ K ∧ b ∈ K := by
      intro a ha b hb hab
      let C := (W.erase a).erase b
      have hb' : b ∈ W.erase a := Finset.mem_erase.mpr ⟨hab.symm, hb⟩
      have hC : C.card = 5 := by
        dsimp [C]
        rw [Finset.card_erase_of_mem hb', Finset.card_erase_of_mem ha, hW]
      obtain ⟨e, heC, heF⟩ := Finset.not_subset.mp (hfree C hC)
      obtain ⟨he_sub, he_card⟩ := Finset.mem_powersetCard.mp heC
      have hCW : C ⊆ W := (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
      have heMx : e ∈ deleteAt M x := Finset.mem_filter.mpr
        ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_powersetCard.mpr
          ⟨(he_sub.trans hCW).trans (Finset.erase_subset _ _), he_card⟩, heF⟩,
            fun hx => Finset.notMem_erase x U (he_sub.trans hCW hx)⟩
      have ha' : a ∉ e := fun hae => Finset.notMem_erase a W
        (Finset.mem_of_mem_erase (he_sub hae))
      have hb' : b ∉ e := fun hbe => Finset.notMem_erase b (W.erase a) (he_sub hbe)
      exact ⟨W \ e, Finset.mem_image.mpr ⟨e, heMx, rfl⟩,
        Finset.mem_sdiff.mpr ⟨ha, ha'⟩, Finset.mem_sdiff.mpr ⟨hb, hb'⟩⟩
    exact (cover_four_ge_five W B hW hB hPair).trans Finset.card_image_le
  have hsum : U.card * 5 ≤ ∑ x ∈ U, (deleteAt M x).card := by
    simpa only [Finset.sum_const, smul_eq_mul] using
      (Finset.sum_le_sum (s := U) (fun x _ => havoid x))
  rw [deletion_sum U M hM, hU] at hsum
  have htotal := Finset.card_sdiff_add_card_eq_card hsubF
  change M.card + F.card = (U.powersetCard 3).card at htotal
  rw [Finset.card_powersetCard, hU] at htotal
  change M.card + F.card = 56 at htotal
  change 40 ≤ M.card * 5 at hsum
  omega

end TuranEight

open TuranEight in
theorem OMA.solution : OMA.R_opg_turans_problem_for_hypergraphs_R1_H2_R1.H1 :=
  upper_bound
