import OMAReductions.R_opg_turans_problem_for_hypergraphs_R1_H1_R1

-- Step opg-turans-problem-for-hypergraphs.R1.H1.R1.H1: hypothesis H1 of reduction opg-turans-problem-for-hypergraphs.R1.H1.R1
-- Credit: @BeiningWu

open Finset
open scoped BigOperators

namespace TuranNine

variable {α β : Type*} [DecidableEq α]

def deleteAt (F : Finset (Finset α)) (x : α) : Finset (Finset α) :=
  F.filter (fun e => x ∉ e)

def deg (F : Finset (Finset α)) (x : α) : ℕ :=
  (F.filter (fun e => x ∈ e)).card

def codeg (F : Finset (Finset α)) (x y : α) : ℕ :=
  (F.filter (fun e => x ∈ e ∧ y ∈ e)).card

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

theorem degree_sum (W : Finset α) (F : Finset (Finset α))
    (hF : ∀ e ∈ F, e ⊆ W ∧ e.card = 3) :
    (∑ x ∈ W, deg F x) = F.card * 3 := by
  unfold deg
  rw [sum_filter_card_comm]
  calc
    _ = ∑ _e ∈ F, 3 := by
      apply Finset.sum_congr rfl
      intro e he
      have h : W.filter (fun y => y ∈ e) = e := by
        ext y
        simp only [Finset.mem_filter, and_iff_right_iff_imp]
        exact fun hy => (hF e he).1 hy
      rw [h, (hF e he).2]
    _ = _ := by simp

theorem sum_codeg (W : Finset α) (F : Finset (Finset α)) (x : α)
    (hF : ∀ e ∈ F, e ⊆ W ∧ e.card = 3) :
    (∑ y ∈ W.erase x, codeg F x y) = deg F x * 2 := by
  let U := F.filter (fun e => x ∈ e)
  have hfilter (y : α) : F.filter (fun e => x ∈ e ∧ y ∈ e) = U.filter (fun e => y ∈ e) := by
    rw [Finset.filter_filter]
  simp only [codeg, hfilter]
  rw [sum_filter_card_comm]
  calc
    _ = ∑ _e ∈ U, 2 := by
      apply Finset.sum_congr rfl
      intro e he
      have he' := Finset.mem_filter.mp he
      have heW := (hF e he'.1).1
      have heq : (W.erase x).filter (fun y => y ∈ e) = e.erase x := by
        ext y
        simp only [Finset.mem_filter, Finset.mem_erase]
        exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, heW h.2⟩, h.2⟩⟩
      rw [heq, Finset.card_erase_of_mem he'.2, (hF e he'.1).2]
    _ = _ := by simp [U, deg]

theorem degree_delete_add_codeg (F : Finset (Finset α)) (x y : α) :
    deg (deleteAt F x) y + codeg F x y = deg F y := by
  rw [deg, deleteAt, codeg, Finset.filter_filter]
  have h₁ : F.filter (fun e => x ∉ e ∧ y ∈ e) =
      (F.filter (fun e => y ∈ e)).filter (fun e => x ∉ e) := by
    rw [Finset.filter_filter]
    simp only [and_comm]
  have h₂ : F.filter (fun e => x ∈ e ∧ y ∈ e) =
      (F.filter (fun e => y ∈ e)).filter (fun e => x ∈ e) := by
    rw [Finset.filter_filter]
    simp only [and_comm]
  rw [h₁, h₂, add_comm, Finset.card_filter_add_card_filter_not]
  rfl

theorem degree_add_delete (F : Finset (Finset α)) (x : α) :
    deg F x + (deleteAt F x).card = F.card := by
  exact Finset.card_filter_add_card_filter_not (s := F) (fun e => x ∈ e)

theorem delete_subsets (W : Finset α) (F : Finset (Finset α)) (x : α)
    (hF : ∀ e ∈ F, e ⊆ W ∧ e.card = 3) :
    ∀ e ∈ deleteAt F x, e ⊆ W.erase x ∧ e.card = 3 := by
  intro e he
  obtain ⟨hFe, hxe⟩ := Finset.mem_filter.mp he
  have hs := hF e hFe
  exact ⟨fun y hy => Finset.mem_erase.mpr ⟨fun eq => hxe (eq ▸ hy), hs.1 hy⟩, hs.2⟩

theorem delete_free (W : Finset α) (F : Finset (Finset α)) (x : α)
    (hfree : ∀ K ∈ W.powersetCard 4, ¬ K.powersetCard 3 ⊆ F) :
    ∀ K ∈ (W.erase x).powersetCard 4, ¬ K.powersetCard 3 ⊆ deleteAt F x := by
  intro K hK hS
  have hKW : K ∈ W.powersetCard 4 := Finset.mem_powersetCard.mpr
    ⟨(Finset.mem_powersetCard.mp hK).1.trans (Finset.erase_subset _ _),
      (Finset.mem_powersetCard.mp hK).2⟩
  exact hfree K hKW (hS.trans (Finset.filter_subset _ _))

theorem average_bound (W : Finset α) (F : Finset (Finset α)) (b : ℕ)
    (hF : ∀ e ∈ F, e ⊆ W ∧ e.card = 3)
    (h : ∀ x ∈ W, (deleteAt F x).card ≤ b) :
    F.card * (W.card - 3) ≤ W.card * b := by
  rw [← deletion_sum W F hF]
  simpa only [Finset.sum_const, smul_eq_mul] using Finset.sum_le_sum h

theorem average_step (W : Finset α) (F : Finset (Finset α)) (b : ℕ)
    (hF : ∀ e ∈ F, e ⊆ W ∧ e.card = 3)
    (hfree : ∀ K ∈ W.powersetCard 4, ¬ K.powersetCard 3 ⊆ F)
    (hprev : ∀ (W' : Finset α) (F' : Finset (Finset α)), W'.card + 1 = W.card →
      (∀ e ∈ F', e ⊆ W' ∧ e.card = 3) →
      (∀ K ∈ W'.powersetCard 4, ¬ K.powersetCard 3 ⊆ F') → F'.card ≤ b) :
    F.card * (W.card - 3) ≤ W.card * b := by
  apply average_bound W F b hF
  intro x hx
  apply hprev (W.erase x) (deleteAt F x) _ (delete_subsets W F x hF) (delete_free W F x hfree)
  have hp := Finset.card_pos.mpr ⟨x, hx⟩
  rw [Finset.card_erase_of_mem hx]
  omega

theorem regular_six (W : Finset α) (F : Finset (Finset α))
    (hF : ∀ e ∈ F, e ⊆ W ∧ e.card = 3)
    (hW : W.card = 6) (hcard : F.card = 14)
    (h5 : ∀ x ∈ W, (deleteAt F x).card ≤ 7) : ∀ x ∈ W, deg F x = 7 := by
  have hd : ∀ x ∈ W, 7 ≤ deg F x := by
    intro x hx
    have heq := degree_add_delete F x
    have hle := h5 x hx
    omega
  intro x hx
  have hsum := degree_sum W F hF
  have hother : (W.erase x).card * 7 ≤ ∑ y ∈ W.erase x, deg F y := by
    simpa only [Finset.sum_const, smul_eq_mul] using
      Finset.sum_le_sum (s := W.erase x) (fun y hy => hd y (Finset.mem_of_mem_erase hy))
  have hparts := Finset.add_sum_erase W (deg F) hx
  rw [Finset.card_erase_of_mem hx, hW] at hother
  have hx7 := hd x hx
  omega

omit [DecidableEq α] in
theorem bound_four (W : Finset α) (F : Finset (Finset α))
    (hW : W.card = 4) (hF : ∀ e ∈ F, e ⊆ W ∧ e.card = 3)
    (hfree : ∀ K ∈ W.powersetCard 4, ¬ K.powersetCard 3 ⊆ F) :
    F.card ≤ 3 := by
  have hproper : F ⊂ W.powersetCard 3 := by
    refine Finset.ssubset_iff_subset_ne.mpr ⟨fun e he => Finset.mem_powersetCard.mpr (hF e he), ?_⟩
    intro heq
    have hmem : W ∈ W.powersetCard 4 := Finset.mem_powersetCard.mpr ⟨subset_rfl, hW⟩
    exact hfree W hmem heq.ge
  have hcard := Finset.card_lt_card hproper
  rw [Finset.card_powersetCard, hW] at hcard
  exact Nat.le_of_lt_succ hcard

theorem bound_five (W : Finset α) (F : Finset (Finset α))
    (hW : W.card = 5) (hF : ∀ e ∈ F, e ⊆ W ∧ e.card = 3)
    (hfree : ∀ K ∈ W.powersetCard 4, ¬ K.powersetCard 3 ⊆ F) :
    F.card ≤ 7 := by
  have h := average_step W F 3 hF hfree fun W' F' hW' hF' hfree' =>
    bound_four W' F' (by omega) hF' hfree'
  rw [hW] at h
  omega

theorem bound_six (W : Finset α) (F : Finset (Finset α))
    (hW : W.card = 6) (hF : ∀ e ∈ F, e ⊆ W ∧ e.card = 3)
    (hfree : ∀ K ∈ W.powersetCard 4, ¬ K.powersetCard 3 ⊆ F) :
    F.card ≤ 14 := by
  have h := average_step W F 7 hF hfree fun W' F' hW' hF' hfree' =>
    bound_five W' F' (by omega) hF' hfree'
  rw [hW] at h
  omega

private theorem two_degree_patterns (W : Finset α) (d : α → ℕ)
    (hSize : W.card = 7) (hMin : ∀ v ∈ W, 10 ≤ d v) (hSum : (∑ v ∈ W, d v) = 72) :
    (∃ x ∈ W, d x = 12 ∧ ∀ y ∈ W, y ≠ x → d y = 10) ∨
    (∃ x ∈ W, ∃ y ∈ W, x ≠ y ∧ d x = 11 ∧ d y = 11 ∧
      ∀ z ∈ W, z ≠ x → z ≠ y → d z = 10) := by
  let e (v : α) := d v - 10
  have hd (v : α) (hv : v ∈ W) : d v = 10 + e v := by
    have hvMin := hMin v hv
    dsimp [e]
    omega
  have heSum : (∑ v ∈ W, e v) = 2 := by
    have h := Finset.sum_congr (rfl : W = W) hd
    rw [h, Finset.sum_add_distrib, Finset.sum_const, hSize, smul_eq_mul] at hSum
    omega
  have hEach (v : α) (hv : v ∈ W) : e v ≤ 2 := by
    rw [← heSum]
    exact Finset.single_le_sum (fun i _ => Nat.zero_le (e i)) hv
  by_cases h : ∃ x ∈ W, e x = 2
  · obtain ⟨x, hxW, hx⟩ := h
    left
    refine ⟨x, hxW, by rw [hd x hxW, hx], ?_⟩
    intro y hyW hy
    have hxSum := Finset.sum_erase_add (s := W) e hxW
    rw [hx, heSum] at hxSum
    have hySum := Finset.single_le_sum (fun i _ => Nat.zero_le (e i))
      (Finset.mem_erase.mpr ⟨hy, hyW⟩)
    have hdy := hd y hyW
    omega
  · push Not at h
    let S := W.filter (fun v => e v = 1)
    have hs : ∀ v ∈ W, e v = if e v = 1 then 1 else 0 := by
      intro v hv
      split
      · assumption
      · have hle := hEach v hv
        have hne := h v hv
        omega
    have hS : S.card = 2 := by
      rw [show S.card = ∑ v ∈ W, (if e v = 1 then 1 else 0) by
        simp only [S, Finset.card_filter]]
      rwa [← Finset.sum_congr rfl hs]
    obtain ⟨x, y, hxy, hPair⟩ := Finset.card_eq_two.mp hS
    have hxS : x ∈ S := by simp [hPair]
    have hyS : y ∈ S := by simp [hPair]
    obtain ⟨hxW, hx⟩ := Finset.mem_filter.mp hxS
    obtain ⟨hyW, hy⟩ := Finset.mem_filter.mp hyS
    right
    refine ⟨x, hxW, y, hyW, hxy, by rw [hd x hxW, hx], by rw [hd y hyW, hy], ?_⟩
    intro z hz hzx hzy
    have hnot : z ∉ S := by simp [hPair, hzx, hzy]
    have hno : e z ≠ 1 := fun hOne => hnot (Finset.mem_filter.mpr ⟨hz, hOne⟩)
    rw [hd z hz, hs z hz, if_neg hno]

private def UpperBound (α : Type*) [DecidableEq α] (order maxEdges : ℕ) : Prop :=
  ∀ (W : Finset α) (F : Finset (Finset α)), W.card = order →
    (∀ e ∈ F, e ⊆ W ∧ e.card = 3) →
    (∀ K ∈ W.powersetCard 4, ¬ K.powersetCard 3 ⊆ F) → F.card ≤ maxEdges

private theorem codeg_comm (F : Finset (Finset α)) (x y : α) :
    codeg F x y = codeg F y x := by
  simp only [codeg, and_comm]

private theorem codeg_at_degree_ten (W : Finset α) (F : Finset (Finset α)) (x y : α)
    (hW : W.card = 7) (hF : ∀ e ∈ F, e ⊆ W ∧ e.card = 3)
    (hFree : ∀ K ∈ W.powersetCard 4, ¬ K.powersetCard 3 ⊆ F)
    (hCount : F.card = 24) (hFive : UpperBound α 5 7)
    (hx : x ∈ W) (hy : y ∈ W) (hne : x ≠ y) (hdy : deg F y = 10) :
    codeg F x y + 7 = deg F x := by
  have hSix := Finset.card_erase_of_mem hy
  rw [hW] at hSix
  have hFourteen := degree_add_delete F y
  rw [hdy, hCount] at hFourteen
  have hDeleted := regular_six (W.erase y) (deleteAt F y) (delete_subsets W F y hF)
    hSix (by omega) (by
      intro z hz
      apply hFive ((W.erase y).erase z) (deleteAt (deleteAt F y) z)
      · rw [Finset.card_erase_of_mem hz, hSix]
      · exact delete_subsets _ _ _ (delete_subsets W F y hF)
      · exact delete_free _ _ _ (delete_free W F y hFree))
    x (Finset.mem_erase.mpr ⟨hne, hx⟩)
  have hPair := degree_delete_add_codeg F y x
  rw [hDeleted, codeg_comm F y x, add_comm] at hPair
  exact hPair

private theorem one_bad_impossible (W : Finset α) (F : Finset (Finset α))
    (hW : W.card = 7) (hF : ∀ e ∈ F, e ⊆ W ∧ e.card = 3)
    (hFree : ∀ K ∈ W.powersetCard 4, ¬ K.powersetCard 3 ⊆ F)
    (hCount : F.card = 24) (hFive : UpperBound α 5 7)
    (x : α) (hx : x ∈ W) (hdx : deg F x = 12)
    (hGood : ∀ y ∈ W, y ≠ x → deg F y = 10) : False := by
  have hSum : (∑ y ∈ W.erase x, codeg F x y) = (W.erase x).card * 5 := by
    apply Finset.sum_const_nat
    intro y hy
    obtain ⟨hne, hyW⟩ := Finset.mem_erase.mp hy
    have hPair := codeg_at_degree_ten W F x y hW hF hFree hCount hFive
      hx hyW hne.symm (hGood y hyW hne)
    omega
  have hIncidence := sum_codeg W F x hF
  rw [hSum, Finset.card_erase_of_mem hx, hW, hdx] at hIncidence
  omega

private theorem upper_succ (W : Finset α) (F : Finset (Finset α))
    {n b : ℕ} (hW : W.card = n + 1)
    (hF : ∀ e ∈ F, e ⊆ W ∧ e.card = 3)
    (hFree : ∀ K ∈ W.powersetCard 4, ¬ K.powersetCard 3 ⊆ F)
    (hPrev : UpperBound α n b) :
    F.card * ((n + 1) - 3) ≤ (n + 1) * b := by
  rw [← hW]
  apply average_step W F b hF hFree
  intro T E hT hE hEFree
  exact hPrev T E (by omega) hE hEFree

def linkOn (W : Finset α) (F : Finset (Finset α)) (x : α) : Finset (Finset α) :=
  (W.powersetCard 2).filter (fun p => insert x p ∈ F)

theorem linkOn_card (W : Finset α) (F : Finset (Finset α)) (x : α)
    (hx : x ∉ W) (h3 : ∀ e ∈ F, e.card = 3) :
    (linkOn W F x).card = (F.filter (fun e => x ∈ e ∧ e ⊆ insert x W)).card := by
  have hsub (p : Finset α) (hp : p ∈ linkOn W F x) : p ⊆ W :=
    (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hp).1).1
  have hinj : Set.InjOn (fun p : Finset α => insert x p) ↑(linkOn W F x) := by
    intro p hp q hq hpq
    have h := congrArg (fun s : Finset α => s.erase x) hpq
    simpa only [Finset.erase_insert (fun hxp => hx (hsub p hp hxp)),
      Finset.erase_insert (fun hxq => hx (hsub q hq hxq))] using h
  rw [← Finset.card_image_of_injOn hinj]
  congr 1
  ext e
  constructor
  · rintro he
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp he
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hp).2, Finset.mem_insert_self _ _,
      Finset.insert_subset_insert x (hsub p hp)⟩
  · intro he
    obtain ⟨heF, hxe, heW⟩ := Finset.mem_filter.mp he
    have hcard : (e.erase x).card = 2 := by rw [Finset.card_erase_of_mem hxe, h3 e heF]
    have hsub : e.erase x ⊆ W := by
      intro y hy
      obtain ⟨hyx, hye⟩ := Finset.mem_erase.mp hy
      exact (Finset.mem_insert.mp (heW hye)).resolve_left hyx
    exact Finset.mem_image.mpr ⟨e.erase x,
      Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨hsub, hcard⟩,
        by simpa only [Finset.insert_erase hxe] using heF⟩, Finset.insert_erase hxe⟩

theorem edge_missing_link (W : Finset α) (F : Finset (Finset α)) (x : α) (e : Finset α)
    (hx : x ∉ W) (heW : e ⊆ W) (heF : e ∈ F) (h3 : e.card = 3)
    (hfree : ∀ K : Finset α, K ⊆ insert x W → K.card = 4 → ¬ K.powersetCard 3 ⊆ F) :
    ∃ p ∈ e.powersetCard 2, p ∉ linkOn W F x := by
  by_contra! hall
  have hxe : x ∉ e := fun he => hx (heW he)
  apply hfree (insert x e) (Finset.insert_subset_insert x heW)
    (by rw [Finset.card_insert_of_notMem hxe, h3])
  intro g hg
  obtain ⟨hgsub, hg3⟩ := Finset.mem_powersetCard.mp hg
  by_cases hxg : x ∈ g
  · have hsub : g.erase x ⊆ e := by
      intro y hy
      obtain ⟨hyx, hyg⟩ := Finset.mem_erase.mp hy
      exact (Finset.mem_insert.mp (hgsub hyg)).resolve_left hyx
    have hc : (g.erase x).card = 2 := by rw [Finset.card_erase_of_mem hxg, hg3]
    have hmem := hall (g.erase x) (Finset.mem_powersetCard.mpr ⟨hsub, hc⟩)
    have h := (Finset.mem_filter.mp hmem).2
    rwa [Finset.insert_erase hxg] at h
  · have hsub : g ⊆ e := by
      intro y hy
      exact (Finset.mem_insert.mp (hgsub hy)).resolve_left (fun eq => hxg (eq ▸ hy))
    have heq := Finset.eq_of_subset_of_card_le hsub (by rw [hg3, h3])
    exact heq.symm ▸ heF

theorem missing_link_bound (W : Finset α) (F G : Finset (Finset α)) (x : α)
    (hx : x ∉ W) (hG : ∀ e ∈ G, e ∈ F ∧ e ⊆ W ∧ e.card = 3)
    (hfree : ∀ K : Finset α, K ⊆ insert x W → K.card = 4 → ¬ K.powersetCard 3 ⊆ F)
    (hle : (W.powersetCard 2 \ linkOn W F x).card ≤ 1) :
    G.card ≤ W.card - 2 := by
  let S := W.powersetCard 2 \ linkOn W F x
  by_cases hS : S.Nonempty
  · obtain ⟨p, hp⟩ := hS
    have hp' := Finset.mem_sdiff.mp hp
    have ⟨hpW, hp2⟩ := Finset.mem_powersetCard.mp hp'.1
    have hs : S = {p} := (Finset.eq_of_subset_of_card_le
      (Finset.singleton_subset_iff.mpr hp) (by simpa using hle)).symm
    have hGsub : G ⊆ (W.powersetCard 3).filter (fun e => p ⊆ e) := by
      intro e he
      obtain ⟨heF, heW, he3⟩ := hG e he
      obtain ⟨q, hqe, hqL⟩ := edge_missing_link W F x e hx heW heF he3 hfree
      obtain ⟨hsub, hc⟩ := Finset.mem_powersetCard.mp hqe
      have hq : q ∈ S := Finset.mem_sdiff.mpr
        ⟨Finset.mem_powersetCard.mpr ⟨hsub.trans heW, hc⟩, hqL⟩
      have heq : q = p := Finset.mem_singleton.mp (hs ▸ hq)
      exact Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨heW, he3⟩, heq ▸ hsub⟩
    have hc := Finset.card_le_card hGsub
    rw [Finset.card_filter_powersetCard_subset _ _ _ hpW (by omega), hp2] at hc
    simpa using hc
  · have hGempty : G = ∅ := by
      by_contra hg
      obtain ⟨e, he⟩ := Finset.nonempty_iff_ne_empty.mpr hg
      obtain ⟨heF, heW, he3⟩ := hG e he
      obtain ⟨q, hqe, hqL⟩ := edge_missing_link W F x e hx heW heF he3 hfree
      obtain ⟨hsub, hc⟩ := Finset.mem_powersetCard.mp hqe
      exact hS ⟨q, Finset.mem_sdiff.mpr
        ⟨Finset.mem_powersetCard.mpr ⟨hsub.trans heW, hc⟩, hqL⟩⟩
    simp [hGempty]

theorem two_bad_contra (W : Finset α) (F : Finset (Finset α)) (x y : α)
    (hF : ∀ e ∈ F, e ⊆ W ∧ e.card = 3)
    (hfree : ∀ K ∈ W.powersetCard 4, ¬ K.powersetCard 3 ⊆ F)
    (hW : W.card = 7) (hF24 : F.card = 24)
    (hx : x ∈ W) (hy : y ∈ W) (hxy : x ≠ y)
    (hdx : deg F x = 11) (hdy : deg F y = 11)
    (hz : ∀ z ∈ W, z ≠ x → z ≠ y → codeg F x z = 4) : False := by
  let U := (W.erase x).erase y
  let G := deleteAt (deleteAt F x) y
  have hy' : y ∈ W.erase x := Finset.mem_erase.mpr ⟨hxy.symm, hy⟩
  have hU : U.card = 5 := by
    dsimp [U]
    rw [Finset.card_erase_of_mem hy', Finset.card_erase_of_mem hx, hW]
  have hxU : x ∉ U := fun h => Finset.notMem_erase x W (Finset.mem_of_mem_erase h)
  have hUW : U ⊆ W := (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
  have hval : (∑ z ∈ U, codeg F x z) = 20 := by
    have hs : ∀ z ∈ U, codeg F x z = 4 := by
      intro z hzU
      obtain ⟨hzy, hzX⟩ := Finset.mem_erase.mp hzU
      obtain ⟨hzx, hzW⟩ := Finset.mem_erase.mp hzX
      exact hz z hzW hzx hzy
    rw [Finset.sum_congr rfl hs]
    simp [hU]
  have hxy2 : codeg F x y = 2 := by
    have hsum := sum_codeg W F x hF
    have hsplit := Finset.add_sum_erase (W.erase x) (codeg F x) hy'
    change codeg F x y + (∑ z ∈ U, codeg F x z) = _ at hsplit
    omega
  have hyx2 : codeg F y x = 2 := by simpa [codeg, and_comm] using hxy2
  have hG4 : G.card = 4 := by
    have h₁ := degree_add_delete F x
    have h₂ := degree_add_delete (deleteAt F x) y
    have h₃ := degree_delete_add_codeg F x y
    change deg (deleteAt F x) y + G.card = _ at h₂
    omega
  have hL9 : (linkOn U F x).card = 9 := by
    rw [linkOn_card U F x hxU (fun e he => (hF e he).2)]
    have hfilter : F.filter (fun e => x ∈ e ∧ e ⊆ insert x U) =
        (deleteAt F y).filter (fun e => x ∈ e) := by
      ext e
      simp only [Finset.mem_filter, deleteAt]
      constructor
      · rintro ⟨he, hxe, hs⟩
        have hye : y ∉ e := by
          intro hye
          exact Finset.notMem_erase y (W.erase x)
            ((Finset.mem_insert.mp (hs hye)).resolve_left hxy.symm)
        exact ⟨⟨he, hye⟩, hxe⟩
      · rintro ⟨⟨he, hye⟩, hxe⟩
        refine ⟨he, hxe, ?_⟩
        intro z hze
        by_cases hzx : z = x
        · exact Finset.mem_insert.mpr (Or.inl hzx)
        · have hzy : z ≠ y := fun eq => hye (eq ▸ hze)
          exact Finset.mem_insert.mpr <| Or.inr <| Finset.mem_erase.mpr
            ⟨hzy, Finset.mem_erase.mpr ⟨hzx, (hF e he).1 hze⟩⟩
    rw [hfilter]
    change deg (deleteAt F y) x = 9
    have hd := degree_delete_add_codeg F y x
    omega
  have hLG : (U.powersetCard 2 \ linkOn U F x).card ≤ 1 := by
    have hs : linkOn U F x ⊆ U.powersetCard 2 := Finset.filter_subset _ _
    rw [Finset.card_sdiff_of_subset hs, Finset.card_powersetCard, hU, hL9]
    decide
  have hsub : ∀ e ∈ G, e ∈ F ∧ e ⊆ U ∧ e.card = 3 := by
    intro e he
    have hs := delete_subsets (W.erase x) (deleteAt F x) y (delete_subsets W F x hF) e he
    exact ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp he).1).1, hs⟩
  have hfree' : ∀ K : Finset α, K ⊆ insert x U → K.card = 4 → ¬ K.powersetCard 3 ⊆ F := by
    intro K hsub hK
    exact hfree K (Finset.mem_powersetCard.mpr
      ⟨hsub.trans (Finset.insert_subset_iff.mpr ⟨hx, hUW⟩), hK⟩)
  have hG3 := missing_link_bound U F G x hxU hsub hfree' hLG
  omega

private theorem bound_seven : UpperBound α 7 23 := by
  intro W F hW hF hFree
  have hAverage := upper_succ (n := 6) W F hW hF hFree bound_six
  by_contra! hBound
  have hCount : F.card = 24 := by omega
  have hMin : ∀ x ∈ W, 10 ≤ deg F x := by
    intro x hx
    have hDelete := bound_six (W.erase x) (deleteAt F x)
      (by rw [Finset.card_erase_of_mem hx, hW])
      (delete_subsets W F x hF) (delete_free W F x hFree)
    have hDegree := degree_add_delete F x
    omega
  have hSum := degree_sum W F hF
  have hSum72 : (∑ x ∈ W, deg F x) = 72 := by simpa [hCount] using hSum
  rcases two_degree_patterns W (deg F) hW hMin hSum72 with h | h
  · obtain ⟨x, hx, hd, hGood⟩ := h
    exact one_bad_impossible W F hW hF hFree hCount bound_five x hx hd hGood
  · obtain ⟨x, hx, y, hy, hne, hdx, hdy, hGood⟩ := h
    apply two_bad_contra W F x y hF hFree hW hCount hx hy hne hdx hdy
    intro z hz hzx hzy
    have hPair := codeg_at_degree_ten W F x z hW hF hFree hCount bound_five
      hx hz hzx.symm (hGood z hz hzx hzy)
    omega

private theorem bound_eight : UpperBound α 8 36 := by
  intro W F hW hF hFree
  have h := upper_succ (n := 7) W F hW hF hFree bound_seven
  omega

private theorem bound_nine : UpperBound α 9 54 := by
  intro W F hW hF hFree
  have h := upper_succ (n := 8) W F hW hF hFree bound_eight
  omega

end TuranNine

open TuranNine in
theorem OMA.solution : OMA.R_opg_turans_problem_for_hypergraphs_R1_H1_R1.H1 := by
  intro F hF hFree
  apply bound_nine Finset.univ F (by simp)
  · exact fun e he => ⟨Finset.subset_univ e, hF e he⟩
  · exact fun K hK => hFree K (Finset.mem_powersetCard.mp hK).2
