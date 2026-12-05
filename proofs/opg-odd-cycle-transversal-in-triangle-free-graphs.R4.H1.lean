import OMAReductions.R_opg_odd_cycle_transversal_in_triangle_free_graphs_R4

-- Credit: @BeiningWu

open Finset SimpleGraph
open scoped BigOperators

private theorem exists_light_adjacent_pair (a : Fin 5 → ℝ) (ha : ∀ i, 0 ≤ a i) :
    ∃ i : Fin 5, a i * a (i + 1) ≤ ((∑ j, a j) / 5) ^ 2 := by
  have hs : ∃ i : Fin 5, a i + a (i + 1) ≤ 2 * (∑ j, a j) / 5 := by
    by_contra! h
    have hsum : (∑ _ : Fin 5, 2 * (∑ j, a j) / 5) <
        ∑ j, (a j + a (j + 1)) :=
      Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun i _ => h i)
    have hshift : (∑ j, a (j + 1)) = ∑ j, a j :=
      Equiv.sum_comp (Equiv.addRight (1 : Fin 5)) a
    rw [Finset.sum_add_distrib, hshift] at hsum
    norm_num at hsum
    linarith
  obtain ⟨i, hi⟩ := hs
  refine ⟨i, ?_⟩
  have hpair : 0 ≤ a i + a (i + 1) := add_nonneg (ha _) (ha _)
  have hsq := pow_le_pow_left₀ hpair hi 2
  nlinarith [sq_nonneg (a i - a (i + 1))]

private theorem core_exceptional_budget (n t : ℝ) (ht : 0 ≤ t)
    (htn : 29 * t ≤ 8 * n) :
    ((n - t) / 5) ^ 2 + t ^ 2 / 4 ≤ n ^ 2 / 25 := by
  have hprod := mul_nonneg ht (sub_nonneg.mpr htn)
  nlinarith

private theorem exceptionEdges_le {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.CliqueFree 3) (T : Finset V) :
    ((G.edgeFinset.filter fun e => e.toFinset ⊆ T).card : ℝ) ≤ (T.card : ℝ) ^ 2 / 4 := by
  let G' := G.induce (↑T : Set V)
  have hInd : G'.CliqueFree 3 :=
    (SimpleGraph.cliqueFree_induce_iff (G := G) (↑T : Set V) 3).2 hG.cliqueFreeOn
  have h := hInd.card_edgeFinset_le (r := 2)
  dsimp only at h
  have hT : (↑T : Set V).toFinset = T := by ext v; simp
  rw [← Set.toFinset_card (↑T : Set V), hT] at h
  simp only [Nat.reduceSub, Nat.reduceMul, mul_one,
    Nat.choose_eq_zero_of_lt (Nat.mod_lt _ (by decide : 0 < 2)), add_zero] at h
  have hNat : 4 * G'.edgeFinset.card ≤ T.card ^ 2 := by omega
  have hReal : (4 : ℝ) * (G'.edgeFinset.card : ℝ) ≤ (T.card : ℝ) ^ 2 := by
    exact_mod_cast hNat
  rw [G.card_filter_edgeFinset_toFinset_subset T]
  change (G'.edgeFinset.card : ℝ) ≤ (T.card : ℝ) ^ 2 / 4
  linarith

private def coreColor (cut i : Fin 5) : Bool :=
  (i - (cut + 1)).val % 2 == 0

private theorem coreColor_diff :
    ∀ cut i j : Fin 5, (j = i + 1 ∨ i = j + 1) →
      ¬ (i = cut ∧ j = cut + 1) → ¬ (j = cut ∧ i = cut + 1) →
      coreColor cut i ≠ coreColor cut j := by
  decide +kernel

theorem OMA.solution : OMA.R_opg_odd_cycle_transversal_in_triangle_free_graphs_R4.H1 := by
  classical
  intro V _ G hG hCore
  obtain ⟨label, attachment, hAdjacent, hAttachment, hSmall⟩ := hCore
  let part (i : Fin 5) := Finset.univ.filter (fun v : V => label v = some i)
  let exceptional := Finset.univ.filter (fun v : V => label v = none)
  have hPartition : exceptional.card + (∑ i, (part i).card) = Fintype.card V := by
    have h := Finset.card_eq_sum_card_fiberwise (f := label)
      (s := (Finset.univ : Finset V)) (t := (Finset.univ : Finset (Option (Fin 5))))
      (by simp)
    simpa [Fintype.sum_option, exceptional, part] using h.symm
  have hExceptional : Nat.card {v // label v = none} = exceptional.card := by
    rw [Nat.card_eq_fintype_card, ← Fintype.card_coe exceptional]
    exact Fintype.card_congr (Equiv.subtypeEquivRight fun v => by simp [exceptional])
  have hCoreSize :
      (∑ i, ((part i).card : ℝ)) = (Fintype.card V : ℝ) - (exceptional.card : ℝ) := by
    have h := congrArg (fun k : ℕ => (k : ℝ)) hPartition
    push_cast at h
    linarith
  have hExceptionalSize : (29 : ℝ) * exceptional.card ≤ 8 * Fintype.card V := by
    rw [hExceptional] at hSmall
    exact_mod_cast hSmall
  obtain ⟨cut, hCut⟩ := exists_light_adjacent_pair (fun i => ((part i).card : ℝ))
    (fun _ => Nat.cast_nonneg _)
  rw [hCoreSize] at hCut
  -- Delete the pairs between the chosen parts, and all edges within the exceptional set.
  let pairs := ((part cut) ×ˢ (part (cut + 1))).image (fun p => s(p.1, p.2))
  let exceptionalEdges := G.edgeFinset.filter (fun e => e.toFinset ⊆ exceptional)
  let S := pairs ∪ exceptionalEdges
  have hPairCount : pairs.card ≤ (part cut).card * (part (cut + 1)).card := by
    exact Finset.card_image_le.trans_eq (Finset.card_product _ _)
  have hCard :
      (S.card : ℝ) ≤ ((part cut).card : ℝ) * ((part (cut + 1)).card : ℝ) +
        (exceptionalEdges.card : ℝ) := by
    exact_mod_cast (Finset.card_union_le pairs exceptionalEdges).trans
      (Nat.add_le_add_right hPairCount _)
  have hBudget : (S.card : ℝ) ≤ (Fintype.card V : ℝ) ^ 2 / 25 := by
    calc
      _ ≤ _ := hCard
      _ ≤ (((Fintype.card V : ℝ) - exceptional.card) / 5) ^ 2 +
          (exceptional.card : ℝ) ^ 2 / 4 :=
        add_le_add hCut (exceptionEdges_le G hG exceptional)
      _ ≤ _ := core_exceptional_budget _ _ (Nat.cast_nonneg _) hExceptionalSize
  have hPair {u v : V} (hu : label u = some cut) (hv : label v = some (cut + 1)) :
      s(u, v) ∈ S := by
    apply Finset.mem_union.mpr
    left
    apply Finset.mem_image.mpr
    exact ⟨(u, v), Finset.mem_product.mpr ⟨by simp [part, hu], by simp [part, hv]⟩, rfl⟩
  -- Alternate colors on the path in the core and oppose the designated attachment.
  let color (v : V) : Bool := (label v).elim (!coreColor cut (attachment v)) (coreColor cut)
  have hProper {u v : V} (h : (G.deleteEdges (S : Set (Sym2 V))).Adj u v) :
      color u ≠ color v := by
    obtain ⟨hEdge, hKeep⟩ := SimpleGraph.deleteEdges_adj.mp h
    change s(u, v) ∉ S at hKeep
    cases hu : label u with
    | none =>
      cases hv : label v with
      | none =>
        exfalso
        apply hKeep
        refine Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨?_, ?_⟩))
        · exact G.mem_edgeFinset.mpr hEdge
        · simp [Sym2.toFinset_mk_eq, Finset.insert_subset_iff, Finset.singleton_subset_iff,
            exceptional, hu, hv]
      | some j =>
        have hj := hAttachment u v j hu hv hEdge
        simp [color, hu, hv, hj]
    | some i =>
      cases hv : label v with
      | none =>
        have hi := hAttachment v u i hv hu hEdge.symm
        simp [color, hu, hv, hi]
      | some j =>
        have hCycle : j = i + 1 ∨ i = j + 1 := hAdjacent u v i j hu hv hEdge
        have hForward : ¬ (i = cut ∧ j = cut + 1) := by
          rintro ⟨rfl, rfl⟩
          exact hKeep (hPair hu hv)
        have hBackward : ¬ (j = cut ∧ i = cut + 1) := by
          rintro ⟨rfl, rfl⟩
          apply hKeep
          rw [Sym2.eq_swap]
          exact hPair hv hu
        simpa [color, hu, hv] using coreColor_diff cut i j hCycle hForward hBackward
  let C : (G.deleteEdges (S : Set (Sym2 V))).Coloring Bool := .mk color hProper
  exact ⟨S, hBudget, fun _ walk _ => (C.even_length_iff_congr walk).mpr Iff.rfl⟩
