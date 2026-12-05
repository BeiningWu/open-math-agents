import OMAStatements.S_mo_375789
import Mathlib

-- Problem: https://mathoverflow.net/questions/375789
-- Credit: @yhay81
-- The original Lean proof by @yhay81 (#177972) uses a subgroup of S₄.
-- For this counterexample, take the reflection subgroup of the dihedral group of order 12.
-- The double cosets of r and r² have four elements each and are disjoint. Their product
-- consists of the double cosets of r and r³, of sizes four and two respectively.

open Pointwise DihedralGroup in
theorem OMA.solution : type_of% @OMA.S_mo_375789.main := by
  intro h
  let F : Finset (DihedralGroup 6) := {1, sr 0}
  let B : Subgroup (DihedralGroup 6) := {
    carrier := ↑F
    one_mem' := by decide
    mul_mem' := by
      have closed : ∀ a b : DihedralGroup 6, a ∈ F → b ∈ F → a * b ∈ F := by
        decide
      exact fun {a b} => closed a b
    inv_mem' := by
      have closed : ∀ a : DihedralGroup 6, a ∈ F → a⁻¹ ∈ F := by decide
      exact fun {a} => closed a }
  have hB : (B : Set (DihedralGroup 6)) = ↑F := rfl
  have card_coe (s : Finset (DihedralGroup 6)) :
      Nat.card ↥(s : Set (DihedralGroup 6)) = s.card :=
    (Nat.card_coe_set_eq _).trans (Set.ncard_coe_finset s)
  have key := h (DihedralGroup 6) B (r 1) (r 2)
  rw [← SetLike.coe_sort_coe] at key
  simp only [hB, ← Finset.coe_singleton, ← Finset.coe_mul, card_coe,
    Finset.disjoint_coe] at key
  exact (by decide : ¬ _) (key (by decide))
