import OMAReductions.R_oeis_a346298_R1

/-! The zeroth row at step `j` separates `a j` from the earlier entries. -/

-- Step oeis-a346298.R1.H1: hypothesis H1 of reduction oeis-a346298.R1
-- Credit: @BeiningWu
-- H1 := ∀ a : ℕ → ℕ, IsA346298 a → Function.Injective a
-- uses note #1362133

open OMA.S_oeis_a346298 in
theorem OMA.solution : OMA.R_oeis_a346298_R1.H1 := by
  intro a ha
  apply Function.Injective.of_lt_imp_ne
  intro i j hij
  have hrow := (ha j).1.2 0 i j hij (by simp)
  simpa [xorRow, Function.update_of_ne hij.ne] using hrow

