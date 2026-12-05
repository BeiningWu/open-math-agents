import OMAReductions.R_oeis_a305237_R1

namespace NagellFixedBase

private abbrev Q := Zsqrtd (-2)

private def alpha : Q := ⟨1, 1⟩
private def beta : Q := ⟨1, -1⟩

private theorem norm_formula (z : Q) : z.norm = z.re ^ 2 + 2 * z.im ^ 2 := by
  rw [Zsqrtd.norm]
  ring

private theorem norm_alpha : alpha.norm = 3 := by decide
private theorem norm_beta : beta.norm = 3 := by decide
private theorem alpha_beta : alpha * beta = (3 : Q) := by decide

private theorem residue_rule : ∀ a b : ZMod 3, a ^ 2 + 2 * b ^ 2 = 0 → a = b ∨ a = -b := by
  decide

private theorem factor_three {z : Q} (h : (3 : ℤ) ∣ z.norm) :
    ∃ w : Q, z = alpha * w ∨ z = beta * w := by
  have hc := (ZMod.intCast_zmod_eq_zero_iff_dvd z.norm 3).mpr h
  rw [norm_formula] at hc
  push_cast at hc
  rcases residue_rule (z.re : ZMod 3) (z.im : ZMod 3) hc with hs | hs
  · have hd : (3 : ℤ) ∣ z.im - z.re := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (by
      push_cast
      rw [hs]
      ring)
    have he : (3 : ℤ) ∣ z.re + 2 * z.im := by omega
    have ha := Int.ediv_mul_cancel he
    have hb := Int.ediv_mul_cancel hd
    refine ⟨⟨(z.re + 2 * z.im) / 3, (z.im - z.re) / 3⟩, Or.inl ?_⟩
    ext <;> simp only [alpha, Zsqrtd.re_mul, Zsqrtd.im_mul] <;> omega
  · have hd : (3 : ℤ) ∣ z.re + z.im := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (by
      push_cast
      rw [hs]
      ring)
    have he : (3 : ℤ) ∣ z.re - 2 * z.im := by omega
    have ha := Int.ediv_mul_cancel he
    have hb := Int.ediv_mul_cancel hd
    refine ⟨⟨(z.re - 2 * z.im) / 3, (z.re + z.im) / 3⟩, Or.inr ?_⟩
    ext <;> simp only [beta, Zsqrtd.re_mul, Zsqrtd.im_mul] <;> omega

private theorem factor_all (j : ℕ) (z : Q) (h : z.norm = (3 : ℤ) ^ j) :
    ∃ r s : ℕ, r + s = j ∧ (z = alpha ^ r * beta ^ s ∨ z = -(alpha ^ r * beta ^ s)) := by
  induction j generalizing z with
  | zero =>
      rw [norm_formula, pow_zero] at h
      have him : z.im = 0 := by
        by_contra hn
        have hpos : 0 < z.im ^ 2 := sq_pos_of_ne_zero hn
        have hle : 1 ≤ z.im ^ 2 := by omega
        nlinarith [sq_nonneg z.re]
      have hzero : (z.re - 1) * (z.re + 1) = 0 := by rw [him] at h; nlinarith
      refine ⟨0, 0, rfl, ?_⟩
      simp only [pow_zero, mul_one]
      rcases mul_eq_zero.mp hzero with h1 | h1
      · left
        ext <;> simp only [Zsqrtd.re_one, Zsqrtd.im_one] <;> omega
      · right
        ext <;> simp only [Zsqrtd.re_neg, Zsqrtd.im_neg, Zsqrtd.re_one, Zsqrtd.im_one] <;> omega
  | succ j ih =>
      have hd : (3 : ℤ) ∣ z.norm := ⟨3 ^ j, by rw [h, pow_succ, mul_comm]⟩
      obtain ⟨w, hf | hf⟩ := factor_three hd
      · have hw : w.norm = (3 : ℤ) ^ j := by
          rw [hf, Zsqrtd.norm_mul, norm_alpha, pow_succ] at h
          linarith
        obtain ⟨r, s, hrs, hs | hs⟩ := ih w hw
        · exact ⟨r + 1, s, by omega, Or.inl (by rw [hf, hs, pow_succ]; ring)⟩
        · exact ⟨r + 1, s, by omega, Or.inr (by rw [hf, hs, pow_succ]; ring)⟩
      · have hw : w.norm = (3 : ℤ) ^ j := by
          rw [hf, Zsqrtd.norm_mul, norm_beta, pow_succ] at h
          linarith
        obtain ⟨r, s, hrs, hs | hs⟩ := ih w hw
        · exact ⟨r, s + 1, by omega, Or.inl (by rw [hf, hs, pow_succ]; ring)⟩
        · exact ⟨r, s + 1, by omega, Or.inr (by rw [hf, hs, pow_succ]; ring)⟩

private theorem re_scalar (n : ℤ) (z : Q) : ((n : Q) * z).re = n * z.re := by
  simp [Zsqrtd.re_mul]

private theorem im_scalar (n : ℤ) (z : Q) : ((n : Q) * z).im = n * z.im := by
  simp [Zsqrtd.im_mul]

private theorem beta_im (j : ℕ) : (beta ^ j).im = -(alpha ^ j).im := by
  have h : (beta ^ j).re = (alpha ^ j).re ∧ (beta ^ j).im = -(alpha ^ j).im := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ, pow_succ]
      have hra : alpha.re = 1 := rfl
      have hia : alpha.im = 1 := rfl
      have hrb : beta.re = 1 := rfl
      have hib : beta.im = -1 := rfl
      constructor <;>
        simp only [Zsqrtd.re_mul, Zsqrtd.im_mul, ih.1, ih.2, hra, hia, hrb, hib] <;> ring
  exact h.2

private theorem primitive_im (z : Q) (hz : z.im = 1) (j : ℕ) (hn : z.norm = (3 : ℤ) ^ j) :
    (alpha ^ j).im = 1 ∨ (alpha ^ j).im = -1 := by
  obtain ⟨r, s, hrs, hs⟩ := factor_all j z hn
  rcases r with _ | r
  · have hs' : s = j := by omega
    subst s
    rcases hs with hs | hs
    · have hi := congrArg Zsqrtd.im hs
      simp only [hz, pow_zero, one_mul, beta_im] at hi
      right
      omega
    · have hi := congrArg Zsqrtd.im hs
      simp only [hz, pow_zero, one_mul, Zsqrtd.im_neg, beta_im] at hi
      left
      omega
  · rcases s with _ | s
    · have hr' : r + 1 = j := by omega
      subst j
      rcases hs with hs | hs
      · have hi := congrArg Zsqrtd.im hs
        exact Or.inl (by simpa [hz] using hi.symm)
      · have hi := congrArg Zsqrtd.im hs
        simp only [hz, pow_zero, mul_one, Zsqrtd.im_neg] at hi
        right
        simpa only [Nat.add_zero] using (show (alpha ^ (r + 1)).im = -1 by omega)
    · have heq : alpha ^ (r + 1) * beta ^ (s + 1) = ((3 : ℤ) : Q) * (alpha ^ r * beta ^ s) := by
        rw [show ((3 : ℤ) : Q) = 3 from rfl, ← alpha_beta, pow_succ, pow_succ]
        ring
      rcases hs with hs | hs
      · have hi := congrArg Zsqrtd.im hs
        rw [hz, heq, im_scalar] at hi
        omega
      · have hi := congrArg Zsqrtd.im hs
        rw [hz, heq, Zsqrtd.im_neg, im_scalar] at hi
        omega

private def step8 : Q := alpha ^ 8
private def coeff8 : Q := ⟨2, 7⟩

private theorem step8_eq : step8 = 1 + ((8 : ℤ) : Q) * coeff8 := by decide

/-- The quotient by 8 has even real part and tracks the parity of the exponent in its imaginary part. -/
private theorem step8_mod (k : ℕ) : ∃ w : Q, step8 ^ k = 1 + ((8 : ℤ) : Q) * w ∧
    w.re % 2 = 0 ∧ w.im % 2 = (k : ℤ) % 2 := by
  induction k with
  | zero => exact ⟨0, by simp, by simp, by simp⟩
  | succ k ih =>
    obtain ⟨w, hp, hr, hm⟩ := ih
    let next := w + coeff8 + ((8 : ℤ) : Q) * (w * coeff8)
    have hp' : step8 ^ (k + 1) = 1 + ((8 : ℤ) : Q) * next := by
      calc
        step8 ^ (k + 1) = (1 + ((8 : ℤ) : Q) * w) * (1 + ((8 : ℤ) : Q) * coeff8) := by
          rw [pow_succ, hp, step8_eq]
        _ = 1 + ((8 : ℤ) : Q) * next := by dsimp [next]; ring
    refine ⟨next, hp', ?_, ?_⟩
    · simp only [next, Zsqrtd.re_add, re_scalar, coeff8]
      change (w.re + 2 + 8 * (w * coeff8).re) % 2 = 0
      omega
    · simp only [next, Zsqrtd.im_add, im_scalar, Nat.cast_succ, coeff8]
      change (w.im + 7 + 8 * (w * coeff8).im) % 2 = ((k : ℤ) + 1) % 2
      omega

/-- A nonzero exponent has a scaling with even real quotient and odd imaginary quotient. -/
private theorem step8_lift (k : ℕ) (hk : 0 < k) :
    ∃ q : ℤ, 0 < q ∧ 4 ∣ q ∧ ∃ w : Q, step8 ^ k = 1 + ((2 * q : ℤ) : Q) * w ∧
      w.re % 2 = 0 ∧ w.im % 2 = 1 := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    rcases Nat.even_or_odd' k with ⟨m, rfl | rfl⟩
    · obtain ⟨q, hq, hd, w, hw, hr, hm⟩ := ih m (by omega) (by omega)
      let next := w + (q : Q) * (w * w)
      refine ⟨2 * q, by omega, by omega, next, ?_, ?_, ?_⟩
      · rw [two_mul m, pow_add, hw]
        simp only [next, Int.cast_mul, Int.cast_ofNat]
        ring
      · have hterm : (q * (w * w).re) % 2 = 0 := by
          obtain ⟨p, rfl⟩ := hd
          rw [mul_assoc]
          omega
        simp only [next, Zsqrtd.re_add, re_scalar]
        omega
      · have hterm : (q * (w * w).im) % 2 = 0 := by
          obtain ⟨p, rfl⟩ := hd
          rw [mul_assoc]
          omega
        simp only [next, Zsqrtd.im_add, im_scalar]
        omega
    · obtain ⟨w, hw, hr, hm⟩ := step8_mod (2 * m + 1)
      refine ⟨4, by decide, by decide, w, hw, hr, ?_⟩
      push_cast at hm
      omega

private theorem alpha_low : ∀ r : Fin 8,
    (alpha ^ r.val).im % 8 = 1 ∨ (alpha ^ r.val).im % 8 = 7 → r.val = 1 ∨ r.val = 3 := by
  decide

private theorem low_im {r : ℕ} (hr : r = 1 ∨ r = 3) : (alpha ^ r).im = 1 := by
  rcases hr with rfl | rfl <;> decide

private theorem low_im_odd {r : ℕ} (hr : r = 1 ∨ r = 3) (w : Q)
    (hwre : w.re % 2 = 0) (hwim : w.im % 2 = 1) : ((alpha ^ r) * w).im % 2 = 1 := by
  rw [Zsqrtd.im_mul, low_im hr]
  rcases hr with rfl | rfl
  · rw [show (alpha ^ (1 : ℕ)).re = 1 by decide]
    omega
  · rw [show (alpha ^ (3 : ℕ)).re = -5 by decide]
    omega

private theorem alpha_im_small (j : ℕ) (hj : (alpha ^ j).im = 1 ∨ (alpha ^ j).im = -1) : j ≤ 3 := by
  let r := j % 8
  let k := j / 8
  have hr : r < 8 := Nat.mod_lt _ (by decide)
  have hdecomp : j = r + 8 * k := by dsimp [r, k]; omega
  have hpow : alpha ^ j = alpha ^ r * step8 ^ k := by
    calc
      alpha ^ j = alpha ^ (r + 8 * k) := congrArg (fun n => alpha ^ n) hdecomp
      _ = alpha ^ r * step8 ^ k := by rw [pow_add, pow_mul]; rfl
  obtain ⟨u, hu, _, _⟩ := step8_mod k
  have htrans : (alpha ^ j).im = (alpha ^ r).im + 8 * (alpha ^ r * u).im := by
    have hrewrite : alpha ^ j = alpha ^ r + ((8 : ℤ) : Q) * (alpha ^ r * u) := by
      rw [hpow, hu]
      ring
    rw [hrewrite, Zsqrtd.im_add, im_scalar]
  have hres : (alpha ^ r).im % 8 = 1 ∨ (alpha ^ r).im % 8 = 7 := by
    rcases hj with h | h <;> omega
  have hsmall := alpha_low ⟨r, hr⟩ hres
  change r = 1 ∨ r = 3 at hsmall
  have him0 := low_im hsmall
  have hj1 : (alpha ^ j).im = 1 := by
    rcases hj with h | h <;> omega
  by_cases hk : k = 0
  · omega
  · obtain ⟨q, hq, _, w, hw, hwr, hwi⟩ := step8_lift k (by omega)
    have hnew : (alpha ^ j).im = (alpha ^ r).im + (2 * q) * (alpha ^ r * w).im := by
      have hrewrite : alpha ^ j = alpha ^ r + ((2 * q : ℤ) : Q) * (alpha ^ r * w) := by
        rw [hpow, hw]
        ring
      rw [hrewrite, Zsqrtd.im_add, im_scalar]
    have hprod : (2 * q) * (alpha ^ r * w).im = 0 := by omega
    have hwodd := low_im_odd hsmall w hwr hwi
    rcases mul_eq_zero.mp hprod with hz | hz <;> omega

theorem fixed_base (x j : ℕ) (h : x ^ 2 + 2 = 3 ^ j) : j ≤ 3 := by
  let z : Q := ⟨x, 1⟩
  have hn : z.norm = (3 : ℤ) ^ j := by
    rw [norm_formula]
    change (x : ℤ) ^ 2 + 2 * 1 ^ 2 = (3 : ℤ) ^ j
    norm_num
    exact_mod_cast h
  exact alpha_im_small j (primitive_im z rfl j hn)

end NagellFixedBase

/-- The registered fixed-base case of Nagell’s equation. -/
theorem OMA.solution : OMA.R_oeis_a305237_R1.H4 := by
  exact NagellFixedBase.fixed_base
