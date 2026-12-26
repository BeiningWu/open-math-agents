import OMAReductions.R_Arxiv_2501_03234_conjecture_1_1_R3_H1_R1

-- Step Arxiv.2501.03234.conjecture_1_1.R3.H1.R1.H1: hypothesis H1 of reduction Arxiv.2501.03234.conjecture_1_1.R3.H1.R1
-- Credit: @BeiningWu
-- SPDX-License-Identifier: Apache-2.0

/-
# Product residues for odd primes below 250000

Replace the two even inputs by their odd complements, and square the
indicator of odd residues in multiplicative coordinates. Halving a product
modulo p adds p first exactly for odd products. Thus the matrix sum reduces
to a weighted sum of cyclic convolution coefficients. Each bit of its weight
is checked in parallel across the orbit. The mask computations are used as
lower bounds. Each record contains p in the low 18 bits and a candidate
generator above them. The proof checks the orbit and certifies that every
skipped integer in the range has a proper factor.
-/

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7581b2ff48bf6f67f17de1e19b78d19b1d3c4e68/proofs/Arxiv.2501.03234.conjecture_1_1.R1.H1.lean (via LTS Wiki)
-- Adapted from @KoaOkano. Orbit and carry-free cyclic square verification.
-- The original credits @MattGaiser (#18042, commit 3127026a),
-- @steveDOTdigital (#7053), @ahmeterdempmk (#12097) and @Ehdunhackme.

open Finset
namespace ThetaFiniteRange.Packed

def repunit (B : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => 1 + B * repunit B n

def constPack (B n c : ℕ) : ℕ := c * repunit B n

def digit (L X i : ℕ) : ℕ := X / (2 ^ L) ^ i % 2 ^ L

lemma constPack_succ (B n c : ℕ) :
    constPack B (n + 1) c = c + B * constPack B n c := by
  simp only [constPack, repunit]
  ring

lemma repunit_identity (B n : ℕ) (hB : 1 < B) :
    (B - 1) * repunit B n + 1 = B ^ n := by
  have hsub : B - 1 + 1 = B := by omega
  induction n with
  | zero => simp [repunit]
  | succ n ih =>
    rw [repunit, pow_succ]
    nlinarith

lemma repunit_eq_div (B n : ℕ) (hB : 1 < B) :
    repunit B n = (B ^ n - 1) / (B - 1) := by
  rw [← repunit_identity B n hB, Nat.add_sub_cancel]
  rw [Nat.mul_div_cancel_left _ (by omega : 0 < B - 1)]

lemma constPack_mod (B n c : ℕ) (_hB : 0 < B) (hc : c < B) :
    constPack B (n + 1) c % B = c := by
  rw [constPack_succ, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hc]

lemma constPack_div (B n c : ℕ) (hB : 0 < B) (hc : c < B) :
    constPack B (n + 1) c / B = constPack B n c := by
  rw [constPack_succ, Nat.add_mul_div_left _ _ hB, Nat.div_eq_of_lt hc, zero_add]

lemma digit_zero (L X : ℕ) : digit L X 0 = X % 2 ^ L := by simp [digit]

lemma digit_succ (L X i : ℕ) :
    digit L X (i + 1) = digit L (X / 2 ^ L) i := by
  simp only [digit, pow_succ', Nat.div_div_eq_div_mul]

lemma digit_constPack (L n c i : ℕ) (hc : c < 2 ^ L) (hi : i < n) :
    digit L (constPack (2 ^ L) n c) i = c := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero => rw [digit_zero, constPack_mod _ _ _ (by positivity) hc]
    | succ i =>
      rw [digit_succ, constPack_div _ _ _ (by positivity) hc]
      exact ih i (by omega)

lemma digit_and (L X Y i : ℕ) :
    digit L (X &&& Y) i = digit L X i &&& digit L Y i := by
  simp only [digit, ← pow_mul, Nat.and_div_two_pow, Nat.and_mod_two_pow]

lemma clean_digit_le (L n c X i : ℕ) (hc : c < 2 ^ L) (hi : i < n)
    (h : X &&& constPack (2 ^ L) n c = X) : digit L X i ≤ c := by
  have hd := congrArg (fun z => digit L z i) h
  rw [digit_and, digit_constPack L n c i hc hi] at hd
  calc
    _ = digit L X i &&& c := hd.symm
    _ ≤ c := Nat.and_le_right

lemma constPack_lt (B n c : ℕ) (_hB : 0 < B) (hc : c < B) :
    constPack B n c < B ^ n := by
  induction n with
  | zero => simp [constPack, repunit]
  | succ n ih =>
    rw [constPack_succ, pow_succ']
    have hm := Nat.mul_le_mul_left B (Nat.succ_le_of_lt ih)
    nlinarith

lemma clean_lt (L n c X : ℕ) (hc : c < 2 ^ L)
    (h : X &&& constPack (2 ^ L) n c = X) : X < (2 ^ L) ^ n := by
  calc
    _ = X &&& constPack (2 ^ L) n c := h.symm
    _ ≤ constPack (2 ^ L) n c := Nat.and_le_right
    _ < _ := constPack_lt _ _ _ (by positivity) hc



lemma mod_add_noCarry (L X Y : ℕ) (h : X % 2 ^ L + Y % 2 ^ L < 2 ^ L) :
    (X + Y) % 2 ^ L = X % 2 ^ L + Y % 2 ^ L := by
  rw [Nat.add_mod, Nat.mod_eq_of_lt h]

lemma div_add_noCarry (L X Y : ℕ) (h : X % 2 ^ L + Y % 2 ^ L < 2 ^ L) :
    (X + Y) / 2 ^ L = X / 2 ^ L + Y / 2 ^ L := by
  rw [Nat.add_div (by positivity : 0 < 2 ^ L), if_neg (Nat.not_le.mpr h), add_zero]

lemma digit_add (L X Y i : ℕ)
    (h : ∀ j ≤ i, digit L X j + digit L Y j < 2 ^ L) :
    digit L (X + Y) i = digit L X i + digit L Y i := by
  induction i generalizing X Y with
  | zero =>
    simpa only [digit_zero] using mod_add_noCarry L X Y (by simpa only [digit_zero] using h 0 (by omega))
  | succ i ih =>
    have h0 : X % 2 ^ L + Y % 2 ^ L < 2 ^ L := by
      simpa only [digit_zero] using h 0 (by omega)
    calc
      _ = digit L ((X + Y) / 2 ^ L) i := digit_succ L (X + Y) i
      _ = digit L (X / 2 ^ L + Y / 2 ^ L) i := by rw [div_add_noCarry L X Y h0]
      _ = digit L (X / 2 ^ L) i + digit L (Y / 2 ^ L) i := ih _ _ (by
        intro j hj
        simpa only [← digit_succ] using h (j + 1) (by omega))
      _ = _ := by rw [← digit_succ, ← digit_succ]

lemma scalar_decomposition (L X k : ℕ) :
    k * X = k * (X % 2 ^ L) + 2 ^ L * (k * (X / 2 ^ L)) := by
  calc
    _ = k * (X % 2 ^ L + 2 ^ L * (X / 2 ^ L)) := by rw [Nat.mod_add_div]
    _ = _ := by ring

lemma mod_mul_noCarry (L X k : ℕ) (h : k * (X % 2 ^ L) < 2 ^ L) :
    (k * X) % 2 ^ L = k * (X % 2 ^ L) := by
  rw [scalar_decomposition L X k, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h]

lemma div_mul_noCarry (L X k : ℕ) (h : k * (X % 2 ^ L) < 2 ^ L) :
    (k * X) / 2 ^ L = k * (X / 2 ^ L) := by
  rw [scalar_decomposition L X k, Nat.add_mul_div_left _ _ (by positivity),
    Nat.div_eq_of_lt h, zero_add]

lemma digit_mul (L X k i : ℕ) (h : ∀ j ≤ i, k * digit L X j < 2 ^ L) :
    digit L (k * X) i = k * digit L X i := by
  induction i generalizing X with
  | zero =>
    simpa only [digit_zero] using mod_mul_noCarry L X k (by simpa only [digit_zero] using h 0 (by omega))
  | succ i ih =>
    have h0 : k * (X % 2 ^ L) < 2 ^ L := by simpa only [digit_zero] using h 0 (by omega)
    calc
      _ = digit L ((k * X) / 2 ^ L) i := digit_succ L (k * X) i
      _ = digit L (k * (X / 2 ^ L)) i := by rw [div_mul_noCarry L X k h0]
      _ = k * digit L (X / 2 ^ L) i := ih _ (by
        intro j hj
        simpa only [← digit_succ] using h (j + 1) (by omega))
      _ = _ := by rw [← digit_succ]

lemma clean_complement_digit_le (L n c t X Y i : ℕ) (hc : c < 2 ^ L)
    (hcc : 2 * c < 2 ^ L) (ht : t < 2 ^ L) (hi : i < n)
    (hX : X &&& constPack (2 ^ L) n c = X)
    (hY : Y &&& constPack (2 ^ L) n c = Y)
    (hs : X + Y = constPack (2 ^ L) n t) : digit L X i ≤ t := by
  have hadd : ∀ j ≤ i, digit L X j + digit L Y j < 2 ^ L := by
    intro j hj
    have hx := clean_digit_le L n c X j hc (by omega) hX
    have hy := clean_digit_le L n c Y j hc (by omega) hY
    omega
  have hd := congrArg (fun z => digit L z i) hs
  rw [digit_add L X Y i hadd, digit_constPack L n t i ht hi] at hd
  omega



def pack (L n : ℕ) (f : ℕ → ℕ) : ℕ := ∑ i ∈ range n, f i * (2 ^ L) ^ i

lemma pack_zero (L : ℕ) (f : ℕ → ℕ) : pack L 0 f = 0 := by simp [pack]

lemma pack_succ (L n : ℕ) (f : ℕ → ℕ) :
    pack L (n + 1) f = pack L n f + f n * (2 ^ L) ^ n := by
  exact sum_range_succ _ _

lemma pack_low (L n : ℕ) (f : ℕ → ℕ) :
    pack L (n + 1) f = f 0 + 2 ^ L * pack L n (fun j => f (j + 1)) := by
  unfold pack
  rw [sum_range_succ']
  have he : (∑ i ∈ range n, f (i + 1) * (2 ^ L) ^ (i + 1)) =
      ∑ i ∈ range n, 2 ^ L * (f (i + 1) * (2 ^ L) ^ i) := by
    apply sum_congr rfl
    intro i _
    rw [pow_succ]
    ring
  rw [he, ← mul_sum]
  simp
  omega

lemma pack_lt (L n : ℕ) (f : ℕ → ℕ) (hf : ∀ i < n, f i < 2 ^ L) :
    pack L n f < (2 ^ L) ^ n := by
  induction n with
  | zero => simp [pack_zero]
  | succ n ih =>
    have hprev := ih (fun i hi => hf i (by omega))
    have hlast := hf n (by omega)
    have hm := Nat.mul_le_mul_right ((2 ^ L) ^ n) (Nat.succ_le_of_lt hlast)
    rw [pack_succ, pow_succ']
    nlinarith

lemma pack_div (L n : ℕ) (f : ℕ → ℕ) (hf : f 0 < 2 ^ L) :
    pack L (n + 1) f / 2 ^ L = pack L n (fun j => f (j + 1)) := by
  rw [pack_low, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hf, zero_add]

lemma digit_pack (L n : ℕ) (f : ℕ → ℕ) (hf : ∀ j < n, f j < 2 ^ L)
    (i : ℕ) (hi : i < n) : digit L (pack L n f) i = f i := by
  induction n generalizing f i with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero =>
      rw [digit_zero, pack_low, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt (hf 0 (by omega))]
    | succ i =>
      rw [digit_succ, pack_div L n f (hf 0 (by omega))]
      exact ih _ (fun j hj => hf (j + 1) (by omega)) i (by omega)

lemma pack_digits (L n X : ℕ) (hX : X < (2 ^ L) ^ n) :
    pack L n (fun i => digit L X i) = X := by
  induction n generalizing X with
  | zero =>
    have hz : X = 0 := by simpa using hX
    subst X
    simp [pack_zero]
  | succ n ih =>
    have ht : X / 2 ^ L < (2 ^ L) ^ n := by
      rw [Nat.div_lt_iff_lt_mul (by positivity)]
      simpa only [pow_succ] using hX
    have he : pack L n (fun i => digit L X (i + 1)) = X / 2 ^ L := by
      simpa only [digit_succ] using ih (X / 2 ^ L) ht
    rw [pack_low, digit_zero, he]
    exact Nat.mod_add_div X (2 ^ L)

lemma digit_lt (L X i : ℕ) : digit L X i < 2 ^ L := Nat.mod_lt _ (by positivity)

lemma digit_high_zero (L n X i : ℕ) (hX : X < (2 ^ L) ^ n) (hi : n ≤ i) :
    digit L X i = 0 := by
  have hp : (2 ^ L) ^ n ≤ (2 ^ L) ^ i := Nat.pow_le_pow_right (by positivity) hi
  unfold digit
  rw [Nat.div_eq_of_lt (lt_of_lt_of_le hX hp)]
  simp

lemma pack_single (L k : ℕ) :
    pack L (k + 1) (fun i => if i = k then 1 else 0) = (2 ^ L) ^ k := by
  simp [pack, ite_mul]

lemma digit_pow_below (L k i : ℕ) (hL : 0 < L) (hi : i < k) :
    digit L ((2 ^ L) ^ k) i = 0 := by
  have hb : 1 < 2 ^ L := Nat.one_lt_two_pow (by omega)
  rw [← pack_single L k, digit_pack L (k + 1) _ (by
    intro j hj
    split_ifs <;> omega) i (by omega)]
  rw [if_neg (by omega : i ≠ k)]

lemma digit_add_high (L X k i : ℕ) (hL : 0 < L) (hi : i < k) :
    digit L (X + (2 ^ L) ^ k) i = digit L X i := by
  have hz : ∀ j ≤ i, digit L ((2 ^ L) ^ k) j = 0 := by
    intro j hj
    exact digit_pow_below L k j hL (by omega)
  rw [digit_add L X ((2 ^ L) ^ k) i (by
    intro j hj
    rw [hz j hj, add_zero]
    exact digit_lt L X j), hz i (by omega), add_zero]



structure LimbOrbit (p g L n X Q : ℕ) : Prop where
  width_pos : 0 < L
  modulus_gt_one : 1 < p
  multiplier_pos : 0 < g
  length_pos : 0 < n
  word_bound : p * g < 2 ^ L
  size_bound : X < (2 ^ L) ^ n
  x_bound : ∀ i < n, digit L X i < p
  q_bound : ∀ i < n, digit L Q i < g
  first : X % 2 ^ L = 1
  recurrence : g * X = X / 2 ^ L + (2 ^ L) ^ (n - 1) + p * Q

lemma LimbOrbit.of_masks (p g L n c X Q : ℕ) (hp : 1 < p) (hg : 0 < g) (hn : 0 < n)
    (hword : p * g < 2 ^ L) (hcc : 2 * c < 2 ^ L)
    (hX : X &&& constPack (2 ^ L) n c = X)
    (hXC : (constPack (2 ^ L) n (p - 1) - X) &&& constPack (2 ^ L) n c =
      constPack (2 ^ L) n (p - 1) - X)
    (hXB : X ≤ constPack (2 ^ L) n (p - 1))
    (hQ : Q &&& constPack (2 ^ L) n c = Q)
    (hQC : (constPack (2 ^ L) n (g - 1) - Q) &&& constPack (2 ^ L) n c =
      constPack (2 ^ L) n (g - 1) - Q)
    (hQB : Q ≤ constPack (2 ^ L) n (g - 1))
    (hfirst : X % 2 ^ L = 1)
    (hrec : g * X = X / 2 ^ L + (2 ^ L) ^ (n - 1) + p * Q) :
    LimbOrbit p g L n X Q := by
  have hpg : p ≤ p * g := Nat.le_mul_of_pos_right p hg
  have hgp : g ≤ p * g := Nat.le_mul_of_pos_left g (by omega)
  have hc : c < 2 ^ L := by omega
  have htP : p - 1 < 2 ^ L := by omega
  have htG : g - 1 < 2 ^ L := by omega
  have hL : 0 < L := by
    by_contra! hz
    have hzero : L = 0 := by omega
    rw [hzero, pow_zero] at hword
    omega
  refine ⟨hL, hp, hg, hn, hword, clean_lt L n c X hc hX, ?_, ?_, hfirst, hrec⟩
  · intro i hi
    have hs : X + (constPack (2 ^ L) n (p - 1) - X) = constPack (2 ^ L) n (p - 1) := by omega
    have hb := clean_complement_digit_le L n c (p - 1) X _ i hc hcc htP hi hX hXC hs
    omega
  · intro i hi
    have hs : Q + (constPack (2 ^ L) n (g - 1) - Q) = constPack (2 ^ L) n (g - 1) := by omega
    have hb := clean_complement_digit_le L n c (g - 1) Q _ i hc hcc htG hi hQ hQC hs
    omega

lemma LimbOrbit.step {p g L n X Q : ℕ} (H : LimbOrbit p g L n X Q)
    (i : ℕ) (hi : i + 1 < n) :
    g * digit L X i = digit L X (i + 1) + p * digit L Q i := by
  let Y := X / 2 ^ L + (2 ^ L) ^ (n - 1)
  have hy (j : ℕ) (hj : j + 1 < n) : digit L Y j = digit L X (j + 1) := by
    dsimp [Y]
    rw [digit_add_high L (X / 2 ^ L) (n - 1) j H.width_pos (by omega)]
    exact (digit_succ L X j).symm
  have hxmul : digit L (g * X) i = g * digit L X i := by
    apply digit_mul
    intro j hj
    have hm := Nat.mul_le_mul_left g (H.x_bound j (by omega)).le
    exact lt_of_le_of_lt hm (by simpa only [mul_comm] using H.word_bound)
  have hqmul (j : ℕ) (hj : j < n) : digit L (p * Q) j = p * digit L Q j := by
    apply digit_mul
    intro k hk
    have hm := Nat.mul_le_mul_left p (H.q_bound k (by omega)).le
    exact lt_of_le_of_lt hm H.word_bound
  have hcarry : ∀ j ≤ i, digit L Y j + digit L (p * Q) j < 2 ^ L := by
    intro j hj
    rw [hy j (by omega), hqmul j (by omega)]
    calc
      _ < p + p * digit L Q j := Nat.add_lt_add_right (H.x_bound (j + 1) (by omega)) _
      _ = p * (digit L Q j + 1) := by ring
      _ ≤ p * g := Nat.mul_le_mul_left p (Nat.succ_le_of_lt (H.q_bound j (by omega)))
      _ < _ := H.word_bound
  have hd := congrArg (fun z => digit L z i) H.recurrence
  change digit L (g * X) i = digit L (Y + p * Q) i at hd
  rw [hxmul, digit_add L Y (p * Q) i hcarry, hy i hi, hqmul i (by omega)] at hd
  exact hd

lemma LimbOrbit.next_mod {p g L n X Q : ℕ} (H : LimbOrbit p g L n X Q)
    (i : ℕ) (hi : i + 1 < n) :
    digit L X (i + 1) = (g * digit L X i) % p := by
  rw [H.step i hi, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (H.x_bound (i + 1) hi)]

lemma LimbOrbit.orbit_eq {p g L n X Q : ℕ} (H : LimbOrbit p g L n X Q)
    (i : ℕ) (hi : i < n) : digit L X i = g ^ i % p := by
  induction i with
  | zero =>
    simpa only [digit_zero, pow_zero, Nat.mod_eq_of_lt H.modulus_gt_one] using H.first
  | succ i ih =>
    rw [H.next_mod i hi, ih (by omega)]
    simp only [pow_succ, Nat.mul_mod, Nat.mod_mod, mul_comm]



def runPow : ℕ → ℕ → ℕ → ℕ → Option ℕ
  | 0, p, _, n => if n = 0 then some (1 % p) else none
  | fuel + 1, p, a, n =>
      if n = 0 then some (1 % p) else
      (runPow fuel p (a * a % p) (n / 2)).map
        (fun w => if n % 2 = 0 then w else (w * a) % p)

lemma runPow_cast_sound {fuel p a n v : ℕ} (h : runPow fuel p a n = some v) :
    (v : ZMod p) = (a : ZMod p) ^ n := by
  induction fuel generalizing p a n v with
  | zero =>
    by_cases hn : n = 0
    · subst n
      simp only [runPow, if_true, Option.some.injEq] at h
      subst v
      simp
    · simp [runPow, hn] at h
  | succ fuel ih =>
    by_cases hn : n = 0
    · subst n
      simp only [runPow, if_true, Option.some.injEq] at h
      subst v
      simp
    · simp only [runPow, if_neg hn] at h
      rcases Option.map_eq_some_iff.mp h with ⟨w, hw, hv⟩
      have hwc := ih hw
      simp only [ZMod.natCast_mod, Nat.cast_mul] at hwc
      have he : n = 2 * (n / 2) + n % 2 := by omega
      have hpow : (a : ZMod p) ^ n =
          ((a : ZMod p) * a) ^ (n / 2) * (a : ZMod p) ^ (n % 2) := by
        calc
          _ = (a : ZMod p) ^ (2 * (n / 2) + n % 2) := congrArg _ he
          _ = _ := by rw [pow_add, pow_mul, pow_two]
      by_cases hm : n % 2 = 0
      · simp only [if_pos hm] at hv
        subst v
        rw [hpow, hm, pow_zero, mul_one]
        exact hwc
      · have hm1 : n % 2 = 1 := by omega
        simp only [if_neg hm] at hv
        subst v
        rw [hpow, hm1, pow_one]
        simp only [ZMod.natCast_mod, Nat.cast_mul, hwc]

lemma runPow_lt {fuel p a n v : ℕ} (hp : 0 < p) (h : runPow fuel p a n = some v) :
    v < p := by
  induction fuel generalizing p a n v with
  | zero =>
    by_cases hn : n = 0
    · simp only [runPow, if_pos hn, Option.some.injEq] at h
      subst v
      exact Nat.mod_lt _ hp
    · simp [runPow, hn] at h
  | succ fuel ih =>
    by_cases hn : n = 0
    · simp only [runPow, if_pos hn, Option.some.injEq] at h
      subst v
      exact Nat.mod_lt _ hp
    · simp only [runPow, if_neg hn] at h
      rcases Option.map_eq_some_iff.mp h with ⟨w, hw, hv⟩
      by_cases hm : n % 2 = 0
      · simp only [if_pos hm] at hv
        subst v
        exact ih hp hw
      · simp only [if_neg hm] at hv
        subst v
        exact Nat.mod_lt _ hp

lemma runPow_nat_sound {fuel p a n v : ℕ} (hp : 0 < p)
    (h : runPow fuel p a n = some v) : v = a ^ n % p := by
  have hc := runPow_cast_sound h
  rw [← Nat.cast_pow] at hc
  have hv := runPow_lt hp h
  have he := congrArg (fun z : ZMod p => z.val) hc
  simpa only [ZMod.val_natCast, Nat.mod_eq_of_lt hv] using he

def rootCheck (p g n : ℕ) : Bool :=
  match runPow 32 p g n with
  | none => false
  | some v => decide (v = 1 % p) && n.primeFactorsList.all (fun q =>
      match runPow 32 p g (n / q) with
      | none => false
      | some w => decide (w ≠ 1 % p))

lemma rootCheck_sound (p g n : ℕ) (hp : 0 < p) (hn : 0 < n)
    (h : rootCheck p g n = true) : IsPrimitiveRoot (g : ZMod p) n := by
  cases hv : runPow 32 p g n with
  | none => simp [rootCheck, hv] at h
  | some v =>
    simp only [rootCheck, hv, Bool.and_eq_true, decide_eq_true_eq] at h
    have hpow : (g : ZMod p) ^ n = 1 := by
      have hc := runPow_cast_sound hv
      rw [h.1] at hc
      simpa using hc.symm
    apply IsPrimitiveRoot.iff_orderOf.mpr
    apply orderOf_eq_of_pow_and_pow_div_prime hn hpow
    intro q hq hd heq
    have hmem : q ∈ n.primeFactorsList := (Nat.mem_primeFactorsList (by omega)).mpr ⟨hq, hd⟩
    have hc := List.all_eq_true.mp h.2 q hmem
    cases hw : runPow 32 p g (n / q) with
    | none => simp [hw] at hc
    | some w =>
      have hwne : w ≠ 1 % p := by simpa only [hw, decide_eq_true_eq] using hc
      have hnat := runPow_nat_sound hp hw
      rw [← Nat.cast_pow] at heq
      have hmod := congrArg (fun z : ZMod p => z.val) heq
      have hmod' : g ^ (n / q) % p = 1 % p := by simpa only [ZMod.val_natCast, ZMod.val_one_eq_one_mod] using hmod
      exact hwne (hnat.trans hmod')

def orbitValue (p g i : ℕ) : ℕ := ((g : ZMod p) ^ i).val

lemma orbitValue_eq_mod (p g i : ℕ) : orbitValue p g i = g ^ i % p := by
  unfold orbitValue
  rw [← Nat.cast_pow, ZMod.val_natCast]

lemma orbitValue_mem (p g n i : ℕ) (hp : p.Prime) (hn : 0 < n)
    (hr : IsPrimitiveRoot (g : ZMod p) n) : orbitValue p g i ∈ Ico 1 p := by
  let : Fact p.Prime := ⟨hp⟩
  have hz : (g : ZMod p) ^ i ≠ 0 := pow_ne_zero i (hr.ne_zero (by omega))
  exact mem_Ico.mpr ⟨(ZMod.val_pos.mpr hz), ZMod.val_lt _⟩

lemma orbitValue_injOn (p g n : ℕ) (hp : 0 < p)
    (hr : IsPrimitiveRoot (g : ZMod p) n) :
    Set.InjOn (orbitValue p g) (range n) := by
  let : NeZero p := ⟨by omega⟩
  intro i hi j hj he
  apply hr.pow_inj (mem_range.mp hi) (mem_range.mp hj)
  exact ZMod.val_injective p he

lemma orbitValue_image (p g : ℕ) (hp : p.Prime)
    (hr : IsPrimitiveRoot (g : ZMod p) (p - 1)) :
    (range (p - 1)).image (orbitValue p g) = Ico 1 p := by
  have hn : 0 < p - 1 := by have := hp.two_le; omega
  apply eq_of_subset_of_card_le
  · intro a ha
    rcases mem_image.mp ha with ⟨i, hi, rfl⟩
    exact orbitValue_mem p g (p - 1) i hp hn hr
  · rw [card_image_of_injOn (orbitValue_injOn p g (p - 1) hp.pos hr), card_range,
      Nat.card_Ico]

lemma sum_orbitValue (p g : ℕ) (hp : p.Prime)
    (hr : IsPrimitiveRoot (g : ZMod p) (p - 1)) (f : ℕ → ℕ) :
    (∑ i ∈ range (p - 1), f (orbitValue p g i)) = ∑ a ∈ Ico 1 p, f a := by
  rw [← orbitValue_image p g hp hr, sum_image (orbitValue_injOn p g (p - 1) hp.pos hr)]

lemma orbitValue_mul (p g n i j : ℕ) (hr : IsPrimitiveRoot (g : ZMod p) n) :
    orbitValue p g ((i + j) % n) = orbitValue p g i * orbitValue p g j % p := by
  unfold orbitValue
  rw [← pow_eq_pow_mod (i + j) hr.pow_eq_one, pow_add, ZMod.val_mul]

def cyclicCount (n : ℕ) (u : ℕ → ℕ) : ℕ :=
  ∑ i ∈ range n, ∑ j ∈ range n, u i * u j * u ((i + j) % n)

def cyclicCoeff (n : ℕ) (u : ℕ → ℕ) (k : ℕ) : ℕ :=
  ∑ i ∈ range n, ∑ j ∈ range n, if (i + j) % n = k then u i * u j else 0

lemma sum_weight_cyclicCoeff (n : ℕ) (hn : 0 < n) (u w : ℕ → ℕ) :
    (∑ k ∈ range n, w k * cyclicCoeff n u k) =
      ∑ i ∈ range n, ∑ j ∈ range n, u i * u j * w ((i + j) % n) := by
  simp only [cyclicCoeff, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i hi
  rw [sum_comm]
  apply sum_congr rfl
  intro j hj
  calc
    _ = ∑ k ∈ range n, if (i + j) % n = k then u i * u j * w k else 0 := by
      apply sum_congr rfl
      intro k hk
      split_ifs <;> simp_all [mul_comm]
    _ = _ := sum_ite_eq_of_mem (range n) ((i + j) % n) (fun k => u i * u j * w k)
      (mem_range.mpr (Nat.mod_lt _ hn))

lemma cyclicCoeff_le (n k : ℕ) (u : ℕ → ℕ) (hu : ∀ i < n, u i ≤ 1) :
    cyclicCoeff n u k ≤ n ^ 2 := by
  unfold cyclicCoeff
  calc
    _ ≤ ∑ i ∈ range n, ∑ j ∈ range n, 1 := by
      apply sum_le_sum
      intro i hi
      apply sum_le_sum
      intro j hj
      split_ifs
      · simpa using Nat.mul_le_mul (hu i (mem_range.mp hi)) (hu j (mem_range.mp hj))
      · omega
    _ = _ := by simp [pow_two]

lemma cyclicCount_le (n : ℕ) (hn : 0 < n) (u : ℕ → ℕ)
    (hu : ∀ i < n, u i ≤ 1) : cyclicCount n u ≤ n ^ 2 := by
  unfold cyclicCount
  calc
    _ ≤ ∑ i ∈ range n, ∑ j ∈ range n, 1 := by
      apply sum_le_sum
      intro i hi
      apply sum_le_sum
      intro j hj
      have h1 := Nat.mul_le_mul (hu i (mem_range.mp hi)) (hu j (mem_range.mp hj))
      have h2 := Nat.mul_le_mul h1 (hu ((i + j) % n) (Nat.mod_lt _ hn))
      simpa using h2
    _ = _ := by simp [pow_two]

lemma pack_square (L n : ℕ) (u : ℕ → ℕ) :
    (pack L n u) ^ 2 =
      ∑ i ∈ range n, ∑ j ∈ range n, u i * u j * (2 ^ L) ^ (i + j) := by
  simp only [pow_two, pack, sum_mul, mul_sum]
  apply sum_congr rfl
  intro i hi
  apply sum_congr rfl
  intro j hj
  rw [pow_add]
  ring

lemma pack_cyclicCoeff (L n : ℕ) (hn : 0 < n) (u : ℕ → ℕ) :
    pack L n (cyclicCoeff n u) =
      ∑ i ∈ range n, ∑ j ∈ range n, u i * u j * (2 ^ L) ^ ((i + j) % n) := by
  unfold pack
  simpa only [mul_comm] using sum_weight_cyclicCoeff n hn u (fun k => (2 ^ L) ^ k)

lemma natCast_pred_mod (a : ℕ) (ha : 0 < a) : (a : ZMod (a - 1)) = 1 := by
  have he : a = (a - 1) + 1 := by omega
  calc
    _ = ((a - 1 : ℕ) : ZMod (a - 1)) + 1 := by
      simpa only [Nat.cast_add, Nat.cast_one] using
        congrArg (fun k : ℕ => (k : ZMod (a - 1))) he
    _ = _ := by rw [ZMod.natCast_self, zero_add]

lemma square_mod_cyclic (L n : ℕ) (hn : 0 < n) (u : ℕ → ℕ) :
    (pack L n u) ^ 2 % ((2 ^ L) ^ n - 1) =
      pack L n (cyclicCoeff n u) % ((2 ^ L) ^ n - 1) := by
  have hp : ((2 ^ L : ℕ) : ZMod ((2 ^ L) ^ n - 1)) ^ n = 1 := by
    rw [← Nat.cast_pow]
    exact natCast_pred_mod ((2 ^ L) ^ n) (by positivity)
  push_cast at hp
  have he : ((pack L n u) ^ 2 : ZMod ((2 ^ L) ^ n - 1)) =
      (pack L n (cyclicCoeff n u) : ℕ) := by
    rw [← Nat.cast_pow, pack_square, pack_cyclicCoeff L n hn u]
    push_cast
    apply sum_congr rfl
    intro i hi
    apply sum_congr rfl
    intro j hj
    rw [pow_eq_pow_mod (i + j) hp]
  have hv := congrArg (fun z : ZMod ((2 ^ L) ^ n - 1) => z.val) he
  simpa only [← Nat.cast_pow, ZMod.val_natCast] using hv

lemma repunit_succ_high (B n : ℕ) :
    repunit B (n + 1) = repunit B n + B ^ n := by
  induction n with
  | zero => simp [repunit]
  | succ n ih =>
    calc
      _ = 1 + B * repunit B (n + 1) := rfl
      _ = 1 + B * (repunit B n + B ^ n) := by rw [ih]
      _ = _ := by rw [repunit, pow_succ']; ring

lemma pack_le_constPack (L n c : ℕ) (f : ℕ → ℕ) (hf : ∀ i < n, f i ≤ c) :
    pack L n f ≤ constPack (2 ^ L) n c := by
  induction n with
  | zero => simp [pack_zero, constPack, repunit]
  | succ n ih =>
    have hs : constPack (2 ^ L) (n + 1) c =
        constPack (2 ^ L) n c + c * (2 ^ L) ^ n := by
      unfold constPack
      rw [repunit_succ_high]
      ring
    rw [pack_succ, hs]
    exact Nat.add_le_add (ih (fun i hi => hf i (by omega)))
      (Nat.mul_le_mul_right ((2 ^ L) ^ n) (hf n (by omega)))

lemma repunit_pos (B n : ℕ) (hn : 0 < n) : 0 < repunit B n := by
  cases n with
  | zero => omega
  | succ n => simp only [repunit]; omega

lemma pack_lt_pred (L n c : ℕ) (hn : 0 < n) (hL : 0 < L)
    (f : ℕ → ℕ) (hf : ∀ i < n, f i ≤ c) (hc : c < 2 ^ L - 1) :
    pack L n f < (2 ^ L) ^ n - 1 := by
  have hB : 1 < 2 ^ L := Nat.one_lt_two_pow (by omega)
  have hr := repunit_identity (2 ^ L) n hB
  calc
    _ ≤ constPack (2 ^ L) n c := pack_le_constPack L n c f hf
    _ < constPack (2 ^ L) n (2 ^ L - 1) :=
      Nat.mul_lt_mul_of_pos_right hc (repunit_pos _ _ hn)
    _ = _ := by unfold constPack; omega

lemma cyclicFold_mod (P A : ℕ) (hA : 0 < A) :
    (P % A + P / A) % (A - 1) = P % (A - 1) := by
  have ha : A = A - 1 + 1 := by omega
  have he : P = (P % A + P / A) + (A - 1) * (P / A) := by
    have ht := Nat.mod_add_div P A
    have hm := congrArg (fun k : ℕ => k * (P / A)) ha
    nlinarith only [ht, hm]
  conv_rhs => rw [he]
  exact (Nat.add_mul_mod_self_left _ _ _).symm

def cyclicFold (L n P : ℕ) : ℕ :=
  (P &&& (2 ^ (L * n) - 1)) + (P >>> (L * n))

lemma cyclicFold_eq (L n P : ℕ) :
    cyclicFold L n P = P % (2 ^ L) ^ n + P / (2 ^ L) ^ n := by
  unfold cyclicFold
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow, pow_mul]

lemma cyclicFold_square_eq_pack (L n : ℕ) (hn : 0 < n) (hL : 0 < L)
    (u : ℕ → ℕ) (hu : ∀ i < n, u i ≤ 1) (hB : n ^ 2 < 2 ^ L - 1)
    (hfold : cyclicFold L n ((pack L n u) ^ 2) < (2 ^ L) ^ n - 1) :
    cyclicFold L n ((pack L n u) ^ 2) = pack L n (cyclicCoeff n u) := by
  have he : cyclicFold L n ((pack L n u) ^ 2) % ((2 ^ L) ^ n - 1) =
      pack L n (cyclicCoeff n u) % ((2 ^ L) ^ n - 1) := by
    rw [cyclicFold_eq, cyclicFold_mod _ _ (by positivity), square_mod_cyclic L n hn u]
  rw [Nat.mod_eq_of_lt hfold,
    Nat.mod_eq_of_lt (pack_lt_pred L n (n ^ 2) hn hL _
      (fun i _ => cyclicCoeff_le n i u hu) hB)] at he
  exact he

lemma pack_mod_pred (L n : ℕ) (_hL : 0 < L) (f : ℕ → ℕ) :
    pack L n f % (2 ^ L - 1) = (∑ i ∈ range n, f i) % (2 ^ L - 1) := by
  have hbase := natCast_pred_mod (2 ^ L) (by positivity)
  push_cast at hbase
  have he : (pack L n f : ZMod (2 ^ L - 1)) =
      (∑ i ∈ range n, f i : ℕ) := by
    unfold pack
    push_cast
    simp only [hbase, one_pow, mul_one]
  have hv := congrArg (fun z : ZMod (2 ^ L - 1) => z.val) he
  simpa only [ZMod.val_natCast] using hv

lemma parityWord_digits (L n X i : ℕ) (hL : 0 < L) (hi : i < n) :
    digit L (X &&& repunit (2 ^ L) n) i = digit L X i % 2 := by
  rw [digit_and]
  have hr : digit L (repunit (2 ^ L) n) i = 1 := by
    simpa only [constPack, one_mul] using digit_constPack L n 1 i
      (Nat.one_lt_two_pow (by omega)) hi
  rw [hr, Nat.and_one_is_mod]

lemma maskedPack_eq (L n : ℕ) (hL : 0 < L) (u c : ℕ → ℕ)
    (hu : ∀ i < n, u i ≤ 1) (hc : ∀ i < n, c i < 2 ^ L) :
    pack L n c &&& ((2 ^ L - 1) * pack L n u) =
      pack L n (fun i => u i * c i) := by
  have hB : 1 < 2 ^ L := Nat.one_lt_two_pow (by omega)
  have huB : ∀ i < n, u i < 2 ^ L := fun i hi => lt_of_le_of_lt (hu i hi) hB
  have hbound : pack L n c &&& ((2 ^ L - 1) * pack L n u) < (2 ^ L) ^ n :=
    lt_of_le_of_lt Nat.and_le_left (pack_lt L n c hc)
  rw [← pack_digits L n _ hbound]
  change (∑ i ∈ range n, digit L (pack L n c &&& ((2 ^ L - 1) * pack L n u)) i *
    (2 ^ L) ^ i) = ∑ i ∈ range n, (u i * c i) * (2 ^ L) ^ i
  apply sum_congr rfl
  intro i hi
  have hi' := mem_range.mp hi
  have hscalar : ∀ j ≤ i, (2 ^ L - 1) * digit L (pack L n u) j < 2 ^ L := by
    intro j hj
    rw [digit_pack L n u huB j (by omega)]
    have hm := Nat.mul_le_mul_left (2 ^ L - 1) (hu j (by omega))
    omega
  rw [digit_and, digit_pack L n c hc i hi', digit_mul L _ _ i hscalar,
    digit_pack L n u huB i hi']
  have hui := hu i hi'
  rcases (show u i = 0 ∨ u i = 1 by omega) with hui' | hui' <;>
    simp [hui', Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (hc i hi')]

lemma pack_congr (L n : ℕ) (f g : ℕ → ℕ) (h : ∀ i < n, f i = g i) :
    pack L n f = pack L n g := by
  unfold pack
  apply sum_congr rfl
  intro i hi
  rw [h i (mem_range.mp hi)]

lemma cyclicCount_congr (n : ℕ) (hn : 0 < n) (f g : ℕ → ℕ)
    (h : ∀ i < n, f i = g i) : cyclicCount n f = cyclicCount n g := by
  unfold cyclicCount
  apply sum_congr rfl
  intro i hi
  apply sum_congr rfl
  intro j hj
  rw [h i (mem_range.mp hi), h j (mem_range.mp hj), h _ (Nat.mod_lt _ hn)]

def packedParityCount (L n X : ℕ) : ℕ :=
  let U := X &&& repunit (2 ^ L) n
  (cyclicFold L n (U ^ 2) &&& ((2 ^ L - 1) * U)) % (2 ^ L - 1)

lemma packedParityCount_eq (L n X : ℕ) (hn : 0 < n) (hL : 0 < L)
    (hX : X < (2 ^ L) ^ n) (hB : n ^ 2 < 2 ^ L - 1)
    (hfold : cyclicFold L n ((X &&& repunit (2 ^ L) n) ^ 2) < (2 ^ L) ^ n - 1) :
    packedParityCount L n X = cyclicCount n (fun i => digit L X i % 2) := by
  let u := fun i => digit L X i % 2
  have hu : ∀ i < n, u i ≤ 1 := by intro i _; dsimp [u]; omega
  have hUsize : X &&& repunit (2 ^ L) n < (2 ^ L) ^ n :=
    lt_of_le_of_lt Nat.and_le_left hX
  have hU : X &&& repunit (2 ^ L) n = pack L n u := by
    rw [← pack_digits L n _ hUsize]
    exact pack_congr L n _ _ (fun i hi => parityWord_digits L n X i hL hi)
  unfold packedParityCount
  dsimp only
  rw [hU]
  rw [hU] at hfold
  rw [cyclicFold_square_eq_pack L n hn hL u hu hB hfold,
    maskedPack_eq L n hL u (cyclicCoeff n u) hu (by
      intro i hi
      have hc := cyclicCoeff_le n i u hu
      omega), pack_mod_pred L n hL]
  rw [sum_weight_cyclicCoeff n hn u u]
  exact Nat.mod_eq_of_lt (lt_of_le_of_lt (cyclicCount_le n hn u hu) hB)

def powTwo (n : ℕ) : ℕ := (1 : ℕ) <<< n

lemma powTwo_eq (n : ℕ) : powTwo n = 2 ^ n := by
  simp [powTwo, Nat.shiftLeft_eq]

lemma pow_div_base (B n : ℕ) (hB : 0 < B) (hn : 0 < n) :
    B ^ n / B = B ^ (n - 1) := by
  cases n with
  | zero => omega
  | succ n => simp [pow_succ, hB]

structure Packet where
  count : Nat
  ones : Nat
  values : Nat
  nextPower : Nat

def properFactorCheck (p d : ℕ) : Bool :=
  decide (1 < d) && decide (d < p) && decide (p % d = 0)

lemma prime_rejects_properFactor (p d : ℕ) (hp : p.Prime)
    (hc : properFactorCheck p d = true) : False := by
  simp only [properFactorCheck, Bool.and_eq_true, decide_eq_true_eq] at hc
  have hd := Nat.dvd_of_mod_eq_zero hc.2
  have he := (Nat.dvd_prime hp).mp hd
  omega

end ThetaFiniteRange.Packed

/-
# Recover the unweighted product matrix from the parity convolution

The odd representatives below p=2*n+1 are p-2s for 1≤s≤n. Their products
must be divided by two modulo p, so each coefficient at k is weighted by
the least residue of (n+1)*g^k. All quantities below live in the naturals.
-/

open Finset
namespace ThetaFiniteRange.Packed

lemma odd_reflect_sum (n : ℕ) (f : ℕ → ℕ) :
    (∑ a ∈ Ico 1 (2*n+1), (a%2)*f a) =
      ∑ s ∈ Ico 1 (n+1), f (2*n+1-2*s) := by
  calc
    _ = ∑ a ∈ (Ico 1 (2*n+1)).filter Odd, f a := by
      rw [sum_filter]
      apply sum_congr rfl
      intro a _
      by_cases ho : Odd a
      · rw [if_pos ho, Nat.odd_iff.mp ho, one_mul]
      · have he : a%2 = 0 := Nat.even_iff.mp (Nat.not_odd_iff_even.mp ho)
        rw [if_neg ho, he, zero_mul]
    _ = _ := by
      refine sum_bij' (fun a _ => (2*n+1-a)/2) (fun s _ => 2*n+1-2*s) ?_ ?_ ?_ ?_ ?_
      · intro a ha
        simp only [mem_filter, mem_Ico, Nat.odd_iff] at ha ⊢
        omega
      · intro s hs
        simp only [mem_filter, mem_Ico, Nat.odd_iff] at hs ⊢
        omega
      · intro a ha
        simp only [mem_filter, mem_Ico, Nat.odd_iff] at ha
        omega
      · intro s hs
        have := mem_Ico.mp hs
        omega
      · intro a ha
        simp only [mem_filter, mem_Ico, Nat.odd_iff] at ha
        congr 1
        omega

lemma reflected_product (n s i : ℕ) (hs : s ≤ n) (hi : i ≤ n) :
    (2*n+1-2*s)*(2*n+1-2*i)*(n+1) % (2*n+1) = 2*i*s % (2*n+1) := by
  change Nat.ModEq (2*n+1) ((2*n+1-2*s)*(2*n+1-2*i)*(n+1)) (2*i*s)
  apply Nat.modEq_iff_dvd.mpr
  refine ⟨(2*(i:ℤ)+2*s-(2*n+1))*(n+1)-2*i*s, ?_⟩
  push_cast [Nat.cast_sub (show 2*s ≤ 2*n+1 by omega),
    Nat.cast_sub (show 2*i ≤ 2*n+1 by omega)]
  ring

lemma reflect_products (n : ℕ) :
    (∑ a ∈ Ico 1 (2*n+1), ∑ b ∈ Ico 1 (2*n+1),
      (a%2)*(b%2)*(a*b*(n+1)%(2*n+1))) =
    ∑ s ∈ Ico 1 (n+1), ∑ i ∈ Ico 1 (n+1), 2*i*s%(2*n+1) := by
  calc
    _ = ∑ a ∈ Ico 1 (2*n+1), (a%2) *
          ∑ b ∈ Ico 1 (2*n+1), (b%2)*(a*b*(n+1)%(2*n+1)) := by
      simp only [mul_sum, mul_assoc]
    _ = ∑ s ∈ Ico 1 (n+1), ∑ b ∈ Ico 1 (2*n+1),
          (b%2)*((2*n+1-2*s)*b*(n+1)%(2*n+1)) :=
      odd_reflect_sum n (fun a => ∑ b ∈ Ico 1 (2*n+1), (b%2)*(a*b*(n+1)%(2*n+1)))
    _ = _ := by
      apply sum_congr rfl
      intro s hs
      rw [odd_reflect_sum n (fun b => (2*n+1-2*s)*b*(n+1)%(2*n+1))]
      apply sum_congr rfl
      intro i hi
      exact reflected_product n s i (Nat.le_of_lt_succ (mem_Ico.mp hs).2)
        (Nat.le_of_lt_succ (mem_Ico.mp hi).2)

theorem residue_count (n g : ℕ) (hp : (2*n+1).Prime)
    (hr : IsPrimitiveRoot (g : ZMod (2*n+1)) (2*n)) :
    (∑ k ∈ range (2*n), ((orbitValue (2*n+1) g k * (n+1)) % (2*n+1)) *
      cyclicCoeff (2*n) (fun i => orbitValue (2*n+1) g i % 2) k) =
    ∑ s ∈ Ico 1 (n+1), ∑ i ∈ Ico 1 (n+1), 2*i*s%(2*n+1) := by
  have h : 0 < 2*n := by have := hp.two_le; omega
  rw [sum_weight_cyclicCoeff (2*n) h (fun i => orbitValue (2*n+1) g i % 2)
    (fun k => orbitValue (2*n+1) g k * (n+1) % (2*n+1))]
  let v (i : ℕ) := orbitValue (2*n+1) g i
  calc
    _ = ∑ i ∈ range (2*n), ∑ j ∈ range (2*n),
          (v i%2)*(v j%2)*(v i*v j*(n+1)%(2*n+1)) := by
      apply sum_congr rfl
      intro i _
      apply sum_congr rfl
      intro j _
      rw [orbitValue_mul (2*n+1) g (2*n) i j hr, Nat.mod_mul_mod]
    _ = ∑ i ∈ range (2*n), ∑ b ∈ Ico 1 (2*n+1),
          (v i%2)*(b%2)*(v i*b*(n+1)%(2*n+1)) := by
      apply sum_congr rfl
      intro i _
      exact sum_orbitValue (2*n+1) g hp hr
        (fun b => (v i%2)*(b%2)*(v i*b*(n+1)%(2*n+1)))
    _ = ∑ a ∈ Ico 1 (2*n+1), ∑ b ∈ Ico 1 (2*n+1),
          (a%2)*(b%2)*(a*b*(n+1)%(2*n+1)) :=
      sum_orbitValue (2*n+1) g hp hr
        (fun a => ∑ b ∈ Ico 1 (2*n+1), (a%2)*(b%2)*(a*b*(n+1)%(2*n+1)))
    _ = _ := reflect_products n

lemma double_modular_half (n x : ℕ) (hx : x < 2*n+1) :
    x + (2*n+1)*(x%2) = 2 * (x*(n+1) % (2*n+1)) := by
  rcases Nat.mod_two_eq_zero_or_one x with h|h
  · have e : x*(n+1) = x/2 + (2*n+1)*(x/2) := by
      conv_lhs => rw [show x = 2*(x/2) by omega]
      ring
    rw [e, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (show x/2 < 2*n+1 by omega), h]
    omega
  · have e : x*(n+1) = (x/2+n+1) + (2*n+1)*(x/2) := by
      conv_lhs => rw [show x = 2*(x/2)+1 by omega]
      ring
    rw [e, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (show x/2+n+1 < 2*n+1 by omega), h]
    omega

theorem residue_double (n g : ℕ) (hp : (2*n+1).Prime)
    (hr : IsPrimitiveRoot (g : ZMod (2*n+1)) (2*n)) :
    (∑ k ∈ range (2*n), let x := orbitValue (2*n+1) g k;
      (x+(2*n+1)*(x%2)) * cyclicCoeff (2*n) (fun i => orbitValue (2*n+1) g i % 2) k) =
    2 * (∑ s ∈ Ico 1 (n+1), ∑ i ∈ Ico 1 (n+1), 2*i*s%(2*n+1)) := by
  rw [← residue_count n g hp hr, mul_sum]
  apply sum_congr rfl
  intro k _
  have h : orbitValue (2*n+1) g k < 2*n+1 := by
    rw [orbitValue_eq_mod]
    exact Nat.mod_lt _ hp.pos
  simp only [double_modular_half n _ h, mul_assoc]

end ThetaFiniteRange.Packed


/- The bounded product residue test. -/

/-
# A lower bound for the dot product against packed binary coefficients

The masks select one bit in each orbit value. Reduction modulo B-1 can only
decrease the sum on each layer. This direction is enough for the certificate.
-/

namespace ThetaFiniteRange.Packed.Matrix
open Finset

def plane (B R V X : ℕ) : ℕ :=
  (V &&& ((B - 1) * (X &&& R))) % (B - 1)

def scalar (B R V X : ℕ) : ℕ → ℕ
  | 0 => 0
  | j+1 => scalar B R V X j + 2^j * plane B R V (X >>> j)

lemma bit_plane (L n X j i : ℕ) (hj : j < L) (hi : i < n) :
    digit L ((X >>> j) &&& repunit (2^L) n) i = (digit L X i / 2^j) % 2 := by
  rw [parityWord_digits L n (X >>> j) i (by omega) hi, Nat.shiftRight_eq_div_pow]
  let q := (2^L)^i
  have hd : 2 ∣ (2:ℕ)^L := dvd_pow_self _ (by omega)
  have he : (2:ℕ)^L = 2^j * 2^(L-j) := by rw [← pow_add, Nat.add_sub_of_le hj.le]
  have hs : 2 ∣ (2:ℕ)^(L-j) := dvd_pow_self _ (by omega)
  change X / 2^j / q % 2^L % 2 = X / q % 2^L / 2^j % 2
  rw [Nat.mod_mod_of_dvd _ hd, Nat.div_div_eq_div_mul, mul_comm (2^j) q,
    he, Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd _ hs, Nat.div_div_eq_div_mul]

lemma plane_le (L n X j : ℕ) (hj : j < L) (hx : X < (2^L)^n)
    (c : ℕ → ℕ) (hc : ∀ i < n, c i < 2^L) :
    plane (2^L) (repunit (2^L) n) (pack L n c) (X >>> j) ≤
      ∑ i ∈ range n, (digit L X i / 2^j % 2) * c i := by
  let u := fun i => digit L X i / 2^j % 2
  have hu : ∀ i < n, u i ≤ 1 := by intro i _; dsimp [u]; omega
  have hL : 0 < L := by omega
  have hb : (X >>> j) &&& repunit (2^L) n < (2^L)^n := by
    refine lt_of_le_of_lt Nat.and_le_left ?_
    rw [Nat.shiftRight_eq_div_pow]
    exact lt_of_le_of_lt (Nat.div_le_self _ _) hx
  have e : (X >>> j) &&& repunit (2^L) n = pack L n u := by
    rw [← pack_digits L n _ hb]
    exact pack_congr L n _ _ (fun i hi => bit_plane L n X j i hj hi)
  rw [plane, e, maskedPack_eq L n hL u c hu hc, pack_mod_pred L n hL]
  exact Nat.mod_le _ _

lemma scalar_le (L n X h : ℕ) (hh : h ≤ L) (hx : X < (2^L)^n)
    (c : ℕ → ℕ) (hc : ∀ i < n, c i < 2^L) :
    scalar (2^L) (repunit (2^L) n) (pack L n c) X h ≤
      ∑ i ∈ range n, (digit L X i % 2^h) * c i := by
  induction h with
  | zero => simp [scalar]
  | succ j ih =>
    rw [scalar]
    refine le_trans (Nat.add_le_add (ih (by omega))
      (Nat.mul_le_mul_left (2^j) (plane_le L n X j (by omega) hx c hc))) ?_
    rw [mul_sum, ← sum_add_distrib]
    apply le_of_eq
    apply sum_congr rfl
    intro i _
    rw [pow_succ, Nat.mod_mul, add_mul, mul_assoc]

lemma combined_le (p L n X h : ℕ) (hL : 0 < L) (hh : h ≤ L) (hx : X < (2^L)^n)
    (c : ℕ → ℕ) (hc : ∀ i < n, c i < 2^L) :
    scalar (2^L) (repunit (2^L) n) (pack L n c) X h +
      p * plane (2^L) (repunit (2^L) n) (pack L n c) X ≤
      ∑ i ∈ range n, (digit L X i + p * (digit L X i % 2)) * c i := by
  have h0 := plane_le L n X 0 hL hx c hc
  simp only [Nat.shiftRight_zero, pow_zero, Nat.div_one] at h0
  refine le_trans (Nat.add_le_add (scalar_le L n X h hh hx c hc)
    (Nat.mul_le_mul_left p h0)) ?_
  rw [mul_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro i _
  rw [add_mul, mul_assoc]
  exact Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.mod_le _ _)) _

end ThetaFiniteRange.Packed.Matrix

namespace ThetaFiniteRange.Packed.Matrix
open Finset

def measure (p L n X h : ℕ) :=
  let R := repunit (2^L) n
  let V := cyclicFold L n ((X &&& R)^2)
  scalar (2^L) R V X h + p * plane (2^L) R V X

lemma measure_le (n g L h X Q : ℕ) (hp : (2*n+1).Prime)
    (H : LimbOrbit (2*n+1) g L (2*n) X Q)
    (hr : IsPrimitiveRoot (g : ZMod (2*n+1)) (2*n)) (hh : h ≤ L)
    (hB : (2*n)^2 < 2^L-1)
    (hfold : cyclicFold L (2*n) ((X &&& repunit (2^L) (2*n))^2) < (2^L)^(2*n)-1) :
    measure (2*n+1) L (2*n) X h ≤
      2 * (∑ s ∈ Ico 1 (n+1), ∑ i ∈ Ico 1 (n+1), 2*i*s%(2*n+1)) := by
  let u := fun i => orbitValue (2*n+1) g i % 2
  have hu : ∀ i < 2*n, u i ≤ 1 := by intro i _; dsimp [u]; omega
  have hUs : X &&& repunit (2^L) (2*n) < (2^L)^(2*n) :=
    lt_of_le_of_lt Nat.and_le_left H.size_bound
  have hU : X &&& repunit (2^L) (2*n) = pack L (2*n) u := by
    rw [← pack_digits L (2*n) _ hUs]
    apply pack_congr
    intro i hi
    dsimp only [u]
    rw [parityWord_digits _ _ _ _ H.width_pos hi, H.orbit_eq _ hi, orbitValue_eq_mod]
  unfold measure
  dsimp only
  rw [hU] at hfold ⊢
  rw [cyclicFold_square_eq_pack _ _ H.length_pos H.width_pos _ hu hB hfold]
  have hc : ∀ i < 2*n, cyclicCoeff (2*n) u i < 2^L := by
    intro i _
    have := cyclicCoeff_le (2*n) i u hu
    omega
  refine (combined_le _ _ _ _ _ H.width_pos hh H.size_bound _ hc).trans ?_
  rw [← residue_double n g hp hr]
  apply le_of_eq
  apply sum_congr rfl
  intro i hi
  dsimp only [u]
  rw [H.orbit_eq _ (mem_range.mp hi), orbitValue_eq_mod (2*n+1) g i]

def AtPrime (p : ℕ) : Prop :=
  let n := p/2
  n^2 * (4*p+1) < 8 * (∑ s ∈ Ico 1 (n+1), ∑ i ∈ Ico 1 (n+1), 2*i*s%p)

lemma of_measure (p g L h X Q : ℕ) (hp : p.Prime) (ho : Odd p)
    (H : LimbOrbit p g L (p-1) X Q)
    (hr : IsPrimitiveRoot (g : ZMod p) (p-1)) (hh : h ≤ L)
    (hB : (p-1)^2 < 2^L-1)
    (hfold : cyclicFold L (p-1) ((X &&& repunit (2^L) (p-1))^2) < (2^L)^(p-1)-1)
    (hpass : ((p-1)/2)^2 * (4*p+1) < 4 * measure p L (p-1) X h) : AtPrime p := by
  obtain ⟨n,rfl⟩ := ho
  rw [Nat.add_sub_cancel, show 2*n/2=n by omega] at hpass
  unfold AtPrime
  dsimp only
  rw [show (2*n+1)/2 = n by omega]
  have bound := Nat.mul_le_mul_left 4 (measure_le n g L h X Q hp H hr hh hB hfold)
  rw [← mul_assoc, show 4*2=8 by rfl] at bound
  exact hpass.trans_le bound

/-- B is the base of a single residue, P the base of the second half. -/
def geometricMul (P B x : ℕ) := (P*x-x)/(B-1)

lemma geometricMul_eq {P B a d : ℕ} (hB : 1<B) (_hP : 1≤P)
    (h : (a+d)*(B-1) = P-1) (x : ℕ) :
    geometricMul P B x = (a+d)*x := by
  unfold geometricMul
  rw [show P*x-x=(P-1)*x by rw [Nat.sub_mul,one_mul],←h,
    show (a+d)*(B-1)*x = (B-1)*((a+d)*x) by ring, Nat.mul_div_cancel_left _ (by omega)]

def reconstruct (P B a d : ℕ) :=
  let lo := a*a
  let cross := geometricMul P B a - lo
  let hi := geometricMul P B d - cross
  lo + P*(2*cross+P*hi)

lemma reconstruct_eq {P B a d : ℕ} (hB : 1<B) (hP : 1≤P)
    (h : (a+d)*(B-1)=P-1) :
    reconstruct P B a d = (a+P*d)*(a+P*d) := by
  simp only [reconstruct,geometricMul_eq hB hP h]
  rw [add_mul, Nat.add_sub_cancel_left,add_mul,mul_comm d a,Nat.add_sub_cancel_left]
  ring

def complement (B k U : ℕ) : Bool :=
  let P := powTwo k
  let a := U &&& (P-1)
  let d := U >>> k
  decide (1<B) && decide ((a+d)*(B-1)=P-1)

def expand (k B a d : ℕ) :=
  let lo := a*a
  let cross := ((a <<< k) - a)/(B-1) - lo
  let hi := ((d <<< k) - d)/(B-1) - cross
  lo + ((2*cross+(hi <<< k)) <<< k)

lemma expand_eq (k B a d : ℕ) : expand k B a d = reconstruct (powTwo k) B a d := by
  simp only [expand, reconstruct, geometricMul, powTwo_eq,Nat.shiftLeft_eq,
    mul_comm (2^k)]

def shortSquare (B k U : ℕ) :=
  let P := powTwo k
  expand k B (U &&& (P-1)) (U >>> k)

lemma shortSquare_eq (B k U : ℕ) (h : complement B k U = true) :
    shortSquare B k U = U*U := by
  simp only [complement,Bool.and_eq_true,decide_eq_true_eq] at h
  have hp : 1 ≤ powTwo k := by rw [powTwo_eq]; exact Nat.one_le_pow _ _ (by decide)
  rw [shortSquare,expand_eq,reconstruct_eq h.1 hp h.2]
  simp only [powTwo_eq,
    Nat.and_two_pow_sub_one_eq_mod,Nat.shiftRight_eq_div_pow,Nat.mod_add_div]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7581b2ff48bf6f67f17de1e19b78d19b1d3c4e68/proofs/Arxiv.2501.03234.conjecture_1_1.R1.H1.lean
-- Adapted from @KoaOkano. Modified to check product residue totals.
def correct (p ones v : Nat) : Nat :=
  let flag := ((v+(2097152-p)*ones) >>> 21) &&& ones
  v - p*flag

def double (p : Nat) (a : Packet) : Packet := Id.run do
  let product := a.values * a.nextPower
  let k := Nat.log2 p
  let top := (product >>> k) &&& (1048575*a.ones)
  let quot := ((top * ((1 <<< (2*k+2))/p)) >>> (k+2)) &&& (524287*a.ones)
  let rest := product - quot*p
  let high := correct p a.ones (correct p a.ones rest)
  let length := 40*a.count
  return ⟨2*a.count, a.ones ||| (a.ones <<< length), a.values ||| (high <<< length),
    a.nextPower*a.nextPower % p⟩

def powers (p g : Nat) : Nat → Packet
  | 0 => ⟨1,1,1,g⟩
  | t+1 => double p (powers p g t)

def orbitWord (p g : Nat) : Nat :=
  let n := (p-1)/2
  let width := 40*n
  let mask := powTwo width - 1
  let ones := mask/(powTwo 40 - 1)
  let a := (powers p g (Nat.log2 n + 1)).values &&& mask
  a ||| ((p*ones - a) <<< width)

def verify (p g L h X : Nat) : Bool :=
  let n := p - 1
  let B := powTwo L
  let BN := powTwo (L * n)
  let R := (BN - 1) / (B - 1)
  let c := powTwo h - 1
  let M := c * R
  let Y := X / B + BN / B
  let Q := (g * X - Y) / p
  let U := X &&& R
  let width := L * (n/2)
  let square := shortSquare B width U
  let V := (square &&& (BN - 1)) + (square >>> (L * n))
  let C := (V &&& ((B - 1) * U)) % (B - 1)
  let t := scalar B R V X h + p*C
  complement B width U && (decide (1 < p) && decide (0 < g) && decide (p * g < B) && decide (2 * c < B) &&
  decide (n ^ 2 < B - 1) && rootCheck p g n && decide (h ≤ L) &&
  decide (X ≤ (p - 1) * R) && decide ((X &&& M) = X) &&
  decide ((((p - 1) * R - X) &&& M) = (p - 1) * R - X) &&
  decide (X % B = 1) && decide (g * X = Y + p * Q) &&
  decide (Q ≤ (g - 1) * R) && decide ((Q &&& M) = Q) &&
  decide ((((g - 1) * R - Q) &&& M) = (g - 1) * R - Q) &&
  decide (V < BN - 1) && decide ((n/2)^2 * (4*p+1) < 4*t))


lemma verify_sound (p g L h X : ℕ) (hp : p.Prime) (hop : Odd p)
    (hc : verify p g L h X = true) :
    AtPrime p := by
  unfold verify at hc
  dsimp only at hc
  rw [Bool.and_eq_true] at hc
  obtain ⟨comp,hc⟩ := hc
  rw [shortSquare_eq _ _ _ comp] at hc
  simp only [powTwo_eq, pow_mul, Bool.and_eq_true, decide_eq_true_eq, and_assoc] at hc
  rcases hc with ⟨hnum, hg, hword, hclean, hB, hr, hL, hXB, hX, hXC, hfirst, hrec,
    hQB, hQ, hQC, hfold, hcount⟩
  have hpg : p ≤ p * g := Nat.le_mul_of_pos_right p hg
  have hbase : 1 < 2 ^ L := by omega
  have hR := (repunit_eq_div (2 ^ L) (p - 1) hbase).symm
  simp only [hR] at hXB hX hXC hQB hQ hQC hfold hcount
  have hprev := pow_div_base (2 ^ L) (p - 1) (by positivity) (by omega)
  simp only [hprev] at hrec hQB hQ hQC
  have H := LimbOrbit.of_masks p g L (p - 1) (2 ^ h - 1) X
    ((g * X - (X / 2 ^ L + (2 ^ L) ^ (p - 1 - 1))) / p)
    hnum hg (by omega) hword hclean hX hXC hXB hQ hQC hQB hfirst hrec
  have hr' := rootCheck_sound p g (p - 1) (by omega) (by omega) hr
  have hfold' : cyclicFold L (p - 1) ((X &&& repunit (2 ^ L) (p - 1)) ^ 2) <
      (2 ^ L) ^ (p - 1) - 1 := by
    simpa only [cyclicFold, pow_mul, pow_two] using hfold

  have hpass : ((p-1)/2)^2 * (4*p+1) < 4 * measure p L (p-1) X h := by
    simpa only [measure, plane, cyclicFold, pow_mul, pow_two] using hcount
  exact of_measure _ _ _ _ _ _ hp hop H hr' hL hB hfold' hpass

def G (lo hi : ℕ) : Prop :=
  ∀ p : ℕ, lo ≤ p → p < hi → p.Prime → AtPrime p

lemma j {lo mid hi : ℕ} (ha : G lo mid) (hb : G mid hi) : G lo hi := by
  intro p hlo hhi hp
  rcases lt_or_ge p mid with h|h
  · exact ha p hlo h hp
  · exact hb p h hhi hp

def recordP (record : ℕ) : ℕ := record &&& (powTwo 18 - 1)

def recordCheck (record : ℕ) : Bool :=
  let p := recordP record
  let g := record >>> 18
  decide (2 < p) && verify p g 40 18 (orbitWord p g)

lemma recordCheck_sound (record : ℕ) (hp : (recordP record).Prime)
    (hc : recordCheck record = true) : AtPrime (recordP record) := by
  unfold recordCheck at hc
  dsimp only at hc
  rw [Bool.and_eq_true, decide_eq_true_eq] at hc
  have hop : Odd (recordP record) := Nat.odd_iff.mpr (hp.eq_two_or_odd.resolve_left (by omega))
  exact verify_sound _ _ _ _ _ hp hop hc.2

def covered (records : List ℕ) (p : ℕ) : Bool :=
  records.any (fun record => decide (p = recordP record))

lemma covered_sound (records : List ℕ) (p : ℕ) (hc : covered records p = true) :
    ∃ record ∈ records, p = recordP record := by
  rcases List.any_eq_true.mp hc with ⟨record, hr, he⟩
  exact ⟨record, hr, of_decide_eq_true he⟩

def coverageCheck (records : List ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | len + 1, lo =>
      (covered records lo || properFactorCheck lo lo.minFac) &&
        coverageCheck records len (lo + 1)

lemma coverageCheck_sound (records : List ℕ) (len lo : ℕ)
    (hc : coverageCheck records len lo = true) :
    ∀ p : ℕ, lo ≤ p → p < lo + len → p.Prime → covered records p = true := by
  induction len generalizing lo with
  | zero => intro p hlo hhi; omega
  | succ len ih =>
    simp only [coverageCheck, Bool.and_eq_true, Bool.or_eq_true] at hc
    intro p hlo hhi hp
    by_cases he : p = lo
    · subst p
      rcases hc.1 with hcovered | hfactor
      · exact hcovered
      · exact (prime_rejects_properFactor lo lo.minFac hp hfactor).elim
    · exact ih (lo + 1) hc.2 p (by omega) (by omega) hp

def blockCheck (records : List ℕ) (lo hi : ℕ) : Bool :=
  records.all recordCheck && coverageCheck records (hi - lo) lo

lemma b (records : List ℕ) {lo hi : ℕ}
    (hc : blockCheck records lo hi = true) : G lo hi := by
  rw [blockCheck, Bool.and_eq_true] at hc
  intro p hlo hhi hp
  have hcovered := coverageCheck_sound records (hi - lo) lo hc.2 p hlo (by omega) hp
  rcases covered_sound records p hcovered with ⟨record, hr, he⟩
  have hrecord := List.all_eq_true.mp hc.1 record hr
  subst p
  exact recordCheck_sound record hp hrecord


lemma close (h : G 3 250000) : OMA.R_Arxiv_2501_03234_conjecture_1_1_R3_H1_R1.H1 := by
  intro n hp hlt
  have t := h (2*n+1) (by have := hp.two_le; omega) hlt hp
  dsimp only [AtPrime] at t
  rw [show (2*n+1)/2=n by omega] at t
  exact_mod_cast t


def u0 : PLift (G 3 53) := ⟨b [524291,524293,786439,524299,524301,786449,524307,1310743,524317,786463,524325,1572905,786475,1310767] (by decide +kernel)⟩
def u1 : PLift (G 53 113) := ⟨b [524341,524347,524349,524355,1835079,1310793,786511,524371,786521,1310817,524389,1310823,524395,1572973] (by decide +kernel)⟩
def u2 : PLift (G 113 193) := ⟨b [786545,786559,524419,786569,524427,524437,1573015,1310877,524451,1310887,524461,524467,524469,4980927] (by decide +kernel)⟩
def u3 : PLift (G 193 271) := ⟨b [1310913,524485,786631,524499,786655,524515,1573093,786665,1835247,1835249,1573115,786689,1310983,524557] (by decide +kernel)⟩
def u4 : PLift (G 271 359) := ⟨b [1573135,1310997,786713,786715,524581,1311027,4456759,2621753,524605,786763,2621777,524635,524637,786785] (by decide +kernel)⟩
def u5 : PLift (G 359 443) := ⟨b [1835367,1573231,524661,524667,1311103,524677,1311117,786833,5505433,524707,524709,1835439,1311153,3932599] (by decide +kernel)⟩
def u6 : PLift (G 443 541) := ⟨b [524731,786881,3408329,524749,786895,524755,3408351,786919,524779,1835507,1311223,524797,786953,524811] (by decide +kernel)⟩
def u7 : PLift (G 541 619) := ⟨b [524829,524835,524845,524851,787001,787003,1311297,524875,787025,1835607,1835609,787039,524901,787049] (by decide +kernel)⟩
def u8 : PLift (G 619 719) := ⟨b [524907,787063,787073,2884227,1311367,524941,524947,524949,1311393,524965,1311403,787123,524989,524997] (by decide +kernel)⟩
def u9 : PLift (G 719 821) := ⟨b [2884303,1311447,1573597,787171,1311463,787183,525045,1573625,2884353,525061,525075,525085,787241,787243] (by decide +kernel)⟩
def u10 : PLift (G 821 911) := ⟨b [525109,787255,525115,525117,2884423,525141,787289,525147,1311583,525165,787313,525171,1311607,525195] (by decide +kernel)⟩
def u11 : PLift (G 911 1013) := ⟨b [4457359,1835927,787361,1311657,525229,525235,787385,1311687,1573835,787409,1311703,1573855,1836005,2884593] (by decide +kernel)⟩
def u12 : PLift (G 1013 1097) := ⟨b [787445,525307,2622461,3671047,1311753,787471,787481,1836059,525349,787495,1573933,787519,525379,1311813] (by decide +kernel)⟩
def u13 : PLift (G 1097 1213) := ⟨b [787529,1311823,525397,525405,525411,2884713,4457599,1311873,1311883,525459,1836189,525475,787625,2884785] (by decide +kernel)⟩
def u14 : PLift (G 1213 1301) := ⟨b [525501,787649,1311943,525517,787663,525525,1836257,525547,525565,787711,525571,1574153,525579,2622737] (by decide +kernel)⟩
def u15 : PLift (G 1301 1429) := ⟨b [525589,1574167,525595,3409191,3409193,787759,787793,1312087,525661,525669,3409271,787841,787855,525715] (by decide +kernel)⟩
def u16 : PLift (G 1429 1511) := ⟨b [1574293,787865,1836447,787879,525739,525741,787891,1574335,787913,525771,1312207,3671505,525781,525787] (by decide +kernel)⟩
def u17 : PLift (G 1511 1609) := ⟨b [2885095,525811,525819,1312263,525837,787985,4982295,787999,525859,788011,1312303,2885181,788033,1312327] (by decide +kernel)⟩
def u18 : PLift (G 1609 1721) := ⟨b [1836617,788045,525907,525909,788059,525925,2885241,788095,525955,525957,525981,788129,788131,788141] (by decide +kernel)⟩
def u19 : PLift (G 1721 1831) := ⟨b [788153,788155,526021,526029,526035,1836761,1574623,1312497,2623223,526075,1574653,2885385,1574675,1312543] (by decide +kernel)⟩
def u20 : PLift (G 1831 1949) := ⟨b [788263,1312567,526149,526155,3671887,2623313,526165,1574743,788321,526189,526195,788345,526219,1312653] (by decide +kernel)⟩
def u21 : PLift (G 1949 2053) := ⟨b [526237,788383,526261,526267,526275,1312713,526285,788431,1312723,788443,1312737,526315,526317,1837047] (by decide +kernel)⟩
def u22 : PLift (G 2053 2143) := ⟨b [526341,1312783,526357,788513,526371,1312807,1837097,526387,1837119,1312833,788561,526419,2623577,526429] (by decide +kernel)⟩
def u23 : PLift (G 2143 2273) := ⟨b [788575,788585,6031473,1837187,1312923,1312927,526501,526509,526525,788671,526531,1837259,526555,526557] (by decide +kernel)⟩
def u24 : PLift (G 2273 2377) := ⟨b [788705,1837289,4983023,526581,1313017,526597,788743,526621,526627,1837349,788779,3410223,526645,526659] (by decide +kernel)⟩
def u25 : PLift (G 2377 2473) := ⟨b [1313097,788813,1313103,526677,788825,2885983,1575275,788849,1313143,526725,1575305,1313167,526747,526755] (by decide +kernel)⟩
def u26 : PLift (G 2473 2617) := ⟨b [1313193,526765,788935,4458969,526819,526827,1313263,526837,1575415,526845,526867,1837599,1837601,789041] (by decide +kernel)⟩
def u27 : PLift (G 2617 2707) := ⟨b [1313337,526909,789065,789079,789089,526947,1313383,1837679,526965,526971,1313407,4983425,526981,526987] (by decide +kernel)⟩
def u28 : PLift (G 2707 2801) := ⟨b [526995,1837719,1313433,789151,789161,789163,527029,1575613,789185,789199,789209,527077,1575655,527085] (by decide +kernel)⟩
def u29 : PLift (G 2801 2917) := ⟨b [789233,527091,527107,1313553,527125,527131,527139,2886441,527149,1837887,1313607,789329,1313623,527197] (by decide +kernel)⟩
def u30 : PLift (G 2917 3041) := ⟨b [1313637,1313647,527227,3410825,527245,527251,789401,2624411,4459447,3673017,527299,527307,1313743,527325] (by decide +kernel)⟩
def u31 : PLift (G 3041 3181) := ⟨b [789473,2886633,1575925,527355,1575943,527371,789521,1575973,1838127,1838129,789569,789595,1313887,1838177] (by decide +kernel)⟩
def u32 : PLift (G 3181 3301) := ⟨b [1838189,527475,2886775,527491,789641,1313937,2624661,1576093,1576115,527541,789689,789691,789703,527587] (by decide +kernel)⟩
def u33 : PLift (G 3301 3391) := ⟨b [1576165,527595,2624753,1576183,527611,789761,789763,1314063,527635,2886943,5770529,527659,1314093,789821] (by decide +kernel)⟩
def u34 : PLift (G 3391 3527) := ⟨b [789823,1314127,527701,1314153,789881,1838465,527749,789895,527755,527757,527779,527787,1838519,527805] (by decide +kernel)⟩
def u35 : PLift (G 3527 3617) := ⟨b [1314247,4459977,527821,527827,1838549,527835,527845,789991,527859,527869,790015,790025,1314327,527901] (by decide +kernel)⟩
def u36 : PLift (G 3617 3727) := ⟨b [790049,1314343,3935791,527925,527931,527947,3411543,1314393,527965,527979,1314417,527989,527997,1838727] (by decide +kernel)⟩
def u37 : PLift (G 3727 3851) := ⟨b [790159,528021,1838747,790193,1314487,1838777,528067,1314513,528085,528091,790253,790255,790265,1314567] (by decide +kernel)⟩
def u38 : PLift (G 3851 3947) := ⟨b [528139,528141,1314583,528165,3411753,2887473,528195,3411783,528205,790351,528211,790361,528219,790375] (by decide +kernel)⟩
def u39 : PLift (G 3947 4079) := ⟨b [528235,1576831,528277,790433,528291,1314727,528301,528307,528309,790459,790481,2625491,1314777,790505] (by decide +kernel)⟩
def u40 : PLift (G 4079 4211) := ⟨b [2887663,528379,528381,528387,3149839,1314847,3412001,528421,528427,1314873,528445,790591,1314897,2887785] (by decide +kernel)⟩
def u41 : PLift (G 4211 4297) := ⟨b [1577075,790649,528507,528517,790663,790673,528531,528541,528547,528549,1839279,1314993,528571,790721] (by decide +kernel)⟩
def u42 : PLift (G 4297 4447) := ⟨b [1315017,790759,790769,2625779,528637,528645,528651,528661,3674407,528685,790841,790853,790855,5509465] (by decide +kernel)⟩
def u43 : PLift (G 4447 4561) := ⟨b [790879,528739,790889,1315183,790913,528771,528781,528795,1839521,528805,790951,1315243,528835,1577413] (by decide +kernel)⟩
def u44 : PLift (G 4561 4673) := ⟨b [2888145,790999,1315303,2888175,1315317,528891,528909,528925,791071,1315363,791081,791083,3936817,791095] (by decide +kernel)⟩
def u45 : PLift (G 4673 4799) := ⟨b [791105,2888263,528979,1315423,1577585,529011,4461177,1315453,4985487,791191,1577647,529075,529077,791225] (by decide +kernel)⟩
def u46 : PLift (G 4799 4937) := ⟨b [1839807,1839809,529101,791249,791263,2888445,2888455,529165,791321,791335,1577773,3412791,1577795,529221] (by decide +kernel)⟩
def u47 : PLift (G 4937 5023) := ⟨b [791369,1839951,1577815,529245,1315687,2888553,529261,529275,1315713,791431,529291,791441,529299,791453] (by decide +kernel)⟩
def u48 : PLift (G 5023 5167) := ⟨b [791455,2888623,529339,529347,529365,791513,1315807,529387,1577965,529395,4985849,791551,529435,1315873] (by decide +kernel)⟩
def u49 : PLift (G 5167 5297) := ⟨b [1578031,529459,529467,529477,1840205,4461657,529515,1840239,2626673,791669,529549,791705,1840287,1840289] (by decide +kernel)⟩
def u50 : PLift (G 5297 5419) := ⟨b [791729,1316023,529597,1316043,529621,791779,2888935,791813,529675,791825,1840407,791839,1316133,791849] (by decide +kernel)⟩
def u51 : PLift (G 5419 5521) := ⟨b [791851,791863,1316157,791873,529731,1840457,1840479,529765,791911,529771,529789,791935,529795,3413391] (by decide +kernel)⟩
def u52 : PLift (G 5521 5653) := ⟨b [2889105,1316247,2626971,529845,529851,3413441,529861,1578445,2889175,1316343,1840647,3675657,792079,529939] (by decide +kernel)⟩
def u53 : PLift (G 5653 5779) := ⟨b [1316373,792089,529947,792101,529971,2889273,529981,529989,4986447,530005,1316457,530029,2627183,530037] (by decide +kernel)⟩
def u54 : PLift (G 5779 5867) := ⟨b [530067,1840791,1578655,792233,1316527,530101,1578685,530115,1578703,530131,792281,530139,1840865,792293] (by decide +kernel)⟩
def u55 : PLift (G 5867 6029) := ⟨b [1316587,530157,2889463,8132345,792329,1316623,530211,1316647,530227,1840961,792413,530275,792439,530299] (by decide +kernel)⟩
def u56 : PLift (G 6029 6133) := ⟨b [530317,1316757,1316763,1316767,530341,530355,2627513,4462527,792521,1841099,530389,792545,1841129,530419] (by decide +kernel)⟩
def u57 : PLift (G 6133 6263) := ⟨b [1316853,1316863,792583,792595,530461,530485,792631,530491,530499,1316937,792653,530517,1316967,792689] (by decide +kernel)⟩
def u58 : PLift (G 6263 6359) := ⟨b [1316983,530557,2889855,530565,1841295,530587,2627741,1841319,530605,530611,792761,2627777,792775,792785] (by decide +kernel)⟩
def u59 : PLift (G 6359 6491) := ⟨b [3414231,4987097,792799,530661,530667,530677,530685,1579285,792859,792881,792883,530757,792905,1841489] (by decide +kernel)⟩
def u60 : PLift (G 6491 6637) := ⟨b [530779,1579385,1841537,530835,4462999,2627993,1317283,793001,793003,1317297,3676597,3414471,793039,530907] (by decide +kernel)⟩
def u61 : PLift (G 6637 6761) := ⟨b [530925,530941,530947,1579525,1317393,1841687,793121,530979,530989,1317423,530997,2890303,531021,793169] (by decide +kernel)⟩
def u62 : PLift (G 6761 6869) := ⟨b [793193,531051,531067,531069,1841799,2628233,531091,793255,531115,531117,793265,5774009,793289,1317583] (by decide +kernel)⟩
def u63 : PLift (G 6869 6983) := ⟨b [531157,793303,531171,531187,531195,1841919,531205,531235,531237,1841967,3414833,1317687,531259,793409] (by decide +kernel)⟩
def u64 : PLift (G 6983 7121) := ⟨b [1317703,1579855,1317717,793433,531301,531307,531315,793471,531331,1317777,531357,1842087,1317823,531397] (by decide +kernel)⟩
def u65 : PLift (G 7121 7243) := ⟨b [793553,1317847,1842137,1842159,793591,2628617,531475,793625,793639,531499,1317933,531507,531517,531525] (by decide +kernel)⟩
def u66 : PLift (G 7243 7411) := ⟨b [531531,1317967,531541,531571,1318017,531595,1580173,1842329,531619,1580197,531637,1580215,1842377,1318113] (by decide +kernel)⟩
def u67 : PLift (G 7411 7529) := ⟨b [531699,1318137,793865,531739,793889,531747,531765,1580345,1318207,1842497,531787,531795,531805,531811] (by decide +kernel)⟩
def u68 : PLift (G 7529 7621) := ⟨b [793961,1842545,531829,531835,531837,3415431,3415433,531861,794009,1318303,531877,1580455,531891,1318327] (by decide +kernel)⟩
def u69 : PLift (G 7621 7741) := ⟨b [531909,1842647,531931,794081,531957,794105,4464129,1580551,531979,794131,1318423,532005,794155,1318447] (by decide +kernel)⟩
def u70 : PLift (G 7741 7879) := ⟨b [1842749,2629193,532045,794191,532077,794225,794249,1318543,532117,3153569,532141,794299,1318593,532165] (by decide +kernel)⟩
def u71 : PLift (G 7879 8017) := ⟨b [794311,532171,532189,532195,1842927,794359,532221,794369,532237,1580815,1318683,1318713,794441,3678027] (by decide +kernel)⟩
def u72 : PLift (G 8017 8161) := ⟨b [1318737,2891623,532341,794491,532357,794513,1318807,4464537,532381,1580965,2891695,532405,532411,532435] (by decide +kernel)⟩
def u73 : PLift (G 8161 8273) := ⟨b [1843169,794599,532459,532467,4464639,1843217,532507,532509,2891815,2629673,532525,532531,794695,532557] (by decide +kernel)⟩
def u74 : PLift (G 8273 8419) := ⟨b [794705,794719,532579,532581,794729,794743,1581181,1843337,1319073,532651,794801,1319097,532675,1581253] (by decide +kernel)⟩
def u75 : PLift (G 8419 8543) := ⟨b [794851,1319143,532717,794863,532731,1319167,1581325,532755,1843509,1319233,3416393,1319247,794969,532827] (by decide +kernel)⟩
def u76 : PLift (G 8543 8677) := ⟨b [1319263,532851,532861,1581445,532885,795031,795041,795055,532915,1581493,4465089,795079,1319383,532957] (by decide +kernel)⟩
def u77 : PLift (G 8677 8779) := ⟨b [532965,3940841,3416561,532981,532987,1319427,1319433,795151,533019,1319457,533029,533035,795185,6038073] (by decide +kernel)⟩
def u78 : PLift (G 8779 8893) := ⟨b [2892363,1319503,533091,1319527,533107,533109,1843839,533125,795271,795281,533149,795295,533155,795319] (by decide +kernel)⟩
def u79 : PLift (G 8893 9029) := ⟨b [1319613,533211,2892513,533221,1581805,3416823,533251,795401,533259,1844007,1844009,795439,533299,1319733] (by decide +kernel)⟩
def u80 : PLift (G 9029 9161) := ⟨b [533317,795473,795475,1844057,533347,795499,795523,1581967,2630549,795559,1581997,795569,795583,1582021] (by decide +kernel)⟩
def u81 : PLift (G 9161 9283) := ⟨b [795593,533461,533469,795619,795631,533491,795641,533509,533515,4989975,3417113,795689,1319997,795713] (by decide +kernel)⟩
def u82 : PLift (G 9283 9413) := ⟨b [533571,533581,1844319,795751,533611,1320057,533629,1320063,533637,533659,795809,795823,533685,795835] (by decide +kernel)⟩
def u83 : PLift (G 9413 9511) := ⟨b [795845,533707,533709,1844439,1320153,533725,5776607,795893,795895,533755,795905,1844487,533779,795929] (by decide +kernel)⟩
def u84 : PLift (G 9511 9649) := ⟨b [795943,795953,533821,533827,533835,2893135,533875,3417473,533901,533907,1320343,533917,796063,533931] (by decide +kernel)⟩
def u85 : PLift (G 9649 9781) := ⟨b [1844657,533949,533965,796111,796121,2631137,4466167,1844729,534021,796171,1320463,534037,1320487,3417641] (by decide +kernel)⟩
def u86 : PLift (G 9781 9887) := ⟨b [1582645,796219,2893375,534091,796243,1320537,2631269,796265,1844847,534139,1320577,534147,796303,534171] (by decide +kernel)⟩
def u87 : PLift (G 9887 10061) := ⟨b [1320607,534189,534195,534211,796361,2631371,534229,534237,796399,2893557,1320727,2893593,534325,796471] (by decide +kernel)⟩
def u88 : PLift (G 10061 10163) := ⟨b [796493,534355,534357,2893663,534379,534381,534387,1320823,3155839,534421,534427,534429,1845159,796591] (by decide +kernel)⟩
def u89 : PLift (G 10163 10289) := ⟨b [534451,796601,1845185,534469,796625,1583075,1320943,1845251,1320967,534541,534547,534555,1845279,2631713] (by decide +kernel)⟩
def u90 : PLift (G 10289 10429) := ⟨b [796721,534589,796735,796745,1845329,534619,1321053,796769,1321063,534645,3418241,4991127,1583263,534715] (by decide +kernel)⟩
def u91 : PLift (G 10429 10567) := ⟨b [1845437,796865,1321173,796889,534747,1321183,534765,1321207,534787,534789,1845521,796961,796963,6039871] (by decide +kernel)⟩
def u92 : PLift (G 10567 10691) := ⟨b [1583431,534877,1321317,797033,1321327,534901,1321347,2894215,1583503,1845659,1845665,797095,534955,1321407] (by decide +kernel)⟩
def u93 : PLift (G 10691 10847) := ⟨b [534979,534997,797143,535011,1845737,535021,1583603,2894337,797203,2632221,535077,4991535,1845839,535125] (by decide +kernel)⟩
def u94 : PLift (G 10847 10973) := ⟨b [1321567,535141,535147,535149,535155,535171,797321,535179,797335,535197,797369,797371,535237,1321677] (by decide +kernel)⟩
def u95 : PLift (G 10973 11113) := ⟨b [535261,535267,535275,1846001,535291,535315,797479,797489,2632499,535357,797503,535371,1321807,535381] (by decide +kernel)⟩
def u96 : PLift (G 11113 11251) := ⟨b [3418985,797549,797551,535419,2632589,1846167,1846169,535459,1321893,797609,535485,535501,797671,1321963] (by decide +kernel)⟩
def u97 : PLift (G 11251 11383) := ⟨b [3419123,2632697,535549,797705,1846287,797719,797731,797743,535605,797753,1846337,1846359,1846361,797801] (by decide +kernel)⟩
def u98 : PLift (G 11383 11503) := ⟨b [1322103,797825,2894983,1846419,1322143,535725,535731,1322167,1322187,2895055,535771,797921,797923,1846505] (by decide +kernel)⟩
def u99 : PLift (G 11503 11681) := ⟨b [797935,1846527,1322247,535837,1846559,535867,535875,1322313,798029,2633057,535909,798065,798089,535965] (by decide +kernel)⟩
def u100 : PLift (G 11681 11813) := ⟨b [798113,1846697,535987,1584565,536005,1584583,798163,798175,798209,536067,1322503,536077,798233,1322527] (by decide +kernel)⟩
def u101 : PLift (G 11813 11933) := ⟨b [536101,536109,536115,1846839,1322553,798271,798295,536155,798319,798329,1322623,536197,1322643,1322647] (by decide +kernel)⟩
def u102 : PLift (G 11933 12049) := ⟨b [536221,536227,2633381,1322673,798391,798401,2633411,536269,536275,3419879,536299,1322757,798473,536331] (by decide +kernel)⟩
def u103 : PLift (G 12049 12197) := ⟨b [3419921,2895655,1847081,1322817,798533,536395,1584973,798545,1847127,2633583,536437,536445,798593,1322883] (by decide +kernel)⟩
def u104 : PLift (G 12197 12323) := ⟨b [536485,536491,536499,536515,3420111,1847249,536539,536541,1322983,536557,536565,798713,2895873,536589] (by decide +kernel)⟩
def u105 : PLift (G 12323 12451) := ⟨b [536611,798761,1847351,536635,536661,1585241,536667,6828135,798833,1847417,536701,1847429,3420305,536725] (by decide +kernel)⟩
def u106 : PLift (G 12451 12553) := ⟨b [798883,2633897,798905,6041791,798919,536779,798929,1323223,798943,1585381,1323247,536827,3682557,536835] (by decide +kernel)⟩
def u107 : PLift (G 12553 12671) := ⟨b [1323273,799001,2634017,1323303,536877,2896185,536899,536901,536907,536925,799073,1323367,536941,536947] (by decide +kernel)⟩
def u108 : PLift (G 12671 12821) := ⟨b [3682687,799121,1847705,799135,799145,3420593,537027,1323463,537045,537051,537069,1847799,3420671,799241] (by decide +kernel)⟩
def u109 : PLift (G 12821 12953) := ⟨b [537109,799255,537117,5517865,1323573,3420761,799325,537187,537195,6042223,537205,1585783,537211,537229] (by decide +kernel)⟩
def u110 : PLift (G 12953 13063) := ⟨b [799385,1847967,799399,3682989,537267,1323703,799433,1323723,1323727,1848017,1323753,537325,537331,799481] (by decide +kernel)⟩
def u111 : PLift (G 13063 13187) := ⟨b [1323783,1585957,799531,1323823,537397,1848129,1323847,537435,3421023,799591,537451,2896755,1323897,799615] (by decide +kernel)⟩
def u112 : PLift (G 13187 13337) := ⟨b [537475,799649,799651,537517,799673,1848257,1586123,799699,537579,1324017,1586173,799745,799759,537619] (by decide +kernel)⟩
def u113 : PLift (G 13337 13477) := ⟨b [799769,537627,1324087,2634821,537685,799831,537699,1324137,2634861,2897025,537739,799889,1324183,537757] (by decide +kernel)⟩
def u114 : PLift (G 13477 13633) := ⟨b [537765,1324207,1586363,1324233,537811,1848545,799985,799999,800009,800023,1324317,537901,537907,537915] (by decide +kernel)⟩
def u115 : PLift (G 13633 13751) := ⟨b [1324353,800081,1586533,1848687,5780849,800119,537979,1586557,800129,537997,1586575,800153,538011,6043041] (by decide +kernel)⟩
def u116 : PLift (G 13751 13879) := ⟨b [2897335,538045,1586623,538051,1848789,1848797,1848807,1324527,538117,1586695,1586705,538147,1324593,538165] (by decide +kernel)⟩
def u117 : PLift (G 13879 14011) := ⟨b [1586743,538171,538189,800335,538195,800345,1848929,538219,538221,800395,1324687,538285,800431,800441] (by decide +kernel)⟩
def u118 : PLift (G 14011 14173) := ⟨b [538299,1586893,800465,538339,800489,1849079,800513,800515,1324807,538395,800575,1587013,800585,3422031] (by decide +kernel)⟩
def u119 : PLift (G 14173 14341) := ⟨b [538461,800609,2897781,1324927,538509,538531,800681,800683,4995017,1587157,1325023,800753,1325043,1325047] (by decide +kernel)⟩
def u120 : PLift (G 14341 14461) := ⟨b [538629,800779,800801,538675,538677,2897985,4995143,538699,538707,1325143,800863,1325157,1325167,5781617] (by decide +kernel)⟩
def u121 : PLift (G 14461 14593) := ⟨b [538749,800911,800921,800935,3422391,538821,800969,1325263,538837,800983,538845,1587425,800995,2898175] (by decide +kernel)⟩
def u122 : PLift (G 14593 14731) := ⟨b [1325313,538909,538915,538917,801065,2898223,538941,801089,538957,801115,538987,1325433,539005,539011] (by decide +kernel)⟩
def u123 : PLift (G 14731 14831) := ⟨b [2636171,2636177,539029,539035,801185,4471207,801199,539059,801211,1325503,539085,539101,539109,539115] (by decide +kernel)⟩
def u124 : PLift (G 14831 14957) := ⟨b [2898415,539131,539139,539155,539157,1849887,801319,539179,801329,539211,1849937,539227,539235,4995687] (by decide +kernel)⟩
def u125 : PLift (G 14957 15121) := ⟨b [539245,801401,801415,539301,801449,801463,539341,539349,1325793,539365,539371,539379,539389,539395] (by decide +kernel)⟩
def u126 : PLift (G 15121 15259) := ⟨b [2898705,539419,801569,539427,539437,801593,539461,539475,1325913,1588063,2636657,539515,801665,2898825] (by decide +kernel)⟩
def u127 : PLift (G 15259 15359) := ⟨b [539547,1325983,539557,2898855,1588141,1326007,2898873,539587,801739,1326033,801751,801761,539619,539637] (by decide +kernel)⟩
def u128 : PLift (G 15359 15473) := ⟨b [2898943,1850369,539661,801809,1326103,3161119,1588265,539701,539715,801871,539731,801883,539749,1326187] (by decide +kernel)⟩
def u129 : PLift (G 15473 15629) := ⟨b [801905,1326213,801929,801943,1326247,1588405,1850559,801991,802001,539869,1326303,6044913,802039,1850627] (by decide +kernel)⟩
def u130 : PLift (G 15629 15739) := ⟨b [539917,802073,1326363,1326367,2899233,539949,539955,3423543,2899263,539971,802159,540019,1588597,802169] (by decide +kernel)⟩
def u131 : PLift (G 15739 15881) := ⟨b [540027,540037,802193,1326487,540061,540075,7617967,540085,540091,802241,1326537,802255,540147,1326597] (by decide +kernel)⟩
def u132 : PLift (G 15881 16007) := ⟨b [802313,1326607,5520913,2637341,540195,1326633,1588783,540211,1850945,2899543,540259,1850981,3161719,802433] (by decide +kernel)⟩
def u133 : PLift (G 16007 16139) := ⟨b [1326727,1326753,1851065,3161789,1326783,540355,540357,802505,1326807,1588955,802529,1326823,1851119,1326847] (by decide +kernel)⟩
def u134 : PLift (G 16139 16301) := ⟨b [540427,1589005,802615,540475,540477,1326913,802649,1326943,540517,802663,4472697,540541,802699,1851281] (by decide +kernel)⟩
def u135 : PLift (G 16301 16447) := ⟨b [540589,1851327,540621,540627,540637,802793,540651,1851377,540669,802843,2637857,540709,540715,802865] (by decide +kernel)⟩
def u136 : PLift (G 16447 16603) := ⟨b [802879,1851459,540741,540765,1589345,1327207,540781,802951,802961,540835,802985,1851569,802999,540861] (by decide +kernel)⟩
def u137 : PLift (G 16603 16729) := ⟨b [540891,1327327,540907,4997367,3948793,803081,540939,1327377,2638101,803105,1589555,540981,803131,1327423] (by decide +kernel)⟩
def u138 : PLift (G 16729 16889) := ⟨b [3424601,1589605,541035,803191,541051,541075,1851819,1327543,541117,1589695,541131,4473319,803311,541171] (by decide +kernel)⟩
def u139 : PLift (G 16889 17021) := ⟨b [803321,541189,803335,4473369,1589791,541219,803369,1327663,541251,541267,541269,803419,2638433,541299] (by decide +kernel)⟩
def u140 : PLift (G 17021 17159) := ⟨b [541309,541315,2638469,803465,1852049,803479,541341,541365,541381,541387,803539,803549,541411,1327857] (by decide +kernel)⟩
def u141 : PLift (G 17159 17317) := ⟨b [1852167,803599,1327903,541477,803623,541491,1327927,3687225,3425103,1590103,1327977,1590155,1852301,541587] (by decide +kernel)⟩
def u142 : PLift (G 17317 17419) := ⟨b [541605,803753,1328047,541621,1590205,2900935,803791,1852385,1328103,541675,541677,803825,2900985,803849] (by decide +kernel)⟩
def u143 : PLift (G 17419 17551) := ⟨b [803851,803863,541731,3687465,803899,2901055,541765,541771,803921,803923,1328217,541797,3425391,803971] (by decide +kernel)⟩
def u144 : PLift (G 17551 17683) := ⟨b [803983,2901153,541861,541867,2639021,541885,1590463,804041,804055,541915,804089,804091,541957,804113] (by decide +kernel)⟩
def u145 : PLift (G 17683 17839) := ⟨b [1328403,804139,1852721,804161,1852745,542035,542037,4998497,1328503,542077,804223,1328527,542115,542125] (by decide +kernel)⟩
def u146 : PLift (G 17839 17971) := ⟨b [1590703,542139,1590727,1852889,542179,1328623,542197,804343,804353,542211,2901513,542227,542245,1590823] (by decide +kernel)⟩
def u147 : PLift (G 17971 18097) := ⟨b [804403,1328697,542269,1328707,542277,542301,804473,542331,1328767,3425921,542347,1590925,542365,804521] (by decide +kernel)⟩
def u148 : PLift (G 18097 18223) := ⟨b [1328817,4474567,6047433,804559,1853139,1328853,1328863,542437,2901753,542469,7620367,2901783,1853219,1853225] (by decide +kernel)⟩
def u149 : PLift (G 18223 18341) := ⟨b [804655,542517,804665,542539,1328973,1328977,542557,1329007,3426161,1591165,2901891,3426183,2639753,804761] (by decide +kernel)⟩
def u150 : PLift (G 18341 18461) := ⟨b [804773,804785,804799,2901955,804811,1591261,804833,542701,542715,1329153,804871,542731,804883,1329177] (by decide +kernel)⟩
def u151 : PLift (G 18461 18637) := ⟨b [542749,3426353,542781,1329223,1591381,804953,804955,1591403,1591405,1329273,805015,542875,805025,805049] (by decide +kernel)⟩
def u152 : PLift (G 18637 18793) := ⟨b [542925,2640101,1853679,1591543,805123,542989,805145,1853727,543019,1329463,543037,543045,543061,543075] (by decide +kernel)⟩
def u153 : PLift (G 18793 18979) := ⟨b [1329513,805229,1329523,1853847,543147,543157,543187,3688927,1853921,543205,805351,543235,3426831,543261] (by decide +kernel)⟩
def u154 : PLift (G 18979 19141) := ⟨b [543267,805433,6048321,543301,2902615,543325,543339,543357,805505,1854087,4475529,4999823,1591985,543427] (by decide +kernel)⟩
def u155 : PLift (G 19141 19273) := ⟨b [543429,543445,543451,543469,805615,1329927,1592075,1329933,543507,1592095,543525,1854257,543547,805699] (by decide +kernel)⟩
def u156 : PLift (G 19273 19423) := ⟨b [1329993,805721,543589,1592173,2902903,543621,543661,543667,1854389,543675,2902975,543691,1330137,805853] (by decide +kernel)⟩
def u157 : PLift (G 19423 19507) := ⟨b [805855,543715,1592293,805865,3427313,805879,805889,1330183,543757,2903055,1592341,543771,5000225,543789] (by decide +kernel)⟩
def u158 : PLift (G 19507 19687) := ⟨b [543795,3427403,543829,805975,805985,3427431,543859,806009,1330303,543885,543891,3427481,543949,2903265] (by decide +kernel)⟩
def u159 : PLift (G 19687 19813) := ⟨b [1330407,806129,1854707,543997,544005,1330447,544027,1854759,1330473,806191,544051,2903361,806225,3427673] (by decide +kernel)⟩
def u160 : PLift (G 19813 19961) := ⟨b [544101,806251,806273,5000579,544141,2903445,544155,806321,544179,806345,1854927,1592791,806369,544237] (by decide +kernel)⟩
def u161 : PLift (G 19961 20071) := ⟨b [1592825,544251,544261,544267,2903575,2641433,544285,3165739,806453,806455,544317,806479,544339,1330783] (by decide +kernel)⟩
def u162 : PLift (G 20071 20183) := ⟨b [806503,1855097,1592965,544395,2641553,544405,544411,806561,1330863,1593011,544437,3428033,544461,806609] (by decide +kernel)⟩
def u163 : PLift (G 20183 20347) := ⟨b [1330903,1593065,544507,7622407,1330953,806681,544549,544557,1331007,806729,544611,1331047,806765,544629] (by decide +kernel)⟩
def u164 : PLift (G 20347 20479) := ⟨b [806779,1331073,544645,2903943,806801,1593253,806825,1855407,1331127,1593275,806863,806873,544731,544765] (by decide +kernel)⟩
def u165 : PLift (G 20479 20639) := ⟨b [806911,1331203,544795,544797,2904105,544821,1331263,544837,806983,806995,1331313,807031,544899,544915] (by decide +kernel)⟩
def u166 : PLift (G 20639 20771) := ⟨b [2904223,1855649,1331383,807113,544981,1331427,545005,807151,545019,1331463,1331467,545037,807185,1855767] (by decide +kernel)⟩
def u167 : PLift (G 20771 20929) := ⟨b [545059,545061,545077,1331527,1855817,807281,2642297,807305,2904463,807319,807329,545187,1331623,807353] (by decide +kernel)⟩
def u168 : PLift (G 20929 21059) := ⟨b [1855937,545227,807379,1855967,545251,545269,807415,2904585,545299,545301,807449,545307,1331743,3166759] (by decide +kernel)⟩
def u169 : PLift (G 21059 21187) := ⟨b [545347,1856069,545355,807521,545389,545395,5001857,545427,2642583,807581,545445,545451,3429041,545467] (by decide +kernel)⟩
def u170 : PLift (G 21187 21341) := ⟨b [545475,1856199,2904777,545499,545509,545515,807679,545557,1594141,2904867,1332033,545605,3691335,1332043] (by decide +kernel)⟩
def u171 : PLift (G 21341 21491) := ⟨b [545629,545635,807809,545667,1332103,1594255,545685,807833,1332127,545707,1332153,545755,3429353,807919] (by decide +kernel)⟩
def u172 : PLift (G 21491 21589) := ⟨b [545779,545781,807931,1332223,1332237,807953,545811,2905113,545845,3953719,545851,808001,1332297,545875] (by decide +kernel)⟩
def u173 : PLift (G 21589 21737) := ⟨b [545877,1856607,1856609,545899,545901,808049,1332367,3691665,545949,2643113,545971,545989,808145,808159] (by decide +kernel)⟩
def u174 : PLift (G 21737 21859) := ⟨b [1594601,546027,808183,1332477,1332487,546061,6051099,1856807,546091,1856825,546109,2905423,2905425,1594715] (by decide +kernel)⟩
def u175 : PLift (G 21859 22013) := ⟨b [546147,1332583,1594735,808313,546181,3429783,808361,1856945,1332663,4478409,808409,808423,1857005,546291] (by decide +kernel)⟩
def u176 : PLift (G 22013 22123) := ⟨b [546301,808459,1857039,546325,1594903,808483,1332783,546355,808505,1857087,546379,1594957,546397,1594975] (by decide +kernel)⟩
def u177 : PLift (G 22123 22273) := ⟨b [546411,5002865,546421,1332867,1332873,546445,1595023,546459,546477,808625,546517,1332967,546547,1857279] (by decide +kernel)⟩
def u178 : PLift (G 22273 22409) := ⟨b [1332993,546565,808711,546571,808723,1595167,546595,1333063,546637,1333087,2905953,2643821,3430263,546685] (by decide +kernel)⟩
def u179 : PLift (G 22409 22567) := ⟨b [808841,808865,3692457,808879,1333173,546757,808913,546771,546789,2906095,546819,808973,808975,546837] (by decide +kernel)⟩
def u180 : PLift (G 22567 22699) := ⟨b [808999,1595435,1595437,546901,546907,546909,546925,1595503,546931,809083,546957,3430551,546979,809129] (by decide +kernel)⟩
def u181 : PLift (G 22699 22817) := ⟨b [3168427,546997,547005,809153,1333447,547027,1857749,5527775,809201,1857785,809215,547075,809239,1595675] (by decide +kernel)⟩
def u182 : PLift (G 22817 22993) := ⟨b [809249,547141,547147,547149,1857879,547165,547189,1333627,1857929,809369,1333663,1595825,809395,547261] (by decide +kernel)⟩
def u183 : PLift (G 22993 23081) := ⟨b [1333713,547291,1858019,1333737,547309,547315,547317,1858047,2906625,547341,1333777,809491,1333783,809503] (by decide +kernel)⟩
def u184 : PLift (G 23081 23227) := ⟨b [809513,1333807,547387,547405,809563,1333863,2906743,809599,1333893,547477,547485,809633,809635,8149673] (by decide +kernel)⟩
def u185 : PLift (G 23227 23371) := ⟨b [809659,547539,1596133,1858287,1596155,1334013,809729,809743,809753,1334047,547621,547627,547645,809801] (by decide +kernel)⟩
def u186 : PLift (G 23371 23561) := ⟨b [547659,4479847,809849,809863,1334167,547747,1334193,1334217,547797,547819,809969,547827,547837,1334277] (by decide +kernel)⟩
def u187 : PLift (G 23561 23671) := ⟨b [809993,547851,1334287,1596445,1334313,810031,547891,1596473,1596487,547915,547917,1334353,1334383,547957] (by decide +kernel)⟩
def u188 : PLift (G 23671 23813) := ⟨b [810103,1334397,1334407,2907273,1596583,548029,810175,548035,810185,1858769,810199,1334493,548077,810233] (by decide +kernel)⟩
def u189 : PLift (G 23813 23917) := ⟨b [548101,548107,548115,2907415,1334553,1334577,548157,810305,1858887,810319,1334613,548187,548197,1596775] (by decide +kernel)⟩
def u190 : PLift (G 23917 24061) := ⟨b [548205,1858937,548245,2645411,1334697,810413,810425,3694017,4480455,548307,1334743,548317,548331,5004785] (by decide +kernel)⟩
def u191 : PLift (G 24061 24169) := ⟨b [2645501,2907655,548365,548371,1859099,1334817,1334823,548395,548397,810545,3431993,1596997,810569,1597015] (by decide +kernel)⟩
def u192 : PLift (G 24169 24359) := ⟨b [2907753,548467,4480629,548485,548491,810655,548517,3432111,810679,1597115,810713,548605,810761,1335057] (by decide +kernel)⟩
def u193 : PLift (G 24359 24499) := ⟨b [2907943,548659,1859381,548667,810823,1335127,548701,548707,1859429,1597303,548731,3694485,810905,2908065] (by decide +kernel)⟩
def u194 : PLift (G 24499 24677) := ⟨b [548787,548797,1335237,1335247,548821,548835,1859559,1859579,811025,3432483,1335343,811063,548947,2908255] (by decide +kernel)⟩
def u195 : PLift (G 24677 24841) := ⟨b [548965,548971,548979,1335417,548997,549021,549037,549051,1335487,549069,1335513,1597663,1597673,549109] (by decide +kernel)⟩
def u196 : PLift (G 24841 24977) := ⟨b [3694857,811279,549139,549147,1335597,2908473,549195,549205,811351,549211,1335663,811385,811399,549259] (by decide +kernel)⟩
def u197 : PLift (G 24977 25127) := ⟨b [811409,549267,549277,549301,3432903,1335753,549325,1335777,811505,811519,811529,811543,1335837,811553] (by decide +kernel)⟩
def u198 : PLift (G 25127 25261) := ⟨b [1335847,549435,2646593,549451,811601,811603,1335903,549477,549507,549517,549525,549531,1335967,549541] (by decide +kernel)⟩
def u199 : PLift (G 25261 25411) := ⟨b [1860269,811733,811735,549595,3433181,5006057,811771,1336063,549637,549645,1336087,549661,1860399,811841] (by decide +kernel)⟩
def u200 : PLift (G 25411 25579) := ⟨b [1860419,811855,1860447,811879,549741,811889,1336183,549757,1598335,549811,2646977,549829,2909145,812009] (by decide +kernel)⟩
def u201 : PLift (G 25579 25693) := ⟨b [549867,1336303,549877,812033,549891,1860617,2647061,1336353,812071,549931,1336377,549955,812105,2909263] (by decide +kernel)⟩
def u202 : PLift (G 25693 25847) := ⟨b [549981,1336423,550005,550021,1598605,550035,812191,1336483,550059,812225,1860807,1860809,812251,812273] (by decide +kernel)⟩
def u203 : PLift (G 25847 25981) := ⟨b [1336567,1860857,550155,2647313,812321,1336623,812345,2909503,550219,550221,812371,1336663,812383,1860977] (by decide +kernel)⟩
def u204 : PLift (G 25981 26119) := ⟨b [2909565,550285,1861007,550291,1336737,550309,1598893,3433913,550341,1861091,550387,550395,1861119,1861121] (by decide +kernel)⟩
def u205 : PLift (G 26119 26261) := ⟨b [812551,550429,812585,3434033,550459,812609,1336903,550477,812635,2909793,812659,550525,812681,550539] (by decide +kernel)⟩
def u206 : PLift (G 26261 26399) := ⟨b [550549,812695,550555,1599157,812729,550597,1599181,812753,550627,812779,550645,812803,550675,812825] (by decide +kernel)⟩
def u207 : PLift (G 26399 26557) := ⟨b [1861407,1337127,812849,1337143,812863,1337157,1861457,550747,812911,812921,1337217,550789,812945,550827] (by decide +kernel)⟩
def u208 : PLift (G 26557 26699) := ⟨b [550845,812993,550861,5793759,550885,550915,813065,1861649,813079,550957,1599545,550971,1337407,550981] (by decide +kernel)⟩
def u209 : PLift (G 26699 26821) := ⟨b [550987,5793869,2910295,2648153,551005,551011,813161,813163,2648177,3434631,813209,1337503,813233,551101] (by decide +kernel)⟩
def u210 : PLift (G 26821 26951) := ⟨b [551109,1337553,813271,813281,551149,1337583,3434751,2910465,1599755,1337613,1337623,3434793,1337647,551235] (by decide +kernel)⟩
def u211 : PLift (G 26951 27077) := ⟨b [1861959,1861961,1599823,813413,551275,813425,551299,1337737,1599895,551331,551347,551349,551355,1337793] (by decide +kernel)⟩
def u212 : PLift (G 27077 27259) := ⟨b [551365,551379,813535,551395,1862117,813559,1337863,551467,6842935,551485,2648651,1862247,4483689,551541] (by decide +kernel)⟩
def u213 : PLift (G 27259 27431) := ⟨b [551547,1600135,1600141,1600145,1338003,551587,813761,1338057,1862369,813799,551685,1338127,3435281,1338147] (by decide +kernel)⟩
def u214 : PLift (G 27431 27583) := ⟨b [4483879,551725,813881,1862465,1862487,1862489,813919,551797,1338247,1862537,551827,5008277,4483999,551869] (by decide +kernel)⟩
def u215 : PLift (G 27583 27743) := ⟨b [814015,551899,814049,1600495,1338367,551941,2911257,814121,814123,1338417,551989,552021,814169,814171] (by decide +kernel)⟩
def u216 : PLift (G 27743 27827) := ⟨b [1338463,814181,814183,814195,1338487,552061,552067,1862799,1338513,1862807,552091,814241,1338537,1600687] (by decide +kernel)⟩
def u217 : PLift (G 27827 27983) := ⟨b [552115,1600711,552139,814315,552181,552189,552205,814351,552229,1338663,552235,814385,3435833,814399] (by decide +kernel)⟩
def u218 : PLift (G 27983 28111) := ⟨b [1338703,1338717,814433,552307,552315,5008767,552339,1338777,1863077,5008817,814519,814529,552387,552397] (by decide +kernel)⟩
def u219 : PLift (G 28111 28297) := ⟨b [814543,552411,1863159,552451,552469,814615,2911785,552499,814651,552517,552565,814711,552571,1601153] (by decide +kernel)⟩
def u220 : PLift (G 28297 28447) := ⟨b [1339017,552595,552597,1863327,552637,1601215,552675,3960553,1339123,814841,552699,552717,814865,2912023] (by decide +kernel)⟩
def u221 : PLift (G 28447 28579) := ⟨b [814879,1339183,552765,552781,552787,1339233,552805,1339257,552829,552835,552837,2912143,552859,552861] (by decide +kernel)⟩
def u222 : PLift (G 28579 28669) := ⟨b [552867,815023,552885,552891,1339327,552907,3436493,1339347,2912215,552931,815081,1339377,552949,815095] (by decide +kernel)⟩
def u223 : PLift (G 28669 28813) := ⟨b [1601533,1601551,815129,1339423,815143,553011,5795897,3698767,2650193,815191,553059,1863797,815225,2912391] (by decide +kernel)⟩
def u224 : PLift (G 28813 28961) := ⟨b [553101,815249,553125,553131,553147,815299,3436743,815311,815333,553197,2912505,815359,553221,553237] (by decide +kernel)⟩
def u225 : PLift (G 28961 29131) := ⟨b [815393,553267,815441,1339737,553309,815455,553315,815465,553347,2650503,553365,553389,553411,815561] (by decide +kernel)⟩
def u226 : PLift (G 29131 29251) := ⟨b [553419,1339857,553435,815585,815599,553461,3437051,1864199,815633,1339927,1864217,553509,3437103,553531] (by decide +kernel)⟩
def u227 : PLift (G 29251 29399) := ⟨b [553539,1602133,1340007,815729,1864311,815743,1340047,553621,553627,815779,553651,1602247,553675,553677] (by decide +kernel)⟩
def u228 : PLift (G 29399 29567) := ⟨b [3437271,3437273,553699,1340143,553717,553725,553731,553741,1340193,553771,553789,815959,553819,815969] (by decide +kernel)⟩
def u229 : PLift (G 29567 29717) := ⟨b [1340287,4486017,553861,2651021,553875,3437471,816043,1864637,816065,1864649,1340383,553957,1602535,2913267] (by decide +kernel)⟩
def u230 : PLift (G 29717 29873) := ⟨b [554005,554011,554029,816185,1864767,4486209,554077,1864811,1602683,1340553,554125,554139,2651303,554155] (by decide +kernel)⟩
def u231 : PLift (G 29873 30059) := ⟨b [816305,2913463,1864889,554205,816353,1340647,816379,1602823,1340703,554277,554299,554301,554317,1340767] (by decide +kernel)⟩
def u232 : PLift (G 30059 30181) := ⟨b [554347,3437943,816521,5535115,2651537,816535,554397,816545,2913703,1340853,816569,554427,816593,1865177] (by decide +kernel)⟩
def u233 : PLift (G 30181 30319) := ⟨b [554469,1340907,554485,554491,554499,816655,2913825,554541,816691,816701,816703,554581,554595,1341033] (by decide +kernel)⟩
def u234 : PLift (G 30319 30493) := ⟨b [816751,554611,554629,554635,1341087,554677,816823,1341123,1341147,2914015,816881,554755,554757,554779] (by decide +kernel)⟩
def u235 : PLift (G 30493 30649) := ⟨b [1603357,816929,554797,554805,3438401,554827,1341273,554845,1865567,1341297,817025,817063,554925,554931] (by decide +kernel)⟩
def u236 : PLift (G 30649 30803) := ⟨b [1865657,554949,2914255,554965,817121,2652137,817135,554995,817145,817159,1341477,555051,817205,555069] (by decide +kernel)⟩
def u237 : PLift (G 30803 30931) := ⟨b [555091,817241,1341537,555117,1865847,1865849,555139,555141,555147,555157,817303,817313,555181,4487359] (by decide +kernel)⟩
def u238 : PLift (G 30931 31079) := ⟨b [555219,3963097,555229,2652389,555259,817409,1341703,555301,555307,2652473,1866047,2914635,817495,555357] (by decide +kernel)⟩
def u239 : PLift (G 31079 31193) := ⟨b [2914663,3438953,555379,817553,817555,555427,555435,1866159,2652593,817591,1866185,555469,817615,3439061] (by decide +kernel)⟩
def u240 : PLift (G 31193 31321) := ⟨b [1341913,2652659,1341943,1604095,1604101,1341967,6060561,555541,555547,555555,1866279,555565,555595,1866327] (by decide +kernel)⟩
def u241 : PLift (G 31321 31511) := ⟨b [1866329,1604191,1342053,817769,555645,555667,555675,8157855,1342113,555685,555757,1604341,1604345,1866497] (by decide +kernel)⟩
def u242 : PLift (G 31511 31649) := ⟨b [1866519,1866521,555805,555819,817973,817975,555835,1604431,1342293,1342303,818033,1342327,818059,555931] (by decide +kernel)⟩
def u243 : PLift (G 31649 31793) := ⟨b [818081,1342377,818095,555955,818119,555987,2915305,818155,1342447,1866737,1604605,2915335,1604633,2653211] (by decide +kernel)⟩
def u244 : PLift (G 31793 31991) := ⟨b [818225,2915383,818249,1342567,3701865,556147,2915457,556171,556179,556195,556245,556251,556261,1604845] (by decide +kernel)⟩
def u245 : PLift (G 31991 32117) := ⟨b [1866999,556291,818441,556315,556317,2653491,818489,556347,1342783,556357,556365,556371,3439961,556387] (by decide +kernel)⟩
def u246 : PLift (G 32117 32257) := ⟨b [556405,818551,556429,1605007,1867167,1342893,1342903,556477,1605055,556491,556501,1342953,556525,818683] (by decide +kernel)⟩
def u247 : PLift (G 32257 32371) := ⟨b [3964417,556549,818729,3178027,1343023,556597,1605185,556611,1343047,556629,3964513,818791,556651,1605233] (by decide +kernel)⟩
def u248 : PLift (G 32371 32503) := ⟨b [556659,1343097,556669,1867409,556699,1343133,1343143,818861,818873,556731,556755,1605343,556779,1867505] (by decide +kernel)⟩
def u249 : PLift (G 32503 32621) := ⟨b [818935,556795,556819,556821,818969,1605425,556851,1867577,556861,1605443,556875,556891,819041,819043] (by decide +kernel)⟩
def u250 : PLift (G 32621 32789) := ⟨b [819053,819065,819079,556941,1343407,556981,819139,1343433,557005,819151,557037,557059,819211,1867791] (by decide +kernel)⟩
def u251 : PLift (G 32789 32939) := ⟨b [557077,557085,819233,1343523,3440703,1343553,1605703,557131,1605733,819319,557197,819343,557205,557221] (by decide +kernel)⟩
def u252 : PLift (G 32939 33053) := ⟨b [557227,557229,3178685,819401,2916555,819415,557275,819425,1868007,1343733,1343743,557317,557325,7635225] (by decide +kernel)⟩
def u253 : PLift (G 33053 33199) := ⟨b [557341,2916655,1343793,557371,819523,557395,819545,1868127,557437,819583,819593,557467,1606045,1868199] (by decide +kernel)⟩
def u254 : PLift (G 33199 33349) := ⟨b [819631,557491,557499,2654663,1343967,1344007,7635465,557589,2916895,557605,819761,819763,819775,557635] (by decide +kernel)⟩
def u255 : PLift (G 33349 33493) := ⟨b [557637,819785,1868367,1344097,1606255,819835,1868417,557701,557715,2654897,819893,557757,4489927,1606351] (by decide +kernel)⟩
def u256 : PLift (G 33493 33613) := ⟨b [557781,1344223,1606385,1868537,557821,557835,557851,820001,1344297,557869,1606451,557877,2917183,7635777] (by decide +kernel)⟩
def u257 : PLift (G 33613 33751) := ⟨b [1344333,820049,557907,1344343,557917,557925,820073,1344367,820111,1344423,820145,2917305,558027,558037] (by decide +kernel)⟩
def u258 : PLift (G 33751 33871) := ⟨b [1606615,558045,1344487,2917353,558061,1868799,820229,820241,3965971,558115,558117,558139,820289,1344583] (by decide +kernel)⟩
def u259 : PLift (G 33871 34039) := ⟨b [3966031,3441761,558181,2917495,558211,558219,1344657,558229,3441833,820399,558285,558307,1869039,1869041] (by decide +kernel)⟩
def u260 : PLift (G 34039 34217) := ⟨b [820471,1344777,558349,558411,1344847,2917713,558429,820579,558445,820591,558459,820615,558499,558501] (by decide +kernel)⟩
def u261 : PLift (G 34217 34337) := ⟨b [820649,1607095,558541,558547,558549,558555,1344993,558571,1345017,820733,4490751,820745,5015055,1345047] (by decide +kernel)⟩
def u262 : PLift (G 34337 34487) := ⟨b [820769,820783,820793,1345087,1869377,1607245,558691,558709,558717,2918023,820889,2655909,1607335,558771] (by decide +kernel)⟩
def u263 : PLift (G 34487 34613) := ⟨b [1345207,558787,1869509,1869519,2918097,820951,1345257,1607407,558837,1345303,558877,821023,558891,2656047] (by decide +kernel)⟩
def u264 : PLift (G 34613 34757) := ⟨b [558901,1869639,821081,558939,558955,821105,1869687,1345407,1607557,1345423,821153,3442601,1607603,559035] (by decide +kernel)⟩
def u265 : PLift (G 34757 34913) := ⟨b [559045,1607623,559051,559069,821239,559107,821273,559131,1869855,1869857,1869879,559165,559171,1345617] (by decide +kernel)⟩
def u266 : PLift (G 34913 35083) := ⟨b [821345,5015655,559227,559237,821393,559251,559269,1345743,559315,559339,559341,2656499,559357,821513] (by decide +kernel)⟩
def u267 : PLift (G 35083 35227) := ⟨b [559371,2918673,559387,559395,3442983,559405,821561,559429,559437,821585,2918743,559459,821633,1608085] (by decide +kernel)⟩
def u268 : PLift (G 35227 35381) := ⟨b [559515,821683,1870265,559555,7637455,6064593,559579,2918895,1346037,821755,1346047,559627,1346073,559651] (by decide +kernel)⟩
def u269 : PLift (G 35381 35527) := ⟨b [821813,821825,3443273,1608271,559707,1346143,1608301,1346167,3443321,1608325,1870499,559795,559797,1870529] (by decide +kernel)⟩
def u270 : PLift (G 35527 35729) := ⟨b [821959,1608395,559821,821969,1346263,2919153,559861,4492039,1346313,559885,559891,2919201,822103,559965] (by decide +kernel)⟩
def u271 : PLift (G 35729 35863) := ⟨b [822161,560019,560035,822185,2919343,1608635,560085,822233,3705819,3443681,2919415,560125,1608703,560139] (by decide +kernel)⟩
def u272 : PLift (G 35863 35999) := ⟨b [822295,2657309,1870887,822329,560187,3181639,560211,560221,2919535,560251,822401,2657417,822415,822425] (by decide +kernel)⟩
def u273 : PLift (G 35999 36137) := ⟨b [3443871,822439,560299,560301,822449,560325,560349,1346787,1346793,560371,1346817,560395,560397,560419] (by decide +kernel)⟩
def u274 : PLift (G 36137 36299) := ⟨b [822569,822583,822593,822619,1871199,822641,5016953,560517,5016977,560539,1346983,560557,560565,560581] (by decide +kernel)⟩
def u275 : PLift (G 36299 36469) := ⟨b [560587,560595,1347033,1609183,560629,3444215,822785,560661,1347103,822821,1347153,1871459,1347177,560755] (by decide +kernel)⟩
def u276 : PLift (G 36469 36587) := ⟨b [560757,822905,1871487,560781,822929,560811,1347247,1871537,2657981,1871559,1609423,560851,560859,1871591] (by decide +kernel)⟩
def u277 : PLift (G 36587 36721) := ⟨b [560875,5017335,823039,560917,1347357,823075,560941,3444543,560965,560971,560979,1347417,560997,823145] (by decide +kernel)⟩
def u278 : PLift (G 36721 36857) := ⟨b [9736049,561027,561037,1609625,1347487,561067,561069,561075,4493239,3968953,823241,561109,823265,823279] (by decide +kernel)⟩
def u279 : PLift (G 36857 36979) := ⟨b [823289,3969031,561165,1347607,561187,561189,1347633,823351,561211,823361,561219,823375,561235,561261] (by decide +kernel)⟩
def u280 : PLift (G 36979 37139) := ⟨b [823411,561285,561291,561301,561307,1609885,823471,1609913,1347777,561349,823519,823529,561405,823555] (by decide +kernel)⟩
def u281 : PLift (G 37139 37309) := ⟨b [561427,823591,823603,561469,561477,1872207,1872209,823649,1347943,561531,561541,1347993,561565,561595] (by decide +kernel)⟩
def u282 : PLift (G 37309 37447) := ⟨b [1872317,823745,6066633,823769,823771,1610221,823793,823795,1872377,561667,561685,823841,1610287,4493889] (by decide +kernel)⟩
def u283 : PLift (G 37447 37567) := ⟨b [823879,1348183,561771,5018225,561781,561789,4493955,2921095,561805,823961,3445409,561835,561837,2921145] (by decide +kernel)⟩
def u284 : PLift (G 37567 37693) := ⟨b [823999,561859,1348293,561867,561877,1610455,1348327,561907,1348353,561931,824081,1348377,824095,1610555] (by decide +kernel)⟩
def u285 : PLift (G 37693 37879) := ⟨b [561981,824131,1348437,824179,562069,824215,2921383,1610675,562101,824263,1348567,562141,562149,1872879] (by decide +kernel)⟩
def u286 : PLift (G 37879 38047) := ⟨b [1872887,824321,1348617,562195,824383,562245,562251,1348687,1348707,1872999,2659433,562285,562299,1873047] (by decide +kernel)⟩
def u287 : PLift (G 38047 38219) := ⟨b [824479,1348773,562357,824515,1873121,824551,1611013,824585,824599,824609,1348903,562477,562485,824633] (by decide +kernel)⟩
def u288 : PLift (G 38219 38333) := ⟨b [562507,3446103,562525,3446111,562549,824705,3708297,1873295,562587,1349023,562605,824753,1349047,3446201] (by decide +kernel)⟩
def u289 : PLift (G 38333 38561) := ⟨b [562621,2921935,2659811,1349097,824825,1611295,1349167,3446321,562741,562747,3446333,562789,1349263,562845] (by decide +kernel)⟩
def u290 : PLift (G 38561 38693) := ⟨b [824993,1349287,3708585,1349313,562891,825041,825043,562917,7640815,562939,562941,562957,1611535,1349397] (by decide +kernel)⟩
def u291 : PLift (G 38693 38821) := ⟨b [562981,562987,562995,1873719,1349433,563011,825161,1349457,563035,563037,1349487,1349503,1611655,1349523] (by decide +kernel)⟩
def u292 : PLift (G 38821 38959) := ⟨b [563109,1349553,1611703,825283,3708877,563155,825305,563179,1349623,1349637,1611785,563211,563221,1349673] (by decide +kernel)⟩
def u293 : PLift (G 38959 39113) := ⟨b [825391,563259,1349697,825425,563307,1349743,825473,563331,1349767,825511,825521,1349817,1349823,563395] (by decide +kernel)⟩
def u294 : PLift (G 39113 39233) := ⟨b [825545,2922703,1349853,1874147,1612021,825593,563451,1612045,2922775,4495647,825641,1874225,563515,563517] (by decide +kernel)⟩
def u295 : PLift (G 39233 39373) := ⟨b [825665,1874247,1874249,563539,563581,1874309,2660753,563605,563611,563629,825775,2922943,825799,563659] (by decide +kernel)⟩
def u296 : PLift (G 39373 39541) := ⟨b [5806541,1350103,563685,1874417,563707,825871,563731,563739,563749,563787,1350223,825941,825943,825953] (by decide +kernel)⟩
def u297 : PLift (G 39541 39709) := ⟨b [563829,1874559,563851,826001,563869,826039,563907,1350343,826063,563947,826099,1874679,1612543,1350423] (by decide +kernel)⟩
def u298 : PLift (G 39709 39841) := ⟨b [1612573,1874727,826159,564021,564037,826193,3447641,564067,2923375,826231,564109,564115,1612693,1874847] (by decide +kernel)⟩
def u299 : PLift (G 39841 39983) := ⟨b [8166305,1350567,826289,1350583,564157,564165,826315,1874895,564189,826361,1350657,826385,564259,826411] (by decide +kernel)⟩
def u300 : PLift (G 39983 40129) := ⟨b [1350703,564277,2923593,564301,5020767,564325,1612903,826495,826519,564381,826531,826543,564411,1350847] (by decide +kernel)⟩
def u301 : PLift (G 40129 40283) := ⟨b [1875137,2923735,1350873,564451,826601,2661617,564477,826625,1613077,826663,1613101,826673,564541,564565] (by decide +kernel)⟩
def u302 : PLift (G 40283 40487) := ⟨b [564571,826721,1351063,826783,1351077,826793,564675,826855,564715,3710445,1351153,564747,826903,564771] (by decide +kernel)⟩
def u303 : PLift (G 40487 40627) := ⟨b [1351207,564781,564787,564795,1613383,826961,564819,826975,1875567,827009,1351303,3448463,564885,5807777] (by decide +kernel)⟩
def u304 : PLift (G 40627 40813) := ⟨b [564915,564925,1875647,564981,827129,564987,564997,565027,3710767,827191,565051,2662211,565075,3448673] (by decide +kernel)⟩
def u305 : PLift (G 40813 40933) := ⟨b [565101,827251,1351543,565117,827273,1351567,2924433,565141,565155,1613743,565171,1351617,827335,827359] (by decide +kernel)⟩
def u306 : PLift (G 40933 41081) := ⟨b [565221,565227,565237,827393,565261,1351713,565299,1351737,1351743,2924623,1351767,565339,827489,565365] (by decide +kernel)⟩
def u307 : PLift (G 41081 41213) := ⟨b [827513,1351833,565405,2662571,565429,827575,565437,5808329,827609,827611,1351903,565477,827633,827635] (by decide +kernel)⟩
def u308 : PLift (G 41213 41357) := ⟨b [565501,565509,565515,1876239,1351953,565531,1351977,1351983,565557,4497729,565587,565621,565629,1876359] (by decide +kernel)⟩
def u309 : PLift (G 41357 41519) := ⟨b [565645,827813,565675,1614253,1876407,565699,1614277,565731,565741,3711483,827911,3449363,565795,827945] (by decide +kernel)⟩
def u310 : PLift (G 41519 41641) := ⟨b [1876527,5808689,827971,1352263,827981,565867,1352313,565885,565891,828041,565899,1352337,828053,565915] (by decide +kernel)⟩
def u311 : PLift (G 41641 41801) := ⟨b [3449513,828079,565939,828091,565957,828113,1352407,1614583,828161,1352457,1876767,5022497,566059,828209] (by decide +kernel)⟩
def u312 : PLift (G 41801 41941) := ⟨b [828233,5546833,566101,566131,828281,3974011,828295,3449751,828319,566181,828329,1352623,828343,1352647] (by decide +kernel)⟩
def u313 : PLift (G 41941 42061) := ⟨b [566229,1352667,1352673,566245,1614823,828401,566269,1614847,2925583,1614877,828449,566307,1352743,1352763] (by decide +kernel)⟩
def u314 : PLift (G 42061 42197) := ⟨b [1614925,1877079,1352793,566371,828521,566389,566419,566427,566445,2925753,566467,2663621,3450059,3974353] (by decide +kernel)⟩
def u315 : PLift (G 42197 42337) := ⟨b [566485,828641,566509,1352943,566515,1877247,828689,2925865,566571,566581,566587,828739,566611,828763] (by decide +kernel)⟩
def u316 : PLift (G 42337 42457) := ⟨b [1353057,566637,1877367,1353093,566667,1615255,566685,566691,1353127,3712425,2663873,566725,566731,828883] (by decide +kernel)⟩
def u317 : PLift (G 42457 42589) := ⟨b [2926041,566749,828895,1353187,828905,1353207,566779,566787,566797,566821,566845,829001,566859,1877585] (by decide +kernel)⟩
def u318 : PLift (G 42589 42727) := ⟨b [566877,566899,829073,566931,2926233,1877675,566965,566971,829121,1353417,829133,1353423,1615573,5023455] (by decide +kernel)⟩
def u319 : PLift (G 42727 42859) := ⟨b [829159,829169,1877751,1615615,1353487,829205,1353507,1353513,567085,567109,567117,2926423,6072153,567141] (by decide +kernel)⟩
def u320 : PLift (G 42859 43013) := ⟨b [2664299,1353583,567187,1615765,567211,829361,1353657,829375,829385,2926545,829399,829411,567277,1353723] (by decide +kernel)⟩
def u321 : PLift (G 43013 43189) := ⟨b [567301,567307,567325,829481,567339,829495,567355,1353813,1353823,567405,567421,2926735,829591,1353897] (by decide +kernel)⟩
def u322 : PLift (G 43189 43397) := ⟨b [567477,6072513,829639,1353943,567525,567549,3451143,567571,829723,829745,2926903,3451193,567619,4499839] (by decide +kernel)⟩
def u323 : PLift (G 43397 43573) := ⟨b [567685,3451271,567691,829843,567715,2927025,567739,829889,1616345,1354207,567787,567805,567829,829975] (by decide +kernel)⟩
def u324 : PLift (G 43573 43691) := ⟨b [567861,830009,567867,2927175,567885,1354327,3713625,567901,567915,1354353,830081,567939,567949,567957] (by decide +kernel)⟩
def u325 : PLift (G 43691 43867) := ⟨b [1616555,3451583,1354437,830153,1878761,830191,1354497,568069,830215,568075,1616653,830225,8170265,568141] (by decide +kernel)⟩
def u326 : PLift (G 43867 44017) := ⟨b [830299,830321,830323,830345,568221,1354663,1616815,1616825,3189691,2927553,568261,568275,4500439,568285] (by decide +kernel)⟩
def u327 : PLift (G 44017 44129) := ⟨b [2927601,568309,568315,1616893,2927625,568341,568347,830503,1354807,3451961,1616965,1879119,1616983,568411] (by decide +kernel)⟩
def u328 : PLift (G 44129 44269) := ⟨b [830561,568419,2927743,568459,568467,568477,1617065,1354923,1354927,568509,830681,1354977,830695,568555] (by decide +kernel)⟩
def u329 : PLift (G 44269 44483) := ⟨b [568557,830705,1879287,1879289,568581,5025087,568645,568659,568669,830815,568677,830849,3452321,568741] (by decide +kernel)⟩
def u330 : PLift (G 44483 44617) := ⟨b [568771,3452363,1355217,568789,568795,3452391,568819,568821,830969,1355263,568837,830995,568867,831019] (by decide +kernel)⟩
def u331 : PLift (G 44617 44741) := ⟨b [1355337,568909,1355343,831065,5025377,1355367,568939,831089,568971,1355407,568987,568989,1879719,831161] (by decide +kernel)⟩
def u332 : PLift (G 44741 44887) := ⟨b [569029,831185,1617635,1355493,831209,569077,569085,2928393,569107,1617703,1355563,2666291,569155,1879887] (by decide +kernel)⟩
def u333 : PLift (G 44887 45053) := ⟨b [1355607,1355613,569197,1355637,1879935,569227,1355673,831391,569251,831403,831415,569275,831439,569301] (by decide +kernel)⟩
def u334 : PLift (G 45053 45197) := ⟨b [569341,569349,569365,569371,1880127,1880129,3190855,569419,831569,569427,831593,1618043,569469,2928775] (by decide +kernel)⟩
def u335 : PLift (G 45197 45343) := ⟨b [569485,831665,1355967,831691,1355983,831713,3715305,569581,569595,569605,831751,831761,1356057,569629] (by decide +kernel)⟩
def u336 : PLift (G 45343 45533) := ⟨b [1618207,2928945,831809,569677,831835,569701,831859,1880441,831871,3453353,569779,831929,1356223,569811] (by decide +kernel)⟩
def u337 : PLift (G 45533 45677) := ⟨b [569821,2666981,1356273,831989,832001,569875,569877,1880607,569901,3191359,2929225,569947,569955,1356393] (by decide +kernel)⟩
def u338 : PLift (G 45677 45833) := ⟨b [569965,1880699,2667137,569995,832169,832183,570045,1356483,1356487,570067,1356537,570109,832255,570115] (by decide +kernel)⟩
def u339 : PLift (G 45833 46021) := ⟨b [1356553,1880849,1356573,2667303,570157,1356607,570181,1618807,570237,832385,1880967,570259,570267,570277] (by decide +kernel)⟩
def u340 : PLift (G 46021 46171) := ⟨b [570309,570315,832481,832483,570349,1356793,570379,570381,570387,2667543,570421,2667581,570435,1356873] (by decide +kernel)⟩
def u341 : PLift (G 46171 46309) := ⟨b [832603,570469,832615,570475,4502647,832651,570517,570525,570549,1881279,1356993,832711,570589,570595] (by decide +kernel)⟩
def u342 : PLift (G 46309 46477) := ⟨b [570597,832759,832769,570637,832783,1881389,832831,832843,1881447,1881449,832879,1619315,832889,832903] (by decide +kernel)⟩
def u343 : PLift (G 46477 46633) := ⟨b [570765,7648665,570787,570795,2930095,1357243,570837,1881567,832999,570861,570877,1619455,833033,1619483] (by decide +kernel)⟩
def u344 : PLift (G 46633 46757) := ⟨b [1357353,1619503,570931,3978809,1357383,4503127,2930265,833119,570979,1357423,571011,1357447,571035,2930335] (by decide +kernel)⟩
def u345 : PLift (G 46757 46901) := ⟨b [571045,833201,571059,833239,571099,833249,571107,571117,833263,571141,1619725,571155,571165,833321] (by decide +kernel)⟩
def u346 : PLift (G 46901 47119) := ⟨b [2930485,2930503,571221,1357677,1357713,571285,1882025,7649217,571339,833489,571347,1357807,571381,1882119] (by decide +kernel)⟩
def u347 : PLift (G 47119 47279) := ⟨b [833551,571411,833561,1357857,1620007,571435,571437,4503609,571477,1357927,1620085,571525,2668691,1620133] (by decide +kernel)⟩
def u348 : PLift (G 47279 47407) := ⟨b [1882287,1358007,1620157,833729,1358023,571597,1620181,571627,3455223,1358073,571651,571669,571675,571677] (by decide +kernel)⟩
def u349 : PLift (G 47407 47543) := ⟨b [833839,833849,571707,3193159,833873,571747,571779,1358217,833933,571795,833945,4503969,833959,571821] (by decide +kernel)⟩
def u350 : PLift (G 47543 47699) := ⟨b [1358263,571851,4504017,571869,2931175,834031,1620473,834055,2669069,1882647,3455525,834089,571947,834113] (by decide +kernel)⟩
def u351 : PLift (G 47699 47819) := ⟨b [571987,571989,2931295,2669153,572005,1358457,834173,834175,834209,834211,1882799,1358517,1358527,1882817] (by decide +kernel)⟩
def u352 : PLift (G 47819 47969) := ⟨b [572107,572125,572131,1882865,572157,7650057,1882911,834343,1358637,572221,572227,572235,1882959,572251] (by decide +kernel)⟩
def u353 : PLift (G 47969 48157) := ⟨b [834401,1882985,572269,834449,1358743,572317,4504497,1358793,1620943,1883099,572397,1883127,3455993,1620995] (by decide +kernel)⟩
def u354 : PLift (G 48157 48313) := ⟨b [1358877,834595,1621043,572475,1883201,572485,572509,1883247,834679,572547,1621135,834713,572587,1883319] (by decide +kernel)⟩
def u355 : PLift (G 48313 48479) := ⟨b [1359033,2669777,834773,834785,572659,1359103,1359117,1359127,4504857,572701,572725,834881,1359183,834905] (by decide +kernel)⟩
def u356 : PLift (G 48479 48611) := ⟨b [1883487,4504929,1359207,572779,834929,834955,1359247,572821,572827,572829,572851,572859,2670029,835025] (by decide +kernel)⟩
def u357 : PLift (G 48611 48767) := ⟨b [572899,572907,1359343,1359367,1883657,572949,3980833,572965,835111,1621595,573021,835183,573045,835193] (by decide +kernel)⟩
def u358 : PLift (G 48767 48883) := ⟨b [1359487,573067,1621645,573075,835231,835241,1359537,573109,1359543,835279,835289,573147,573157,835303] (by decide +kernel)⟩
def u359 : PLift (G 48883 49043) := ⟨b [573171,8961785,573195,573235,835385,1359693,573277,1621855,3456875,5029745,573307,3456903,2670473,573325] (by decide +kernel)⟩
def u360 : PLift (G 49043 49193) := ⟨b [573331,1359777,573357,2932665,1359823,573397,573405,835553,573411,573427,573445,835601,573459,1359897] (by decide +kernel)⟩
def u361 : PLift (G 49193 49339) := ⟨b [835625,3457071,1884209,835639,573499,1359943,573541,573549,573565,835711,1360017,573595,573619,573621] (by decide +kernel)⟩
def u362 : PLift (G 49339 49477) := ⟨b [2932923,573651,1360087,3457241,2932975,1360113,835841,573699,1360137,573717,835865,2670891,835891,1360183] (by decide +kernel)⟩
def u363 : PLift (G 49477 49633) := ⟨b [2933061,835913,573787,573811,835961,2670971,2670977,573835,1622413,2933143,1360317,836035,573901,836059] (by decide +kernel)⟩
def u364 : PLift (G 49633 49787) := ⟨b [1360353,836071,836095,573955,573957,4506129,836129,1884719,1360447,574027,574029,836179,574045,836215] (by decide +kernel)⟩
def u365 : PLift (G 49787 49927) := ⟨b [574075,1622653,3457673,836239,1622675,1360543,3195559,574131,574141,4506319,574165,574179,1884927,6079233] (by decide +kernel)⟩
def u366 : PLift (G 49927 50069) := ⟨b [836359,836369,1884947,1360663,1360677,1884999,1360713,836431,574309,836455,1360753,1622911,574339,574341] (by decide +kernel)⟩
def u367 : PLift (G 50069 50207) := ⟨b [574357,574365,1360807,574381,574389,4506559,836551,574411,836561,574419,574435,836585,1885167,836609] (by decide +kernel)⟩
def u368 : PLift (G 50207 50359) := ⟨b [1360927,3458093,574515,2933815,836693,836695,836705,836719,574579,836743,1623185,1885337,574621,574629] (by decide +kernel)⟩
def u369 : PLift (G 50359 50527) := ⟨b [836791,574651,1361097,836815,574675,574699,836849,1361143,1623305,574747,1885469,1361217,1361223,836945] (by decide +kernel)⟩
def u370 : PLift (G 50527 50683) := ⟨b [836959,574827,1361263,574837,836983,574869,3720603,1885599,1361313,837031,574915,837079,574939,2934255] (by decide +kernel)⟩
def u371 : PLift (G 50683 50867) := ⟨b [574971,837139,575011,575029,837185,1361487,2934357,837209,575077,575109,1885841,837271,837281,5031593] (by decide +kernel)⟩
def u372 : PLift (G 50867 51031) := ⟨b [575155,837305,575179,575181,575197,575211,2934513,6080263,575245,837401,575259,575277,837425,1886009] (by decide +kernel)⟩
def u373 : PLift (G 51031 51197) := ⟨b [837463,575331,1361767,575347,575349,2934655,2672549,1623995,575421,837569,837583,1361877,3721185,1361913] (by decide +kernel)⟩
def u374 : PLift (G 51197 51343) := ⟨b [575485,3196927,575491,1361937,575517,6080551,4507689,837689,1361983,575571,1362007,1362027,837761,575629] (by decide +kernel)⟩
def u375 : PLift (G 51343 51461) := ⟨b [1362063,575635,2672789,9750689,1362103,1362127,575701,575707,575709,575715,1886439,575725,837871,837881] (by decide +kernel)⟩
def u376 : PLift (G 51461 51593) := ⟨b [575749,837905,1886487,4507929,837919,1362223,1624375,1624381,837953,575827,2935135,575851,2673017,575869] (by decide +kernel)⟩
def u377 : PLift (G 51593 51721) := ⟨b [838025,1886607,838039,575901,3983791,1362357,1886655,575947,1886681,1624543,575971,2673131,838145,3459591] (by decide +kernel)⟩
def u378 : PLift (G 51721 51871) := ⟨b [1886729,576037,1362487,5032505,838219,838229,576091,2673257,576115,576117,1886847,2935437,838291,576157] (by decide +kernel)⟩
def u379 : PLift (G 51871 52027) := ⟨b [1886879,576181,576187,2935491,2673353,838361,838373,576237,576259,576261,838409,1886999,4508457,576309] (by decide +kernel)⟩
def u380 : PLift (G 52027 52183) := ⟨b [576315,576339,1887065,576355,576357,4508529,1362823,838553,1362847,576435,1362873,576451,1362897,838613] (by decide +kernel)⟩
def u381 : PLift (G 52183 52361) := ⟨b [838615,3460061,4508649,1362943,1625101,3460121,576541,576547,576555,838721,1887299,576589,838745,4508769] (by decide +kernel)⟩
def u382 : PLift (G 52361 52541) := ⟨b [1625225,1363083,3460241,576667,576675,2935975,838865,576741,838889,1887497,2673941,1887519,576805,838961] (by decide +kernel)⟩
def u383 : PLift (G 52541 52691) := ⟨b [576829,838975,838985,1887569,838999,576859,576867,1363303,2936193,839059,3460503,839071,576955,839105] (by decide +kernel)⟩
def u384 : PLift (G 52691 52837) := ⟨b [576979,839129,576997,6082023,839153,1363447,577021,839179,577045,839201,1363503,1363527,577101,839249] (by decide +kernel)⟩
def u385 : PLift (G 52837 52973) := ⟨b [577125,1625723,2936445,839311,577171,839321,839333,839335,2936503,1363657,839383,1363677,839395,1363687] (by decide +kernel)⟩
def u386 : PLift (G 52973 53117) := ⟨b [577261,577269,839431,577291,1363737,839479,1625915,577357,577365,1363807,8179553,577381,577389,1363833] (by decide +kernel)⟩
def u387 : PLift (G 53117 53269) := ⟨b [577405,839561,577435,1626013,3723177,577459,4771765,577477,577485,839633,6082543,1363953,839671,577555] (by decide +kernel)⟩
def u388 : PLift (G 53269 53419) := ⟨b [1888277,1888287,2936865,577587,577597,577611,1364047,1888361,839791,1364097,577669,1888409,1364127,577699] (by decide +kernel)⟩
def u389 : PLift (G 53419 53609) := ⟨b [577707,577725,839873,577741,839911,839935,577795,839959,577837,839983,5034305,3461463,1364313,577885] (by decide +kernel)⟩
def u390 : PLift (G 53609 53731) := ⟨b [840041,2675051,1364337,840055,1626493,840065,2937223,577941,840089,840113,577981,577987,578005,1626583] (by decide +kernel)⟩
def u391 : PLift (G 53731 53891) := ⟨b [3199459,4510207,578061,840209,1364503,1626655,578101,578107,1888839,840281,1364577,578149,8180345,840319] (by decide +kernel)⟩
def u392 : PLift (G 53891 54037) := ⟨b [578179,840329,578187,578205,1364643,1364647,578227,1888959,840391,578275,840425,2937585,578299,1364733] (by decide +kernel)⟩
def u393 : PLift (G 54037 54217) := ⟨b [578325,2937633,578347,578371,840523,840533,3461993,1364853,578427,1627015,578451,1364887,578469,2675633] (by decide +kernel)⟩
def u394 : PLift (G 54217 54377) := ⟨b [1364937,578539,578557,1364997,1365007,578581,2937895,840751,578611,578619,578635,1889369,1365087,1627235] (by decide +kernel)⟩
def u395 : PLift (G 54377 54503) := ⟨b [1365097,840833,578691,1889417,578701,578707,578709,578725,578731,840881,578757,578781,840929,840931] (by decide +kernel)⟩
def u396 : PLift (G 54503 54629) := ⟨b [1889511,1365237,840953,578827,578829,840979,840991,578851,1365297,2676021,1365303,5821769,841049,1365343] (by decide +kernel)⟩
def u397 : PLift (G 54629 54787) := ⟨b [841061,1627495,1365367,578955,1365393,1889687,578997,1365433,2938305,841159,1627615,1365487,579061,579067] (by decide +kernel)⟩
def u398 : PLift (G 54787 54973) := ⟨b [579075,841231,579117,841265,1627715,579157,579165,841313,579195,579205,841351,579229,579237,1889967] (by decide +kernel)⟩
def u399 : PLift (G 54973 55117) := ⟨b [3724989,841411,1365703,841433,1890017,1627885,1627913,579339,2676497,579349,841505,3462951,1365823,579397] (by decide +kernel)⟩
def u400 : PLift (G 55117 55291) := ⟨b [1365837,1365847,1365867,579451,2676611,1890209,1365927,579501,841649,579507,579517,579531,2938833,1628123] (by decide +kernel)⟩
def u401 : PLift (G 55291 55457) := ⟨b [2938875,841745,579619,1628197,841769,579627,1890351,1890359,579661,1628245,1628263,579699,3463311,10016913] (by decide +kernel)⟩
def u402 : PLift (G 55457 55631) := ⟨b [841889,579757,1366207,1628365,2939095,841961,579829,579835,579867,579877,579891,3463481,579907,579909] (by decide +kernel)⟩
def u403 : PLift (G 55631 55763) := ⟨b [1890639,1366353,842071,579949,842095,579955,842105,2939265,579979,842129,842143,580005,842153,580021] (by decide +kernel)⟩
def u404 : PLift (G 55763 55889) := ⟨b [580051,580075,842225,1890807,842239,580101,842249,580107,1366543,580117,1366557,580131,3725865,1890879] (by decide +kernel)⟩
def u405 : PLift (G 55889 56039) := ⟨b [842321,1366617,580189,2939487,5560945,842359,1628795,580221,580237,1366687,580275,580285,580291,842441] (by decide +kernel)⟩
def u406 : PLift (G 56039 56179) := ⟨b [1891047,1891049,580341,842513,1366807,580381,580387,1891109,1366833,580411,580419,1629013,842599,580459] (by decide +kernel)⟩
def u407 : PLift (G 56179 56369) := ⟨b [842611,3464069,1366927,1891217,580525,842671,842681,842695,580555,580557,2677739,1629175,580621,842791] (by decide +kernel)⟩
def u408 : PLift (G 56369 56489) := ⟨b [842801,1367097,842815,842825,3464273,842849,842863,580725,1367163,580741,580755,1367193,580765,1629343] (by decide +kernel)⟩
def u409 : PLift (G 56489 56629) := ⟨b [842921,842933,842935,580797,3464391,842959,580819,1367253,1367263,2940153,5037327,580885,843031,6872355] (by decide +kernel)⟩
def u410 : PLift (G 56629 56773) := ⟨b [580917,843065,580947,1367383,843103,843113,1367407,580989,1891719,1367433,581019,2678177,581035,843199] (by decide +kernel)⟩
def u411 : PLift (G 56773 56909) := ⟨b [581061,581067,1367503,1367527,4513257,843245,1629685,581115,581131,1891865,843305,581179,581181,1367617] (by decide +kernel)⟩
def u412 : PLift (G 56909 57041) := ⟨b [581197,843343,843353,843355,3726945,581229,3464823,581245,581251,843415,1629853,843425,3464871,1367757] (by decide +kernel)⟩
def u413 : PLift (G 57041 57173) := ⟨b [2940625,1892055,581347,1367793,581365,843521,1892105,581395,5037855,581419,581427,1367863,581437,581451] (by decide +kernel)⟩
def u414 : PLift (G 57173 57301) := ⟨b [581461,581467,1892199,1367913,581491,581509,843655,2940825,581539,581547,581557,843703,581571,1368007] (by decide +kernel)⟩
def u415 : PLift (G 57301 57487) := ⟨b [1630165,843761,581619,581635,581637,843799,581661,1368103,581677,581685,581701,581715,1368177,581755] (by decide +kernel)⟩
def u416 : PLift (G 57487 57653) := ⟨b [1630351,1368213,1368223,1368247,1892537,581845,1630423,3465443,581875,844025,1892609,581925,844073,3465521] (by decide +kernel)⟩
def u417 : PLift (G 57653 57787) := ⟨b [581941,844099,844111,844121,1368417,581997,844145,1892727,844159,582019,844169,1630615,844205,1630645] (by decide +kernel)⟩
def u418 : PLift (G 57787 57923) := ⟨b [582075,6873535,1368513,582091,844241,2679269,2941423,844279,1368573,582147,844313,582187,582189,582205] (by decide +kernel)⟩
def u419 : PLift (G 57923 58073) := ⟨b [582211,1368663,1368667,1368693,844409,1630855,582301,582315,1893039,582331,844481,1893065,844493,582355] (by decide +kernel)⟩
def u420 : PLift (G 58073 58211) := ⟨b [1368793,2679539,582397,3203839,3466001,844579,1893159,2679593,1631033,582459,1631053,844625,1893207,1368927] (by decide +kernel)⟩
def u421 : PLift (G 58211 58379) := ⟨b [582499,844649,582517,1631095,3990397,582531,2941855,1631173,844745,2941905,844769,582651,1893375,1893377] (by decide +kernel)⟩
def u422 : PLift (G 58379 58537) := ⟨b [582667,2941975,1369113,582691,582699,1369137,582715,4514887,3466313,2679891,582741,1369197,1631345,3466383] (by decide +kernel)⟩
def u423 : PLift (G 58537 58693) := ⟨b [1893545,1631407,582837,1631431,582861,582867,845033,582891,582901,5039367,1369377,582949,2942263,1631551] (by decide +kernel)⟩
def u424 : PLift (G 58693 58901) := ⟨b [582981,582987,1631575,1369447,583021,583029,583045,583051,2942355,583075,583077,2942415,845321,1369617] (by decide +kernel)⟩
def u425 : PLift (G 58901 59021) := ⟨b [583189,583195,583197,845345,3466793,845369,1369663,845395,1369687,583267,1893999,845429,845441,583299] (by decide +kernel)⟩
def u426 : PLift (G 59021 59141) := ⟨b [583309,1369743,583317,2680491,3991213,1369783,583357,1369797,583371,845525,583395,1894121,845551,583411] (by decide +kernel)⟩
def u427 : PLift (G 59141 59273) := ⟨b [845573,583437,1894167,845599,1369903,583485,1369927,2942793,583507,583509,1369953,845671,583531,845695] (by decide +kernel)⟩
def u428 : PLift (G 59273 59419) := ⟨b [845705,1894289,583621,3729357,3467223,583645,1632223,845801,1370097,583675,1370113,1894407,845839,845849] (by decide +kernel)⟩
def u429 : PLift (G 59419 59567) := ⟨b [583707,845873,583731,1370167,583741,583755,2943055,2680913,3991657,2680949,845945,583827,583845,845993] (by decide +kernel)⟩
def u430 : PLift (G 59567 59707) := ⟨b [1370287,1632445,583899,1894625,846053,583915,583917,583939,846091,1370383,583957,3205399,583981,583987] (by decide +kernel)⟩
def u431 : PLift (G 59707 59887) := ⟨b [846139,584011,846161,846175,584035,1370473,584059,2681219,846223,584085,4516257,1370553,1370583,3729895] (by decide +kernel)⟩
def u432 : PLift (G 59887 60083) := ⟨b [846319,846353,5040665,2943535,584245,846403,584269,1895007,1632877,846449,584317,584325,846473,584365] (by decide +kernel)⟩
def u433 : PLift (G 60083 60217) := ⟨b [584371,846521,584379,846533,1370823,584395,846559,1632997,846571,584437,846593,1370887,2943753,846641] (by decide +kernel)⟩
def u434 : PLift (G 60217 60383) := ⟨b [1370937,846655,1633115,846689,846691,846703,1895297,584581,584605,3206059,1371057,846775,846785,584661] (by decide +kernel)⟩
def u435 : PLift (G 60383 60601) := ⟨b [1371103,1371117,584701,846859,584731,846881,3468329,584781,846929,584797,846953,1371247,584827,584877] (by decide +kernel)⟩
def u436 : PLift (G 60601 60719) := ⟨b [2944185,847039,2682051,847049,1371343,1633495,584925,1371367,2944233,584947,584949,847111,847121,847135] (by decide +kernel)⟩
def u437 : PLift (G 60719 60887) := ⟨b [1895727,1371447,585021,847169,585045,1633625,847195,585061,585067,1371513,585099,585109,847291,585157] (by decide +kernel)⟩
def u438 : PLift (G 60887 61027) := ⟨b [1895895,5565913,585187,585189,1371633,585205,847351,585211,2682377,1371663,847385,1895969,847433,1371727] (by decide +kernel)⟩
def u439 : PLift (G 61027 61223) := ⟨b [585315,5828199,585331,847483,1371777,585379,585387,847553,1896137,1634005,8187615,2682593,847601,585499] (by decide +kernel)⟩
def u440 : PLift (G 61223 61381) := ⟨b [1371943,1896239,585541,585549,585571,847723,1896305,585619,585621,585627,1372063,1634221,847795,585667] (by decide +kernel)⟩
def u441 : PLift (G 61381 61543) := ⟨b [1634245,585691,847841,1372137,4517889,1372183,585757,847903,585771,1372207,585781,585795,1896519,847951] (by decide +kernel)⟩
def u442 : PLift (G 61543 61657) := ⟨b [847975,585835,847985,1896567,1896569,1372303,585891,3469481,585901,848059,2945215,585925,585931,585939] (by decide +kernel)⟩
def u443 : PLift (G 61657 61837) := ⟨b [1372377,585955,1372393,7663857,1634551,1372423,586005,1372443,1896737,1896759,586045,586069,586101,848251] (by decide +kernel)⟩
def u444 : PLift (G 61837 61991) := ⟨b [1634701,586131,586149,5042607,848311,1634773,848359,1372653,586237,848393,1372687,586267,1896989,586275] (by decide +kernel)⟩
def u445 : PLift (G 61991 62137) := ⟨b [3469863,586291,586299,2683457,4518487,848479,586341,848489,1897079,1634945,586387,1897127,848561,586419] (by decide +kernel)⟩
def u446 : PLift (G 62137 62303) := ⟨b [1897145,586429,848575,586459,586477,848623,848633,1372927,586501,586507,1897241,848705,848729,586587] (by decide +kernel)⟩
def u447 : PLift (G 62303 62483) := ⟨b [1373023,1635175,586611,1373047,848779,1897359,1373103,4518849,848849,1373143,1635323,848899,1373193,586765] (by decide +kernel)⟩
def u448 : PLift (G 62483 62633) := ⟨b [586771,2683937,586789,586795,586821,586827,586837,848995,586869,1897599,586885,586891,1373337,586915] (by decide +kernel)⟩
def u449 : PLift (G 62633 62801) := ⟨b [849065,2946223,586941,849091,849115,1373407,586989,587011,2684171,1897751,849185,1897769,1373493,849223] (by decide +kernel)⟩
def u450 : PLift (G 62801 62971) := ⟨b [849233,587107,849259,587139,849293,587157,849305,849329,1373623,3732937,1373647,3732945,587227,849401] (by decide +kernel)⟩
def u451 : PLift (G 62971 63127) := ⟨b [2684411,587269,1373703,587275,587277,587317,849463,587347,587355,1373793,849511,1373817,849535,849545] (by decide +kernel)⟩
def u452 : PLift (G 63127 63317) := ⟨b [849559,587419,587437,587467,587485,849631,1898219,1898249,1373967,587565,1636145,587587,4519759,1374033] (by decide +kernel)⟩
def u453 : PLift (G 63317 63439) := ⟨b [587605,587619,1374057,587635,849785,9762689,849799,849809,587677,849823,587685,1898417,587707,587709] (by decide +kernel)⟩
def u454 : PLift (G 63439 63587) := ⟨b [849871,587731,1374183,587755,849905,849919,587781,849931,849953,1374247,849965,587829,849991,1374297] (by decide +kernel)⟩
def u455 : PLift (G 63587 63691) := ⟨b [587875,587877,1898607,1898609,850039,587899,850049,587917,1374367,1898657,587947,587955,2947255,850121] (by decide +kernel)⟩
def u456 : PLift (G 63691 63809) := ⟨b [3995851,1374417,850135,1636573,3471591,1636591,850169,1374463,850193,588061,588069,1374513,1636663,588091] (by decide +kernel)⟩
def u457 : PLift (G 63809 64007) := ⟨b [850241,850255,7666015,4520289,588141,850289,1374583,1898909,588195,3471785,850361,588237,850409,588285] (by decide +kernel)⟩
def u458 : PLift (G 64007 64171) := ⟨b [1374727,588301,588307,1374753,588325,850495,1374787,2947665,588379,588397,588411,4520599,1374873,588445] (by decide +kernel)⟩
def u459 : PLift (G 64171 64333) := ⟨b [1899179,588475,588477,850649,1374943,3209959,588525,1899279,7666455,588571,588589,1637167,3472191,850759] (by decide +kernel)⟩
def u460 : PLift (G 64333 64567) := ⟨b [588621,588661,588669,850831,1375123,850865,1899447,588739,588741,588771,1899497,588787,1375233,850985] (by decide +kernel)⟩
def u461 : PLift (G 64567 64693) := ⟨b [850999,851009,588867,851023,851033,9239649,588901,1637485,1375347,1375353,588949,1637527,588955,4521127] (by decide +kernel)⟩
def u462 : PLift (G 64693 64879) := ⟨b [588981,851141,589005,1375467,589051,589069,1375503,851225,589099,851249,3472721,589141,1899879,851309] (by decide +kernel)⟩
def u463 : PLift (G 64879 65033) := ⟨b [1637743,2686331,589189,1899927,1899929,851359,851369,851383,3472841,589285,1375723,589299,589315,589317] (by decide +kernel)⟩
def u464 : PLift (G 65033 65171) := ⟨b [851465,1375773,1375783,851503,1900097,589387,589389,1900119,851551,589411,851561,589429,589435,1375887] (by decide +kernel)⟩
def u465 : PLift (G 65171 65327) := ⟨b [589459,589461,589467,1375903,589491,589501,851671,1375977,589555,589557,851719,589581,589597,589611] (by decide +kernel)⟩
def u466 : PLift (G 65327 65497) := ⟨b [1376047,1376073,589645,589659,851813,851825,851839,1376133,851851,1376143,1638301,1376167,2949033,1900487] (by decide +kernel)⟩
def u467 : PLift (G 65497 65617) := ⟨b [1900505,2949103,4521969,851969,589827,1376263,1638415,1376277,851995,589867,589869,589875,852031,852041] (by decide +kernel)⟩
def u468 : PLift (G 65617 65729) := ⟨b [3473489,589917,852065,852079,589939,852089,589965,1376407,589987,1638565,589995,2687153,590005,852151] (by decide +kernel)⟩
def u469 : PLift (G 65729 65899) := ⟨b [852161,2687171,1900769,852209,590077,2949393,590115,8192295,590125,852271,590131,852283,590155,2949465] (by decide +kernel)⟩
def u470 : PLift (G 65899 66067) := ⟨b [852331,852353,1376647,1900937,3473823,590245,590251,590269,852415,852425,590317,590325,852473,1376767] (by decide +kernel)⟩
def u471 : PLift (G 66067 66239) := ⟨b [852499,5833239,590371,852521,852535,590395,590397,852569,852593,3736185,590461,590467,2949775,590509] (by decide +kernel)⟩
def u472 : PLift (G 66239 66431) := ⟨b [4522687,852703,590581,5833469,1377057,1377063,590635,3474231,4522809,590661,852809,1377103,590691,590701] (by decide +kernel)⟩
def u473 : PLift (G 66431 66571) := ⟨b [1901439,852881,1377177,2687903,590755,590779,590787,590797,590811,5047265,590821,1639405,2687993,853001] (by decide +kernel)⟩
def u474 : PLift (G 66571 66739) := ⟨b [1901579,590875,853025,1901609,853049,590917,590931,590941,1377403,1377417,853133,853145,3474593,591021] (by decide +kernel)⟩
def u475 : PLift (G 66739 66889) := ⟨b [591027,853181,853183,853195,1901799,591085,1639673,591109,1901849,591139,591141,1377583,1377597,591171] (by decide +kernel)⟩
def u476 : PLift (G 66889 67049) := ⟨b [4523337,1639783,591211,853363,853375,591235,2688389,1901967,591261,1377697,591291,1902029,1377753,591331] (by decide +kernel)⟩
def u477 : PLift (G 67049 67187) := ⟨b [853481,1377777,591349,853505,2950663,1377823,1639985,1902137,591427,591429,1377873,591445,853601,591469] (by decide +kernel)⟩
def u478 : PLift (G 67187 67343) := ⟨b [591475,1640053,591499,591501,853649,2950803,853663,1377967,591549,3737287,1902281,853721,591595,853771] (by decide +kernel)⟩
def u479 : PLift (G 67343 67481) := ⟨b [1378063,591637,5048105,1902399,853831,853841,591699,591709,591715,591717,853865,853879,591741,591765] (by decide +kernel)⟩
def u480 : PLift (G 67481 67601) := ⟨b [853913,6096801,591781,591787,2951095,591811,2688971,1378257,591835,1902567,853999,854009,1902587,591877] (by decide +kernel)⟩
def u481 : PLift (G 67601 67763) := ⟨b [854033,1378327,591907,1902639,2951235,5048415,591987,591997,1378443,592021,1640605,3475623,854189,1640623] (by decide +kernel)⟩
def u482 : PLift (G 67763 67927) := ⟨b [592051,1378497,854215,1640653,2951385,854239,2689259,592117,3737859,592141,592155,592171,854323,854333] (by decide +kernel)⟩
def u483 : PLift (G 67927 68059) := ⟨b [854359,1640795,592221,854371,1378663,592245,854393,1378687,592267,592275,1378713,854455,5835209,1378773] (by decide +kernel)⟩
def u484 : PLift (G 68059 68227) := ⟨b [592347,1640935,1378807,592387,1903119,1378833,854573,592435,3476033,592459,1378927,3476081,592501,592507] (by decide +kernel)⟩
def u485 : PLift (G 68227 68449) := ⟨b [592515,854671,592549,1903287,1903289,1641175,2951913,4524799,1903379,592677,1903407,592725,1379163,1379167] (by decide +kernel)⟩
def u486 : PLift (G 68449 68597) := ⟨b [1903457,2689913,592765,592771,854921,2689931,854933,592795,1903529,1641395,592827,1379263,1379287,1641445] (by decide +kernel)⟩
def u487 : PLift (G 68597 68749) := ⟨b [592885,592899,855065,1903647,592947,592957,592971,1379407,592987,2952295,1379433,855161,1379457,855175] (by decide +kernel)⟩
def u488 : PLift (G 68749 68903) := ⟨b [1641613,855199,2690211,855209,855223,593101,593107,3738837,855295,3476751,5836049,593179,855329,593187] (by decide +kernel)⟩
def u489 : PLift (G 68903 69073) := ⟨b [1379623,593197,1379637,1379647,593235,593251,855425,5049737,1641875,593307,593317,855463,593349,593355] (by decide +kernel)⟩
def u490 : PLift (G 69073 69239) := ⟨b [2690513,593397,3476991,1379847,1379863,593437,2952735,593451,2952775,2690633,593485,593491,593509,855665] (by decide +kernel)⟩
def u491 : PLift (G 69239 69403) := ⟨b [1904247,855679,855689,593547,1379983,2690753,855749,1380057,855773,593659,593667,1380103,593677,1642265] (by decide +kernel)⟩
def u492 : PLift (G 69403 69557) := ⟨b [3739419,593715,3477303,855871,1380177,1642327,593755,855905,1904489,593779,593781,855929,855931,593827] (by decide +kernel)⟩
def u493 : PLift (G 69557 69779) := ⟨b [593845,856025,1380343,593941,1642525,593965,593979,1380417,2953293,856169,594027,856193,594051,1380487] (by decide +kernel)⟩
def u494 : PLift (G 69779 69941) := ⟨b [594067,856241,1904829,594115,2691269,1380553,2691287,856289,2691299,594165,594187,1904919,856361,856363] (by decide +kernel)⟩
def u495 : PLift (G 69941 70111) := ⟨b [594229,1904967,856423,594285,856433,594291,5050745,1642883,856471,1905059,594349,594355,1905087,856531] (by decide +kernel)⟩
def u496 : PLift (G 70111 70223) := ⟨b [1642975,594405,1642985,594411,594427,2691581,594445,594451,1380897,1905189,856615,4526647,3740217,1380927] (by decide +kernel)⟩
def u497 : PLift (G 70223 70379) := ⟨b [1380943,594517,594525,1643105,6099561,2953855,856721,1381017,1643173,856745,1905329,2953911,1643215,594661] (by decide +kernel)⟩
def u498 : PLift (G 70379 70529) := ⟨b [1643243,2691821,1381113,1381143,2691869,3478311,1643315,856889,856891,856913,1381207,4526937,594789,594795] (by decide +kernel)⟩
def u499 : PLift (G 70529 70667) := ⟨b [856961,1381257,594837,594859,594861,1381303,594877,1381327,594907,1643485,1905635,857071,1905665,857095] (by decide +kernel)⟩
def u500 : PLift (G 70667 70867) := ⟨b [594955,1381407,594997,595005,5837897,1381473,857201,857215,857225,1381543,857273,595131,4527297,595141] (by decide +kernel)⟩
def u501 : PLift (G 70867 70981) := ⟨b [857299,595165,857311,857323,595189,857345,1905927,3478793,857369,595237,1643815,595245,2954553,595267] (by decide +kernel)⟩
def u502 : PLift (G 70981 71147) := ⟨b [1643845,1905999,595285,2954583,4003171,1643887,2954623,1906067,595357,857513,2954673,857551,857561,1644007] (by decide +kernel)⟩
def u503 : PLift (G 71147 71293) := ⟨b [595435,857585,2954745,857599,595459,857623,1906217,2954817,595525,857681,1381977,857693,1381983,857719] (by decide +kernel)⟩
def u504 : PLift (G 71293 71411) := ⟨b [1382013,595605,1382047,1906337,595621,595627,1644205,595635,1382073,1644223,595651,595675,2954973,2954983] (by decide +kernel)⟩
def u505 : PLift (G 71411 71549) := ⟨b [595699,595701,595707,595717,595725,2955027,595741,1906479,1382193,1644343,595771,857935,857959,857969] (by decide +kernel)⟩
def u506 : PLift (G 71549 71713) := ⟨b [595837,1644415,595851,5052305,1382313,595885,858065,858079,1382383,4003831,595981,595987,595995,4528159] (by decide +kernel)⟩
def u507 : PLift (G 71713 71879) := ⟨b [1382433,858151,596029,11606097,858209,596077,1382527,1906817,596109,596125,596131,858281,1906869,596155] (by decide +kernel)⟩
def u508 : PLift (G 71879 71999) := ⟨b [2955463,1906889,858319,596187,596197,596205,596221,596229,596235,596251,596259,858415,596275,858425] (by decide +kernel)⟩
def u509 : PLift (G 71999 72161) := ⟨b [1907007,596307,858463,1382763,1382767,596341,1382793,596365,858521,596379,596389,1644967,596397,596427] (by decide +kernel)⟩
def u510 : PLift (G 72161 72287) := ⟨b [1645025,1382887,1907177,596461,596499,596509,858655,596515,596517,1907259,596541,858701,858703,1382997] (by decide +kernel)⟩
def u511 : PLift (G 72287 72481) := ⟨b [1383007,858739,1383033,1907345,596629,858785,858799,596667,1383103,1645285,3480303,596749,596755,1645333] (by decide +kernel)⟩
def u512 : PLift (G 72481 72649) := ⟨b [2956065,596781,1383217,1383223,596821,596835,3480423,858991,1383297,596901,859049,1383343,596931,1383367] (by decide +kernel)⟩
def u513 : PLift (G 72649 72797) := ⟨b [1907657,2956245,1907679,1383393,1645543,859121,596989,596995,2956303,1907735,597021,597027,597051,1383487] (by decide +kernel)⟩
def u514 : PLift (G 72797 72937) := ⟨b [597085,1383537,1383543,597147,597157,1645735,859315,1907897,597181,597189,597195,2956495,597211,2694371] (by decide +kernel)⟩
def u515 : PLift (G 72937 73063) := ⟨b [1383657,597237,859385,4529407,597261,859409,597285,1908017,597301,597307,597325,859471,597331,597349] (by decide +kernel)⟩
def u516 : PLift (G 73063 73303) := ⟨b [859495,3480951,597379,859553,1383847,597421,1908149,597469,597477,1646101,859675,597547,859709,859723] (by decide +kernel)⟩
def u517 : PLift (G 73303 73459) := ⟨b [1384023,597597,859759,597619,859783,2956945,1384083,2956953,597667,597675,2694857,597709,859865,597741] (by decide +kernel)⟩
def u518 : PLift (G 73459 73607) := ⟨b [597747,859903,1646341,597771,597805,597811,859961,597835,859985,3481433,597859,1384303,597877,597885] (by decide +kernel)⟩
def u519 : PLift (G 73607 73751) := ⟨b [1384327,5054345,597901,597925,597931,597939,860105,3743695,3743697,597981,597987,597997,1646585,1384447] (by decide +kernel)⟩
def u520 : PLift (G 73751 73939) := ⟨b [3481623,598045,598059,860215,860251,1384543,1384567,1908857,598147,598155,598165,598171,1384617,598195] (by decide +kernel)⟩
def u521 : PLift (G 73939 74099) := ⟨b [598227,1384663,860383,860393,598261,1646863,1909025,598309,598315,860479,1646915,3744087,1384797,598381] (by decide +kernel)⟩
def u522 : PLift (G 74099 74219) := ⟨b [598387,598389,598419,1384863,598437,3482031,1909169,1384887,860609,598477,1384917,1647065,598491,5054945] (by decide +kernel)⟩
def u523 : PLift (G 74219 74381) := ⟨b [598507,2957815,1384977,1909287,860719,1385013,860729,3220039,598605,1385043,1385073,598645,598651,1385097] (by decide +kernel)⟩
def u524 : PLift (G 74381 74531) := ⟨b [598669,1385103,598699,1385133,598707,860873,3482321,598741,2958055,860921,598795,598797,3482393,860959] (by decide +kernel)⟩
def u525 : PLift (G 74531 74713) := ⟨b [598819,2958135,860993,1385287,598861,598875,598885,861041,598899,861055,598941,1385407,598987,598995] (by decide +kernel)⟩
def u526 : PLift (G 74713 74843) := ⟨b [2696153,599005,1909727,861161,599019,599035,2958343,5055497,599059,599067,1385517,1647685,861259,1909839] (by decide +kernel)⟩
def u527 : PLift (G 74843 75011) := ⟨b [599131,1385577,599149,599157,861305,861319,599179,861329,1385623,1385643,4531377,599221,1647805,861391] (by decide +kernel)⟩
def u528 : PLift (G 75011 75181) := ⟨b [1647875,599301,861449,599317,599325,861473,861511,599371,599397,599421,599437,861593,1385887,1910177] (by decide +kernel)⟩
def u529 : PLift (G 75181 75329) := ⟨b [599469,1910201,861641,599499,1385937,861655,599515,3483111,599541,599557,599565,3483161,861739,599611] (by decide +kernel)⟩
def u530 : PLift (G 75329 75503) := ⟨b [861761,1386057,599635,861785,861799,861809,599677,861823,861833,861835,1386127,5056167,599725,5056215] (by decide +kernel)⟩
def u531 : PLift (G 75503 75619) := ⟨b [1386223,861943,861953,1386247,599821,599827,599829,1386273,599845,599859,4532025,1386303,599899,862049] (by decide +kernel)⟩
def u532 : PLift (G 75619 75767) := ⟨b [599907,599917,862073,599941,599947,1648543,599971,862121,1386423,599995,599997,2959305,600019,1386463] (by decide +kernel)⟩
def u533 : PLift (G 75767 75941) := ⟨b [1386487,600061,1648645,1386507,2697233,600085,600109,862265,1386573,600157,600171,1386633,862363,2697377] (by decide +kernel)⟩
def u534 : PLift (G 75941 76099) := ⟨b [600229,862399,600267,1386703,600277,2959575,600285,862433,1386723,1911039,3221767,2959663,1911089,600379] (by decide +kernel)⟩
def u535 : PLift (G 76099 76259) := ⟨b [1911107,1386823,862555,4532577,600435,600445,862591,600451,862639,1386933,1649095,862675,1911257,600541] (by decide +kernel)⟩
def u536 : PLift (G 76259 76441) := ⟨b [600547,600549,600571,862721,862735,1387053,1387063,1387087,2959953,600667,862819,600691,862853,1387143] (by decide +kernel)⟩
def u537 : PLift (G 76441 76597) := ⟨b [2960025,1387183,1649335,862913,1387207,600781,600795,1911519,862951,1387257,600829,862975,4533009,3746595] (by decide +kernel)⟩
def u538 : PLift (G 76597 76771) := ⟨b [1911605,600891,1387327,1911639,1649513,863083,600955,863105,1911687,863129,601005,601021,1387473,601045] (by decide +kernel)⟩
def u539 : PLift (G 76771 76919) := ⟨b [601059,1387497,601069,4533249,1911827,601117,7679007,1387557,1387567,1911879,2698313,601171,601195,863345] (by decide +kernel)⟩
def u540 : PLift (G 76919 77093) := ⟨b [3484791,2698383,601237,863393,863395,3484863,601291,1912025,863455,601317,1912049,863479,601357,863513] (by decide +kernel)⟩
def u541 : PLift (G 77093 77261) := ⟨b [601381,1912109,3485009,863573,863585,5582191,601459,1650055,863633,601501,601525,863671,601531,863681] (by decide +kernel)⟩
def u542 : PLift (G 77261 77383) := ⟨b [601549,1387983,601555,601557,2960863,601579,601605,601611,601627,863779,3747367,863791,863801,1388097] (by decide +kernel)⟩
def u543 : PLift (G 77383 77543) := ⟨b [863815,863849,601707,863863,1388167,1912479,601765,1650343,863921,863923,601797,863945,1912529,1388247] (by decide +kernel)⟩
def u544 : PLift (G 77543 77659) := ⟨b [1388263,601837,1650415,1388277,601851,3485441,601861,601875,3485463,601899,2699057,601909,3485513,864079] (by decide +kernel)⟩
def u545 : PLift (G 77659 77783) := ⟨b [601947,864113,1388407,3747705,601987,3747727,1912721,1650583,602011,602019,864175,602035,2961345,602061] (by decide +kernel)⟩
def u546 : PLift (G 77783 77977) := ⟨b [1388503,1388517,1912809,602101,864271,864281,1388583,602155,602181,3747915,3747945,602221,2961535,864401] (by decide +kernel)⟩
def u547 : PLift (G 77977 78157) := ⟨b [1388697,864415,2961583,864439,864449,1913039,864473,1913057,602347,3223807,602389,2961705,864569,864571] (by decide +kernel)⟩
def u548 : PLift (G 78157 78301) := ⟨b [1651021,864595,1388887,602461,602467,2961775,1388913,602491,602517,864665,5058977,602547,1651141,864715] (by decide +kernel)⟩
def u549 : PLift (G 78301 78497) := ⟨b [1651165,602595,3748327,602605,602629,602635,1389087,3486273,864859,602725,1651303,602755,1913487,864919] (by decide +kernel)⟩
def u550 : PLift (G 78497 78643) := ⟨b [864929,864941,864943,602805,602827,602829,1389273,865001,602859,1389297,865015,865025,865039,1389343] (by decide +kernel)⟩
def u551 : PLift (G 78643 78803) := ⟨b [2962227,2962233,865085,1913699,1389417,602995,865145,1913729,865169,603067,2700221,603075,2962375,603085] (by decide +kernel)⟩
def u552 : PLift (G 78803 78977) := ⟨b [603091,865241,865255,3486711,1389573,865289,603165,1389607,2962473,603181,2700341,865351,865361,603229] (by decide +kernel)⟩
def u553 : PLift (G 78977 79153) := ⟨b [865409,865411,603277,1914039,1651903,603331,1389783,865519,1389823,1651975,603421,603427,603435,3487023] (by decide +kernel)⟩
def u554 : PLift (G 79153 79309) := ⟨b [2700593,865591,603469,1389907,865625,3487073,603517,865663,865673,603547,1389993,865711,603571,603589] (by decide +kernel)⟩
def u555 : PLift (G 79309 79433) := ⟨b [603597,1914327,1390053,865769,603637,1914365,1390087,603667,1390113,603685,865831,603699,865855,603715] (by decide +kernel)⟩
def u556 : PLift (G 79433 79621) := ⟨b [865865,1652315,1652345,1390213,603819,1914545,603837,1914567,1914569,2701019,603877,866033,3749625,603901] (by decide +kernel)⟩
def u557 : PLift (G 79621 79801) := ⟨b [603909,866059,3487503,3487505,1390377,2701109,866119,2701131,1390413,866129,603987,604045,866201,1390497] (by decide +kernel)⟩
def u558 : PLift (G 79801 79903) := ⟨b [6109113,604099,604101,866249,1390543,604117,866273,604131,1390567,604149,604155,1914881,866321,604189] (by decide +kernel)⟩
def u559 : PLift (G 79903 80077) := ⟨b [866335,604195,866371,1390663,1390687,604261,604267,604275,604285,866431,604309,2963623,604339,866503] (by decide +kernel)⟩
def u560 : PLift (G 80077 80231) := ⟨b [604365,604395,2963695,604429,604435,1653013,866585,866599,1653037,866609,2963775,1390927,3750225,604509] (by decide +kernel)⟩
def u561 : PLift (G 80231 80369) := ⟨b [1915239,1915241,866671,604539,866695,866705,2963863,866719,604597,604605,2963913,604629,604635,604651] (by decide +kernel)⟩
def u562 : PLift (G 80369 80567) := ⟨b [866801,604675,866839,604717,1391167,1915457,4536919,1391193,866921,604779,866945,866959,866969,604845] (by decide +kernel)⟩
def u563 : PLift (G 80567 80687) := ⟨b [1391287,867031,604891,604899,604909,604915,604917,604939,867089,604957,867103,604965,867113,867115] (by decide +kernel)⟩
def u564 : PLift (G 80687 80831) := ⟨b [1391407,604989,1391433,1915745,605035,605037,2964345,867209,605067,1391503,605077,605091,5061545,605107] (by decide +kernel)⟩
def u565 : PLift (G 80831 81001) := ⟨b [1915839,1391553,867281,867295,867329,605197,867343,1653781,605211,5061665,605221,1915961,1391683,605277] (by decide +kernel)⟩
def u566 : PLift (G 81001 81101) := ⟨b [2964585,1653877,867449,605307,1391743,1653895,1653905,1391763,1391767,1916057,1916079,605365,605371,1391817] (by decide +kernel)⟩
def u567 : PLift (G 81101 81283) := ⟨b [605389,2964703,605419,1654021,605451,605461,1654045,605485,1654063,605491,1391943,867665,1916247,867713] (by decide +kernel)⟩
def u568 : PLift (G 81283 81439) := ⟨b [605571,605581,605587,605595,3227059,1654207,605637,867785,2964943,605659,605661,867833,1916417,2965005] (by decide +kernel)⟩
def u569 : PLift (G 81439 81619) := ⟨b [867871,1392177,1392183,605797,605805,1392247,867965,867979,1916559,1392273,1654423,605851,868001,605899] (by decide +kernel)⟩
def u570 : PLift (G 81619 81749) := ⟨b [868051,605917,605925,1392367,2965233,868099,1916679,868109,868121,605989,868135,605995,868159,868169] (by decide +kernel)⟩
def u571 : PLift (G 81749 81929) := ⟨b [606037,3227489,2965353,606061,868231,1392537,1916847,868279,2965437,606157,868315,606187,606189,868351] (by decide +kernel)⟩
def u572 : PLift (G 81929 82037) := ⟨b [868361,868363,1392657,1392663,868385,1392687,606259,606261,606291,1392727,3489881,2965597,5849189,2965615] (by decide +kernel)⟩
def u573 : PLift (G 82037 82207) := ⟨b [606325,4014199,606339,606355,868505,3490001,1655003,1655005,1392873,606451,606459,5587207,2703629,1392913] (by decide +kernel)⟩
def u574 : PLift (G 82207 82351) := ⟨b [868639,868649,606507,1392943,1917239,1392957,868673,1655125,606555,1655143,606589,606595,606627,868781] (by decide +kernel)⟩
def u575 : PLift (G 82351 82507) := ⟨b [868783,868793,606661,606675,1393113,606709,868889,1393183,606757,868903,606771,1393207,606781,1655363] (by decide +kernel)⟩
def u576 : PLift (G 82507 82651) := ⟨b [606795,868961,868963,606837,1917567,1917569,868999,1655435,1655455,869033,2966193,606901,606907,1393353] (by decide +kernel)⟩
def u577 : PLift (G 82651 82811) := ⟨b [606939,2704097,869131,1655585,607011,1393447,1917737,607045,869191,607051,607069,607075,869225,3490671] (by decide +kernel)⟩
def u578 : PLift (G 82811 83009) := ⟨b [607099,607101,607125,1393567,607171,869321,607179,869335,869345,607227,869395,607269,607285,607291] (by decide +kernel)⟩
def u579 : PLift (G 83009 83207) := ⟨b [869441,869455,869479,607347,1393783,3753087,3753093,1918097,607381,607389,607405,1393857,869609,607491] (by decide +kernel)⟩
def u580 : PLift (G 83207 83341) := ⟨b [1393927,607507,1918229,1393947,1918239,1918241,607531,1393977,607555,607557,869705,607587,3229039,607627] (by decide +kernel)⟩
def u581 : PLift (G 83341 83471) := ⟨b [2704781,607645,869815,607677,1918407,1918409,1394127,869849,1394143,3229159,607725,607731,3491321,607747] (by decide +kernel)⟩
def u582 : PLift (G 83471 83641) := ⟨b [2967055,607765,2704937,869969,607845,869993,607851,607867,1918599,607885,870041,1394337,607909,5064375] (by decide +kernel)⟩
def u583 : PLift (G 83641 83843) := ⟨b [1918649,1394373,1394383,3491561,1656565,608005,1656583,1394457,2967345,1394493,870209,870223,608101,1394553] (by decide +kernel)⟩
def u584 : PLift (G 83843 84017) := ⟨b [608131,1394577,1656733,870305,608179,1394623,870343,870353,608221,608227,870401,1394703,608275,1656875] (by decide +kernel)⟩
def u585 : PLift (G 84017 84181) := ⟨b [870449,1394767,608341,608347,1919069,608355,870521,3491993,870559,608419,870569,1394863,608451,608467] (by decide +kernel)⟩
def u586 : PLift (G 84181 84319) := ⟨b [608469,1919199,2967783,870643,608509,1657087,608517,2967823,1394967,1394983,608587,870739,1395033,608605] (by decide +kernel)⟩
def u587 : PLift (G 84319 84463) := ⟨b [1657183,608635,608637,870809,608677,870823,870833,1395127,608709,1919439,608725,608731,870881,1395177] (by decide +kernel)⟩
def u588 : PLift (G 84463 84649) := ⟨b [1395183,608755,1919489,608787,4016663,608797,870953,608811,608821,5065287,870991,608877,608917,1657495] (by decide +kernel)⟩
def u589 : PLift (G 84649 84793) := ⟨b [3492521,608941,608947,2706113,608979,2968281,608989,871145,3492591,609019,871169,1657615,1919769,609075] (by decide +kernel)⟩
def u590 : PLift (G 84793 84979) := ⟨b [1395513,871241,871243,609115,871289,609147,871301,871303,1395633,871351,609235,2968545,871399,871409] (by decide +kernel)⟩
def u591 : PLift (G 84979 85121) := ⟨b [609267,871423,3492881,1920029,609315,609325,871481,609349,1920089,871519,1657955,609381,1395823,609397] (by decide +kernel)⟩
def u592 : PLift (G 85121 85297) := ⟨b [1657985,609421,609435,871591,871625,1920207,5852369,1658077,1395943,871661,609525,871675,1395967,609547] (by decide +kernel)⟩
def u593 : PLift (G 85297 85451) := ⟨b [4017457,1396023,871745,609619,1396053,871793,871795,4541817,1658245,609699,609715,1658293,1920447,871879] (by decide +kernel)⟩
def u594 : PLift (G 85451 85619) := ⟨b [609739,609741,871901,1396207,1396233,609805,609811,3755547,609837,609859,872009,609885,872033,1396327] (by decide +kernel)⟩
def u595 : PLift (G 85619 85781) := ⟨b [1658483,2707061,609915,872071,609931,609949,1396387,609957,609979,1396423,1658575,610005,610021,3755767] (by decide +kernel)⟩
def u596 : PLift (G 85781 85933) := ⟨b [610069,872225,872249,610107,610117,872263,610125,872275,1396567,610141,872321,872335,610197,610219] (by decide +kernel)⟩
def u597 : PLift (G 85933 86137) := ⟨b [1396653,2969575,872431,1921019,1396737,610315,610317,610357,1396797,610371,2969695,1396833,610405,610419] (by decide +kernel)⟩
def u598 : PLift (G 86137 86269) := ⟨b [1396857,872575,3756177,1921179,610467,1396903,610485,872633,2969793,872671,610531,872681,1396977,872695] (by decide +kernel)⟩
def u599 : PLift (G 86269 86389) := ⟨b [1659133,2969871,610579,610581,872729,872743,610611,610629,3494223,2707793,610645,872801,872803,872813] (by decide +kernel)⟩
def u600 : PLift (G 86389 86539) := ⟨b [610677,2969983,610701,1397143,872873,610741,610749,610755,610765,610779,610789,1659373,610819,610821] (by decide +kernel)⟩
def u601 : PLift (G 86539 86743) := ⟨b [872971,872993,610861,610867,873019,873031,610915,610917,610965,3494561,610981,1921719,1659583,873161] (by decide +kernel)⟩
def u602 : PLift (G 86743 86929) := ⟨b [873175,873185,873199,1659635,1397503,611101,611125,611131,611139,2708297,611149,611157,611211,1397647] (by decide +kernel)⟩
def u603 : PLift (G 86929 87103) := ⟨b [3756945,611227,1921959,873391,873401,611269,873425,611299,1397733,611325,873473,5067785,4543519,611371] (by decide +kernel)⟩
def u604 : PLift (G 87103 87253) := ⟨b [873535,611395,1922127,1922129,1659997,611437,873583,611467,611469,873619,3495083,2708661,873655,611539] (by decide +kernel)⟩
def u605 : PLift (G 87253 87421) := ⟨b [611541,873689,1397997,873713,611581,611587,1398033,611605,611611,1398057,5068095,1398103,611691,1398127] (by decide +kernel)⟩
def u606 : PLift (G 87421 87553) := ⟨b [1660285,611715,1398153,611731,1398193,7689657,611779,611797,873943,611805,611811,611827,4806133,611835] (by decide +kernel)⟩
def u607 : PLift (G 87553 87679) := ⟨b [1398273,873989,873991,874015,611875,611877,611901,1398343,611917,1660495,874073,874075,4544097,2971255] (by decide +kernel)⟩
def u608 : PLift (G 87679 87811) := ⟨b [874111,611971,1922699,4544145,611989,1922727,2971305,1922747,1398463,874183,1398487,1398513,612085,1398523] (by decide +kernel)⟩
def u609 : PLift (G 87811 87977) := ⟨b [612099,874265,612141,612157,612165,874313,1398607,7690087,612205,2709371,874375,1922967,3757977,612261] (by decide +kernel)⟩
def u610 : PLift (G 87977 88211) := ⟨b [874409,1660855,1660865,612291,1398727,612307,612325,612357,8214543,612381,1398837,2971713,874601,1398897] (by decide +kernel)⟩
def u611 : PLift (G 88211 88411) := ⟨b [612499,1398943,612525,874673,612547,612549,874721,612589,9001217,1399047,874769,874771,612667,612685] (by decide +kernel)⟩
def u612 : PLift (G 88411 88609) := ⟨b [612699,1661287,612715,1399183,612757,2972055,612781,612787,2709953,612811,612835,612877,4020751,1399327] (by decide +kernel)⟩
def u613 : PLift (G 88609 88793) := ⟨b [4545057,612931,875083,1399377,612949,875095,612955,1923689,875153,4545177,613029,1923755,2972355,613077] (by decide +kernel)⟩
def u614 : PLift (G 88793 88897) := ⟨b [875225,1923807,1923809,1399527,613099,1399533,875249,613107,613131,613141,613149,613155,4021033,613171] (by decide +kernel)⟩
def u615 : PLift (G 88897 89057) := ⟨b [2972481,875335,6118231,875369,875383,1923977,1399713,613285,613291,875441,1399737,613309,7691217,613339] (by decide +kernel)⟩
def u616 : PLift (G 89057 89209) := ⟨b [875489,613357,1661935,613371,1399807,613389,613395,1924121,1661983,1399843,1399857,875585,613477,613491] (by decide +kernel)⟩
def u617 : PLift (G 89209 89381) := ⟨b [5856377,613501,875659,3759247,613525,613549,613557,875705,1400013,1400023,613605,3497201,1400083,613659] (by decide +kernel)⟩
def u618 : PLift (G 89381 89519) := ⟨b [613669,613675,875825,1924407,613701,875849,2973015,613731,2973033,613747,613765,613779,613789,875945] (by decide +kernel)⟩
def u619 : PLift (G 89519 89653) := ⟨b [2973103,3759537,875959,613821,875993,613851,1400287,3497463,613885,876031,613891,613899,613915,876065] (by decide +kernel)⟩
def u620 : PLift (G 89653 89819) := ⟨b [4546101,876089,2711099,613957,1662535,876113,1924697,876185,3497631,876199,614067,1400503,1400517,1924817] (by decide +kernel)⟩
def u621 : PLift (G 89819 89963) := ⟨b [614107,614109,1400553,1924847,876281,614155,1924899,876329,614187,614197,614205,876355,614227,876391] (by decide +kernel)⟩
def u622 : PLift (G 89963 90071) := ⟨b [614251,1400697,876415,614277,3497873,1662871,614299,876449,3760035,1400743,876463,614341,614347,614355] (by decide +kernel)⟩
def u623 : PLift (G 90071 90187) := ⟨b [1925079,2711513,876521,614395,6119433,876559,614437,614451,614461] (by decide +kernel)⟩
def u624 : PLift (G 90187 90263) := ⟨b [614475,4546639,614485,876631,614491,5857385,614515,1925247,1400967] (by decide +kernel)⟩
def u625 : PLift (G 90263 90379) := ⟨b [1400983,876703,876713,6119601,1401033,876785,2973943,614659,1401093] (by decide +kernel)⟩
def u626 : PLift (G 90379 90481) := ⟨b [614667,614685,1663265,876835,1401127,614725,3498311,614757,876905] (by decide +kernel)⟩
def u627 : PLift (G 90481 90599) := ⟨b [3760497,614787,876943,614811,1401247,1925537,614821,614835,1401303] (by decide +kernel)⟩
def u628 : PLift (G 90599 90697) := ⟨b [2974183,877049,877051,877063,877073,1401367,614947,614965,877111] (by decide +kernel)⟩
def u629 : PLift (G 90697 90823) := ⟨b [1401417,877135,1663573,615019,615037,877219,1401513,615091,877253] (by decide +kernel)⟩
def u630 : PLift (G 90823 90917) := ⟨b [1663687,877265,4547289,1401567,1401583,1401607,615189,1401627,1925919] (by decide +kernel)⟩
def u631 : PLift (G 90917 91033) := ⟨b [615205,2974515,615235,615259,877409,615277,1401717,2974593,615307] (by decide +kernel)⟩
def u632 : PLift (G 91033 91141) := ⟨b [1401753,1926087,4547529,877529,615387,1663985,1401847,1926137,615427] (by decide +kernel)⟩
def u633 : PLift (G 91141 91237) := ⟨b [1664005,1926159,1926161,1664023,615451,877615,877625,2974783,615517] (by decide +kernel)⟩
def u634 : PLift (G 91237 91331) := ⟨b [1664101,1401963,4547697,615541,615571,615579,1402017,877735,2712749] (by decide +kernel)⟩
def u635 : PLift (G 91331 91423) := ⟨b [615619,2974951,1926377,877805,4547829,615675,6120705,615685,615699] (by decide +kernel)⟩
def u636 : PLift (G 91423 91529) := ⟨b [877855,877865,1664317,877889,615747,1402183,615781,615787,2712953] (by decide +kernel)⟩
def u637 : PLift (G 91529 91639) := ⟨b [877961,615829,615859,1402293,878009,1402303,878023,615909,1926639] (by decide +kernel)⟩
def u638 : PLift (G 91639 91781) := ⟨b [878071,878105,615979,1402423,2975295,616021,2713193,616045,616059] (by decide +kernel)⟩
def u639 : PLift (G 91781 91873) := ⟨b [616069,3499673,878239,616099,616101,1402543,616125,878273,616155] (by decide +kernel)⟩
def u640 : PLift (G 91873 91969) := ⟨b [1402593,616197,3499793,616227,1402663,878383,1926965,4024121,1402687] (by decide +kernel)⟩
def u641 : PLift (G 91969 92107) := ⟨b [3499841,616285,616291,878441,878465,1927049,1664915,616365,616371] (by decide +kernel)⟩
def u642 : PLift (G 92107 92203) := ⟨b [616395,3499983,878551,1402863,878585,616461,1665041,878611,616477] (by decide +kernel)⟩
def u643 : PLift (G 92203 92297) := ⟨b [616491,616507,1665085,878659,1402953,616525,616531,616539,2713709] (by decide +kernel)⟩
def u644 : PLift (G 92297 92377) := ⟨b [878729,1927319,1665181,616621,1403067,1403073,878789,616651,878801] (by decide +kernel)⟩
def u645 : PLift (G 92377 92459) := ⟨b [1927385,616669,878815,616675,3500271,9005297,616701,616707,1665295] (by decide +kernel)⟩
def u646 : PLift (G 92459 92567) := ⟨b [616747,616749,616755,1665343,878921,1403223,616795,1927559,616845] (by decide +kernel)⟩
def u647 : PLift (G 92567 92657) := ⟨b [1403287,8219033,1665445,1403313,2976207,616915,1927647,2976225,879079] (by decide +kernel)⟩
def u648 : PLift (G 92657 92723) := ⟨b [879089,616957,879103,879113,879115,616981,616987,616995,617005] (by decide +kernel)⟩
def u649 : PLift (G 92723 92809) := ⟨b [617011,1403457,879185,6908505,879199,617067,617077,1665655,879233] (by decide +kernel)⟩
def u650 : PLift (G 92809 92899) := ⟨b [3762825,1665685,1927839,879281,1403577,617149,1665727,617155,1403613] (by decide +kernel)⟩
def u651 : PLift (G 92899 93001) := ⟨b [1927907,879353,1403647,617229,2976535,617245,1665823,617275,879425] (by decide +kernel)⟩
def u652 : PLift (G 93001 93113) := ⟨b [3763017,1403767,617341,617347,617365,617371,879521,2714537,1403823] (by decide +kernel)⟩
def u653 : PLift (G 93113 93229) := ⟨b [879545,1665995,1665997,617427,879583,2976753,617467,879619,1928207] (by decide +kernel)⟩
def u654 : PLift (G 93229 93287) := ⟨b [1666093,2976823,3501113,617539,617541,879689,1403983,879713,617571] (by decide +kernel)⟩
def u655 : PLift (G 93287 93407) := ⟨b [1404007,617595,879751,617611,879761,1404057,617659,879809,1404103] (by decide +kernel)⟩
def u656 : PLift (G 93407 93497) := ⟨b [1404127,617707,617715,879895,1928487,9268521,1666351,617779,617781] (by decide +kernel)⟩
def u657 : PLift (G 93497 93601) := ⟨b [879929,1404223,617811,2977113,1404273,617845,879991,1404283,880013] (by decide +kernel)⟩
def u658 : PLift (G 93601 93761) := ⟨b [5860769,880039,617917,1404357,617971,617989,1404423,3501591,880171] (by decide +kernel)⟩
def u659 : PLift (G 93761 93889) := ⟨b [1666625,618051,1928795,880241,618099,618115,618139,880303,1404607] (by decide +kernel)⟩
def u660 : PLift (G 93889 93967) := ⟨b [3763905,618181,618189,2977495,1404633,618211,4026097,618229,618237] (by decide +kernel)⟩
def u661 : PLift (G 93967 94057) := ⟨b [2977551,618259,880411,1404703,2977581,1404727,3501881,4026193,880481] (by decide +kernel)⟩
def u662 : PLift (G 94057 94153) := ⟨b [1929065,880495,3501951,618387,618397,880543,618405,880553,1929159] (by decide +kernel)⟩
def u663 : PLift (G 94153 94291) := ⟨b [1404873,880601,2977785,1667071,880651,618517,618541,1667125,1404993] (by decide +kernel)⟩
def u664 : PLift (G 94291 94379) := ⟨b [618579,618595,1667173,1929329,880759,618619,1405063,618637,880783] (by decide +kernel)⟩
def u665 : PLift (G 94379 94463) := ⟨b [618667,618685,880831,618709,618715,1405153,1929447,2978025,1405167] (by decide +kernel)⟩
def u666 : PLift (G 94463 94559) := ⟨b [1405183,618765,618771,1405233,880961,2715971,618829,880975,618835] (by decide +kernel)⟩
def u667 : PLift (G 94559 94651) := ⟨b [2978143,3764577,618861,1405303,1405317,1405323,881045,618909,881081] (by decide +kernel)⟩
def u668 : PLift (G 94651 94781) := ⟨b [618939,1405407,1405413,618997,619011,1405447,619035,2716211,2716217] (by decide +kernel)⟩
def u669 : PLift (G 94781 94849) := ⟨b [619069,619077,881225,619099,619107,1405543,619125,881273,1405567] (by decide +kernel)⟩
def u670 : PLift (G 94849 94993) := ⟨b [1929857,1405593,881321,881335,619195,619221,619237,1667815,881393] (by decide +kernel)⟩
def u671 : PLift (G 94993 95087) := ⟨b [2716433,881431,619291,881441,619309,619315,1405783,881503,619371] (by decide +kernel)⟩
def u672 : PLift (G 95087 95177) := ⟨b [1405807,3502961,619381,619389,1405827,2978695,1930139,881575,881585] (by decide +kernel)⟩
def u673 : PLift (G 95177 95257) := ⟨b [881609,619477,3503063,619491,881645,619507,2978815,1405953,1930247] (by decide +kernel)⟩
def u674 : PLift (G 95257 95339) := ⟨b [1405977,619549,619555,881705,1930287,881719,881743,1406037,1406047] (by decide +kernel)⟩
def u675 : PLift (G 95339 95443) := ⟨b [619627,881801,881815,881825,1930409,619701,881851,619717,881873] (by decide +kernel)⟩
def u676 : PLift (G 95443 95539) := ⟨b [881875,619749,1406187,11367663,4551927,619771,619795,881959,619819] (by decide +kernel)⟩
def u677 : PLift (G 95539 95629) := ⟨b [881971,619837,881993,3765585,619869,619885,1406323,1406337,882053] (by decide +kernel)⟩
def u678 : PLift (G 95629 95737) := ⟨b [619917,882065,619939,619989,619995,1406433,620005,620011,620019] (by decide +kernel)⟩
def u679 : PLift (G 95737 95819) := ⟨b [1406457,1406467,1930781,1406503,620077,882223,882233,882235,620101] (by decide +kernel)⟩
def u680 : PLift (G 95819 95929) := ⟨b [620107,2717297,1668733,882305,3503753,620179,882343,620205,882355] (by decide +kernel)⟩
def u681 : PLift (G 95929 96017) := ⟨b [6911673,620235,620245,882391,882403,620275,1668853,1931009,620301] (by decide +kernel)⟩
def u682 : PLift (G 96017 96167) := ⟨b [882449,620331,620341,620347,882511,1406817,882569,620437,1406877] (by decide +kernel)⟩
def u683 : PLift (G 96167 96263) := ⟨b [1406887,620467,1669045,882631,620499,620509,1406943,882665,620547] (by decide +kernel)⟩
def u684 : PLift (G 96263 96353) := ⟨b [1406983,620557,882713,2979873,620581,620611,882761,2717771,1407057] (by decide +kernel)⟩
def u685 : PLift (G 96353 96469) := ⟨b [882785,882809,882833,1669283,2980015,620731,620739,1407177,620749] (by decide +kernel)⟩
def u686 : PLift (G 96469 96581) := ⟨b [2717909,2980063,882919,1407213,882929,620805,1407247,1407273,620845] (by decide +kernel)⟩
def u687 : PLift (G 96581 96703) := ⟨b [620869,620875,1669453,2980185,620931,1931669,620955,1931679,1931705] (by decide +kernel)⟩
def u688 : PLift (G 96703 96787) := ⟨b [883135,621019,883169,621027,621037,1407477,1407483,5863937,621067] (by decide +kernel)⟩
def u689 : PLift (G 96787 96893) := ⟨b [621075,621085,1669663,621109,1407543,621115,883279,621139,883289] (by decide +kernel)⟩
def u690 : PLift (G 96893 96997) := ⟨b [621181,621195,2980495,621219,883385,1931967,621261,883411,621277] (by decide +kernel)⟩
def u691 : PLift (G 96997 97117) := ⟨b [621285,883433,1932011,1407727,621309,883471,883505,1932089,1407823] (by decide +kernel)⟩
def u692 : PLift (G 97117 97213) := ⟨b [621405,1407847,3505023,621445,883591,883601,2718611,1407897,621475] (by decide +kernel)⟩
def u693 : PLift (G 97213 97369) := ⟨b [1407933,1670095,883673,1670123,621571,621589,883735,1408047,1408087] (by decide +kernel)⟩
def u694 : PLift (G 97369 97453) := ⟨b [1932377,621661,621667,621669,621675,621685,883855,1670293,9796769] (by decide +kernel)⟩
def u695 : PLift (G 97453 97553) := ⟨b [621741,621747,1408183,621787,1932509,1932519,621811,621835,621837] (by decide +kernel)⟩
def u696 : PLift (G 97553 97649) := ⟨b [883985,2981145,621859,884009,621867,1408303,1408327,4554057,621901] (by decide +kernel)⟩
def u697 : PLift (G 97649 97789) := ⟨b [884081,621939,884105,1408407,2981295,3505601,884203,4554225,622075] (by decide +kernel)⟩
def u698 : PLift (G 97789 97871) := ⟨b [622077,622101,622117,1670705,622131,1408567,3505721,622147,622149] (by decide +kernel)⟩
def u699 : PLift (G 97871 97973) := ⟨b [1932879,1670743,622171,6127231,884359,622219,1408663,884393,1408687] (by decide +kernel)⟩
def u700 : PLift (G 97973 98101) := ⟨b [622261,622275,884441,2719451,1933025,3505913,1408767,884489,1670945] (by decide +kernel)⟩
def u701 : PLift (G 98101 98251) := ⟨b [622389,622411,884561,1408863,622467,1408927,622501,622509,884659] (by decide +kernel)⟩
def u702 : PLift (G 98251 98347) := ⟨b [622539,2719697,622557,884729,622587,1671181,884753,884755,1409047] (by decide +kernel)⟩
def u703 : PLift (G 98347 98443) := ⟨b [622635,884801,1409097,622675,622677,1671271,622699,622707,622717] (by decide +kernel)⟩
def u704 : PLift (G 98443 98533) := ⟨b [622731,622741,622747,884899,2719913,884911,1933499,622795,1933527] (by decide +kernel)⟩
def u705 : PLift (G 98533 98641) := ⟨b [622821,1409263,884993,622851,622861,622885,1933629,622915,1933647] (by decide +kernel)⟩
def u706 : PLift (G 98641 98737) := ⟨b [4555089,1409383,622957,1933697,3506583,1409433,623005,885161,623019] (by decide +kernel)⟩
def u707 : PLift (G 98737 98869) := ⟨b [1409457,623061,623067,885233,1409527,4555257,623125,885281,623155] (by decide +kernel)⟩
def u708 : PLift (G 98869 98929) := ⟨b [623157,885305,885319,623181,885329,623187,623197,3244639,1409647] (by decide +kernel)⟩
def u709 : PLift (G 98929 99017) := ⟨b [2982513,623227,885379,2720393,623251,885413,885425,5079735,1671877] (by decide +kernel)⟩
def u710 : PLift (G 99017 99119) := ⟨b [885449,1409743,1671905,623341,885511,623371,885521,885535,1671973] (by decide +kernel)⟩
def u711 : PLift (G 99119 99223) := ⟨b [2982703,1671995,623421,885569,623427,623437,623461,1934189,2982775] (by decide +kernel)⟩
def u712 : PLift (G 99223 99347) := ⟨b [885655,885665,2982825,2720691,885689,623547,623565,6915033,623605] (by decide +kernel)⟩
def u713 : PLift (G 99347 99431) := ⟨b [623635,2982933,885799,623659,885809,1672255,623685,885833,2982993] (by decide +kernel)⟩
def u714 : PLift (G 99431 99559) := ⟨b [3507303,885871,623757,885919,885929,1410243,1410247,1934537,1934559] (by decide +kernel)⟩
def u715 : PLift (G 99559 99661) := ⟨b [885991,623851,623859,1410297,623869,886039,623899,1410343,886075] (by decide +kernel)⟩
def u716 : PLift (G 99661 99733) := ⟨b [623949,623955,1672543,886121,623995,2721149,886145,1934727,2983305] (by decide +kernel)⟩
def u717 : PLift (G 99733 99833) := ⟨b [624021,886193,1410487,624075,1410513,886241,1410537,5604847,624117] (by decide +kernel)⟩
def u718 : PLift (G 99833 99929) := ⟨b [886265,2983423,624147,886303,624165,1672745,624189,624195,624211] (by decide +kernel)⟩
def u719 : PLift (G 99929 100057) := ⟨b [886361,8226425,624259,624277,1672855,624291,624307,624331,1672913] (by decide +kernel)⟩
def u720 : PLift (G 100057 100189) := ⟨b [2721497,2721509,1410823,624397,2983713,1935159,1410873,886601,886615] (by decide +kernel)⟩
def u721 : PLift (G 100189 100297) := ⟨b [624477,886625,886639,624501,1410957,1410987,3508143,886711,886723] (by decide +kernel)⟩
def u722 : PLift (G 100297 100393) := ⟨b [3508169,886745,624621,1411063,624645,886793,624651,624667,1935399] (by decide +kernel)⟩
def u723 : PLift (G 100393 100501) := ⟨b [1411113,624691,624699,1411137,886879,624747,624757,886915,624781] (by decide +kernel)⟩
def u724 : PLift (G 100501 100591) := ⟨b [624789,2984095,624805,1673383,624811,1935545,624835,624837,1935567] (by decide +kernel)⟩
def u725 : PLift (G 100591 100703) := ⟨b [1673455,1935617,624901,4819213,887081,1673533,887105,624981,624987] (by decide +kernel)⟩
def u726 : PLift (G 100703 100823) := ⟨b [1411423,625021,1673605,625035,887201,625075,4557247,2984385,625099] (by decide +kernel)⟩
def u727 : PLift (G 100823 100943) := ⟨b [1411543,625117,1411567,887285,625195,887345,887359,625219,887369] (by decide +kernel)⟩
def u728 : PLift (G 100943 101063) := ⟨b [1411663,625245,1935989,625275,887431,887441,625309,625315,625339] (by decide +kernel)⟩
def u729 : PLift (G 101063 101149) := ⟨b [1936071,1673945,8227553,887539,4557559,1411833,625405,887551,887573] (by decide +kernel)⟩
def u730 : PLift (G 101149 101221) := ⟨b [625437,1936167,3509033,625461,1411903,625485,1936211,1411927,1936217] (by decide +kernel)⟩
def u731 : PLift (G 101221 101341) := ⟨b [1674085,625555,887705,4557727,3771297,887719,625581,625611,625621] (by decide +kernel)⟩
def u732 : PLift (G 101341 101429) := ⟨b [625629,625635,887791,625651,1412097,887815,1936407,625699,625707] (by decide +kernel)⟩
def u733 : PLift (G 101429 101527) := ⟨b [625717,2985033,625755,625765,625771,887921,625789,1412223,887945] (by decide +kernel)⟩
def u734 : PLift (G 101527 101611) := ⟨b [1412247,625819,1412253,887969,887993,625861,625869,2985183,625891] (by decide +kernel)⟩
def u735 : PLift (G 101611 101723) := ⟨b [625899,625915,3509513,1412373,1412383,1674545,625981,625989,888151] (by decide +kernel)⟩
def u736 : PLift (G 101723 101833) := ⟨b [626011,1936745,626029,626035,626037,626059,626077,626085,1412527] (by decide +kernel)⟩
def u737 : PLift (G 101833 101921) := ⟨b [1412553,1412557,4033999,888295,1674733,888305,1936887,626179,1412637] (by decide +kernel)⟩
def u738 : PLift (G 101921 102013) := ⟨b [2985505,4558377,626227,626245,626251,1412697,626275,1937007,8228465] (by decide +kernel)⟩
def u739 : PLift (G 102013 102079) := ⟨b [1412733,626307,1412743,888463,1412763,626347,626349,1937079,626365] (by decide +kernel)⟩
def u740 : PLift (G 102079 102191) := ⟨b [888511,626389,1412823,626395,1937129,888571,626437,1675025,1675045] (by decide +kernel)⟩
def u741 : PLift (G 102191 102253) := ⟨b [2985775,626485,2985783,626491,1412937,626517,888665,2985825,626539] (by decide +kernel)⟩
def u742 : PLift (G 102253 102367) := ⟨b [626541,888691,626581,626587,1937309,626605,888761,1413057,2985943] (by decide +kernel)⟩
def u743 : PLift (G 102367 102497) := ⟨b [888799,1413117,1413127,1937417,1413153,626725,888883,626749,3510353] (by decide +kernel)⟩
def u744 : PLift (G 102497 102563) := ⟨b [888929,888931,1413223,626811,626821,626827,626835,3510423,888991] (by decide +kernel)⟩
def u745 : PLift (G 102563 102673) := ⟨b [626851,626875,889025,1413327,626899,1937651,1413367,626941,889099] (by decide +kernel)⟩
def u746 : PLift (G 102673 102811) := ⟨b [1413393,889109,889111,626989,1675625,627051,2986353,1413513,627085] (by decide +kernel)⟩
def u747 : PLift (G 102811 102929) := ⟨b [627099,627117,3510713,889291,3248599,627165,889313,1937919,1413633] (by decide +kernel)⟩
def u748 : PLift (G 102929 103067) := ⟨b [1675793,889363,889385,889399,1413703,1938009,1413727,627331,889481] (by decide +kernel)⟩
def u749 : PLift (G 103067 103171) := ⟨b [627355,627357,1938087,889519,1675955,627381,2724539,889555,1676005] (by decide +kernel)⟩
def u750 : PLift (G 103171 103319) := ⟨b [3773187,2724617,889615,889649,889663,1413957,889721,627579,627595] (by decide +kernel)⟩
def u751 : PLift (G 103319 103421) := ⟨b [3511191,627621,889781,1676221,1414107,1938399,1414113,889831,889841] (by decide +kernel)⟩
def u752 : PLift (G 103421 103553) := ⟨b [2724861,1414143,627739,889889,889903,627771,1938519,889961,627837] (by decide +kernel)⟩
def u753 : PLift (G 103553 103643) := ⟨b [889985,5608585,1938575,1414293,890009,1414303,890023,627901,627907] (by decide +kernel)⟩
def u754 : PLift (G 103643 103769) := ⟨b [627931,627939,1414377,1676533,2987265,890119,627987,1414423,890155] (by decide +kernel)⟩
def u755 : PLift (G 103769 103889) := ⟨b [890201,628075,3773817,628099,1676677,1414557,890273,628131,628155] (by decide +kernel)⟩
def u756 : PLift (G 103889 103981) := ⟨b [890321,890335,890345,1938927,1676815,628251,1414687,1938977,628267] (by decide +kernel)⟩
def u757 : PLift (G 103981 104053) := ⟨b [1676845,5084727,1414713,628285,628291,890441,628309,890465,1414767] (by decide +kernel)⟩
def u758 : PLift (G 104053 104149) := ⟨b [1676917,628347,1414807,1939097,1414827,1414833,1676983,628411,628435] (by decide +kernel)⟩
def u759 : PLift (G 104149 104243) := ⟨b [1677013,5084897,628461,628467,1414903,1414927,1939239,1939241,1677103] (by decide +kernel)⟩
def u760 : PLift (G 104243 104369) := ⟨b [628531,6920025,1415007,890729,628597,1677175,1415043,1415047,2987931] (by decide +kernel)⟩
def u761 : PLift (G 104369 104479) := ⟨b [890801,628669,1415103,890825,1939407,1677281,628747,2988055,1415193] (by decide +kernel)⟩
def u762 : PLift (G 104479 104579) := ⟨b [1939487,890923,890945,890959,890969,1415263,628837,890983,1677425] (by decide +kernel)⟩
def u763 : PLift (G 104579 104683) := ⟨b [628867,1415313,628885,1939631,3512511,1677515,628947,628965,1677545] (by decide +kernel)⟩
def u764 : PLift (G 104683 104759) := ⟨b [628971,891125,628989,628995,11376903,629005,629011,3250457,891175] (by decide +kernel)⟩
def u765 : PLift (G 104759 104849) := ⟨b [1939767,1939769,629061,891211,629077,3512673,891235,891259,5871999] (by decide +kernel)⟩
def u766 : PLift (G 104849 104953) := ⟨b [891281,3512723,629157,2988463,629179,1677775,629205,629221,1415667] (by decide +kernel)⟩
def u767 : PLift (G 104953 105071) := ⟨b [1415673,891391,629259,629275,2988583,629307,1415743,891463,1415757] (by decide +kernel)⟩
def u768 : PLift (G 105071 105227) := ⟨b [1940079,1940105,629395,891569,1415863,1415887,629461,1678063,629499] (by decide +kernel)⟩
def u769 : PLift (G 105227 105323) := ⟨b [1415947,629517,3775255,629539,1678117,1415983,629557,1678141,891751] (by decide +kernel)⟩
def u770 : PLift (G 105323 105389) := ⟨b [629611,629619,2726777,629629,1940367,4561809,891799,629661,629667] (by decide +kernel)⟩
def u771 : PLift (G 105389 105503) := ⟨b [629677,629685,891833,1416127,629725,1678313,629755,629779,629787] (by decide +kernel)⟩
def u772 : PLift (G 105503 105601) := ⟨b [2726943,629797,629805,1416247,2989113,629821,629829,891989,629851] (by decide +kernel)⟩
def u773 : PLift (G 105601 105691) := ⟨b [4562049,892039,629901,892051,1940657,629941,892099,1416393,629971] (by decide +kernel)⟩
def u774 : PLift (G 105691 105829) := ⟨b [629979,892133,1678591,1678597,1940759,892193,1416487,1940777,1416537] (by decide +kernel)⟩
def u775 : PLift (G 105829 105953) := ⟨b [630117,1416583,4562319,630171,630187,1416627,2727353,892361,892375] (by decide +kernel)⟩
def u776 : PLift (G 105953 106033) := ⟨b [892385,892399,630259,1416697,1416703,1416717,630301,630307,5086767] (by decide +kernel)⟩
def u777 : PLift (G 106033 106187) := ⟨b [1416753,892519,1416823,630397,892553,630411,6135441,630451,630469] (by decide +kernel)⟩
def u778 : PLift (G 106187 106277) := ⟨b [630475,1679053,1679071,630501,892649,1941227,892675,630549,1416993] (by decide +kernel)⟩
def u779 : PLift (G 106277 106349) := ⟨b [630565,892711,630579,1417017,892735,630595,2989903,3514193,1941339] (by decide +kernel)⟩
def u780 : PLift (G 106349 106427) := ⟨b [630637,630645,630651,1417087,1417093,6135703,630685,630699,1941425] (by decide +kernel)⟩
def u781 : PLift (G 106427 106541) := ⟨b [630715,892865,1941449,630739,1679317,1417207,630789,892963,1417257] (by decide +kernel)⟩
def u782 : PLift (G 106541 106661) := ⟨b [892973,1417263,893023,630907,2728061,630915,630925,893081,1417377] (by decide +kernel)⟩
def u783 : PLift (G 106661 106739) := ⟨b [630949,1417383,5087405,6135993,630981,893131,1941711,893153,2728167] (by decide +kernel)⟩
def u784 : PLift (G 106739 106823) := ⟨b [631027,631035,3514623,1417473,1679623,631069,1417503,631075,2990385] (by decide +kernel)⟩
def u785 : PLift (G 106823 106921) := ⟨b [1417543,631141,631147,1941869,893299,1941879,631165,1417623,631195] (by decide +kernel)⟩
def u786 : PLift (G 106921 107033) := ⟨b [3776937,893369,631237,1417677,893393,893395,631267,1417713,1942029] (by decide +kernel)⟩
def u787 : PLift (G 107033 107119) := ⟨b [893465,1417773,893489,631357,893503,631365,1942097,631387,1679965] (by decide +kernel)⟩
def u788 : PLift (G 107119 107243) := ⟨b [893551,631411,2728577,2728611,1417903,631485,1942209,3515081,5350107] (by decide +kernel)⟩
def u789 : PLift (G 107243 107351) := ⟨b [631531,893683,1680133,893705,1942287,631597,3515195,1680203,631635] (by decide +kernel)⟩
def u790 : PLift (G 107351 107509) := ⟨b [5088087,631645,2728817,893873,1942457,631741,631755,1418193,631795] (by decide +kernel)⟩
def u791 : PLift (G 107509 107671) := ⟨b [1680373,2991147,631869,894031,631891,894041,631909,2991225,1418367] (by decide +kernel)⟩
def u792 : PLift (G 107671 107761) := ⟨b [1680535,1418407,631981,631987,2729153,632005,894151,894173,632035] (by decide +kernel)⟩
def u793 : PLift (G 107761 107867) := ⟨b [3777777,632061,894209,894223,1418547,632125,4039999,632131,1418577] (by decide +kernel)⟩
def u794 : PLift (G 107867 107971) := ⟨b [632155,894305,6137193,894329,1418623,632211,1418647,1680805,1942959] (by decide +kernel)⟩
def u795 : PLift (G 107971 108061) := ⟨b [894403,632269,3515871,2991591,1943019,1680877,1418743,632325,1680905] (by decide +kernel)⟩
def u796 : PLift (G 108061 108179) := ⟨b [632349,894511,1680953,632395,632397,1680991,1680995,632427,894593] (by decide +kernel)⟩
def u797 : PLift (G 108179 108247) := ⟨b [632467,1418907,3516063,3516065,632491,894643,1418937,894655,894665] (by decide +kernel)⟩
def u798 : PLift (G 108247 108359) := ⟨b [894679,1418983,894703,1419007,1943297,632581,1681165,894775,632635] (by decide +kernel)⟩
def u799 : PLift (G 108359 108463) := ⟨b [2991943,894809,632667,894833,632701,4564869,894871,1419177,632749] (by decide +kernel)⟩
def u800 : PLift (G 108463 108557) := ⟨b [1419183,894929,3778515,1419223,1419237,6137841,632821,632829,1419273] (by decide +kernel)⟩
def u801 : PLift (G 108557 108709) := ⟨b [632845,895003,632875,1681495,4040797,1419363,2992233,632965,632995] (by decide +kernel)⟩
def u802 : PLift (G 108709 108803) := ⟨b [1681573,895159,633027,895183,895193,1943777,1943799,1419513,1681663] (by decide +kernel)⟩
def u803 : PLift (G 108803 108893) := ⟨b [633091,633109,633115,1419583,633157,633165,895313,633171,1419607] (by decide +kernel)⟩
def u804 : PLift (G 108893 108961) := ⟨b [895325,3254635,633205,633211,895361,895375,633235,633237,2992543] (by decide +kernel)⟩
def u805 : PLift (G 108961 109073) := ⟨b [1943969,895399,633259,1681855,895433,633301,633325,895481,1681927] (by decide +kernel)⟩
def u806 : PLift (G 109073 109159) := ⟨b [895505,895529,1419823,895543,895553,633421,633427,633429,895579] (by decide +kernel)⟩
def u807 : PLift (G 109159 109279) := ⟨b [1682023,895601,633459,5089935,4565649,1682075,633517,895685,633555] (by decide +kernel)⟩
def u808 : PLift (G 109279 109379) := ⟨b [2992863,1420017,895735,895745,5090057,633619,2992941,895795,1420087] (by decide +kernel)⟩
def u809 : PLift (G 109379 109469) := ⟨b [633667,633675,1944399,633685,895855,895865,3779457,633739,633741] (by decide +kernel)⟩
def u810 : PLift (G 109469 109567) := ⟨b [633757,895903,895913,633795,633805,895951,1420257,633829,633835] (by decide +kernel)⟩
def u811 : PLift (G 109567 109661) := ⟨b [1420287,633867,1420303,633877,1420317,3779625,633907,2731061,896071] (by decide +kernel)⟩
def u812 : PLift (G 109661 109807) := ⟨b [896093,2993247,896105,1420437,896153,634029,2993335,2731229,896225] (by decide +kernel)⟩
def u813 : PLift (G 109807 109873) := ⟨b [1420527,896251,634117,896263,896273,634131,1420567,1944857,634147] (by decide +kernel)⟩
def u814 : PLift (G 109873 109961) := ⟨b [4042033,634171,634179,2731337,896335,896345,4566367,896369,1420663] (by decide +kernel)⟩
def u815 : PLift (G 109961 110083) := ⟨b [896393,896419,1420737,1682887,3517911,634339,2731499,1420783,634357] (by decide +kernel)⟩
def u816 : PLift (G 110083 110261) := ⟨b [634371,896551,896561,5877329,1420903,634509,2731673,634525,1945259] (by decide +kernel)⟩
def u817 : PLift (G 110261 110359) := ⟨b [634549,634557,896705,5615305,634579,1683175,1683185,896755,634627] (by decide +kernel)⟩
def u818 : PLift (G 110359 110501) := ⟨b [896791,896851,896863,634725,3518313,634747,634765,896911,634779] (by decide +kernel)⟩
def u819 : PLift (G 110501 110573) := ⟨b [634789,1421223,1421247,1421253,1421263,634845,634851,1421287,7712745] (by decide +kernel)⟩
def u820 : PLift (G 110573 110647) := ⟨b [897005,634869,634875,634885,634891,897041,897055,2994213,3518513] (by decide +kernel)⟩
def u821 : PLift (G 110647 110777) := ⟨b [897079,634939,897113,4567159,897161,635019,635037,897185,635059] (by decide +kernel)⟩
def u822 : PLift (G 110777 110899) := ⟨b [897209,1421527,635101,635107,635109,897281,1421583,3518751,18198817] (by decide +kernel)⟩
def u823 : PLift (G 110899 110951) := ⟨b [897331,635197,1683781,897353,897355,2732367,635221,635227,897379] (by decide +kernel)⟩
def u824 : PLift (G 110951 111091) := ⟨b [2994535,1683833,1421697,635277,635317,4043191,635331,5091785,635341] (by decide +kernel)⟩
def u825 : PLift (G 111091 111191) := ⟨b [635379,1683967,635397,1946127,1946129,897559,1421863,635437,897619] (by decide +kernel)⟩
def u826 : PLift (G 111191 111301) := ⟨b [4567639,1946219,4043377,635515,635517,635541,1421983,635557,897703] (by decide +kernel)⟩
def u827 : PLift (G 111301 111431) := ⟨b [1684165,635605,635611,1422057,897773,635635,635661,8237873,897859] (by decide +kernel)⟩
def u828 : PLift (G 111431 111521) := ⟨b [3519303,4043599,635731,635755,897919,635779,1422213,897929,635797] (by decide +kernel)⟩
def u829 : PLift (G 111521 111637) := ⟨b [897953,635821,1684403,2733017,898013,898025,2995183,635899,1422343] (by decide +kernel)⟩
def u830 : PLift (G 111637 111751) := ⟨b [1422357,898073,635941,635947,635955,2733137,4568169,636019,636021] (by decide +kernel)⟩
def u831 : PLift (G 111751 111829) := ⟨b [898183,1422487,636061,636067,636069,1946799,1946807,1946829,636115] (by decide +kernel)⟩
def u832 : PLift (G 111829 111919) := ⟨b [636117,898265,898279,898289,1422583,636157,1946879,636181,2733353] (by decide +kernel)⟩
def u833 : PLift (G 111919 112061) := ⟨b [898351,636237,898385,1946967,636261,898409,636285,636307,5092767] (by decide +kernel)⟩
def u834 : PLift (G 112061 112139) := ⟨b [898493,636355,1684933,898519,898529,1422823,898543,898553,2995713] (by decide +kernel)⟩
def u835 : PLift (G 112139 112241) := ⟨b [636427,1947161,636451,636469,5092935,1422927,636501,1422943,636525] (by decide +kernel)⟩
def u836 : PLift (G 112241 112303) := ⟨b [1685105,1422967,6927993,636541,1685125,898711,898721,898723,4044457] (by decide +kernel)⟩
def u837 : PLift (G 112303 112403) := ⟨b [898735,1423047,636619,898769,636627,636637,898793,636651,636685] (by decide +kernel)⟩
def u838 : PLift (G 112403 112573) := ⟨b [636691,1685293,636747,898913,2733941,636795,898975,3520431,1685435] (by decide +kernel)⟩
def u839 : PLift (G 112573 112663) := ⟨b [636861,899009,1423303,636877,899033,636891,636909,636931,1947665] (by decide +kernel)⟩
def u840 : PLift (G 112663 112807) := ⟨b [2734103,1423407,636979,637029,637045,899191,637059,637075,1947807] (by decide +kernel)⟩
def u841 : PLift (G 112807 112921) := ⟨b [899239,3258559,637131,637147,637165,637189,637197,899345,1947927] (by decide +kernel)⟩
def u842 : PLift (G 112921 113021) := ⟨b [5880089,1423647,2734379,899383,1947975,637267,637285,899443,2734457] (by decide +kernel)⟩
def u843 : PLift (G 113021 113089) := ⟨b [637309,899455,637315,2996623,1948049,1685915,1423783,899513,637371] (by decide +kernel)⟩
def u844 : PLift (G 113089 113153) := ⟨b [3520961,637381,2996695,637405,637411,899563,899575,637435,2734589] (by decide +kernel)⟩
def u845 : PLift (G 113153 113213) := ⟨b [899585,1948167,1948169,899599,1686035,637461,899609,637477,1948217] (by decide +kernel)⟩
def u846 : PLift (G 113213 113359) := ⟨b [637501,899659,1423953,2996863,899719,1424047,1948337,637629,637645] (by decide +kernel)⟩
def u847 : PLift (G 113359 113489) := ⟨b [899791,637651,637659,637669,1686247,899849,637725,637741,899899] (by decide +kernel)⟩
def u848 : PLift (G 113489 113621) := ⟨b [899921,1424217,637789,899945,899969,637827,1424277,1424287,1948599] (by decide +kernel)⟩
def u849 : PLift (G 113621 113749) := ⟨b [2997205,900055,1424367,900089,637971,638005,1686583,1424443,900163] (by decide +kernel)⟩
def u850 : PLift (G 113749 113837) := ⟨b [638037,1948767,2997345,900209,638067,1424503,638085,3783825,638107] (by decide +kernel)⟩
def u851 : PLift (G 113837 113957) := ⟨b [638125,638131,638179,638187,1424623,638197,900353,638221,638235] (by decide +kernel)⟩
def u852 : PLift (G 113957 114043) := ⟨b [638245,638251,900401,900415,1686853,1949009,638301,1686895,900473] (by decide +kernel)⟩
def u853 : PLift (G 114043 114161) := ⟨b [638331,638355,1424793,638365,638371,900521,900545,1424863,638445] (by decide +kernel)⟩
def u854 : PLift (G 114161 114259) := ⟨b [900593,1424887,2997777,638485,1687063,638491,1424937,638509,638517] (by decide +kernel)⟩
def u855 : PLift (G 114259 114371) := ⟨b [900691,638557,638565,1687145,638587,1949319,1687183,900761,1425063] (by decide +kernel)⟩
def u856 : PLift (G 114371 114493) := ⟨b [1687235,900809,1425127,638707,1949459,638755,900905,1949487,1425207] (by decide +kernel)⟩
def u857 : PLift (G 114493 114617) := ⟨b [638781,1425267,1949561,638859,4046737,901025,1949607,5095337,1687477] (by decide +kernel)⟩
def u858 : PLift (G 114617 114691) := ⟨b [901049,901073,1425363,1949657,638947,638949,3522543,1687543,901121] (by decide +kernel)⟩
def u859 : PLift (G 114691 114797) := ⟨b [638979,901145,1425463,639037,639045,901193,2998353,639061,1687645] (by decide +kernel)⟩
def u860 : PLift (G 114797 114901) := ⟨b [639085,901231,901241,639115,901265,1687711,901291,639171,3522761] (by decide +kernel)⟩
def u861 : PLift (G 114901 115021) := ⟨b [2998485,1425633,639229,901399,1687837,639285,901433,639301,639307] (by decide +kernel)⟩
def u862 : PLift (G 115021 115133) := ⟨b [639309,1425777,901493,639355,4571527,901531,639405,1425843,1425847] (by decide +kernel)⟩
def u863 : PLift (G 115133 115249) := ⟨b [639421,2998735,1425873,639451,901615,6144513,639499,1425943,1425957] (by decide +kernel)⟩
def u864 : PLift (G 115249 115331) := ⟨b [4571697,639547,3523151,639589,901735,639597,1950327,2998905,901759] (by decide +kernel)⟩
def u865 : PLift (G 115331 115469) := ⟨b [1688195,901769,1426063,1688225,901795,901831,639709,639717,901891] (by decide +kernel)⟩
def u866 : PLift (G 115469 115589) := ⟨b [639757,1688335,639787,1426233,639811,639835,901985,1950569,639859] (by decide +kernel)⟩
def u867 : PLift (G 115589 115679) := ⟨b [639877,639885,1688465,639891,639901,4572079,639925,1950665,1688527] (by decide +kernel)⟩
def u868 : PLift (G 115679 115771) := ⟨b [1950687,639981,2737167,640021,1688605,2999335,640045,640051,902201] (by decide +kernel)⟩
def u869 : PLift (G 115771 115837) := ⟨b [640059,2737217,902213,3523655,902225,1426527,640099,1950831,3261559] (by decide +kernel)⟩
def u870 : PLift (G 115837 115891) := ⟨b [2999421,3523721,640141,640147,640149,1426593,640165,1950887,640171] (by decide +kernel)⟩
def u871 : PLift (G 115891 116009) := ⟨b [902323,640189,902335,1688795,640221,640251,640267,1950989,640275] (by decide +kernel)⟩
def u872 : PLift (G 116009 116131) := ⟨b [902441,640315,2999625,1426767,2999673,640387,1688965,640395,2999697] (by decide +kernel)⟩
def u873 : PLift (G 116131 116243) := ⟨b [640419,640429,1951167,902599,902609,640477,902623,902633,1689103] (by decide +kernel)⟩
def u874 : PLift (G 116243 116359) := ⟨b [1689107,1426977,1689133,902705,1951287,640581,3524201,3786357,2999935] (by decide +kernel)⟩
def u875 : PLift (G 116359 116461) := ⟨b [1689223,2737811,902813,640675,640699,1427143,640725,640731,1427167] (by decide +kernel)⟩
def u876 : PLift (G 116461 116549) := ⟨b [640749,3000055,640771,640779,640795,640819,640821,902969,640827] (by decide +kernel)⟩
def u877 : PLift (G 116549 116707) := ⟨b [640837,640867,2738033,5097375,903089,1427383,903113,1427407,1951697] (by decide +kernel)⟩
def u878 : PLift (G 116707 116819) := ⟨b [640995,903151,903163,641029,641035,641077,1689655,1427517,641091] (by decide +kernel)⟩
def u879 : PLift (G 116819 116927) := ⟨b [641107,641115,1427553,903281,641155,4573329,1427623,903343,903355] (by decide +kernel)⟩
def u880 : PLift (G 116927 117017) := ⟨b [1427647,5097665,641221,1427673,903391,903401,641269,2738429,903425] (by decide +kernel)⟩
def u881 : PLift (G 117017 117119) := ⟨b [903449,1427743,641325,903473,641331,641341,3000655,641389,641397] (by decide +kernel)⟩
def u882 : PLift (G 117119 117223) := ⟨b [1952127,1689991,641421,3525035,1427887,1952199,1427913,641491,903641] (by decide +kernel)⟩
def u883 : PLift (G 117223 117329) := ⟨b [903655,3000823,3525113,641539,641547,641557,903713,1428027,903751] (by decide +kernel)⟩
def u884 : PLift (G 117329 117431) := ⟨b [903761,903763,903785,4573809,1952379,641661,641677,641701,641715] (by decide +kernel)⟩
def u885 : PLift (G 117431 117539) := ⟨b [3525303,641725,641731,903929,641787,1428223,1690375,1690381,1952537] (by decide +kernel)⟩
def u886 : PLift (G 117539 117671) := ⟨b [641827,2738981,641851,904003,1428297,904049,904051,641931,641947] (by decide +kernel)⟩
def u887 : PLift (G 117671 117751) := ⟨b [3001255,1428393,904111,641989,904135,641997,5884889,1690591,642019] (by decide +kernel)⟩
def u888 : PLift (G 117751 117833) := ⟨b [1952759,1428477,642051,642061,642067,3525659,642085,904241,642099] (by decide +kernel)⟩
def u889 : PLift (G 117833 117911) := ⟨b [1690697,1952847,1952849,642139,642165,904313,642171,3001473,642187] (by decide +kernel)⟩
def u890 : PLift (G 117911 118033) := ⟨b [5098647,642205,1428657,1952967,1428693,904409,2739419,642277,904423] (by decide +kernel)⟩
def u891 : PLift (G 118033 118147) := ⟨b [1428753,642325,642331,642339,2739497,642349,3525953,642381,1428847] (by decide +kernel)⟩
def u892 : PLift (G 118147 118249) := ⟨b [642435,1428883,904601,1953179,3526061,1691075,642501,642507,1428967] (by decide +kernel)⟩
def u893 : PLift (G 118249 118373) := ⟨b [4574697,904685,642547,1428993,642565,2739737,1953351,1691225,1953377] (by decide +kernel)⟩
def u894 : PLift (G 118373 118463) := ⟨b [642661,642675,4574847,904841,642699,904855,1691293,1429173,1429177] (by decide +kernel)⟩
def u895 : PLift (G 118463 118603) := ⟨b [1429183,904903,642781,904961,1691407,3526421,642859,1429303,642877] (by decide +kernel)⟩
def u896 : PLift (G 118603 118691) := ⟨b [642891,642907,2740061,1429353,642949,642957,905105,3788697,905119] (by decide +kernel)⟩
def u897 : PLift (G 118691 118801) := ⟨b [642979,642997,1429437,643027,643035,4575199,643045,643075,1953807] (by decide +kernel)⟩
def u898 : PLift (G 118801 118903) := ⟨b [4575249,643107,905263,643131,3002445,1429593,2740331,4051057,643189] (by decide +kernel)⟩
def u899 : PLift (G 118903 119039) := ⟨b [1429623,643195,905345,905359,1691795,1429687,643261,643315,905465] (by decide +kernel)⟩
def u900 : PLift (G 119039 119107) := ⟨b [1954047,905479,1429777,905501,643371,1429807,1954097,643387,2740541] (by decide +kernel)⟩
def u901 : PLift (G 119107 119233) := ⟨b [905539,905561,643419,4575607,643461,905611,1429903,1954199,643515] (by decide +kernel)⟩
def u902 : PLift (G 119233 119321) := ⟨b [4051393,643525,643531,643555,643579,1430013,905729,643587,905743] (by decide +kernel)⟩
def u903 : PLift (G 119321 119503) := ⟨b [905753,905791,643651,1692253,905849,643707,643717,1430167,905921] (by decide +kernel)⟩
def u904 : PLift (G 119503 119611) := ⟨b [1430223,905945,643821,643837,905983,643845,643851,3003153,5100327] (by decide +kernel)⟩
def u905 : PLift (G 119611 119687) := ⟨b [643899,4051777,643915,906065,643941,906089,906091,906103,643965] (by decide +kernel)⟩
def u906 : PLift (G 119687 119773) := ⟨b [1430407,1954697,643987,643989,644011,2741177,644035,4576207,1692635] (by decide +kernel)⟩
def u907 : PLift (G 119773 119851) := ⟨b [644061,1430503,644085,3003393,644101,906259,5100567,1692703,906281] (by decide +kernel)⟩
def u908 : PLift (G 119851 119971) := ⟨b [906283,644157,1954889,1692755,906353,906355,1954937,1430673,644251] (by decide +kernel)⟩
def u909 : PLift (G 119971 120067) := ⟨b [906403,644269,1692847,906425,3003595,906449,906473,1430767,1955057] (by decide +kernel)⟩
def u910 : PLift (G 120067 120167) := ⟨b [906499,644365,906511,906523,1430817,906535,7722297,644445,906595] (by decide +kernel)⟩
def u911 : PLift (G 120167 120283) := ⟨b [1430887,1693045,1430913,1693063,906641,1693087,906665,906679,644565] (by decide +kernel)⟩
def u912 : PLift (G 120283 120397) := ⟨b [644571,644581,644587,3003903,644619,1693213,644659,1431103,5625415] (by decide +kernel)⟩
def u913 : PLift (G 120397 120551) := ⟨b [644685,906833,644701,644715,3004015,906905,1431223,906943,644827] (by decide +kernel)⟩
def u914 : PLift (G 120551 120641) := ⟨b [1955559,644845,644851,907001,1431297,644875,1431327,2742059,1431343] (by decide +kernel)⟩
def u915 : PLift (G 120641 120721) := ⟨b [1693505,1431367,644949,3528543,644965,907121,907123,644997,907145] (by decide +kernel)⟩
def u916 : PLift (G 120721 120823) := ⟨b [3790737,907169,645027,645037,645051,1431487,645067,907243,2742257] (by decide +kernel)⟩
def u917 : PLift (G 120823 120899) := ⟨b [1693687,645117,907265,1431567,1693715,1431583,907303,645165,1955897] (by decide +kernel)⟩
def u918 : PLift (G 120899 120977) := ⟨b [645187,645195,645205,1955927,907361,1431657,645229,907375,645235] (by decide +kernel)⟩
def u919 : PLift (G 120977 121063) := ⟨b [907409,645285,1693865,1431727,645301,645307,1956029,907471,645349] (by decide +kernel)⟩
def u920 : PLift (G 121063 121181) := ⟨b [907495,645355,5101817,645411,645427,1956159,645445,907601,1956179] (by decide +kernel)⟩
def u921 : PLift (G 121181 121313) := ⟨b [645469,645477,645517,645547,907699,3529143,1432003,3004875,1694173] (by decide +kernel)⟩
def u922 : PLift (G 121313 121369) := ⟨b [907745,3529193,907759,1432053,1432063,645637,907783,1432077,1432087] (by decide +kernel)⟩
def u923 : PLift (G 121369 121487) := ⟨b [1956377,645667,645691,645709,3529311,1956449,1432167,1694317,645757] (by decide +kernel)⟩
def u924 : PLift (G 121487 121571) := ⟨b [1432207,645781,645789,645795,645811,645819,645835,907985,1956567] (by decide +kernel)⟩
def u925 : PLift (G 121571 121637) := ⟨b [645859,1432297,2743019,908023,1432327,1956617,645909,5888799,1432353] (by decide +kernel)⟩
def u926 : PLift (G 121637 121789) := ⟨b [645925,645949,1432407,908129,908143,908153,1432447,646051,646075] (by decide +kernel)⟩
def u927 : PLift (G 121789 121937) := ⟨b [1694653,646131,646141,908299,646171,908321,1694773,3005505,646219] (by decide +kernel)⟩
def u928 : PLift (G 121937 122027) := ⟨b [908369,646237,908383,646251,1432687,2743433,646285,646299,646309] (by decide +kernel)⟩
def u929 : PLift (G 122027 122099) := ⟨b [646315,646317,908465,1957047,1957049,646339,646341,646357,908513] (by decide +kernel)⟩
def u930 : PLift (G 122099 122207) := ⟨b [646387,646405,4054291,646435,646437,908599,646461,908633,646491] (by decide +kernel)⟩
def u931 : PLift (G 122207 122299) := ⟨b [1957215,1957217,646507,1957239,908683,908695,646555,908705,3005863] (by decide +kernel)⟩
def u932 : PLift (G 122299 122399) := ⟨b [646587,1695185,908755,1433047,3005931,646651,646675,646677,908825] (by decide +kernel)⟩
def u933 : PLift (G 122399 122501) := ⟨b [1957407,1957409,646731,1957457,646741,3530343,646765,908921,4054657] (by decide +kernel)⟩
def u934 : PLift (G 122501 122599) := ⟨b [646789,1433223,1695373,908959,646821,1433277,908993,646867,646885] (by decide +kernel)⟩
def u935 : PLift (G 122599 122741) := ⟨b [1695463,909041,3268339,646939,1433373,1433383,646981,646989,909151] (by decide +kernel)⟩
def u936 : PLift (G 122741 122839) := ⟨b [647029,3006327,909185,3530633,909209,647077,647107,1433547,2744273] (by decide +kernel)⟩
def u937 : PLift (G 122839 122939) := ⟨b [909271,909281,647149,647155,1695733,909319,2744331,909353,5103665] (by decide +kernel)⟩
def u938 : PLift (G 122939 123049) := ⟨b [647227,1433673,647245,1433683,1957979,3530873,909439,909449,1695895] (by decide +kernel)⟩
def u939 : PLift (G 123049 123169) := ⟨b [1958057,647347,647365,647371,647379,909545,4579569,1958135,1433863] (by decide +kernel)⟩
def u940 : PLift (G 123169 123289) := ⟨b [3006753,6152503,647491,909641,1433937,1696093,1958247,647547,647557] (by decide +kernel)⟩
def u941 : PLift (G 123289 123401) := ⟨b [3793305,647595,3006895,647611,909773,1434093,909809,647667,647685] (by decide +kernel)⟩
def u942 : PLift (G 123401 123491) := ⟨b [909833,1434127,647707,647715,1434153,1696303,909881,1434177,3007063] (by decide +kernel)⟩
def u943 : PLift (G 123491 123581) := ⟨b [647779,647781,647787,1434223,647805,1434247,1434267,1958559,1434273] (by decide +kernel)⟩
def u944 : PLift (G 123581 123667) := ⟨b [647869,1434303,1434313,4580049,2745059,910063,647925,647941,647949] (by decide +kernel)⟩
def u945 : PLift (G 123667 123757) := ⟨b [647955,647965,647989,647995,1958727,910159,648019,1696597,910169] (by decide +kernel)⟩
def u946 : PLift (G 123757 123863) := ⟨b [648045,910219,3531663,1434523,3531689,648109,648117,910265,1434573] (by decide +kernel)⟩
def u947 : PLift (G 123863 123983) := ⟨b [1434583,1434607,1958919,648211,910363,648229,910385,648261,648267] (by decide +kernel)⟩
def u948 : PLift (G 123983 124123) := ⟨b [1434703,648277,648285,910433,648309,648355,910519,910529,910553] (by decide +kernel)⟩
def u949 : PLift (G 124123 124199) := ⟨b [648411,648421,648427,1434867,7988473,648459,648469,910615,910625] (by decide +kernel)⟩
def u950 : PLift (G 124199 124303) := ⟨b [3007783,1434933,910663,1434967,1959257,648565,648579,1435017,648589] (by decide +kernel)⟩
def u951 : PLift (G 124303 124427) := ⟨b [910735,648597,910769,910771,1435063,648637,1697215,910795,1435087] (by decide +kernel)⟩
def u952 : PLift (G 124427 124513) := ⟨b [648715,648717,1697297,1697311,910891,1697335,648765,3008073,648781] (by decide +kernel)⟩
def u953 : PLift (G 124513 124643) := ⟨b [1435233,910961,648829,1435263,3532433,910999,911009,911033,1435353] (by decide +kernel)⟩
def u954 : PLift (G 124643 124739) := ⟨b [648931,648957,911105,1959687,648981,648987,1435423,1435437,911153] (by decide +kernel)⟩
def u955 : PLift (G 124739 124799) := ⟨b [649027,1435473,1697623,911201,2746211,1435497,911213,911215,911225] (by decide +kernel)⟩
def u956 : PLift (G 124799 124951) := ⟨b [3008383,649107,1435543,1435567,649141,1435617,649195,4843501,1959927] (by decide +kernel)⟩
def u957 : PLift (G 124951 125063) := ⟨b [911383,649267,649269,649275,3008575,649291,1435737,2746469,1697917] (by decide +kernel)⟩
def u958 : PLift (G 125063 125149) := ⟨b [1435783,649381,649389,911539,1435833,649405,3008703,649419,911573] (by decide +kernel)⟩
def u959 : PLift (G 125149 125261) := ⟨b [649437,1435903,649485,911633,1435927,649507,649509,1960239,1435963] (by decide +kernel)⟩
def u960 : PLift (G 125261 125371) := ⟨b [649549,649557,911719,911731,1436023,911743,5892497,649627,2746793] (by decide +kernel)⟩
def u961 : PLift (G 125371 125471) := ⟨b [1960379,911815,649675,1960407,911839,1436143,649717,911873,649741] (by decide +kernel)⟩
def u962 : PLift (G 125471 125617) := ⟨b [3009055,1436217,649795,649797,1436247,911971,911983,3009175,912029] (by decide +kernel)⟩
def u963 : PLift (G 125617 125687) := ⟨b [1436337,649909,649915,3533511,3009225,1698515,2747099,649957,649971] (by decide +kernel)⟩
def u964 : PLift (G 125687 125777) := ⟨b [1436407,649981,649995,3009295,650005,3009315,1436457,912175,912185] (by decide +kernel)⟩
def u965 : PLift (G 125777 125899) := ⟨b [912209,650077,1960799,912235,650101,2747261,912295,912319,912329] (by decide +kernel)⟩
def u966 : PLift (G 125899 126011) := ⟨b [650187,912353,1436647,3533801,650221,650229,1960967,650251,5893169] (by decide +kernel)⟩
def u967 : PLift (G 126011 126079) := ⟨b [650299,1698877,912451,1961031,3271759,650325,912473,1436767,912499] (by decide +kernel)⟩
def u968 : PLift (G 126079 126211) := ⟨b [1698943,1436817,650395,1436847,650419,1436863,3009735,650461,912631] (by decide +kernel)⟩
def u969 : PLift (G 126211 126311) := ⟨b [650499,1699087,650515,650517,912665,1961249,912689,912703,650595] (by decide +kernel)⟩
def u970 : PLift (G 126311 126433) := ⟨b [6155623,650605,650611,1437057,912773,650637,1961367,1437117,1699285] (by decide +kernel)⟩
def u971 : PLift (G 126433 126499) := ⟨b [1961441,650731,4058617,650749,912905,3796497,912919,1961499,1437213] (by decide +kernel)⟩
def u972 : PLift (G 126499 126631) := ⟨b [1961507,650805,650829,650835,5107287,1437303,3010185,650899,650901] (by decide +kernel)⟩
def u973 : PLift (G 126631 126739) := ⟨b [1699495,913073,650941,650971,650979,913135,913145,3534591,651021] (by decide +kernel)⟩
def u974 : PLift (G 126739 126851) := ⟨b [651027,1437463,1699615,651045,913193,651069,913255,651115,3010423] (by decide +kernel)⟩
def u975 : PLift (G 126851 126989) := ⟨b [651139,913289,651147,1437633,651211,1699807,651237,4583409,913399] (by decide +kernel)⟩
def u976 : PLift (G 126989 127133) := ⟨b [651277,1962039,1437753,651325,651339,1962087,1962089,1437823,651411] (by decide +kernel)⟩
def u977 : PLift (G 127133 127247) := ⟨b [651421,651427,651445,651451,651477,913639,913649,651507,913673] (by decide +kernel)⟩
def u978 : PLift (G 127247 127321) := ⟨b [1437967,5632273,651549,1962279,651565,913721,3535163,1438017,651589] (by decide +kernel)⟩
def u979 : PLift (G 127321 127453) := ⟨b [3010905,1700195,1438063,913795,651661,913831,651691,913855,913879] (by decide +kernel)⟩
def u980 : PLift (G 127453 127583) := ⟨b [651741,913913,1438207,651781,5108243,913961,2748981,651837,651867] (by decide +kernel)⟩
def u981 : PLift (G 127583 127657) := ⟨b [1438303,914023,1700461,1700465,1438327,3797625,651925,651931,914081] (by decide +kernel)⟩
def u982 : PLift (G 127657 127717) := ⟨b [1438377,914095,651957,3535551,3535553,651979,1438423,651997,1700575] (by decide +kernel)⟩
def u983 : PLift (G 127717 127819) := ⟨b [1438437,1438447,652021,652027,652035,652051,652069,914239,914249] (by decide +kernel)⟩
def u984 : PLift (G 127819 127921) := ⟨b [652107,652125,914275,3011433,652147,652155,4060033,652165,914345] (by decide +kernel)⟩
def u985 : PLift (G 127921 128053) := ⟨b [1962929,1700795,914383,652261,652267,652285,652309,914465,914479] (by decide +kernel)⟩
def u986 : PLift (G 128053 128189) := ⟨b [652341,652387,1963119,2749553,914551,652435,914585,3011743,1438893] (by decide +kernel)⟩
def u987 : PLift (G 128189 128287) := ⟨b [652477,914633,652491,652501,2749661,652525,914671,1438977,914705] (by decide +kernel)⟩
def u988 : PLift (G 128287 128377) := ⟨b [914719,652579,1963319,914753,1439047,652627,652629,914779,3011935] (by decide +kernel)⟩
def u989 : PLift (G 128377 128461) := ⟨b [1439097,1701253,914825,3536271,652699,652701,1701295,1439157,3012033] (by decide +kernel)⟩
def u990 : PLift (G 128461 128549) := ⟨b [2749901,914899,1439193,652765,652771,914921,1701373,6157831,5895689] (by decide +kernel)⟩
def u991 : PLift (G 128549 128659) := ⟨b [652837,3012135,1439283,3798607,915031,652891,652909,3012213,1701521] (by decide +kernel)⟩
def u992 : PLift (G 128659 128761) := ⟨b [3012243,1439383,652957,652965,1439403,652981,653005,653035,653037] (by decide +kernel)⟩
def u993 : PLift (G 128761 128873) := ⟨b [3798777,1439487,653101,653107,4585279,1439553,653125,1439577,915293] (by decide +kernel)⟩
def u994 : PLift (G 128873 128971) := ⟨b [915305,1963887,1439623,1439643,653227,653229,1963959,915391,915401] (by decide +kernel)⟩
def u995 : PLift (G 128971 129049) := ⟨b [653259,653269,915415,1439707,915425,1964009,653299,1439743,653325] (by decide +kernel)⟩
def u996 : PLift (G 129049 129169) := ⟨b [3012633,2750501,653371,915521,1439817,915545,1964127,1964129,915559] (by decide +kernel)⟩
def u997 : PLift (G 129169 129277) := ⟨b [3012753,653475,1439913,653485,915641,653509,1439943,653517,1439983] (by decide +kernel)⟩
def u998 : PLift (G 129277 129379) := ⟨b [653565,915713,1440007,5110025,653581,1440033,653629,653635,13760849] (by decide +kernel)⟩
def u999 : PLift (G 129379 129469) := ⟨b [915811,915833,653691,653707,3275167,653731,915881,2750897,915893] (by decide +kernel)⟩
def u1000 : PLift (G 129469 129539) := ⟨b [653757,653779,915929,653787,653797,653805,1440247,9828857,653821] (by decide +kernel)⟩
def u1001 : PLift (G 129539 129641) := ⟨b [653827,1440273,653869,653875,1702453,916025,1440327,916061,1702495] (by decide +kernel)⟩
def u1002 : PLift (G 129641 129763) := ⟨b [916073,653931,3013255,653995,1964727,654021,916169,654037,654045] (by decide +kernel)⟩
def u1003 : PLift (G 129763 129917) := ⟨b [1440483,1964777,1964801,654091,1964849,1440573,1440607,654181,1702765] (by decide +kernel)⟩
def u1004 : PLift (G 129917 130027) := ⟨b [654205,916351,1964945,916385,1964967,916399,654259,916435,654309] (by decide +kernel)⟩
def u1005 : PLift (G 130027 130121) := ⟨b [654315,654331,916483,1440777,654357,916505,3013663,916519,654387] (by decide +kernel)⟩
def u1006 : PLift (G 130121 130241) := ⟨b [916553,1440847,3800163,654459,916615,3013783,3538073,654499,1440943] (by decide +kernel)⟩
def u1007 : PLift (G 130241 130343) := ⟨b [916673,654541,654547,1965269,1440987,916711,916735,654595,916769] (by decide +kernel)⟩
def u1008 : PLift (G 130343 130423) := ⟨b [1441063,654637,916795,1441087,3013953,654667,916831,916841,654699] (by decide +kernel)⟩
def u1009 : PLift (G 130423 130517) := ⟨b [916855,3014023,916879,916889,654757,1703341,1441203,5897657,1441233] (by decide +kernel)⟩
def u1010 : PLift (G 130517 130631) := ⟨b [654805,654811,2751971,654835,916985,917011,654877,654907,654909] (by decide +kernel)⟩
def u1011 : PLift (G 130631 130693) := ⟨b [1965639,2752073,917071,654931,917081,917083,1441377,1965689,1441407] (by decide +kernel)⟩
def u1012 : PLift (G 130693 130829) := ⟨b [654981,654987,7732905,917201,1703647,655075,917239,1703675,917249] (by decide +kernel)⟩
def u1013 : PLift (G 130829 130981) := ⟨b [655117,1703705,655131,655147,1441593,1441647,655245,3538841,655261] (by decide +kernel)⟩
def u1014 : PLift (G 130981 131101) := ⟨b [1703845,1441707,1703873,655299,1703887,4587489,655347,1441783,917503] (by decide +kernel)⟩
def u1015 : PLift (G 131101 131221) := ⟨b [4587549,3538983,1441833,917561,917575,2752589,1704035,917635,655501] (by decide +kernel)⟩
def u1016 : PLift (G 131221 131317) := ⟨b [655509,1966239,917681,1966259,655555,3539165,917729,1442023,917743] (by decide +kernel)⟩
def u1017 : PLift (G 131317 131441) := ⟨b [1704181,917753,655645,655651,655659,655669,655701,1704295,655725] (by decide +kernel)⟩
def u1018 : PLift (G 131441 131519) := ⟨b [917873,1442167,3801465,655765,3277207,917921,1442217,655789,655795] (by decide +kernel)⟩
def u1019 : PLift (G 131519 131641) := ⟨b [3539391,1442263,1704425,1704445,3015175,655899,1966625,655915,1966647] (by decide +kernel)⟩
def u1020 : PLift (G 131641 131749) := ⟨b [1966649,918103,1442407,1704565,918139,3539583,1442433,2753171,918175] (by decide +kernel)⟩
def u1021 : PLift (G 131749 131849) := ⟨b [656037,3015343,656059,918209,656067,2753223,1442517,656125,918271] (by decide +kernel)⟩
def u1022 : PLift (G 131849 131941) := ⟨b [918281,656149,1704755,656181,656187,656197,1442647,656221,656227] (by decide +kernel)⟩
def u1023 : PLift (G 131941 132071) := ⟨b [656229,656235,1966967,918401,5112737,918451,1442767,6947793,656347] (by decide +kernel)⟩
def u1024 : PLift (G 132071 132199) := ⟨b [3802087,918535,656397,918545,918569,918583,656445,9831497,656461] (by decide +kernel)⟩
def u1025 : PLift (G 132199 132299) := ⟨b [1705063,656517,918665,3015825,918679,918689,1442983,656571,1443007] (by decide +kernel)⟩
def u1026 : PLift (G 132299 132403) := ⟨b [656587,1443033,918761,3015915,656635,1967369,918799,656659,1443103] (by decide +kernel)⟩
def u1027 : PLift (G 132403 132523) := ⟨b [918835,3015993,5113157,656725,918871,1705333,656779,656787,918943] (by decide +kernel)⟩
def u1028 : PLift (G 132523 132619) := ⟨b [918955,1443247,3540401,656821,6161853,656835,1705453,919039,656899] (by decide +kernel)⟩
def u1029 : PLift (G 132619 132697) := ⟨b [1967627,1443343,919063,656925,1443367,1705525,1443387,1705543,919121] (by decide +kernel)⟩
def u1030 : PLift (G 132697 132761) := ⟨b [1967705,656989,656995,656997,5899889,2754179,2754189,919183,1705621] (by decide +kernel)⟩
def u1031 : PLift (G 132761 132893) := ⟨b [919193,3016347,1443537,919265,657139,919289,657147,1443583,1443607] (by decide +kernel)⟩
def u1032 : PLift (G 132893 132989) := ⟨b [657181,1967919,919361,657235,657237,919385,1967969,919399,1705835] (by decide +kernel)⟩
def u1033 : PLift (G 132989 133103) := ⟨b [657277,657301,3016617,1705903,657339,657357,919505,1443807,919529] (by decide +kernel)⟩
def u1034 : PLift (G 133103 133201) := ⟨b [1443823,657397,657405,919553,1968161,657445,919601,1443903,657475] (by decide +kernel)⟩
def u1035 : PLift (G 133201 133303) := ⟨b [3016785,657501,1706105,657541,7997581,3541143,657565,919711,657571] (by decide +kernel)⟩
def u1036 : PLift (G 133303 133391) := ⟨b [919735,1968327,7473353,919759,919769,657637,919783,657667,657675] (by decide +kernel)⟩
def u1037 : PLift (G 133391 133519) := ⟨b [3016975,657691,1444137,3017023,3541319,2754891,919913,919925,657787] (by decide +kernel)⟩
def u1038 : PLift (G 133519 133649) := ⟨b [1968527,657829,919975,4590007,657859,1444303,657885,1968639,1968641] (by decide +kernel)⟩
def u1039 : PLift (G 133649 133723) := ⟨b [920081,1968665,1706533,920105,657979,920129,657997,1706575,1444437] (by decide +kernel)⟩
def u1040 : PLift (G 133723 133853) := ⟨b [658011,658021,920201,658069,3541673,1706675,658101,920263,658131] (by decide +kernel)⟩
def u1041 : PLift (G 133853 133993) := ⟨b [658141,1968881,658165,1968927,658237,658251,1444687,658267,1706845] (by decide +kernel)⟩
def u1042 : PLift (G 133993 134087) := ⟨b [1444713,920431,920465,3017623,1706911,658341,2755499,658365,1706945] (by decide +kernel)⟩
def u1043 : PLift (G 134087 134207) := ⟨b [1444807,3017673,658381,920561,920585,1969169,1707035,920609,920623] (by decide +kernel)⟩
def u1044 : PLift (G 134207 134291) := ⟨b [1444927,658501,658507,658515,658531,1444977,920695,658557,1445007] (by decide +kernel)⟩
def u1045 : PLift (G 134291 134369) := ⟨b [658579,1969301,1445047,658621,658627,658629,2755793,920791,658651] (by decide +kernel)⟩
def u1046 : PLift (G 134369 134503) := ⟨b [920801,658659,3017983,5115137,920849,658725,1445163,1969479,920921] (by decide +kernel)⟩
def u1047 : PLift (G 134503 134639) := ⟨b [1707367,658795,920945,1707445,658875,3542463,2756033,921029,921041] (by decide +kernel)⟩
def u1048 : PLift (G 134639 134753) := ⟨b [3542511,658957,658965,921113,1445403,658987,921139,921163,659029] (by decide +kernel)⟩
def u1049 : PLift (G 134753 134873) := ⟨b [921185,921209,659077,1445527,659125,921271,659139,1445577,659155] (by decide +kernel)⟩
def u1050 : PLift (G 134873 134999) := ⟨b [921305,921319,659197,659205,921353,659211,3542819,3018535,659277] (by decide +kernel)⟩
def u1051 : PLift (G 134999 135089) := ⟨b [1970007,921439,921449,659307,659317,659331,1970057,659347,659365] (by decide +kernel)⟩
def u1052 : PLift (G 135089 135209) := ⟨b [921521,659389,4591567,659419,921583,659461,659469,2756633,659485] (by decide +kernel)⟩
def u1053 : PLift (G 135209 135301) := ⟨b [921641,921643,659509,4591689,1445977,3018855,659565,1708145,1970291] (by decide +kernel)⟩
def u1054 : PLift (G 135301 135403) := ⟨b [2756741,1708183,921761,659635,1708213,921785,921799,659677,921823] (by decide +kernel)⟩
def u1055 : PLift (G 135403 135469) := ⟨b [659691,3018993,659715,1970439,1446153,921881,659749,921895,659755] (by decide +kernel)⟩
def u1056 : PLift (G 135469 135593) := ⟨b [659757,1970487,921929,921943,659821,921991,922003,659869,659877] (by decide +kernel)⟩
def u1057 : PLift (G 135593 135649) := ⟨b [922025,1970607,3543473,922039,1446333,922049,2757063,659925,1446367] (by decide +kernel)⟩
def u1058 : PLift (G 135649 135743) := ⟨b [1970657,2757101,1970679,2757137,659989,8262183,1970729,922159,1708595] (by decide +kernel)⟩
def u1059 : PLift (G 135743 135887) := ⟨b [1446463,660045,1708645,660075,922231,1708693,1970849,660139,660147] (by decide +kernel)⟩
def u1060 : PLift (G 135887 136013) := ⟨b [1446607,660181,660187,6165223,1446633,922361,1446657,922409,922411] (by decide +kernel)⟩
def u1061 : PLift (G 136013 136111) := ⟨b [660301,660315,1446753,660331,1446777,660355,660357,1446813,922531] (by decide +kernel)⟩
def u1062 : PLift (G 136111 136223) := ⟨b [922543,660421,660427,660451,1446897,660477,922625,922639,922649] (by decide +kernel)⟩
def u1063 : PLift (G 136223 136327) := ⟨b [1446943,660525,1446967,660549,1446993,660565,922735,660597,1971327] (by decide +kernel)⟩
def u1064 : PLift (G 136327 136397) := ⟨b [1709191,660621,922769,1447063,922783,1709225,660661,1709243,1447113] (by decide +kernel)⟩
def u1065 : PLift (G 136397 136471) := ⟨b [660685,1971407,660691,1447137,922853,660717,922879,1709317,1447183] (by decide +kernel)⟩
def u1066 : PLift (G 136471 136541) := ⟨b [5641495,1709345,922915,660789,1971519,1709383,660811,660819,1447257] (by decide +kernel)⟩
def u1067 : PLift (G 136541 136651) := ⟨b [660829,660835,3020143,660861,923033,660891,1447327,660909,923081] (by decide +kernel)⟩
def u1068 : PLift (G 136651 136751) := ⟨b [923083,1447377,1709555,660981,923141,3020295,1447447,661021,661027] (by decide +kernel)⟩
def u1069 : PLift (G 136751 136861) := ⟨b [8263215,1447473,923201,2758217,661099,1447533,923273,1971857,661147] (by decide +kernel)⟩
def u1070 : PLift (G 136861 136973) := ⟨b [3020445,1709743,661171,923321,1447617,1447663,923381,923383,923395] (by decide +kernel)⟩
def u1071 : PLift (G 136973 137089) := ⟨b [661261,661267,1971995,5117727,1447713,923431,2758469,661365,1447807] (by decide +kernel)⟩
def u1072 : PLift (G 137089 137191) := ⟨b [3020673,661405,3020703,923563,3545015,661435,923585,923609,1447903] (by decide +kernel)⟩
def u1073 : PLift (G 137191 137303) := ⟨b [3282919,661485,923633,3020793,661507,923671,923683,923705,1972287] (by decide +kernel)⟩
def u1074 : PLift (G 137303 137387) := ⟨b [1448023,1710185,661627,4855933,1448073,1710223,661651,1710233,1448103] (by decide +kernel)⟩
def u1075 : PLift (G 137387 137483) := ⟨b [661675,923825,3020983,661701,661725,661731,1448167,923885,661765] (by decide +kernel)⟩
def u1076 : PLift (G 137483 137597) := ⟨b [661771,661779,661795,1972527,923969,2759007,661861,924019,2759033] (by decide +kernel)⟩
def u1077 : PLift (G 137597 137723) := ⟨b [661885,1448343,1448353,3545511,661941,661947,661987,924139,2759153] (by decide +kernel)⟩
def u1078 : PLift (G 137723 137849) := ⟨b [662011,1448457,924175,2759211,924209,924223,924235,1972835,1972839] (by decide +kernel)⟩
def u1079 : PLift (G 137849 137947) := ⟨b [924281,1448587,3021453,924305,662197,1710775,1448647,662221,662229] (by decide +kernel)⟩
def u1080 : PLift (G 137947 138071) := ⟨b [662235,662245,1448703,924425,1973007,924439,924473,662341,662347] (by decide +kernel)⟩
def u1081 : PLift (G 138071 138163) := ⟨b [3545943,662365,924511,662389,662395,1448833,2759579,1448863,662445] (by decide +kernel)⟩
def u1082 : PLift (G 138163 138251) := ⟨b [662451,662467,662469,1973199,662485,924641,4594687,1973249,924679] (by decide +kernel)⟩
def u1083 : PLift (G 138251 138373) := ⟨b [662539,662571,3021873,6167623,924751,662611,2759777,662637,662659] (by decide +kernel)⟩
def u1084 : PLift (G 138373 138461) := ⟨b [662661,662677,924833,662691,1449127,662715,1449153,924881,662739] (by decide +kernel)⟩
def u1085 : PLift (G 138461 138569) := ⟨b [662749,662757,662781,924929,1711375,1711381,3808563,1711423,662851] (by decide +kernel)⟩
def u1086 : PLift (G 138569 138641) := ⟨b [925001,5119307,1449297,925013,662875,6167911,925049,662917,3546509] (by decide +kernel)⟩
def u1087 : PLift (G 138641 138793) := ⟨b [925073,1449367,1711525,925111,662971,925159,1711595,663027,663051] (by decide +kernel)⟩
def u1088 : PLift (G 138793 138889) := ⟨b [1449513,663085,3022383,663109,663117,1973849,1449583,663157,925315] (by decide +kernel)⟩
def u1089 : PLift (G 138889 139021) := ⟨b [10100361,663181,663187,663205,1449643,1449657,1973967,925399,925409] (by decide +kernel)⟩
def u1090 : PLift (G 139021 139169) := ⟨b [663309,1449753,663355,3546951,663379,663397,925553,663411,663421] (by decide +kernel)⟩
def u1091 : PLift (G 139169 139297) := ⟨b [925601,2760617,663475,1974207,5644225,925673,663555,1449993,663579] (by decide +kernel)⟩
def u1092 : PLift (G 139297 139367) := ⟨b [3547169,663589,1712167,663597,925745,663621,663627,1974351,925793] (by decide +kernel)⟩
def u1093 : PLift (G 139367 139457) := ⟨b [1450087,3022953,663675,2760833,663685,925841,925855,663717,3023023] (by decide +kernel)⟩
def u1094 : PLift (G 139457 139571) := ⟨b [925889,663747,1450203,1450207,663781,1712365,1974519,1450257,663835] (by decide +kernel)⟩
def u1095 : PLift (G 139571 139681) := ⟨b [663859,663877,926023,663885,4596057,663907,1450347,926093,1450383] (by decide +kernel)⟩
def u1096 : PLift (G 139681 139759) := ⟨b [1974689,926129,1450423,663997,4071881,3547601,1712603,664035,1450473] (by decide +kernel)⟩
def u1097 : PLift (G 139759 139891) := ⟨b [926191,664075,5120537,1450533,3285559,664125,1712725,1974879,664171] (by decide +kernel)⟩
def u1098 : PLift (G 139891 139987) := ⟨b [664179,664189,664195,1974929,1974947,1450663,1450687,3547841,2761421] (by decide +kernel)⟩
def u1099 : PLift (G 139987 140123) := ⟨b [926419,3023575,926431,926441,1450773,926489,664357,8004391,3023695] (by decide +kernel)⟩
def u1100 : PLift (G 140123 140221) := ⟨b [664411,1450863,3548031,926599,664459,926609,926623,664485,1450927] (by decide +kernel)⟩
def u1101 : PLift (G 140221 140321) := ⟨b [1713085,664515,664525,926681,926695,1713133,6956025,926729,664605] (by decide +kernel)⟩
def u1102 : PLift (G 140321 140417) := ⟨b [1713185,664621,664627,7480383,664651,664669,3023985,1451127,664699] (by decide +kernel)⟩
def u1103 : PLift (G 140417 140527) := ⟨b [926849,664707,1451143,664731,4596897,664741,3548345,664765,1975529] (by decide +kernel)⟩
def u1104 : PLift (G 140527 140617) := ⟨b [1451247,664821,664837,926983,1451277,664875,1975601,664891,664899] (by decide +kernel)⟩
def u1105 : PLift (G 140617 140689) := ⟨b [11412809,664915,664917,1975647,927091,1451383,664965,927113,664971] (by decide +kernel)⟩
def u1106 : PLift (G 140689 140797) := ⟨b [1975697,665005,927161,927163,665029,3024343,1975769,1451493,927211] (by decide +kernel)⟩
def u1107 : PLift (G 140797 140891) := ⟨b [665085,665101,665115,3024415,665125,1713703,927295,1451587,2762309] (by decide +kernel)⟩
def u1108 : PLift (G 140891 141023) := ⟨b [665179,665181,1451617,665197,1975937,665227,1451697,1451703,665277] (by decide +kernel)⟩
def u1109 : PLift (G 141023 141131) := ⟨b [1451743,927473,665349,665355,1451793,927511,665389,665395,3024705] (by decide +kernel)⟩
def u1110 : PLift (G 141131 141233) := ⟨b [665419,665445,927593,665467,665469,927631,927641,665509,927655] (by decide +kernel)⟩
def u1111 : PLift (G 141233 141311) := ⟨b [927665,5121977,927689,1451983,665557,665565,665571,665589,927739] (by decide +kernel)⟩
def u1112 : PLift (G 141311 141443) := ⟨b [1976319,1714183,927785,1976367,665659,665685,927835,665701,927871] (by decide +kernel)⟩
def u1113 : PLift (G 141443 141551) := ⟨b [665731,1976469,3025065,927929,3549371,665797,927943,3549401,665827] (by decide +kernel)⟩
def u1114 : PLift (G 141551 141653) := ⟨b [1976559,665875,1976609,665901,1976627,1452343,665917,1976645,3025233] (by decide +kernel)⟩
def u1115 : PLift (G 141653 141719) := ⟨b [665941,665955,4598119,665965,1714543,928121,2763137,665995,1714573] (by decide +kernel)⟩
def u1116 : PLift (G 141719 141829) := ⟨b [1976727,666019,928193,1452487,3811785,666061,1452513,666091,666099] (by decide +kernel)⟩
def u1117 : PLift (G 141829 141937) := ⟨b [1714693,928265,666139,666141,1452583,1714735,666195,666205,666219] (by decide +kernel)⟩
def u1118 : PLift (G 141937 142039) := ⟨b [1976945,666229,3025543,8268425,666259,928423,1452727,666307,1977039] (by decide +kernel)⟩
def u1119 : PLift (G 142039 142151) := ⟨b [928471,928481,1452777,666349,666355,928529,666387,1714975,666411] (by decide +kernel)⟩
def u1120 : PLift (G 142151 142223) := ⟨b [3025735,666445,1715023,928601,4598631,666477,928625,666499,928649] (by decide +kernel)⟩
def u1121 : PLift (G 142223 142381) := ⟨b [1452943,3025815,1452957,6171583,2763737,1977327,928759,1453077,3025953] (by decide +kernel)⟩
def u1122 : PLift (G 142381 142529) := ⟨b [666669,1977399,666691,666709,1453147,928865,666741,666757,3026085] (by decide +kernel)⟩
def u1123 : PLift (G 142529 142591) := ⟨b [928961,1453257,928975,666835,928985,1977567,1715431,666861,666877] (by decide +kernel)⟩
def u1124 : PLift (G 142591 142711) := ⟨b [929023,929033,1453327,3812625,666907,2764097,929105,929129,2764139] (by decide +kernel)⟩
def u1125 : PLift (G 142711 142837) := ⟨b [929143,667021,667045,1715623,667059,667075,667077,3550671,1715675] (by decide +kernel)⟩
def u1126 : PLift (G 142837 142949) := ⟨b [667125,1715705,667155,3026455,1453593,1453617,929335,667195,667227] (by decide +kernel)⟩
def u1127 : PLift (G 142949 143093) := ⟨b [667237,667251,3026553,667261,667267,1977989,3550865,667341,1453783] (by decide +kernel)⟩
def u1128 : PLift (G 143093 143239) := ⟨b [667381,929539,3026695,2764553,1453857,667429,1978167,929609,667485] (by decide +kernel)⟩
def u1129 : PLift (G 143239 143329) := ⟨b [929671,1453963,929681,1453977,1978269,7745439,3551153,1978295,667579] (by decide +kernel)⟩
def u1130 : PLift (G 143329 143467) := ⟨b [5910497,667621,667645,667675,3551273,667701,3027003,929875,2764901] (by decide +kernel)⟩
def u1131 : PLift (G 143467 143527) := ⟨b [1978475,667765,667771,929921,667789,929935,667797,929945,4599967] (by decide +kernel)⟩
def u1132 : PLift (G 143527 143629) := ⟨b [929959,929969,929983,1454287,3027153,667861,1454313,930041,1454337] (by decide +kernel)⟩
def u1133 : PLift (G 143629 143729) := ⟨b [667917,667939,667941,667957,667965,1454407,667987,3813727,1716583] (by decide +kernel)⟩
def u1134 : PLift (G 143729 143831) := ⟨b [930161,930175,668067,1716655,668085,1454527,668101,668109,668115] (by decide +kernel)⟩
def u1135 : PLift (G 143831 143977) := ⟨b [1978839,3027417,930305,1978887,1978889,668197,930379,1978961,1978979] (by decide +kernel)⟩
def u1136 : PLift (G 143977 144103) := ⟨b [1454697,668269,1979007,668301,1716895,668325,668349,1979079,1454793] (by decide +kernel)⟩
def u1137 : PLift (G 144103 144241) := ⟨b [930535,930571,930593,930595,1454887,6173481,668461,668491,930655] (by decide +kernel)⟩
def u1138 : PLift (G 144241 144323) := ⟨b [3552113,930679,668541,668547,3289999,3027873,668587,930739,3552183] (by decide +kernel)⟩
def u1139 : PLift (G 144323 144439) := ⟨b [668611,668629,2765789,668667,1455103,1455127,3552281,668701,930859] (by decide +kernel)⟩
def u1140 : PLift (G 144439 144563) := ⟨b [1717303,668739,668749,3028063,3028065,930929,1717375,668827,668829] (by decide +kernel)⟩
def u1141 : PLift (G 144563 144667) := ⟨b [668851,931001,1455297,931015,668877,931025,2766051,668917,668947] (by decide +kernel)⟩
def u1142 : PLift (G 144667 144763) := ⟨b [931099,1979679,668989,1979717,3028303,669019,931169,4076911,669045] (by decide +kernel)⟩
def u1143 : PLift (G 144763 144887) := ⟨b [669051,669061,669067,3028375,3028401,1717693,1979847,931279,669171] (by decide +kernel)⟩
def u1144 : PLift (G 144887 144983) := ⟨b [1455607,1979897,669187,669205,2766371,669229,1979969,931399,669261] (by decide +kernel)⟩
def u1145 : PLift (G 144983 145091) := ⟨b [1455703,1455727,3028593,669309,5125767,669325,669331,931495,1717933] (by decide +kernel)⟩
def u1146 : PLift (G 145091 145219) := ⟨b [669379,669397,931553,669421,1718003,2766617,931625,931639,669501] (by decide +kernel)⟩
def u1147 : PLift (G 145219 145361) := ⟨b [669507,669541,669547,669555,669571,931721,1456023,669595,2766789] (by decide +kernel)⟩
def u1148 : PLift (G 145361 145459) := ⟨b [1718225,669669,3028975,1718263,1456137,931855,931865,3029025,669739] (by decide +kernel)⟩
def u1149 : PLift (G 145459 145531) := ⟨b [669747,1456183,1718335,669765,1456207,2766941,1980519,1456233,669805] (by decide +kernel)⟩
def u1150 : PLift (G 145531 145637) := ⟨b [1980539,931975,669835,669837,932009,669877,6174913,669891,1980641] (by decide +kernel)⟩
def u1151 : PLift (G 145637 145723) := ⟨b [669925,1718507,669949,1980687,3029265,932119,1456423,669997,932153] (by decide +kernel)⟩
def u1152 : PLift (G 145723 145823) := ⟨b [932155,1980761,670045,1718623,670059,1456497,3029383,932239,932251] (by decide +kernel)⟩
def u1153 : PLift (G 145823 145963) := ⟨b [1456543,670117,670149,3553751,1456617,1456623,670219,670221,670237] (by decide +kernel)⟩
def u1154 : PLift (G 145963 146033) := ⟨b [670251,1456687,3553841,670275,4602439,932441,670299,670309,932455] (by decide +kernel)⟩
def u1155 : PLift (G 146033 146141) := ⟨b [932465,1718915,932489,670347,1456783,670365,670381,670387,670405] (by decide +kernel)⟩
def u1156 : PLift (G 146141 146249) := ⟨b [670429,5126897,1456893,932623,670485,670491,670501,1981229,1719103] (by decide +kernel)⟩
def u1157 : PLift (G 146249 146359) := ⟨b [932681,932705,670579,932729,670587,670597,670605,670611,670635] (by decide +kernel)⟩
def u1158 : PLift (G 146359 146449) := ⟨b [932791,932801,670669,932815,2767829,1457127,932849,1457143,670725] (by decide +kernel)⟩
def u1159 : PLift (G 146449 146581) := ⟨b [3030033,670765,932945,1981527,6175833,932959,670827,1457263,670851] (by decide +kernel)⟩
def u1160 : PLift (G 146581 146683) := ⟨b [670869,670891,933041,2768057,3030223,933079,670957,670965,933113] (by decide +kernel)⟩
def u1161 : PLift (G 146683 146819) := ⟨b [670971,670989,1719583,933175,671037,933199,933209,933233,1457527] (by decide +kernel)⟩
def u1162 : PLift (G 146819 146921) := ⟨b [671107,2768273,671125,671131,933281,1457577,671179,671181,671205] (by decide +kernel)⟩
def u1163 : PLift (G 146921 147029) := ⟨b [933353,671221,1719805,2768393,1457697,1457703,671275,671277,1719875] (by decide +kernel)⟩
def u1164 : PLift (G 147029 147139) := ⟨b [671317,933463,1457767,1457793,671371,933521,1457817,671395,933569] (by decide +kernel)⟩
def u1165 : PLift (G 147139 147229) := ⟨b [671427,933583,3030747,671467,671485,933641,933643,671509,671515] (by decide +kernel)⟩
def u1166 : PLift (G 147229 147331) := ⟨b [1720093,671541,1457983,671571,3030873,671581,671587,3555183,933751] (by decide +kernel)⟩
def u1167 : PLift (G 147331 147419) := ⟨b [2768771,933773,671635,933785,933809,1720255,671685,933833,1982417] (by decide +kernel)⟩
def u1168 : PLift (G 147419 147547) := ⟨b [671707,933881,3817467,2768897,1982489,933919,1458223,671805,2768981] (by decide +kernel)⟩
def u1169 : PLift (G 147547 147647) := ⟨b [671835,6176863,671845,671859,1458303,934039,671901,934049,671917] (by decide +kernel)⟩
def u1170 : PLift (G 147647 147743) := ⟨b [1458367,1982669,7749847,1458393,934121,1458423,671997,934159,1982747] (by decide +kernel)⟩
def u1171 : PLift (G 147743 147827) := ⟨b [1458463,934193,1982777,672061,672067,934219,1458513,934231,934243] (by decide +kernel)⟩
def u1172 : PLift (G 147827 147997) := ⟨b [672115,1458573,672147,1982871,934313,934351,1458657,1720813,934409] (by decide +kernel)⟩
def u1173 : PLift (G 147997 148139) := ⟨b [672285,672301,1720885,672349,934495,934505,1983087,672379,672411] (by decide +kernel)⟩
def u1174 : PLift (G 148139 148207) := ⟨b [672427,5128883,3031735,1458873,672445,672459,934625,1983207,4604649] (by decide +kernel)⟩
def u1175 : PLift (G 148207 148361) := ⟨b [934639,672517,672531,3031833,1721143,672589,934735,1983339,672627] (by decide +kernel)⟩
def u1176 : PLift (G 148361 148457) := ⟨b [934793,1459087,1721245,672675,934831,672691,672699,3556301,1983447] (by decide +kernel)⟩
def u1177 : PLift (G 148457 148549) := ⟨b [934889,672757,934903,672771,2769941,1459233,672805,672819,2769977] (by decide +kernel)⟩
def u1178 : PLift (G 148549 148669) := ⟨b [1721413,1459293,672867,1983617,3556499,4080793,935071,935095,672955] (by decide +kernel)⟩
def u1179 : PLift (G 148669 148781) := ⟨b [672957,1721555,1459413,4080871,1721585,673011,1459447,673035,673051] (by decide +kernel)⟩
def u1180 : PLift (G 148781 148873) := ⟨b [935213,935215,935225,935249,673117,673141,673147,1721725,935299] (by decide +kernel)⟩
def u1181 : PLift (G 148873 148961) := ⟨b [3032457,673179,935345,3556793,935359,673219,1721797,673237,3032541] (by decide +kernel)⟩
def u1182 : PLift (G 148961 149059) := ⟨b [935393,3556863,935429,1984019,673309,673315,935465,673341,935489] (by decide +kernel)⟩
def u1183 : PLift (G 149059 149143) := ⟨b [673347,673357,1721941,1459807,673387,1721965,1984119,1459833,4081279] (by decide +kernel)⟩
def u1184 : PLift (G 149143 149249) := ⟨b [935575,935585,5129895,4605609,673461,1459903,4605645,673501,4081399] (by decide +kernel)⟩
def u1185 : PLift (G 149249 149341) := ⟨b [935681,673539,1459977,673557,935719,935729,673597,673611,673621] (by decide +kernel)⟩
def u1186 : PLift (G 149341 149419) := ⟨b [673629,3032935,935803,1460097,935813,935825,4605847,673699,935849] (by decide +kernel)⟩
def u1187 : PLift (G 149419 149521) := ⟨b [935851,1460143,935873,673747,935921,673779,1460217,935935,3557391] (by decide +kernel)⟩
def u1188 : PLift (G 149521 149623) := ⟨b [4605969,1984539,1460253,1460263,935983,935993,935995,673867,673891] (by decide +kernel)⟩
def u1189 : PLift (G 149623 149749) := ⟨b [936055,673915,673917,6965433,1984719,1460433,936149,936161,2771171] (by decide +kernel)⟩
def u1190 : PLift (G 149749 149861) := ⟨b [674037,3033343,1722631,1722635,1722655,674091,936259,674125,936271] (by decide +kernel)⟩
def u1191 : PLift (G 149861 149953) := ⟨b [674149,674155,1460593,674181,674187,674197,936343,1722785,674227] (by decide +kernel)⟩
def u1192 : PLift (G 149953 150067) := ⟨b [4082113,936401,936403,936425,1985009,2771451,936473,674341,1722925] (by decide +kernel)⟩
def u1193 : PLift (G 150067 150169) := ⟨b [674355,674365,674371,936521,2771531,1460817,1460827,674419,1723015] (by decide +kernel)⟩
def u1194 : PLift (G 150169 150239) := ⟨b [1985177,1460913,674485,674491,936641,674499,2771657,936653,3558095] (by decide +kernel)⟩
def u1195 : PLift (G 150239 150377) := ⟨b [3033823,936679,1461007,674587,674589,674611,936761,1461063,1461093] (by decide +kernel)⟩
def u1196 : PLift (G 150377 150473) := ⟨b [936809,674667,1461103,1723265,1461127,674701,1461147,1985439,936871] (by decide +kernel)⟩
def u1197 : PLift (G 150473 150583) := ⟨b [936905,936929,1461223,674805,674811,674821,1985559,936991,1985579] (by decide +kernel)⟩
def u1198 : PLift (G 150583 150707) := ⟨b [937015,674875,674877,937039,1723475,937049,4607097,674947,1461417] (by decide +kernel)⟩
def u1199 : PLift (G 150707 150833) := ⟨b [674995,8277185,1461463,1461487,3558641,675067,1985799,675085,675115] (by decide +kernel)⟩
def u1200 : PLift (G 150833 150919) := ⟨b [937265,937279,675157,1723745,1461603,3034473,675181,675189,675195] (by decide +kernel)⟩
def u1201 : PLift (G 150919 151009) := ⟨b [937351,937361,1985967,3034545,1461687,675267,675277,937423,1461727] (by decide +kernel)⟩
def u1202 : PLift (G 151009 151153) := ⟨b [7491041,675301,675315,937481,937483,2772497,675379,937553,675429] (by decide +kernel)⟩
def u1203 : PLift (G 151153 151241) := ⟨b [1461873,675445,675451,937601,2772611,675477,4607649,1724077,675525] (by decide +kernel)⟩
def u1204 : PLift (G 151241 151339) := ⟨b [1986249,675531,1461967,675541,1461993,937711,937721,937735,937769] (by decide +kernel)⟩
def u1205 : PLift (G 151339 151433) := ⟨b [675627,1462063,675645,675667,1724245,1986399,675685,937855,1724293] (by decide +kernel)⟩
def u1206 : PLift (G 151433 151531) := ⟨b [937865,675739,937903,1724341,937915,675787,675795,675805,675811] (by decide +kernel)⟩
def u1207 : PLift (G 151531 151607) := ⟨b [675819,5394417,675837,937985,3559433,1462293,675867,675885,675891] (by decide +kernel)⟩
def u1208 : PLift (G 151607 151687) := ⟨b [1462327,1986617,1986639,675925,675931,2773091,675955,938105,3035265] (by decide +kernel)⟩
def u1209 : PLift (G 151687 151787) := ⟨b [938119,675981,1462423,676005,5918897,676021,938201,676059,1462503] (by decide +kernel)⟩
def u1210 : PLift (G 151787 151897) := ⟨b [676075,1986807,676101,1462537,938273,1462567,1986857,3035455,676171] (by decide +kernel)⟩
def u1211 : PLift (G 151897 152017) := ⟨b [2773337,3297629,3559775,676197,938369,1986947,1462687,1986977,676291] (by decide +kernel)⟩
def u1212 : PLift (G 152017 152093) := ⟨b [2773457,676315,676317,5132775,3035625,1462783,1724941,938513,938515] (by decide +kernel)⟩
def u1213 : PLift (G 152093 152219) := ⟨b [676381,1987119,1462843,676435,1462903,676477,1462917,938635,676501] (by decide +kernel)⟩
def u1214 : PLift (G 152219 152363) := ⟨b [676507,3822247,4084399,938681,676555,1725151,1463013,938729,3298039] (by decide +kernel)⟩
def u1215 : PLift (G 152363 152429) := ⟨b [676651,1463097,938813,1987397,938825,938839,938849,676707,1463143] (by decide +kernel)⟩
def u1216 : PLift (G 152429 152539) := ⟨b [676717,938873,938875,676747,1725325,676789,3036103,676819,676821] (by decide +kernel)⟩
def u1217 : PLift (G 152539 152641) := ⟨b [676827,938995,1463287,676885,1725463,1987625,1463343,1725493,1987647] (by decide +kernel)⟩
def u1218 : PLift (G 152641 152777) := ⟨b [3560513,939089,1725535,939113,677005,677011,939161,939185,939199] (by decide +kernel)⟩
def u1219 : PLift (G 152777 152843) := ⟨b [939209,1463503,939223,3036393,677107,677109,1463553,677125,939271] (by decide +kernel)⟩
def u1220 : PLift (G 152843 152947) := ⟨b [677131,939283,1463577,3036463,939329,3560771,939341,677227,1987949] (by decide +kernel)⟩
def u1221 : PLift (G 152947 153071) := ⟨b [677235,1463673,4085119,677269,1725853,939425,3036585,677347,677355] (by decide +kernel)⟩
def u1222 : PLift (G 153071 153191) := ⟨b [1988079,1463793,677365,939521,677395,939545,677421,1463857,939583] (by decide +kernel)⟩
def u1223 : PLift (G 153191 153319) := ⟨b [3036775,939679,1988267,677557,5134007,677565,939713,1464007,1464033] (by decide +kernel)⟩
def u1224 : PLift (G 153319 153421) := ⟨b [3036903,2774777,1464063,939785,3561231,1726235,677667,1464127,5134145] (by decide +kernel)⟩
def u1225 : PLift (G 153421 153509) := ⟨b [677709,677715,677725,1464163,939881,1464177,677757,939919,939931] (by decide +kernel)⟩
def u1226 : PLift (G 153509 153607) := ⟨b [677797,1988519,1726385,939955,1988537,677821,677845,677851,677877] (by decide +kernel)⟩
def u1227 : PLift (G 153607 153739) := ⟨b [940039,677899,1464343,940073,1988657,940121,940133,3037303,678021] (by decide +kernel)⟩
def u1228 : PLift (G 153739 153887) := ⟨b [678027,1464463,2775189,678045,678051,1464537,3037425,1726735,678165] (by decide +kernel)⟩
def u1229 : PLift (G 153887 153991) := ⟨b [1464607,3037473,1988919,2775353,1726793,678229,678235,678237,940385] (by decide +kernel)⟩
def u1230 : PLift (G 153991 154079) := ⟨b [3561863,678285,940433,678315,678331,1464777,940493,678355,940505] (by decide +kernel)⟩
def u1231 : PLift (G 154079 154181) := ⟨b [1989087,5134817,1464807,940529,3037695,1464847,1464873,678445,940591] (by decide +kernel)⟩
def u1232 : PLift (G 154181 154279) := ⟨b [678469,940615,678499,678501,678517,940675,1464967,1989275,678565] (by decide +kernel)⟩
def u1233 : PLift (G 154279 154373) := ⟨b [940711,940723,1465023,940745,1989329,678621,940771,1727215,1989377] (by decide +kernel)⟩
def u1234 : PLift (G 154373 154501) := ⟨b [678661,678675,940841,2775857,1465143,5135175,678747,1465207,678781] (by decide +kernel)⟩
def u1235 : PLift (G 154501 154619) := ⟨b [4610949,678811,940975,1727435,678861,3824595,678877,1727455,678901] (by decide +kernel)⟩
def u1236 : PLift (G 154619 154727) := ⟨b [678907,1989629,678931,678955,678957,3038265,678979,941131,1989731] (by decide +kernel)⟩
def u1237 : PLift (G 154727 154823) := ⟨b [1465447,679021,679035,1465473,941201,679075,679077,1989807,941239] (by decide +kernel)⟩
def u1238 : PLift (G 154823 154933) := ⟨b [1465543,4087001,3038433,3562743,1989881,679165,679171,3038481,941359] (by decide +kernel)⟩
def u1239 : PLift (G 154933 155047) := ⟨b [679221,941369,1465663,679269,3038575,679291,941441,2776457,679315] (by decide +kernel)⟩
def u1240 : PLift (G 155047 155153) := ⟨b [1465767,679357,941513,679371,1465807,941551,3563009] (by decide +kernel)⟩
def u1241 : PLift (G 155153 155209) := ⟨b [941585,3825177,941599,679459,1728055,941633,941635] (by decide +kernel)⟩
def u1242 : PLift (G 155209 155303) := ⟨b [1990217,679507,5135967,679539,1728133,1728155,941731] (by decide +kernel)⟩
def u1243 : PLift (G 155303 155383) := ⟨b [1990311,1466037,1466047,679621,679659,1466097,679669] (by decide +kernel)⟩
def u1244 : PLift (G 155383 155461) := ⟨b [1728247,679675,5136135,679701,1466143,1466163,679741] (by decide +kernel)⟩
def u1245 : PLift (G 155461 155557) := ⟨b [1990469,3039057,679789,679797,9068417,941969,679827] (by decide +kernel)⟩
def u1246 : PLift (G 155557 155621) := ⟨b [679845,3563441,679867,1728445,5136329,1728463,1728473] (by decide +kernel)⟩
def u1247 : PLift (G 155621 155693) := ⟨b [679909,679915,679941,942089,1466383,5660695,4612137] (by decide +kernel)⟩
def u1248 : PLift (G 155693 155741) := ⟨b [679981,679987,942139,680005,1990727,680011,680019] (by decide +kernel)⟩
def u1249 : PLift (G 155741 155809) := ⟨b [2777181,680035,1466493,942209,1466503,680085,942233] (by decide +kernel)⟩
def u1250 : PLift (G 155809 155887) := ⟨b [3825825,1728685,1990841,942281,2777291,1990869,942295] (by decide +kernel)⟩
def u1251 : PLift (G 155887 156041) := ⟨b [942319,1728755,1466613,942353,942439,680299,680307] (by decide +kernel)⟩
def u1252 : PLift (G 156041 156127) := ⟨b [1728905,680347,680349,3039655,942521,680397,3563991] (by decide +kernel)⟩
def u1253 : PLift (G 156127 156229) := ⟨b [942559,680419,1991147,942583,1729021,1466937,680515] (by decide +kernel)⟩
def u1254 : PLift (G 156229 156319) := ⟨b [1729093,3039825,680541,942689,680547,680557,3564179] (by decide +kernel)⟩
def u1255 : PLift (G 156319 156421) := ⟨b [942751,942761,680635,1467073,4612809,680659,680707] (by decide +kernel)⟩
def u1256 : PLift (G 156421 156521) := ⟨b [1991429,680725,680755,942919,680779,680781,942943] (by decide +kernel)⟩
def u1257 : PLift (G 156521 156623) := ⟨b [1729385,680827,3564449,680877,943025,10904505,3040203] (by decide +kernel)⟩
def u1258 : PLift (G 156623 156683) := ⟨b [1467343,1729495,943073,680947,1991679,680965,943111] (by decide +kernel)⟩
def u1259 : PLift (G 156683 156749) := ⟨b [680971,680979,943135,680995,5137455,943159,681021] (by decide +kernel)⟩
def u1260 : PLift (G 156749 156841) := ⟨b [681037,681069,681085,943231,1991825,943255,943265] (by decide +kernel)⟩
def u1261 : PLift (G 156841 156967) := ⟨b [3826857,1467607,681187,1729765,1467633,681229,943375] (by decide +kernel)⟩
def u1262 : PLift (G 156967 157049) := ⟨b [1467687,681259,943411,2778447,681301,681307,681325] (by decide +kernel)⟩
def u1263 : PLift (G 157049 157127) := ⟨b [943481,681339,2778497,681349,6972825,1467823,681397] (by decide +kernel)⟩
def u1264 : PLift (G 157127 157207) := ⟨b [1467847,681421,681429,681451,3565049,681469,2778629] (by decide +kernel)⟩
def u1265 : PLift (G 157207 157247) := ⟨b [1467927,681499,943649,681507,681517,943663,943675] (by decide +kernel)⟩
def u1266 : PLift (G 157247 157291) := ⟨b [1467967,681541,681547,1992279,1467993,943709,943711] (by decide +kernel)⟩
def u1267 : PLift (G 157291 157363) := ⟨b [681579,943735,681595,1992329,943759,681637,5662375] (by decide +kernel)⟩
def u1268 : PLift (G 157363 157477) := ⟨b [681651,1468113,681699,681715,681717,943865,943889] (by decide +kernel)⟩
def u1269 : PLift (G 157477 157559) := ⟨b [681765,681771,1992497,2778953,1730383,681811,943975] (by decide +kernel)⟩
def u1270 : PLift (G 157559 157649) := ⟨b [4614007,3041145,681859,681867,681915,681925,944071] (by decide +kernel)⟩
def u1271 : PLift (G 157649 157747) := ⟨b [944081,681955,2779109,1992687,1730585,682021,682027] (by decide +kernel)⟩
def u1272 : PLift (G 157747 157831) := ⟨b [682035,944201,682059,944225,3041383,682101,1468543] (by decide +kernel)⟩
def u1273 : PLift (G 157831 157901) := ⟨b [4089991,682125,944273,682155,944309,944321,1992905] (by decide +kernel)⟩
def u1274 : PLift (G 157901 158003) := ⟨b [682189,682195,682219,682221,944383,3041575,944431] (by decide +kernel)⟩
def u1275 : PLift (G 158003 158113) := ⟨b [682291,944441,1993025,682317,1468767,1730935,1468797] (by decide +kernel)⟩
def u1276 : PLift (G 158113 158209) := ⟨b [1468833,944561,682429,1468863,1993169,682477,944633] (by decide +kernel)⟩
def u1277 : PLift (G 158209 158293) := ⟨b [3041793,944659,3566103,1468953,682531,944693,682557] (by decide +kernel)⟩
def u1278 : PLift (G 158293 158363) := ⟨b [682581,1469023,3566201,682629,3566223,682645,3041943] (by decide +kernel)⟩
def u1279 : PLift (G 158363 158449) := ⟨b [682651,682659,944825,944839,682707,682717,944875] (by decide +kernel)⟩
def u1280 : PLift (G 158449 158563) := ⟨b [5139185,944921,682795,1993527,1731391,944969,1993559] (by decide +kernel)⟩
def u1281 : PLift (G 158563 158617) := ⟨b [682851,1469287,682861,1993589,3042175,682885,682899] (by decide +kernel)⟩
def u1282 : PLift (G 158617 158731) := ⟨b [1469337,945053,945065,1469367,945089,1993671,682987] (by decide +kernel)⟩
def u1283 : PLift (G 158731 158791) := ⟨b [3042315,1469467,683037,6188071,6188073,683059,945209] (by decide +kernel)⟩
def u1284 : PLift (G 158791 158909) := ⟨b [945223,683091,683131,945281,2780303,683155,3566753] (by decide +kernel)⟩
def u1285 : PLift (G 158909 159013) := ⟨b [683197,683211,1469647,683229,945391,683269,945425] (by decide +kernel)⟩
def u1286 : PLift (G 159013 159113) := ⟨b [1731877,945449,1469743,683347,1994081,945511,1469817] (by decide +kernel)⟩
def u1287 : PLift (G 159113 159191) := ⟨b [945545,1994127,683445,945593,1469887,1994177,683467] (by decide +kernel)⟩
def u1288 : PLift (G 159191 159287) := ⟨b [1994199,1469913,3304927,945641,1469943,683515,945665] (by decide +kernel)⟩
def u1289 : PLift (G 159287 159361) := ⟨b [1470007,683581,3042895,1732183,1470057,683635,683637] (by decide +kernel)⟩
def u1290 : PLift (G 159361 159457) := ⟨b [1994369,683677,1470123,1470127,1732285,6188743,683725] (by decide +kernel)⟩
def u1291 : PLift (G 159457 159521) := ⟨b [1470177,945895,683757,945905,683779,945931,1470223] (by decide +kernel)⟩
def u1292 : PLift (G 159521 159589) := ⟨b [945953,683827,683829,1470273,683851,946001,683859] (by decide +kernel)⟩
def u1293 : PLift (G 159589 159673) := ⟨b [683877,946049,1470343,946061,1732495,683955,1994679] (by decide +kernel)⟩
def u1294 : PLift (G 159673 159739) := ⟨b [1470393,683971,1470417,683989,683995,4616169,946169] (by decide +kernel)⟩
def u1295 : PLift (G 159739 159793) := ⟨b [5926907,684051,7761945,684061,684067,684075,1994799] (by decide +kernel)⟩
def u1296 : PLift (G 159793 159869) := ⟨b [1470513,946231,3043395,946265,1994847,5927021,946289] (by decide +kernel)⟩
def u1297 : PLift (G 159869 159979) := ⟨b [684157,1732735,684187,3043495,946363,2781377,946409] (by decide +kernel)⟩
def u1298 : PLift (G 159979 160073) := ⟨b [684267,946433,1995017,684307,3043615,1995041,946481] (by decide +kernel)⟩
def u1299 : PLift (G 160073 160141) := ⟨b [1470793,4616527,7500113,946519,1995099,1470813,684405] (by decide +kernel)⟩
def u1300 : PLift (G 160141 160217) := ⟨b [684429,946591,684451,946601,946615,1995209,946639] (by decide +kernel)⟩
def u1301 : PLift (G 160217 160343) := ⟨b [946649,3043815,3830259,684541,1733173,946745,3043903] (by decide +kernel)⟩
def u1302 : PLift (G 160343 160409) := ⟨b [1471063,684645,1471087,684661,684675,684685,684691] (by decide +kernel)⟩
def u1303 : PLift (G 160409 160507) := ⟨b [946841,1733287,3044025,684741,946913,946915,684787] (by decide +kernel)⟩
def u1304 : PLift (G 160507 160619) := ⟨b [684795,684829,946985,684867,1471303,1995599,684891] (by decide +kernel)⟩
def u1305 : PLift (G 160619 160663) := ⟨b [684907,1995629,684915,684925,947071,947081,684939] (by decide +kernel)⟩
def u1306 : PLift (G 160663 160723) := ⟨b [1471383,684957,3830697,1733551,947129,684997,3044295] (by decide +kernel)⟩
def u1307 : PLift (G 160723 160807) := ⟨b [685011,685027,3568623,1471473,685045,685069,1733653] (by decide +kernel)⟩
def u1308 : PLift (G 160807 160879) := ⟨b [947239,685101,947249,685117,947273,1733725,685165] (by decide +kernel)⟩
def u1309 : PLift (G 160879 160981) := ⟨b [947311,685171,1471623,685195,685221,1471687,3044553] (by decide +kernel)⟩
def u1310 : PLift (G 160981 161053) := ⟨b [685269,685285,947441,1996025,947465,1996047,1471767] (by decide +kernel)⟩
def u1311 : PLift (G 161053 161141) := ⟨b [1733917,2782499,3044655,1471807,947525,685411,1471857] (by decide +kernel)⟩
def u1312 : PLift (G 161141 161237) := ⟨b [947573,685437,3044743,947599,947633,685509,1471953] (by decide +kernel)⟩
def u1313 : PLift (G 161237 161333) := ⟨b [685525,1471983,685555,6190593,1472023,685597,947755] (by decide +kernel)⟩
def u1314 : PLift (G 161333 161411) := ⟨b [685621,685627,685629,685651,1472097,685675,1734271] (by decide +kernel)⟩
def u1315 : PLift (G 161411 161521) := ⟨b [685699,685741,685747,1734325,1996479,947935,685795] (by decide +kernel)⟩
def u1316 : PLift (G 161521 161573) := ⟨b [1996529,947959,685819,1472263,947993,685851,3569441] (by decide +kernel)⟩
def u1317 : PLift (G 161573 161659) := ⟨b [685861,3045175,1734463,685899,685915,1996647,4618089] (by decide +kernel)⟩
def u1318 : PLift (G 161659 161753) := ⟨b [685947,948115,686005,948161,686019,686029,1472463] (by decide +kernel)⟩
def u1319 : PLift (G 161753 161831) := ⟨b [948185,3045345,1734635,1472493,686067,1472503,1472527] (by decide +kernel)⟩
def u1320 : PLift (G 161831 161921) := ⟨b [14055463,948271,1734733,948305,1996887,5666905,948343] (by decide +kernel)⟩
def u1321 : PLift (G 161921 161983) := ⟨b [948353,686211,686235,686245,948401,2783411,1472697] (by decide +kernel)⟩
def u1322 : PLift (G 161983 162079) := ⟨b [948415,3569871,948439,686299,948449,686341,686347] (by decide +kernel)⟩
def u1323 : PLift (G 162079 162229) := ⟨b [948511,686379,686397,3045703,1472863,948641,948653] (by decide +kernel)⟩
def u1324 : PLift (G 162229 162289) := ⟨b [1735093,686539,948689,1472983,686557,686565,1473007] (by decide +kernel)⟩
def u1325 : PLift (G 162289 162419) := ⟨b [3045873,948725,948775,1997367,686677,1735255,686701] (by decide +kernel)⟩
def u1326 : PLift (G 162419 162517) := ⟨b [686707,948871,2783891,2783897,948905,1473213,686787] (by decide +kernel)⟩
def u1327 : PLift (G 162517 162577) := ⟨b [1473237,686811,1473247,1997537,2783993,686845,686851] (by decide +kernel)⟩
def u1328 : PLift (G 162577 162649) := ⟨b [1473297,949025,1997609,686899,1473343,686917,949073] (by decide +kernel)⟩
def u1329 : PLift (G 162649 162713) := ⟨b [6978393,3046255,686965,686971,1997699,1735567,686997] (by decide +kernel)⟩
def u1330 : PLift (G 162713 162787) := ⟨b [949145,1473447,687019,687027,687037,949183,1735643] (by decide +kernel)⟩
def u1331 : PLift (G 162787 162853) := ⟨b [949219,3570663,3046405,949255,687117,5143575,949279] (by decide +kernel)⟩
def u1332 : PLift (G 162853 162937) := ⟨b [687141,2784299,1735745,1997897,2784341,687195,687205] (by decide +kernel)⟩
def u1333 : PLift (G 162937 163019) := ⟨b [1997945,687235,687259,687261,687277,687285,949435] (by decide +kernel)⟩
def u1334 : PLift (G 163019 163127) := ⟨b [687307,1735885,687315,949493,949495,687397,687405] (by decide +kernel)⟩
def u1335 : PLift (G 163127 163193) := ⟨b [1473847,3046713,687435,1998159,949601,687459,687469] (by decide +kernel)⟩
def u1336 : PLift (G 163193 163307) := ⟨b [949625,1998207,1736075,1473943,949675,3571121,687547] (by decide +kernel)⟩
def u1337 : PLift (G 163307 163367) := ⟨b [687595,687597,6979065,949759,949769,1736215,687651] (by decide +kernel)⟩
def u1338 : PLift (G 163367 163469) := ⟨b [1474087,1474113,687691,949841,949843,3571289,949865] (by decide +kernel)⟩
def u1339 : PLift (G 163469 163561) := ⟨b [687757,1736341,949913,3047067,1474207,687805,1736407] (by decide +kernel)⟩
def u1340 : PLift (G 163561 163633) := ⟨b [1998569,4620015,687861,1736465,687901,687909,687915] (by decide +kernel)⟩
def u1341 : PLift (G 163633 163729) := ⟨b [1474353,687925,687931,687949,950105,4620127,950129] (by decide +kernel)⟩
def u1342 : PLift (G 163729 163811) := ⟨b [1998737,688021,3047325,1474473,2785211,688069,688077] (by decide +kernel)⟩
def u1343 : PLift (G 163811 163871) := ⟨b [1736675,688107,950273,1474567,688141,688147,1736725] (by decide +kernel)⟩
def u1344 : PLift (G 163871 163981) := ⟨b [1998879,688171,950333,2785349,950359,688261,688267] (by decide +kernel)⟩
def u1345 : PLift (G 163981 164039) := ⟨b [1736845,688275,1998999,3571865,1474717,1999019,950455] (by decide +kernel)⟩
def u1346 : PLift (G 164039 164117) := ⟨b [1999047,688339,950489,950503,3047673,688381,1474833] (by decide +kernel)⟩
def u1347 : PLift (G 164117 164209) := ⟨b [688405,688435,688437,688461,1474903,950623,950633] (by decide +kernel)⟩
def u1348 : PLift (G 164209 164279) := ⟨b [5669233,1999239,1474953,950671,950681,950683,688555] (by decide +kernel)⟩
def u1349 : PLift (G 164279 164363) := ⟨b [3047863,688579,688587,688597,950753,4882933,688645] (by decide +kernel)⟩
def u1350 : PLift (G 164363 164431) := ⟨b [688651,1999379,1475097,688675,688701,3572291,1999437] (by decide +kernel)⟩
def u1351 : PLift (G 164431 164513) := ⟨b [1737295,688731,1475167,1999457,3572343,688765,950935] (by decide +kernel)⟩
def u1352 : PLift (G 164513 164621) := ⟨b [950945,688819,3834585,2786021,688875,1999607,1475337] (by decide +kernel)⟩
def u1353 : PLift (G 164621 164701) := ⟨b [688909,951055,688915,688941,1475383,688965,951115] (by decide +kernel)⟩
def u1354 : PLift (G 164701 164809) := ⟨b [2786141,951139,951161,951175,1737631,689059,689077] (by decide +kernel)⟩
def u1355 : PLift (G 164809 164911) := ⟨b [3048393,689109,1999839,689125,1737703,1999889,3834909] (by decide +kernel)⟩
def u1356 : PLift (G 164911 165041) := ⟨b [951343,1475673,689251,689275,2000007,3572873,689325] (by decide +kernel)⟩
def u1357 : PLift (G 165041 165103) := ⟨b [951473,1475767,2000057,689347,4097239,689371,951521] (by decide +kernel)⟩
def u1358 : PLift (G 165103 165229) := ⟨b [1475823,689421,951593,689461,689469,689491,951643] (by decide +kernel)⟩
def u1359 : PLift (G 165229 165317) := ⟨b [2786669,951665,951679,1476007,689581,5146047,1476033] (by decide +kernel)⟩
def u1360 : PLift (G 165317 165391) := ⟨b [689605,3048915,951775,689637,951799,689667,1476103] (by decide +kernel)⟩
def u1361 : PLift (G 165391 165469) := ⟨b [951823,689685,689725,689731,951881,1476177,951895] (by decide +kernel)⟩
def u1362 : PLift (G 165469 165551) := ⟨b [1738333,3573351,951943,951955,1476247,689821,1738405] (by decide +kernel)⟩
def u1363 : PLift (G 165551 165611) := ⟨b [2000559,1476273,951991,952001,689875,689877,5932769] (by decide +kernel)⟩
def u1364 : PLift (G 165611 165707) := ⟨b [689899,952049,689941,689955,1476393,689989,1738567] (by decide +kernel)⟩
def u1365 : PLift (G 165707 165799) := ⟨b [689995,689997,952145,2000727,3835737,690037,690067] (by decide +kernel)⟩
def u1366 : PLift (G 165799 165883) := ⟨b [2000807,2000819,4097977,690117,952265,952289,690165] (by decide +kernel)⟩
def u1367 : PLift (G 165883 165983) := ⟨b [690171,1476607,1738765,952363,2000949,690235,3835977] (by decide +kernel)⟩
def u1368 : PLift (G 165983 166081) := ⟨b [1476703,690301,690309,690315,10389647,690331,952495] (by decide +kernel)⟩
def u1369 : PLift (G 166081 166189) := ⟨b [5146817,690387,952579,3574023,690445,952601,1476903] (by decide +kernel)⟩
def u1370 : PLift (G 166189 166289) := ⟨b [690477,952639,690507,690525,1476967,690547,1476993] (by decide +kernel)⟩
def u1371 : PLift (G 166289 166357) := ⟨b [952721,1477017,690589,2001311,6195631,690637,1739215] (by decide +kernel)⟩
def u1372 : PLift (G 166357 166429) := ⟨b [1477077,952795,1477113,1739263,690691,952841,1477137] (by decide +kernel)⟩
def u1373 : PLift (G 166429 166571) := ⟨b [3050013,952889,952903,1477207,952973,3836577,1739431] (by decide +kernel)⟩
def u1374 : PLift (G 166571 166627) := ⟨b [690859,690885,1739465,690891,6195921,690901,690907] (by decide +kernel)⟩
def u1375 : PLift (G 166627 166693) := ⟨b [690915,4623079,690931,2788097,690955,2788109,2001687] (by decide +kernel)⟩
def u1376 : PLift (G 166693 166799) := ⟨b [1477413,1477423,691011,691027,691029,691069,1477503] (by decide +kernel)⟩
def u1377 : PLift (G 166799 166853) := ⟨b [4623247,953239,1477543,953273,691131,1477567,4623297] (by decide +kernel)⟩
def u1378 : PLift (G 166853 166949) := ⟨b [691141,691149,691155,11439063,691197,2001927,691219] (by decide +kernel)⟩
def u1379 : PLift (G 166949 167021) := ⟨b [691237,1477687,691261,691267,953419,953441,1477737] (by decide +kernel)⟩
def u1380 : PLift (G 167021 167077) := ⟨b [691309,1477743,953465,3050623,953479,691339,953503] (by decide +kernel)⟩
def u1381 : PLift (G 167077 167119) := ⟨b [1477797,953513,1477807,691387,953539,1477833,691405] (by decide +kernel)⟩
def u1382 : PLift (G 167119 167213) := ⟨b [953551,691437,3050743,1477893,953609,953623,691485] (by decide +kernel)⟩
def u1383 : PLift (G 167213 167311) := ⟨b [691501,691509,953681,691549,691555,1740133,691597] (by decide +kernel)⟩
def u1384 : PLift (G 167311 167407) := ⟨b [3050895,691605,5148065,691627,2002349,953813,953825] (by decide +kernel)⟩
def u1385 : PLift (G 167407 167449) := ⟨b [1478127,691701,1478143,691717,691725,953873,691731] (by decide +kernel)⟩
def u1386 : PLift (G 167449 167593) := ⟨b [3051033,5148207,1478203,691779,3051105,953969,1478263] (by decide +kernel)⟩
def u1387 : PLift (G 167593 167641) := ⟨b [2789033,691885,691899,954053,2789063,691915,954065] (by decide +kernel)⟩
def u1388 : PLift (G 167641 167759) := ⟨b [2002649,1478383,2002685,691971,3051295,954161,692035] (by decide +kernel)⟩
def u1389 : PLift (G 167759 167863) := ⟨b [2002767,692059,1478497,954211,954233,2002817,954293] (by decide +kernel)⟩
def u1390 : PLift (G 167863 167917) := ⟨b [954295,954305,6197191,954319,692179,954331,1740775] (by decide +kernel)⟩
def u1391 : PLift (G 167917 168037) := ⟨b [692205,1478673,954403,692275,692301,1478743,692317] (by decide +kernel)⟩
def u1392 : PLift (G 168037 168127) := ⟨b [4100197,692331,954499,2003079,692371,954521,692397] (by decide +kernel)⟩
def u1393 : PLift (G 168127 168247) := ⟨b [1740991,1478863,954583,1478913,692485,4100371,692515] (by decide +kernel)⟩
def u1394 : PLift (G 168247 168323) := ⟨b [954679,3838269,1478983,692557,692565,1741145,692581] (by decide +kernel)⟩
def u1395 : PLift (G 168323 168449) := ⟨b [1479043,692619,692635,954785,1741255,2003417,1479153] (by decide +kernel)⟩
def u1396 : PLift (G 168449 168523) := ⟨b [954881,692739,1479177,954895,2003489,692779,3052083] (by decide +kernel)⟩
def u1397 : PLift (G 168523 168617) := ⟨b [954955,1479247,954965,692829,954991,2003607,3838617] (by decide +kernel)⟩
def u1398 : PLift (G 168617 168713) := ⟨b [955049,692917,2003639,692931,1479393,692965,1479417] (by decide +kernel)⟩
def u1399 : PLift (G 168713 168781) := ⟨b [955145,3052303,693019,955169,1479463,955193,3052353] (by decide +kernel)⟩
def u1400 : PLift (G 168781 168899) := ⟨b [3052365,693091,1741715,1479583,693157,1479607,693181] (by decide +kernel)⟩
def u1401 : PLift (G 168899 169003) := ⟨b [693187,693189,3052497,2790377,1479663,955409,955423] (by decide +kernel)⟩
def u1402 : PLift (G 169003 169069) := ⟨b [693291,1479727,4625457,693307,955481,955495,693355] (by decide +kernel)⟩
def u1403 : PLift (G 169069 169159) := ⟨b [693357,3052663,1741957,955529,955543,5149865,3577023] (by decide +kernel)⟩
def u1404 : PLift (G 169159 169243) := ⟨b [955591,3052761,693469,2004207,955649,693507,955673] (by decide +kernel)⟩
def u1405 : PLift (G 169243 169321) := ⟨b [693531,3577121,693547,693571,693595,955745,3577191] (by decide +kernel)⟩
def u1406 : PLift (G 169321 169399) := ⟨b [2004329,955759,693627,1480063,955793,3052953,1480093] (by decide +kernel)⟩
def u1407 : PLift (G 169399 169493) := ⟨b [955831,955841,693715,1742321,955903,955915,3839505] (by decide +kernel)⟩
def u1408 : PLift (G 169493 169591) := ⟨b [693781,693789,693811,955963,955985,1742431,1480303] (by decide +kernel)⟩
def u1409 : PLift (G 169591 169661) := ⟨b [1742455,1480327,693915,1480353,956071,956081,1480377] (by decide +kernel)⟩
def u1410 : PLift (G 169661 169751) := ⟨b [956093,693955,5936849,693979,693981,2791149,694021] (by decide +kernel)⟩
def u1411 : PLift (G 169751 169823) := ⟨b [4626199,1480473,956201,1480497,1480503,1742653,956249] (by decide +kernel)⟩
def u1412 : PLift (G 169823 169909) := ⟨b [1480543,2004839,1480557,694131,694147,956321,694179] (by decide +kernel)⟩
def u1413 : PLift (G 169909 169957) := ⟨b [694197,956345,2004927,694221,956369,1480663,1742815] (by decide +kernel)⟩
def u1414 : PLift (G 169957 170057) := ⟨b [694245,1480707,8296455,694291,694309,694317,1480767] (by decide +kernel)⟩
def u1415 : PLift (G 170057 170141) := ⟨b [956489,1480783,956513,694387,694389,3577983,694411] (by decide +kernel)⟩
def u1416 : PLift (G 170141 170227) := ⟨b [694429,1480887,694467,694477,1480917,1480927,694501] (by decide +kernel)⟩
def u1417 : PLift (G 170227 170279) := ⟨b [2005235,4626679,956671,694531,956681,956695,694555] (by decide +kernel)⟩
def u1418 : PLift (G 170279 170353) := ⟨b [2005287,694581,694587,1481047,1743205,2005355,3053935] (by decide +kernel)⟩
def u1419 : PLift (G 170353 170413) := ⟨b [1481073,694651,956801,3053955,956815,694677,956825] (by decide +kernel)⟩
def u1420 : PLift (G 170413 170509) := ⟨b [694701,956873,1481167,1481193,694771,1481217,1481223] (by decide +kernel)⟩
def u1421 : PLift (G 170509 170609) := ⟨b [2005517,956969,956971,956983,694845,1743443,694891] (by decide +kernel)⟩
def u1422 : PLift (G 170609 170701) := ⟨b [957041,694915,957065,4627089,1743511,694957,5937857] (by decide +kernel)⟩
def u1423 : PLift (G 170701 170767) := ⟨b [1743565,957139,2005719,695029,695037,2005767,3840777] (by decide +kernel)⟩
def u1424 : PLift (G 170767 170837) := ⟨b [957199,695061,957209,957233,3578681,695101,695115] (by decide +kernel)⟩
def u1425 : PLift (G 170837 170899) := ⟨b [695125,695131,695139,4103017,957305,3054465,1481607] (by decide +kernel)⟩
def u1426 : PLift (G 170899 171023) := ⟨b [957331,957353,2005935,2792393,695245,695259,957439] (by decide +kernel)⟩
def u1427 : PLift (G 171023 171079) := ⟨b [1481743,695317,695331,1481767,3054633,695341,695365] (by decide +kernel)⟩
def u1428 : PLift (G 171079 171169) := ⟨b [1743943,695379,957535,695419,1744025,695451,1481887] (by decide +kernel)⟩
def u1429 : PLift (G 171169 171271) := ⟨b [2006177,695467,695491,957665,695539,1744117,1481983] (by decide +kernel)⟩
def u1430 : PLift (G 171271 171401) := ⟨b [957703,1482013,695587,695605,957761,695629,1482103] (by decide +kernel)⟩
def u1431 : PLift (G 171401 171473) := ⟨b [957833,3317131,695715,957871,957881,695755,695757] (by decide +kernel)⟩
def u1432 : PLift (G 171473 171553) := ⟨b [957905,3055065,695779,695805,3055113,695827,2792981] (by decide +kernel)⟩
def u1433 : PLift (G 171553 171641) := ⟨b [1482273,1744423,2793011,1482303,958049,695917,695925] (by decide +kernel)⟩
def u1434 : PLift (G 171641 171707) := ⟨b [1744505,695941,695947,3055255,2793113,4103839,4103857] (by decide +kernel)⟩
def u1435 : PLift (G 171707 171793) := ⟨b [695995,958145,2006727,696021,2006765,1744625,696051] (by decide +kernel)⟩
def u1436 : PLift (G 171793 171863) := ⟨b [1482513,958231,696091,4103971,2006831,696115,696139] (by decide +kernel)⟩
def u1437 : PLift (G 171863 171929) := ⟨b [1482583,696157,1744741,958313,9871217,696205,696211] (by decide +kernel)⟩
def u1438 : PLift (G 171929 172031) := ⟨b [958361,1482657,696235,958433,2007017,696309,696315] (by decide +kernel)⟩
def u1439 : PLift (G 172031 172147) := ⟨b [5152767,958481,696357,3579951,696381,958529,1482847] (by decide +kernel)⟩
def u1440 : PLift (G 172147 172213) := ⟨b [696435,1482873,696445,958601,696459,696469,3055783] (by decide +kernel)⟩
def u1441 : PLift (G 172213 172283) := ⟨b [1745077,958649,696507,1482943,696531,696547,958711] (by decide +kernel)⟩
def u1442 : PLift (G 172283 172351) := ⟨b [1483003,1483017,696595,958745,3580193,696619,1483063] (by decide +kernel)⟩
def u1443 : PLift (G 172351 172427) := ⟨b [958783,696645,696661,1745263,958843,696709,958855] (by decide +kernel)⟩
def u1444 : PLift (G 172427 172519) := ⟨b [696715,958865,2007447,4628889,3580361,696795,696805] (by decide +kernel)⟩
def u1445 : PLift (G 172519 172597) := ⟨b [958951,2007549,958985,6201873,1483293,1483303,696877] (by decide +kernel)⟩
def u1446 : PLift (G 172597 172657) := ⟨b [696885,959035,1483327,696907,1483353,696931,959081] (by decide +kernel)⟩
def u1447 : PLift (G 172657 172721) := ⟨b [4104817,959095,959105,2007689,959119,696997,697005] (by decide +kernel)⟩
def u1448 : PLift (G 172721 172829) := ⟨b [959153,697029,3580623,1745623,697075,2007809,959239] (by decide +kernel)⟩
def u1449 : PLift (G 172829 172883) := ⟨b [697117,3056433,697141,697147,697155,5153607,697165] (by decide +kernel)⟩
def u1450 : PLift (G 172883 172999) := ⟨b [697171,697221,2007977,697261,2794421,1483707,1483713] (by decide +kernel)⟩
def u1451 : PLift (G 172999 173087) := ⟨b [1745863,697309,959455,3056623,697341,697347,959513] (by decide +kernel)⟩
def u1452 : PLift (G 173087 173189) := ⟨b [1483807,697387,1483857,697429,697437,959609,1483903] (by decide +kernel)⟩
def u1453 : PLift (G 173189 173267) := ⟨b [959621,2008199,1483927,6202521,697507,959681,1483983] (by decide +kernel)⟩
def u1454 : PLift (G 173267 173357) := ⟨b [697555,959705,697579,3843309,959729,697597,1484067] (by decide +kernel)⟩
def u1455 : PLift (G 173357 173497) := ⟨b [697645,959791,697717,3581303,2008481,697771,2794931] (by decide +kernel)⟩
def u1456 : PLift (G 173497 173573) := ⟨b [1484217,697789,697819,2794979,1484263,697837,959993] (by decide +kernel)⟩
def u1457 : PLift (G 173573 173669) := ⟨b [697861,1746463,1484337,1746493,960079,697939,697947] (by decide +kernel)⟩
def u1458 : PLift (G 173669 173729) := ⟨b [697957,960103,697971,1484407,697987,697995,1484433] (by decide +kernel)⟩
def u1459 : PLift (G 173729 173807) := ⟨b [960161,960173,960175,1484493,960209,2008787,2008791] (by decide +kernel)⟩
def u1460 : PLift (G 173807 173891) := ⟨b [1484527,698107,960259,1746703,698139,698149,698155] (by decide +kernel)⟩
def u1461 : PLift (G 173891 173977) := ⟨b [698179,960329,698197,698205,698211,960365,960401] (by decide +kernel)⟩
def u1462 : PLift (G 173977 174049) := ⟨b [2795417,698269,960425,960439,960449,698307,1484767] (by decide +kernel)⟩
def u1463 : PLift (G 174049 174101) := ⟨b [3057633,698349,698355,2009079,698365,1746943,960523] (by decide +kernel)⟩
def u1464 : PLift (G 174101 174197) := ⟨b [698389,2009129,960569,1484863,698437,698445,3057753] (by decide +kernel)⟩
def u1465 : PLift (G 174197 174289) := ⟨b [698485,698509,6989985,960689,698547,1484983,960713] (by decide +kernel)⟩
def u1466 : PLift (G 174289 174367) := ⟨b [3582161,698587,2009319,960761,698619,1485057,698635] (by decide +kernel)⟩
def u1467 : PLift (G 174367 174467) := ⟨b [1747231,698677,1485127,960845,3058015,698731,1485177] (by decide +kernel)⟩
def u1468 : PLift (G 174467 174569) := ⟨b [698755,2795909,2009489,960919,1747355,1485247,698821] (by decide +kernel)⟩
def u1469 : PLift (G 174569 174637) := ⟨b [961001,698859,961015,6203911,698901,961049,1747495] (by decide +kernel)⟩
def u1470 : PLift (G 174637 174721) := ⟨b [3582509,2009657,698941,698947,2796113,1747543,961135] (by decide +kernel)⟩
def u1471 : PLift (G 174721 174799) := ⟨b [3058305,961169,961181,961193,4631211,1485487,699061] (by decide +kernel)⟩
def u1472 : PLift (G 174799 174901) := ⟨b [1747663,961253,699117,699139,961291,1485597,699181] (by decide +kernel)⟩
def u1473 : PLift (G 174901 174989) := ⟨b [1747765,961339,699205,961361,699219,961375,2009967] (by decide +kernel)⟩
def u1474 : PLift (G 174989 175069) := ⟨b [699277,3058575,699291,699301,961471,699349,699355] (by decide +kernel)⟩
def u1475 : PLift (G 175069 175229) := ⟨b [699357,2010087,8301545,1485823,2010137,699429,2010219] (by decide +kernel)⟩
def u1476 : PLift (G 175229 175327) := ⟨b [699517,2796701,699555,699565,699579,1486023,699597] (by decide +kernel)⟩
def u1477 : PLift (G 175327 175411) := ⟨b [1486047,699621,699637,961793,3583263,4107553,699691] (by decide +kernel)⟩
def u1478 : PLift (G 175411 175499) := ⟨b [699699,961865,961879,1486173,1486183,1748345,699781] (by decide +kernel)⟩
def u1479 : PLift (G 175499 175631) := ⟨b [699787,961951,699811,961975,699861,962033,3059205] (by decide +kernel)⟩
def u1480 : PLift (G 175631 175699) := ⟨b [2010639,1486353,962081,962095,1486393,1748551,699979] (by decide +kernel)⟩
def u1481 : PLift (G 175699 175781) := ⟨b [962131,699997,700011,1486447,1486473,962189,1748623] (by decide +kernel)⟩
def u1482 : PLift (G 175781 175859) := ⟨b [700069,962215,700099,700117,700125,700131,700141] (by decide +kernel)⟩
def u1483 : PLift (G 175859 175939) := ⟨b [700147,4108033,962323,2797337,700197,2010927,962369] (by decide +kernel)⟩
def u1484 : PLift (G 175939 176017) := ⟨b [700227,700237,962393,700251,700267,2010999,1486713] (by decide +kernel)⟩
def u1485 : PLift (G 176017 176063) := ⟨b [1486737,700309,2797463,3846057,962479,700339,700341] (by decide +kernel)⟩
def u1486 : PLift (G 176063 176159) := ⟨b [1486783,962513,1486807,4632537,700411,962561,962585] (by decide +kernel)⟩
def u1487 : PLift (G 176159 176221) := ⟨b [2011167,2011169,700467,962623,1749065,1486927,700501] (by decide +kernel)⟩
def u1488 : PLift (G 176221 176317) := ⟨b [700509,700515,700525,700531,700549,700587,4108463] (by decide +kernel)⟩
def u1489 : PLift (G 176317 176357) := ⟨b [700605,962753,1487047,3846345,700621,700635,1487073] (by decide +kernel)⟩
def u1490 : PLift (G 176357 176419) := ⟨b [700645,962801,962815,700677,6205713,1487133,962849] (by decide +kernel)⟩
def u1491 : PLift (G 176419 176503) := ⟨b [700707,962863,700747,700749,962899,962921,1487217] (by decide +kernel)⟩
def u1492 : PLift (G 176503 176551) := ⟨b [1487223,700795,2797949,3584393,1749395,962969,700837] (by decide +kernel)⟩
def u1493 : PLift (G 176551 176611) := ⟨b [962983,700845,700861,4633039,700885,963031,963041] (by decide +kernel)⟩
def u1494 : PLift (G 176611 176713) := ⟨b [2011619,1749493,3846657,700939,1487397,700987,3584583] (by decide +kernel)⟩
def u1495 : PLift (G 176713 176791) := ⟨b [2798153,701029,701035,963185,963209,701067,701077] (by decide +kernel)⟩
def u1496 : PLift (G 176791 176887) := ⟨b [1749655,701085,2011815,2011817,701107,963281,1487577] (by decide +kernel)⟩
def u1497 : PLift (G 176887 176951) := ⟨b [963319,963331,1487623,1749785,701211,1487647,701221] (by decide +kernel)⟩
def u1498 : PLift (G 176951 177019) := ⟨b [3060535,2011985,963415,701277,963439,701299,701301] (by decide +kernel)⟩
def u1499 : PLift (G 177019 177131) := ⟨b [701307,701331,701379,701389,701397,1487833,1487847] (by decide +kernel)⟩
def u1500 : PLift (G 177131 177239) := ⟨b [701419,1487887,701461,1750073,2798651,1487937,963655] (by decide +kernel)⟩
def u1501 : PLift (G 177239 177337) := ⟨b [4633687,963689,701557,701571,701589,963751,701611] (by decide +kernel)⟩
def u1502 : PLift (G 177337 177431) := ⟨b [1488057,701635,701667,1488103,4633857,2012429,701715] (by decide +kernel)⟩
def u1503 : PLift (G 177431 177511) := ⟨b [2012439,1488153,701755,963905,3061065,963919,3061077] (by decide +kernel)⟩
def u1504 : PLift (G 177511 177647) := ⟨b [963943,701821,701827,2012561,701877,3061185,1488343] (by decide +kernel)⟩
def u1505 : PLift (G 177647 177763) := ⟨b [1488367,701965,1750543,701979,964171,1488463,1750625] (by decide +kernel)⟩
def u1506 : PLift (G 177763 177841) := ⟨b [702051,702075,3061375,702085,2799251,1488543,2012847] (by decide +kernel)⟩
def u1507 : PLift (G 177841 177917) := ⟨b [2012849,964315,1488607,2012897,964325,702195,3061497] (by decide +kernel)⟩
def u1508 : PLift (G 177917 178001) := ⟨b [702205,964361,964375,2799389,964385,3061551,964411] (by decide +kernel)⟩
def u1509 : PLift (G 178001 178093) := ⟨b [1750865,702309,702325,964471,702355,702357,1750955] (by decide +kernel)⟩
def u1510 : PLift (G 178093 178183) := ⟨b [702381,1488823,1488837,1488847,702429,2013159,964601] (by decide +kernel)⟩
def u1511 : PLift (G 178183 178259) := ⟨b [1488903,702475,964639,1488943,964663,1488967,3586121] (by decide +kernel)⟩
def u1512 : PLift (G 178259 178349) := ⟨b [702547,1751125,964721,702589,702595,1489047,1489053] (by decide +kernel)⟩
def u1513 : PLift (G 178349 178439) := ⟨b [702637,1751215,964793,1489113,702685,702691,2799857] (by decide +kernel)⟩
def u1514 : PLift (G 178439 178501) := ⟨b [2013447,3062025,964879,702757,964913,2013495,3848505] (by decide +kernel)⟩
def u1515 : PLift (G 178501 178571) := ⟨b [1751365,2013521,2799971,2799977,5159295,2013569,1751431] (by decide +kernel)⟩
def u1516 : PLift (G 178571 178627) := ⟨b [1751435,702885,965033,702891,3062193,965045,2800061] (by decide +kernel)⟩
def u1517 : PLift (G 178627 178753) := ⟨b [965059,965071,702931,2013689,702979,702981,1489417] (by decide +kernel)⟩
def u1518 : PLift (G 178753 178817) := ⟨b [1489473,703045,703069,965225,3062383,1489527,703101] (by decide +kernel)⟩
def u1519 : PLift (G 178817 178889) := ⟨b [965249,703107,1751695,703141,703147,2800313,703165] (by decide +kernel)⟩
def u1520 : PLift (G 178889 178933) := ⟨b [965321,2013905,965335,703195,2013917,3062505,703219] (by decide +kernel)⟩
def u1521 : PLift (G 178933 179033) := ⟨b [1489653,703227,3324679,703261,1489707,703309,703317] (by decide +kernel)⟩
def u1522 : PLift (G 179033 179107) := ⟨b [965465,3586913,1751915,965489,1489803,4635537,703387] (by decide +kernel)⟩
def u1523 : PLift (G 179107 179203) := ⟨b [703395,2014119,965551,1752007,2014169,1752031,703461] (by decide +kernel)⟩
def u1524 : PLift (G 179203 179281) := ⟨b [703491,4635657,703501,1489953,703531,703549,703557] (by decide +kernel)⟩
def u1525 : PLift (G 179281 179369) := ⟨b [6208593,965719,3587189,965753,1490047,2014359,703645] (by decide +kernel)⟩
def u1526 : PLift (G 179369 179437) := ⟨b [965801,703669,965815,965825,965839,2800851,703717] (by decide +kernel)⟩
def u1527 : PLift (G 179437 179497) := ⟨b [1752301,965873,703741,703749,3587343,965911,703771] (by decide +kernel)⟩
def u1528 : PLift (G 179497 179579) := ⟨b [2014505,2014527,965959,703821,703837,703851,703861] (by decide +kernel)⟩
def u1529 : PLift (G 179579 179651) := ⟨b [703867,3063165,3063175,2801033,703891,1490343,966065] (by decide +kernel)⟩
def u1530 : PLift (G 179651 179717) := ⟨b [703939,966089,703947,3325399,1490407,2014697,703981] (by decide +kernel)⟩
def u1531 : PLift (G 179717 179807) := ⟨b [704005,1752583,1490457,966175,704037,704067,966233] (by decide +kernel)⟩
def u1532 : PLift (G 179807 179897) := ⟨b [1490527,704101,704107,704109,704115,1490553,966281] (by decide +kernel)⟩
def u1533 : PLift (G 179897 179947) := ⟨b [966329,704187,1490623,704197,704205,704211,2014947] (by decide +kernel)⟩
def u1534 : PLift (G 179947 179999) := ⟨b [1490667,2014959,1490673,704245,966401,704269,704277] (by decide +kernel)⟩
def u1535 : PLift (G 179999 180073) := ⟨b [2015007,2015009,3063591,1490743,704331,704341,4636519] (by decide +kernel)⟩
def u1536 : PLift (G 180073 180211) := ⟨b [2015081,966509,2801537,966569,966593,704467,1753045] (by decide +kernel)⟩
def u1537 : PLift (G 180211 180263) := ⟨b [704499,704509,966665,3063823,2015249,966679,704547] (by decide +kernel)⟩
def u1538 : PLift (G 180263 180331) := ⟨b [1490983,966713,1491007,3063873,704595,5161047,704605] (by decide +kernel)⟩
def u1539 : PLift (G 180331 180413) := ⟨b [704619,1491057,704635,5685385,2015379,704667,2015399] (by decide +kernel)⟩
def u1540 : PLift (G 180413 180503) := ⟨b [966845,704707,704725,966895,966905,704779,966929] (by decide +kernel)⟩
def u1541 : PLift (G 180503 180569) := ⟨b [1491223,2015519,966965,704827,2801981,704835,704851] (by decide +kernel)⟩
def u1542 : PLift (G 180569 180701) := ⟨b [967001,967049,1491343,704917,1491367,704955,967111] (by decide +kernel)⟩
def u1543 : PLift (G 180701 180797) := ⟨b [704989,705019,705037,967183,705061,1753643,2802233] (by decide +kernel)⟩
def u1544 : PLift (G 180797 180949) := ⟨b [967229,5685823,967243,1753711,1753735,705171,3326635] (by decide +kernel)⟩
def u1545 : PLift (G 180949 181061) := ⟨b [705237,2015967,967433,705291,1753883,3851047,967471] (by decide +kernel)⟩
def u1546 : PLift (G 181061 181183) := ⟨b [705349,1491783,3064665,967519,967555,1754005,705445] (by decide +kernel)⟩
def u1547 : PLift (G 181183 181243) := ⟨b [967615,967625,2016207,3589073,705499,705501,705507] (by decide +kernel)⟩
def u1548 : PLift (G 181243 181303) := ⟨b [1491963,705541,2802713,705565,705571,1492017,2802741] (by decide +kernel)⟩
def u1549 : PLift (G 181303 181439) := ⟨b [967735,967793,705675,705685,967831,967841,705709] (by decide +kernel)⟩
def u1550 : PLift (G 181439 181537) := ⟨b [3065023,967889,3065043,705787,705789,1492233,705811] (by decide +kernel)⟩
def u1551 : PLift (G 181537 181639) := ⟨b [1492257,1754413,1754417,968035,1492327,3065193,705907] (by decide +kernel)⟩
def u1552 : PLift (G 181639 181729) := ⟨b [968071,705955,1754533,705981,968143,1754581,1754585] (by decide +kernel)⟩
def u1553 : PLift (G 181729 181787) := ⟨b [5162465,706027,3589623,706045,1754623,706051,1492497] (by decide +kernel)⟩
def u1554 : PLift (G 181787 181891) := ⟨b [1492507,706077,706101,1492557,2016879,1492593,968321] (by decide +kernel)⟩
def u1555 : PLift (G 181891 181957) := ⟨b [706179,968335,968345,3065503,1754791,706219,1492663] (by decide +kernel)⟩
def u1556 : PLift (G 181957 182029) := ⟨b [1492677,1492687,706269,706285,968441,968443,706315] (by decide +kernel)⟩
def u1557 : PLift (G 182029 182101) := ⟨b [4638477,3589913,3589919,968489,706347,2017097,706387] (by decide +kernel)⟩
def u1558 : PLift (G 182101 182159) := ⟨b [1754965,706395,3589983,706411,968561,706419,706429] (by decide +kernel)⟩
def u1559 : PLift (G 182159 182239) := ⟨b [5162895,968599,968609,706467,968633,3852225,1492953] (by decide +kernel)⟩
def u1560 : PLift (G 182239 182339) := ⟨b [4114399,706531,706549,3065863,968729,706597,706621] (by decide +kernel)⟩
def u1561 : PLift (G 182339 182431) := ⟨b [706627,706629,2017361,706675,1755253,968849,1493143] (by decide +kernel)⟩
def u1562 : PLift (G 182431 182503) := ⟨b [968863,1493163,706741,706755,2017479,1493193,968921] (by decide +kernel)⟩
def u1563 : PLift (G 182503 182587) := ⟨b [1493223,1755373,2017527,968969,706837,3590433,706867] (by decide +kernel)⟩
def u1564 : PLift (G 182587 182641) := ⟨b [1493307,1493313,969031,706891,1493337,706915,2017647] (by decide +kernel)⟩
def u1565 : PLift (G 182641 182711) := ⟨b [3066225,706941,969089,706947,1755545,2017695,2804141] (by decide +kernel)⟩
def u1566 : PLift (G 182711 182813) := ⟨b [2017719,3590585,707035,1755637,707067,707077,969235] (by decide +kernel)⟩
def u1567 : PLift (G 182813 182893) := ⟨b [707101,1755685,5687863,2017859,1493577,707155,969319] (by decide +kernel)⟩
def u1568 : PLift (G 182893 182957) := ⟨b [707181,2804339,3066505,1493647,2017937,707221,1493673] (by decide +kernel)⟩
def u1569 : PLift (G 182957 183047) := ⟨b [707245,969401,969413,3066583,1493743,3066621,4115201] (by decide +kernel)⟩
def u1570 : PLift (G 183047 183167) := ⟨b [1493767,707347,1493787,969521,969523,4639567,969583] (by decide +kernel)⟩
def u1571 : PLift (G 183167 183289) := ⟨b [1493887,2018199,707491,969679,707547,1493983,707571] (by decide +kernel)⟩
def u1572 : PLift (G 183289 183343) := ⟨b [3066873,707587,2804741,707595,707605,969751,969761] (by decide +kernel)⟩
def u1573 : PLift (G 183343 183397) := ⟨b [1494063,707637,3066945,707661,969809,1494103,707677] (by decide +kernel)⟩
def u1574 : PLift (G 183397 183487) := ⟨b [1494117,707725,969871,707739,2018469,969905,2018487] (by decide +kernel)⟩
def u1575 : PLift (G 183487 183527) := ⟨b [969919,969929,707787,1494223,969941,1756375,707811] (by decide +kernel)⟩
def u1576 : PLift (G 183527 183611) := ⟨b [1494247,970001,707859,1494297,707869,707875,970025] (by decide +kernel)⟩
def u1577 : PLift (G 183611 183709) := ⟨b [707899,1494357,2805101,707971,707979,1494417,707995] (by decide +kernel)⟩
def u1578 : PLift (G 183709 183829) := ⟨b [707997,970145,1756625,708051,708085,970241,5688847] (by decide +kernel)⟩
def u1579 : PLift (G 183829 183943) := ⟨b [1756693,2018879,1494597,970313,708195,708205,970351] (by decide +kernel)⟩
def u1580 : PLift (G 183943 184007) := ⟨b [970375,1756813,5164695,708259,708261,708267,708291] (by decide +kernel)⟩
def u1581 : PLift (G 184007 184081) := ⟨b [1494727,708301,3854047,970471,708331,1494777,970505] (by decide +kernel)⟩
def u1582 : PLift (G 184081 184181) := ⟨b [5951249,970519,1756975,708405,708421,1494873,1494877] (by decide +kernel)⟩
def u1583 : PLift (G 184181 184259) := ⟨b [708469,708475,708477,3592071,708499,3329959,970673] (by decide +kernel)⟩
def u1584 : PLift (G 184259 184333) := ⟨b [708547,5165007,1494993,970711,970723,2019317,3592193] (by decide +kernel)⟩
def u1585 : PLift (G 184333 184447) := ⟨b [1495053,970769,970783,3854385,4116569,2805857,2019449] (by decide +kernel)⟩
def u1586 : PLift (G 184447 184523) := ⟨b [1495167,1495183,708765,1495207,3592361,3592383,708805] (by decide +kernel)⟩
def u1587 : PLift (G 184523 184609) := ⟨b [708811,970985,2019567,970999,708859,1495297,1495327] (by decide +kernel)⟩
def u1588 : PLift (G 184609 184687) := ⟨b [3068193,708915,3592503,2806073,971081,708939,708957] (by decide +kernel)⟩
def u1589 : PLift (G 184687 184753) := ⟨b [971119,1495413,1495423,971143,971153,1495447,709021] (by decide +kernel)⟩
def u1590 : PLift (G 184753 184859) := ⟨b [1495473,2019785,1495543,709117,971263,709125,709131] (by decide +kernel)⟩
def u1591 : PLift (G 184859 184967) := ⟨b [709147,1757743,709189,971335,971345,709237,709245] (by decide +kernel)⟩
def u1592 : PLift (G 184967 185051) := ⟨b [1495687,3592841,2806433,709285,3068583,709309,709315] (by decide +kernel)⟩
def u1593 : PLift (G 185051 185099) := ⟨b [709339,971489,1495783,709357,1757935,1495797,5165825] (by decide +kernel)⟩
def u1594 : PLift (G 185099 185167) := ⟨b [709387,709411,2020139,1495857,1758013,971585,3593033] (by decide +kernel)⟩
def u1595 : PLift (G 185167 185267) := ⟨b [1495887,971609,1495903,709477,709509,2020241,709531] (by decide +kernel)⟩
def u1596 : PLift (G 185267 185359) := ⟨b [709555,1758155,709587,1496023,709597,709611,1496047] (by decide +kernel)⟩
def u1597 : PLift (G 185359 185467) := ⟨b [971791,709651,971801,4117531,3068985,709717,971873] (by decide +kernel)⟩
def u1598 : PLift (G 185467 185533) := ⟨b [2020475,709765,709771,709779,3069103,1496247,709819] (by decide +kernel)⟩
def u1599 : PLift (G 185533 185593) := ⟨b [1496253,709827,1496263,3069135,709845,1496287,2020577] (by decide +kernel)⟩
def u1600 : PLift (G 185593 185683) := ⟨b [1496313,972031,709909,10933545,1758515,1496397,972113] (by decide +kernel)⟩
def u1601 : PLift (G 185683 185747) := ⟨b [3331411,709981,709987,709995,2020719,710011,1496457] (by decide +kernel)⟩
def u1602 : PLift (G 185747 185819) := ⟨b [710035,1758613,972185,972199,710077,710085,710101] (by decide +kernel)⟩
def u1603 : PLift (G 185819 185893) := ⟨b [710107,2807261,2020839,3593705,972281,1758733,972305] (by decide +kernel)⟩
def u1604 : PLift (G 185893 185957) := ⟨b [710181,972329,1496623,1758781,972355,972379,4642399] (by decide +kernel)⟩
def u1605 : PLift (G 185957 186019) := ⟨b [710245,972391,710259,710275,972425,972439,1496733] (by decide +kernel)⟩
def u1606 : PLift (G 186019 186103) := ⟨b [2021027,1496743,1496757,972473,2021057,3593943,1496817] (by decide +kernel)⟩
def u1607 : PLift (G 186103 186163) := ⟨b [972535,710395,972545,3593991,710437,1496877,972593] (by decide +kernel)⟩
def u1608 : PLift (G 186163 186247) := ⟨b [710451,710475,3594063,710499,710515,710517,2021247] (by decide +kernel)⟩
def u1609 : PLift (G 186247 186311) := ⟨b [1496967,710541,972691,3331999,972715,710587,710589] (by decide +kernel)⟩
def u1610 : PLift (G 186311 186419) := ⟨b [3594183,710605,1497063,972809,972811,1759255,710685] (by decide +kernel)⟩
def u1611 : PLift (G 186419 186569) := ⟨b [710707,710725,972883,2021477,3594351,5167217,2021559] (by decide +kernel)⟩
def u1612 : PLift (G 186569 186647) := ⟨b [973001,710869,1759447,710875,5167337,973051,710917] (by decide +kernel)⟩
def u1613 : PLift (G 186647 186707) := ⟨b [1497367,3594521,710941,2021679,973111,973121,710989] (by decide +kernel)⟩
def u1614 : PLift (G 186707 186763) := ⟨b [710995,2021717,973159,1497453,1497463,1497477,1759625] (by decide +kernel)⟩
def u1615 : PLift (G 186763 186871) := ⟨b [973195,711061,2021801,973231,4643289,711147,711157] (by decide +kernel)⟩
def u1616 : PLift (G 186871 187003) := ⟨b [973303,1497597,711171,2021897,711205,711235,3070543] (by decide +kernel)⟩
def u1617 : PLift (G 187003 187073) := ⟨b [973435,6216321,973459,711331,973481,711355,2808509] (by decide +kernel)⟩
def u1618 : PLift (G 187073 187133) := ⟨b [973505,2022089,711379,2022119,711411,1497847,2022137] (by decide +kernel)⟩
def u1619 : PLift (G 187133 187189) := ⟨b [973565,711427,711429,711451,5954339,1497897,973613] (by decide +kernel)⟩
def u1620 : PLift (G 187189 187273) := ⟨b [711477,973625,711499,973649,2022227,1497943,1760101] (by decide +kernel)⟩
def u1621 : PLift (G 187273 187367) := ⟨b [1497993,711565,2808743,973769,973771,711637,1760225] (by decide +kernel)⟩
def u1622 : PLift (G 187367 187423) := ⟨b [1498087,711661,711667,711675,2022401,973841,1498137] (by decide +kernel)⟩
def u1623 : PLift (G 187423 187507) := ⟨b [1498143,973865,3595313,1498183,711757,973903,1498197] (by decide +kernel)⟩
def u1624 : PLift (G 187507 187631) := ⟨b [973939,1498233,973963,711835,2022567,711861,1760461] (by decide +kernel)⟩
def u1625 : PLift (G 187631 187687) := ⟨b [3071215,1498353,711925,974071,711939,711949,711957] (by decide +kernel)⟩
def u1626 : PLift (G 187687 187793) := ⟨b [974119,711987,5692735,3071305,2022759,712051,712075] (by decide +kernel)⟩
def u1627 : PLift (G 187793 187897) := ⟨b [974225,1498543,712131,712149,7003615,712165,712171] (by decide +kernel)⟩
def u1628 : PLift (G 187897 187963) := ⟨b [2022905,712195,1760773,2022929,974359,712219,974383] (by decide +kernel)⟩
def u1629 : PLift (G 187963 188107) := ⟨b [1498683,712261,712275,974443,1498737,712309,712317] (by decide +kernel)⟩
def u1630 : PLift (G 188107 188189) := ⟨b [974539,2023145,974575,712435,3071743,712459,712467] (by decide +kernel)⟩
def u1631 : PLift (G 188189 188299) := ⟨b [2809629,712485,974681,712549,974705,4644729,712579] (by decide +kernel)⟩
def u1632 : PLift (G 188299 188359) := ⟨b [712587,1499023,974743,712605,712611,712621,2023359] (by decide +kernel)⟩
def u1633 : PLift (G 188359 188437) := ⟨b [974791,974801,712677,2023409,974839,974849,974863] (by decide +kernel)⟩
def u1634 : PLift (G 188437 188527) := ⟨b [1499157,712731,712747,1499193,712771,712779,2023527] (by decide +kernel)⟩
def u1635 : PLift (G 188527 188633) := ⟨b [974959,712821,1499283,1761443,712891,1761473,975053] (by decide +kernel)⟩
def u1636 : PLift (G 188633 188707) := ⟨b [975065,712941,712965,975113,1499407,712981,2810141] (by decide +kernel)⟩
def u1637 : PLift (G 188707 188791) := ⟨b [975139,4645159,1761583,975161,975185,975199,713067] (by decide +kernel)⟩
def u1638 : PLift (G 188791 188861) := ⟨b [2023799,1761665,975259,3072415,1499553,713131,1499577] (by decide +kernel)⟩
def u1639 : PLift (G 188861 188939) := ⟨b [3858877,975295,713157,1761755,975343,1499647,713221] (by decide +kernel)⟩
def u1640 : PLift (G 188939 189017) := ⟨b [713227,713229,1499673,713245,975415,3596871,713299] (by decide +kernel)⟩
def u1641 : PLift (G 189017 189139) := ⟨b [975449,713307,1761905,713331,2810501,713355,1499847] (by decide +kernel)⟩
def u1642 : PLift (G 189139 189229) := ⟨b [2810579,713437,975583,4645617,713475,975631,2810663] (by decide +kernel)⟩
def u1643 : PLift (G 189229 189311) := ⟨b [713517,2024247,713539,713541,975689,975703,713595] (by decide +kernel)⟩
def u1644 : PLift (G 189311 189389) := ⟨b [3597183,1500057,713635,713637,975785,3072945,975809] (by decide +kernel)⟩
def u1645 : PLift (G 189389 189439) := ⟨b [713677,1762255,4121561,1500127,1762285,1500153,713725] (by decide +kernel)⟩
def u1646 : PLift (G 189439 189509) := ⟨b [975871,975895,713755,975905,3073063,713779,713781] (by decide +kernel)⟩
def u1647 : PLift (G 189509 189593) := ⟨b [713797,713805,975955,5956697,975979,975991,976015] (by decide +kernel)⟩
def u1648 : PLift (G 189593 189661) := ⟨b [1500313,2024607,713901,976049,2811059,713931,713941] (by decide +kernel)⟩
def u1649 : PLift (G 189661 189743) := ⟨b [713949,3073255,2811131,1500417,713989,976145,714021] (by decide +kernel)⟩
def u1650 : PLift (G 189743 189851) := ⟨b [1500463,1500477,1500487,714085,976231,1500537,976255] (by decide +kernel)⟩
def u1651 : PLift (G 189851 189913) := ⟨b [714139,714141,714147,1762741,976313,1500607,714189] (by decide +kernel)⟩
def u1652 : PLift (G 189913 189983) := ⟨b [1500633,976361,714235,3859965,3597833,976399,976409] (by decide +kernel)⟩
def u1653 : PLift (G 189983 190093) := ⟨b [2811423,714277,1500717,714315,4646479,2025059,1500783] (by decide +kernel)⟩
def u1654 : PLift (G 190093 190207) := ⟨b [714381,976529,3073705,5170865,976579,976591,714469] (by decide +kernel)⟩
def u1655 : PLift (G 190207 190301) := ⟨b [1500927,714531,3598121,714549,2025279,714571,3073881] (by decide +kernel)⟩
def u1656 : PLift (G 190301 190369) := ⟨b [2811741,976745,3860337,2025339,2025347,1763221,1501087] (by decide +kernel)⟩
def u1657 : PLift (G 190369 190523) := ⟨b [4646817,714675,3073975,714691,976841,976903,714795] (by decide +kernel)⟩
def u1658 : PLift (G 190523 190583) := ⟨b [714811,976961,9889865,2811983,1763437,977009,714867] (by decide +kernel)⟩
def u1659 : PLift (G 190583 190657) := ⟨b [1501303,2025599,1501327,714901,1501353,977071,977081] (by decide +kernel)⟩
def u1660 : PLift (G 190657 190753) := ⟨b [1501377,714955,714957,714987,714997,977143,715005] (by decide +kernel)⟩
def u1661 : PLift (G 190753 190807) := ⟨b [2812193,977191,3074347,977201,977215,715075,977225] (by decide +kernel)⟩
def u1662 : PLift (G 190807 190889) := ⟨b [977239,715099,1501543,715117,1501557,715131,2025879] (by decide +kernel)⟩
def u1663 : PLift (G 190889 190997) := ⟨b [977321,2025899,715189,715197,977345,6220233,1763843] (by decide +kernel)⟩
def u1664 : PLift (G 190997 191071) := ⟨b [715285,715309,1501747,977465,2026047,5696071,977489] (by decide +kernel)⟩
def u1665 : PLift (G 191071 191143) := ⟨b [3074655,2026097,715387,1763983,715411,3599009,715429] (by decide +kernel)⟩
def u1666 : PLift (G 191143 191249) := ⟨b [977575,7531193,715461,715477,715515,6220543,715525] (by decide +kernel)⟩
def u1667 : PLift (G 191249 191353) := ⟨b [977681,2812691,5172017,977729,977731,1764203,715629] (by decide +kernel)⟩
def u1668 : PLift (G 191353 191461) := ⟨b [1502073,715701,977873,1502167,2026457,715741,715747] (by decide +kernel)⟩
def u1669 : PLift (G 191461 191519) := ⟨b [715749,715755,1502193,715779,1502217,715795,715797] (by decide +kernel)⟩
def u1670 : PLift (G 191519 191579) := ⟨b [3075103,715819,1502253,977969,977983,977993,977995] (by decide +kernel)⟩
def u1671 : PLift (G 191579 191677) := ⟨b [715867,978031,715909,715915,978089,715957,6220983] (by decide +kernel)⟩
def u1672 : PLift (G 191677 191749) := ⟨b [715965,4648137,715981,715987,715995,716005,716035] (by decide +kernel)⟩
def u1673 : PLift (G 191749 191831) := ⟨b [1764613,1502493,1502503,4123951,978233,978235,716115] (by decide +kernel)⟩
def u1674 : PLift (G 191831 191929) := ⟨b [4648279,1502553,716125,978293,978331,1502623,3337639] (by decide +kernel)⟩
def u1675 : PLift (G 191929 192029) := ⟨b [5172665,2813393,978401,2813417,3075583,978439,1502733] (by decide +kernel)⟩
def u1676 : PLift (G 192029 192103) := ⟨b [716317,716325,978475,1502767,716341,716379,1502817] (by decide +kernel)⟩
def u1677 : PLift (G 192103 192187) := ⟨b [978535,978545,2027129,716421,716437,978593,716461] (by decide +kernel)⟩
def u1678 : PLift (G 192187 192259) := ⟨b [716475,4648639,1502913,716517,978665,3075823,716539] (by decide +kernel)⟩
def u1679 : PLift (G 192259 192341) := ⟨b [716547,2027271,978703,716595,716605,978751,716611] (by decide +kernel)⟩
def u1680 : PLift (G 192341 192407) := ⟨b [978773,1503063,716635,1765237,978809,1503103,978823] (by decide +kernel)⟩
def u1681 : PLift (G 192407 192539) := ⟨b [1503127,2027439,716749,978895,978929,716787,5959697] (by decide +kernel)⟩
def u1682 : PLift (G 192539 192587) := ⟨b [716827,716835,1503273,716845,979003,979013,979015] (by decide +kernel)⟩
def u1683 : PLift (G 192587 192637) := ⟨b [716875,2027609,4911203,716901,979049,716917,979063] (by decide +kernel)⟩
def u1684 : PLift (G 192637 192757) := ⟨b [716925,716955,716965,1503417,979169,1503463,717037] (by decide +kernel)⟩
def u1685 : PLift (G 192757 192833) := ⟨b [717045,1503487,2814221,2027799,979231,717099,1503537] (by decide +kernel)⟩
def u1686 : PLift (G 192833 192889) := ⟨b [979265,1765711,717141,717147,717165,979315,1503607] (by decide +kernel)⟩
def u1687 : PLift (G 192889 192977) := ⟨b [4649337,717205,717211,979363,717237,3076545,717259] (by decide +kernel)⟩
def u1688 : PLift (G 192977 193043) := ⟨b [979409,717267,1765855,717291,2028017,717301,3076615] (by decide +kernel)⟩
def u1689 : PLift (G 193043 193147) := ⟨b [717331,717339,1503777,979505,717381,717421,1766003] (by decide +kernel)⟩
def u1690 : PLift (G 193147 193243) := ⟨b [717435,1503873,717451,717469,979615,1766053,3076785] (by decide +kernel)⟩
def u1691 : PLift (G 193243 193357) := ⟨b [717531,1503967,717549,717571,717589,979759,979769] (by decide +kernel)⟩
def u1692 : PLift (G 193357 193423) := ⟨b [717645,1504087,717661,717667,2028389,717675,3076977] (by decide +kernel)⟩
def u1693 : PLift (G 193423 193493) := ⟨b [979855,979865,5174177,979879,717739,1504183,717757] (by decide +kernel)⟩
def u1694 : PLift (G 193493 193577) := ⟨b [717781,717795,1504233,717829,717837,2028567,717861] (by decide +kernel)⟩
def u1695 : PLift (G 193577 193663) := ⟨b [980009,717885,1766465,717891,1504327,717907,980081] (by decide +kernel)⟩
def u1696 : PLift (G 193663 193757) := ⟨b [1504383,3601551,1504423,718011,1504447,718029,7795927] (by decide +kernel)⟩
def u1697 : PLift (G 193757 193813) := ⟨b [718045,718051,718059,718077,980225,2028807,718099] (by decide +kernel)⟩
def u1698 : PLift (G 193813 193877) := ⟨b [1504533,3077425,1504567,718147,718149,3601743,2815313] (by decide +kernel)⟩
def u1699 : PLift (G 193877 193957) := ⟨b [718165,718171,718179,980369,980371,1504663,980383] (by decide +kernel)⟩
def u1700 : PLift (G 193957 194069) := ⟨b [1504677,718267,1504713,718291,1504737,718315,980489] (by decide +kernel)⟩
def u1701 : PLift (G 194069 194119) := ⟨b [718357,1766935,2029091,1504807,718381,718389,1504833] (by decide +kernel)⟩
def u1702 : PLift (G 194119 194239) := ⟨b [980551,718429,718437,1767031,980611,1504917,718491] (by decide +kernel)⟩
def u1703 : PLift (G 194239 194371) := ⟨b [3602111,980695,718555,718557,718597,980755,1505073] (by decide +kernel)⟩
def u1704 : PLift (G 194371 194483) := ⟨b [718659,1505097,718701,5175167,718731,2029479,980911] (by decide +kernel)⟩
def u1705 : PLift (G 194483 194591) := ⟨b [718771,718795,2029529,980959,1505263,3602441,718869] (by decide +kernel)⟩
def u1706 : PLift (G 194591 194683) := ⟨b [3078175,981041,981079,718941,981091,981103,981113] (by decide +kernel)⟩
def u1707 : PLift (G 194683 194749) := ⟨b [718971,1505407,718995,2816153,719005,1505443,981161] (by decide +kernel)⟩
def u1708 : PLift (G 194749 194839) := ⟨b [719037,981199,719059,2029817,719101,719107,719115] (by decide +kernel)⟩
def u1709 : PLift (G 194839 194911) := ⟨b [981271,719149,981295,1505587,5962037,719179,719187] (by decide +kernel)⟩
def u1710 : PLift (G 194911 195023) := ⟨b [1767775,719205,719221,719251,2816417,719269,719277] (by decide +kernel)⟩
def u1711 : PLift (G 195023 195077) := ⟨b [1505743,719317,719331,1505767,3078633,719341,2030079] (by decide +kernel)⟩
def u1712 : PLift (G 195077 195157) := ⟨b [719365,981521,1505823,4651569,981559,1767995,981569] (by decide +kernel)⟩
def u1713 : PLift (G 195157 195241) := ⟨b [1505877,981593,719451,2030201,719485,719491,719517] (by decide +kernel)⟩
def u1714 : PLift (G 195241 195319) := ⟨b [3078825,719541,3078843,1768135,719565,1768145,2030319] (by decide +kernel)⟩
def u1715 : PLift (G 195319 195401) := ⟨b [981751,981761,719629,981775,981785,3603231,719677] (by decide +kernel)⟩
def u1716 : PLift (G 195401 195479) := ⟨b [981833,1506127,719701,1506147,719731,1506177,719757] (by decide +kernel)⟩
def u1717 : PLift (G 195479 195581) := ⟨b [2030487,1506213,981929,981943,1506247,719827,719829] (by decide +kernel)⟩
def u1718 : PLift (G 195581 195709) := ⟨b [2817021,982025,4652047,719947,719965,982123,3865713] (by decide +kernel)⟩
def u1719 : PLift (G 195709 195761) := ⟨b [1768573,1768595,720021,982169,720027,1506463,982183] (by decide +kernel)⟩
def u1720 : PLift (G 195761 195869) := ⟨b [982193,720069,2030795,2030799,982241,1506537,1506583] (by decide +kernel)⟩
def u1721 : PLift (G 195869 195929) := ⟨b [720157,720171,1506607,720181,720195,1506633,982351] (by decide +kernel)⟩
def u1722 : PLift (G 195929 195997) := ⟨b [982361,982363,1506687,1768835,720261,982409,982423] (by decide +kernel)⟩
def u1723 : PLift (G 195997 196081) := ⟨b [720285,982435,2817473,982471,1506763,2031059,982505] (by decide +kernel)⟩
def u1724 : PLift (G 196081 196171) := ⟨b [8322545,1506807,982543,720405,720427,982591,982601] (by decide +kernel)⟩
def u1725 : PLift (G 196171 196271) := ⟨b [3866187,3604049,982613,720475,982625,2031209,1506967] (by decide +kernel)⟩
def u1726 : PLift (G 196271 196337) := ⟨b [3079855,720565,982711,982723,1507023,720595,720619] (by decide +kernel)⟩
def u1727 : PLift (G 196337 196477) := ⟨b [982769,720667,982819,720717,3080023,1769317,720747] (by decide +kernel)⟩
def u1728 : PLift (G 196477 196549) := ⟨b [720765,720787,720789,982951,720811,720829,982975] (by decide +kernel)⟩
def u1729 : PLift (G 196549 196657) := ⟨b [720837,3080145,983011,1507303,1507317,720901,720931] (by decide +kernel)⟩
def u1730 : PLift (G 196657 196717) := ⟨b [2031665,720949,983095,5177417,983119,720987,720997] (by decide +kernel)⟩
def u1731 : PLift (G 196717 196817) := ⟨b [721005,1507447,721027,2031759,983201,721059,2031807] (by decide +kernel)⟩
def u1732 : PLift (G 196817 196901) := ⟨b [983249,983263,721125,721141,3080455,1507593,1769743] (by decide +kernel)⟩
def u1733 : PLift (G 196901 197003) := ⟨b [721189,721195,2031927,983359,1769825,2031999,1507713] (by decide +kernel)⟩
def u1734 : PLift (G 197003 197083) := ⟨b [721291,983441,983455,983465,721347,1507783,721365] (by decide +kernel)⟩
def u1735 : PLift (G 197083 197159) := ⟨b [721371,3080673,721389,721405,721411,2032145,721435] (by decide +kernel)⟩
def u1736 : PLift (G 197159 197257) := ⟨b [2032167,4653609,721491,1507927,2032229,1507953,721531] (by decide +kernel)⟩
def u1737 : PLift (G 197257 197299) := ⟨b [1507977,721549,721557,983705,3080863,721581,983729] (by decide +kernel)⟩
def u1738 : PLift (G 197299 197371) := ⟨b [721587,2032319,721627,721629,721635,983791,983801] (by decide +kernel)⟩
def u1739 : PLift (G 197371 197453) := ⟨b [721659,721669,1770247,721677,3343147,1508143,1770305] (by decide +kernel)⟩
def u1740 : PLift (G 197453 197569) := ⟨b [721741,983911,721795,6226833,721827,2032559,1508287] (by decide +kernel)⟩
def u1741 : PLift (G 197569 197647) := ⟨b [3605441,721861,721885,984031,984041,721909,3605513] (by decide +kernel)⟩
def u1742 : PLift (G 197647 197713) := ⟨b [984079,721939,1508397,721971,5178425,721987,3605583] (by decide +kernel)⟩
def u1743 : PLift (G 197713 197803) := ⟨b [1508433,722029,984185,2032767,1508487,722061,984211] (by decide +kernel)⟩
def u1744 : PLift (G 197803 197909) := ⟨b [722091,1508527,2032839,722125,1770751,722179,722181] (by decide +kernel)⟩
def u1745 : PLift (G 197909 197963) := ⟨b [722197,984353,1508647,722221,1508667,722245,984391] (by decide +kernel)⟩
def u1746 : PLift (G 197963 198047) := ⟨b [722251,984401,2819411,1508733,1770881,1770895,722331] (by decide +kernel)⟩
def u1747 : PLift (G 198047 198139) := ⟨b [1508767,3605945,722371,984523,1508817,722397,1508847] (by decide +kernel)⟩
def u1748 : PLift (G 198139 198241) := ⟨b [722427,722461,722467,2819633,722485,2819661,984655] (by decide +kernel)⟩
def u1749 : PLift (G 198241 198313) := ⟨b [5178977,722539,984689,722547,722565,984713,722589] (by decide +kernel)⟩
def u1750 : PLift (G 198313 198397) := ⟨b [1509033,722611,1509057,722635,1771213,984809,3606263] (by decide +kernel)⟩
def u1751 : PLift (G 198397 198463) := ⟨b [722685,3081993,722701,722715,722725,984871,722749] (by decide +kernel)⟩
def u1752 : PLift (G 198463 198553) := ⟨b [1509183,722757,2033487,722779,1509223,4654977,722821] (by decide +kernel)⟩
def u1753 : PLift (G 198553 198637) := ⟨b [1509273,722859,722877,985025,2033607,722901,1509343] (by decide +kernel)⟩
def u1754 : PLift (G 198637 198719) := ⟨b [722925,985073,1509367,722947,1509393,985121,722989] (by decide +kernel)⟩
def u1755 : PLift (G 198719 198827) := ⟨b [3082303,723021,985193,5179505,985243,1509537,985255] (by decide +kernel)⟩
def u1756 : PLift (G 198827 198899) := ⟨b [723115,1771693,985265,2033847,2033849,723139,723147] (by decide +kernel)⟩
def u1757 : PLift (G 198899 198959) := ⟨b [1771763,723189,985361,1509657,985373,985375,985385] (by decide +kernel)⟩
def u1758 : PLift (G 198959 199037) := ⟨b [3606831,1509687,723259,985409,3082581,2820461,3082617] (by decide +kernel)⟩
def u1759 : PLift (G 199037 199153) := ⟨b [723325,1771903,985481,4655529,1509823,985541,2034159] (by decide +kernel)⟩
def u1760 : PLift (G 199153 199267) := ⟨b [1509873,985613,1772057,985639,723499,1509967,1772125] (by decide +kernel)⟩
def u1761 : PLift (G 199267 199373) := ⟨b [723555,985721,985745,3869337,985769,1510063,723645] (by decide +kernel)⟩
def u1762 : PLift (G 199373 199447) := ⟨b [723661,723667,2034407,723691,2034419,2820857,723717] (by decide +kernel)⟩
def u1763 : PLift (G 199447 199501) := ⟨b [1772311,723741,985889,985915,1510207,3869505,723787] (by decide +kernel)⟩
def u1764 : PLift (G 199501 199621) := ⟨b [723789,723811,7801735,985999,1510303,986033,986035] (by decide +kernel)⟩
def u1765 : PLift (G 199621 199697) := ⟨b [723909,723925,2034665,723957,986105,2034687,986119] (by decide +kernel)⟩
def u1766 : PLift (G 199697 199777) := ⟨b [986129,986153,2034737,724027,2821181,3607623,3607625] (by decide +kernel)⟩
def u1767 : PLift (G 199777 199831) := ⟨b [2821217,986215,3607671,986239,1772675,1510533,724107] (by decide +kernel)⟩
def u1768 : PLift (G 199831 199931) := ⟨b [1772695,986285,3607745,724165,1772753,724197,3083505] (by decide +kernel)⟩
def u1769 : PLift (G 199931 200017) := ⟨b [724219,724221,986393,1510687,986431,724291,986441] (by decide +kernel)⟩
def u1770 : PLift (G 200017 200117) := ⟨b [1510737,986455,724317,986465,3083625,1510783,1510807] (by decide +kernel)⟩
def u1771 : PLift (G 200117 200191) := ⟨b [986549,724419,986585,2035167,724459,986609,1510903] (by decide +kernel)⟩
def u1772 : PLift (G 200191 200293) := ⟨b [986623,986633,724515,3083815,724525,2821697,986705] (by decide +kernel)⟩
def u1773 : PLift (G 200293 200363) := ⟨b [1511013,986729,986755,2035337,1773205,2035359,724645] (by decide +kernel)⟩
def u1774 : PLift (G 200363 200443) := ⟨b [724651,2821811,724669,1511103,2035409,986839,724725] (by decide +kernel)⟩
def u1775 : PLift (G 200443 200579) := ⟨b [724731,724749,986899,724771,986945,2035577,724861] (by decide +kernel)⟩
def u1776 : PLift (G 200579 200671) := ⟨b [724867,724875,6229903,724885,987041,4657087,987089] (by decide +kernel)⟩
def u1777 : PLift (G 200671 200779) := ⟨b [987103,2035697,724987,1511433,725011,987163,725059] (by decide +kernel)⟩
def u1778 : PLift (G 200779 200869) := ⟨b [725067,725077,725085,1511527,725131,725149,725155] (by decide +kernel)⟩
def u1779 : PLift (G 200869 200929) := ⟨b [1773733,3084465,725179,725187,1511623,725197,1511647] (by decide +kernel)⟩
def u1780 : PLift (G 200929 201031) := ⟨b [4657377,725259,987415,725275,725277,987439,725299] (by decide +kernel)⟩
def u1781 : PLift (G 201031 201121) := ⟨b [1773895,1511757,3084633,2036081,2036109,725395,2036127] (by decide +kernel)⟩
def u1782 : PLift (G 201121 201209) := ⟨b [3084705,725427,987583,725451,1511887,1511913,725491] (by decide +kernel)⟩
def u1783 : PLift (G 201209 201307) := ⟨b [987641,725499,987665,1774111,2036259,987713,1512007] (by decide +kernel)⟩
def u1784 : PLift (G 201307 201413) := ⟨b [725595,987761,1512057,2036367,725677,987833,987835] (by decide +kernel)⟩
def u1785 : PLift (G 201413 201497) := ⟨b [725701,725725,987881,725739,987905,725779,725781] (by decide +kernel)⟩
def u1786 : PLift (G 201497 201581) := ⟨b [987929,2036507,1774375,3085101,725835,725845,1512297] (by decide +kernel)⟩
def u1787 : PLift (G 201581 201661) := ⟨b [725869,725877,3609471,725899,1512343,725917,725941] (by decide +kernel)⟩
def u1788 : PLift (G 201661 201743) := ⟨b [725949,725955,2823113,725971,725989,1774573,726019] (by decide +kernel)⟩
def u1789 : PLift (G 201743 201797) := ⟨b [2823183,1512477,1512487,9901097,1774645,726075,2036799] (by decide +kernel)⟩
def u1790 : PLift (G 201797 201847) := ⟨b [726085,988241,726109,988255,726115,1774693,988265] (by decide +kernel)⟩
def u1791 : PLift (G 201847 201923) := ⟨b [1512567,1774745,3085473,726181,726195,3609783,988351] (by decide +kernel)⟩
def u1792 : PLift (G 201923 201997) := ⟨b [726211,1512657,726235,988385,3609833,726261,726267] (by decide +kernel)⟩
def u1793 : PLift (G 201997 202067) := ⟨b [1512717,988433,726309,2037039,1774913,726349,988495] (by decide +kernel)⟩
def u1794 : PLift (G 202067 202183) := ⟨b [726355,988519,726387,726397,988553,1512847,3610001] (by decide +kernel)⟩
def u1795 : PLift (G 202183 202289) := ⟨b [988615,726475,2037209,726507,2037239,726531,726565] (by decide +kernel)⟩
def u1796 : PLift (G 202289 202361) := ⟨b [988721,988723,726597,988759,726627,1513063,726645] (by decide +kernel)⟩
def u1797 : PLift (G 202361 202471) := ⟨b [988793,726669,988819,1513113,726691,988841,3086025] (by decide +kernel)⟩
def u1798 : PLift (G 202471 202577) := ⟨b [4134631,988913,726781,988951,988961,726837,988999] (by decide +kernel)⟩
def u1799 : PLift (G 202577 202661) := ⟨b [989009,989023,726901,2824061,726915,726925,989071] (by decide +kernel)⟩
def u1800 : PLift (G 202661 202747) := ⟨b [726949,726955,2037687,726981,1775581,3086313,727021] (by decide +kernel)⟩
def u1801 : PLift (G 202747 202823) := ⟨b [3872763,6232063,2824193,727045,4134937,2037807,989249] (by decide +kernel)⟩
def u1802 : PLift (G 202823 202921) := ⟨b [1513543,1775705,727147,727165,989311,989321,727195] (by decide +kernel)⟩
def u1803 : PLift (G 202921 202987) := ⟨b [3872937,1775795,727221,727237,1513687,727261,727269] (by decide +kernel)⟩
def u1804 : PLift (G 202987 203057) := ⟨b [727275,989431,727299,2038025,989455,2038047,4659499] (by decide +kernel)⟩
def u1805 : PLift (G 203057 203213) := ⟨b [989489,727405,727429,1513893,1513903,1513927,2038217] (by decide +kernel)⟩
def u1806 : PLift (G 203213 203309) := ⟨b [727501,727509,727515,2824673,989681,3611151,727581] (by decide +kernel)⟩
def u1807 : PLift (G 203309 203351) := ⟨b [727597,989743,1776181,989753,2038331,727627,2038349] (by decide +kernel)⟩
def u1808 : PLift (G 203351 203417) := ⟨b [2038359,1514073,727651,727669,1776247,727675,989825] (by decide +kernel)⟩
def u1809 : PLift (G 203417 203531) := ⟨b [989849,989851,727717,2038439,4659897,727747,2038469] (by decide +kernel)⟩
def u1810 : PLift (G 203531 203627) := ⟨b [727819,727837,727851,4660017,727867,5970759,3611489] (by decide +kernel)⟩
def u1811 : PLift (G 203627 203713) := ⟨b [727915,5184377,3087237,990089,727947,1514383,727957] (by decide +kernel)⟩
def u1812 : PLift (G 203713 203809) := ⟨b [1514433,3087345,990199,2038779,728061,728077,1514527] (by decide +kernel)⟩
def u1813 : PLift (G 203809 203909) := ⟨b [3611681,1776685,728131,1514577,2825309,990305,990329] (by decide +kernel)⟩
def u1814 : PLift (G 203909 203977) := ⟨b [728197,990343,990353,728235,2825393,990401,990403] (by decide +kernel)⟩
def u1815 : PLift (G 203977 204047) := ⟨b [1514697,728277,3087583,990439,1514733,728307,1514743] (by decide +kernel)⟩
def u1816 : PLift (G 204047 204143) := ⟨b [1514767,728347,728355,728389,728395,728421,990569] (by decide +kernel)⟩
def u1817 : PLift (G 204143 204299) := ⟨b [1514863,990583,990593,728451,728461,990665,728539] (by decide +kernel)⟩
def u1818 : PLift (G 204299 204359) := ⟨b [728587,1777165,3874327,1777183,990761,990763,990785] (by decide +kernel)⟩
def u1819 : PLift (G 204359 204431) := ⟨b [2039367,3874377,1515087,728659,990809,1515117,1515147] (by decide +kernel)⟩
def u1820 : PLift (G 204431 204509) := ⟨b [4660879,728725,1777303,1515163,990893,3088065,990919] (by decide +kernel)⟩
def u1821 : PLift (G 204509 204587) := ⟨b [728797,1777375,728805,990953,728845,728851,3088167] (by decide +kernel)⟩
def u1822 : PLift (G 204587 204679) := ⟨b [728875,3612471,7020345,728901,1515343,991073,3088251] (by decide +kernel)⟩
def u1823 : PLift (G 204679 204791) := ⟨b [991111,728995,2039727,1777597,729037,991183,729069] (by decide +kernel)⟩
def u1824 : PLift (G 204791 204871) := ⟨b [3088375,2826233,729085,729091,729109,991289,2039867] (by decide +kernel)⟩
def u1825 : PLift (G 204871 204973) := ⟨b [991303,1515607,2826353,729205,729211,729219,729235] (by decide +kernel)⟩
def u1826 : PLift (G 204973 205063) := ⟨b [1515693,991411,1515703,729307,3612903,2826473,729331] (by decide +kernel)⟩
def u1827 : PLift (G 205063 205133) := ⟨b [991495,729357,3088665,991529,1515823,991543,3613001] (by decide +kernel)⟩
def u1828 : PLift (G 205133 205211) := ⟨b [729421,1778005,2040159,729445,991603,729475,3875217] (by decide +kernel)⟩
def u1829 : PLift (G 205211 205307) := ⟨b [729499,729501,1515943,1515957,729541,991699,2826737] (by decide +kernel)⟩
def u1830 : PLift (G 205307 205399) := ⟨b [729595,2040327,991759,729627,1778221,2040399,729685] (by decide +kernel)⟩
def u1831 : PLift (G 205399 205453) := ⟨b [991831,1516137,729709,991855,729715,991865,3613313] (by decide +kernel)⟩
def u1832 : PLift (G 205453 205519) := ⟨b [729741,1516183,1516197,729771,1516207,991925,6234819] (by decide +kernel)⟩
def u1833 : PLift (G 205519 205603) := ⟨b [3613391,991961,1516257,1778413,991985,2040567,729877] (by decide +kernel)⟩
def u1834 : PLift (G 205603 205661) := ⟨b [992035,1516327,729907,992059,1516353,2827091,1516377] (by decide +kernel)⟩
def u1835 : PLift (G 205661 205817) := ⟨b [729949,992095,1516423,1778585,3089343,730051,992215] (by decide +kernel)⟩
def u1836 : PLift (G 205817 205937) := ⟨b [992249,1516543,1516557,1516567,992311,730171,992345] (by decide +kernel)⟩
def u1837 : PLift (G 205937 205991) := ⟨b [992369,730237,1778815,730245,2040971,1516687,730269] (by decide +kernel)⟩
def u1838 : PLift (G 205991 206047) := ⟨b [2040999,1516713,992441,730309,730315,992465,2041047] (by decide +kernel)⟩
def u1839 : PLift (G 206047 206153) := ⟨b [2041055,1778915,730357,730365,992513,730371,730411] (by decide +kernel)⟩
def u1840 : PLift (G 206153 206209) := ⟨b [992585,992609,730467,1516903,3351919,1516917,992635] (by decide +kernel)⟩
def u1841 : PLift (G 206209 206273) := ⟨b [2041217,730509,2041241,730525,992681,730539,992695] (by decide +kernel)⟩
def u1842 : PLift (G 206273 206347) := ⟨b [992705,3614151,2041289,1779155,2041307,1517023,730629] (by decide +kernel)⟩
def u1843 : PLift (G 206347 206413) := ⟨b [730635,3614223,992801,992815,2041407,1517127,1779275] (by decide +kernel)⟩
def u1844 : PLift (G 206413 206489) := ⟨b [730701,730707,1517167,730749,992899,730765,730771] (by decide +kernel)⟩
def u1845 : PLift (G 206489 206597) := ⟨b [992921,730789,3090103,992959,1517263,3090135,2828033] (by decide +kernel)⟩
def u1846 : PLift (G 206597 206699) := ⟨b [730885,730891,1517343,730915,3090223,7022385,730939] (by decide +kernel)⟩
def u1847 : PLift (G 206699 206819) := ⟨b [730987,731037,3090363,1517503,731091,1517527,731101] (by decide +kernel)⟩
def u1848 : PLift (G 206819 206911) := ⟨b [731107,731109,731115,2041887,993319,993329,731197] (by decide +kernel)⟩
def u1849 : PLift (G 206911 206993) := ⟨b [993343,1779781,993355,731221,731227,4663399,1517673] (by decide +kernel)⟩
def u1850 : PLift (G 206993 207073) := ⟨b [993425,1517733,993449,731317,731325,993473,731349] (by decide +kernel)⟩
def u1851 : PLift (G 207073 207187) := ⟨b [1517793,1779943,993545,2042129,2042135,731427,5187905] (by decide +kernel)⟩
def u1852 : PLift (G 207187 207257) := ⟨b [731475,4663639,731485,993631,731515,2042247,3615113] (by decide +kernel)⟩
def u1853 : PLift (G 207257 207331) := ⟨b [993689,731557,1518007,731581,1780165,731595,993761] (by decide +kernel)⟩
def u1854 : PLift (G 207331 207409) := ⟨b [731619,731629,993775,1518087,731659,993809,993833] (by decide +kernel)⟩
def u1855 : PLift (G 207409 207481) := ⟨b [3615281,1518153,731731,3091041,993895,1780333,4663927] (by decide +kernel)⟩
def u1856 : PLift (G 207481 207523) := ⟨b [8333945,731779,993929,731797,1780375,731805,993953] (by decide +kernel)⟩
def u1857 : PLift (G 207523 207593) := ⟨b [731811,731829,731835,2042559,731851,994001,731877] (by decide +kernel)⟩
def u1858 : PLift (G 207593 207673) := ⟨b [994025,994051,731917,731931,731941,731949,3877687] (by decide +kernel)⟩
def u1859 : PLift (G 207673 207769) := ⟨b [1518393,1780543,731997,2042727,2042729,1518463,732051] (by decide +kernel)⟩
def u1860 : PLift (G 207769 207869) := ⟨b [6237081,732085,994231,994243,994253,994265,1518567] (by decide +kernel)⟩
def u1861 : PLift (G 207869 207967) := ⟨b [732157,1780741,1518643,2829371,732229,732235,1518673] (by decide +kernel)⟩
def u1862 : PLift (G 207967 208037) := ⟨b [994399,732259,1518693,5975165,994433,732291,3091593] (by decide +kernel)⟩
def u1863 : PLift (G 208037 208121) := ⟨b [732325,994481,1518777,732355,994505,732387,3353839] (by decide +kernel)⟩
def u1864 : PLift (G 208121 208213) := ⟨b [994553,3878145,732427,732429,732435,732477,1518927] (by decide +kernel)⟩
def u1865 : PLift (G 208213 208279) := ⟨b [1518933,994649,1518943,994663,732541,732549,732565] (by decide +kernel)⟩
def u1866 : PLift (G 208279 208367) := ⟨b [3091863,732571,732579,732597,3091903,732621,994769] (by decide +kernel)⟩
def u1867 : PLift (G 208367 208441) := ⟨b [1519087,732667,732675,2043399,1519113,994841,994865] (by decide +kernel)⟩
def u1868 : PLift (G 208441 208499) := ⟨b [3092025,994889,2829899,1519183,732757,3092073,732781] (by decide +kernel)⟩
def u1869 : PLift (G 208499 208577) := ⟨b [732787,3092085,2043519,1519233,3092103,994961,994985] (by decide +kernel)⟩
def u1870 : PLift (G 208577 208667) := ⟨b [995009,732877,1781455,3616481,732915,3092215,1519377] (by decide +kernel)⟩
def u1871 : PLift (G 208667 208739) := ⟨b [732955,995105,995119,995129,995131,995153,2043737] (by decide +kernel)⟩
def u1872 : PLift (G 208739 208877) := ⟨b [733027,995191,733075,3616671,995239,733125,733131] (by decide +kernel)⟩
def u1873 : PLift (G 208877 208961) := ⟨b [733165,995321,733179,733195,995359,733219,733221] (by decide +kernel)⟩
def u1874 : PLift (G 208961 209039) := ⟨b [995393,733251,4665439,1519713,733285,995453,1781893] (by decide +kernel)⟩
def u1875 : PLift (G 209039 209173) := ⟨b [4665487,1519783,995503,2044097,733411,733435,3092743] (by decide +kernel)⟩
def u1876 : PLift (G 209173 209227) := ⟨b [733461,2830619,733477,1782065,1519923,733501,2044229] (by decide +kernel)⟩
def u1877 : PLift (G 209227 209299) := ⟨b [995659,1519953,1782113,1519977,3617135,733555,733557] (by decide +kernel)⟩
def u1878 : PLift (G 209299 209357) := ⟨b [733587,3092895,1520037,1520047,733621,733635,8073673] (by decide +kernel)⟩
def u1879 : PLift (G 209357 209441) := ⟨b [733645,1782223,995803,995813,995825,4665849,1782295] (by decide +kernel)⟩
def u1880 : PLift (G 209441 209533) := ⟨b [995873,3617321,733747,3093055,733765,3093081,2044527] (by decide +kernel)⟩
def u1881 : PLift (G 209533 209581) := ⟨b [733821,1520263,733837,7025307,1520287,2044577,733867] (by decide +kernel)⟩
def u1882 : PLift (G 209581 209669) := ⟨b [733869,733885,733909,996055,3093223,996079,733947] (by decide +kernel)⟩
def u1883 : PLift (G 209669 209767) := ⟨b [733957,1520407,733989,2044715,734005,996151,996175] (by decide +kernel)⟩
def u1884 : PLift (G 209767 209821) := ⟨b [1782631,734059,734077,996233,2044817,734101,734107] (by decide +kernel)⟩
def u1885 : PLift (G 209821 209927) := ⟨b [2044829,734125,734139,1520577,734149,996319,734205] (by decide +kernel)⟩
def u1886 : PLift (G 209927 209983) := ⟨b [1520647,2044937,734227,2831393,996391,734259,1520697] (by decide +kernel)⟩
def u1887 : PLift (G 209983 210071) := ⟨b [1782847,734275,734299,3355747,1782895,1520757,734341] (by decide +kernel)⟩
def u1888 : PLift (G 210071 210131) := ⟨b [2045079,1520817,734389,1782973,1520833,996559] (by decide +kernel)⟩
def u1889 : PLift (G 210131 210187) := ⟨b [1782995,2831579,1520863,734445,3618041,734461] (by decide +kernel)⟩
def u1890 : PLift (G 210187 210241) := ⟨b [996619,2045199,4666641,996641,734517,996665] (by decide +kernel)⟩
def u1891 : PLift (G 210241 210299) := ⟨b [2045249,996679,996689,1520983,734565,734571] (by decide +kernel)⟩
def u1892 : PLift (G 210299 210361) := ⟨b [734587,734605,996751,734611,734635,2045367] (by decide +kernel)⟩
def u1893 : PLift (G 210361 210437) := ⟨b [3618233,996823,4142561,734691,1521127,1783285] (by decide +kernel)⟩
def u1894 : PLift (G 210437 210499) := ⟨b [734725,734749,734755,2045489,1521207,1783355] (by decide +kernel)⟩
def u1895 : PLift (G 210499 210601) := ⟨b [734787,734811,1521247,734821,734845,2045607] (by decide +kernel)⟩
def u1896 : PLift (G 210601 210709) := ⟨b [2045609,734907,1783495,734931,734947,4667119] (by decide +kernel)⟩
def u1897 : PLift (G 210709 210773) := ⟨b [734997,997145,3094303,735019,3094323,997193] (by decide +kernel)⟩
def u1898 : PLift (G 210773 210839) := ⟨b [735061,735091,997241,3880827,1521543,1783691] (by decide +kernel)⟩
def u1899 : PLift (G 210839 210911) := ⟨b [3618711,1521573,997289,735157,735189,735195] (by decide +kernel)⟩
def u1900 : PLift (G 210911 210967) := ⟨b [2045919,4667361,735211,997361,997375,7813137] (by decide +kernel)⟩
def u1901 : PLift (G 210967 211063) := ⟨b [997399,1521727,997471,997481,997483,997493] (by decide +kernel)⟩
def u1902 : PLift (G 211063 211151) := ⟨b [997495,735355,1521793,3881109,997529,3094713] (by decide +kernel)⟩
def u1903 : PLift (G 211151 211213) := ⟨b [3619023,1521873,3619049,735475,997625,2046207] (by decide +kernel)⟩
def u1904 : PLift (G 211213 211247) := ⟨b [1784077,997649,735507,735517,997663,997673] (by decide +kernel)⟩
def u1905 : PLift (G 211247 211319) := ⟨b [1521967,2046279,735571,735579,1522017,997745] (by decide +kernel)⟩
def u1906 : PLift (G 211319 211403) := ⟨b [3094903,735621,735627,735637,3619241,735661] (by decide +kernel)⟩
def u1907 : PLift (G 211403 211493) := ⟨b [735691,735715,997865,3881457,997889,735757] (by decide +kernel)⟩
def u1908 : PLift (G 211493 211571) := ⟨b [735781,1784363,735789,735795,1522263,4668007] (by decide +kernel)⟩
def u1909 : PLift (G 211571 211643) := ⟨b [735859,1522293,1522303,735885,735907,998071] (by decide +kernel)⟩
def u1910 : PLift (G 211643 211693) := ⟨b [735931,1522377,735949,1522383,3619553,735979] (by decide +kernel)⟩
def u1911 : PLift (G 211693 211777) := ⟨b [735981,3095295,998155,1522447,736029,736035] (by decide +kernel)⟩
def u1912 : PLift (G 211777 211859) := ⟨b [2833217,2833221,3095373,3619673,736099,998249] (by decide +kernel)⟩
def u1913 : PLift (G 211859 211891) := ⟨b [736147,736155,3095457,736165,998311,998321] (by decide +kernel)⟩
def u1914 : PLift (G 211891 211969) := ⟨b [2046899,998359,736219,736221,1522663,736237] (by decide +kernel)⟩
def u1915 : PLift (G 211969 212081) := ⟨b [3095553,736267,736285,1784893,2047047,998489] (by decide +kernel)⟩
def u1916 : PLift (G 212081 212161) := ⟨b [998513,736387,998549,736411,736419,736429] (by decide +kernel)⟩
def u1917 : PLift (G 212161 212227) := ⟨b [2047169,1785031,1522903,736491,1522927,3095793] (by decide +kernel)⟩
def u1918 : PLift (G 212227 212353) := ⟨b [736515,998671,736531,2047289,736581,998729] (by decide +kernel)⟩
def u1919 : PLift (G 212353 212437) := ⟨b [1523073,998801,1785247,736699,736707,1523143] (by decide +kernel)⟩
def u1920 : PLift (G 212437 212501) := ⟨b [736725,1523167,736741,1785325,736755,1785343] (by decide +kernel)⟩
def u1921 : PLift (G 212501 212587) := ⟨b [736789,736795,736845,998993,736861,736867] (by decide +kernel)⟩
def u1922 : PLift (G 212587 212671) := ⟨b [1523307,1523313,736915,999065,736939,736957] (by decide +kernel)⟩
def u1923 : PLift (G 212671 212801) := ⟨b [999103,736965,736971,736989,999209,999223] (by decide +kernel)⟩
def u1924 : PLift (G 212801 212869) := ⟨b [999233,1523547,737125,737131,999283,737155] (by decide +kernel)⟩
def u1925 : PLift (G 212869 212917) := ⟨b [737157,999305,3620753,999329,1523623,737197] (by decide +kernel)⟩
def u1926 : PLift (G 212917 213019) := ⟨b [1785781,999355,999401,737269,737275,3620871] (by decide +kernel)⟩
def u1927 : PLift (G 213019 213091) := ⟨b [737307,1523743,737317,737331,737355,3096663] (by decide +kernel)⟩
def u1928 : PLift (G 213091 213149) := ⟨b [737379,2834537,2048127,737419,737421,999571] (by decide +kernel)⟩
def u1929 : PLift (G 213149 213217) := ⟨b [737437,737461,2834621,1523913,737491,999641] (by decide +kernel)⟩
def u1930 : PLift (G 213217 213281) := ⟨b [1523937,1523943,737517,3096831,737541,1523983] (by decide +kernel)⟩
def u1931 : PLift (G 213281 213337) := ⟨b [999713,1524007,3096873,999739,1786183,999761] (by decide +kernel)⟩
def u1932 : PLift (G 213337 213397) := ⟨b [2834777,1786213,3096943,4669809,1524103,999823] (by decide +kernel)⟩
def u1933 : PLift (G 213397 213491) := ⟨b [737685,1524127,999881,999893,737755,3621353] (by decide +kernel)⟩
def u1934 : PLift (G 213491 213589) := ⟨b [1786355,737811,737821,737827,1524273,737845] (by decide +kernel)⟩
def u1935 : PLift (G 213589 213641) := ⟨b [1786453,3097183,1786475,737901,1524343,737925] (by decide +kernel)⟩
def u1936 : PLift (G 213641 213737) := ⟨b [1000073,3621521,737947,1000145,4670169,1786591] (by decide +kernel)⟩
def u1937 : PLift (G 213737 213833) := ⟨b [1000169,1000183,3621663,1000231,738109,738115] (by decide +kernel)⟩
def u1938 : PLift (G 213833 213919) := ⟨b [1000265,1786711,738147,1000313,1524607,1786765] (by decide +kernel)⟩
def u1939 : PLift (G 213919 213973) := ⟨b [1000351,1786793,1524663,738235,738237,1000385] (by decide +kernel)⟩
def u1940 : PLift (G 213973 214021) := ⟨b [738261,1524697,738277,738291,1524727,5194745] (by decide +kernel)⟩
def u1941 : PLift (G 214021 214069) := ⟨b [738309,3097615,1524753,738331,1000483,1000495] (by decide +kernel)⟩
def u1942 : PLift (G 214069 214147) := ⟨b [738357,1000519,738379,2049137,738421,1787005] (by decide +kernel)⟩
def u1943 : PLift (G 214147 214219) := ⟨b [738435,1524883,1524897,1787053,738499,738501] (by decide +kernel)⟩
def u1944 : PLift (G 214219 214309) := ⟨b [738507,738525,738531,738547,738571,1525017] (by decide +kernel)⟩
def u1945 : PLift (G 214309 214399) := ⟨b [1787173,1000783,2049371,738661,738669,2049399] (by decide +kernel)⟩
def u1946 : PLift (G 214399 214469) := ⟨b [1000831,1000865,2049447,738739,1787321,1525183] (by decide +kernel)⟩
def u1947 : PLift (G 214469 214519) := ⟨b [738757,1000913,738771,738787,1000939,738805] (by decide +kernel)⟩
def u1948 : PLift (G 214519 214603) := ⟨b [1000951,1000963,738829,2049567,5195297,738877] (by decide +kernel)⟩
def u1949 : PLift (G 214603 214663) := ⟨b [738891,1525327,2049639,1001071,1001083,2836097] (by decide +kernel)⟩
def u1950 : PLift (G 214663 214733) := ⟨b [1525383,738955,1001105,738979,739011,3622601] (by decide +kernel)⟩
def u1951 : PLift (G 214733 214787) := ⟨b [739021,1787605,1001191,739051,739059,1525503] (by decide +kernel)⟩
def u1952 : PLift (G 214787 214849) := ⟨b [1787651,1787653,1001239,739099,1001249,3360559] (by decide +kernel)⟩
def u1953 : PLift (G 214849 214939) := ⟨b [4671297,739141,1001299,739171,3884907,1787777] (by decide +kernel)⟩
def u1954 : PLift (G 214939 215063) := ⟨b [739227,1525663,1525687,1001419,1525713,2050059] (by decide +kernel)⟩
def u1955 : PLift (G 215063 215153) := ⟨b [1525783,739365,1525807,739411,1001573,1525863] (by decide +kernel)⟩
def u1956 : PLift (G 215153 215239) := ⟨b [1001585,7030905,2836619,1525903,1001623,739485] (by decide +kernel)⟩
def u1957 : PLift (G 215239 215309) := ⟨b [1001671,1001681,739549,1001705,2050287,1001729] (by decide +kernel)⟩
def u1958 : PLift (G 215309 215381) := ⟨b [739597,1788181,4671777,4671799,1526073,1001791] (by decide +kernel)⟩
def u1959 : PLift (G 215381 215447) := ⟨b [1001813,739677,1001825,2050407,1001849,739731] (by decide +kernel)⟩
def u1960 : PLift (G 215447 215503) := ⟨b [2050455,1788323,3885477,2050479,739771,1526217] (by decide +kernel)⟩
def u1961 : PLift (G 215503 215587) := ⟨b [1526223,739795,2050529,739819,1526283,739861] (by decide +kernel)⟩
def u1962 : PLift (G 215587 215689) := ⟨b [1526307,2050625,739941,739947,1788545,1526407] (by decide +kernel)⟩
def u1963 : PLift (G 215689 215771) := ⟨b [2050697,739981,1526443,1526457,1002185,1002199] (by decide +kernel)⟩
def u1964 : PLift (G 215771 215851) := ⟨b [740059,1526517,1788665,740115,1526553,740131] (by decide +kernel)⟩
def u1965 : PLift (G 215851 215921) := ⟨b [3361579,2050865,1002295,740181,740187,2837349] (by decide +kernel)⟩
def u1966 : PLift (G 215921 215983) := ⟨b [1002353,1526647,740227,2050961,1788823,740269] (by decide +kernel)⟩
def u1967 : PLift (G 215983 216103) := ⟨b [1002415,1526743,740325,1788925,2051079,2837531] (by decide +kernel)⟩
def u1968 : PLift (G 216103 216149) := ⟨b [1002535,740395,1002545,2051127,1002559,740421] (by decide +kernel)⟩
def u1969 : PLift (G 216149 216233) := ⟨b [740437,740445,740461,740467,2837651,4148377] (by decide +kernel)⟩
def u1970 : PLift (G 216233 216329) := ⟨b [1002665,3361987,1526983,3099873,740605,1002751] (by decide +kernel)⟩
def u1971 : PLift (G 216329 216401) := ⟨b [1002761,740635,740659,1527093,740667,740685] (by decide +kernel)⟩
def u1972 : PLift (G 216401 216509) := ⟨b [1002833,740709,6245743,3100035,2051489,740781] (by decide +kernel)⟩
def u1973 : PLift (G 216509 216577) := ⟨b [740797,740811,3100135,1527273,1003001,2838011] (by decide +kernel)⟩
def u1974 : PLift (G 216577 216653) := ⟨b [1527297,1527327,1003049,1003073,1527367,2051657] (by decide +kernel)⟩
def u1975 : PLift (G 216653 216743) := ⟨b [740941,740949,1003111,1527423,4673167,741019] (by decide +kernel)⟩
def u1976 : PLift (G 216743 216787) := ⟨b [1527463,1789615,741045,1003193,741067,741069] (by decide +kernel)⟩
def u1977 : PLift (G 216787 216859) := ⟨b [741075,2051799,741091,741117,8343305,741139] (by decide +kernel)⟩
def u1978 : PLift (G 216859 216919) := ⟨b [741147,741165,741187,741189,5197647,741205] (by decide +kernel)⟩
def u1979 : PLift (G 216919 217003) := ⟨b [1789783,741235,1003399,1789837,1789855,1003433] (by decide +kernel)⟩
def u1980 : PLift (G 217003 217111) := ⟨b [1003435,741315,2052041,2838497,1789933,3100665] (by decide +kernel)⟩
def u1981 : PLift (G 217111 217199) := ⟨b [1003543,741405,1003553,741445,741451,1003601] (by decide +kernel)⟩
def u1982 : PLift (G 217199 217241) := ⟨b [3100783,2052209,1003639,1003651,1527943,741517] (by decide +kernel)⟩
def u1983 : PLift (G 217241 217319) := ⟨b [1003673,741541,3625143,741595,3887325,1003745] (by decide +kernel)⟩
def u1984 : PLift (G 217319 217363) := ⟨b [2052327,741621,1003769,741627,2052359,1790225] (by decide +kernel)⟩
def u1985 : PLift (G 217363 217411) := ⟨b [741651,1528087,4673817,1528107,741685,1003841] (by decide +kernel)⟩
def u1986 : PLift (G 217411 217489) := ⟨b [3887427,741709,741717,7819615,1003889,1528183] (by decide +kernel)⟩
def u1987 : PLift (G 217489 217573) := ⟨b [2052497,741787,1003949,1790383,4674007,7819737] (by decide +kernel)⟩
def u1988 : PLift (G 217573 217667) := ⟨b [741861,1004009,1004011,741907,741931,1004093] (by decide +kernel)⟩
def u1989 : PLift (G 217667 217727) := ⟨b [741955,5984849,1004119,741979,1004129,742005] (by decide +kernel)⟩
def u1990 : PLift (G 217727 217793) := ⟨b [1528447,742021,742027,742035,742059,742069] (by decide +kernel)⟩
def u1991 : PLift (G 217793 217907) := ⟨b [1004225,1528543,742117,3625721,742147,742189] (by decide +kernel)⟩
def u1992 : PLift (G 217907 217981) := ⟨b [1790771,742197,1528653,1004369,3887985,742267] (by decide +kernel)⟩
def u1993 : PLift (G 217981 218081) := ⟨b [742269,742291,742309,1004479,742357,1790941] (by decide +kernel)⟩
def u1994 : PLift (G 218081 218131) := ⟨b [1790945,742371,1528807,742395,5985279,742405] (by decide +kernel)⟩
def u1995 : PLift (G 218131 218213) := ⟨b [742419,2839577,1004575,1791013,742459,1791055] (by decide +kernel)⟩
def u1996 : PLift (G 218213 218357) := ⟨b [742501,742515,3626105,1004681,5199015,1529007] (by decide +kernel)⟩
def u1997 : PLift (G 218357 218417) := ⟨b [742645,742651,742659,742669,742677,5985569] (by decide +kernel)⟩
def u1998 : PLift (G 218417 218459) := ⟨b [1004849,742707,1529143,742725,1529167,742741] (by decide +kernel)⟩
def u1999 : PLift (G 218459 218527) := ⟨b [742747,1791325,1004911,742797,1529233,4674969] (by decide +kernel)⟩
def u2000 : PLift (G 218527 218599) := ⟨b [1004959,2839971,742837,1791415,742867,2053599] (by decide +kernel)⟩
def u2001 : PLift (G 218599 218651) := ⟨b [4150759,2053619,1529343,742915,742917,3888657] (by decide +kernel)⟩
def u2002 : PLift (G 218651 218719) := ⟨b [742939,1005089,742965,3626553,3102295,743005] (by decide +kernel)⟩
def u2003 : PLift (G 218719 218797) := ⟨b [3626591,743011,1529457,3626621,4675209,1529503] (by decide +kernel)⟩
def u2004 : PLift (G 218797 218849) := ⟨b [1529517,2053817,743107,1529553,1791703,743131] (by decide +kernel)⟩
def u2005 : PLift (G 218849 218947) := ⟨b [1791713,1529577,1005305,1005319,743211,743229] (by decide +kernel)⟩
def u2006 : PLift (G 218947 218993) := ⟨b [743235,743251,1005401,743259,743275,3889005] (by decide +kernel)⟩
def u2007 : PLift (G 218993 219053) := ⟨b [1005425,3102585,1005449,743307,1791895,1791905] (by decide +kernel)⟩
def u2008 : PLift (G 219053 219103) := ⟨b [743341,1791923,3626943,743371,743379,1529817] (by decide +kernel)⟩
def u2009 : PLift (G 219103 219217) := ⟨b [1791967,4675567,743421,1529863,2054177,1005619] (by decide +kernel)⟩
def u2010 : PLift (G 219217 219301) := ⟨b [2054225,1529943,743539,743565,1005713,743581] (by decide +kernel)⟩
def u2011 : PLift (G 219301 219377) := ⟨b [743589,3102895,1530033,1005785,4675809,743659] (by decide +kernel)⟩
def u2012 : PLift (G 219377 219451) := ⟨b [1005809,743677,1530127,4675857,1530153,743725] (by decide +kernel)⟩
def u2013 : PLift (G 219451 219523) := ⟨b [743739,1005895,743755,743779,1530223,743805] (by decide +kernel)⟩
def u2014 : PLift (G 219523 219599) := ⟨b [743811,3103113,743821,1005979,2841017,743875] (by decide +kernel)⟩
def u2015 : PLift (G 219599 219649) := ⟨b [2054607,1792471,1792477,1006051,743917,4151807] (by decide +kernel)⟩
def u2016 : PLift (G 219649 219721) := ⟨b [2054657,743965,1792543,743971,1006121,743995] (by decide +kernel)⟩
def u2017 : PLift (G 219721 219763) := ⟨b [2054729,1530447,744019,744037,744045,1006193] (by decide +kernel)⟩
def u2018 : PLift (G 219763 219823) := ⟨b [744051,1530487,744075,744085,1006231,1006241] (by decide +kernel)⟩
def u2019 : PLift (G 219823 219881) := ⟨b [1006255,744117,2054847,1006279,1792715,2054879] (by decide +kernel)⟩
def u2020 : PLift (G 219881 219941) := ⟨b [1006313,3103473,5200647,744205,744219,1530657] (by decide +kernel)⟩
def u2021 : PLift (G 219941 219979) := ⟨b [1006373,1006375,1006385,3103543,1792835,1006409] (by decide +kernel)⟩
def u2022 : PLift (G 219979 220057) := ⟨b [744267,2841423,2055017,744301,744307,1792885] (by decide +kernel)⟩
def u2023 : PLift (G 220057 220163) := ⟨b [1530777,1006495,744411,1793005,1006579,2055159] (by decide +kernel)⟩
def u2024 : PLift (G 220163 220279) := ⟨b [744451,1793033,1530897,744477,1006649,1006675] (by decide +kernel)⟩
def u2025 : PLift (G 220279 220351) := ⟨b [1006711,744579,744589,744595,1006759,744621] (by decide +kernel)⟩
def u2026 : PLift (G 220351 220399) := ⟨b [1006783,1531077,1006793,3103953,744661,3628263] (by decide +kernel)⟩
def u2027 : PLift (G 220399 220471) := ⟨b [1006831,744691,2055419,744709,1006879,744757] (by decide +kernel)⟩
def u2028 : PLift (G 220471 220553) := ⟨b [1006903,2055519,1531233,1793393,1531257,1531263] (by decide +kernel)⟩
def u2029 : PLift (G 220553 220663) := ⟨b [1006985,3104143,744861,744867,744877,744901] (by decide +kernel)⟩
def u2030 : PLift (G 220663 220709) := ⟨b [1531383,744955,1007105,2055689,1007119,744987] (by decide +kernel)⟩
def u2031 : PLift (G 220709 220789) := ⟨b [744997,1007153,1531467,745045,3104355,1531503] (by decide +kernel)⟩
def u2032 : PLift (G 220789 220861) := ⟨b [1793653,1007225,1007239,745099,1007273,745147] (by decide +kernel)⟩
def u2033 : PLift (G 220861 220901) := ⟨b [2842301,1531593,745165,2055887,1007321,1531617] (by decide +kernel)⟩
def u2034 : PLift (G 220901 220939) := ⟨b [745189,1007335,745195,5201655,745219,1531653] (by decide +kernel)⟩
def u2035 : PLift (G 220939 221071) := ⟨b [745227,745261,2056029,1531767,1007491,745357] (by decide +kernel)⟩
def u2036 : PLift (G 221071 221159) := ⟨b [1007503,745365,745371,1531807,745381,5988269] (by decide +kernel)⟩
def u2037 : PLift (G 221159 221209) := ⟨b [2056167,2842611,745461,745485,3104785,745491] (by decide +kernel)⟩
def u2038 : PLift (G 221209 221261) := ⟨b [3104793,745507,745515,4153393,1007671,745539] (by decide +kernel)⟩
def u2039 : PLift (G 221261 221393) := ⟨b [745549,3629153,1532023,1007743,1532037,1532047] (by decide +kernel)⟩
def u2040 : PLift (G 221393 221453) := ⟨b [1007825,5202135,2056409,745699,745701,1532167] (by decide +kernel)⟩
def u2041 : PLift (G 221453 221509) := ⟨b [1007885,745749,5202207,745765,1007921,1532217] (by decide +kernel)⟩
def u2042 : PLift (G 221509 221587) := ⟨b [3105093,1532257,745827,745837,1532287,745869] (by decide +kernel)⟩
def u2043 : PLift (G 221587 221659) := ⟨b [1008019,745891,745909,1008055,1532373,1008089] (by decide +kernel)⟩
def u2044 : PLift (G 221659 221719) := ⟨b [1008091,3629543,745965,745995,1532433,746005] (by decide +kernel)⟩
def u2045 : PLift (G 221719 221797) := ⟨b [1794583,746011,1008161,1532457,746035,746061] (by decide +kernel)⟩
def u2046 : PLift (G 221797 221873) := ⟨b [746085,1532527,746101,746115,2056839,1008281] (by decide +kernel)⟩
def u2047 : PLift (G 221873 221957) := ⟨b [1008305,1794755,746197,2056949,2056959,2843393] (by decide +kernel)⟩
def u2048 : PLift (G 221957 222023) := ⟨b [746245,746275,746277,2057007,1008439,746299] (by decide +kernel)⟩
def u2049 : PLift (G 222023 222073) := ⟨b [1532743,746317,1008473,746331,746347,1008499] (by decide +kernel)⟩
def u2050 : PLift (G 222073 222149) := ⟨b [1532793,746395,746397,1008545,1008559,1008569] (by decide +kernel)⟩
def u2051 : PLift (G 222149 222199) := ⟨b [746437,1008583,1008593,746451,2057201,746485] (by decide +kernel)⟩
def u2052 : PLift (G 222199 222317) := ⟨b [1008631,1008679,746557,3630161,746581,3105895] (by decide +kernel)⟩
def u2053 : PLift (G 222317 222361) := ⟨b [746605,746611,1008761,1533057,746635,3105933] (by decide +kernel)⟩
def u2054 : PLift (G 222361 222437) := ⟨b [6251673,1008799,746667,746677,746691,746707] (by decide +kernel)⟩
def u2055 : PLift (G 222437 222533) := ⟨b [746725,746749,1533213,746787,2057519,1533247] (by decide +kernel)⟩
def u2056 : PLift (G 222533 222619) := ⟨b [746821,1533273,746845,746875,3630473,746901] (by decide +kernel)⟩
def u2057 : PLift (G 222619 222713) := ⟨b [746907,746931,1533367,746947,1009111,746995] (by decide +kernel)⟩
def u2058 : PLift (G 222713 222793) := ⟨b [1533433,1795595,1009205,747067,747075,2057799] (by decide +kernel)⟩
def u2059 : PLift (G 222793 222863) := ⟨b [2844233,1009231,1009255,2057847,3630713,1009289] (by decide +kernel)⟩
def u2060 : PLift (G 222863 222941) := ⟨b [1533583,747165,747171,2057921,1009351,747219] (by decide +kernel)⟩
def u2061 : PLift (G 222941 222991) := ⟨b [747229,747235,1009385,1009399,1795841,1009411] (by decide +kernel)⟩
def u2062 : PLift (G 222991 223051) := ⟨b [1009423,1533727,2058017,747307,747325,1009481] (by decide +kernel)⟩
def u2063 : PLift (G 223051 223129) := ⟨b [1009483,747349,1009495,2058095,1009531,1533823] (by decide +kernel)⟩
def u2064 : PLift (G 223129 223219) := ⟨b [5203865,747421,3106735,1009639,1796075,1009649] (by decide +kernel)⟩
def u2065 : PLift (G 223219 223259) := ⟨b [747507,747517,1796105,747531,1533967,747541] (by decide +kernel)⟩
def u2066 : PLift (G 223259 223313) := ⟨b [747547,1533993,747565,747571,747579,1009735] (by decide +kernel)⟩
def u2067 : PLift (G 223313 223367) := ⟨b [1009745,3631191,747619,1009769,747627,1009793] (by decide +kernel)⟩
def u2068 : PLift (G 223367 223441) := ⟨b [1534087,2844821,747691,1534143,747717,3631311] (by decide +kernel)⟩
def u2069 : PLift (G 223441 223529) := ⟨b [4679889,1534183,747757,1009913,747781,3107091] (by decide +kernel)⟩
def u2070 : PLift (G 223529 223621) := ⟨b [1009961,1796407,747835,747837,1010009,747877] (by decide +kernel)⟩
def u2071 : PLift (G 223621 223697) := ⟨b [747909,1534353,747925,747955,2058687,2058689] (by decide +kernel)⟩
def u2072 : PLift (G 223697 223781) := ⟨b [1010129,1010143,748035,2058761,748045,1010191] (by decide +kernel)⟩
def u2073 : PLift (G 223781 223843) := ⟨b [748069,1534543,748117,1796695,1534557,1010273] (by decide +kernel)⟩
def u2074 : PLift (G 223843 223963) := ⟨b [1010275,4680297,1796767,3107503,3893937,3107523] (by decide +kernel)⟩
def u2075 : PLift (G 223963 224041) := ⟨b [3107547,3631841,1010431,748299,748315,1010465] (by decide +kernel)⟩
def u2076 : PLift (G 224041 224113) := ⟨b [7564073,1010479,1010489,1010501,1796935,1796965] (by decide +kernel)⟩
def u2077 : PLift (G 224113 224177) := ⟨b [2845553,1010561,748419,748437,1010585,1797035] (by decide +kernel)⟩
def u2078 : PLift (G 224177 224239) := ⟨b [1010609,1534917,1010633,2059217,3107805,2845673] (by decide +kernel)⟩
def u2079 : PLift (G 224239 224303) := ⟨b [1797103,2845691,748549,748555,1797155,1010731] (by decide +kernel)⟩
def u2080 : PLift (G 224303 224363) := ⟨b [1535023,748597,748605,1535047,2059359,1010791] (by decide +kernel)⟩
def u2081 : PLift (G 224363 224461) := ⟨b [748651,8350865,1535143,748717,748731,5205185] (by decide +kernel)⟩
def u2082 : PLift (G 224461 224527) := ⟨b [1797325,748755,2845913,748779,748789,1010945] (by decide +kernel)⟩
def u2083 : PLift (G 224527 224611) := ⟨b [1535247,748851,3632441,748867,3108175,748891] (by decide +kernel)⟩
def u2084 : PLift (G 224611 224683) := ⟨b [1011043,1535337,6253941,1011065,748957,748965] (by decide +kernel)⟩
def u2085 : PLift (G 224683 224743) := ⟨b [1011115,748987,2059719,749005,1011161,3108321] (by decide +kernel)⟩
def u2086 : PLift (G 224743 224863) := ⟨b [1011175,3632631,1797635,749085,749101,4681279] (by decide +kernel)⟩
def u2087 : PLift (G 224863 224911) := ⟨b [1011295,2846309,2059889,749179,1011329,749197] (by decide +kernel)⟩
def u2088 : PLift (G 224911 224977) := ⟨b [1011343,1011353,2059937,749235,4681399,1011401] (by decide +kernel)⟩
def u2089 : PLift (G 224977 225077) := ⟨b [1535697,1535713,2846463,749325,749349,749355] (by decide +kernel)⟩
def u2090 : PLift (G 225077 225143) := ⟨b [749365,1011511,1011521,1797973,3108703,749421] (by decide +kernel)⟩
def u2091 : PLift (G 225143 225217) := ⟨b [1535863,749437,749445,1011593,1011595,1535887] (by decide +kernel)⟩
def u2092 : PLift (G 225217 225263) := ⟨b [1535937,749509,1011655,749515,5205977,1011689] (by decide +kernel)⟩
def u2093 : PLift (G 225263 225343) := ⟨b [1535983,1536007,11497481,749587,749595,749629] (by decide +kernel)⟩
def u2094 : PLift (G 225343 225383) := ⟨b [1011775,1536067,749637,1011785,749659,749661] (by decide +kernel)⟩
def u2095 : PLift (G 225383 225493) := ⟨b [1536103,749715,3633303,1536177,749749,2060487] (by decide +kernel)⟩
def u2096 : PLift (G 225493 225529) := ⟨b [749781,2846939,1536223,749797,1011955,1536247] (by decide +kernel)⟩
def u2097 : PLift (G 225529 225613) := ⟨b [3109113,1012001,749869,1012015,2060609,749899] (by decide +kernel)⟩
def u2098 : PLift (G 225613 225689) := ⟨b [1536333,1012051,749917,749925,6254983,749971] (by decide +kernel)⟩
def u2099 : PLift (G 225689 225767) := ⟨b [1012121,1536417,4682169,3109317,750037,1798615] (by decide +kernel)⟩
def u2100 : PLift (G 225767 225829) := ⟨b [1536487,2060777,750067,750069,1012241,1012253] (by decide +kernel)⟩
def u2101 : PLift (G 225829 225931) := ⟨b [1798693,3109423,2060867,1798735,2060897,1012351] (by decide +kernel)⟩
def u2102 : PLift (G 225931 225983) := ⟨b [750219,750229,1012375,750237,3109545,1012409] (by decide +kernel)⟩
def u2103 : PLift (G 225983 226063) := ⟨b [1536703,3896005,1012433,1536727,750301,750315] (by decide +kernel)⟩
def u2104 : PLift (G 226063 226133) := ⟨b [1536783,1798951,750387,1536823,750411,4682577] (by decide +kernel)⟩
def u2105 : PLift (G 226133 226201) := ⟨b [750421,750429,1012601,1536903,750477,2061207] (by decide +kernel)⟩
def u2106 : PLift (G 226201 226307) := ⟨b [2061209,1012649,1012663,1012673,1536987,750571] (by decide +kernel)⟩
def u2107 : PLift (G 226307 226381) := ⟨b [750595,1012745,1012769,750645,1537087,750667] (by decide +kernel)⟩
def u2108 : PLift (G 226381 226453) := ⟨b [750669,750685,1012841,750715,1012865,1799315] (by decide +kernel)⟩
def u2109 : PLift (G 226453 226547) := ⟨b [750741,1537183,1012915,1537207,4682959,2061539] (by decide +kernel)⟩
def u2110 : PLift (G 226547 226621) := ⟨b [750835,4945141,1012985,750859,1013033,2061617] (by decide +kernel)⟩
def u2111 : PLift (G 226621 226663) := ⟨b [2061629,3634503,750925,750931,1013081,2848097] (by decide +kernel)⟩
def u2112 : PLift (G 226663 226769) := ⟨b [1013095,750957,750979,1013129,751029,1537473] (by decide +kernel)⟩
def u2113 : PLift (G 226769 226817) := ⟨b [1013201,1537497,1013215,751077,3110383,1537533] (by decide +kernel)⟩
def u2114 : PLift (G 226817 226903) := ⟨b [1013249,2848259,2061831,751131,3634743,751189] (by decide +kernel)⟩
def u2115 : PLift (G 226903 227011) := ⟨b [1013335,751195,1013345,1013369,1537663,2061999] (by decide +kernel)⟩
def u2116 : PLift (G 227011 227111) := ⟨b [1013443,751315,751341,1799945,3634961,751381] (by decide +kernel)⟩
def u2117 : PLift (G 227111 227167) := ⟨b [3110695,1537833,1013563,751435,1013585,2062167] (by decide +kernel)⟩
def u2118 : PLift (G 227167 227231) := ⟨b [1013599,1013609,751477,1013623,1537927,1800083] (by decide +kernel)⟩
def u2119 : PLift (G 227231 227299) := ⟨b [2062239,1537953,1013683,2848697,751555,2062289] (by decide +kernel)⟩
def u2120 : PLift (G 227299 227393) := ⟨b [751587,1538023,751651,3110955,2848817,751675] (by decide +kernel)⟩
def u2121 : PLift (G 227393 227459) := ⟨b [1013825,2062407,1013839,751707,1013863,751741] (by decide +kernel)⟩
def u2122 : PLift (G 227459 227501) := ⟨b [751747,1538187,4683919,4159633,1013921,2848937] (by decide +kernel)⟩
def u2123 : PLift (G 227501 227567) := ⟨b [1013933,3635391,751819,751821,1013969,1800425] (by decide +kernel)⟩
def u2124 : PLift (G 227567 227609) := ⟨b [1538287,2062577,1800445,1538313,751885,751891] (by decide +kernel)⟩
def u2125 : PLift (G 227609 227663) := ⟨b [1014041,751899,751915,751917,751939,751941] (by decide +kernel)⟩
def u2126 : PLift (G 227663 227729) := ⟨b [1538383,1800535,751981,751987,751995,1014151] (by decide +kernel)⟩
def u2127 : PLift (G 227729 227869) := ⟨b [1014161,1014175,752077,752085,752115,1014281] (by decide +kernel)⟩
def u2128 : PLift (G 227869 227989) := ⟨b [752157,1014305,752181,752235,3111535,1538697] (by decide +kernel)⟩
def u2129 : PLift (G 227989 228077) := ⟨b [752277,1014425,752301,1538743,3111633,752349] (by decide +kernel)⟩
def u2130 : PLift (G 228077 228139) := ⟨b [752365,1538817,1014535,1014545,1538847,752419] (by decide +kernel)⟩
def u2131 : PLift (G 228139 228223) := ⟨b [752427,752469,752485,1014631,1538923,1014643] (by decide +kernel)⟩
def u2132 : PLift (G 228223 228301) := ⟨b [1538943,1014665,752539,1014689,1014713,752587] (by decide +kernel)⟩
def u2133 : PLift (G 228301 228353) := ⟨b [1801165,752595,3636183,752619,2849777,752629] (by decide +kernel)⟩
def u2134 : PLift (G 228353 228427) := ⟨b [1014785,5209095,1539103,2063417,752707,752709] (by decide +kernel)⟩
def u2135 : PLift (G 228427 228479) := ⟨b [752715,752731,752739,1539177,752749,1801333] (by decide +kernel)⟩
def u2136 : PLift (G 228479 228539) := ⟨b [3112063,752797,1014943,752805,1014953,1014955] (by decide +kernel)⟩
def u2137 : PLift (G 228539 228601) := ⟨b [752827,1014991,1539297,752869,752875,1015025] (by decide +kernel)⟩
def u2138 : PLift (G 228601 228677) := ⟨b [3112185,1801475,1015049,1015051,1539357,1539367] (by decide +kernel)⟩
def u2139 : PLift (G 228677 228751) := ⟨b [752965,752995,1801577,753019,753021,1015169] (by decide +kernel)⟩
def u2140 : PLift (G 228751 228829) := ⟨b [1015183,753045,753061,2850233,753085,1015231] (by decide +kernel)⟩
def u2141 : PLift (G 228829 228881) := ⟨b [753117,7044585,1015279,753141,2063867,753157] (by decide +kernel)⟩
def u2142 : PLift (G 228881 228923) := ⟨b [1015313,753171,1539607,3112485,3112495,1539633] (by decide +kernel)⟩
def u2143 : PLift (G 228923 228989) := ⟨b [753211,1015361,1015385,3112543,2063969,1539703] (by decide +kernel)⟩
def u2144 : PLift (G 228989 229123) := ⟨b [753277,753291,753315,753325,3899097,753381] (by decide +kernel)⟩
def u2145 : PLift (G 229123 229171) := ⟨b [753411,1539847,753421,753427,4161313,753445] (by decide +kernel)⟩
def u2146 : PLift (G 229171 229223) := ⟨b [753459,753469,753477,3112783,753501,1015649] (by decide +kernel)⟩
def u2147 : PLift (G 229223 229267) := ⟨b [1539943,1802101,1539967,2064257,753541,753549] (by decide +kernel)⟩
def u2148 : PLift (G 229267 229373) := ⟨b [1015699,753571,2064317,6258633,1540063,5996519] (by decide +kernel)⟩
def u2149 : PLift (G 229373 229433) := ⟨b [753661,1540113,2064407,753691,1015841,1540143] (by decide +kernel)⟩
def u2150 : PLift (G 229433 229519) := ⟨b [1015865,753747,753757,1540207,753787,1015939] (by decide +kernel)⟩
def u2151 : PLift (G 229519 229583) := ⟨b [1015951,1015961,753835,1802413,1015985,2064569] (by decide +kernel)⟩
def u2152 : PLift (G 229583 229631) := ⟨b [2064591,753877,1802455,1016033,753901,753915] (by decide +kernel)⟩
def u2153 : PLift (G 229631 229703) := ⟨b [4686079,753925,1016071,9142577,753981,1016131] (by decide +kernel)⟩
def u2154 : PLift (G 229703 229753) := ⟨b [1540423,3375439,754005,1540447,754027,3113335] (by decide +kernel)⟩
def u2155 : PLift (G 229753 229781) := ⟨b [3113337,1802623,754051,1016201,3375499,1540497] (by decide +kernel)⟩
def u2156 : PLift (G 229781 229847) := ⟨b [754069,3113383,2064821,754107,2064845,1016273] (by decide +kernel)⟩
def u2157 : PLift (G 229847 229949) := ⟨b [1540567,6259161,1540617,1016335,1016369,754227] (by decide +kernel)⟩
def u2158 : PLift (G 229949 230017) := ⟨b [754237,1016393,3899979,754267,754269,754291] (by decide +kernel)⟩
def u2159 : PLift (G 230017 230089) := ⟨b [1540737,3113631,754347,1540783,754365,1016513] (by decide +kernel)⟩
def u2160 : PLift (G 230089 230143) := ⟨b [3637961,4948693,1540827,754405,754411,2065145] (by decide +kernel)⟩
def u2161 : PLift (G 230143 230227) := ⟨b [1016575,2065157,754477,754491,754501,1803085] (by decide +kernel)⟩
def u2162 : PLift (G 230227 230291) := ⟨b [2065235,2065241,1803103,1540977,1016705,3113865] (by decide +kernel)⟩
def u2163 : PLift (G 230291 230341) := ⟨b [754579,1541023,754597,1803175,1541047,754627] (by decide +kernel)⟩
def u2164 : PLift (G 230341 230389) := ⟨b [1803205,2851793,754645,1016801,1016815,754675] (by decide +kernel)⟩
def u2165 : PLift (G 230389 230471) := ⟨b [1803253,1016825,1016863,3114033,754741,754755] (by decide +kernel)⟩
def u2166 : PLift (G 230471 230561) := ⟨b [5211207,1803343,754789,1541227,2851979,1016983] (by decide +kernel)⟩
def u2167 : PLift (G 230561 230653) := ⟨b [1803425,1016995,1541287,754885,754899,1803511] (by decide +kernel)⟩
def u2168 : PLift (G 230653 230743) := ⟨b [754941,1541383,754971,754981,1017151,1017161] (by decide +kernel)⟩
def u2169 : PLift (G 230743 230807) := ⟨b [1541463,3638633,1017199,755059,1541493,755067] (by decide +kernel)⟩
def u2170 : PLift (G 230807 230863) := ⟨b [3114391,755107,755115,1541553,1017281,755149] (by decide +kernel)⟩
def u2171 : PLift (G 230863 230941) := ⟨b [1017295,1017305,2852331,5735953,755221,755227] (by decide +kernel)⟩
def u2172 : PLift (G 230941 231017) := ⟨b [755229,3900975,1017401,1541697,3638871,4687449] (by decide +kernel)⟩
def u2173 : PLift (G 231017 231079) := ⟨b [1017449,755307,1017463,1017473,755341,1541787] (by decide +kernel)⟩
def u2174 : PLift (G 231079 231223) := ⟨b [1017511,755395,755397,755419,4687617,755485] (by decide +kernel)⟩
def u2175 : PLift (G 231223 231293) := ⟨b [1017655,2066249,755557,1804135,1541997,3639161] (by decide +kernel)⟩
def u2176 : PLift (G 231293 231349) := ⟨b [755581,755587,755605,1542043,2852771,755635] (by decide +kernel)⟩
def u2177 : PLift (G 231349 231431) := ⟨b [2852789,2066367,1017799,755667,2066417,755707] (by decide +kernel)⟩
def u2178 : PLift (G 231431 231481) := ⟨b [2066439,1542153,755731,755749,1804327,4687927] (by decide +kernel)⟩
def u2179 : PLift (G 231481 231551) := ⟨b [2066489,755781,1542223,4687977,755821,755835] (by decide +kernel)⟩
def u2180 : PLift (G 231551 231607) := ⟨b [3115135,1017991,755851,1018003,755877,2066607] (by decide +kernel)⟩
def u2181 : PLift (G 231607 231677) := ⟨b [1018039,1804475,1542333,1804495,1018075,1804525] (by decide +kernel)⟩
def u2182 : PLift (G 231677 231809) := ⟨b [755965,1018133,1804573,3115303,756067,1018231] (by decide +kernel)⟩
def u2183 : PLift (G 231809 231859) := ⟨b [1018241,1018253,1018255,1804691,3115423,5212577] (by decide +kernel)⟩
def u2184 : PLift (G 231859 231923) := ⟨b [756147,1018303,756165,756181,2066909,2066927] (by decide +kernel)⟩
def u2185 : PLift (G 231923 232007) := ⟨b [756211,1018375,756235,7834137,1018399,756291] (by decide +kernel)⟩
def u2186 : PLift (G 232007 232081) := ⟨b [1542727,756301,1018481,1018483,1018505,2067087] (by decide +kernel)⟩
def u2187 : PLift (G 232081 232153) := ⟨b [3902097,756379,1542823,756397,756405,3115713] (by decide +kernel)⟩
def u2188 : PLift (G 232153 232259) := ⟨b [1542873,1018603,756475,756477,1018639,1018649] (by decide +kernel)⟩
def u2189 : PLift (G 232259 232367) := ⟨b [756547,1018735,756595,1543053,756645,1018795] (by decide +kernel)⟩
def u2190 : PLift (G 232367 232433) := ⟨b [1543087,756669,3115975,1018841,1018843,1543137] (by decide +kernel)⟩
def u2191 : PLift (G 232433 232499) := ⟨b [1018865,2067447,756739,1018889,756747,1543207] (by decide +kernel)⟩
def u2192 : PLift (G 232499 232591) := ⟨b [756787,2853953,756811,756837,1543287,756859] (by decide +kernel)⟩
def u2193 : PLift (G 232591 232663) := ⟨b [1805455,756885,1543327,1805485,1543353,756931] (by decide +kernel)⟩
def u2194 : PLift (G 232663 232741) := ⟨b [1019095,1805533,3640553,1019131,756997,1019143] (by decide +kernel)⟩
def u2195 : PLift (G 232741 232819) := ⟨b [757029,3902767,2067761,1543497,5999969,757099] (by decide +kernel)⟩
def u2196 : PLift (G 232819 232877) := ⟨b [757107,1543543,1543567,757141,3640733,2067879] (by decide +kernel)⟩
def u2197 : PLift (G 232877 232961) := ⟨b [757165,757179,757189,757195,2067927,1019369] (by decide +kernel)⟩
def u2198 : PLift (G 232961 233083) := ⟨b [3378689,1019395,757275,757309,757357,1805935] (by decide +kernel)⟩
def u2199 : PLift (G 233083 233161) := ⟨b [757371,2068121,1019549,757429,1019575,3116743] (by decide +kernel)⟩
def u2200 : PLift (G 233161 233239) := ⟨b [2068169,757461,1543903,1019633,757509,3641103] (by decide +kernel)⟩
def u2201 : PLift (G 233239 233323) := ⟨b [1019671,757539,1806131,2068287,757581,1019729] (by decide +kernel)⟩
def u2202 : PLift (G 233323 233357) := ⟨b [757611,1544047,2068337,2068349,757635,2854793] (by decide +kernel)⟩
def u2203 : PLift (G 233357 233437) := ⟨b [757645,757659,1019839,1019849,757707,2068431] (by decide +kernel)⟩
def u2204 : PLift (G 233437 233557) := ⟨b [1544157,757765,1019921,757797,757837,1019983] (by decide +kernel)⟩
def u2205 : PLift (G 233557 233641) := ⟨b [757845,3641463,1020031,1020041,2855057,757909] (by decide +kernel)⟩
def u2206 : PLift (G 233641 233693) := ⟨b [4690089,1544383,757957,757971,1544407,4690137] (by decide +kernel)⟩
def u2207 : PLift (G 233693 233837) := ⟨b [757981,2855153,1020175,758035,3117343,1020209] (by decide +kernel)⟩
def u2208 : PLift (G 233837 233917) := ⟨b [758125,758139,758149,2068887,4690329,1806775] (by decide +kernel)⟩
def u2209 : PLift (G 233917 233983) := ⟨b [1806781,1020353,2068931,758227,9146837,1020401] (by decide +kernel)⟩
def u2210 : PLift (G 233983 234083) := ⟨b [1020415,1020425,2069015,758317,1020475,1020499] (by decide +kernel)⟩
def u2211 : PLift (G 234083 234149) := ⟨b [758371,1806953,1020535,3904137,758419,758427] (by decide +kernel)⟩
def u2212 : PLift (G 234149 234193) := ⟨b [758437,1020593,1544887,758469,758475,6001359] (by decide +kernel)⟩
def u2213 : PLift (G 234193 234259) := ⟨b [1544913,758485,758491,758499,1544937,3117823] (by decide +kernel)⟩
def u2214 : PLift (G 234259 234319) := ⟨b [758547,1807135,1807145,1545007,758581,758605] (by decide +kernel)⟩
def u2215 : PLift (G 234319 234383) := ⟨b [1807183,758611,758619,758629,1020775,3117945] (by decide +kernel)⟩
def u2216 : PLift (G 234383 234473) := ⟨b [1545103,5215167,1545177,758749,1545183,758755] (by decide +kernel)⟩
def u2217 : PLift (G 234473 234541) := ⟨b [1020905,2855939,2069519,1545247,4690977,758827] (by decide +kernel)⟩
def u2218 : PLift (G 234541 234613) := ⟨b [1807405,1545267,1021003,758875,758877,2069607] (by decide +kernel)⟩
def u2219 : PLift (G 234613 234713) := ⟨b [1807477,758917,758941,758947,4166833,1545403] (by decide +kernel)⟩
def u2220 : PLift (G 234713 234769) := ⟨b [1021145,3642593,1807591,1545453,1545463,759037] (by decide +kernel)⟩
def u2221 : PLift (G 234769 234811) := ⟨b [2069777,1807645,3642663,1021231,759091,1021241] (by decide +kernel)⟩
def u2222 : PLift (G 234811 234893) := ⟨b [759099,1021265,1021279,759139,1545583,759157] (by decide +kernel)⟩
def u2223 : PLift (G 234893 234961) := ⟨b [759181,2069915,759205,1021363,759235,2069967] (by decide +kernel)⟩
def u2224 : PLift (G 234961 235007) := ⟨b [2069969,1545687,1021409,2856419,759277,759291] (by decide +kernel)⟩
def u2225 : PLift (G 235007 235069) := ⟨b [1545727,3642881,759301,759331,759339,2856497] (by decide +kernel)⟩
def u2226 : PLift (G 235069 235171) := ⟨b [759357,759379,759387,1021543,1545837,1021591] (by decide +kernel)⟩
def u2227 : PLift (G 235171 235241) := ⟨b [759459,1545897,759469,5215935,759499,1021663] (by decide +kernel)⟩
def u2228 : PLift (G 235241 235337) := ⟨b [1021673,759531,1545993,1021721,759595,759597] (by decide +kernel)⟩
def u2229 : PLift (G 235337 235447) := ⟨b [1021769,759637,3118953,759685,2070447,3119025] (by decide +kernel)⟩
def u2230 : PLift (G 235447 235523) := ⟨b [1021879,1021915,3643361,759781,1546233,3643391] (by decide +kernel)⟩
def u2231 : PLift (G 235523 235591) := ⟨b [759811,1546257,759829,1021985,2070567,1022009] (by decide +kernel)⟩
def u2232 : PLift (G 235591 235673) := ⟨b [1022023,1022033,1546327,2857061,1022093,1546383] (by decide +kernel)⟩
def u2233 : PLift (G 235673 235783) := ⟨b [1022105,3119263,759987,760011,5478627,4692199] (by decide +kernel)⟩
def u2234 : PLift (G 235783 235849) := ⟨b [1808647,760075,760077,1022225,760099,760101] (by decide +kernel)⟩
def u2235 : PLift (G 235849 235919) := ⟨b [2070857,3119455,760165,1022321,1022323,760189] (by decide +kernel)⟩
def u2236 : PLift (G 235919 236017) := ⟨b [3643791,1546647,1808815,1546687,760267,760285] (by decide +kernel)⟩
def u2237 : PLift (G 236017 236087) := ⟨b [1546737,760309,760341,1546783,760357,760365] (by decide +kernel)⟩
def u2238 : PLift (G 236087 236167) := ⟨b [1546807,1022539,2071119,1022561,1022575,1022585] (by decide +kernel)⟩
def u2239 : PLift (G 236167 236287) := ⟨b [1022599,1546927,6003377,760507,2071239,760549] (by decide +kernel)⟩
def u2240 : PLift (G 236287 236339) := ⟨b [1022719,1547013,1022729,1022755,3644201,760621] (by decide +kernel)⟩
def u2241 : PLift (G 236339 236429) := ⟨b [760627,2857817,760669,760675,2071407,1022839] (by decide +kernel)⟩
def u2242 : PLift (G 236429 236503) := ⟨b [760717,2071457,760749,3120055,760765,1022911] (by decide +kernel)⟩
def u2243 : PLift (G 236503 236573) := ⟨b [1022935,760795,5217255,1022959,760837,760851] (by decide +kernel)⟩
def u2244 : PLift (G 236573 236681) := ⟨b [760861,1023041,760915,3644513,1547373,2858099] (by decide +kernel)⟩
def u2245 : PLift (G 236681 236729) := ⟨b [1023113,760987,760989,760995,1547433,761011] (by decide +kernel)⟩
def u2246 : PLift (G 236729 236783) := ⟨b [1023161,4693185,761037,1809635,1809637,761067] (by decide +kernel)⟩
def u2247 : PLift (G 236783 236881) := ⟨b [2071791,1547527,761101,761155,761157,3120463] (by decide +kernel)⟩
def u2248 : PLift (G 236881 236947) := ⟨b [3644753,761179,761181,1023329,761197,761205] (by decide +kernel)⟩
def u2249 : PLift (G 236947 237043) := ⟨b [1023379,761269,1023415,1023425,761299,761307] (by decide +kernel)⟩
def u2250 : PLift (G 237043 237091) := ⟨b [1023475,761341,1023499,2072079,4169233,1023521] (by decide +kernel)⟩
def u2251 : PLift (G 237091 237163) := ⟨b [1023523,1023569,1547863,1023583,761445,1023593] (by decide +kernel)⟩
def u2252 : PLift (G 237163 237257) := ⟨b [761451,761461,761467,761491,1547937,1023665] (by decide +kernel)⟩
def u2253 : PLift (G 237257 237313) := ⟨b [1023689,1810135,1547997,761571,2072295,761589] (by decide +kernel)⟩
def u2254 : PLift (G 237313 237379) := ⟨b [1548033,1810183,761619,1023775,3645233,761661] (by decide +kernel)⟩
def u2255 : PLift (G 237379 237547) := ⟨b [1023811,1023833,3120993,761755,1548207,761797] (by decide +kernel)⟩
def u2256 : PLift (G 237547 237631) := ⟨b [1023979,761851,761859,761869,1810471,2072627] (by decide +kernel)⟩
def u2257 : PLift (G 237631 237707) := ⟨b [1024063,2859113,761971,1024121,761979,1024133] (by decide +kernel)⟩
def u2258 : PLift (G 237707 237781) := ⟨b [761995,762021,1024169,762037,762051,1548487] (by decide +kernel)⟩
def u2259 : PLift (G 237781 237877) := ⟨b [762069,2072799,762109,762139,1024289,3645731] (by decide +kernel)⟩
def u2260 : PLift (G 237877 237967) := ⟨b [762165,1024315,762189,2072919,1024361,2072967] (by decide +kernel)⟩
def u2261 : PLift (G 237967 238009) := ⟨b [1548687,1810835,1810837,1024409,762285,1024433] (by decide +kernel)⟩
def u2262 : PLift (G 238009 238081) := ⟨b [3121593,762307,4694479,762325,1810903,2073087] (by decide +kernel)⟩
def u2263 : PLift (G 238081 238151) := ⟨b [6005249,762381,762387,1548823,762397,3121725] (by decide +kernel)⟩
def u2264 : PLift (G 238151 238201) := ⟨b [2073159,762445,1024591,762451,2859611,762469] (by decide +kernel)⟩
def u2265 : PLift (G 238201 238247) := ⟨b [3908217,1548927,1548933,1548943,762517,1811101] (by decide +kernel)⟩
def u2266 : PLift (G 238247 238321) := ⟨b [1548967,762549,1548987,762579,762595,1024745] (by decide +kernel)⟩
def u2267 : PLift (G 238321 238373) := ⟨b [3646193,1811195,1024771,1024793,762651,3121953] (by decide +kernel)⟩
def u2268 : PLift (G 238373 238463) := ⟨b [762661,762685,1549137,3122007,3122023,1811315] (by decide +kernel)⟩
def u2269 : PLift (G 238463 238529) := ⟨b [1549183,1024903,1549197,1024913,762787,1811383] (by decide +kernel)⟩
def u2270 : PLift (G 238529 238639) := ⟨b [1024961,762819,762835,1549293,1025023,762915] (by decide +kernel)⟩
def u2271 : PLift (G 238639 238703) := ⟨b [1025071,1025081,1549377,1025105,7840857,762979] (by decide +kernel)⟩
def u2272 : PLift (G 238703 238759) := ⟨b [1549423,762997,763011,1549447,3122313,1025179] (by decide +kernel)⟩
def u2273 : PLift (G 238759 238841) := ⟨b [1811623,763069,763077,2073809,763117,763125] (by decide +kernel)⟩
def u2274 : PLift (G 238841 238897) := ⟨b [1025273,763141,763147,763165,1025311,763171] (by decide +kernel)⟩
def u2275 : PLift (G 238897 238967) := ⟨b [1549617,2073927,6268233,763227,1549663,763237] (by decide +kernel)⟩
def u2276 : PLift (G 238967 239069) := ⟨b [1549687,2073999,1549737,1025455,763315,1811917] (by decide +kernel)⟩
def u2277 : PLift (G 239069 239167) := ⟨b [763357,1025513,1549807,1025551,1549857,763435] (by decide +kernel)⟩
def u2278 : PLift (G 239167 239237) := ⟨b [1549887,763459,763467,1025633,3122815,1549953] (by decide +kernel)⟩
def u2279 : PLift (G 239237 239297) := ⟨b [763525,763531,763539,1025695,1025705,1025719] (by decide +kernel)⟩
def u2280 : PLift (G 239297 239387) := ⟨b [1025729,2074337,763621,763635,763645,1025815] (by decide +kernel)⟩
def u2281 : PLift (G 239387 239441) := ⟨b [763675,763677,1025849,1550143,763717,1812295] (by decide +kernel)⟩
def u2282 : PLift (G 239441 239531) := ⟨b [1025873,1812325,1025921,763797,3123105,2074535] (by decide +kernel)⟩
def u2283 : PLift (G 239531 239587) := ⟨b [763819,1025971,1550263,763845,1550287,763867] (by decide +kernel)⟩
def u2284 : PLift (G 239587 239671) := ⟨b [763875,1026029,763899,1550343,1026065,2074649] (by decide +kernel)⟩
def u2285 : PLift (G 239671 239737) := ⟨b [3385399,3123273,763987,4696159,3647585,764019] (by decide +kernel)⟩
def u2286 : PLift (G 239737 239831) := ⟨b [1550457,1026185,764067,1550503,764091,1550527] (by decide +kernel)⟩
def u2287 : PLift (G 239831 239879) := ⟨b [2074839,764131,1026281,1026283,2861297,1026305] (by decide +kernel)⟩
def u2288 : PLift (G 239879 239963) := ⟨b [5220615,2074901,3123513,764221,764235,764245] (by decide +kernel)⟩
def u2289 : PLift (G 239963 240041) := ⟨b [764251,1550697,2075007,2861447,764299,1026449] (by decide +kernel)⟩
def u2290 : PLift (G 240041 240089) := ⟨b [1026473,1026475,1550767,2075057,764347,1550793] (by decide +kernel)⟩
def u2291 : PLift (G 240089 240151) := ⟨b [1026521,1026533,2861549,1026545,764419,764427] (by decide +kernel)⟩
def u2292 : PLift (G 240151 240257) := ⟨b [2075159,2075177,764461,764485,764491,1026641] (by decide +kernel)⟩
def u2293 : PLift (G 240257 240319) := ⟨b [1026689,764547,1550983,1813135,764571,1551007] (by decide +kernel)⟩
def u2294 : PLift (G 240319 240379) := ⟨b [1026751,764629,764635,2861789,1026785,1813235] (by decide +kernel)⟩
def u2295 : PLift (G 240379 240491) := ⟨b [764667,1813285,2861873,764725,1026905,2075487] (by decide +kernel)⟩
def u2296 : PLift (G 240491 240587) := ⟨b [764779,1551223,764797,1813381,5221287,3124155] (by decide +kernel)⟩
def u2297 : PLift (G 240587 240641) := ⟨b [764875,1813453,2075607,1551327,1551343,1813495] (by decide +kernel)⟩
def u2298 : PLift (G 240641 240727) := ⟨b [1027073,764947,764965,764989,764995,3648591] (by decide +kernel)⟩
def u2299 : PLift (G 240727 240797) := ⟨b [1027159,765021,1027171,1551463,1027195,7842945] (by decide +kernel)⟩
def u2300 : PLift (G 240797 240869) := ⟨b [765085,1027243,765117,2075849,765141,1027291] (by decide +kernel)⟩
def u2301 : PLift (G 240869 240943) := ⟨b [765157,1027313,765171,765181,1813763,2862353] (by decide +kernel)⟩
def u2302 : PLift (G 240943 241027) := ⟨b [1027375,1027385,3124543,1027399,1551717,765301] (by decide +kernel)⟩
def u2303 : PLift (G 241027 241069) := ⟨b [765315,765325,1027481,765339,765349,1551787] (by decide +kernel)⟩
def u2304 : PLift (G 241069 241169) := ⟨b [765357,3124663,765381,765405,1551847,2076149] (by decide +kernel)⟩
def u2305 : PLift (G 241169 241253) := ⟨b [1027601,2076185,1027615,1551927,765517,3124833] (by decide +kernel)⟩
def u2306 : PLift (G 241253 241313) := ⟨b [765541,765547,765549,2076279,765579,1552023] (by decide +kernel)⟩
def u2307 : PLift (G 241313 241361) := ⟨b [1027745,3649193,1552047,3911349,1027769,1552063] (by decide +kernel)⟩
def u2308 : PLift (G 241361 241441) := ⟨b [1814225,765651,3649263,1552113,1027853,1814293] (by decide +kernel)⟩
def u2309 : PLift (G 241441 241513) := ⟨b [3125025,765741,1552183,765757,2076497,2076519] (by decide +kernel)⟩
def u2310 : PLift (G 241513 241567) := ⟨b [1552233,765805,1552257,1027975,3649431,5222297] (by decide +kernel)⟩
def u2311 : PLift (G 241567 241643) := ⟨b [1552287,765877,1814461,1028033,765891,1028071] (by decide +kernel)⟩
def u2312 : PLift (G 241643 241691) := ⟨b [765931,3125235,1552383,765955,2076687,1552407] (by decide +kernel)⟩
def u2313 : PLift (G 241691 241783) := ⟨b [765979,1028143,1552447,766027,2863211,766069] (by decide +kernel)⟩
def u2314 : PLift (G 241783 241847) := ⟨b [1552503,1028225,1028239,766099,1028249,1552543] (by decide +kernel)⟩
def u2315 : PLift (G 241847 241903) := ⟨b [1552567,4960453,766155,2863313,766165,766171] (by decide +kernel)⟩
def u2316 : PLift (G 241903 241951) := ⟨b [1028335,766195,3649791,4698369,766219,766227] (by decide +kernel)⟩
def u2317 : PLift (G 241951 242009) := ⟨b [1028383,1028395,766261,766267,4698429,1552713] (by decide +kernel)⟩
def u2318 : PLift (G 242009 242101) := ⟨b [1028441,1028489,1028491,766357,1028515,766381] (by decide +kernel)⟩
def u2319 : PLift (G 242101 242173) := ⟨b [2077109,1814983,1028561,766435,2077169,1815035] (by decide +kernel)⟩
def u2320 : PLift (G 242173 242261) := ⟨b [766461,766485,3387929,766515,1552963,1552977] (by decide +kernel)⟩
def u2321 : PLift (G 242261 242371) := ⟨b [766549,1028705,2077287,766597,3912345,766645] (by decide +kernel)⟩
def u2322 : PLift (G 242371 242441) := ⟨b [766659,1553097,1028825,3125983,766701,766707] (by decide +kernel)⟩
def u2323 : PLift (G 242441 242483) := ⟨b [1815305,1553167,4698897,766741,1553187,1028911] (by decide +kernel)⟩
def u2324 : PLift (G 242483 242551) := ⟨b [766771,1028923,1815373,2077527,3912537,766821] (by decide +kernel)⟩
def u2325 : PLift (G 242551 242633) := ⟨b [1815415,3650463,766891,2864057,766909,766917] (by decide +kernel)⟩
def u2326 : PLift (G 242633 242689) := ⟨b [1029065,3126223,1029079,766947,1815541,1029113] (by decide +kernel)⟩
def u2327 : PLift (G 242689 242779) := ⟨b [3126273,1553433,1029161,767019,767035,767061] (by decide +kernel)⟩
def u2328 : PLift (G 242779 242863) := ⟨b [2864219,1029221,1815661,1553527,767101,767107] (by decide +kernel)⟩
def u2329 : PLift (G 242863 242927) := ⟨b [1029295,767155,1029305,1029319,1029343,767211] (by decide +kernel)⟩
def u2330 : PLift (G 242927 243073) := ⟨b [1553647,1029403,767277,2078007,767299,6272343] (by decide +kernel)⟩
def u2331 : PLift (G 243073 243121) := ⟨b [2078081,767365,767379,767389,767397,2078127] (by decide +kernel)⟩
def u2332 : PLift (G 243121 243197) := ⟨b [3650993,1029569,767437,1553877,1029593,1553887] (by decide +kernel)⟩
def u2333 : PLift (G 243197 243259) := ⟨b [767485,767491,1029641,767515,1029665,5223975] (by decide +kernel)⟩
def u2334 : PLift (G 243259 243391) := ⟨b [767547,1553983,1816165,4699759,1554063,1029799] (by decide +kernel)⟩
def u2335 : PLift (G 243391 243437) := ⟨b [1029823,1029833,767691,767709,3127015,1554153] (by decide +kernel)⟩
def u2336 : PLift (G 243437 243517) := ⟨b [767725,1029893,767757,1029905,3127063,1029919] (by decide +kernel)⟩
def u2337 : PLift (G 243517 243577) := ⟨b [767805,1816385,1554247,767821,767827,1554273] (by decide +kernel)⟩
def u2338 : PLift (G 243577 243631) := ⟨b [1554297,1030015,767875,767877,1554333,2078631] (by decide +kernel)⟩
def u2339 : PLift (G 243631 243703) := ⟨b [1816495,767931,1554367,2078679,2078681,1030133] (by decide +kernel)⟩
def u2340 : PLift (G 243703 243799) := ⟨b [1030135,767995,1816573,3651641,1816645,768075] (by decide +kernel)⟩
def u2341 : PLift (G 243799 243863) := ⟨b [1030231,1030241,768117,2078847,768139,1030289] (by decide +kernel)⟩
def u2342 : PLift (G 243863 243953) := ⟨b [1554583,1030303,4700337,3651783,768205,1030363] (by decide +kernel)⟩
def u2343 : PLift (G 243953 244033) := ⟨b [1030385,3651845,768277,1030435,2079017,2865461] (by decide +kernel)⟩
def u2344 : PLift (G 244033 244129) := ⟨b [1554753,768331,1554807,1816955,768397,1030553] (by decide +kernel)⟩
def u2345 : PLift (G 244129 244199) := ⟨b [3127713,3914157,2079155,1030589,1030591,1554897] (by decide +kernel)⟩
def u2346 : PLift (G 244199 244261) := ⟨b [2079207,1554937,3914235,768531,1554967,768541] (by decide +kernel)⟩
def u2347 : PLift (G 244261 244333) := ⟨b [3127845,3652163,1555017,2865741,1030735,1030745] (by decide +kernel)⟩
def u2348 : PLift (G 244333 244381) := ⟨b [768621,2079347,1030783,3914373,1555087,768667] (by decide +kernel)⟩
def u2349 : PLift (G 244381 244429) := ⟨b [3652253,2865833,1030831,768691,768699,1817287] (by decide +kernel)⟩
def u2350 : PLift (G 244429 244493) := ⟨b [1817293,768739,1030889,1555183,1817335,1030913] (by decide +kernel)⟩
def u2351 : PLift (G 244493 244567) := ⟨b [768781,768795,1817393,768835,1030985,7060305] (by decide +kernel)⟩
def u2352 : PLift (G 244567 244633) := ⟨b [1555287,1555303,768877,768885,1031035,768907] (by decide +kernel)⟩
def u2353 : PLift (G 244633 244691) := ⟨b [1555353,768925,1031071,768955,768957,1031119] (by decide +kernel)⟩
def u2354 : PLift (G 244691 244753) := ⟨b [2866131,1555423,1817575,4701169,769021,3914763] (by decide +kernel)⟩
def u2355 : PLift (G 244753 244841) := ⟨b [2866193,2079767,769069,769075,1555533,769125] (by decide +kernel)⟩
def u2356 : PLift (G 244841 244889) := ⟨b [1031273,1031275,769147,4701309,2866313,769165] (by decide +kernel)⟩
def u2357 : PLift (G 244889 244997) := ⟨b [1031321,1555617,1031333,769227,1555663,769245] (by decide +kernel)⟩
def u2358 : PLift (G 244997 245083) := ⟨b [769285,1817887,769317,1031465,2080047,1031503] (by decide +kernel)⟩
def u2359 : PLift (G 245083 245171) := ⟨b [769371,1555807,1031539,1031561,769419,769437] (by decide +kernel)⟩
def u2360 : PLift (G 245171 245257) := ⟨b [769459,769461,1031609,1555903,3915225,1031683] (by decide +kernel)⟩
def u2361 : PLift (G 245257 245317) := ⟨b [1555977,2866701,2080277,3128863,769579,769587] (by decide +kernel)⟩
def u2362 : PLift (G 245317 245411) := ⟨b [769605,1031753,769627,1556103,769677,1818271] (by decide +kernel)⟩
def u2363 : PLift (G 245411 245477) := ⟨b [769699,1031849,769707,769725,2080479,1556193] (by decide +kernel)⟩
def u2364 : PLift (G 245477 245533) := ⟨b [769765,769789,1031945,3915535,3915537,1031959] (by decide +kernel)⟩
def u2365 : PLift (G 245533 245621) := ⟨b [1818397,1031993,769851,1556307,3129175,2080601] (by decide +kernel)⟩
def u2366 : PLift (G 245621 245681) := ⟨b [769909,769915,769917,2080647,4702101,1032103] (by decide +kernel)⟩
def u2367 : PLift (G 245681 245747) := ⟨b [1032113,769971,2080719,3129303,770011,770029] (by decide +kernel)⟩
def u2368 : PLift (G 245747 245821) := ⟨b [770035,1032185,3653631,770059,1556503,770077] (by decide +kernel)⟩
def u2369 : PLift (G 245821 245899) := ⟨b [1818685,1032281,2867291,1032295,3915897,1032329] (by decide +kernel)⟩
def u2370 : PLift (G 245899 245981) := ⟨b [770187,770197,1032343,770229,770251,1556697] (by decide +kernel)⟩
def u2371 : PLift (G 245981 246073) := ⟨b [2867421,1556703,770277,770299,1032449,2081057] (by decide +kernel)⟩
def u2372 : PLift (G 246073 246151) := ⟨b [1556793,1556817,3129703,3129705,770419,770421] (by decide +kernel)⟩
def u2373 : PLift (G 246151 246209) := ⟨b [1032583,1556887,770461,770475,1556913,770491] (by decide +kernel)⟩
def u2374 : PLift (G 246209 246271) := ⟨b [1032641,1556937,1556943,3129825,1032679,770539] (by decide +kernel)⟩
def u2375 : PLift (G 246271 246343) := ⟨b [1032703,770565,3129873,770605,1032751,1032761] (by decide +kernel)⟩
def u2376 : PLift (G 246343 246439) := ⟨b [1032775,770637,2081369,770659,1032823,770691] (by decide +kernel)⟩
def u2377 : PLift (G 246439 246523) := ⟨b [1819303,770757,1032905,1032929,770797,1819375] (by decide +kernel)⟩
def u2378 : PLift (G 246523 246599) := ⟨b [770811,1557247,770827,770845,1033001,1557297] (by decide +kernel)⟩
def u2379 : PLift (G 246599 246643) := ⟨b [3130183,1557327,770899,770901,1557357,1033073] (by decide +kernel)⟩
def u2380 : PLift (G 246643 246713) := ⟨b [770931,1819525,770971,1033121,770995,1819573] (by decide +kernel)⟩
def u2381 : PLift (G 246713 246787) := ⟨b [1033145,771019,5227475,2081777,771061,1819645] (by decide +kernel)⟩
def u2382 : PLift (G 246787 246833) := ⟨b [771075,4178953,771091,1033241,1033243,1557537] (by decide +kernel)⟩
def u2383 : PLift (G 246833 246919) := ⟨b [1033265,3654711,3654761,771187,1033339,1557633] (by decide +kernel)⟩
def u2384 : PLift (G 246919 246947) := ⟨b [1033351,771211,1033361,771219,1557657,771229] (by decide +kernel)⟩
def u2385 : PLift (G 246947 247067) := ⟨b [771235,771259,2868419,1033433,1557727,2082039] (by decide +kernel)⟩
def u2386 : PLift (G 247067 247183) := ⟨b [771355,771357,1033505,1557807,771387,1820005] (by decide +kernel)⟩
def u2387 : PLift (G 247183 247249) := ⟨b [1557903,1033625,2082209,1557943,771517,1033673] (by decide +kernel)⟩
def u2388 : PLift (G 247249 247339) := ⟨b [3130833,771547,1820143,771589,771597,1033769] (by decide +kernel)⟩
def u2389 : PLift (G 247339 247393) := ⟨b [1033771,3655215,771651,2082377,1820245,2082399] (by decide +kernel)⟩
def u2390 : PLift (G 247393 247463) := ⟨b [1558113,1033841,771709,1033865,3131023,771739] (by decide +kernel)⟩
def u2391 : PLift (G 247463 247553) := ⟨b [1558183,771789,1033951,1033961,1033963,771835] (by decide +kernel)⟩
def u2392 : PLift (G 247553 247609) := ⟨b [1033985,771867,1820455,1034033,771891,1558327] (by decide +kernel)⟩
def u2393 : PLift (G 247609 247693) := ⟨b [3655481,771901,1558353,1034081,1034083,771979] (by decide +kernel)⟩
def u2394 : PLift (G 247693 247759) := ⟨b [1558413,1034129,1820575,772005,3917745,772027] (by decide +kernel)⟩
def u2395 : PLift (G 247759 247813) := ⟨b [1820623,1034201,1034203,772069,3655671,772099] (by decide +kernel)⟩
def u2396 : PLift (G 247813 247889) := ⟨b [772101,772117,1558567,1034285,1558593,1034311] (by decide +kernel)⟩
def u2397 : PLift (G 247889 247991) := ⟨b [1034321,772189,1034345,1034371,1558663,772245] (by decide +kernel)⟩
def u2398 : PLift (G 247991 248041) := ⟨b [2082999,1558713,772285,1034431,772309,1034465] (by decide +kernel)⟩
def u2399 : PLift (G 248041 248089) := ⟨b [2083049,1820915,1034489,1558783,1034503,772365] (by decide +kernel)⟩
def u2400 : PLift (G 248089 248161) := ⟨b [3131673,772387,772405,2083127,1558857,1034573] (by decide +kernel)⟩
def u2401 : PLift (G 248161 248203) := ⟨b [5228897,1558887,1034609,1034611,772477,1034633] (by decide +kernel)⟩
def u2402 : PLift (G 248203 248293) := ⟨b [1558923,2083239,772531,1558977,772555,772579] (by decide +kernel)⟩
def u2403 : PLift (G 248293 248357) := ⟨b [1821157,1034731,772597,772605,772611,3131935] (by decide +kernel)⟩
def u2404 : PLift (G 248357 248441) := ⟨b [772645,1034803,772677,2083409,1559127,1034863] (by decide +kernel)⟩
def u2405 : PLift (G 248441 248509) := ⟨b [1034873,1559167,772749,1559193,772765,772771] (by decide +kernel)⟩
def u2406 : PLift (G 248509 248587) := ⟨b [772797,1559253,1034969,1559263,2083577,772867] (by decide +kernel)⟩
def u2407 : PLift (G 248587 248639) := ⟨b [772875,1559313,772885,1035041,772909,772915] (by decide +kernel)⟩
def u2408 : PLift (G 248639 248719) := ⟨b [4705087,6015809,1035089,772971,772989,772995] (by decide +kernel)⟩
def u2409 : PLift (G 248719 248783) := ⟨b [1035151,773011,1559457,773037,1035185,773067] (by decide +kernel)⟩
def u2410 : PLift (G 248783 248839) := ⟨b [1559503,773077,773085,773101,1821685,773115] (by decide +kernel)⟩
def u2411 : PLift (G 248839 248887) := ⟨b [1035271,773139,773149,773155,773157,2083887] (by decide +kernel)⟩
def u2412 : PLift (G 248887 248981) := ⟨b [1035319,773179,773181,1559623,773197,2083979] (by decide +kernel)⟩
def u2413 : PLift (G 248981 249089) := ⟨b [773269,773275,1035449,773325,773347,1035511] (by decide +kernel)⟩
def u2414 : PLift (G 249089 249133) := ⟨b [1035521,1559817,1821967,773395,1559847,1821995] (by decide +kernel)⟩
def u2415 : PLift (G 249133 249217) := ⟨b [773421,1559863,1822045,1035619,1035631,1035643] (by decide +kernel)⟩
def u2416 : PLift (G 249217 249311) := ⟨b [1559937,2870669,1035665,773541,1035689,1560007] (by decide +kernel)⟩
def u2417 : PLift (G 249311 249383) := ⟨b [7851487,773605,1035761,773629,1035799,1035809] (by decide +kernel)⟩
def u2418 : PLift (G 249383 249437) := ⟨b [1560103,773685,773707,1822285,773715,1560153] (by decide +kernel)⟩
def u2419 : PLift (G 249437 249503) := ⟨b [773725,1822303,1035881,1035895,1560217,1035931] (by decide +kernel)⟩
def u2420 : PLift (G 249503 249563) := ⟨b [1560223,773805,1035953,773821,773827,773829] (by decide +kernel)⟩
def u2421 : PLift (G 249563 249659) := ⟨b [773851,1036015,773877,1036025,1036039,1560367] (by decide +kernel)⟩
def u2422 : PLift (G 249659 249737) := ⟨b [773947,2084679,773965,1036135,2084729,1036159] (by decide +kernel)⟩
def u2423 : PLift (G 249737 249827) := ⟨b [1036169,774037,774051,774067,774085,774099] (by decide +kernel)⟩
def u2424 : PLift (G 249827 249871) := ⟨b [774115,1036265,1560573,1036289,774147,1560583] (by decide +kernel)⟩
def u2425 : PLift (G 249871 249967) := ⟨b [1036303,1036313,2084919,774211,1036375,774235] (by decide +kernel)⟩
def u2426 : PLift (G 249967 250000) := ⟨b [1036399,1822835,1560693,774277] (by decide +kernel)⟩

set_option maxHeartbeats 4000000 in
lemma cert : G 3 250000 :=
  (j (j (j (j (j (j (j (j (j (j (j u0.down u1.down) (j u2.down u3.down)) (j (j u4.down u5.down) (j u6.down (j u7.down u8.down)))) (j (j (j u9.down u10.down) (j u11.down u12.down)) (j (j u13.down u14.down) (j u15.down (j u16.down u17.down))))) (j (j (j (j u18.down u19.down) (j u20.down u21.down)) (j (j u22.down u23.down) (j u24.down (j u25.down u26.down)))) (j (j (j u27.down u28.down) (j u29.down (j u30.down u31.down))) (j (j u32.down u33.down) (j u34.down (j u35.down u36.down)))))) (j (j (j (j (j u37.down u38.down) (j u39.down u40.down)) (j (j u41.down u42.down) (j u43.down (j u44.down u45.down)))) (j (j (j u46.down u47.down) (j u48.down (j u49.down u50.down))) (j (j u51.down u52.down) (j u53.down (j u54.down u55.down))))) (j (j (j (j u56.down u57.down) (j u58.down u59.down)) (j (j u60.down u61.down) (j u62.down (j u63.down u64.down)))) (j (j (j u65.down u66.down) (j u67.down (j u68.down u69.down))) (j (j u70.down u71.down) (j u72.down (j u73.down u74.down))))))) (j (j (j (j (j (j u75.down u76.down) (j u77.down u78.down)) (j (j u79.down u80.down) (j u81.down (j u82.down u83.down)))) (j (j (j u84.down u85.down) (j u86.down (j u87.down u88.down))) (j (j u89.down u90.down) (j u91.down (j u92.down u93.down))))) (j (j (j (j u94.down u95.down) (j u96.down u97.down)) (j (j u98.down u99.down) (j u100.down (j u101.down u102.down)))) (j (j (j u103.down u104.down) (j u105.down (j u106.down u107.down))) (j (j u108.down u109.down) (j u110.down (j u111.down u112.down)))))) (j (j (j (j (j u113.down u114.down) (j u115.down u116.down)) (j (j u117.down u118.down) (j u119.down (j u120.down u121.down)))) (j (j (j u122.down u123.down) (j u124.down (j u125.down u126.down))) (j (j u127.down u128.down) (j u129.down (j u130.down u131.down))))) (j (j (j (j u132.down u133.down) (j u134.down u135.down)) (j (j u136.down u137.down) (j u138.down (j u139.down u140.down)))) (j (j (j u141.down u142.down) (j u143.down (j u144.down u145.down))) (j (j u146.down u147.down) (j u148.down (j u149.down u150.down)))))))) (j (j (j (j (j (j (j u151.down u152.down) (j u153.down u154.down)) (j (j u155.down u156.down) (j u157.down (j u158.down u159.down)))) (j (j (j u160.down u161.down) (j u162.down (j u163.down u164.down))) (j (j u165.down u166.down) (j u167.down (j u168.down u169.down))))) (j (j (j (j u170.down u171.down) (j u172.down u173.down)) (j (j u174.down u175.down) (j u176.down (j u177.down u178.down)))) (j (j (j u179.down u180.down) (j u181.down (j u182.down u183.down))) (j (j u184.down u185.down) (j u186.down (j u187.down u188.down)))))) (j (j (j (j (j u189.down u190.down) (j u191.down u192.down)) (j (j u193.down u194.down) (j u195.down (j u196.down u197.down)))) (j (j (j u198.down u199.down) (j u200.down (j u201.down u202.down))) (j (j u203.down u204.down) (j u205.down (j u206.down u207.down))))) (j (j (j (j u208.down u209.down) (j u210.down u211.down)) (j (j u212.down u213.down) (j u214.down (j u215.down u216.down)))) (j (j (j u217.down u218.down) (j u219.down (j u220.down u221.down))) (j (j u222.down u223.down) (j u224.down (j u225.down u226.down))))))) (j (j (j (j (j (j u227.down u228.down) (j u229.down u230.down)) (j (j u231.down u232.down) (j u233.down (j u234.down u235.down)))) (j (j (j u236.down u237.down) (j u238.down (j u239.down u240.down))) (j (j u241.down u242.down) (j u243.down (j u244.down u245.down))))) (j (j (j (j u246.down u247.down) (j u248.down u249.down)) (j (j u250.down u251.down) (j u252.down (j u253.down u254.down)))) (j (j (j u255.down u256.down) (j u257.down (j u258.down u259.down))) (j (j u260.down u261.down) (j u262.down (j u263.down u264.down)))))) (j (j (j (j (j u265.down u266.down) (j u267.down u268.down)) (j (j u269.down u270.down) (j u271.down (j u272.down u273.down)))) (j (j (j u274.down u275.down) (j u276.down (j u277.down u278.down))) (j (j u279.down u280.down) (j u281.down (j u282.down u283.down))))) (j (j (j (j u284.down u285.down) (j u286.down u287.down)) (j (j u288.down u289.down) (j u290.down (j u291.down u292.down)))) (j (j (j u293.down u294.down) (j u295.down (j u296.down u297.down))) (j (j u298.down u299.down) (j u300.down (j u301.down u302.down))))))))) (j (j (j (j (j (j (j (j u303.down u304.down) (j u305.down u306.down)) (j (j u307.down u308.down) (j u309.down (j u310.down u311.down)))) (j (j (j u312.down u313.down) (j u314.down u315.down)) (j (j u316.down u317.down) (j u318.down (j u319.down u320.down))))) (j (j (j (j u321.down u322.down) (j u323.down u324.down)) (j (j u325.down u326.down) (j u327.down (j u328.down u329.down)))) (j (j (j u330.down u331.down) (j u332.down (j u333.down u334.down))) (j (j u335.down u336.down) (j u337.down (j u338.down u339.down)))))) (j (j (j (j (j u340.down u341.down) (j u342.down u343.down)) (j (j u344.down u345.down) (j u346.down (j u347.down u348.down)))) (j (j (j u349.down u350.down) (j u351.down (j u352.down u353.down))) (j (j u354.down u355.down) (j u356.down (j u357.down u358.down))))) (j (j (j (j u359.down u360.down) (j u361.down u362.down)) (j (j u363.down u364.down) (j u365.down (j u366.down u367.down)))) (j (j (j u368.down u369.down) (j u370.down (j u371.down u372.down))) (j (j u373.down u374.down) (j u375.down (j u376.down u377.down))))))) (j (j (j (j (j (j u378.down u379.down) (j u380.down u381.down)) (j (j u382.down u383.down) (j u384.down (j u385.down u386.down)))) (j (j (j u387.down u388.down) (j u389.down (j u390.down u391.down))) (j (j u392.down u393.down) (j u394.down (j u395.down u396.down))))) (j (j (j (j u397.down u398.down) (j u399.down u400.down)) (j (j u401.down u402.down) (j u403.down (j u404.down u405.down)))) (j (j (j u406.down u407.down) (j u408.down (j u409.down u410.down))) (j (j u411.down u412.down) (j u413.down (j u414.down u415.down)))))) (j (j (j (j (j u416.down u417.down) (j u418.down u419.down)) (j (j u420.down u421.down) (j u422.down (j u423.down u424.down)))) (j (j (j u425.down u426.down) (j u427.down (j u428.down u429.down))) (j (j u430.down u431.down) (j u432.down (j u433.down u434.down))))) (j (j (j (j u435.down u436.down) (j u437.down u438.down)) (j (j u439.down u440.down) (j u441.down (j u442.down u443.down)))) (j (j (j u444.down u445.down) (j u446.down (j u447.down u448.down))) (j (j u449.down u450.down) (j u451.down (j u452.down u453.down)))))))) (j (j (j (j (j (j (j u454.down u455.down) (j u456.down u457.down)) (j (j u458.down u459.down) (j u460.down (j u461.down u462.down)))) (j (j (j u463.down u464.down) (j u465.down (j u466.down u467.down))) (j (j u468.down u469.down) (j u470.down (j u471.down u472.down))))) (j (j (j (j u473.down u474.down) (j u475.down u476.down)) (j (j u477.down u478.down) (j u479.down (j u480.down u481.down)))) (j (j (j u482.down u483.down) (j u484.down (j u485.down u486.down))) (j (j u487.down u488.down) (j u489.down (j u490.down u491.down)))))) (j (j (j (j (j u492.down u493.down) (j u494.down u495.down)) (j (j u496.down u497.down) (j u498.down (j u499.down u500.down)))) (j (j (j u501.down u502.down) (j u503.down (j u504.down u505.down))) (j (j u506.down u507.down) (j u508.down (j u509.down u510.down))))) (j (j (j (j u511.down u512.down) (j u513.down u514.down)) (j (j u515.down u516.down) (j u517.down (j u518.down u519.down)))) (j (j (j u520.down u521.down) (j u522.down (j u523.down u524.down))) (j (j u525.down u526.down) (j u527.down (j u528.down u529.down))))))) (j (j (j (j (j (j u530.down u531.down) (j u532.down u533.down)) (j (j u534.down u535.down) (j u536.down (j u537.down u538.down)))) (j (j (j u539.down u540.down) (j u541.down (j u542.down u543.down))) (j (j u544.down u545.down) (j u546.down (j u547.down u548.down))))) (j (j (j (j u549.down u550.down) (j u551.down u552.down)) (j (j u553.down u554.down) (j u555.down (j u556.down u557.down)))) (j (j (j u558.down u559.down) (j u560.down (j u561.down u562.down))) (j (j u563.down u564.down) (j u565.down (j u566.down u567.down)))))) (j (j (j (j (j u568.down u569.down) (j u570.down u571.down)) (j (j u572.down u573.down) (j u574.down (j u575.down u576.down)))) (j (j (j u577.down u578.down) (j u579.down (j u580.down u581.down))) (j (j u582.down u583.down) (j u584.down (j u585.down u586.down))))) (j (j (j (j u587.down u588.down) (j u589.down u590.down)) (j (j u591.down u592.down) (j u593.down (j u594.down u595.down)))) (j (j (j u596.down u597.down) (j u598.down (j u599.down u600.down))) (j (j u601.down u602.down) (j u603.down (j u604.down u605.down)))))))))) (j (j (j (j (j (j (j (j (j u606.down u607.down) (j u608.down u609.down)) (j (j u610.down u611.down) (j u612.down (j u613.down u614.down)))) (j (j (j u615.down u616.down) (j u617.down u618.down)) (j (j u619.down u620.down) (j u621.down (j u622.down u623.down))))) (j (j (j (j u624.down u625.down) (j u626.down u627.down)) (j (j u628.down u629.down) (j u630.down (j u631.down u632.down)))) (j (j (j u633.down u634.down) (j u635.down (j u636.down u637.down))) (j (j u638.down u639.down) (j u640.down (j u641.down u642.down)))))) (j (j (j (j (j u643.down u644.down) (j u645.down u646.down)) (j (j u647.down u648.down) (j u649.down (j u650.down u651.down)))) (j (j (j u652.down u653.down) (j u654.down (j u655.down u656.down))) (j (j u657.down u658.down) (j u659.down (j u660.down u661.down))))) (j (j (j (j u662.down u663.down) (j u664.down u665.down)) (j (j u666.down u667.down) (j u668.down (j u669.down u670.down)))) (j (j (j u671.down u672.down) (j u673.down (j u674.down u675.down))) (j (j u676.down u677.down) (j u678.down (j u679.down u680.down))))))) (j (j (j (j (j (j u681.down u682.down) (j u683.down u684.down)) (j (j u685.down u686.down) (j u687.down (j u688.down u689.down)))) (j (j (j u690.down u691.down) (j u692.down (j u693.down u694.down))) (j (j u695.down u696.down) (j u697.down (j u698.down u699.down))))) (j (j (j (j u700.down u701.down) (j u702.down u703.down)) (j (j u704.down u705.down) (j u706.down (j u707.down u708.down)))) (j (j (j u709.down u710.down) (j u711.down (j u712.down u713.down))) (j (j u714.down u715.down) (j u716.down (j u717.down u718.down)))))) (j (j (j (j (j u719.down u720.down) (j u721.down u722.down)) (j (j u723.down u724.down) (j u725.down (j u726.down u727.down)))) (j (j (j u728.down u729.down) (j u730.down (j u731.down u732.down))) (j (j u733.down u734.down) (j u735.down (j u736.down u737.down))))) (j (j (j (j u738.down u739.down) (j u740.down u741.down)) (j (j u742.down u743.down) (j u744.down (j u745.down u746.down)))) (j (j (j u747.down u748.down) (j u749.down (j u750.down u751.down))) (j (j u752.down u753.down) (j u754.down (j u755.down u756.down)))))))) (j (j (j (j (j (j (j u757.down u758.down) (j u759.down u760.down)) (j (j u761.down u762.down) (j u763.down (j u764.down u765.down)))) (j (j (j u766.down u767.down) (j u768.down (j u769.down u770.down))) (j (j u771.down u772.down) (j u773.down (j u774.down u775.down))))) (j (j (j (j u776.down u777.down) (j u778.down u779.down)) (j (j u780.down u781.down) (j u782.down (j u783.down u784.down)))) (j (j (j u785.down u786.down) (j u787.down (j u788.down u789.down))) (j (j u790.down u791.down) (j u792.down (j u793.down u794.down)))))) (j (j (j (j (j u795.down u796.down) (j u797.down u798.down)) (j (j u799.down u800.down) (j u801.down (j u802.down u803.down)))) (j (j (j u804.down u805.down) (j u806.down (j u807.down u808.down))) (j (j u809.down u810.down) (j u811.down (j u812.down u813.down))))) (j (j (j (j u814.down u815.down) (j u816.down u817.down)) (j (j u818.down u819.down) (j u820.down (j u821.down u822.down)))) (j (j (j u823.down u824.down) (j u825.down (j u826.down u827.down))) (j (j u828.down u829.down) (j u830.down (j u831.down u832.down))))))) (j (j (j (j (j (j u833.down u834.down) (j u835.down u836.down)) (j (j u837.down u838.down) (j u839.down (j u840.down u841.down)))) (j (j (j u842.down u843.down) (j u844.down (j u845.down u846.down))) (j (j u847.down u848.down) (j u849.down (j u850.down u851.down))))) (j (j (j (j u852.down u853.down) (j u854.down u855.down)) (j (j u856.down u857.down) (j u858.down (j u859.down u860.down)))) (j (j (j u861.down u862.down) (j u863.down (j u864.down u865.down))) (j (j u866.down u867.down) (j u868.down (j u869.down u870.down)))))) (j (j (j (j (j u871.down u872.down) (j u873.down u874.down)) (j (j u875.down u876.down) (j u877.down (j u878.down u879.down)))) (j (j (j u880.down u881.down) (j u882.down (j u883.down u884.down))) (j (j u885.down u886.down) (j u887.down (j u888.down u889.down))))) (j (j (j (j u890.down u891.down) (j u892.down u893.down)) (j (j u894.down u895.down) (j u896.down (j u897.down u898.down)))) (j (j (j u899.down u900.down) (j u901.down (j u902.down u903.down))) (j (j u904.down u905.down) (j u906.down (j u907.down u908.down))))))))) (j (j (j (j (j (j (j (j u909.down u910.down) (j u911.down u912.down)) (j (j u913.down u914.down) (j u915.down (j u916.down u917.down)))) (j (j (j u918.down u919.down) (j u920.down (j u921.down u922.down))) (j (j u923.down u924.down) (j u925.down (j u926.down u927.down))))) (j (j (j (j u928.down u929.down) (j u930.down u931.down)) (j (j u932.down u933.down) (j u934.down (j u935.down u936.down)))) (j (j (j u937.down u938.down) (j u939.down (j u940.down u941.down))) (j (j u942.down u943.down) (j u944.down (j u945.down u946.down)))))) (j (j (j (j (j u947.down u948.down) (j u949.down u950.down)) (j (j u951.down u952.down) (j u953.down (j u954.down u955.down)))) (j (j (j u956.down u957.down) (j u958.down (j u959.down u960.down))) (j (j u961.down u962.down) (j u963.down (j u964.down u965.down))))) (j (j (j (j u966.down u967.down) (j u968.down u969.down)) (j (j u970.down u971.down) (j u972.down (j u973.down u974.down)))) (j (j (j u975.down u976.down) (j u977.down (j u978.down u979.down))) (j (j u980.down u981.down) (j u982.down (j u983.down u984.down))))))) (j (j (j (j (j (j u985.down u986.down) (j u987.down u988.down)) (j (j u989.down u990.down) (j u991.down (j u992.down u993.down)))) (j (j (j u994.down u995.down) (j u996.down (j u997.down u998.down))) (j (j u999.down u1000.down) (j u1001.down (j u1002.down u1003.down))))) (j (j (j (j u1004.down u1005.down) (j u1006.down u1007.down)) (j (j u1008.down u1009.down) (j u1010.down (j u1011.down u1012.down)))) (j (j (j u1013.down u1014.down) (j u1015.down (j u1016.down u1017.down))) (j (j u1018.down u1019.down) (j u1020.down (j u1021.down u1022.down)))))) (j (j (j (j (j u1023.down u1024.down) (j u1025.down u1026.down)) (j (j u1027.down u1028.down) (j u1029.down (j u1030.down u1031.down)))) (j (j (j u1032.down u1033.down) (j u1034.down (j u1035.down u1036.down))) (j (j u1037.down u1038.down) (j u1039.down (j u1040.down u1041.down))))) (j (j (j (j u1042.down u1043.down) (j u1044.down u1045.down)) (j (j u1046.down u1047.down) (j u1048.down (j u1049.down u1050.down)))) (j (j (j u1051.down u1052.down) (j u1053.down (j u1054.down u1055.down))) (j (j u1056.down u1057.down) (j u1058.down (j u1059.down u1060.down)))))))) (j (j (j (j (j (j (j u1061.down u1062.down) (j u1063.down u1064.down)) (j (j u1065.down u1066.down) (j u1067.down (j u1068.down u1069.down)))) (j (j (j u1070.down u1071.down) (j u1072.down (j u1073.down u1074.down))) (j (j u1075.down u1076.down) (j u1077.down (j u1078.down u1079.down))))) (j (j (j (j u1080.down u1081.down) (j u1082.down u1083.down)) (j (j u1084.down u1085.down) (j u1086.down (j u1087.down u1088.down)))) (j (j (j u1089.down u1090.down) (j u1091.down (j u1092.down u1093.down))) (j (j u1094.down u1095.down) (j u1096.down (j u1097.down u1098.down)))))) (j (j (j (j (j u1099.down u1100.down) (j u1101.down u1102.down)) (j (j u1103.down u1104.down) (j u1105.down (j u1106.down u1107.down)))) (j (j (j u1108.down u1109.down) (j u1110.down (j u1111.down u1112.down))) (j (j u1113.down u1114.down) (j u1115.down (j u1116.down u1117.down))))) (j (j (j (j u1118.down u1119.down) (j u1120.down u1121.down)) (j (j u1122.down u1123.down) (j u1124.down (j u1125.down u1126.down)))) (j (j (j u1127.down u1128.down) (j u1129.down (j u1130.down u1131.down))) (j (j u1132.down u1133.down) (j u1134.down (j u1135.down u1136.down))))))) (j (j (j (j (j (j u1137.down u1138.down) (j u1139.down u1140.down)) (j (j u1141.down u1142.down) (j u1143.down (j u1144.down u1145.down)))) (j (j (j u1146.down u1147.down) (j u1148.down (j u1149.down u1150.down))) (j (j u1151.down u1152.down) (j u1153.down (j u1154.down u1155.down))))) (j (j (j (j u1156.down u1157.down) (j u1158.down u1159.down)) (j (j u1160.down u1161.down) (j u1162.down (j u1163.down u1164.down)))) (j (j (j u1165.down u1166.down) (j u1167.down (j u1168.down u1169.down))) (j (j u1170.down u1171.down) (j u1172.down (j u1173.down u1174.down)))))) (j (j (j (j (j u1175.down u1176.down) (j u1177.down u1178.down)) (j (j u1179.down u1180.down) (j u1181.down (j u1182.down u1183.down)))) (j (j (j u1184.down u1185.down) (j u1186.down (j u1187.down u1188.down))) (j (j u1189.down u1190.down) (j u1191.down (j u1192.down u1193.down))))) (j (j (j (j u1194.down u1195.down) (j u1196.down u1197.down)) (j (j u1198.down u1199.down) (j u1200.down (j u1201.down u1202.down)))) (j (j (j u1203.down u1204.down) (j u1205.down (j u1206.down u1207.down))) (j (j u1208.down u1209.down) (j u1210.down (j u1211.down u1212.down))))))))))) (j (j (j (j (j (j (j (j (j (j u1213.down u1214.down) (j u1215.down u1216.down)) (j (j u1217.down u1218.down) (j u1219.down (j u1220.down u1221.down)))) (j (j (j u1222.down u1223.down) (j u1224.down u1225.down)) (j (j u1226.down u1227.down) (j u1228.down (j u1229.down u1230.down))))) (j (j (j (j u1231.down u1232.down) (j u1233.down u1234.down)) (j (j u1235.down u1236.down) (j u1237.down (j u1238.down u1239.down)))) (j (j (j u1240.down u1241.down) (j u1242.down (j u1243.down u1244.down))) (j (j u1245.down u1246.down) (j u1247.down (j u1248.down u1249.down)))))) (j (j (j (j (j u1250.down u1251.down) (j u1252.down u1253.down)) (j (j u1254.down u1255.down) (j u1256.down (j u1257.down u1258.down)))) (j (j (j u1259.down u1260.down) (j u1261.down (j u1262.down u1263.down))) (j (j u1264.down u1265.down) (j u1266.down (j u1267.down u1268.down))))) (j (j (j (j u1269.down u1270.down) (j u1271.down u1272.down)) (j (j u1273.down u1274.down) (j u1275.down (j u1276.down u1277.down)))) (j (j (j u1278.down u1279.down) (j u1280.down (j u1281.down u1282.down))) (j (j u1283.down u1284.down) (j u1285.down (j u1286.down u1287.down))))))) (j (j (j (j (j (j u1288.down u1289.down) (j u1290.down u1291.down)) (j (j u1292.down u1293.down) (j u1294.down (j u1295.down u1296.down)))) (j (j (j u1297.down u1298.down) (j u1299.down (j u1300.down u1301.down))) (j (j u1302.down u1303.down) (j u1304.down (j u1305.down u1306.down))))) (j (j (j (j u1307.down u1308.down) (j u1309.down u1310.down)) (j (j u1311.down u1312.down) (j u1313.down (j u1314.down u1315.down)))) (j (j (j u1316.down u1317.down) (j u1318.down (j u1319.down u1320.down))) (j (j u1321.down u1322.down) (j u1323.down (j u1324.down u1325.down)))))) (j (j (j (j (j u1326.down u1327.down) (j u1328.down u1329.down)) (j (j u1330.down u1331.down) (j u1332.down (j u1333.down u1334.down)))) (j (j (j u1335.down u1336.down) (j u1337.down (j u1338.down u1339.down))) (j (j u1340.down u1341.down) (j u1342.down (j u1343.down u1344.down))))) (j (j (j (j u1345.down u1346.down) (j u1347.down u1348.down)) (j (j u1349.down u1350.down) (j u1351.down (j u1352.down u1353.down)))) (j (j (j u1354.down u1355.down) (j u1356.down (j u1357.down u1358.down))) (j (j u1359.down u1360.down) (j u1361.down (j u1362.down u1363.down)))))))) (j (j (j (j (j (j (j u1364.down u1365.down) (j u1366.down u1367.down)) (j (j u1368.down u1369.down) (j u1370.down (j u1371.down u1372.down)))) (j (j (j u1373.down u1374.down) (j u1375.down (j u1376.down u1377.down))) (j (j u1378.down u1379.down) (j u1380.down (j u1381.down u1382.down))))) (j (j (j (j u1383.down u1384.down) (j u1385.down u1386.down)) (j (j u1387.down u1388.down) (j u1389.down (j u1390.down u1391.down)))) (j (j (j u1392.down u1393.down) (j u1394.down (j u1395.down u1396.down))) (j (j u1397.down u1398.down) (j u1399.down (j u1400.down u1401.down)))))) (j (j (j (j (j u1402.down u1403.down) (j u1404.down u1405.down)) (j (j u1406.down u1407.down) (j u1408.down (j u1409.down u1410.down)))) (j (j (j u1411.down u1412.down) (j u1413.down (j u1414.down u1415.down))) (j (j u1416.down u1417.down) (j u1418.down (j u1419.down u1420.down))))) (j (j (j (j u1421.down u1422.down) (j u1423.down u1424.down)) (j (j u1425.down u1426.down) (j u1427.down (j u1428.down u1429.down)))) (j (j (j u1430.down u1431.down) (j u1432.down (j u1433.down u1434.down))) (j (j u1435.down u1436.down) (j u1437.down (j u1438.down u1439.down))))))) (j (j (j (j (j (j u1440.down u1441.down) (j u1442.down u1443.down)) (j (j u1444.down u1445.down) (j u1446.down (j u1447.down u1448.down)))) (j (j (j u1449.down u1450.down) (j u1451.down (j u1452.down u1453.down))) (j (j u1454.down u1455.down) (j u1456.down (j u1457.down u1458.down))))) (j (j (j (j u1459.down u1460.down) (j u1461.down u1462.down)) (j (j u1463.down u1464.down) (j u1465.down (j u1466.down u1467.down)))) (j (j (j u1468.down u1469.down) (j u1470.down (j u1471.down u1472.down))) (j (j u1473.down u1474.down) (j u1475.down (j u1476.down u1477.down)))))) (j (j (j (j (j u1478.down u1479.down) (j u1480.down u1481.down)) (j (j u1482.down u1483.down) (j u1484.down (j u1485.down u1486.down)))) (j (j (j u1487.down u1488.down) (j u1489.down (j u1490.down u1491.down))) (j (j u1492.down u1493.down) (j u1494.down (j u1495.down u1496.down))))) (j (j (j (j u1497.down u1498.down) (j u1499.down u1500.down)) (j (j u1501.down u1502.down) (j u1503.down (j u1504.down u1505.down)))) (j (j (j u1506.down u1507.down) (j u1508.down (j u1509.down u1510.down))) (j (j u1511.down u1512.down) (j u1513.down (j u1514.down u1515.down))))))))) (j (j (j (j (j (j (j (j u1516.down u1517.down) (j u1518.down u1519.down)) (j (j u1520.down u1521.down) (j u1522.down (j u1523.down u1524.down)))) (j (j (j u1525.down u1526.down) (j u1527.down (j u1528.down u1529.down))) (j (j u1530.down u1531.down) (j u1532.down (j u1533.down u1534.down))))) (j (j (j (j u1535.down u1536.down) (j u1537.down u1538.down)) (j (j u1539.down u1540.down) (j u1541.down (j u1542.down u1543.down)))) (j (j (j u1544.down u1545.down) (j u1546.down (j u1547.down u1548.down))) (j (j u1549.down u1550.down) (j u1551.down (j u1552.down u1553.down)))))) (j (j (j (j (j u1554.down u1555.down) (j u1556.down u1557.down)) (j (j u1558.down u1559.down) (j u1560.down (j u1561.down u1562.down)))) (j (j (j u1563.down u1564.down) (j u1565.down (j u1566.down u1567.down))) (j (j u1568.down u1569.down) (j u1570.down (j u1571.down u1572.down))))) (j (j (j (j u1573.down u1574.down) (j u1575.down u1576.down)) (j (j u1577.down u1578.down) (j u1579.down (j u1580.down u1581.down)))) (j (j (j u1582.down u1583.down) (j u1584.down (j u1585.down u1586.down))) (j (j u1587.down u1588.down) (j u1589.down (j u1590.down u1591.down))))))) (j (j (j (j (j (j u1592.down u1593.down) (j u1594.down u1595.down)) (j (j u1596.down u1597.down) (j u1598.down (j u1599.down u1600.down)))) (j (j (j u1601.down u1602.down) (j u1603.down (j u1604.down u1605.down))) (j (j u1606.down u1607.down) (j u1608.down (j u1609.down u1610.down))))) (j (j (j (j u1611.down u1612.down) (j u1613.down u1614.down)) (j (j u1615.down u1616.down) (j u1617.down (j u1618.down u1619.down)))) (j (j (j u1620.down u1621.down) (j u1622.down (j u1623.down u1624.down))) (j (j u1625.down u1626.down) (j u1627.down (j u1628.down u1629.down)))))) (j (j (j (j (j u1630.down u1631.down) (j u1632.down u1633.down)) (j (j u1634.down u1635.down) (j u1636.down (j u1637.down u1638.down)))) (j (j (j u1639.down u1640.down) (j u1641.down (j u1642.down u1643.down))) (j (j u1644.down u1645.down) (j u1646.down (j u1647.down u1648.down))))) (j (j (j (j u1649.down u1650.down) (j u1651.down u1652.down)) (j (j u1653.down u1654.down) (j u1655.down (j u1656.down u1657.down)))) (j (j (j u1658.down u1659.down) (j u1660.down (j u1661.down u1662.down))) (j (j u1663.down u1664.down) (j u1665.down (j u1666.down u1667.down)))))))) (j (j (j (j (j (j (j u1668.down u1669.down) (j u1670.down u1671.down)) (j (j u1672.down u1673.down) (j u1674.down (j u1675.down u1676.down)))) (j (j (j u1677.down u1678.down) (j u1679.down (j u1680.down u1681.down))) (j (j u1682.down u1683.down) (j u1684.down (j u1685.down u1686.down))))) (j (j (j (j u1687.down u1688.down) (j u1689.down u1690.down)) (j (j u1691.down u1692.down) (j u1693.down (j u1694.down u1695.down)))) (j (j (j u1696.down u1697.down) (j u1698.down (j u1699.down u1700.down))) (j (j u1701.down u1702.down) (j u1703.down (j u1704.down u1705.down)))))) (j (j (j (j (j u1706.down u1707.down) (j u1708.down u1709.down)) (j (j u1710.down u1711.down) (j u1712.down (j u1713.down u1714.down)))) (j (j (j u1715.down u1716.down) (j u1717.down (j u1718.down u1719.down))) (j (j u1720.down u1721.down) (j u1722.down (j u1723.down u1724.down))))) (j (j (j (j u1725.down u1726.down) (j u1727.down u1728.down)) (j (j u1729.down u1730.down) (j u1731.down (j u1732.down u1733.down)))) (j (j (j u1734.down u1735.down) (j u1736.down (j u1737.down u1738.down))) (j (j u1739.down u1740.down) (j u1741.down (j u1742.down u1743.down))))))) (j (j (j (j (j (j u1744.down u1745.down) (j u1746.down u1747.down)) (j (j u1748.down u1749.down) (j u1750.down (j u1751.down u1752.down)))) (j (j (j u1753.down u1754.down) (j u1755.down (j u1756.down u1757.down))) (j (j u1758.down u1759.down) (j u1760.down (j u1761.down u1762.down))))) (j (j (j (j u1763.down u1764.down) (j u1765.down u1766.down)) (j (j u1767.down u1768.down) (j u1769.down (j u1770.down u1771.down)))) (j (j (j u1772.down u1773.down) (j u1774.down (j u1775.down u1776.down))) (j (j u1777.down u1778.down) (j u1779.down (j u1780.down u1781.down)))))) (j (j (j (j (j u1782.down u1783.down) (j u1784.down u1785.down)) (j (j u1786.down u1787.down) (j u1788.down (j u1789.down u1790.down)))) (j (j (j u1791.down u1792.down) (j u1793.down (j u1794.down u1795.down))) (j (j u1796.down u1797.down) (j u1798.down (j u1799.down u1800.down))))) (j (j (j (j u1801.down u1802.down) (j u1803.down u1804.down)) (j (j u1805.down u1806.down) (j u1807.down (j u1808.down u1809.down)))) (j (j (j u1810.down u1811.down) (j u1812.down (j u1813.down u1814.down))) (j (j u1815.down u1816.down) (j u1817.down (j u1818.down u1819.down)))))))))) (j (j (j (j (j (j (j (j (j u1820.down u1821.down) (j u1822.down u1823.down)) (j (j u1824.down u1825.down) (j u1826.down (j u1827.down u1828.down)))) (j (j (j u1829.down u1830.down) (j u1831.down u1832.down)) (j (j u1833.down u1834.down) (j u1835.down (j u1836.down u1837.down))))) (j (j (j (j u1838.down u1839.down) (j u1840.down u1841.down)) (j (j u1842.down u1843.down) (j u1844.down (j u1845.down u1846.down)))) (j (j (j u1847.down u1848.down) (j u1849.down (j u1850.down u1851.down))) (j (j u1852.down u1853.down) (j u1854.down (j u1855.down u1856.down)))))) (j (j (j (j (j u1857.down u1858.down) (j u1859.down u1860.down)) (j (j u1861.down u1862.down) (j u1863.down (j u1864.down u1865.down)))) (j (j (j u1866.down u1867.down) (j u1868.down (j u1869.down u1870.down))) (j (j u1871.down u1872.down) (j u1873.down (j u1874.down u1875.down))))) (j (j (j (j u1876.down u1877.down) (j u1878.down u1879.down)) (j (j u1880.down u1881.down) (j u1882.down (j u1883.down u1884.down)))) (j (j (j u1885.down u1886.down) (j u1887.down (j u1888.down u1889.down))) (j (j u1890.down u1891.down) (j u1892.down (j u1893.down u1894.down))))))) (j (j (j (j (j (j u1895.down u1896.down) (j u1897.down u1898.down)) (j (j u1899.down u1900.down) (j u1901.down (j u1902.down u1903.down)))) (j (j (j u1904.down u1905.down) (j u1906.down (j u1907.down u1908.down))) (j (j u1909.down u1910.down) (j u1911.down (j u1912.down u1913.down))))) (j (j (j (j u1914.down u1915.down) (j u1916.down u1917.down)) (j (j u1918.down u1919.down) (j u1920.down (j u1921.down u1922.down)))) (j (j (j u1923.down u1924.down) (j u1925.down (j u1926.down u1927.down))) (j (j u1928.down u1929.down) (j u1930.down (j u1931.down u1932.down)))))) (j (j (j (j (j u1933.down u1934.down) (j u1935.down u1936.down)) (j (j u1937.down u1938.down) (j u1939.down (j u1940.down u1941.down)))) (j (j (j u1942.down u1943.down) (j u1944.down (j u1945.down u1946.down))) (j (j u1947.down u1948.down) (j u1949.down (j u1950.down u1951.down))))) (j (j (j (j u1952.down u1953.down) (j u1954.down u1955.down)) (j (j u1956.down u1957.down) (j u1958.down (j u1959.down u1960.down)))) (j (j (j u1961.down u1962.down) (j u1963.down (j u1964.down u1965.down))) (j (j u1966.down u1967.down) (j u1968.down (j u1969.down u1970.down)))))))) (j (j (j (j (j (j (j u1971.down u1972.down) (j u1973.down u1974.down)) (j (j u1975.down u1976.down) (j u1977.down (j u1978.down u1979.down)))) (j (j (j u1980.down u1981.down) (j u1982.down (j u1983.down u1984.down))) (j (j u1985.down u1986.down) (j u1987.down (j u1988.down u1989.down))))) (j (j (j (j u1990.down u1991.down) (j u1992.down u1993.down)) (j (j u1994.down u1995.down) (j u1996.down (j u1997.down u1998.down)))) (j (j (j u1999.down u2000.down) (j u2001.down (j u2002.down u2003.down))) (j (j u2004.down u2005.down) (j u2006.down (j u2007.down u2008.down)))))) (j (j (j (j (j u2009.down u2010.down) (j u2011.down u2012.down)) (j (j u2013.down u2014.down) (j u2015.down (j u2016.down u2017.down)))) (j (j (j u2018.down u2019.down) (j u2020.down (j u2021.down u2022.down))) (j (j u2023.down u2024.down) (j u2025.down (j u2026.down u2027.down))))) (j (j (j (j u2028.down u2029.down) (j u2030.down u2031.down)) (j (j u2032.down u2033.down) (j u2034.down (j u2035.down u2036.down)))) (j (j (j u2037.down u2038.down) (j u2039.down (j u2040.down u2041.down))) (j (j u2042.down u2043.down) (j u2044.down (j u2045.down u2046.down))))))) (j (j (j (j (j (j u2047.down u2048.down) (j u2049.down u2050.down)) (j (j u2051.down u2052.down) (j u2053.down (j u2054.down u2055.down)))) (j (j (j u2056.down u2057.down) (j u2058.down (j u2059.down u2060.down))) (j (j u2061.down u2062.down) (j u2063.down (j u2064.down u2065.down))))) (j (j (j (j u2066.down u2067.down) (j u2068.down u2069.down)) (j (j u2070.down u2071.down) (j u2072.down (j u2073.down u2074.down)))) (j (j (j u2075.down u2076.down) (j u2077.down (j u2078.down u2079.down))) (j (j u2080.down u2081.down) (j u2082.down (j u2083.down u2084.down)))))) (j (j (j (j (j u2085.down u2086.down) (j u2087.down u2088.down)) (j (j u2089.down u2090.down) (j u2091.down (j u2092.down u2093.down)))) (j (j (j u2094.down u2095.down) (j u2096.down (j u2097.down u2098.down))) (j (j u2099.down u2100.down) (j u2101.down (j u2102.down u2103.down))))) (j (j (j (j u2104.down u2105.down) (j u2106.down u2107.down)) (j (j u2108.down u2109.down) (j u2110.down (j u2111.down u2112.down)))) (j (j (j u2113.down u2114.down) (j u2115.down (j u2116.down u2117.down))) (j (j u2118.down u2119.down) (j u2120.down (j u2121.down u2122.down))))))))) (j (j (j (j (j (j (j (j u2123.down u2124.down) (j u2125.down u2126.down)) (j (j u2127.down u2128.down) (j u2129.down (j u2130.down u2131.down)))) (j (j (j u2132.down u2133.down) (j u2134.down (j u2135.down u2136.down))) (j (j u2137.down u2138.down) (j u2139.down (j u2140.down u2141.down))))) (j (j (j (j u2142.down u2143.down) (j u2144.down u2145.down)) (j (j u2146.down u2147.down) (j u2148.down (j u2149.down u2150.down)))) (j (j (j u2151.down u2152.down) (j u2153.down (j u2154.down u2155.down))) (j (j u2156.down u2157.down) (j u2158.down (j u2159.down u2160.down)))))) (j (j (j (j (j u2161.down u2162.down) (j u2163.down u2164.down)) (j (j u2165.down u2166.down) (j u2167.down (j u2168.down u2169.down)))) (j (j (j u2170.down u2171.down) (j u2172.down (j u2173.down u2174.down))) (j (j u2175.down u2176.down) (j u2177.down (j u2178.down u2179.down))))) (j (j (j (j u2180.down u2181.down) (j u2182.down u2183.down)) (j (j u2184.down u2185.down) (j u2186.down (j u2187.down u2188.down)))) (j (j (j u2189.down u2190.down) (j u2191.down (j u2192.down u2193.down))) (j (j u2194.down u2195.down) (j u2196.down (j u2197.down u2198.down))))))) (j (j (j (j (j (j u2199.down u2200.down) (j u2201.down u2202.down)) (j (j u2203.down u2204.down) (j u2205.down (j u2206.down u2207.down)))) (j (j (j u2208.down u2209.down) (j u2210.down (j u2211.down u2212.down))) (j (j u2213.down u2214.down) (j u2215.down (j u2216.down u2217.down))))) (j (j (j (j u2218.down u2219.down) (j u2220.down u2221.down)) (j (j u2222.down u2223.down) (j u2224.down (j u2225.down u2226.down)))) (j (j (j u2227.down u2228.down) (j u2229.down (j u2230.down u2231.down))) (j (j u2232.down u2233.down) (j u2234.down (j u2235.down u2236.down)))))) (j (j (j (j (j u2237.down u2238.down) (j u2239.down u2240.down)) (j (j u2241.down u2242.down) (j u2243.down (j u2244.down u2245.down)))) (j (j (j u2246.down u2247.down) (j u2248.down (j u2249.down u2250.down))) (j (j u2251.down u2252.down) (j u2253.down (j u2254.down u2255.down))))) (j (j (j (j u2256.down u2257.down) (j u2258.down u2259.down)) (j (j u2260.down u2261.down) (j u2262.down (j u2263.down u2264.down)))) (j (j (j u2265.down u2266.down) (j u2267.down (j u2268.down u2269.down))) (j (j u2270.down u2271.down) (j u2272.down (j u2273.down u2274.down)))))))) (j (j (j (j (j (j (j u2275.down u2276.down) (j u2277.down u2278.down)) (j (j u2279.down u2280.down) (j u2281.down (j u2282.down u2283.down)))) (j (j (j u2284.down u2285.down) (j u2286.down (j u2287.down u2288.down))) (j (j u2289.down u2290.down) (j u2291.down (j u2292.down u2293.down))))) (j (j (j (j u2294.down u2295.down) (j u2296.down u2297.down)) (j (j u2298.down u2299.down) (j u2300.down (j u2301.down u2302.down)))) (j (j (j u2303.down u2304.down) (j u2305.down (j u2306.down u2307.down))) (j (j u2308.down u2309.down) (j u2310.down (j u2311.down u2312.down)))))) (j (j (j (j (j u2313.down u2314.down) (j u2315.down u2316.down)) (j (j u2317.down u2318.down) (j u2319.down (j u2320.down u2321.down)))) (j (j (j u2322.down u2323.down) (j u2324.down (j u2325.down u2326.down))) (j (j u2327.down u2328.down) (j u2329.down (j u2330.down u2331.down))))) (j (j (j (j u2332.down u2333.down) (j u2334.down u2335.down)) (j (j u2336.down u2337.down) (j u2338.down (j u2339.down u2340.down)))) (j (j (j u2341.down u2342.down) (j u2343.down (j u2344.down u2345.down))) (j (j u2346.down u2347.down) (j u2348.down (j u2349.down u2350.down))))))) (j (j (j (j (j (j u2351.down u2352.down) (j u2353.down u2354.down)) (j (j u2355.down u2356.down) (j u2357.down (j u2358.down u2359.down)))) (j (j (j u2360.down u2361.down) (j u2362.down (j u2363.down u2364.down))) (j (j u2365.down u2366.down) (j u2367.down (j u2368.down u2369.down))))) (j (j (j (j u2370.down u2371.down) (j u2372.down u2373.down)) (j (j u2374.down u2375.down) (j u2376.down (j u2377.down u2378.down)))) (j (j (j u2379.down u2380.down) (j u2381.down (j u2382.down u2383.down))) (j (j u2384.down u2385.down) (j u2386.down (j u2387.down u2388.down)))))) (j (j (j (j (j u2389.down u2390.down) (j u2391.down u2392.down)) (j (j u2393.down u2394.down) (j u2395.down (j u2396.down u2397.down)))) (j (j (j u2398.down u2399.down) (j u2400.down (j u2401.down u2402.down))) (j (j u2403.down u2404.down) (j u2405.down (j u2406.down u2407.down))))) (j (j (j (j u2408.down u2409.down) (j u2410.down u2411.down)) (j (j u2412.down u2413.down) (j u2414.down (j u2415.down u2416.down)))) (j (j (j u2417.down u2418.down) (j u2419.down (j u2420.down u2421.down))) (j (j u2422.down u2423.down) (j u2424.down (j u2425.down u2426.down))))))))))))

end ThetaFiniteRange.Packed.Matrix

theorem OMA.solution : OMA.R_Arxiv_2501_03234_conjecture_1_1_R3_H1_R1.H1 := by
  exact ThetaFiniteRange.Packed.Matrix.close ThetaFiniteRange.Packed.Matrix.cert
