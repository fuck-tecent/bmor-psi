import Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4.HarmanComparisonTypeIIAux

/-!
# Harman Comparison Auxiliary Bounds: Support, Multiplicity, and Square-Divisor Estimates

This module establishes three clean foundational ingredients used by the Term 2 and Term 4
Harman comparison modules:
1. Support vanishing of `boxPrimeCount X n` and `boxRoughSeqPiecewise X z₀ H n` for
   `n < (boxP1 X)^4` and for `n > X`, together with uniform `boxP2 X` pointwise bounds.
2. Divisor and primary Gaussian multiplicity bounds (`100 * (Nat.log 2 X + 1)^2` and
   `400 * (Nat.log 2 X + 1)^2`) for sequences `α` supported on primes or semiprimes, matching
   the hypotheses of `harman_typeII_dyadic_bound`.
3. Square-divisor box bound (`sum_box_sq_prime_dvd_le`): for any prime `q > boxP2 X` with
   `2 * boxK X < q^2`, the total mass of `boxPrimeCount + boxRoughSeqPiecewise` on multiples
   of `q^2` is at most `2 * boxP2 X`.
-/

namespace Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4

open scoped BigOperators Classical

section SupportAndPointwiseBounds

/-- `boxPrimeCount X n` vanishes whenever `n < (boxP1 X)^4`. -/
lemma harman_boxPrimeCount_eq_zero_of_lt_boxP1_pow4 {X n : ℕ} (hn : n < (boxP1 X) ^ 4) :
    boxPrimeCount X n = 0 := by
  unfold boxPrimeCount
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro kp hkp heq
  have hp : kp.2 ∈ boxPrimes X := (Finset.mem_product.mp hkp).2
  have hp_ge : boxP1 X ≤ kp.2 := (Finset.mem_Icc.mp (mem_boxPrimes_iff.mp hp).1).1
  have hpow : (boxP1 X) ^ 4 ≤ kp.2 ^ 4 := Nat.pow_le_pow_left hp_ge 4
  omega

/-- `boxRoughCountOn X z₀ H j n` vanishes whenever `n < (boxP1 X)^4`. -/
lemma harman_boxRoughCountOn_eq_zero_of_lt_boxP1_pow4 {X z₀ H j n : ℕ}
    (hX : 100000 ≤ X) (hn : n < (boxP1 X) ^ 4) :
    boxRoughCountOn X z₀ H j n = 0 := by
  unfold boxRoughCountOn
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro kb hkb heq
  have hb : kb.2 ∈ subRoughs X z₀ H j := (Finset.mem_product.mp hkb).2
  have hb_ge1 : subLeft X H j + 1 ≤ kb.2 := by
    have := (mem_roughInterval_iff.mp hb).1
    omega
  have hb_ge : boxP1 X ≤ kb.2 := le_trans (boxP1_le_subLeft_add_one hX) hb_ge1
  have hpow : (boxP1 X) ^ 4 ≤ kb.2 ^ 4 := Nat.pow_le_pow_left hb_ge 4
  omega

/-- `boxRoughSeqPiecewise X z₀ H n` vanishes whenever `n < (boxP1 X)^4`. -/
lemma harman_boxRoughSeqPiecewise_eq_zero_of_lt_boxP1_pow4 {X z₀ H n : ℕ}
    (hX : 100000 ≤ X) (hn : n < (boxP1 X) ^ 4) :
    boxRoughSeqPiecewise X z₀ H n = 0 := by
  unfold boxRoughSeqPiecewise
  apply Finset.sum_eq_zero
  intro j _
  rw [harman_boxRoughCountOn_eq_zero_of_lt_boxP1_pow4 hX hn]
  simp

/-- `boxPrimeCount X n` vanishes whenever `X < n`. -/
lemma boxPrimeCount_eq_zero_of_gt_X {X n : ℕ} (hn : X < n) :
    boxPrimeCount X n = 0 := by
  unfold boxPrimeCount
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro kp hkp heq
  rcases Finset.mem_product.mp hkp with ⟨hk, hp⟩
  have hk_le : kp.1 ≤ boxK X := (Finset.mem_Icc.mp hk).2
  have hp_le : kp.2 ≤ boxP2 X := (Finset.mem_Icc.mp (mem_boxPrimes_iff.mp hp).1).2
  have hle : (2 * kp.1) ^ 2 + kp.2 ^ 4 ≤ X := box_sum_le hk_le hp_le
  omega

/-- `boxRoughCountOn X z₀ H j n` vanishes whenever `X < n` (for `j < H`). -/
lemma boxRoughCountOn_eq_zero_of_gt_X {X z₀ H j n : ℕ}
    (hX : 100000 ≤ X) (hH : 1 ≤ H) (hj : j < H) (hn : X < n) :
    boxRoughCountOn X z₀ H j n = 0 := by
  unfold boxRoughCountOn
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro kb hkb heq
  rcases Finset.mem_product.mp hkb with ⟨hk, hb⟩
  have hk_le : kb.1 ≤ boxK X := (Finset.mem_Icc.mp hk).2
  have hb_le : kb.2 ≤ boxP2 X :=
    le_trans (mem_roughInterval_iff.mp hb).2.1 (subRight_le_boxP2 hX hH hj)
  have hle : (2 * kb.1) ^ 2 + kb.2 ^ 4 ≤ X := box_sum_le hk_le hb_le
  omega

/-- `boxRoughSeqPiecewise X z₀ H n` vanishes whenever `X < n`. -/
lemma boxRoughSeqPiecewise_eq_zero_of_gt_X {X z₀ H n : ℕ}
    (hX : 100000 ≤ X) (hH : 1 ≤ H) (hn : X < n) :
    boxRoughSeqPiecewise X z₀ H n = 0 := by
  unfold boxRoughSeqPiecewise
  apply Finset.sum_eq_zero
  intro j hj
  rw [boxRoughCountOn_eq_zero_of_gt_X hX hH (Finset.mem_range.mp hj) hn]
  simp

/-- For fixed `b` and `n`, at most one `k >= 1` satisfies `(2*k)^2 + b^4 = n`. -/
lemma injOn_second_of_box_eq {S : Finset ℕ} {X n : ℕ} :
    Set.InjOn Prod.snd
      (((Finset.Icc 1 (boxK X) ×ˢ S).filter
        (fun kb : ℕ × ℕ => (2 * kb.1) ^ 2 + kb.2 ^ 4 = n)) : Set (ℕ × ℕ)) := by
  intro x hx y hy hxy
  simp only [Finset.mem_coe, Finset.mem_filter] at hx hy
  have h2 : x.2 = y.2 := hxy
  have hsq : (2 * x.1) ^ 2 = (2 * y.1) ^ 2 := by
    have hx_eq := hx.2
    have hy_eq := hy.2
    rw [h2] at hx_eq
    omega
  have hmul : 2 * x.1 = 2 * y.1 := Nat.pow_left_injective (by norm_num : 2 ≠ 0) hsq
  have h1 : x.1 = y.1 := by omega
  exact Prod.ext h1 h2

/-- Pointwise upper bound `boxPrimeCount X n <= boxP2 X`. -/
lemma boxPrimeCount_le_boxP2 (X n : ℕ) : boxPrimeCount X n ≤ boxP2 X := by
  unfold boxPrimeCount
  set F := (Finset.Icc 1 (boxK X) ×ˢ boxPrimes X).filter
    (fun kp : ℕ × ℕ => (2 * kp.1) ^ 2 + kp.2 ^ 4 = n)
  have hcard_img : (F.image Prod.snd).card = F.card :=
    Finset.card_image_of_injOn injOn_second_of_box_eq
  have hsub : F.image Prod.snd ⊆ Finset.Icc 1 (boxP2 X) := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨kp, hkp, rfl⟩
    have hp_mem : kp.2 ∈ boxPrimes X := (Finset.mem_product.mp (Finset.mem_filter.mp hkp).1).2
    rcases mem_boxPrimes_iff.mp hp_mem with ⟨hIcc, hprime⟩
    exact Finset.mem_Icc.mpr ⟨hprime.pos, (Finset.mem_Icc.mp hIcc).2⟩
  calc F.card = (F.image Prod.snd).card := hcard_img.symm
    _ ≤ (Finset.Icc 1 (boxP2 X)).card := Finset.card_le_card hsub
    _ = boxP2 X := by simp

/-- Pointwise upper bound `boxRoughSeqPiecewise X z₀ H n <= boxP2 X`. -/
lemma boxRoughSeqPiecewise_le_boxP2 {X z₀ H n : ℕ}
    (hX : 100000 ≤ X) (hz : z₀ ≤ boxP1 X) (hH : 1 ≤ H) :
    boxRoughSeqPiecewise X z₀ H n ≤ (boxP2 X : ℝ) := by
  unfold boxRoughSeqPiecewise
  have hle_sum :
      ∑ j ∈ Finset.range H, piecewiseWeight X z₀ H j * (boxRoughCountOn X z₀ H j n : ℝ) ≤
      ∑ j ∈ Finset.range H, ((subRoughs X z₀ H j).card : ℝ) := by
    apply Finset.sum_le_sum
    intro j _
    have hw_le : piecewiseWeight X z₀ H j ≤ 1 := piecewiseWeight_le_one hX hz
    have hcnt_le : boxRoughCountOn X z₀ H j n ≤ (subRoughs X z₀ H j).card := by
      unfold boxRoughCountOn
      set F := (Finset.Icc 1 (boxK X) ×ˢ subRoughs X z₀ H j).filter
        (fun kb : ℕ × ℕ => (2 * kb.1) ^ 2 + kb.2 ^ 4 = n)
      have hcard_img : (F.image Prod.snd).card = F.card :=
        Finset.card_image_of_injOn injOn_second_of_box_eq
      have hsub : F.image Prod.snd ⊆ subRoughs X z₀ H j := by
        intro b hb
        rcases Finset.mem_image.mp hb with ⟨kb, hkb, rfl⟩
        exact (Finset.mem_product.mp (Finset.mem_filter.mp hkb).1).2
      rw [← hcard_img]
      exact Finset.card_le_card hsub
    have h1 : piecewiseWeight X z₀ H j * (boxRoughCountOn X z₀ H j n : ℝ) ≤
        1 * (boxRoughCountOn X z₀ H j n : ℝ) :=
      mul_le_mul_of_nonneg_right hw_le (Nat.cast_nonneg _)
    have h2 : (boxRoughCountOn X z₀ H j n : ℝ) ≤ ((subRoughs X z₀ H j).card : ℝ) := by
      exact_mod_cast hcnt_le
    linarith
  have hsum_card :
      (∑ j ∈ Finset.range H, ((subRoughs X z₀ H j).card : ℝ)) =
      ((boxRoughs X z₀).card : ℝ) := by
    exact_mod_cast sum_card_subRoughs_eq hX hH
  have hrough_le : (boxRoughs X z₀).card ≤ boxP2 X := by
    have hsub : boxRoughs X z₀ ⊆ Finset.Icc 1 (boxP2 X) := by
      intro b hb
      have hbIcc := (mem_boxRoughs_iff.mp hb).1
      have hbp1 : 1 ≤ boxP1 X := le_trans (by norm_num : 1 ≤ 4) (box_params_ge hX).1
      exact Finset.mem_Icc.mpr ⟨le_trans hbp1 (Finset.mem_Icc.mp hbIcc).1,
        (Finset.mem_Icc.mp hbIcc).2⟩
    calc (boxRoughs X z₀).card ≤ (Finset.Icc 1 (boxP2 X)).card := Finset.card_le_card hsub
      _ = boxP2 X := by simp
  have hrough_le_r : ((boxRoughs X z₀).card : ℝ) ≤ (boxP2 X : ℝ) := by exact_mod_cast hrough_le
  linarith

/-- Asymptotically `floor(X^(3/4)) < (boxP1 X)^4` because `(boxP1 X)^4 >= X / 4096`. -/
lemma eventually_rpow_three_quarters_lt_boxP1_pow4 :
    ∃ X₀ : ℕ, 100000 ≤ X₀ ∧ ∀ X : ℕ, X₀ ≤ X →
      Nat.floor ((X : ℝ) ^ ((3 : ℝ) / 4)) < (boxP1 X) ^ 4 := by
  rcases eventually_mul_log_add_one_pow_le_rpow 8192 0 (by norm_num : (0 : ℝ) < (1 : ℝ) / 4) with
    ⟨X₀, hX₀, hbound⟩
  refine ⟨X₀, hX₀, fun X hX => ?_⟩
  have hX1 : 100000 ≤ X := le_trans hX₀ hX
  have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have h8192 : (8192 : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 4) := by
    have h := hbound X hX
    simpa using h
  have hp1 : (X : ℝ) ^ ((1 : ℝ) / 4) / 8 ≤ (boxP1 X : ℝ) := boxP1_ge_rpow_quarter_div_8 hX1
  have hp1_pow4 : ((X : ℝ) ^ ((1 : ℝ) / 4) / 8) ^ 4 ≤ ((boxP1 X : ℝ)) ^ 4 :=
    pow_le_pow_left₀ (by positivity) hp1 4
  have hrpow4 : ((X : ℝ) ^ ((1 : ℝ) / 4)) ^ 4 = (X : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hX_pos.le]
    norm_num
  have hX_div : (X : ℝ) / 4096 ≤ (((boxP1 X) ^ 4 : ℕ) : ℝ) := by
    have h1 : ((X : ℝ) ^ ((1 : ℝ) / 4) / 8) ^ 4 = ((X : ℝ) ^ ((1 : ℝ) / 4)) ^ 4 / 4096 := by ring
    rw [h1, hrpow4] at hp1_pow4
    exact_mod_cast hp1_pow4
  have hsplit : (X : ℝ) = (X : ℝ) ^ ((3 : ℝ) / 4) * (X : ℝ) ^ ((1 : ℝ) / 4) := by
    rw [← Real.rpow_add hX_pos]
    norm_num
  have hgt : (Nat.floor ((X : ℝ) ^ ((3 : ℝ) / 4)) : ℝ) < (((boxP1 X) ^ 4 : ℕ) : ℝ) := by
    have hfl : (Nat.floor ((X : ℝ) ^ ((3 : ℝ) / 4)) : ℝ) ≤ (X : ℝ) ^ ((3 : ℝ) / 4) :=
      Nat.floor_le (by positivity)
    have hpos34 : (0 : ℝ) < (X : ℝ) ^ ((3 : ℝ) / 4) := Real.rpow_pos_of_pos hX_pos _
    have hmul : (X : ℝ) ^ ((3 : ℝ) / 4) * 8192 ≤ (X : ℝ) := by
      have hm := mul_le_mul_of_nonneg_left h8192 hpos34.le
      rwa [← hsplit] at hm
    have h1 : 2 * (X : ℝ) ^ ((3 : ℝ) / 4) ≤ (X : ℝ) / 4096 := by linarith
    have h2 : (1 : ℝ) ≤ (X : ℝ) ^ ((3 : ℝ) / 4) :=
      Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ X)) (by norm_num)
    linarith
  exact_mod_cast hgt

end SupportAndPointwiseBounds

section MultiplicityBounds

/-- An integer `1 <= n <= X` has at most `Nat.log 2 X` distinct prime divisors. -/
lemma primeFactors_card_le_log {n X : ℕ} (hn_pos : 1 ≤ n) (hn_le : n ≤ X) :
    n.primeFactors.card ≤ Nat.log 2 X := by
  have h2pow : 2 ^ n.primeFactors.card ≤ ∏ p ∈ n.primeFactors, p := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod (fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le)
  have hprod_le : ∏ p ∈ n.primeFactors, p ≤ n :=
    Nat.le_of_dvd hn_pos (Nat.prod_primeFactors_dvd n)
  exact Nat.le_log_of_pow_le (by norm_num) (le_trans h2pow (le_trans hprod_le hn_le))

/-- In any finite set of Gaussian integers, at most 8 elements have norm equal to a given prime `p`. -/
lemma card_gaussian_norm_eq_prime_le (S : Finset GaussianInt) {p : ℕ} (hp : Nat.Prime p) :
    (S.filter (fun w => w.norm.natAbs = p)).card ≤ 8 := by
  set F := S.filter (fun w => w.norm.natAbs = p)
  rcases F.eq_empty_or_nonempty with hF_empty | ⟨w₀, hw₀⟩
  · simp [hF_empty]
  · have hnorm_eq : ∀ w : GaussianInt, w.norm.natAbs = p →
        w.re.natAbs ^ 2 + w.im.natAbs ^ 2 = p := by
      intro w hw
      have hnn : 0 ≤ w.norm := by rw [gnorm_eq]; positivity
      have hz : (w.re.natAbs : ℤ) ^ 2 + (w.im.natAbs : ℤ) ^ 2 = (p : ℤ) := by
        rw [Int.natAbs_sq, Int.natAbs_sq, ← gnorm_eq, ← hw, Int.natAbs_of_nonneg hnn]
      exact_mod_cast hz
    have hw₀_p : w₀.re.natAbs ^ 2 + w₀.im.natAbs ^ 2 = p :=
      hnorm_eq w₀ (Finset.mem_filter.mp hw₀).2
    set a := (w₀.re.natAbs : ℤ)
    set b := (w₀.im.natAbs : ℤ)
    set L : List GaussianInt :=
      [⟨a, b⟩, ⟨a, -b⟩, ⟨-a, b⟩, ⟨-a, -b⟩, ⟨b, a⟩, ⟨b, -a⟩, ⟨-b, a⟩, ⟨-b, -a⟩]
    have hsub : F ⊆ L.toFinset := by
      intro w hw
      have hwp : w.re.natAbs ^ 2 + w.im.natAbs ^ 2 = p :=
        hnorm_eq w (Finset.mem_filter.mp hw).2
      have huniq := prime_sum_two_sq_unique hp hwp hw₀_p
      rw [List.mem_toFinset]
      have hre_cases : ∀ m : ℕ, w.re.natAbs = m → w.re = (m : ℤ) ∨ w.re = -(m : ℤ) := by
        intro m hm
        have := Int.natAbs_eq w.re
        omega
      have him_cases : ∀ m : ℕ, w.im.natAbs = m → w.im = (m : ℤ) ∨ w.im = -(m : ℤ) := by
        intro m hm
        have := Int.natAbs_eq w.im
        omega
      rcases huniq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rcases hre_cases w₀.re.natAbs h1 with hr | hr <;>
          rcases him_cases w₀.im.natAbs h2 with hi | hi
        · simp [L, show w = ⟨a, b⟩ by ext <;> assumption]
        · simp [L, show w = ⟨a, -b⟩ by ext <;> assumption]
        · simp [L, show w = ⟨-a, b⟩ by ext <;> assumption]
        · simp [L, show w = ⟨-a, -b⟩ by ext <;> assumption]
      · rcases hre_cases w₀.im.natAbs h1 with hr | hr <;>
          rcases him_cases w₀.re.natAbs h2 with hi | hi
        · simp [L, show w = ⟨b, a⟩ by ext <;> assumption]
        · simp [L, show w = ⟨b, -a⟩ by ext <;> assumption]
        · simp [L, show w = ⟨-b, a⟩ by ext <;> assumption]
        · simp [L, show w = ⟨-b, -a⟩ by ext <;> assumption]
    calc F.card ≤ L.toFinset.card := Finset.card_le_card hsub
      _ ≤ L.length := List.toFinset_card_le L
      _ = 8 := rfl

/-- Bounding box of Gaussian integers of exact `norm.natAbs = N`. -/
def gaussNormBox (N : ℕ) : Finset GaussianInt :=
  (((Finset.Icc (-(N : ℤ)) (N : ℤ)) ×ˢ (Finset.Icc (-(N : ℤ)) (N : ℤ))).image
    (fun xy : ℤ × ℤ => (⟨xy.1, xy.2⟩ : GaussianInt))).filter
    (fun u => u.norm.natAbs = N)

lemma mem_gaussNormBox_of_norm_eq {u : GaussianInt} {N : ℕ} (hu : u.norm = (N : ℤ)) :
    u ∈ gaussNormBox N := by
  unfold gaussNormBox
  simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_product, Finset.mem_Icc]
  refine ⟨⟨(u.re, u.im), ?_, by ext <;> rfl⟩, ?_⟩
  · have hsq : u.re ^ 2 + u.im ^ 2 = (N : ℤ) := by rw [← gnorm_eq, hu]
    have hN : (N : ℤ) ≤ (N : ℤ) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℤ) N]
    have hre2 : u.re ^ 2 ≤ (N : ℤ) ^ 2 := by nlinarith [sq_nonneg u.im]
    have him2 : u.im ^ 2 ≤ (N : ℤ) ^ 2 := by nlinarith [sq_nonneg u.re]
    exact ⟨abs_le_of_sq_le_sq' hre2 (Nat.cast_nonneg N),
      abs_le_of_sq_le_sq' him2 (Nat.cast_nonneg N)⟩
  · rw [hu]
    exact Int.natAbs_natCast N

/-- At most 64 elements of `primaryPrimitiveSet M` have norm equal to a semiprime `p * q`. -/
lemma card_primaryPrimitiveSet_norm_eq_semiprime_le (M : ℕ) {p q : ℕ}
    (hp : Nat.Prime p) (hq : Nat.Prime q) :
    ((primaryPrimitiveSet M).filter (fun w => w.norm.natAbs = p * q)).card ≤ 64 := by
  set F := (primaryPrimitiveSet M).filter (fun w => w.norm.natAbs = p * q)
  have hsub : F ⊆ (gaussNormBox p ×ˢ gaussNormBox q).image (fun uv => uv.1 * uv.2) := by
    intro w hw
    rcases Finset.mem_filter.mp hw with ⟨hw_pp, hw_norm⟩
    rcases mem_primaryPrimitiveSet_iff.mp hw_pp with ⟨_, _, hw_prim, hw_primit⟩
    have hodd : Odd w.norm := odd_norm_of_isPrimary hw_prim
    have hdvd : p ∣ w.norm.natAbs := by rw [hw_norm]; exact dvd_mul_right p q
    obtain ⟨w₁, ⟨_, hw₁_dvd, hw₁_norm⟩, _⟩ :=
      exists_unique_primary_dvd_of_dvd_norm hw_primit hodd hdvd
    rcases hw₁_dvd with ⟨w₂, hw_eq⟩
    have hw_nn : 0 ≤ w.norm := by rw [gnorm_eq]; positivity
    have hw_norm_z : w.norm = (p : ℤ) * (q : ℤ) := by
      have h1 : w.norm = ((w.norm.natAbs : ℕ) : ℤ) := (Int.natAbs_of_nonneg hw_nn).symm
      rw [h1, hw_norm]
      push_cast
      ring
    have hw₂_norm : w₂.norm = (q : ℤ) := by
      have hmul_norm : w.norm = w₁.norm * w₂.norm := by
        rw [hw_eq, Zsqrtd.norm_mul]
      rw [hw_norm_z, hw₁_norm] at hmul_norm
      have hp_ne : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
      exact mul_left_cancel₀ hp_ne hmul_norm.symm
    rw [Finset.mem_image]
    exact ⟨(w₁, w₂), Finset.mem_product.mpr
      ⟨mem_gaussNormBox_of_norm_eq hw₁_norm, mem_gaussNormBox_of_norm_eq hw₂_norm⟩, hw_eq.symm⟩
  have hp_card : (gaussNormBox p).card ≤ 8 := by
    unfold gaussNormBox
    exact card_gaussian_norm_eq_prime_le _ hp
  have hq_card : (gaussNormBox q).card ≤ 8 := by
    unfold gaussNormBox
    exact card_gaussian_norm_eq_prime_le _ hq
  calc F.card
      ≤ ((gaussNormBox p ×ˢ gaussNormBox q).image (fun uv => uv.1 * uv.2)).card :=
        Finset.card_le_card hsub
    _ ≤ (gaussNormBox p ×ˢ gaussNormBox q).card := Finset.card_image_le
    _ = (gaussNormBox p).card * (gaussNormBox q).card := Finset.card_product _ _
    _ ≤ 8 * 8 := Nat.mul_le_mul hp_card hq_card
    _ = 64 := by norm_num

/-- Divisor multiplicity bound `<= 100 * (Nat.log 2 X + 1)^2` for prime-supported `α`. -/
lemma prime_support_div_mult_bound {X M : ℕ} {α : ℕ → ℝ}
    (hα : ∀ m, α m ≠ 0 → Nat.Prime m) :
    ∀ n ∈ Finset.Icc 2 X,
      ((Finset.Icc M (2 * M)).filter (fun m => α m ≠ 0 ∧ m ∣ n)).card ≤
        100 * (Nat.log 2 X + 1) ^ 2 := by
  intro n hn
  rcases Finset.mem_Icc.mp hn with ⟨hn2, hnX⟩
  have hsub : (Finset.Icc M (2 * M)).filter (fun m => α m ≠ 0 ∧ m ∣ n) ⊆ n.primeFactors := by
    intro m hm
    rcases Finset.mem_filter.mp hm with ⟨_, hne, hdvd⟩
    exact Nat.mem_primeFactors.mpr ⟨hα m hne, hdvd, by omega⟩
  have hcard : ((Finset.Icc M (2 * M)).filter (fun m => α m ≠ 0 ∧ m ∣ n)).card ≤ Nat.log 2 X :=
    le_trans (Finset.card_le_card hsub) (primeFactors_card_le_log (by omega) hnX)
  have hexp : (Nat.log 2 X + 1) ^ 2 = (Nat.log 2 X) ^ 2 + 2 * Nat.log 2 X + 1 := by ring
  omega

/-- Primary Gaussian multiplicity bound `<= 400 * (Nat.log 2 X + 1)^2` for prime-supported `α`. -/
lemma prime_support_gauss_mult_bound {X M : ℕ} {α : ℕ → ℝ}
    (hα : ∀ m, α m ≠ 0 → Nat.Prime m) :
    ∀ n ∈ Finset.Icc 2 X,
      ((primaryPrimitiveSet M).filter (fun w => α w.norm.natAbs ≠ 0 ∧ w.norm.natAbs ∣ n)).card ≤
        400 * (Nat.log 2 X + 1) ^ 2 := by
  intro n hn
  rcases Finset.mem_Icc.mp hn with ⟨hn2, hnX⟩
  set F := (primaryPrimitiveSet M).filter (fun w => α w.norm.natAbs ≠ 0 ∧ w.norm.natAbs ∣ n)
  have hsub : F ⊆ n.primeFactors.biUnion
      (fun p => (primaryPrimitiveSet M).filter (fun w => w.norm.natAbs = p)) := by
    intro w hw
    rcases Finset.mem_filter.mp hw with ⟨hw_pp, hne, hdvd⟩
    rw [Finset.mem_biUnion]
    exact ⟨w.norm.natAbs, Nat.mem_primeFactors.mpr ⟨hα _ hne, hdvd, by omega⟩,
      Finset.mem_filter.mpr ⟨hw_pp, rfl⟩⟩
  have hcard_le : F.card ≤ 8 * n.primeFactors.card := by
    calc F.card
        ≤ (n.primeFactors.biUnion
            (fun p => (primaryPrimitiveSet M).filter (fun w => w.norm.natAbs = p))).card :=
          Finset.card_le_card hsub
      _ ≤ ∑ p ∈ n.primeFactors,
            ((primaryPrimitiveSet M).filter (fun w => w.norm.natAbs = p)).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _p ∈ n.primeFactors, 8 :=
          Finset.sum_le_sum (fun p hp =>
            card_gaussian_norm_eq_prime_le _ (Nat.prime_of_mem_primeFactors hp))
      _ = 8 * n.primeFactors.card := by simp [mul_comm]
  have hpf : n.primeFactors.card ≤ Nat.log 2 X := primeFactors_card_le_log (by omega) hnX
  have hexp : (Nat.log 2 X + 1) ^ 2 = (Nat.log 2 X) ^ 2 + 2 * Nat.log 2 X + 1 := by ring
  omega

/-- Divisor multiplicity bound `<= 100 * (Nat.log 2 X + 1)^2` for semiprime-supported `α`. -/
lemma semiprime_support_div_mult_bound {X M : ℕ} {α : ℕ → ℝ}
    (hα : ∀ m, α m ≠ 0 → ∃ p q, Nat.Prime p ∧ Nat.Prime q ∧ m = p * q) :
    ∀ n ∈ Finset.Icc 2 X,
      ((Finset.Icc M (2 * M)).filter (fun m => α m ≠ 0 ∧ m ∣ n)).card ≤
        100 * (Nat.log 2 X + 1) ^ 2 := by
  intro n hn
  rcases Finset.mem_Icc.mp hn with ⟨hn2, hnX⟩
  set P := (n.primeFactors ×ˢ n.primeFactors).image (fun pq => pq.1 * pq.2)
  have hsub : (Finset.Icc M (2 * M)).filter (fun m => α m ≠ 0 ∧ m ∣ n) ⊆ P := by
    intro m hm
    rcases Finset.mem_filter.mp hm with ⟨_, hne, hdvd⟩
    rcases hα m hne with ⟨p, q, hp, hq, rfl⟩
    rw [Finset.mem_image]
    exact ⟨(p, q), Finset.mem_product.mpr
      ⟨Nat.mem_primeFactors.mpr ⟨hp, dvd_trans (dvd_mul_right p q) hdvd, by omega⟩,
       Nat.mem_primeFactors.mpr ⟨hq, dvd_trans (dvd_mul_left q p) hdvd, by omega⟩⟩, rfl⟩
  have hP_card : P.card ≤ n.primeFactors.card * n.primeFactors.card :=
    le_trans Finset.card_image_le (by rw [Finset.card_product])
  have hpf : n.primeFactors.card ≤ Nat.log 2 X := primeFactors_card_le_log (by omega) hnX
  have hsq : n.primeFactors.card * n.primeFactors.card ≤ (Nat.log 2 X) ^ 2 := by
    rw [sq]; exact Nat.mul_le_mul hpf hpf
  have hcard : ((Finset.Icc M (2 * M)).filter (fun m => α m ≠ 0 ∧ m ∣ n)).card ≤
      (Nat.log 2 X) ^ 2 :=
    le_trans (Finset.card_le_card hsub) (le_trans hP_card hsq)
  have hexp : (Nat.log 2 X + 1) ^ 2 = (Nat.log 2 X) ^ 2 + 2 * Nat.log 2 X + 1 := by ring
  omega

/-- Primary Gaussian multiplicity bound `<= 400 * (Nat.log 2 X + 1)^2` for semiprime-supported `α`. -/
lemma semiprime_support_gauss_mult_bound {X M : ℕ} {α : ℕ → ℝ}
    (hα : ∀ m, α m ≠ 0 → ∃ p q, Nat.Prime p ∧ Nat.Prime q ∧ m = p * q) :
    ∀ n ∈ Finset.Icc 2 X,
      ((primaryPrimitiveSet M).filter (fun w => α w.norm.natAbs ≠ 0 ∧ w.norm.natAbs ∣ n)).card ≤
        400 * (Nat.log 2 X + 1) ^ 2 := by
  intro n hn
  rcases Finset.mem_Icc.mp hn with ⟨hn2, hnX⟩
  set Pairs := n.primeFactors ×ˢ n.primeFactors
  set F := (primaryPrimitiveSet M).filter (fun w => α w.norm.natAbs ≠ 0 ∧ w.norm.natAbs ∣ n)
  have hsub : F ⊆ Pairs.biUnion
      (fun pq => (primaryPrimitiveSet M).filter (fun w => w.norm.natAbs = pq.1 * pq.2)) := by
    intro w hw
    rcases Finset.mem_filter.mp hw with ⟨hw_pp, hne, hdvd⟩
    rcases hα w.norm.natAbs hne with ⟨p, q, hp, hq, heq⟩
    rw [heq] at hdvd
    rw [Finset.mem_biUnion]
    exact ⟨(p, q), Finset.mem_product.mpr
      ⟨Nat.mem_primeFactors.mpr ⟨hp, dvd_trans (dvd_mul_right p q) hdvd, by omega⟩,
       Nat.mem_primeFactors.mpr ⟨hq, dvd_trans (dvd_mul_left q p) hdvd, by omega⟩⟩,
      Finset.mem_filter.mpr ⟨hw_pp, heq⟩⟩
  have hcard_le : F.card ≤ 64 * Pairs.card := by
    calc F.card
        ≤ (Pairs.biUnion
            (fun pq => (primaryPrimitiveSet M).filter
              (fun w => w.norm.natAbs = pq.1 * pq.2))).card :=
          Finset.card_le_card hsub
      _ ≤ ∑ pq ∈ Pairs,
            ((primaryPrimitiveSet M).filter (fun w => w.norm.natAbs = pq.1 * pq.2)).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _pq ∈ Pairs, 64 :=
          Finset.sum_le_sum (fun pq hpq =>
            card_primaryPrimitiveSet_norm_eq_semiprime_le M
              (Nat.prime_of_mem_primeFactors (Finset.mem_product.mp hpq).1)
              (Nat.prime_of_mem_primeFactors (Finset.mem_product.mp hpq).2))
      _ = 64 * Pairs.card := by simp [mul_comm]
  have hpf : n.primeFactors.card ≤ Nat.log 2 X := primeFactors_card_le_log (by omega) hnX
  have hPairs : Pairs.card ≤ (Nat.log 2 X) ^ 2 := by
    rw [Finset.card_product, sq]
    exact Nat.mul_le_mul hpf hpf
  have hexp : (Nat.log 2 X + 1) ^ 2 = (Nat.log 2 X) ^ 2 + 2 * Nat.log 2 X + 1 := by ring
  omega

end MultiplicityBounds

section SquareDivisorBoxBound

/-- For any odd prime `q` with `b < q` (`1 <= b`) and `2 * K < q^2`, at most one `k in [1, K]`
    satisfies `q^2 | (2*k)^2 + (b^2)^2`. -/
lemma countEvenCong_sq_prime_le_one {K b q : ℕ} (hq : Nat.Prime q) (hq2 : 2 < q)
    (hb1 : 1 ≤ b) (hbq : b < q) (hK : 2 * K < q ^ 2) :
    countEvenCong (b ^ 2) (q ^ 2) K ≤ 1 := by
  unfold countEvenCong
  refine Finset.card_le_one.mpr ?_
  intro k₁ hk₁ k₂ hk₂
  by_contra hne
  wlog hlt : k₁ < k₂ generalizing k₁ k₂
  · exact this k₂ hk₂ k₁ hk₁ (Ne.symm hne) (by omega)
  rcases Finset.mem_filter.mp hk₁ with ⟨hk₁_Icc, hdvd₁⟩
  rcases Finset.mem_filter.mp hk₂ with ⟨hk₂_Icc, hdvd₂⟩
  rcases Finset.mem_Icc.mp hk₁_Icc with ⟨_, _⟩
  rcases Finset.mem_Icc.mp hk₂_Icc with ⟨_, hk₂_le⟩
  have hadd_eq :
      (2 * k₂) ^ 2 + (b ^ 2) ^ 2 =
        ((2 * k₁) ^ 2 + (b ^ 2) ^ 2) + 4 * ((k₂ - k₁) * (k₁ + k₂)) := by
    obtain ⟨d, hd⟩ : ∃ d, k₂ = k₁ + d := ⟨k₂ - k₁, by omega⟩
    have hsub : k₂ - k₁ = d := by omega
    rw [hsub, hd]
    ring
  have hdvd_diff : q ^ 2 ∣ 4 * ((k₂ - k₁) * (k₁ + k₂)) := by
    rw [hadd_eq] at hdvd₂
    exact (Nat.dvd_add_right hdvd₁).mp hdvd₂
  have hcop_q2 : Nat.Coprime q 2 :=
    (hq.coprime_iff_not_dvd).mpr (fun h => absurd (Nat.le_of_dvd (by norm_num) h) (by omega))
  have hcop_q2_4 : Nat.Coprime (q ^ 2) 4 := by
    change Nat.Coprime (q ^ 2) (2 ^ 2)
    exact (hcop_q2.pow_left 2).pow_right 2
  have hdvd_prod : q ^ 2 ∣ (k₂ - k₁) * (k₁ + k₂) :=
    hcop_q2_4.dvd_of_dvd_mul_left hdvd_diff
  have hnot_both : ¬ (q ∣ k₂ - k₁ ∧ q ∣ k₁ + k₂) := by
    rintro ⟨hd1, hd2⟩
    have hd_2k1 : q ∣ 2 * k₁ := by
      have hsum : (k₁ + k₂) - (k₂ - k₁) = 2 * k₁ := by omega
      rw [← hsum]
      exact Nat.dvd_sub hd2 hd1
    have hd_sq : q ∣ (2 * k₁) ^ 2 := dvd_trans hd_2k1 (by use 2 * k₁; ring)
    have hd_all : q ∣ (2 * k₁) ^ 2 + (b ^ 2) ^ 2 :=
      dvd_trans (by use q; ring : q ∣ q ^ 2) hdvd₁
    have hd_b4 : q ∣ (b ^ 2) ^ 2 := (Nat.dvd_add_right hd_sq).mp hd_all
    have hd_b2 : q ∣ b ^ 2 := hq.dvd_of_dvd_pow hd_b4
    have hd_b : q ∣ b := hq.dvd_of_dvd_pow hd_b2
    have := Nat.le_of_dvd hb1 hd_b
    omega
  by_cases hq_sub : q ∣ k₂ - k₁
  · have hnot_add : ¬ q ∣ k₁ + k₂ := fun h => hnot_both ⟨hq_sub, h⟩
    have hcop_add : Nat.Coprime (q ^ 2) (k₁ + k₂) :=
      ((hq.coprime_iff_not_dvd).mpr hnot_add).pow_left 2
    have hq2_sub : q ^ 2 ∣ k₂ - k₁ := hcop_add.dvd_of_dvd_mul_right hdvd_prod
    have := Nat.le_of_dvd (by omega : 0 < k₂ - k₁) hq2_sub
    omega
  · have hcop_sub : Nat.Coprime (q ^ 2) (k₂ - k₁) :=
      ((hq.coprime_iff_not_dvd).mpr hq_sub).pow_left 2
    have hq2_add : q ^ 2 ∣ k₁ + k₂ := hcop_sub.dvd_of_dvd_mul_left hdvd_prod
    have := Nat.le_of_dvd (by omega : 0 < k₁ + k₂) hq2_add
    omega

/-- Sum of `boxPrimeCount X n` over `n in [2, X]` divisible by `q^2` is at most `boxP2 X`
    whenever `q` is prime with `boxP2 X < q` and `2 * boxK X < q^2`. -/
lemma sum_boxPrimeCount_sq_prime_dvd_le {X q : ℕ} (hX : 100000 ≤ X)
    (hq : Nat.Prime q) (hq_gt : boxP2 X < q) (hK : 2 * boxK X < q ^ 2) :
    ∑ n ∈ (Finset.Icc 2 X).filter (fun n => q ^ 2 ∣ n), boxPrimeCount X n ≤ boxP2 X := by
  have hbp := box_params_ge hX
  have hq2 : 2 < q := by
    have h4 : 4 ≤ boxP2 X := le_trans hbp.1 hbp.2.1
    omega
  rw [sum_boxPrimeCount_dvd_eq X (q ^ 2) hX]
  calc ∑ p ∈ boxPrimes X, countEvenCong (p ^ 2) (q ^ 2) (boxK X)
      ≤ ∑ _p ∈ boxPrimes X, 1 := by
        apply Finset.sum_le_sum
        intro p hp
        rcases mem_boxPrimes_iff.mp hp with ⟨hIcc, hp_prime⟩
        exact countEvenCong_sq_prime_le_one hq hq2 hp_prime.pos
          (lt_of_le_of_lt (Finset.mem_Icc.mp hIcc).2 hq_gt) hK
    _ = (boxPrimes X).card := by simp
    _ ≤ boxP2 X := by
      have hsub : boxPrimes X ⊆ Finset.Icc 1 (boxP2 X) := by
        intro p hp
        rcases mem_boxPrimes_iff.mp hp with ⟨hIcc, hp_prime⟩
        exact Finset.mem_Icc.mpr ⟨hp_prime.pos, (Finset.mem_Icc.mp hIcc).2⟩
      calc (boxPrimes X).card ≤ (Finset.Icc 1 (boxP2 X)).card := Finset.card_le_card hsub
        _ = boxP2 X := by simp

/-- Sum of `boxRoughSeqPiecewise X z₀ H n` over `n in [2, X]` divisible by `q^2` is at most
    `boxP2 X` whenever `q` is prime with `boxP2 X < q` and `2 * boxK X < q^2`. -/
lemma sum_boxRoughSeqPiecewise_sq_prime_dvd_le {X z₀ H q : ℕ}
    (hX : 100000 ≤ X) (hz : z₀ ≤ boxP1 X) (hH : 1 ≤ H)
    (hq : Nat.Prime q) (hq_gt : boxP2 X < q) (hK : 2 * boxK X < q ^ 2) :
    ∑ n ∈ (Finset.Icc 2 X).filter (fun n => q ^ 2 ∣ n),
      boxRoughSeqPiecewise X z₀ H n ≤ (boxP2 X : ℝ) := by
  have hbp := box_params_ge hX
  have hq2 : 2 < q := by
    have h4 : 4 ≤ boxP2 X := le_trans hbp.1 hbp.2.1
    omega
  unfold boxRoughSeqPiecewise
  rw [Finset.sum_comm]
  have hper_j : ∀ j ∈ Finset.range H,
      ∑ n ∈ (Finset.Icc 2 X).filter (fun n => q ^ 2 ∣ n),
        piecewiseWeight X z₀ H j * (boxRoughCountOn X z₀ H j n : ℝ) ≤
      ((subRoughs X z₀ H j).card : ℝ) := by
    intro j hj
    have hj_lt : j < H := Finset.mem_range.mp hj
    rw [← Finset.mul_sum]
    have hw_le : piecewiseWeight X z₀ H j ≤ 1 := piecewiseWeight_le_one hX hz
    have hsum_nat :
        (∑ n ∈ (Finset.Icc 2 X).filter (fun n => q ^ 2 ∣ n), boxRoughCountOn X z₀ H j n) ≤
        (subRoughs X z₀ H j).card := by
      rw [sum_boxRoughCountOn_dvd_eq hX hH hj_lt]
      calc ∑ b ∈ subRoughs X z₀ H j, countEvenCong (b ^ 2) (q ^ 2) (boxK X)
          ≤ ∑ _b ∈ subRoughs X z₀ H j, 1 := by
            apply Finset.sum_le_sum
            intro b hb
            have hb_mem := mem_roughInterval_iff.mp hb
            have hb_ge : boxP1 X ≤ b :=
              le_trans (boxP1_le_subLeft_add_one hX) (by omega : subLeft X H j + 1 ≤ b)
            have hb1 : 1 ≤ b := le_trans (by norm_num : 1 ≤ 4) (le_trans hbp.1 hb_ge)
            have hb_le : b ≤ boxP2 X := le_trans hb_mem.2.1 (subRight_le_boxP2 hX hH hj_lt)
            exact countEvenCong_sq_prime_le_one hq hq2 hb1 (lt_of_le_of_lt hb_le hq_gt) hK
        _ = (subRoughs X z₀ H j).card := by simp
    have hsum_r :
        (∑ n ∈ (Finset.Icc 2 X).filter (fun n => q ^ 2 ∣ n), (boxRoughCountOn X z₀ H j n : ℝ)) ≤
        ((subRoughs X z₀ H j).card : ℝ) := by
      exact_mod_cast hsum_nat
    have hnn : 0 ≤ ∑ n ∈ (Finset.Icc 2 X).filter (fun n => q ^ 2 ∣ n),
        (boxRoughCountOn X z₀ H j n : ℝ) :=
      Finset.sum_nonneg (fun _ _ => Nat.cast_nonneg _)
    calc piecewiseWeight X z₀ H j *
            ∑ n ∈ (Finset.Icc 2 X).filter (fun n => q ^ 2 ∣ n), (boxRoughCountOn X z₀ H j n : ℝ)
        ≤ 1 * ∑ n ∈ (Finset.Icc 2 X).filter (fun n => q ^ 2 ∣ n),
            (boxRoughCountOn X z₀ H j n : ℝ) :=
          mul_le_mul_of_nonneg_right hw_le hnn
      _ ≤ ((subRoughs X z₀ H j).card : ℝ) := by linarith
  have hsum_j :
      ∑ j ∈ Finset.range H,
        ∑ n ∈ (Finset.Icc 2 X).filter (fun n => q ^ 2 ∣ n),
          piecewiseWeight X z₀ H j * (boxRoughCountOn X z₀ H j n : ℝ) ≤
      ∑ j ∈ Finset.range H, ((subRoughs X z₀ H j).card : ℝ) :=
    Finset.sum_le_sum hper_j
  have hsum_card :
      (∑ j ∈ Finset.range H, ((subRoughs X z₀ H j).card : ℝ)) =
      ((boxRoughs X z₀).card : ℝ) := by
    exact_mod_cast sum_card_subRoughs_eq hX hH
  have hrough_le : (boxRoughs X z₀).card ≤ boxP2 X := by
    have hsub : boxRoughs X z₀ ⊆ Finset.Icc 1 (boxP2 X) := by
      intro b hb
      have hbIcc := (mem_boxRoughs_iff.mp hb).1
      have hbp1 : 1 ≤ boxP1 X := le_trans (by norm_num : 1 ≤ 4) hbp.1
      exact Finset.mem_Icc.mpr
        ⟨le_trans hbp1 (Finset.mem_Icc.mp hbIcc).1, (Finset.mem_Icc.mp hbIcc).2⟩
    calc (boxRoughs X z₀).card ≤ (Finset.Icc 1 (boxP2 X)).card := Finset.card_le_card hsub
      _ = boxP2 X := by simp
  have hrough_r : ((boxRoughs X z₀).card : ℝ) ≤ (boxP2 X : ℝ) := by exact_mod_cast hrough_le
  linarith

/-- Combined Square-Divisor Box Bound: `sum_{n in [2, X], q^2 | n} (f_A n + f_B n) <= 2 * boxP2 X`. -/
theorem sum_box_sq_prime_dvd_le {X z₀ H q : ℕ}
    (hX : 100000 ≤ X) (hz : z₀ ≤ boxP1 X) (hH : 1 ≤ H)
    (hq : Nat.Prime q) (hq_gt : boxP2 X < q) (hK : 2 * boxK X < q ^ 2) :
    ∑ n ∈ (Finset.Icc 2 X).filter (fun n => q ^ 2 ∣ n),
      ((boxPrimeCount X n : ℝ) + boxRoughSeqPiecewise X z₀ H n) ≤
    2 * (boxP2 X : ℝ) := by
  rw [Finset.sum_add_distrib]
  have h1 : (∑ n ∈ (Finset.Icc 2 X).filter (fun n => q ^ 2 ∣ n), (boxPrimeCount X n : ℝ)) ≤
      (boxP2 X : ℝ) := by
    exact_mod_cast sum_boxPrimeCount_sq_prime_dvd_le hX hq hq_gt hK
  have h2 := sum_boxRoughSeqPiecewise_sq_prime_dvd_le hX hz hH hq hq_gt hK
  linarith

end SquareDivisorBoxBound

end Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4
