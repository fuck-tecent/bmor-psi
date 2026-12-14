import Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4.BoxSmoothSequence
import Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4.LargeSieve
import Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4.GaussianFactorization

open scoped BigOperators

namespace Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4

/-!
# Extended Type I Distribution for Box Primes via Reciprocity and Large Sieve

This module extends the Type I level of distribution for `boxPrimeCount X` beyond `X^(1/2)`
up to `D = X^(0.56)` using:
1. Finite Fourier inversion on `Z / d Z` smoothed by a 3-fold discrete box convolution weight,
2. Primary Gaussian factorization `d = u^2 + v^2` and the elementary reciprocity identity
   `v * nu = u + k * d  ==>  nu / d = k / v + u / (v * d)` with `max(|u|, |v|) ~ sqrt(d)`,
3. Abel summation by parts and `additive_large_sieve_farey`,
4. Selberg's upper bound sieve to bound the narrow strip `p in [X^(1/2 - delta), sqrt X]`.
-/

section FiniteFourierTools

/-- Finite Fourier orthogonality on `Finset.range d`:
    `sum_{h < d} e(h * a / d)` equals `d` if `d | a`, and `0` otherwise. -/
lemma sum_eExp_div_eq_ite {d : ℕ} (hd : 1 ≤ d) (a : ℤ) :
    (∑ h ∈ Finset.range d, eExp (((h : ℝ) * (a : ℝ)) / (d : ℝ))) =
      if (d : ℤ) ∣ a then (d : ℂ) else 0 := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hpow : ∀ h : ℕ, eExp (((h : ℝ) * (a : ℝ)) / (d : ℝ)) = (eExp ((a : ℝ) / (d : ℝ))) ^ h := by
    intro h
    rw [← eExp_mul_nat]
    congr 1; ring
  simp_rw [hpow]
  by_cases hdvd : (d : ℤ) ∣ a
  · rw [if_pos hdvd]
    rcases hdvd with ⟨k, rfl⟩
    have h1 : eExp (((d : ℝ) * (k : ℝ)) / (d : ℝ)) = 1 := by
      have hdiv : ((d : ℝ) * (k : ℝ)) / (d : ℝ) = (k : ℝ) := by field_simp
      rw [hdiv, eExp_int]
    have hrew : ∀ h ∈ Finset.range d, eExp ((((d : ℤ) * k : ℤ) : ℝ) / (d : ℝ)) ^ h = 1 := by
      intro h _
      push_cast
      rw [h1, one_pow]
    rw [Finset.sum_congr rfl hrew]
    simp
  · rw [if_neg hdvd]
    set ζ : ℂ := eExp ((a : ℝ) / (d : ℝ))
    have hζ_ne : ζ ≠ 1 := by
      intro h1
      have hnorm : ‖ζ - 1‖ = 0 := by rw [h1, sub_self, norm_zero]
      have hge := norm_eExp_sub_one_ge ((a : ℝ) / (d : ℝ))
      have hdist0 : distInt ((a : ℝ) / (d : ℝ)) = 0 := by
        have hnn := distInt_nonneg ((a : ℝ) / (d : ℝ))
        linarith
      unfold distInt at hdist0
      have heq : (a : ℝ) / (d : ℝ) = (round ((a : ℝ) / (d : ℝ)) : ℝ) :=
        sub_eq_zero.mp (abs_eq_zero.mp hdist0)
      have ha_eq : (a : ℝ) = (d : ℝ) * (round ((a : ℝ) / (d : ℝ)) : ℝ) := by
        have hmul := congrArg (fun x : ℝ => x * (d : ℝ)) heq
        rw [div_mul_cancel₀ _ hd_pos.ne'] at hmul
        linarith
      have ha_int : a = (d : ℤ) * round ((a : ℝ) / (d : ℝ)) := by exact_mod_cast ha_eq
      exact hdvd ⟨round ((a : ℝ) / (d : ℝ)), ha_int⟩
    have hζd : ζ ^ d = 1 := by
      dsimp only [ζ]
      rw [← eExp_mul_nat]
      have hmul : (d : ℝ) * ((a : ℝ) / (d : ℝ)) = (a : ℝ) := by field_simp
      rw [hmul, eExp_int]
    have hgeom := geom_sum_mul ζ d
    rw [hζd, sub_self] at hgeom
    exact mul_eq_zero.mp hgeom |>.resolve_right (sub_ne_zero.mpr hζ_ne)

/-- Geometric exponential sum bound over an integer interval `[A, B]` (`A <= B`). -/
lemma norm_sum_eExp_Icc_int_le (A B : ℤ) (θ : ℝ) :
    ‖∑ k ∈ Finset.Icc A B, eExp ((k : ℝ) * θ)‖ ≤
      ((Finset.Icc A B).card : ℝ) := by
  calc ‖∑ k ∈ Finset.Icc A B, eExp ((k : ℝ) * θ)‖
      ≤ ∑ k ∈ Finset.Icc A B, ‖eExp ((k : ℝ) * θ)‖ := norm_sum_le _ _
    _ = ∑ _k ∈ Finset.Icc A B, (1 : ℝ) := by
          apply Finset.sum_congr rfl; intro k _; exact eExp_norm _
    _ = ((Finset.Icc A B).card : ℝ) := by simp

/-- Geometric exponential sum bound in terms of `1 / (2 * distInt θ)` when `distInt θ > 0`. -/
lemma norm_sum_eExp_Icc_int_le_inv_dist (A B : ℤ) {θ : ℝ} (hθ : 0 < distInt θ) :
    ‖∑ k ∈ Finset.Icc A B, eExp ((k : ℝ) * θ)‖ ≤ 1 / (2 * distInt θ) := by
  by_cases hAB : B < A
  · have hemp : Finset.Icc A B = ∅ := Finset.Icc_eq_empty (by omega)
    rw [hemp, Finset.sum_empty, norm_zero]
    positivity
  push_neg at hAB
  set N : ℕ := (B - A + 1).toNat
  have hN_cast : (N : ℤ) = B - A + 1 := Int.toNat_of_nonneg (by omega)
  have hrew : (∑ k ∈ Finset.Icc A B, eExp ((k : ℝ) * θ)) =
      eExp ((A : ℝ) * θ) * ∑ j ∈ Finset.range N, (eExp θ) ^ j := by
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun k _ => (k - A).toNat) ?_ ?_ ?_ ?_
    · intro k hk
      rw [Finset.mem_Icc] at hk
      rw [Finset.mem_range]
      omega
    · intro k₁ hk₁ k₂ hk₂ heq
      rw [Finset.mem_Icc] at hk₁ hk₂
      omega
    · intro j hj
      rw [Finset.mem_range] at hj
      refine ⟨A + (j : ℤ), Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
      omega
    · intro k hk
      rw [Finset.mem_Icc] at hk
      rw [← eExp_mul_nat, ← eExp_add]
      congr 1
      have htoNat : (((k - A).toNat : ℕ) : ℝ) = (k : ℝ) - (A : ℝ) := by
        have h1 : ((k - A).toNat : ℤ) = k - A := Int.toNat_of_nonneg (by omega)
        exact_mod_cast h1
      rw [htoNat]; ring
  rw [hrew, norm_mul, eExp_norm, one_mul]
  have hge := norm_eExp_sub_one_ge θ
  have hne : eExp θ - 1 ≠ 0 := by
    intro h0
    have : ‖eExp θ - 1‖ = 0 := by rw [h0, norm_zero]
    linarith
  have hgeom : (∑ j ∈ Finset.range N, (eExp θ) ^ j) * (eExp θ - 1) = (eExp θ) ^ N - 1 :=
    geom_sum_mul (eExp θ) N
  have hnum : ‖(eExp θ) ^ N - 1‖ ≤ 2 := by
    calc ‖(eExp θ) ^ N - 1‖ ≤ ‖(eExp θ) ^ N‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = ‖eExp θ‖ ^ N + 1 := by rw [norm_pow, norm_one]
      _ = 2 := by rw [eExp_norm, one_pow]; norm_num
  have hmul_norm : ‖∑ j ∈ Finset.range N, (eExp θ) ^ j‖ * ‖eExp θ - 1‖ ≤ 2 := by
    rw [← norm_mul, hgeom]; exact hnum
  have hpos_den : 0 < ‖eExp θ - 1‖ := lt_of_lt_of_le (by linarith) hge
  have h1 : ‖∑ j ∈ Finset.range N, (eExp θ) ^ j‖ ≤ 2 / ‖eExp θ - 1‖ :=
    (le_div_iff₀ hpos_den).mpr hmul_norm
  calc ‖∑ j ∈ Finset.range N, (eExp θ) ^ j‖
      ≤ 2 / ‖eExp θ - 1‖ := h1
    _ ≤ 2 / (4 * distInt θ) := div_le_div_of_nonneg_left (by norm_num) (by positivity) hge
    _ = 1 / (2 * distInt θ) := by ring

/-- Combined geometric sum bound: at most `min (card) (1 / (2 * distInt θ))`. -/
lemma norm_sum_eExp_Icc_int_le_min (A B : ℤ) {θ : ℝ} (hθ : 0 < distInt θ) :
    ‖∑ k ∈ Finset.Icc A B, eExp ((k : ℝ) * θ)‖ ≤
      min ((Finset.Icc A B).card : ℝ) (1 / (2 * distInt θ)) :=
  le_min (norm_sum_eExp_Icc_int_le A B θ) (norm_sum_eExp_Icc_int_le_inv_dist A B hθ)

/-- 3-fold discrete box convolution indicator on `Z`:
    counts `(j1, j2) in [1, L]^2` with `k - j1 - j2 in [A, B]`, divided by `L^2`. -/
noncomputable def boxConv3 (A B : ℤ) (L : ℕ) (k : ℤ) : ℝ :=
  if L = 0 then 0
  else ((1 : ℝ) / ((L : ℝ) ^ 2)) *
    ∑ j₁ ∈ Finset.Icc (1 : ℤ) (L : ℤ), ∑ j₂ ∈ Finset.Icc (1 : ℤ) (L : ℤ),
      if A ≤ k - j₁ - j₂ ∧ k - j₁ - j₂ ≤ B then (1 : ℝ) else 0

lemma boxConv3_nonneg (A B : ℤ) (L : ℕ) (k : ℤ) : 0 ≤ boxConv3 A B L k := by
  unfold boxConv3
  split_ifs
  · exact le_rfl
  · apply mul_nonneg (by positivity)
    apply Finset.sum_nonneg; intro j₁ _
    apply Finset.sum_nonneg; intro j₂ _
    split_ifs <;> norm_num

lemma boxConv3_le_one (A B : ℤ) (L : ℕ) (k : ℤ) : boxConv3 A B L k ≤ 1 := by
  unfold boxConv3
  split_ifs with hL
  · norm_num
  · have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hL
    have hsum : (∑ j₁ ∈ Finset.Icc (1 : ℤ) (L : ℤ), ∑ j₂ ∈ Finset.Icc (1 : ℤ) (L : ℤ),
        if A ≤ k - j₁ - j₂ ∧ k - j₁ - j₂ ≤ B then (1 : ℝ) else 0) ≤ (L : ℝ) ^ 2 := by
      calc (∑ j₁ ∈ Finset.Icc (1 : ℤ) (L : ℤ), ∑ j₂ ∈ Finset.Icc (1 : ℤ) (L : ℤ),
            if A ≤ k - j₁ - j₂ ∧ k - j₁ - j₂ ≤ B then (1 : ℝ) else 0)
          ≤ ∑ _j₁ ∈ Finset.Icc (1 : ℤ) (L : ℤ), ∑ _j₂ ∈ Finset.Icc (1 : ℤ) (L : ℤ), (1 : ℝ) := by
              apply Finset.sum_le_sum; intro j₁ _
              apply Finset.sum_le_sum; intro j₂ _
              split_ifs <;> norm_num
        _ = ((Finset.Icc (1 : ℤ) (L : ℤ)).card : ℝ) * ((Finset.Icc (1 : ℤ) (L : ℤ)).card : ℝ) := by
              simp [Finset.sum_const, nsmul_eq_mul]
        _ = (L : ℝ) ^ 2 := by
              have hc : (Finset.Icc (1 : ℤ) (L : ℤ)).card = L := by
                rw [Int.card_Icc]; omega
              rw [hc]; ring
    calc ((1 : ℝ) / (L : ℝ) ^ 2) * _ ≤ ((1 : ℝ) / (L : ℝ) ^ 2) * (L : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = 1 := by field_simp

/-- Upper envelope property: for `A = 1 - 2 * L`, `B = K`, `boxConv3` is `1` on `[1, K]`. -/
lemma boxConv3_eq_one_of_mem {K L : ℕ} (hL : 1 ≤ L) {k : ℤ} (hk1 : 1 ≤ k) (hk2 : k ≤ (K : ℤ)) :
    boxConv3 (1 - 2 * (L : ℤ)) (K : ℤ) L k = 1 := by
  unfold boxConv3
  rw [if_neg (by omega)]
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
  have hsum : (∑ j₁ ∈ Finset.Icc (1 : ℤ) (L : ℤ), ∑ j₂ ∈ Finset.Icc (1 : ℤ) (L : ℤ),
      if 1 - 2 * (L : ℤ) ≤ k - j₁ - j₂ ∧ k - j₁ - j₂ ≤ (K : ℤ) then (1 : ℝ) else 0) =
      (L : ℝ) ^ 2 := by
    have h1 : ∀ j₁ ∈ Finset.Icc (1 : ℤ) (L : ℤ), ∀ j₂ ∈ Finset.Icc (1 : ℤ) (L : ℤ),
        (if 1 - 2 * (L : ℤ) ≤ k - j₁ - j₂ ∧ k - j₁ - j₂ ≤ (K : ℤ) then (1 : ℝ) else 0) = 1 := by
      intro j₁ hj₁ j₂ hj₂
      rw [Finset.mem_Icc] at hj₁ hj₂
      rw [if_pos ⟨by omega, by omega⟩]
    calc _ = ∑ _j₁ ∈ Finset.Icc (1 : ℤ) (L : ℤ), ∑ _j₂ ∈ Finset.Icc (1 : ℤ) (L : ℤ), (1 : ℝ) := by
            apply Finset.sum_congr rfl; intro j₁ hj₁
            apply Finset.sum_congr rfl; intro j₂ hj₂
            exact h1 j₁ hj₁ j₂ hj₂
      _ = (L : ℝ) ^ 2 := by
            have hc : (Finset.Icc (1 : ℤ) (L : ℤ)).card = L := by rw [Int.card_Icc]; omega
            simp [Finset.sum_const, nsmul_eq_mul, hc, sq]
  rw [hsum]; field_simp

/-- Lower envelope support property: for `A = 1`, `B = K - 2 * L`, `boxConv3` vanishes outside `[1, K]`. -/
lemma boxConv3_eq_zero_of_not_mem {K L : ℕ} (hL : 1 ≤ L) (h2L : 2 * L ≤ K) {k : ℤ}
    (hk : ¬ (1 ≤ k ∧ k ≤ (K : ℤ))) :
    boxConv3 1 ((K : ℤ) - 2 * (L : ℤ)) L k = 0 := by
  unfold boxConv3
  rw [if_neg (by omega)]
  have hzero : (∑ j₁ ∈ Finset.Icc (1 : ℤ) (L : ℤ), ∑ j₂ ∈ Finset.Icc (1 : ℤ) (L : ℤ),
      if (1 : ℤ) ≤ k - j₁ - j₂ ∧ k - j₁ - j₂ ≤ (K : ℤ) - 2 * (L : ℤ) then (1 : ℝ) else 0) = 0 := by
    apply Finset.sum_eq_zero; intro j₁ hj₁
    apply Finset.sum_eq_zero; intro j₂ hj₂
    rw [Finset.mem_Icc] at hj₁ hj₂
    rw [if_neg]; omega
  rw [hzero, mul_zero]

/-- Support of `boxConv3 A B L` is contained in `[A + 2, B + 2 * L]`. -/
lemma boxConv3_eq_zero_outside {A B : ℤ} {L : ℕ} (hL : 1 ≤ L) {k : ℤ}
    (hk : k < A + 2 ∨ B + 2 * (L : ℤ) < k) :
    boxConv3 A B L k = 0 := by
  unfold boxConv3
  rw [if_neg (by omega)]
  have hzero : (∑ j₁ ∈ Finset.Icc (1 : ℤ) (L : ℤ), ∑ j₂ ∈ Finset.Icc (1 : ℤ) (L : ℤ),
      if A ≤ k - j₁ - j₂ ∧ k - j₁ - j₂ ≤ B then (1 : ℝ) else 0) = 0 := by
    apply Finset.sum_eq_zero; intro j₁ hj₁
    apply Finset.sum_eq_zero; intro j₂ hj₂
    rw [Finset.mem_Icc] at hj₁ hj₂
    rw [if_neg]; omega
  rw [hzero, mul_zero]

/-- Exact Fourier transform of `boxConv3 A B L` on `[A + 2, B + 2 * L]`. -/
lemma sum_boxConv3_mul_eExp {A B : ℤ} (hAB : A ≤ B) {L : ℕ} (hL : 1 ≤ L) (θ : ℝ) :
    (∑ k ∈ Finset.Icc (A + 2) (B + 2 * (L : ℤ)), (boxConv3 A B L k : ℂ) * eExp ((k : ℝ) * θ)) =
      ((1 : ℂ) / ((L : ℂ) ^ 2)) *
        (∑ m ∈ Finset.Icc A B, eExp ((m : ℝ) * θ)) *
        (∑ j ∈ Finset.Icc (1 : ℤ) (L : ℤ), eExp ((j : ℝ) * θ)) ^ 2 := by
  have hrew : ∀ k ∈ Finset.Icc (A + 2) (B + 2 * (L : ℤ)),
      (boxConv3 A B L k : ℂ) * eExp ((k : ℝ) * θ) =
        ((1 : ℂ) / ((L : ℂ) ^ 2)) *
          ∑ j₁ ∈ Finset.Icc (1 : ℤ) (L : ℤ), ∑ j₂ ∈ Finset.Icc (1 : ℤ) (L : ℤ),
            if A ≤ k - j₁ - j₂ ∧ k - j₁ - j₂ ≤ B then eExp ((k : ℝ) * θ) else 0 := by
    intro k _
    unfold boxConv3
    rw [if_neg (by omega)]
    push_cast
    rw [mul_assoc, Finset.sum_mul]
    congr 1
    apply Finset.sum_congr rfl; intro j₁ _
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl; intro j₂ _
    split_ifs <;> simp
  rw [Finset.sum_congr rfl hrew, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  have hinner : (∑ j₁ ∈ Finset.Icc (1 : ℤ) (L : ℤ), ∑ k ∈ Finset.Icc (A + 2) (B + 2 * (L : ℤ)),
      ∑ j₂ ∈ Finset.Icc (1 : ℤ) (L : ℤ),
        if A ≤ k - j₁ - j₂ ∧ k - j₁ - j₂ ≤ B then eExp ((k : ℝ) * θ) else 0) =
      (∑ m ∈ Finset.Icc A B, eExp ((m : ℝ) * θ)) *
        (∑ j ∈ Finset.Icc (1 : ℤ) (L : ℤ), eExp ((j : ℝ) * θ)) ^ 2 := by
    have hstep1 : ∀ j₁ ∈ Finset.Icc (1 : ℤ) (L : ℤ),
        (∑ k ∈ Finset.Icc (A + 2) (B + 2 * (L : ℤ)), ∑ j₂ ∈ Finset.Icc (1 : ℤ) (L : ℤ),
          if A ≤ k - j₁ - j₂ ∧ k - j₁ - j₂ ≤ B then eExp ((k : ℝ) * θ) else 0) =
        eExp ((j₁ : ℝ) * θ) *
          ((∑ m ∈ Finset.Icc A B, eExp ((m : ℝ) * θ)) *
           (∑ j₂ ∈ Finset.Icc (1 : ℤ) (L : ℤ), eExp ((j₂ : ℝ) * θ))) := by
      intro j₁ hj₁
      rw [Finset.mem_Icc] at hj₁
      rw [Finset.sum_comm]
      have hstep2 : ∀ j₂ ∈ Finset.Icc (1 : ℤ) (L : ℤ),
          (∑ k ∈ Finset.Icc (A + 2) (B + 2 * (L : ℤ)),
            if A ≤ k - j₁ - j₂ ∧ k - j₁ - j₂ ≤ B then eExp ((k : ℝ) * θ) else 0) =
          eExp ((j₁ : ℝ) * θ) * eExp ((j₂ : ℝ) * θ) * ∑ m ∈ Finset.Icc A B, eExp ((m : ℝ) * θ) := by
        intro j₂ hj₂
        rw [Finset.mem_Icc] at hj₂
        rw [← Finset.sum_filter, Finset.mul_sum]
        refine Finset.sum_bij (fun k _ => k - j₁ - j₂) ?_ ?_ ?_ ?_
        · intro k hk
          simp only [Finset.mem_filter, Finset.mem_Icc] at hk ⊢
          exact hk.2
        · intro k₁ _ k₂ _ h; omega
        · intro m hm
          rw [Finset.mem_Icc] at hm
          refine ⟨m + j₁ + j₂, ?_, by omega⟩
          simp only [Finset.mem_filter, Finset.mem_Icc]
          exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
        · intro k _
          rw [← eExp_add, ← eExp_add]
          congr 1; push_cast; ring
      rw [Finset.sum_congr rfl hstep2]
      rw [Finset.mul_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro j₂ _
      ring
    rw [Finset.sum_congr rfl hstep1, ← Finset.sum_mul, sq]
    ring
  rw [hinner]; ring

end FiniteFourierTools

section ReciprocityAndLargeSieve

/-- Elementary bound `‖e(φ) - 1‖ <= 2 * pi * |φ|`. -/
lemma norm_eExp_sub_one_le (φ : ℝ) : ‖eExp φ - 1‖ ≤ 2 * Real.pi * |φ| := by
  have hnorm : ‖eExp φ - 1‖ = 2 * |Real.sin (Real.pi * φ)| := norm_exp_two_pi_I_sub_one φ
  rw [hnorm]
  have hsin : |Real.sin (Real.pi * φ)| ≤ |Real.pi * φ| := Real.abs_sin_le_abs
  rw [abs_mul, abs_of_pos Real.pi_pos] at hsin
  linarith

/-- Discrete Abel summation by parts for exponential sums perturbed by frequency shift `φ`. -/
lemma norm_sum_eExp_shift_le {N : ℕ} (hN : 1 ≤ N) (c : ℕ → ℂ) (θ φ : ℝ) :
    ‖∑ n ∈ Finset.Icc 1 N, c n * eExp ((n : ℝ) * (θ + φ))‖ ≤
      ‖∑ n ∈ Finset.Icc 1 N, c n * eExp ((n : ℝ) * θ)‖ +
        2 * Real.pi * |φ| * ∑ m ∈ Finset.Icc 1 N, ‖∑ n ∈ Finset.Icc 1 m, c n * eExp ((n : ℝ) * θ)‖ := by
  let S : ℕ → ℂ := fun m => ∑ n ∈ Finset.Icc 1 m, c n * eExp ((n : ℝ) * θ)
  have hS0 : S 0 = 0 := by simp [S]
  have hdiff : ∀ n : ℕ, 1 ≤ n → c n * eExp ((n : ℝ) * θ) = S n - S (n - 1) := by
    intro n hn
    dsimp only [S]
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    simp only [Nat.succ_sub_one]
    have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : m + 1 ∉ Finset.Icc 1 m := by simp
    rw [hIcc, Finset.sum_insert hnot]; ring
  have habel : ∀ K : ℕ, 1 ≤ K →
      (∑ n ∈ Finset.Icc 1 K, c n * eExp ((n : ℝ) * (θ + φ))) =
        S K * eExp ((K : ℝ) * φ) +
          ∑ m ∈ Finset.Icc 1 (K - 1), S m * (eExp ((m : ℝ) * φ) - eExp (((m + 1 : ℕ) : ℝ) * φ)) := by
    intro K hK
    induction K with
    | zero => omega
    | succ k ih =>
      by_cases hk0 : k = 0
      · subst hk0
        simp only [Nat.zero_add, Nat.sub_self]
        have hIcc1 : Finset.Icc 1 1 = {1} := rfl
        have hIcc0 : Finset.Icc 1 0 = ∅ := by ext x; simp
        rw [hIcc1, hIcc0, Finset.sum_singleton, Finset.sum_empty, add_zero]
        dsimp only [S]
        rw [hIcc1, Finset.sum_singleton, mul_assoc, ← eExp_add]
        congr 2; ring
      · have hk1 : 1 ≤ k := by omega
        have hIcc_s : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hnot_s : k + 1 ∉ Finset.Icc 1 k := by simp
        rw [hIcc_s, Finset.sum_insert hnot_s, ih hk1]
        have hterm : c (k + 1) * eExp (((k + 1 : ℕ) : ℝ) * (θ + φ)) =
            (S (k + 1) - S k) * eExp (((k + 1 : ℕ) : ℝ) * φ) := by
          have h1 : eExp (((k + 1 : ℕ) : ℝ) * (θ + φ)) =
              eExp (((k + 1 : ℕ) : ℝ) * θ) * eExp (((k + 1 : ℕ) : ℝ) * φ) := by
            rw [← eExp_add]; congr 1; ring
          rw [h1, ← mul_assoc, hdiff (k + 1) (by omega), Nat.succ_sub_one]
        rw [hterm]
        have hIcc_k : Finset.Icc 1 k = insert k (Finset.Icc 1 (k - 1)) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hnot_k : k ∉ Finset.Icc 1 (k - 1) := by simp; omega
        simp only [Nat.succ_sub_one]
        rw [hIcc_k, Finset.sum_insert hnot_k]
        ring
  rw [habel N hN]
  have hstep1 : ‖S N * eExp ((N : ℝ) * φ) +
      ∑ m ∈ Finset.Icc 1 (N - 1), S m * (eExp ((m : ℝ) * φ) - eExp (((m + 1 : ℕ) : ℝ) * φ))‖ ≤
      ‖S N‖ + ∑ m ∈ Finset.Icc 1 (N - 1), ‖S m‖ * (2 * Real.pi * |φ|) := by
    calc _ ≤ ‖S N * eExp ((N : ℝ) * φ)‖ +
          ‖∑ m ∈ Finset.Icc 1 (N - 1), S m * (eExp ((m : ℝ) * φ) - eExp (((m + 1 : ℕ) : ℝ) * φ))‖ :=
            norm_add_le _ _
      _ ≤ ‖S N‖ + ∑ m ∈ Finset.Icc 1 (N - 1), ‖S m * (eExp ((m : ℝ) * φ) - eExp (((m + 1 : ℕ) : ℝ) * φ))‖ := by
            rw [norm_mul, eExp_norm, mul_one]
            exact add_le_add le_rfl (norm_sum_le _ _)
      _ ≤ ‖S N‖ + ∑ m ∈ Finset.Icc 1 (N - 1), ‖S m‖ * (2 * Real.pi * |φ|) := by
            apply add_le_add le_rfl
            apply Finset.sum_le_sum; intro m _
            rw [norm_mul]
            apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
            have hfac : eExp ((m : ℝ) * φ) - eExp (((m + 1 : ℕ) : ℝ) * φ) =
                -eExp ((m : ℝ) * φ) * (eExp φ - 1) := by
              have hadd : eExp (((m + 1 : ℕ) : ℝ) * φ) = eExp ((m : ℝ) * φ) * eExp φ := by
                rw [← eExp_add]; congr 1; push_cast; ring
              rw [hadd]; ring
            rw [hfac, norm_mul, norm_neg, eExp_norm, one_mul]
            exact norm_eExp_sub_one_le φ
  have hsub : Finset.Icc 1 (N - 1) ⊆ Finset.Icc 1 N := Finset.Icc_subset_Icc_right (Nat.sub_le N 1)
  have hsum_le : (∑ m ∈ Finset.Icc 1 (N - 1), ‖S m‖ * (2 * Real.pi * |φ|)) ≤
      2 * Real.pi * |φ| * ∑ m ∈ Finset.Icc 1 N, ‖S m‖ := by
    rw [← Finset.sum_mul, mul_comm]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => norm_nonneg _)
  exact hstep1.trans (add_le_add le_rfl hsum_le)

/-- Squared version of `norm_sum_eExp_shift_le` ready for Large Sieve aggregation. -/
lemma norm_sum_eExp_shift_sq_le {N : ℕ} (hN : 1 ≤ N) (c : ℕ → ℂ) (θ φ : ℝ) :
    ‖∑ n ∈ Finset.Icc 1 N, c n * eExp ((n : ℝ) * (θ + φ))‖ ^ 2 ≤
      2 * ‖∑ n ∈ Finset.Icc 1 N, c n * eExp ((n : ℝ) * θ)‖ ^ 2 +
        8 * Real.pi ^ 2 * φ ^ 2 * (N : ℝ) *
          ∑ m ∈ Finset.Icc 1 N, ‖∑ n ∈ Finset.Icc 1 m, c n * eExp ((n : ℝ) * θ)‖ ^ 2 := by
  have h1 := norm_sum_eExp_shift_le hN c θ φ
  set A : ℝ := ‖∑ n ∈ Finset.Icc 1 N, c n * eExp ((n : ℝ) * θ)‖
  set B : ℝ := ∑ m ∈ Finset.Icc 1 N, ‖∑ n ∈ Finset.Icc 1 m, c n * eExp ((n : ℝ) * θ)‖
  have hsq : (A + 2 * Real.pi * |φ| * B) ^ 2 ≤ 2 * A ^ 2 + 2 * (2 * Real.pi * |φ| * B) ^ 2 := by
    nlinarith [sq_nonneg (A - 2 * Real.pi * |φ| * B)]
  have hcs : B ^ 2 ≤ (N : ℝ) * ∑ m ∈ Finset.Icc 1 N, ‖∑ n ∈ Finset.Icc 1 m, c n * eExp ((n : ℝ) * θ)‖ ^ 2 := by
    have hc := sq_sum_le_card_mul_sum_sq (s := Finset.Icc 1 N)
      (f := fun m => ‖∑ n ∈ Finset.Icc 1 m, c n * eExp ((n : ℝ) * θ)‖)
    have hcard : ((Finset.Icc 1 N).card : ℝ) = (N : ℝ) := by
      rw [Nat.card_Icc]; exact_mod_cast (by omega : N + 1 - 1 = N)
    rwa [hcard] at hc
  have hB2 : 2 * (2 * Real.pi * |φ| * B) ^ 2 ≤
      8 * Real.pi ^ 2 * φ ^ 2 * (N : ℝ) *
        ∑ m ∈ Finset.Icc 1 N, ‖∑ n ∈ Finset.Icc 1 m, c n * eExp ((n : ℝ) * θ)‖ ^ 2 := by
    have hrew : 2 * (2 * Real.pi * |φ| * B) ^ 2 = (8 * Real.pi ^ 2 * φ ^ 2) * B ^ 2 := by
      rw [mul_pow, mul_pow, mul_pow, sq_abs]; ring
    have hcoef_nn : 0 ≤ 8 * Real.pi ^ 2 * φ ^ 2 := by
      have : 0 ≤ Real.pi ^ 2 := sq_nonneg _
      have : 0 ≤ φ ^ 2 := sq_nonneg _
      positivity
    rw [hrew]
    calc (8 * Real.pi ^ 2 * φ ^ 2) * B ^ 2
        ≤ (8 * Real.pi ^ 2 * φ ^ 2) * ((N : ℝ) *
            ∑ m ∈ Finset.Icc 1 N, ‖∑ n ∈ Finset.Icc 1 m, c n * eExp ((n : ℝ) * θ)‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hcs hcoef_nn
      _ = 8 * Real.pi ^ 2 * φ ^ 2 * (N : ℝ) *
            ∑ m ∈ Finset.Icc 1 N, ‖∑ n ∈ Finset.Icc 1 m, c n * eExp ((n : ℝ) * θ)‖ ^ 2 := by ring
  have hnorm_sq : ‖∑ n ∈ Finset.Icc 1 N, c n * eExp ((n : ℝ) * (θ + φ))‖ ^ 2 ≤
      (A + 2 * Real.pi * |φ| * B) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) h1 2
  linarith

/-- Elementary reciprocity identity for Gaussian norm `d = u^2 + v^2`:
    if `q = v.natAbs >= 1`, `gcd(u, v) = 1`, and `v * nu = u + k * d`, then
    there exists `a < q` with `Coprime a q` and `a * u ≡ -(sign v) (mod q)` such that
    `nu / d - a / q - (u / (v * d))` is an integer. -/
lemma gauss_reciprocity_int {u v ν : ℤ} {d : ℕ} (hd : (d : ℤ) = u ^ 2 + v ^ 2)
    (hv0 : v ≠ 0) (hcop : Int.gcd u v = 1) (hcong : (d : ℤ) ∣ v * ν - u) :
    ∃ (a : ℕ) (m : ℤ), a < v.natAbs ∧ Nat.Coprime a v.natAbs ∧
      ((v.natAbs : ℤ) ∣ (a : ℤ) * u + (if 0 < v then 1 else -1)) ∧
      (ν : ℝ) / (d : ℝ) = (a : ℝ) / (v.natAbs : ℝ) + (u : ℝ) / ((v : ℝ) * (d : ℝ)) + (m : ℝ) := by
  rcases hcong with ⟨k, hk⟩
  have hq_pos : 0 < v.natAbs := Int.natAbs_pos.mpr hv0
  have hd_pos : 0 < d := by
    have : (0 : ℤ) < u ^ 2 + v ^ 2 := by nlinarith [sq_nonneg u, sq_pos_of_ne_zero hv0]
    omega
  set q : ℕ := v.natAbs
  set sgn : ℤ := if 0 < v then 1 else -1
  have hv_eq : v = sgn * (q : ℤ) := by
    dsimp only [sgn, q]
    split_ifs with h
    · rw [one_mul]; exact (Int.natAbs_of_nonneg (le_of_lt h)).symm
    · have hlt : v < 0 := lt_of_le_of_ne (not_lt.mp h) hv0
      rw [neg_one_mul]
      have := Int.ofNat_natAbs_of_nonpos (le_of_lt hlt)
      linarith
  -- Choose `a = (sgn * k) mod q`
  set k' : ℤ := sgn * k
  set a : ℕ := (k' % (q : ℤ)).toNat
  have ha_mod : (a : ℤ) = k' % (q : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg k' (by omega))
  have ha_lt : a < q := by
    have h1 := Int.emod_lt_of_pos k' (by omega : (0 : ℤ) < (q : ℤ))
    omega
  set m : ℤ := k' / (q : ℤ)
  have hk'_eq : k' = (q : ℤ) * m + (a : ℤ) := by
    rw [ha_mod]; exact (Int.mul_ediv_add_emod k' (q : ℤ)).symm
  -- Show `q | k' * u + sgn`, hence `q | a * u + sgn`
  have hq_dvd_ku : (q : ℤ) ∣ k' * u + sgn := by
    have h1 : v * ν - u = k * (u ^ 2 + v ^ 2) := by rw [← hd]; linarith [hk]
    have h2 : sgn * (v * ν - u) = k' * (u ^ 2 + v ^ 2) := by
      dsimp only [k']; rw [h1]; ring
    have hsgn2 : sgn * sgn = 1 := by dsimp only [sgn]; split_ifs <;> norm_num
    have hv_dvd : (q : ℤ) ∣ v := ⟨sgn, by rw [hv_eq]; ring⟩
    have hprod : (q : ℤ) ∣ u * (k' * u + sgn) := by
      have heq : u * (k' * u + sgn) = v * (sgn * ν - k' * v) := by
        have h3 : k' * u ^ 2 + sgn * u = sgn * v * ν - k' * v ^ 2 := by linarith
        linarith
      rw [heq]
      exact dvd_mul_of_dvd_left hv_dvd _
    have hcop_uq : IsCoprime (q : ℤ) u := by
      have h1 : Nat.Coprime q u.natAbs := by
        rw [Nat.coprime_comm]
        exact hcop
      apply Int.isCoprime_iff_gcd_eq_one.mpr
      simp only [Int.gcd, Int.natAbs_natCast]
      exact h1
    exact hcop_uq.dvd_of_dvd_mul_left hprod
  have hq_dvd_au : (q : ℤ) ∣ (a : ℤ) * u + sgn := by
    have heq : (a : ℤ) * u + sgn = (k' * u + sgn) - (q : ℤ) * (m * u) := by
      rw [hk'_eq]; ring
    rw [heq]
    exact dvd_sub hq_dvd_ku (dvd_mul_right _ _)
  have ha_cop : Nat.Coprime a q := by
    rcases hq_dvd_au with ⟨t, ht⟩
    have hsgn2 : sgn * sgn = 1 := by dsimp only [sgn]; split_ifs <;> norm_num
    have hbez : (-sgn * u) * (a : ℤ) + (sgn * t) * (q : ℤ) = 1 := by
      linear_combination -sgn * ht + hsgn2
    have his : IsCoprime (a : ℤ) (q : ℤ) := ⟨-sgn * u, sgn * t, hbez⟩
    exact Int.isCoprime_iff_gcd_eq_one.mp his
  have hreal : (ν : ℝ) / (d : ℝ) = (a : ℝ) / (q : ℝ) + (u : ℝ) / ((v : ℝ) * (d : ℝ)) + (m : ℝ) := by
    have hdR : (d : ℝ) ≠ 0 := by exact_mod_cast hd_pos.ne'
    have hqR : (q : ℝ) ≠ 0 := by exact_mod_cast hq_pos.ne'
    have hvR : (v : ℝ) ≠ 0 := by exact_mod_cast hv0
    have hsgnR : (sgn : ℝ) * (sgn : ℝ) = 1 := by
      have : sgn * sgn = 1 := by dsimp only [sgn]; split_ifs <;> norm_num
      exact_mod_cast this
    have hvR_eq : (v : ℝ) = (sgn : ℝ) * (q : ℝ) := by exact_mod_cast hv_eq
    have hkR : (v : ℝ) * (ν : ℝ) - (u : ℝ) = (k : ℝ) * (d : ℝ) := by
      have hk' : v * ν - u = k * (d : ℤ) := by linarith [hk]
      exact_mod_cast hk'
    have hk'R : (sgn : ℝ) * (k : ℝ) = (q : ℝ) * (m : ℝ) + (a : ℝ) := by
      exact_mod_cast hk'_eq
    have hstep : (ν : ℝ) / (d : ℝ) - (u : ℝ) / ((v : ℝ) * (d : ℝ)) = (k : ℝ) / (v : ℝ) := by
      field_simp; linarith
    have hkv : (k : ℝ) / (v : ℝ) = ((a : ℝ) + (q : ℝ) * (m : ℝ)) / (q : ℝ) := by
      rw [hvR_eq]
      have hnum : (k : ℝ) = (sgn : ℝ) * ((q : ℝ) * (m : ℝ) + (a : ℝ)) := by
        calc (k : ℝ) = 1 * (k : ℝ) := (one_mul _).symm
          _ = ((sgn : ℝ) * (sgn : ℝ)) * (k : ℝ) := by rw [hsgnR]
          _ = (sgn : ℝ) * ((sgn : ℝ) * (k : ℝ)) := by ring
          _ = (sgn : ℝ) * ((q : ℝ) * (m : ℝ) + (a : ℝ)) := by rw [hk'R]
      rw [hnum]
      have hsgn_ne : (sgn : ℝ) ≠ 0 := by intro h0; rw [h0, zero_mul] at hsgnR; norm_num at hsgnR
      field_simp; ring
    have hdiv : ((a : ℝ) + (q : ℝ) * (m : ℝ)) / (q : ℝ) = (a : ℝ) / (q : ℝ) + (m : ℝ) := by
      field_simp
    linarith
  exact ⟨a, m, ha_lt, ha_cop, hq_dvd_au, hreal⟩

/-- Helper: per-modulus `q = g * q'` fiber bound for a `1`-periodic nonnegative function `F`. -/
lemma sum_coprime_mul_h_per_mod {g h' q' : ℕ} (hg : 1 ≤ g) (hq' : 1 ≤ q')
    (hcop_h'q' : Nat.Coprime h' q') (F : ℝ → ℝ) (hF_nn : ∀ x, 0 ≤ F x)
    (hF_per : ∀ x (m : ℕ), F (x + (m : ℝ)) = F x) :
    (∑ a ∈ (Finset.range (g * q')).filter (fun a => Nat.Coprime a (g * q')),
      F (((g * h' : ℕ) : ℝ) * (a : ℝ) / ((g * q' : ℕ) : ℝ))) ≤
      (g : ℝ) * ∑ r ∈ (Finset.range q').filter (fun r => Nat.Coprime r q'),
        F ((r : ℝ) / (q' : ℝ)) := by
  have hmap : ∀ a ∈ (Finset.range (g * q')).filter (fun a => Nat.Coprime a (g * q')),
      (h' * a) % q' ∈ (Finset.range q').filter (fun r => Nat.Coprime r q') := by
    intro a ha
    have haf := Finset.mem_filter.mp ha
    have ha_cop_q' : Nat.Coprime a q' := (Nat.coprime_mul_iff_right.mp haf.2).2
    have hcop_prod : Nat.Coprime (h' * a) q' := hcop_h'q'.mul_left ha_cop_q'
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ (by omega)), ?_⟩
    rw [Nat.Coprime, ← Nat.gcd_rec]
    exact hcop_prod.symm
  rw [← Finset.sum_fiberwise_of_maps_to hmap, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro r _
  have hval_eq : ∀ a ∈ ((Finset.range (g * q')).filter (fun a => Nat.Coprime a (g * q'))).filter
      (fun a => (h' * a) % q' = r),
      F (((g * h' : ℕ) : ℝ) * (a : ℝ) / ((g * q' : ℕ) : ℝ)) = F ((r : ℝ) / (q' : ℝ)) := by
    intro a ha
    have hr_eq : (h' * a) % q' = r := (Finset.mem_filter.mp ha).2
    have hgR : (g : ℝ) ≠ 0 := by exact_mod_cast (by omega : g ≠ 0)
    have hq'R : (q' : ℝ) ≠ 0 := by exact_mod_cast (by omega : q' ≠ 0)
    have hfrac : ((g * h' : ℕ) : ℝ) * (a : ℝ) / ((g * q' : ℕ) : ℝ) =
        (r : ℝ) / (q' : ℝ) + ((h' * a / q' : ℕ) : ℝ) := by
      have h3 : (h' : ℝ) * (a : ℝ) = (q' : ℝ) * ((h' * a / q' : ℕ) : ℝ) + (r : ℝ) := by
        have hdiv := (Nat.div_add_mod (h' * a) q').symm
        rw [hr_eq] at hdiv
        exact_mod_cast hdiv
      push_cast
      field_simp
      linarith
    rw [hfrac, hF_per]
  rw [Finset.sum_congr rfl hval_eq, Finset.sum_const, nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_right _ (hF_nn _)
  set fib := ((Finset.range (g * q')).filter (fun a => Nat.Coprime a (g * q'))).filter
    (fun a => (h' * a) % q' = r)
  have hfib_card : fib.card ≤ g := by
    have hinj_a : Set.InjOn (fun a => a / q') (fib : Set ℕ) := by
      intro a₁ ha₁ a₂ ha₂ hdiv
      dsimp only at hdiv
      have h1 : (h' * a₁) % q' = r := (Finset.mem_filter.mp ha₁).2
      have h2 : (h' * a₂) % q' = r := (Finset.mem_filter.mp ha₂).2
      have hmod_eq : a₁ % q' = a₂ % q' := by
        have hcong : (h' * a₁ : ℕ) ≡ h' * a₂ [MOD q'] := by rw [Nat.ModEq, h1, h2]
        exact Nat.ModEq.cancel_left_of_coprime hcop_h'q'.symm hcong
      rw [← Nat.div_add_mod a₁ q', ← Nat.div_add_mod a₂ q', hdiv, hmod_eq]
    have himg_a : fib.image (fun a => a / q') ⊆ Finset.range g := by
      intro t ht
      rcases Finset.mem_image.mp ht with ⟨a, ha, rfl⟩
      have ha_lt : a < g * q' :=
        Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).1
      exact Finset.mem_range.mpr ((Nat.div_lt_iff_lt_mul (by omega)).mpr ha_lt)
    calc fib.card = (fib.image (fun a => a / q')).card := (Finset.card_image_of_injOn hinj_a).symm
      _ ≤ (Finset.range g).card := Finset.card_le_card himg_a
      _ = g := Finset.card_range g
  exact_mod_cast hfib_card

private noncomputable def expSumSq (N : ℕ) (c : ℕ → ℂ) (θ : ℝ) : ℝ :=
  ‖∑ n ∈ Finset.Icc 1 N, c n * eExp ((n : ℝ) * θ)‖ ^ 2

private lemma expSumSq_per (N : ℕ) (c : ℕ → ℂ) (x : ℝ) (m : ℕ) :
    expSumSq N c (x + (m : ℝ)) = expSumSq N c x := by
  unfold expSumSq
  have hsum : (∑ n ∈ Finset.Icc 1 N, c n * eExp ((n : ℝ) * (x + (m : ℝ)))) =
      ∑ n ∈ Finset.Icc 1 N, c n * eExp ((n : ℝ) * x) := by
    apply Finset.sum_congr rfl; intro n _
    congr 1
    rw [mul_add, eExp_add]
    have hint : eExp ((n : ℝ) * (m : ℝ)) = 1 := by
      have : (n : ℝ) * (m : ℝ) = (((n * m : ℕ) : ℤ) : ℝ) := by push_cast; ring
      rw [this, eExp_int]
    rw [hint, mul_one]
  rw [hsum]

/-- For fixed `h >= 1`, `Q >= 1`, `N >= 1`, large sieve bound with frequency multiplier `h`:
    `sum_{1 <= q <= Q} sum_{a < q, coprime} ‖sum_{n=1}^N c(n) e(n * h * a / q)‖^2
      <= ((4 * N + 4) * h + 4 * Q^2) * tau(h) * sum_{n=1}^N ‖c(n)‖^2`. -/
lemma additive_large_sieve_mul_h {h Q N : ℕ} (hh : 1 ≤ h) (hQ : 1 ≤ Q) (hN : 1 ≤ N)
    (c : ℕ → ℂ) :
    (∑ q ∈ Finset.Icc 1 Q, ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
      ‖∑ n ∈ Finset.Icc 1 N, c n * eExp ((n : ℝ) * ((h : ℝ) * (a : ℝ) / (q : ℝ)))‖ ^ 2) ≤
      (((4 * (N : ℝ) + 4) * (h : ℝ) + 4 * (Q : ℝ) ^ 2) * ((Nat.divisors h).card : ℝ)) *
        ∑ n ∈ Finset.Icc 1 N, ‖c n‖ ^ 2 := by
  set F : ℝ → ℝ := expSumSq N c
  have hF_nn : ∀ x, 0 ≤ F x := fun _ => sq_nonneg _
  have hF_per : ∀ x (m : ℕ), F (x + (m : ℝ)) = F x := fun x m => expSumSq_per N c x m
  have hgoal_eq : (∑ q ∈ Finset.Icc 1 Q, ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
      ‖∑ n ∈ Finset.Icc 1 N, c n * eExp ((n : ℝ) * ((h : ℝ) * (a : ℝ) / (q : ℝ)))‖ ^ 2) =
      ∑ q ∈ Finset.Icc 1 Q, ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
        F ((h : ℝ) * (a : ℝ) / (q : ℝ)) := rfl
  rw [hgoal_eq]
  have hmap : ∀ q ∈ Finset.Icc 1 Q, Nat.gcd h q ∈ Nat.divisors h := by
    intro q _
    exact Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left h q, by omega⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmap]
  have hper_g : ∀ g ∈ Nat.divisors h,
      (∑ q ∈ (Finset.Icc 1 Q).filter (fun q => Nat.gcd h q = g),
        ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
          F ((h : ℝ) * (a : ℝ) / (q : ℝ))) ≤
      ((4 * (N : ℝ) + 4) * (h : ℝ) + 4 * (Q : ℝ) ^ 2) * ∑ n ∈ Finset.Icc 1 N, ‖c n‖ ^ 2 := by
    intro g hg
    have hg_dvd : g ∣ h := (Nat.mem_divisors.mp hg).1
    have hg_pos : 1 ≤ g := Nat.pos_of_dvd_of_pos hg_dvd (by omega)
    have hg_le_h : g ≤ h := Nat.le_of_dvd (by omega) hg_dvd
    by_cases hQg : Q / g = 0
    · have hemp : (Finset.Icc 1 Q).filter (fun q => Nat.gcd h q = g) = ∅ := by
        ext q; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.notMem_empty, iff_false]
        rintro ⟨⟨hq1, hqQ⟩, hgcd⟩
        have : g ∣ q := hgcd ▸ Nat.gcd_dvd_right h q
        have hgq : g ≤ q := Nat.le_of_dvd (by omega) this
        have : 1 ≤ Q / g := Nat.div_pos (hgq.trans hqQ) (by omega)
        omega
      rw [hemp, Finset.sum_empty]
      have : 0 ≤ ∑ n ∈ Finset.Icc 1 N, ‖c n‖ ^ 2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
      positivity
    have hQg_pos : 1 ≤ Q / g := Nat.pos_of_ne_zero hQg
    set h' : ℕ := h / g
    have hh_eq : h = g * h' := (Nat.mul_div_cancel' hg_dvd).symm
    set S_g := (Finset.Icc 1 Q).filter (fun q => Nat.gcd h q = g)
    have hinj : Set.InjOn (fun q => q / g) (S_g : Set ℕ) := by
      intro q₁ hq₁ q₂ hq₂ heq
      dsimp only at heq
      have h1 : g ∣ q₁ := (Finset.mem_filter.mp hq₁).2 ▸ Nat.gcd_dvd_right h q₁
      have h2 : g ∣ q₂ := (Finset.mem_filter.mp hq₂).2 ▸ Nat.gcd_dvd_right h q₂
      rw [← Nat.mul_div_cancel' h1, ← Nat.mul_div_cancel' h2, heq]
    have hsub_img : S_g.image (fun q => q / g) ⊆ Finset.Icc 1 (Q / g) := by
      intro q' hq'
      rcases Finset.mem_image.mp hq' with ⟨q, hq, rfl⟩
      have hqf := Finset.mem_filter.mp hq
      have hqIcc := Finset.mem_Icc.mp hqf.1
      have hdvd : g ∣ q := hqf.2 ▸ Nat.gcd_dvd_right h q
      have hq_ge : g ≤ q := Nat.le_of_dvd (by omega) hdvd
      exact Finset.mem_Icc.mpr ⟨Nat.div_pos hq_ge hg_pos, Nat.div_le_div_right hqIcc.2⟩
    have hper_q : ∀ q ∈ S_g,
        (∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
          F ((h : ℝ) * (a : ℝ) / (q : ℝ))) ≤
        (g : ℝ) * ∑ r ∈ (Finset.range (q / g)).filter (fun r => Nat.Coprime r (q / g)),
          F ((r : ℝ) / ((q / g : ℕ) : ℝ)) := by
      intro q hq
      have hqf := Finset.mem_filter.mp hq
      have hqIcc := Finset.mem_Icc.mp hqf.1
      have hdvd_q : g ∣ q := hqf.2 ▸ Nat.gcd_dvd_right h q
      set q' : ℕ := q / g
      have hq_eq : q = g * q' := (Nat.mul_div_cancel' hdvd_q).symm
      have hq'_pos : 1 ≤ q' := Nat.div_pos (Nat.le_of_dvd (by omega) hdvd_q) hg_pos
      have hcop_h'q' : Nat.Coprime h' q' := by
        have hg1 : g * Nat.gcd h' q' = g := by
          calc g * Nat.gcd h' q' = Nat.gcd (g * h') (g * q') := (Nat.gcd_mul_left g h' q').symm
            _ = Nat.gcd h q := by rw [← hh_eq, ← hq_eq]
            _ = g := hqf.2
        exact Nat.eq_of_mul_eq_mul_left hg_pos (by simpa using hg1)
      have hrew_lhs : (∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
          F ((h : ℝ) * (a : ℝ) / (q : ℝ))) =
          ∑ a ∈ (Finset.range (g * q')).filter (fun a => Nat.Coprime a (g * q')),
            F (((g * h' : ℕ) : ℝ) * (a : ℝ) / ((g * q' : ℕ) : ℝ)) := by
        rw [hh_eq, hq_eq]
      rw [hrew_lhs]
      exact sum_coprime_mul_h_per_mod hg_pos hq'_pos hcop_h'q' F hF_nn hF_per
    have hstep1 : (∑ q ∈ S_g, ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
          F ((h : ℝ) * (a : ℝ) / (q : ℝ))) ≤
        (g : ℝ) * ∑ q' ∈ Finset.Icc 1 (Q / g),
          ∑ r ∈ (Finset.range q').filter (fun r => Nat.Coprime r q'),
            F ((r : ℝ) / (q' : ℝ)) := by
      rw [Finset.mul_sum]
      calc ∑ q ∈ S_g, ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
            F ((h : ℝ) * (a : ℝ) / (q : ℝ))
          ≤ ∑ q ∈ S_g, (g : ℝ) * ∑ r ∈ (Finset.range (q / g)).filter (fun r => Nat.Coprime r (q / g)),
              F ((r : ℝ) / ((q / g : ℕ) : ℝ)) :=
            Finset.sum_le_sum hper_q
        _ = ∑ q' ∈ S_g.image (fun q => q / g), (g : ℝ) *
              ∑ r ∈ (Finset.range q').filter (fun r => Nat.Coprime r q'),
                F ((r : ℝ) / (q' : ℝ)) :=
            (Finset.sum_image
              (f := fun q' => (g : ℝ) * ∑ r ∈ (Finset.range q').filter (fun r => Nat.Coprime r q'),
                F ((r : ℝ) / (q' : ℝ)))
              (fun x hx y hy hxy => hinj hx hy hxy)).symm
        _ ≤ ∑ q' ∈ Finset.Icc 1 (Q / g), (g : ℝ) *
              ∑ r ∈ (Finset.range q').filter (fun r => Nat.Coprime r q'),
                F ((r : ℝ) / (q' : ℝ)) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub_img (fun _ _ _ => by
              apply mul_nonneg (Nat.cast_nonneg _)
              exact Finset.sum_nonneg (fun _ _ => hF_nn _))
    have hfarey := additive_large_sieve_farey hQg_pos 0 N c
    simp only [Nat.zero_add] at hfarey
    have hcoef : (g : ℝ) * (4 * (N : ℝ) + 4 * ((Q / g : ℕ) : ℝ) ^ 2 + 4) ≤
        (4 * (N : ℝ) + 4) * (h : ℝ) + 4 * (Q : ℝ) ^ 2 := by
      have hgQ : (g : ℝ) * ((Q / g : ℕ) : ℝ) ≤ (Q : ℝ) := by
        exact_mod_cast Nat.mul_div_le Q g
      have hQg_le : ((Q / g : ℕ) : ℝ) ≤ (Q : ℝ) := by
        exact_mod_cast Nat.div_le_self Q g
      have hg_leR : (g : ℝ) ≤ (h : ℝ) := by exact_mod_cast hg_le_h
      have hsq : (g : ℝ) * ((Q / g : ℕ) : ℝ) ^ 2 ≤ (Q : ℝ) ^ 2 := by
        calc (g : ℝ) * ((Q / g : ℕ) : ℝ) ^ 2
            = ((g : ℝ) * ((Q / g : ℕ) : ℝ)) * ((Q / g : ℕ) : ℝ) := by ring
          _ ≤ (Q : ℝ) * (Q : ℝ) := mul_le_mul hgQ hQg_le (Nat.cast_nonneg _) (Nat.cast_nonneg _)
          _ = (Q : ℝ) ^ 2 := by ring
      nlinarith
    have hc_nn : 0 ≤ ∑ n ∈ Finset.Icc 1 N, ‖c n‖ ^ 2 :=
      Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    calc _ ≤ (g : ℝ) * ((4 * (N : ℝ) + 4 * ((Q / g : ℕ) : ℝ) ^ 2 + 4) *
              ∑ n ∈ Finset.Icc 1 N, ‖c n‖ ^ 2) :=
            hstep1.trans (mul_le_mul_of_nonneg_left hfarey (Nat.cast_nonneg _))
      _ = ((g : ℝ) * (4 * (N : ℝ) + 4 * ((Q / g : ℕ) : ℝ) ^ 2 + 4)) *
              ∑ n ∈ Finset.Icc 1 N, ‖c n‖ ^ 2 := by ring
      _ ≤ ((4 * (N : ℝ) + 4) * (h : ℝ) + 4 * (Q : ℝ) ^ 2) *
              ∑ n ∈ Finset.Icc 1 N, ‖c n‖ ^ 2 :=
            mul_le_mul_of_nonneg_right hcoef hc_nn
  calc ∑ g ∈ Nat.divisors h,
        ∑ q ∈ (Finset.Icc 1 Q).filter (fun q => Nat.gcd h q = g),
          ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
            F ((h : ℝ) * (a : ℝ) / (q : ℝ))
      ≤ ∑ _g ∈ Nat.divisors h,
          ((4 * (N : ℝ) + 4) * (h : ℝ) + 4 * (Q : ℝ) ^ 2) * ∑ n ∈ Finset.Icc 1 N, ‖c n‖ ^ 2 :=
        Finset.sum_le_sum hper_g
    _ = (((4 * (N : ℝ) + 4) * (h : ℝ) + 4 * (Q : ℝ) ^ 2) * ((Nat.divisors h).card : ℝ)) *
          ∑ n ∈ Finset.Icc 1 N, ‖c n‖ ^ 2 := by
        rw [Finset.sum_const, nsmul_eq_mul]; ring

end ReciprocityAndLargeSieve

section ReciprocityRootL2

/-- The set of roots `ν ∈ [0, d - 1]` of `ν^2 + 1 ≡ 0 (mod d)`. -/
def negOneSqRoots (d : ℕ) : Finset ℕ :=
  (Finset.range d).filter (fun ν => (d : ℤ) ∣ (ν : ℤ) ^ 2 + 1)

lemma mem_negOneSqRoots_iff {d ν : ℕ} :
    ν ∈ negOneSqRoots d ↔ ν < d ∧ (d : ℤ) ∣ (ν : ℤ) ^ 2 + 1 := by
  unfold negOneSqRoots; simp only [Finset.mem_filter, Finset.mem_range]

/-- Half-root `μ(d, ν)` for odd `d`: `2 * μ ≡ ν (mod d)`. -/
def halfRoot (d ν : ℕ) : ℕ :=
  if ν % 2 = 0 then ν / 2 else (ν + d) / 2

lemma two_mul_halfRoot_eq {d ν : ℕ} (hd_odd : Odd d) :
    2 * halfRoot d ν = if ν % 2 = 0 then ν else ν + d := by
  rcases hd_odd with ⟨m, rfl⟩
  unfold halfRoot
  split_ifs with h <;> omega

lemma dvd_two_mul_sub_iff_halfRoot {d ν : ℕ} (hd_odd : Odd d) (k : ℤ) (b : ℕ) :
    ((d : ℤ) ∣ 2 * k - (ν : ℤ) * (b : ℤ) ^ 2) ↔
      ((d : ℤ) ∣ k - (halfRoot d ν : ℤ) * (b : ℤ) ^ 2) := by
  have h2mu : (2 : ℤ) * (halfRoot d ν : ℤ) - (ν : ℤ) =
      if ν % 2 = 0 then 0 else (d : ℤ) := by
    have h := two_mul_halfRoot_eq (ν := ν) hd_odd
    split_ifs at h ⊢ <;> omega
  have hdiff : (2 * k - (ν : ℤ) * (b : ℤ) ^ 2) - 2 * (k - (halfRoot d ν : ℤ) * (b : ℤ) ^ 2) =
      ((2 : ℤ) * (halfRoot d ν : ℤ) - (ν : ℤ)) * (b : ℤ) ^ 2 := by ring
  have hd_dvd_diff : (d : ℤ) ∣ (2 * k - (ν : ℤ) * (b : ℤ) ^ 2) -
      2 * (k - (halfRoot d ν : ℤ) * (b : ℤ) ^ 2) := by
    rw [hdiff, h2mu]
    split_ifs
    · simp
    · exact dvd_mul_right _ _
  have hcop2 : IsCoprime (d : ℤ) 2 := by
    apply Int.isCoprime_iff_gcd_eq_one.mpr
    rcases hd_odd with ⟨m, rfl⟩
    simp only [Int.gcd]
    change Nat.gcd (2 * m + 1) 2 = 1
    rw [Nat.gcd_comm, Nat.gcd_rec]
    have : (2 * m + 1) % 2 = 1 := by omega
    rw [this]; simp
  constructor
  · intro h1
    have h2 : (d : ℤ) ∣ 2 * (k - (halfRoot d ν : ℤ) * (b : ℤ) ^ 2) := by
      have heq : 2 * (k - (halfRoot d ν : ℤ) * (b : ℤ) ^ 2) =
          (2 * k - (ν : ℤ) * (b : ℤ) ^ 2) -
          ((2 * k - (ν : ℤ) * (b : ℤ) ^ 2) - 2 * (k - (halfRoot d ν : ℤ) * (b : ℤ) ^ 2)) := by ring
      rw [heq]; exact dvd_sub h1 hd_dvd_diff
    exact hcop2.dvd_of_dvd_mul_left h2
  · intro h1
    have h2 : (d : ℤ) ∣ 2 * (k - (halfRoot d ν : ℤ) * (b : ℤ) ^ 2) := dvd_mul_of_dvd_right h1 2
    have heq : 2 * k - (ν : ℤ) * (b : ℤ) ^ 2 =
        2 * (k - (halfRoot d ν : ℤ) * (b : ℤ) ^ 2) +
        ((2 * k - (ν : ℤ) * (b : ℤ) ^ 2) - 2 * (k - (halfRoot d ν : ℤ) * (b : ℤ) ^ 2)) := by ring
    rw [heq]; exact dvd_add h2 hd_dvd_diff

/-- Every pair `(d, ν)` with `d` odd and `ν ∈ negOneSqRoots d` yields a primary primitive
    Gaussian integer `w = u + i v` with `w.norm = d`, `d | v * ν - u`, and `d | u * ν + v`. -/
lemma exists_primary_of_negOneSqRoot {d ν : ℕ} (hd_odd : Odd d) (hν : ν ∈ negOneSqRoots d) :
    ∃ w : GaussianInt, IsPrimary w ∧ IsPrimitive w ∧ w.norm = (d : ℤ) ∧
      ((d : ℤ) ∣ w.im * (ν : ℤ) - w.re) ∧ ((d : ℤ) ∣ w.re * (ν : ℤ) + w.im) := by
  have hν_mem := mem_negOneSqRoots_iff.mp hν
  set ν_e : ℕ := 2 * halfRoot d ν
  have hνe_eq : ν_e = if ν % 2 = 0 then ν else ν + d := two_mul_halfRoot_eq hd_odd
  have hd_dvd_νe : (d : ℤ) ∣ (ν_e : ℤ) ^ 2 + 1 := by
    have hsub : (ν_e : ℤ) ^ 2 + 1 = ((ν : ℤ) ^ 2 + 1) +
        ((ν_e : ℤ) - (ν : ℤ)) * ((ν_e : ℤ) + (ν : ℤ)) := by ring
    rw [hsub]
    apply dvd_add hν_mem.2
    apply dvd_mul_of_dvd_left
    split_ifs at hνe_eq
    · rw [hνe_eq, sub_self]; exact dvd_zero _
    · rw [hνe_eq]; push_cast; simp
  set α : GaussianInt := ⟨(ν_e : ℤ), 1⟩
  have hα_prim : IsPrimitive α := by
    unfold IsPrimitive
    change Int.gcd (ν_e : ℤ) 1 = 1
    simp
  have hα_norm : α.norm = (ν_e : ℤ) ^ 2 + 1 := by
    rw [gnorm_eq]; change (ν_e : ℤ) ^ 2 + 1 ^ 2 = (ν_e : ℤ) ^ 2 + 1; ring
  have hα_odd : Odd α.norm := by
    rw [hα_norm]
    refine ⟨2 * (halfRoot d ν : ℤ) ^ 2, ?_⟩
    have : (ν_e : ℤ) = 2 * (halfRoot d ν : ℤ) := by exact_mod_cast (rfl : ν_e = 2 * halfRoot d ν)
    rw [this]; ring
  have hd_dvd_norm : d ∣ α.norm.natAbs := by
    have hnn : 0 ≤ α.norm := by rw [hα_norm]; positivity
    have hcast : (α.norm.natAbs : ℤ) = (ν_e : ℤ) ^ 2 + 1 := by
      rw [Int.natAbs_of_nonneg hnn, hα_norm]
    exact Int.ofNat_dvd.mp (hcast ▸ hd_dvd_νe)
  obtain ⟨w, ⟨hw_prim, hw_dvd, hw_norm⟩, _⟩ :=
    exists_unique_primary_dvd_of_dvd_norm hα_prim hα_odd hd_dvd_norm
  have hw_primitive : IsPrimitive w := isPrimitive_of_dvd hw_dvd hα_prim
  rcases hw_dvd with ⟨z, hz⟩
  -- Multiply `α = w * z` by `star w`: `star w * α = d * z`
  have hmul : star w * α = (d : GaussianInt) * z := by
    calc star w * α = star w * (w * z) := by rw [hz]
      _ = (w * star w) * z := by ring
      _ = (w.norm : GaussianInt) * z := by rw [mul_star_eq_norm]
      _ = (d : GaussianInt) * z := by rw [hw_norm]; simp
  have him : (star w * α).im = (d : ℤ) * z.im := by
    have h := congrArg Zsqrtd.im hmul
    simpa using h
  have hre : (star w * α).re = (d : ℤ) * z.re := by
    have h := congrArg Zsqrtd.re hmul
    simpa using h
  have hstar_im : (star w * α).im = w.re - w.im * (ν_e : ℤ) := by
    change w.re * 1 + (-w.im) * (ν_e : ℤ) = w.re - w.im * (ν_e : ℤ)
    ring
  have hstar_re : (star w * α).re = w.re * (ν_e : ℤ) + w.im := by
    change w.re * (ν_e : ℤ) + (-1) * (-w.im) * 1 = w.re * (ν_e : ℤ) + w.im
    ring
  have hdvd1_e : (d : ℤ) ∣ w.im * (ν_e : ℤ) - w.re := ⟨-z.im, by linarith⟩
  have hdvd2_e : (d : ℤ) ∣ w.re * (ν_e : ℤ) + w.im := ⟨z.re, by linarith⟩
  have hνe_sub : (d : ℤ) ∣ (ν_e : ℤ) - (ν : ℤ) := by
    split_ifs at hνe_eq
    · rw [hνe_eq, sub_self]; exact dvd_zero _
    · rw [hνe_eq]; push_cast; simp
  have hdvd1 : (d : ℤ) ∣ w.im * (ν : ℤ) - w.re := by
    have heq : w.im * (ν : ℤ) - w.re = (w.im * (ν_e : ℤ) - w.re) - w.im * ((ν_e : ℤ) - (ν : ℤ)) := by ring
    rw [heq]; exact dvd_sub hdvd1_e (dvd_mul_of_dvd_right hνe_sub _)
  have hdvd2 : (d : ℤ) ∣ w.re * (ν : ℤ) + w.im := by
    have heq : w.re * (ν : ℤ) + w.im = (w.re * (ν_e : ℤ) + w.im) - w.re * ((ν_e : ℤ) - (ν : ℤ)) := by ring
    rw [heq]; exact dvd_sub hdvd2_e (dvd_mul_of_dvd_right hνe_sub _)
  exact ⟨w, hw_prim, hw_primitive, hw_norm, hdvd1, hdvd2⟩

/-- Helper: in `[-q, q]`, at most `3` integers satisfy a fixed coprime congruence `q | a * x + s`. -/
lemma card_int_cong_in_Icc_le_three {q a : ℕ} (hq : 1 ≤ q) (hcop : Nat.Coprime a q) (s : ℤ) :
    ((Finset.Icc (-(q : ℤ)) (q : ℤ)).filter (fun x => (q : ℤ) ∣ (a : ℤ) * x + s)).card ≤ 3 := by
  set S := (Finset.Icc (-(q : ℤ)) (q : ℤ)).filter (fun x => (q : ℤ) ∣ (a : ℤ) * x + s)
  -- Injection `x ↦ ((x + q) / q).toNat` into `Finset.range 3`
  have hinj : Set.InjOn (fun x : ℤ => ((x + (q : ℤ)) / (q : ℤ)).toNat) (S : Set ℤ) := by
    intro x₁ hx₁ x₂ hx₂ hdiv
    dsimp only at hdiv
    have h1 := Finset.mem_filter.mp hx₁
    have h2 := Finset.mem_filter.mp hx₂
    have hI1 := Finset.mem_Icc.mp h1.1
    have hI2 := Finset.mem_Icc.mp h2.1
    have hq_dvd_diff : (q : ℤ) ∣ x₁ - x₂ := by
      have ha_diff : (q : ℤ) ∣ (a : ℤ) * (x₁ - x₂) := by
        have heq : (a : ℤ) * (x₁ - x₂) = ((a : ℤ) * x₁ + s) - ((a : ℤ) * x₂ + s) := by ring
        rw [heq]; exact dvd_sub h1.2 h2.2
      have hcopZ : IsCoprime (q : ℤ) (a : ℤ) :=
        Int.isCoprime_iff_gcd_eq_one.mpr (by simp only [Int.gcd, Int.natAbs_natCast]; exact hcop.symm)
      exact hcopZ.dvd_of_dvd_mul_left ha_diff
    have hq_pos : (0 : ℤ) < (q : ℤ) := by omega
    have hdiv1_nn : 0 ≤ (x₁ + (q : ℤ)) / (q : ℤ) := Int.ediv_nonneg (by omega) (by omega)
    have hdiv2_nn : 0 ≤ (x₂ + (q : ℤ)) / (q : ℤ) := Int.ediv_nonneg (by omega) (by omega)
    have hdiv_eq : (x₁ + (q : ℤ)) / (q : ℤ) = (x₂ + (q : ℤ)) / (q : ℤ) := by
      have e1 : (((x₁ + (q : ℤ)) / (q : ℤ)).toNat : ℤ) = (x₁ + (q : ℤ)) / (q : ℤ) :=
        Int.toNat_of_nonneg hdiv1_nn
      have e2 : (((x₂ + (q : ℤ)) / (q : ℤ)).toNat : ℤ) = (x₂ + (q : ℤ)) / (q : ℤ) :=
        Int.toNat_of_nonneg hdiv2_nn
      omega
    have hmod_eq : (x₁ + (q : ℤ)) % (q : ℤ) = (x₂ + (q : ℤ)) % (q : ℤ) := by
      have hsub : (q : ℤ) ∣ (x₁ + (q : ℤ)) - (x₂ + (q : ℤ)) := by
        have : (x₁ + (q : ℤ)) - (x₂ + (q : ℤ)) = x₁ - x₂ := by ring
        rw [this]; exact hq_dvd_diff
      exact Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd hsub)
    have hr1 := Int.mul_ediv_add_emod (x₁ + (q : ℤ)) (q : ℤ)
    have hr2 := Int.mul_ediv_add_emod (x₂ + (q : ℤ)) (q : ℤ)
    rw [hdiv_eq, hmod_eq] at hr1
    linarith
  have himg : S.image (fun x : ℤ => ((x + (q : ℤ)) / (q : ℤ)).toNat) ⊆ Finset.range 3 := by
    intro t ht
    rcases Finset.mem_image.mp ht with ⟨x, hx, rfl⟩
    have hI := Finset.mem_Icc.mp (Finset.mem_filter.mp hx).1
    have hle : (x + (q : ℤ)) / (q : ℤ) ≤ 2 := by
      have h1 : x + (q : ℤ) ≤ 2 * (q : ℤ) := by omega
      have h2 : (x + (q : ℤ)) / (q : ℤ) ≤ (2 * (q : ℤ)) / (q : ℤ) :=
        Int.ediv_le_ediv (by omega) h1
      have h3 : (2 * (q : ℤ)) / (q : ℤ) = 2 := by
        rw [Int.mul_ediv_cancel 2 (by omega)]
      omega
    exact Finset.mem_range.mpr (by omega)
  calc S.card = (S.image (fun x : ℤ => ((x + (q : ℤ)) / (q : ℤ)).toNat)).card :=
        (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.range 3).card := Finset.card_le_card himg
    _ = 3 := Finset.card_range 3

/-- Reduction of `halfRoot d ν / d` to a reduced Farey fraction `r / q'` with `q' <= 2 * sqrt(2 * D0)`
    and shift `|φ| <= 1 / (2 * d)`. -/
lemma halfRoot_reciprocity_reduced {d ν : ℕ} (hd_odd : Odd d) (hν : ν ∈ negOneSqRoots d) :
    ∃ (w : GaussianInt) (q' r : ℕ) (φ : ℝ) (m : ℤ),
      IsPrimary w ∧ IsPrimitive w ∧ w.norm = (d : ℤ) ∧
      ((d : ℤ) ∣ w.im * (ν : ℤ) - w.re) ∧
      1 ≤ q' ∧ q' ≤ 2 * Nat.sqrt d ∧ r < q' ∧ Nat.Coprime r q' ∧
      |φ| ≤ 1 / (2 * (d : ℝ)) ∧
      ((halfRoot d ν : ℝ) / (d : ℝ) = (r : ℝ) / (q' : ℝ) + φ + (m : ℝ)) ∧
      (((q' = w.im.natAbs ∨ q' = 2 * w.im.natAbs) ∧ w.re.natAbs ≤ w.im.natAbs ∧
         (∃ (a : ℕ), a < w.im.natAbs ∧ Nat.Coprime a w.im.natAbs ∧
           ((w.im.natAbs : ℤ) ∣ (a : ℤ) * w.re + (if 0 < w.im then 1 else -1)) ∧
           (r * (2 * w.im.natAbs / q') = a ∨ r * (2 * w.im.natAbs / q') = a + w.im.natAbs))) ∨
       ((q' = w.re.natAbs ∨ q' = 2 * w.re.natAbs) ∧ w.im.natAbs < w.re.natAbs ∧
         (∃ (a : ℕ), a < w.re.natAbs ∧ Nat.Coprime a w.re.natAbs ∧
           ((w.re.natAbs : ℤ) ∣ (a : ℤ) * (-w.im) + (if 0 < w.re then 1 else -1)) ∧
           (r * (2 * w.re.natAbs / q') = a ∨ r * (2 * w.re.natAbs / q') = a + w.re.natAbs)))) := by
  obtain ⟨w, hw_prim, hw_primitive, hw_norm, hdvd1, hdvd2⟩ :=
    exists_primary_of_negOneSqRoot hd_odd hν
  have hd_pos : 0 < d := by rcases hd_odd with ⟨m, rfl⟩; omega
  have hd_eq : (d : ℤ) = w.re ^ 2 + w.im ^ 2 := by
    rw [← hw_norm, gnorm_eq]
  have h2mu := two_mul_halfRoot_eq (ν := ν) hd_odd
  -- Helper: given `ν / d = a / q + φ0 + m0` with `a < q`, `Coprime a q`, `|φ0| <= 1/d`,
  -- produce `q' ∈ {q, 2*q}`, `r < q'`, `Coprime r q'`, `m : ℤ` with
  -- `halfRoot d ν / d = r / q' + φ0 / 2 + m` and `r * (2*q / q') ∈ {a, a + q}`.
  have halve : ∀ (q a : ℕ) (φ₀ : ℝ) (m₀ : ℤ),
      1 ≤ q → q ≤ Nat.sqrt d → a < q → Nat.Coprime a q → |φ₀| ≤ 1 / (d : ℝ) →
      ((ν : ℝ) / (d : ℝ) = (a : ℝ) / (q : ℝ) + φ₀ + (m₀ : ℝ)) →
      ∃ (q' r : ℕ) (m : ℤ),
        1 ≤ q' ∧ q' ≤ 2 * Nat.sqrt d ∧ r < q' ∧ Nat.Coprime r q' ∧
        (q' = q ∨ q' = 2 * q) ∧
        (r * (2 * q / q') = a ∨ r * (2 * q / q') = a + q) ∧
        ((halfRoot d ν : ℝ) / (d : ℝ) = (r : ℝ) / (q' : ℝ) + φ₀ / 2 + (m : ℝ)) := by
    intro q a φ₀ m₀ hq1 hq_le ha_lt ha_cop hφ₀ hreal
    set extra : ℤ := if ν % 2 = 0 then 0 else 1
    have hmu_real : (halfRoot d ν : ℝ) / (d : ℝ) =
        ((a : ℝ) / (q : ℝ) + φ₀ + ((m₀ + extra : ℤ) : ℝ)) / 2 := by
      have hdR : (d : ℝ) ≠ 0 := by exact_mod_cast hd_pos.ne'
      have h2muR : (2 : ℝ) * (halfRoot d ν : ℝ) = (ν : ℝ) + (extra : ℝ) * (d : ℝ) := by
        dsimp only [extra]
        split_ifs at h2mu ⊢
        · push_cast; have : (2 : ℝ) * (halfRoot d ν : ℝ) = (ν : ℝ) := by exact_mod_cast h2mu
          linarith
        · push_cast; have : (2 : ℝ) * (halfRoot d ν : ℝ) = (ν : ℝ) + (d : ℝ) := by exact_mod_cast h2mu
          linarith
      have h1 : (halfRoot d ν : ℝ) / (d : ℝ) = ((ν : ℝ) / (d : ℝ) + (extra : ℝ)) / 2 := by
        field_simp; linarith
      rw [h1, hreal]; push_cast; ring
    set M : ℤ := m₀ + extra
    set par : ℕ := (M % 2).toNat
    have hpar_eq : (par : ℤ) = M % 2 := Int.toNat_of_nonneg (Int.emod_nonneg M (by norm_num))
    have hpar_cases : par = 0 ∨ par = 1 := by
      have hlt : M % 2 < 2 := Int.emod_lt_of_pos M (by norm_num)
      have hnn : 0 ≤ M % 2 := Int.emod_nonneg M (by norm_num)
      omega
    set m : ℤ := M / 2
    have hM_eq : M = 2 * m + (par : ℤ) := by
      rw [hpar_eq]; exact (Int.mul_ediv_add_emod M 2).symm
    set num : ℕ := a + q * par
    have hnum_lt : num < 2 * q := by
      rcases hpar_cases with h0 | h1
      · dsimp only [num]; rw [h0]; omega
      · dsimp only [num]; rw [h1]; omega
    have hnum_cop_q : Nat.Coprime num q := by
      rcases hpar_cases with h0 | h1
      · dsimp only [num]; rw [h0]; simpa using ha_cop
      · dsimp only [num]; rw [h1, mul_one]; exact (Nat.coprime_add_self_left).mpr ha_cop
    have hnum_real : ((a : ℝ) / (q : ℝ) + (M : ℝ)) / 2 =
        (num : ℝ) / ((2 * q : ℕ) : ℝ) + (m : ℝ) := by
      have hqR : (q : ℝ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
      have hMR : (M : ℝ) = 2 * (m : ℝ) + (par : ℝ) := by exact_mod_cast hM_eq
      have hnumR : (num : ℝ) = (a : ℝ) + (q : ℝ) * (par : ℝ) := by
        dsimp only [num]; push_cast; ring
      rw [hMR, hnumR]; push_cast; field_simp; ring
    by_cases hnum_even : num % 2 = 0
    · refine ⟨q, num / 2, m, hq1, by omega, by omega, ?_, Or.inl rfl, ?_, ?_⟩
      · have h2 : 2 * (num / 2) = num := by omega
        rw [← h2] at hnum_cop_q
        exact (Nat.coprime_mul_iff_left.mp hnum_cop_q).2
      · have hdiv : 2 * q / q = 2 := Nat.mul_div_left 2 (by omega)
        rw [hdiv]
        rcases hpar_cases with h0 | h1
        · left; dsimp only [num] at hnum_even ⊢; rw [h0] at hnum_even ⊢; omega
        · right; dsimp only [num] at hnum_even ⊢; rw [h1] at hnum_even ⊢; omega
      · have hnumR : (num : ℝ) = 2 * ((num / 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : num = 2 * (num / 2))
        have hqR : (q : ℝ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
        rw [hmu_real]
        have hstep : ((a : ℝ) / (q : ℝ) + φ₀ + (M : ℝ)) / 2 =
            ((a : ℝ) / (q : ℝ) + (M : ℝ)) / 2 + φ₀ / 2 := by ring
        rw [hstep, hnum_real, hnumR]
        push_cast; field_simp; ring
    · refine ⟨2 * q, num, m, by omega, by omega, hnum_lt, ?_, Or.inr rfl, ?_, ?_⟩
      · apply Nat.Coprime.mul_right _ hnum_cop_q
        rw [Nat.coprime_comm]
        have hodd_num : Odd num := Nat.odd_iff.mpr (by omega)
        exact Nat.coprime_two_left.mpr hodd_num
      · have hdiv : 2 * q / (2 * q) = 1 := Nat.div_self (by omega)
        rw [hdiv, mul_one]
        rcases hpar_cases with h0 | h1
        · left; dsimp only [num]; rw [h0]; omega
        · right; dsimp only [num]; rw [h1]; omega
      · rw [hmu_real]
        have hstep : ((a : ℝ) / (q : ℝ) + φ₀ + (M : ℝ)) / 2 =
            ((a : ℝ) / (q : ℝ) + (M : ℝ)) / 2 + φ₀ / 2 := by ring
        rw [hstep, hnum_real]; ring
  by_cases hcmp : w.re.natAbs ≤ w.im.natAbs
  · have hv0 : w.im ≠ 0 := by
      intro h0
      have hre0' : w.re = 0 := by rw [h0] at hcmp; simpa using hcmp
      rw [h0, hre0'] at hd_eq; simp at hd_eq; omega
    obtain ⟨a, m₀, ha_lt, ha_cop, hq_dvd, hreal⟩ :=
      gauss_reciprocity_int hd_eq hv0 hw_primitive hdvd1
    have hq1 : 1 ≤ w.im.natAbs := Int.natAbs_pos.mpr hv0
    have hq_le : w.im.natAbs ≤ Nat.sqrt d := by
      apply Nat.le_sqrt.mpr
      have : (w.im.natAbs : ℤ) ^ 2 ≤ (d : ℤ) := by
        rw [hd_eq, Int.natAbs_sq]; nlinarith [sq_nonneg w.re]
      exact_mod_cast (by simpa [sq] using this : (w.im.natAbs : ℤ) * (w.im.natAbs : ℤ) ≤ (d : ℤ))
    have hφ₀ : |(w.re : ℝ) / ((w.im : ℝ) * (d : ℝ))| ≤ 1 / (d : ℝ) := by
      rw [abs_div, abs_mul]
      have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd_pos
      have hvR : (0 : ℝ) < |(w.im : ℝ)| := abs_pos.mpr (by exact_mod_cast hv0)
      have hle_abs : |(w.re : ℝ)| ≤ |(w.im : ℝ)| := by
        have h1 : (|w.re| : ℤ) ≤ |w.im| := by
          rw [Int.abs_eq_natAbs, Int.abs_eq_natAbs]; exact_mod_cast hcmp
        exact_mod_cast h1
      rw [abs_of_pos hdR, div_le_div_iff₀ (mul_pos hvR hdR) hdR]
      nlinarith
    obtain ⟨q', r, m, hq'1, hq'le, hr_lt, hr_cop, hq'eq, hr_eq, hmu⟩ :=
      halve w.im.natAbs a ((w.re : ℝ) / ((w.im : ℝ) * (d : ℝ))) m₀ hq1 hq_le ha_lt ha_cop hφ₀ hreal
    refine ⟨w, q', r, ((w.re : ℝ) / ((w.im : ℝ) * (d : ℝ))) / 2, m,
      hw_prim, hw_primitive, hw_norm, hdvd1, hq'1, hq'le, hr_lt, hr_cop, ?_, hmu,
      Or.inl ⟨hq'eq, hcmp, a, ha_lt, ha_cop, hq_dvd, hr_eq⟩⟩
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    calc |(w.re : ℝ) / ((w.im : ℝ) * (d : ℝ))| / 2 ≤ (1 / (d : ℝ)) / 2 := by linarith
      _ = 1 / (2 * (d : ℝ)) := by ring
  · push_neg at hcmp
    have hu0 : w.re ≠ 0 := by intro h0; rw [h0] at hcmp; simp at hcmp
    have hd_eq' : (d : ℤ) = (-w.im) ^ 2 + w.re ^ 2 := by rw [hd_eq]; ring
    have hcop' : Int.gcd (-w.im) w.re = 1 := by
      rw [Int.gcd_comm, Int.gcd_neg]; exact hw_primitive
    have hdvd' : (d : ℤ) ∣ w.re * (ν : ℤ) - (-w.im) := by simpa [sub_neg_eq_add] using hdvd2
    obtain ⟨a, m₀, ha_lt, ha_cop, hq_dvd, hreal⟩ :=
      gauss_reciprocity_int hd_eq' hu0 hcop' hdvd'
    have hq1 : 1 ≤ w.re.natAbs := Int.natAbs_pos.mpr hu0
    have hq_le : w.re.natAbs ≤ Nat.sqrt d := by
      apply Nat.le_sqrt.mpr
      have : (w.re.natAbs : ℤ) ^ 2 ≤ (d : ℤ) := by
        rw [hd_eq, Int.natAbs_sq]; nlinarith [sq_nonneg w.im]
      exact_mod_cast (by simpa [sq] using this : (w.re.natAbs : ℤ) * (w.re.natAbs : ℤ) ≤ (d : ℤ))
    have hφ₀ : |((-w.im : ℤ) : ℝ) / ((w.re : ℝ) * (d : ℝ))| ≤ 1 / (d : ℝ) := by
      rw [abs_div, abs_mul]
      have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd_pos
      have huR : (0 : ℝ) < |(w.re : ℝ)| := abs_pos.mpr (by exact_mod_cast hu0)
      have hle_abs : |((-w.im : ℤ) : ℝ)| ≤ |(w.re : ℝ)| := by
        have h1 : (|-w.im| : ℤ) ≤ |w.re| := by
          rw [abs_neg, Int.abs_eq_natAbs, Int.abs_eq_natAbs]; exact_mod_cast (le_of_lt hcmp)
        exact_mod_cast h1
      rw [abs_of_pos hdR, div_le_div_iff₀ (mul_pos huR hdR) hdR]
      nlinarith
    obtain ⟨q', r, m, hq'1, hq'le, hr_lt, hr_cop, hq'eq, hr_eq, hmu⟩ :=
      halve w.re.natAbs a (((-w.im : ℤ) : ℝ) / ((w.re : ℝ) * (d : ℝ))) m₀ hq1 hq_le ha_lt ha_cop hφ₀ hreal
    refine ⟨w, q', r, (((-w.im : ℤ) : ℝ) / ((w.re : ℝ) * (d : ℝ))) / 2, m,
      hw_prim, hw_primitive, hw_norm, hdvd1, hq'1, hq'le, hr_lt, hr_cop, ?_, hmu,
      Or.inr ⟨hq'eq, hcmp, a, ha_lt, ha_cop, hq_dvd, hr_eq⟩⟩
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    calc |((-w.im : ℤ) : ℝ) / ((w.re : ℝ) * (d : ℝ))| / 2 ≤ (1 / (d : ℝ)) / 2 := by linarith
      _ = 1 / (2 * (d : ℝ)) := by ring

/-- For any `d` odd, `w` primary primitive with `w.norm = d`, the congruence `d | w.im * ν - w.re`
    uniquely determines `ν < d`. -/
lemma eq_of_dvd_im_mul_sub_re {d ν₁ ν₂ : ℕ} {w : GaussianInt}
    (hprim : IsPrimitive w) (hnorm : w.norm = (d : ℤ))
    (hν₁ : ν₁ < d) (hν₂ : ν₂ < d)
    (h1 : (d : ℤ) ∣ w.im * (ν₁ : ℤ) - w.re) (h2 : (d : ℤ) ∣ w.im * (ν₂ : ℤ) - w.re) :
    ν₁ = ν₂ := by
  have hd_eq : (d : ℤ) = w.re ^ 2 + w.im ^ 2 := by rw [← hnorm, gnorm_eq]
  have hcop_im_d : IsCoprime w.im (d : ℤ) := by
    have hcop_ur : IsCoprime w.im w.re :=
      Int.isCoprime_iff_gcd_eq_one.mpr (by rw [Int.gcd_comm]; exact hprim)
    have hcop_sq : IsCoprime w.im (w.re ^ 2) := hcop_ur.pow_right
    rw [hd_eq]
    rcases hcop_sq with ⟨a, b, hab⟩
    exact ⟨a - b * w.im, b, by linarith⟩
  have hdvd_diff : (d : ℤ) ∣ w.im * ((ν₁ : ℤ) - (ν₂ : ℤ)) := by
    have heq : w.im * ((ν₁ : ℤ) - (ν₂ : ℤ)) = (w.im * (ν₁ : ℤ) - w.re) - (w.im * (ν₂ : ℤ) - w.re) := by ring
    rw [heq]; exact dvd_sub h1 h2
  have hdvd_nu : (d : ℤ) ∣ (ν₁ : ℤ) - (ν₂ : ℤ) := hcop_im_d.symm.dvd_of_dvd_mul_left hdvd_diff
  rcases hdvd_nu with ⟨k, hk⟩
  by_contra hne
  have hk_ne : k ≠ 0 := by intro h0; rw [h0, mul_zero] at hk; omega
  have habs_k : (1 : ℤ) ≤ |k| := Int.one_le_abs hk_ne
  have habs_diff : |(ν₁ : ℤ) - (ν₂ : ℤ)| < (d : ℤ) := by
    rw [abs_lt]; constructor <;> omega
  have habs_mul : |(d : ℤ) * k| = (d : ℤ) * |k| := by
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg d)]
  have hge : (d : ℤ) ≤ |(ν₁ : ℤ) - (ν₂ : ℤ)| := by
    rw [hk, habs_mul]; nlinarith
  linarith

private structure HalfRootWit (d ν Q D₀ : ℕ) where
  w : GaussianInt
  q' : ℕ
  r : ℕ
  φ : ℝ
  m : ℤ
  hprim : IsPrimitive w
  hnorm : w.norm = (d : ℤ)
  hdvd : (d : ℤ) ∣ w.im * (ν : ℤ) - w.re
  hq'1 : 1 ≤ q'
  hq'Q : q' ≤ Q
  hr_lt : r < q'
  hr_cop : Nat.Coprime r q'
  hφ_le : |φ| ≤ 1 / (2 * (D₀ : ℝ))
  hmu : (halfRoot d ν : ℝ) / (d : ℝ) = (r : ℝ) / (q' : ℝ) + φ + (m : ℝ)
  hbranch :
    ((q' = w.im.natAbs ∨ q' = 2 * w.im.natAbs) ∧ w.re.natAbs ≤ w.im.natAbs ∧
      (∃ a : ℕ, a < w.im.natAbs ∧ Nat.Coprime a w.im.natAbs ∧
        ((w.im.natAbs : ℤ) ∣ (a : ℤ) * w.re + (if 0 < w.im then 1 else -1)) ∧
        (r * (2 * w.im.natAbs / q') = a ∨ r * (2 * w.im.natAbs / q') = a + w.im.natAbs))) ∨
    ((q' = w.re.natAbs ∨ q' = 2 * w.re.natAbs) ∧ w.im.natAbs < w.re.natAbs ∧
      (∃ a : ℕ, a < w.re.natAbs ∧ Nat.Coprime a w.re.natAbs ∧
        ((w.re.natAbs : ℤ) ∣ (a : ℤ) * (-w.im) + (if 0 < w.re then 1 else -1)) ∧
        (r * (2 * w.re.natAbs / q') = a ∨ r * (2 * w.re.natAbs / q') = a + w.re.natAbs)))

private noncomputable def halfRootWitOf {D₀ : ℕ} (hD₀ : 1 ≤ D₀) {d ν : ℕ}
    (hd : d ∈ (oddSqfModuli (2 * D₀)).filter (fun d => D₀ ≤ d))
    (hν : ν ∈ negOneSqRoots d) : HalfRootWit d ν (2 * Nat.sqrt (2 * D₀)) D₀ := by
  have hne : Nonempty (HalfRootWit d ν (2 * Nat.sqrt (2 * D₀)) D₀) := by
    have hd_f := Finset.mem_filter.mp hd
    have hd_m := hd_f.1
    rw [oddSqfModuli] at hd_m
    simp only [Finset.mem_filter, Finset.mem_Icc] at hd_m
    obtain ⟨w, q', r, φ, m, _, hprim, hnorm, hdvd, hq'1, hq'sq, hr_lt, hr_cop, hφ, hmu, hbr⟩ :=
      halfRoot_reciprocity_reduced hd_m.2.1 hν
    have hq'Q : q' ≤ 2 * Nat.sqrt (2 * D₀) := by
      have hsq : Nat.sqrt d ≤ Nat.sqrt (2 * D₀) := Nat.sqrt_le_sqrt hd_m.1.2
      omega
    have hφ_le : |φ| ≤ 1 / (2 * (D₀ : ℝ)) := by
      have hD0_pos : (0 : ℝ) < (D₀ : ℝ) := by exact_mod_cast hD₀
      have hd_ge : (D₀ : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd_f.2
      exact hφ.trans (div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith))
    exact ⟨⟨w, q', r, φ, m, hprim, hnorm, hdvd, hq'1, hq'Q, hr_lt, hr_cop, hφ_le, hmu, hbr⟩⟩
  exact Classical.choice hne

/-- Dyadic L2 bound for exponential sums at half-roots `h * halfRoot d ν / d`:
    sums over odd squarefree `d ∈ [D0, 2 * D0]` and `ν ∈ negOneSqRoots d`. -/
theorem halfRoot_expSum_l2_bound {D₀ N h : ℕ} (hD₀ : 1 ≤ D₀) (hN : 1 ≤ N) (hh : 1 ≤ h)
    (c : ℕ → ℂ) :
    (∑ d ∈ (oddSqfModuli (2 * D₀)).filter (fun d => D₀ ≤ d),
      ∑ ν ∈ negOneSqRoots d,
        ‖∑ n ∈ Finset.Icc 1 N,
          c n * eExp ((n : ℝ) * ((h : ℝ) * (halfRoot d ν : ℝ) / (d : ℝ)))‖ ^ 2) ≤
      500 * (1 + (h : ℝ) * (N : ℝ) / (D₀ : ℝ)) ^ 2 *
        (((4 * (N : ℝ) + 4) * (h : ℝ) + 32 * (D₀ : ℝ)) * ((Nat.divisors h).card : ℝ)) *
        ∑ n ∈ Finset.Icc 1 N, ‖c n‖ ^ 2 := by
  classical
  set Dset := (oddSqfModuli (2 * D₀)).filter (fun d => D₀ ≤ d)
  set Pset := Dset.sigma (fun d => negOneSqRoots d)
  set Q : ℕ := 2 * Nat.sqrt (2 * D₀)
  have hQ1 : 1 ≤ Q := by
    have : 1 ≤ Nat.sqrt (2 * D₀) := Nat.sqrt_pos.mpr (by omega)
    omega
  set Farey := (Finset.Icc 1 Q).sigma (fun q' => (Finset.range q').filter (fun r => Nat.Coprime r q'))
  have hlhs_eq : (∑ d ∈ Dset, ∑ ν ∈ negOneSqRoots d,
      ‖∑ n ∈ Finset.Icc 1 N,
        c n * eExp ((n : ℝ) * ((h : ℝ) * (halfRoot d ν : ℝ) / (d : ℝ)))‖ ^ 2) =
      ∑ p ∈ Pset,
        ‖∑ n ∈ Finset.Icc 1 N,
          c n * eExp ((n : ℝ) * ((h : ℝ) * (halfRoot p.1 p.2 : ℝ) / (p.1 : ℝ)))‖ ^ 2 := by
    rw [Finset.sum_sigma]
  rw [hlhs_eq]
  let witOf : (p : Σ _ : ℕ, ℕ) → p ∈ Pset → HalfRootWit p.1 p.2 Q D₀ := fun p hp =>
    halfRootWitOf hD₀ (Finset.mem_sigma.mp hp).1 (Finset.mem_sigma.mp hp).2
  let mapF : (Σ _ : ℕ, ℕ) → (Σ _ : ℕ, ℕ) := fun p =>
    if hp : p ∈ Pset then ⟨(witOf p hp).q', (witOf p hp).r⟩ else ⟨1, 0⟩
  have hmaps : ∀ p ∈ Pset, mapF p ∈ Farey := by
    intro p hp
    dsimp only [mapF]
    rw [dif_pos hp]
    set wt := witOf p hp
    exact Finset.mem_sigma.mpr ⟨Finset.mem_Icc.mpr ⟨wt.hq'1, wt.hq'Q⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr wt.hr_lt, wt.hr_cop⟩⟩
  let G : (Σ _ : ℕ, ℕ) → ℝ := fun qr =>
    2 * ‖∑ n ∈ Finset.Icc 1 N, c n * eExp ((n : ℝ) * ((h : ℝ) * (qr.2 : ℝ) / (qr.1 : ℝ)))‖ ^ 2 +
    8 * Real.pi ^ 2 * ((h : ℝ) / (2 * (D₀ : ℝ))) ^ 2 * (N : ℝ) *
      ∑ m ∈ Finset.Icc 1 N,
        ‖∑ n ∈ Finset.Icc 1 m, c n * eExp ((n : ℝ) * ((h : ℝ) * (qr.2 : ℝ) / (qr.1 : ℝ)))‖ ^ 2
  have hG_nn : ∀ qr, 0 ≤ G qr := by
    intro qr; dsimp only [G]
    have h1 : 0 ≤ 2 * ‖∑ n ∈ Finset.Icc 1 N, c n * eExp ((n : ℝ) * ((h : ℝ) * (qr.2 : ℝ) / (qr.1 : ℝ)))‖ ^ 2 := by positivity
    have h2 : 0 ≤ 8 * Real.pi ^ 2 * ((h : ℝ) / (2 * (D₀ : ℝ))) ^ 2 * (N : ℝ) *
        ∑ m ∈ Finset.Icc 1 N, ‖∑ n ∈ Finset.Icc 1 m, c n * eExp ((n : ℝ) * ((h : ℝ) * (qr.2 : ℝ) / (qr.1 : ℝ)))‖ ^ 2 := by
      have hpi : 0 ≤ Real.pi ^ 2 := sq_nonneg _
      have hsq : 0 ≤ ((h : ℝ) / (2 * (D₀ : ℝ))) ^ 2 := sq_nonneg _
      have hsum : 0 ≤ ∑ m ∈ Finset.Icc 1 N,
          ‖∑ n ∈ Finset.Icc 1 m, c n * eExp ((n : ℝ) * ((h : ℝ) * (qr.2 : ℝ) / (qr.1 : ℝ)))‖ ^ 2 :=
        Finset.sum_nonneg (fun _ _ => sq_nonneg _)
      positivity
    exact add_nonneg h1 h2
  have hpt : ∀ p ∈ Pset,
      ‖∑ n ∈ Finset.Icc 1 N,
        c n * eExp ((n : ℝ) * ((h : ℝ) * (halfRoot p.1 p.2 : ℝ) / (p.1 : ℝ)))‖ ^ 2 ≤
      G (mapF p) := by
    intro p hp
    dsimp only [mapF]
    rw [dif_pos hp]
    set wt := witOf p hp
    have hsum_eq : (∑ n ∈ Finset.Icc 1 N,
        c n * eExp ((n : ℝ) * ((h : ℝ) * (halfRoot p.1 p.2 : ℝ) / (p.1 : ℝ)))) =
        ∑ n ∈ Finset.Icc 1 N,
          c n * eExp ((n : ℝ) * ((h : ℝ) * (wt.r : ℝ) / (wt.q' : ℝ) + (h : ℝ) * wt.φ)) := by
      apply Finset.sum_congr rfl; intro n _
      congr 1
      have harg : (n : ℝ) * ((h : ℝ) * (halfRoot p.1 p.2 : ℝ) / (p.1 : ℝ)) =
          (n : ℝ) * ((h : ℝ) * (wt.r : ℝ) / (wt.q' : ℝ) + (h : ℝ) * wt.φ) +
          (((n * h : ℕ) * wt.m : ℤ) : ℝ) := by
        have h1 : (h : ℝ) * (halfRoot p.1 p.2 : ℝ) / (p.1 : ℝ) =
            (h : ℝ) * ((halfRoot p.1 p.2 : ℝ) / (p.1 : ℝ)) := by ring
        rw [h1, wt.hmu]; push_cast; ring
      rw [harg, eExp_add_int]
    rw [hsum_eq]
    have hsh := norm_sum_eExp_shift_sq_le hN c ((h : ℝ) * (wt.r : ℝ) / (wt.q' : ℝ)) ((h : ℝ) * wt.φ)
    have hφ2 : ((h : ℝ) * wt.φ) ^ 2 ≤ ((h : ℝ) / (2 * (D₀ : ℝ))) ^ 2 := by
      have habs : |(h : ℝ) * wt.φ| ≤ (h : ℝ) / (2 * (D₀ : ℝ)) := by
        rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg h)]
        calc (h : ℝ) * |wt.φ| ≤ (h : ℝ) * (1 / (2 * (D₀ : ℝ))) :=
              mul_le_mul_of_nonneg_left wt.hφ_le (Nat.cast_nonneg h)
          _ = (h : ℝ) / (2 * (D₀ : ℝ)) := by ring
      calc ((h : ℝ) * wt.φ) ^ 2 = |(h : ℝ) * wt.φ| ^ 2 := (sq_abs _).symm
        _ ≤ ((h : ℝ) / (2 * (D₀ : ℝ))) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) habs 2
    dsimp only [G]
    refine hsh.trans (add_le_add le_rfl ?_)
    have hsum_nn : 0 ≤ ∑ m_1 ∈ Finset.Icc 1 N,
        ‖∑ n ∈ Finset.Icc 1 m_1, c n * eExp ((n : ℝ) * ((h : ℝ) * (wt.r : ℝ) / (wt.q' : ℝ)))‖ ^ 2 :=
      Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    have hpi_nn : 0 ≤ 8 * Real.pi ^ 2 := by have := sq_nonneg Real.pi; positivity
    have hmul := mul_le_mul_of_nonneg_left hφ2 hpi_nn
    have hmul2 := mul_le_mul_of_nonneg_right hmul (Nat.cast_nonneg N)
    exact mul_le_mul_of_nonneg_right hmul2 hsum_nn
  have hfib_le : ∀ qr ∈ Farey, (Pset.filter (fun p => mapF p = qr)).card ≤ 24 := by
    intro qr hqr
    set Fset := Pset.filter (fun p => mapF p = qr)
    let wOf : (Σ _ : ℕ, ℕ) → GaussianInt := fun p =>
      if hp : p ∈ Pset then (witOf p hp).w else 0
    have hwOf_inj : Set.InjOn wOf (Fset : Set (Σ _ : ℕ, ℕ)) := by
      intro p₁ hp₁ p₂ hp₂ heq
      have hp₁P : p₁ ∈ Pset := (Finset.mem_filter.mp hp₁).1
      have hp₂P : p₂ ∈ Pset := (Finset.mem_filter.mp hp₂).1
      dsimp only [wOf] at heq
      rw [dif_pos hp₁P, dif_pos hp₂P] at heq
      set wt₁ := witOf p₁ hp₁P
      set wt₂ := witOf p₂ hp₂P
      have hd_eq : p₁.1 = p₂.1 := by
        have h1 : (p₁.1 : ℤ) = (p₂.1 : ℤ) := by rw [← wt₁.hnorm, ← wt₂.hnorm, heq]
        exact_mod_cast h1
      have hν₁ : p₁.2 < p₁.1 := (mem_negOneSqRoots_iff.mp (Finset.mem_sigma.mp hp₁P).2).1
      have hν₂ : p₂.2 < p₁.1 := hd_eq ▸ (mem_negOneSqRoots_iff.mp (Finset.mem_sigma.mp hp₂P).2).1
      have hdvd₂ : (p₁.1 : ℤ) ∣ wt₁.w.im * (p₂.2 : ℤ) - wt₁.w.re := by
        have hw_eq : wt₁.w = wt₂.w := heq
        rw [hw_eq, hd_eq]; exact wt₂.hdvd
      have hν_eq : p₁.2 = p₂.2 :=
        eq_of_dvd_im_mul_sub_re wt₁.hprim wt₁.hnorm hν₁ hν₂ wt₁.hdvd hdvd₂
      cases p₁; cases p₂; simp only at hd_eq hν_eq; subst hd_eq; subst hν_eq; rfl
    let qCands : Finset ℕ := ({qr.1, qr.1 / 2} : Finset ℕ).filter (fun q =>
      1 ≤ q ∧ (qr.1 = q ∨ qr.1 = 2 * q) ∧ Nat.Coprime ((qr.2 * (2 * q / qr.1)) % q) q)
    let sgnCands : Finset ℤ := {1, -1}
    let b1Set : Finset GaussianInt :=
      qCands.biUnion (fun q => sgnCands.biUnion (fun s =>
        let a := (qr.2 * (2 * q / qr.1)) % q
        ((Finset.Icc (-(q : ℤ)) (q : ℤ)).filter (fun u => (q : ℤ) ∣ (a : ℤ) * u + s)).image
          (fun u => (⟨u, s * (q : ℤ)⟩ : GaussianInt))))
    let b2Set : Finset GaussianInt :=
      qCands.biUnion (fun q => sgnCands.biUnion (fun s =>
        let a := (qr.2 * (2 * q / qr.1)) % q
        ((Finset.Icc (-(q : ℤ)) (q : ℤ)).filter (fun x => (q : ℤ) ∣ (a : ℤ) * x + s)).image
          (fun x => (⟨s * (q : ℤ), -x⟩ : GaussianInt))))
    have hsub_union : Fset.image wOf ⊆ b1Set ∪ b2Set := by
      intro w hw
      rcases Finset.mem_image.mp hw with ⟨p, hpF, rfl⟩
      have hpP : p ∈ Pset := (Finset.mem_filter.mp hpF).1
      have hmap_eq : mapF p = qr := (Finset.mem_filter.mp hpF).2
      dsimp only [wOf]; rw [dif_pos hpP]
      set wt := witOf p hpP
      have hq'r_eq : (⟨wt.q', wt.r⟩ : Σ _ : ℕ, ℕ) = qr := by
        dsimp only [mapF] at hmap_eq; rw [dif_pos hpP] at hmap_eq; exact hmap_eq
      have hq'_eq : wt.q' = qr.1 := congrArg Sigma.fst hq'r_eq
      have hr_eq : wt.r = qr.2 := by cases qr; simp only [Sigma.mk.inj_iff] at hq'r_eq; exact eq_of_heq hq'r_eq.2
      rcases wt.hbranch with hbr1 | hbr2
      · apply Finset.mem_union_left
        rcases hbr1 with ⟨hq_or, hle_abs, a, ha_lt, ha_cop, hq_dvd, ha_or⟩
        set q := wt.w.im.natAbs
        have hq_ge1 : 1 ≤ q := by omega
        have ha_eq : (qr.2 * (2 * q / qr.1)) % q = a := by
          rw [← hr_eq, ← hq'_eq]
          rcases ha_or with h1 | h2
          · rw [h1]; exact Nat.mod_eq_of_lt ha_lt
          · rw [h2, Nat.add_mod_right]; exact Nat.mod_eq_of_lt ha_lt
        have hq_in : q ∈ qCands := by
          dsimp only [qCands]
          refine Finset.mem_filter.mpr ⟨?_, hq_ge1, hq'_eq ▸ hq_or, ha_eq ▸ ha_cop⟩
          rw [Finset.mem_insert, Finset.mem_singleton]
          rw [hq'_eq] at hq_or
          rcases hq_or with h1 | h2
          · exact Or.inl h1.symm
          · exact Or.inr (by omega)
        set s : ℤ := if 0 < wt.w.im then 1 else -1
        have hs_in : s ∈ sgnCands := by dsimp only [s, sgnCands]; split_ifs <;> simp
        have hw_im : wt.w.im = s * (q : ℤ) := by
          dsimp only [s, q]
          split_ifs with hpos
          · rw [one_mul]; exact (Int.natAbs_of_nonneg (le_of_lt hpos)).symm
          · have hlt : wt.w.im < 0 := lt_of_le_of_ne (not_lt.mp hpos)
              (by intro h0; have hq0 : q = 0 := by { dsimp only [q]; rw [h0]; rfl }; omega)
            rw [neg_one_mul]; linarith [Int.ofNat_natAbs_of_nonpos (le_of_lt hlt)]
        have hu_Icc : wt.w.re ∈ Finset.Icc (-(q : ℤ)) (q : ℤ) := by
          rw [Finset.mem_Icc]
          have h1 : |wt.w.re| ≤ (q : ℤ) := by rw [Int.abs_eq_natAbs]; exact_mod_cast hle_abs
          exact abs_le.mp h1
        dsimp only [b1Set]
        refine Finset.mem_biUnion.mpr ⟨q, hq_in, Finset.mem_biUnion.mpr ⟨s, hs_in, ?_⟩⟩
        refine Finset.mem_image.mpr ⟨wt.w.re, Finset.mem_filter.mpr ⟨hu_Icc, ?_⟩, ?_⟩
        · rw [ha_eq]; exact hq_dvd
        · ext <;> [rfl; exact hw_im.symm]
      · apply Finset.mem_union_right
        rcases hbr2 with ⟨hq_or, hlt_abs, a, ha_lt, ha_cop, hq_dvd, ha_or⟩
        set q := wt.w.re.natAbs
        have hq_ge1 : 1 ≤ q := by omega
        have ha_eq : (qr.2 * (2 * q / qr.1)) % q = a := by
          rw [← hr_eq, ← hq'_eq]
          rcases ha_or with h1 | h2
          · rw [h1]; exact Nat.mod_eq_of_lt ha_lt
          · rw [h2, Nat.add_mod_right]; exact Nat.mod_eq_of_lt ha_lt
        have hq_in : q ∈ qCands := by
          dsimp only [qCands]
          refine Finset.mem_filter.mpr ⟨?_, hq_ge1, hq'_eq ▸ hq_or, ha_eq ▸ ha_cop⟩
          rw [Finset.mem_insert, Finset.mem_singleton]
          rw [hq'_eq] at hq_or
          rcases hq_or with h1 | h2
          · exact Or.inl h1.symm
          · exact Or.inr (by omega)
        set s : ℤ := if 0 < wt.w.re then 1 else -1
        have hs_in : s ∈ sgnCands := by dsimp only [s, sgnCands]; split_ifs <;> simp
        have hw_re : wt.w.re = s * (q : ℤ) := by
          dsimp only [s, q]
          split_ifs with hpos
          · rw [one_mul]; exact (Int.natAbs_of_nonneg (le_of_lt hpos)).symm
          · have hlt : wt.w.re < 0 := lt_of_le_of_ne (not_lt.mp hpos)
              (by intro h0; have hq0 : q = 0 := by { dsimp only [q]; rw [h0]; rfl }; omega)
            rw [neg_one_mul]; linarith [Int.ofNat_natAbs_of_nonpos (le_of_lt hlt)]
        have hx_Icc : (-wt.w.im) ∈ Finset.Icc (-(q : ℤ)) (q : ℤ) := by
          rw [Finset.mem_Icc]
          have h1 : |-wt.w.im| ≤ (q : ℤ) := by rw [abs_neg, Int.abs_eq_natAbs]; exact_mod_cast (le_of_lt hlt_abs)
          exact abs_le.mp h1
        dsimp only [b2Set]
        refine Finset.mem_biUnion.mpr ⟨q, hq_in, Finset.mem_biUnion.mpr ⟨s, hs_in, ?_⟩⟩
        refine Finset.mem_image.mpr ⟨-wt.w.im, Finset.mem_filter.mpr ⟨hx_Icc, ?_⟩, ?_⟩
        · rw [ha_eq]; exact hq_dvd
        · ext <;> [exact hw_re.symm; simp]
    -- Show `b1Set.card <= 12` and `b2Set.card <= 12`
    have hqCands_card : qCands.card ≤ 2 :=
      (Finset.card_filter_le _ _).trans (Finset.card_le_two)
    have hsgn_card : sgnCands.card ≤ 2 := Finset.card_le_two
    have hb1_card : b1Set.card ≤ 12 := by
      calc b1Set.card ≤ ∑ q ∈ qCands, (sgnCands.biUnion (fun s =>
            ((Finset.Icc (-(q : ℤ)) (q : ℤ)).filter
              (fun u => (q : ℤ) ∣ (((qr.2 * (2 * q / qr.1)) % q : ℕ) : ℤ) * u + s)).image
              (fun u => (⟨u, s * (q : ℤ)⟩ : GaussianInt)))).card := Finset.card_biUnion_le
        _ ≤ ∑ q ∈ qCands, 6 := by
            apply Finset.sum_le_sum; intro q hq
            have hqf := (Finset.mem_filter.mp hq).2
            calc _ ≤ ∑ s ∈ sgnCands,
                (((Finset.Icc (-(q : ℤ)) (q : ℤ)).filter
                  (fun u => (q : ℤ) ∣ (((qr.2 * (2 * q / qr.1)) % q : ℕ) : ℤ) * u + s)).image
                  (fun u => (⟨u, s * (q : ℤ)⟩ : GaussianInt))).card := Finset.card_biUnion_le
              _ ≤ ∑ _s ∈ sgnCands, 3 := by
                  apply Finset.sum_le_sum; intro s _
                  exact Finset.card_image_le.trans
                    (card_int_cong_in_Icc_le_three hqf.1 hqf.2.2 s)
              _ = sgnCands.card * 3 := by simp
              _ ≤ 2 * 3 := Nat.mul_le_mul_right 3 hsgn_card
              _ = 6 := by norm_num
        _ = qCands.card * 6 := by simp
        _ ≤ 2 * 6 := Nat.mul_le_mul_right 6 hqCands_card
        _ = 12 := by norm_num
    have hb2_card : b2Set.card ≤ 12 := by
      calc b2Set.card ≤ ∑ q ∈ qCands, (sgnCands.biUnion (fun s =>
            ((Finset.Icc (-(q : ℤ)) (q : ℤ)).filter
              (fun x => (q : ℤ) ∣ (((qr.2 * (2 * q / qr.1)) % q : ℕ) : ℤ) * x + s)).image
              (fun x => (⟨s * (q : ℤ), -x⟩ : GaussianInt)))).card := Finset.card_biUnion_le
        _ ≤ ∑ q ∈ qCands, 6 := by
            apply Finset.sum_le_sum; intro q hq
            have hqf := (Finset.mem_filter.mp hq).2
            calc _ ≤ ∑ s ∈ sgnCands,
                (((Finset.Icc (-(q : ℤ)) (q : ℤ)).filter
                  (fun x => (q : ℤ) ∣ (((qr.2 * (2 * q / qr.1)) % q : ℕ) : ℤ) * x + s)).image
                  (fun x => (⟨s * (q : ℤ), -x⟩ : GaussianInt))).card := Finset.card_biUnion_le
              _ ≤ ∑ _s ∈ sgnCands, 3 := by
                  apply Finset.sum_le_sum; intro s _
                  exact Finset.card_image_le.trans
                    (card_int_cong_in_Icc_le_three hqf.1 hqf.2.2 s)
              _ = sgnCands.card * 3 := by simp
              _ ≤ 2 * 3 := Nat.mul_le_mul_right 3 hsgn_card
              _ = 6 := by norm_num
        _ = qCands.card * 6 := by simp
        _ ≤ 2 * 6 := Nat.mul_le_mul_right 6 hqCands_card
        _ = 12 := by norm_num
    calc Fset.card = (Fset.image wOf).card := (Finset.card_image_of_injOn hwOf_inj).symm
      _ ≤ (b1Set ∪ b2Set).card := Finset.card_le_card hsub_union
      _ ≤ b1Set.card + b2Set.card := Finset.card_union_le b1Set b2Set
      _ ≤ 12 + 12 := Nat.add_le_add hb1_card hb2_card
      _ = 24 := by norm_num
  -- Fiberwise summation over `Farey` + `additive_large_sieve_mul_h`
  have hstep1 : (∑ p ∈ Pset,
      ‖∑ n ∈ Finset.Icc 1 N,
        c n * eExp ((n : ℝ) * ((h : ℝ) * (halfRoot p.1 p.2 : ℝ) / (p.1 : ℝ)))‖ ^ 2) ≤
      24 * ∑ qr ∈ Farey, G qr := by
    calc (∑ p ∈ Pset,
          ‖∑ n ∈ Finset.Icc 1 N,
            c n * eExp ((n : ℝ) * ((h : ℝ) * (halfRoot p.1 p.2 : ℝ) / (p.1 : ℝ)))‖ ^ 2)
        ≤ ∑ p ∈ Pset, G (mapF p) := Finset.sum_le_sum hpt
      _ = ∑ qr ∈ Farey, ∑ p ∈ Pset.filter (fun p => mapF p = qr), G (mapF p) :=
          (Finset.sum_fiberwise_of_maps_to hmaps _).symm
      _ ≤ ∑ qr ∈ Farey, 24 * G qr := by
          apply Finset.sum_le_sum; intro qr hqr
          have h1 : (∑ p ∈ Pset.filter (fun p => mapF p = qr), G (mapF p)) =
              ((Pset.filter (fun p => mapF p = qr)).card : ℝ) * G qr := by
            rw [Finset.sum_congr rfl (fun p hp => by rw [(Finset.mem_filter.mp hp).2]),
                Finset.sum_const, nsmul_eq_mul]
          rw [h1]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hfib_le qr hqr) (hG_nn qr)
      _ = 24 * ∑ qr ∈ Farey, G qr := (Finset.mul_sum _ _ _).symm
  -- Bound `∑ qr ∈ Farey, G qr` using `additive_large_sieve_mul_h`
  have hQsq_le : 4 * (Q : ℝ) ^ 2 ≤ 32 * (D₀ : ℝ) := by
    have hsq : (Nat.sqrt (2 * D₀)) ^ 2 ≤ 2 * D₀ := by
      have := Nat.sqrt_le (2 * D₀); linarith [sq (Nat.sqrt (2 * D₀))]
    have hQ2 : (Q : ℝ) ^ 2 ≤ 8 * (D₀ : ℝ) := by
      have h1 : (Q : ℝ) = 2 * (Nat.sqrt (2 * D₀) : ℝ) := by dsimp only [Q]; push_cast; ring
      rw [h1]
      have hsq_r : ((Nat.sqrt (2 * D₀) : ℝ)) ^ 2 ≤ 2 * (D₀ : ℝ) := by exact_mod_cast hsq
      nlinarith
    linarith
  set M₀ : ℝ := ((4 * (N : ℝ) + 4) * (h : ℝ) + 32 * (D₀ : ℝ)) * ((Nat.divisors h).card : ℝ)
  set S₀ : ℝ := ∑ n ∈ Finset.Icc 1 N, ‖c n‖ ^ 2
  have hM0_nn : 0 ≤ M₀ := by positivity
  have hS0_nn : 0 ≤ S₀ := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hls_m : ∀ m ∈ Finset.Icc 1 N,
      (∑ qr ∈ Farey,
        ‖∑ n ∈ Finset.Icc 1 m, c n * eExp ((n : ℝ) * ((h : ℝ) * (qr.2 : ℝ) / (qr.1 : ℝ)))‖ ^ 2) ≤
      M₀ * S₀ := by
    intro m hm
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
    have hmN : m ≤ N := (Finset.mem_Icc.mp hm).2
    have hls := additive_large_sieve_mul_h hh hQ1 hm1 c
    have hls_eq : (∑ qr ∈ Farey,
        ‖∑ n ∈ Finset.Icc 1 m, c n * eExp ((n : ℝ) * ((h : ℝ) * (qr.2 : ℝ) / (qr.1 : ℝ)))‖ ^ 2) =
        ∑ q ∈ Finset.Icc 1 Q, ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
          ‖∑ n ∈ Finset.Icc 1 m, c n * eExp ((n : ℝ) * ((h : ℝ) * (a : ℝ) / (q : ℝ)))‖ ^ 2 := by
      dsimp only [Farey]; rw [Finset.sum_sigma]
    rw [hls_eq]
    have hfac : (((4 * (m : ℝ) + 4) * (h : ℝ) + 4 * (Q : ℝ) ^ 2) * ((Nat.divisors h).card : ℝ)) ≤ M₀ := by
      dsimp only [M₀]
      have hm_r : (m : ℝ) ≤ (N : ℝ) := by exact_mod_cast hmN
      have hh_nn : (0 : ℝ) ≤ (h : ℝ) := Nat.cast_nonneg h
      have hτ_nn : (0 : ℝ) ≤ ((Nat.divisors h).card : ℝ) := Nat.cast_nonneg _
      have h1 : (4 * (m : ℝ) + 4) * (h : ℝ) + 4 * (Q : ℝ) ^ 2 ≤
          (4 * (N : ℝ) + 4) * (h : ℝ) + 32 * (D₀ : ℝ) := by nlinarith
      exact mul_le_mul_of_nonneg_right h1 hτ_nn
    have hsum_sub : (∑ n ∈ Finset.Icc 1 m, ‖c n‖ ^ 2) ≤ S₀ :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hmN)
        (fun _ _ _ => sq_nonneg _)
    have hsm_nn : 0 ≤ ∑ n ∈ Finset.Icc 1 m, ‖c n‖ ^ 2 :=
      Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    exact hls.trans (mul_le_mul hfac hsum_sub hsm_nn hM0_nn)
  have hsumG : (∑ qr ∈ Farey, G qr) ≤
      (2 + 2 * Real.pi ^ 2 * ((h : ℝ) * (N : ℝ) / (D₀ : ℝ)) ^ 2) * (M₀ * S₀) := by
    have hexp : (∑ qr ∈ Farey, G qr) =
        2 * (∑ qr ∈ Farey,
          ‖∑ n ∈ Finset.Icc 1 N, c n * eExp ((n : ℝ) * ((h : ℝ) * (qr.2 : ℝ) / (qr.1 : ℝ)))‖ ^ 2) +
        8 * Real.pi ^ 2 * ((h : ℝ) / (2 * (D₀ : ℝ))) ^ 2 * (N : ℝ) *
          ∑ m ∈ Finset.Icc 1 N, ∑ qr ∈ Farey,
            ‖∑ n ∈ Finset.Icc 1 m, c n * eExp ((n : ℝ) * ((h : ℝ) * (qr.2 : ℝ) / (qr.1 : ℝ)))‖ ^ 2 := by
      dsimp only [G]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_comm]
    rw [hexp]
    have h1 : (∑ qr ∈ Farey,
        ‖∑ n ∈ Finset.Icc 1 N, c n * eExp ((n : ℝ) * ((h : ℝ) * (qr.2 : ℝ) / (qr.1 : ℝ)))‖ ^ 2) ≤
        M₀ * S₀ := hls_m N (Finset.mem_Icc.mpr ⟨hN, le_rfl⟩)
    have h2 : (∑ m ∈ Finset.Icc 1 N, ∑ qr ∈ Farey,
        ‖∑ n ∈ Finset.Icc 1 m, c n * eExp ((n : ℝ) * ((h : ℝ) * (qr.2 : ℝ) / (qr.1 : ℝ)))‖ ^ 2) ≤
        (N : ℝ) * (M₀ * S₀) := by
      calc _ ≤ ∑ _m ∈ Finset.Icc 1 N, (M₀ * S₀) := Finset.sum_le_sum hls_m
        _ = ((Finset.Icc 1 N).card : ℝ) * (M₀ * S₀) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ = (N : ℝ) * (M₀ * S₀) := by rw [Nat.card_Icc]; simp
    have hc_nn : 0 ≤ 8 * Real.pi ^ 2 * ((h : ℝ) / (2 * (D₀ : ℝ))) ^ 2 * (N : ℝ) := by positivity
    have h3 : 8 * Real.pi ^ 2 * ((h : ℝ) / (2 * (D₀ : ℝ))) ^ 2 * (N : ℝ) * ((N : ℝ) * (M₀ * S₀)) =
        2 * Real.pi ^ 2 * ((h : ℝ) * (N : ℝ) / (D₀ : ℝ)) ^ 2 * (M₀ * S₀) := by ring
    nlinarith
  have hpi2 : Real.pi ^ 2 ≤ 10 := by
    have hpi : Real.pi < 3.15 := Real.pi_lt_d2
    have hpi0 : 0 ≤ Real.pi := le_of_lt Real.pi_pos
    nlinarith
  set t : ℝ := (h : ℝ) * (N : ℝ) / (D₀ : ℝ)
  have ht_nn : 0 ≤ t := by positivity
  have hconst : 24 * (2 + 2 * Real.pi ^ 2 * t ^ 2) ≤ 500 * (1 + t) ^ 2 := by
    have ht2 : t ^ 2 ≤ (1 + t) ^ 2 := by nlinarith
    have h1_le : 1 ≤ (1 + t) ^ 2 := by nlinarith
    nlinarith [sq_nonneg t]
  calc (∑ p ∈ Pset,
        ‖∑ n ∈ Finset.Icc 1 N,
          c n * eExp ((n : ℝ) * ((h : ℝ) * (halfRoot p.1 p.2 : ℝ) / (p.1 : ℝ)))‖ ^ 2)
      ≤ 24 * ∑ qr ∈ Farey, G qr := hstep1
    _ ≤ 24 * ((2 + 2 * Real.pi ^ 2 * t ^ 2) * (M₀ * S₀)) := by linarith
    _ = (24 * (2 + 2 * Real.pi ^ 2 * t ^ 2)) * (M₀ * S₀) := by ring
    _ ≤ (500 * (1 + t) ^ 2) * (M₀ * S₀) :=
        mul_le_mul_of_nonneg_right hconst (mul_nonneg hM0_nn hS0_nn)
    _ = 500 * (1 + (h : ℝ) * (N : ℝ) / (D₀ : ℝ)) ^ 2 * M₀ * S₀ := by ring

end ReciprocityRootL2

end Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4
