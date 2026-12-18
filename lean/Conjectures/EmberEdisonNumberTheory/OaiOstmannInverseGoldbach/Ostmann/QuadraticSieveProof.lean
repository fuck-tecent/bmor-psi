import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.QuadraticRoughPowerGrowth
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.QuadraticGrowthBridge
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.SummandLogarithmicLower

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Quadratic/QuadraticBalancedKernel.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

noncomputable def quadraticBalancedKernel (η : ℝ) (M N : ℕ) : ℕ :=
  ⌈8 * (N : ℝ) ^ 2 * (((M : ℝ) * N) ^ η) / M⌉₊

theorem quadratic_balanced_kernel_bounds {η : ℝ} (hη : 0 ≤ η)
    {M N : ℕ} (hM : 0 < M) (hN : 0 < N)
    (hsep : 4 * (N : ℝ) * (((M : ℝ) * N) ^ η) ≤ M) :
    0 < quadraticBalancedKernel η M N ∧ quadraticBalancedKernel η M N < M ∧
      (quadraticBalancedKernel η M N : ℝ) ≤
        8 * (N : ℝ) ^ 2 * (((M : ℝ) * N) ^ η) / M + 1 ∧
      8 * (N : ℝ) ^ 2 * (((M : ℝ) * N) ^ η) ≤
        (M : ℝ) * quadraticBalancedKernel η M N := by
  let Y := ((M : ℝ) * N) ^ η
  let q := 8 * (N : ℝ) ^ 2 * Y / M
  have hMR : (0 : ℝ) < M := by exact_mod_cast hM
  have hNR : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hY : 1 ≤ Y := Real.one_le_rpow (one_le_mul_of_one_le_of_one_le
    (by exact_mod_cast hM) hNR) hη
  have hq : 0 < q := by dsimp [q]; positivity
  have hM₄ : (4 : ℝ) ≤ M := by
    have : 1 ≤ (N : ℝ) * Y := one_le_mul_of_one_le_of_one_le hNR hY
    change 4 * (N : ℝ) * Y ≤ M at hsep
    nlinarith
  have hqM : q ≤ (M : ℝ) / 2 := by
    apply (div_le_iff₀ hMR).mpr
    have hs := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ 4 * N * Y) hsep 2
    have hYsq : Y ≤ Y ^ 2 := by nlinarith
    have hm := mul_le_mul_of_nonneg_left hYsq (sq_nonneg (N : ℝ))
    nlinarith
  have hlo : q ≤ (quadraticBalancedKernel η M N : ℝ) := Nat.le_ceil _
  have hhi : (quadraticBalancedKernel η M N : ℝ) < q + 1 := Nat.ceil_lt_add_one hq.le
  have hK : (0 : ℝ) < quadraticBalancedKernel η M N := hq.trans_le hlo
  have hKM : (quadraticBalancedKernel η M N : ℝ) < M := by linarith
  refine ⟨by exact_mod_cast hK, by exact_mod_cast hKM, hhi.le, ?_⟩
  have hh := (div_le_iff₀ hMR).mp hlo
  simpa only [mul_comm] using hh

theorem quadratic_balanced_kernel_cutoff {η : ℝ} (hη : 0 ≤ η)
    {M N : ℕ} (hM : 0 < M) (hN : 0 < N)
    (hsep : 4 * (N : ℝ) * (((M : ℝ) * N) ^ η) ≤ M) :
    2 * (2 * (N : ℝ)) ^ 2 * (((M : ℝ) * N) ^ η) ≤
      (M : ℝ) * ((quadraticBalancedKernel η M N : ℝ) + 1) := by
  have hh := (quadratic_balanced_kernel_bounds hη hM hN hsep).2.2.2
  nlinarith [Nat.cast_nonneg (α := ℝ) M]

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Quadratic/QuadraticBalancedScale.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

theorem quadratic_balanced_power_identity {M N Y ξ : ℝ}
    (hM : 0 < M) (hN : 0 < N) (hY : 0 ≤ Y) :
    Real.sqrt M * (16 * N ^ 2 * Y / M) ^ (ξ - 1 / 2) =
      16 ^ (ξ - 1 / 2) * Y ^ (ξ - 1 / 2) * (M ^ (1 - ξ) * N ^ (2 * ξ - 1)) := by
  have hm : M ^ (1 - ξ) = M ^ (1 / 2 : ℝ) / M ^ (ξ - 1 / 2) := by
    rw [← Real.rpow_sub hM]
    congr 1
    ring
  have hn : (N ^ 2) ^ (ξ - 1 / 2) = N ^ (2 * ξ - 1) := by
    rw [← Real.rpow_natCast N 2, ← Real.rpow_mul hN.le]
    congr 1
    ring
  rw [Real.div_rpow (by positivity) hM.le, Real.mul_rpow (by positivity) hY,
    Real.mul_rpow (by norm_num) (by positivity), hn, Real.sqrt_eq_rpow, hm]
  ring

theorem quadratic_balanced_scale {ξ η : ℝ} (hξ : 1 / 2 ≤ ξ) (hξ' : ξ ≤ 2)
    (hη : 0 ≤ η) {M N : ℕ} (hM : 0 < M) (hN : 0 < N)
    (hsep : 4 * (N : ℝ) * (((M : ℝ) * N) ^ η) ≤ M) :
    quadraticDescentScale ξ M N (quadraticBalancedKernel η M N) ≤
      300 * (((M : ℝ) * N) ^ η) ^ 2 *
        ((M : ℝ) + (M : ℝ) ^ (1 - ξ) * (N : ℝ) ^ (2 * ξ - 1)) := by
  let K := quadraticBalancedKernel η M N
  let Y := ((M : ℝ) * N) ^ η
  let S := (M : ℝ) ^ (1 - ξ) * (N : ℝ) ^ (2 * ξ - 1)
  have hM₁ : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hN₁ : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hMR : (0 : ℝ) < M := by exact_mod_cast hM
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  have hY : 1 ≤ Y := Real.one_le_rpow (one_le_mul_of_one_le_of_one_le hM₁ hN₁) hη
  obtain ⟨hK, _, hKu, hKl⟩ := quadratic_balanced_kernel_bounds hη hM hN hsep
  have hKR : (0 : ℝ) < K := by exact_mod_cast hK
  have hNM : (N : ℝ) ≤ M := by
    have hh := mul_le_mul_of_nonneg_left hY hNR.le
    change 4 * (N : ℝ) * Y ≤ M at hsep
    nlinarith
  have hSm : 0 ≤ S := by dsimp [S]; positivity
  have hYm : 1 ≤ Y ^ 2 := one_le_pow₀ hY
  have hsqrtM : Real.sqrt M ≤ M := Real.sqrt_le_self_iff.mpr (Or.inr hM₁)
  have htail : Real.sqrt M * N / Real.sqrt K ≤ M := by
    apply (div_le_iff₀ (Real.sqrt_pos.mpr hKR)).mpr
    have hsq : (Real.sqrt M * (N : ℝ)) ^ 2 ≤ ((M : ℝ) * Real.sqrt K) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt hMR.le, Real.sq_sqrt hKR.le]
      have hyN := mul_le_mul_of_nonneg_left hY (sq_nonneg (N : ℝ))
      change 8 * (N : ℝ) ^ 2 * Y ≤ (M : ℝ) * K at hKl
      nlinarith
    exact (sq_le_sq₀ (by positivity) (by positivity)).mp hsq
  have hkernel : Real.sqrt M * (K : ℝ) ^ (ξ - 1 / 2) ≤
      4 * M + 256 * Y ^ 2 * S := by
    by_cases hq : 8 * (N : ℝ) ^ 2 * Y / M ≤ 1
    · have hK₂ : (K : ℝ) ≤ 2 := by
        change (K : ℝ) ≤ 8 * (N : ℝ) ^ 2 * Y / M + 1 at hKu
        linarith
      have hp : (K : ℝ) ^ (ξ - 1 / 2) ≤ 4 := by
        calc
          _ ≤ (2 : ℝ) ^ (ξ - 1 / 2) := Real.rpow_le_rpow hKR.le hK₂ (by linarith)
          _ ≤ (2 : ℝ) ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
          _ = 4 := by norm_num
      have hh := mul_le_mul_of_nonneg_left hp (Real.sqrt_nonneg (M : ℝ))
      nlinarith
    · have hKq : (K : ℝ) ≤ 16 * (N : ℝ) ^ 2 * Y / M := by
        change (K : ℝ) ≤ 8 * (N : ℝ) ^ 2 * Y / M + 1 at hKu
        rw [show 16 * (N : ℝ) ^ 2 * Y / M = 2 * (8 * (N : ℝ) ^ 2 * Y / M) by ring]
        linarith
      have hp := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow hKR.le hKq (by linarith : 0 ≤ ξ - 1 / 2))
        (Real.sqrt_nonneg (M : ℝ))
      rw [quadratic_balanced_power_identity hMR hNR (by positivity)] at hp
      have hc : (16 : ℝ) ^ (ξ - 1 / 2) ≤ 256 := by
        calc
          _ ≤ (16 : ℝ) ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
          _ = 256 := by norm_num
      have hy : Y ^ (ξ - 1 / 2) ≤ Y ^ (2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hY (by linarith)
      rw [Real.rpow_two] at hy
      have hh : (16 : ℝ) ^ (ξ - 1 / 2) * Y ^ (ξ - 1 / 2) * S ≤ 256 * Y ^ 2 * S := by
        gcongr
      change Real.sqrt M * (K : ℝ) ^ (ξ - 1 / 2) ≤ _ at hp
      exact hp.trans (hh.trans (le_add_of_nonneg_left (by positivity)))
  change (M : ℝ) + N + Real.sqrt M * (K : ℝ) ^ (ξ - 1 / 2) +
    Real.sqrt M * N / Real.sqrt K ≤ 300 * Y ^ 2 * ((M : ℝ) + S)
  have hmY := mul_le_mul_of_nonneg_right hYm hMR.le
  have hsY : 0 ≤ Y ^ 2 * S := mul_nonneg (sq_nonneg Y) hSm
  nlinarith

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Quadratic/QuadraticLongRows.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped Classical BigOperators

theorem quadratic_long_rows {ξ : ℝ} (h : QuadraticSieveGrowth ξ)
    (hξ : 1 / 2 ≤ ξ) (hξ' : ξ ≤ 2) (ε : ℝ) (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ η ≤ ε / 4 ∧ ∃ C : ℝ, 0 < C ∧ ∀ M N : ℕ,
      0 < M → 0 < N → 4 * (N : ℝ) * (((M : ℝ) * N) ^ η) ≤ M →
      ∀ v : ℕ → ℂ,
        (∑ m ∈ (oddSquarefreeRange (2 * M)).filter (M ≤ ·),
          ‖quadraticTransposeSum N v m‖ ^ 2) ≤
          C * ((M : ℝ) * N) ^ ε *
            ((M : ℝ) + (M : ℝ) ^ (1 - ξ) * (N : ℝ) ^ (2 * ξ - 1)) *
              quadraticSieveEnergy N v := by
  obtain ⟨η, hη, hηε, C, hC, hc⟩ := quadratic_rough_power_growth h hξ hξ'
    (ε / 4) (by positivity)
  refine ⟨η, hη, hηε, 300 * C, by positivity, ?_⟩
  intro M N hM hN hsep v
  let K := quadraticBalancedKernel η M N
  obtain ⟨hK, hKM, _, _⟩ := quadratic_balanced_kernel_bounds hη.le hM hN hsep
  have hcut := quadratic_balanced_kernel_cutoff hη.le hM hN hsep
  have hb := hc M N K hM hN hK hKM.le hcut v
  have hs := quadratic_balanced_scale hξ hξ' hη.le hM hN hsep
  have hX : 1 ≤ (M : ℝ) * N := one_le_mul_of_one_le_of_one_le
    (by exact_mod_cast hM) (by exact_mod_cast hN)
  have hXp : 0 < (M : ℝ) * N := lt_of_lt_of_le zero_lt_one hX
  have hpow : (((M : ℝ) * N) ^ (ε / 4)) * ((((M : ℝ) * N) ^ η) ^ 2) ≤
      ((M : ℝ) * N) ^ ε := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hXp.le, ← Real.rpow_add hXp]
    exact Real.rpow_le_rpow_of_exponent_le hX (by linarith)
  have hE : 0 ≤ quadraticSieveEnergy N v := Finset.sum_nonneg fun _ _ => sq_nonneg _
  apply (quadratic_rough_dyadic_domination hM hKM v).trans (hb.trans ?_)
  calc
    _ ≤ C * ((M : ℝ) * N) ^ (ε / 4) *
        (300 * ((((M : ℝ) * N) ^ η) ^ 2) *
          ((M : ℝ) + (M : ℝ) ^ (1 - ξ) * (N : ℝ) ^ (2 * ξ - 1))) *
            quadraticSieveEnergy N v := by gcongr
    _ = (300 * C) * (((M : ℝ) * N) ^ (ε / 4) * ((((M : ℝ) * N) ^ η) ^ 2)) *
        ((M : ℝ) + (M : ℝ) ^ (1 - ξ) * (N : ℝ) ^ (2 * ξ - 1)) *
          quadraticSieveEnergy N v := by ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ hE
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact mul_le_mul_of_nonneg_left hpow (by positivity)

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Quadratic/QuadraticShortRowsScale.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

theorem quadratic_short_rows_scale {ξ M N Y : ℝ} (hξ : 1 ≤ ξ) (hξ' : ξ ≤ 2)
    (hM : 0 < M) (hN : 0 < N) (hY : 1 ≤ Y) (hMN : M ≤ 4 * N * Y) :
    N ^ ξ ≤ 4 * Y * (M ^ (1 - ξ) * N ^ (2 * ξ - 1)) := by
  have hm : M ^ (1 - ξ) * M ^ (ξ - 1) = 1 := by
    rw [← Real.rpow_add hM]
    convert Real.rpow_zero M using 1
    congr 1
    ring
  have hn : N ^ (2 * ξ - 1) / N ^ (ξ - 1) = N ^ ξ := by
    rw [← Real.rpow_sub hN]
    congr 1
    ring
  have he : M ^ (1 - ξ) * N ^ (2 * ξ - 1) * (M / N) ^ (ξ - 1) = N ^ ξ := by
    rw [Real.div_rpow hM.le hN.le]
    calc
      _ = (M ^ (1 - ξ) * M ^ (ξ - 1)) * (N ^ (2 * ξ - 1) / N ^ (ξ - 1)) := by ring
      _ = _ := by rw [hm, hn, one_mul]
  have hratio : M / N ≤ 4 * Y := (div_le_iff₀ hN).mpr (by nlinarith)
  have hp : (M / N) ^ (ξ - 1) ≤ 4 * Y := by
    calc
      _ ≤ (4 * Y) ^ (ξ - 1) := Real.rpow_le_rpow (by positivity) hratio (by linarith)
      _ ≤ (4 * Y) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      _ = _ := Real.rpow_one _
  rw [← he]
  simpa only [mul_comm] using mul_le_mul_of_nonneg_left hp (by positivity : 0 ≤ M ^ (1 - ξ) * N ^ (2 * ξ - 1))

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Quadratic/QuadraticDyadicGrowth.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped Classical BigOperators

theorem quadratic_dyadic_growth {ξ : ℝ} (h : QuadraticSieveGrowth ξ)
    (hξ : 1 ≤ ξ) (hξ' : ξ ≤ 2) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ M N : ℕ, 0 < M → 0 < N → ∀ v : ℕ → ℂ,
      (∑ m ∈ (oddSquarefreeRange (2 * M)).filter (M ≤ ·),
        ‖quadraticTransposeSum N v m‖ ^ 2) ≤
        C * ((M : ℝ) * N) ^ ε *
          ((M : ℝ) + (M : ℝ) ^ (1 - ξ) * (N : ℝ) ^ (2 * ξ - 1)) *
            quadraticSieveEnergy N v := by
  obtain ⟨η, hη, hηε, A, hA, ha⟩ := quadratic_long_rows h (by linarith) hξ' ε hε
  obtain ⟨B, hB, hb⟩ := h (ε / 4) (by positivity)
  let D := 8 * B * 2 ^ (ε / 4)
  refine ⟨A + D, by dsimp [D]; positivity, ?_⟩
  intro M N hM hN v
  have hMR : (0 : ℝ) < M := by exact_mod_cast hM
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  have hX : 1 ≤ (M : ℝ) * N := one_le_mul_of_one_le_of_one_le
    (by exact_mod_cast hM) (by exact_mod_cast hN)
  have hXp : 0 < (M : ℝ) * N := lt_of_lt_of_le zero_lt_one hX
  have hE : 0 ≤ quadraticSieveEnergy N v := Finset.sum_nonneg fun _ _ => sq_nonneg _
  by_cases hsep : 4 * (N : ℝ) * (((M : ℝ) * N) ^ η) ≤ M
  · apply (ha M N hM hN hsep v).trans
    have hD : 0 < D := by dsimp [D]; positivity
    gcongr
    linarith
  · have hY : 1 ≤ ((M : ℝ) * N) ^ η := Real.one_le_rpow hX hη.le
    have hs := quadratic_short_rows_scale hξ hξ' hMR hNR hY (le_of_lt (lt_of_not_ge hsep))
    have ht := quadraticTranspose_of_bound (hb (2 * M) N (by omega) hN) v
    have hsmall : 2 * (M : ℝ) + (N : ℝ) ^ ξ ≤
        4 * (((M : ℝ) * N) ^ η) *
          ((M : ℝ) + (M : ℝ) ^ (1 - ξ) * (N : ℝ) ^ (2 * ξ - 1)) := by
      have hm := mul_le_mul_of_nonneg_right hY hMR.le
      nlinarith only [hs, hm, hMR]
    have hpow : ((M : ℝ) * N) ^ (ε / 4) * ((M : ℝ) * N) ^ η ≤
        ((M : ℝ) * N) ^ ε := by
      rw [← Real.rpow_add hXp]
      exact Real.rpow_le_rpow_of_exponent_le hX (by linarith)
    have hprod : (((2 * M : ℕ) : ℝ) * N) ^ (ε / 4) =
        2 ^ (ε / 4) * ((M : ℝ) * N) ^ (ε / 4) := by
      simp only [Nat.cast_mul, Nat.cast_ofNat]
      rw [mul_assoc, Real.mul_rpow (by norm_num) hXp.le]
    apply (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun _ _ _ => sq_nonneg _)).trans (ht.trans ?_)
    simp only [Nat.cast_mul, Nat.cast_ofNat] at ht ⊢
    rw [show (2 * (M : ℝ) * N) ^ (ε / 4) =
      2 ^ (ε / 4) * ((M : ℝ) * N) ^ (ε / 4) by
      simpa only [Nat.cast_mul, Nat.cast_ofNat] using hprod]
    calc
      _ ≤ 2 * (B * (2 ^ (ε / 4) * ((M : ℝ) * N) ^ (ε / 4)) *
          (4 * (((M : ℝ) * N) ^ η) *
            ((M : ℝ) + (M : ℝ) ^ (1 - ξ) * (N : ℝ) ^ (2 * ξ - 1)))) *
              quadraticSieveEnergy N v := by gcongr
      _ = D * (((M : ℝ) * N) ^ (ε / 4) * ((M : ℝ) * N) ^ η) *
          ((M : ℝ) + (M : ℝ) ^ (1 - ξ) * (N : ℝ) ^ (2 * ξ - 1)) *
            quadraticSieveEnergy N v := by dsimp [D]; ring
      _ ≤ (A + D) * ((M : ℝ) * N) ^ ε *
          ((M : ℝ) + (M : ℝ) ^ (1 - ξ) * (N : ℝ) ^ (2 * ξ - 1)) *
            quadraticSieveEnergy N v := by
        apply mul_le_mul_of_nonneg_right _ hE
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact mul_le_mul (by linarith) hpow (by positivity) (by dsimp [D]; positivity)

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Quadratic/QuadraticWideRows.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped Classical BigOperators

noncomputable def quadraticWideRows (M : ℕ) : Finset ℕ :=
  (oddSquarefreeRange (4 * M)).filter (M ≤ ·)

theorem quadraticWideRows_energy (M N : ℕ) (v : ℕ → ℂ) :
    quadraticRowEnergy (quadraticWideRows M) N v ≤
      (∑ m ∈ (oddSquarefreeRange (2 * M)).filter (M ≤ ·), ‖quadraticTransposeSum N v m‖ ^ 2) +
      ∑ m ∈ (oddSquarefreeRange (2 * (2 * M))).filter (2 * M ≤ ·), ‖quadraticTransposeSum N v m‖ ^ 2 := by
  have hs := Finset.sum_filter_add_sum_filter_not (quadraticWideRows M) (fun m => m ≤ 2 * M)
    (fun m => ‖quadraticTransposeSum N v m‖ ^ 2)
  rw [quadraticRowEnergy, ← hs]
  apply add_le_add
  · apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => sq_nonneg _)
    intro m hm
    obtain ⟨hm, hhi⟩ := Finset.mem_filter.mp hm
    obtain ⟨hm, hlo⟩ := Finset.mem_filter.mp hm
    obtain ⟨hi, ho, hsf⟩ := Finset.mem_filter.mp hm
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hi).1, hhi⟩, ho, hsf⟩, hlo⟩
  · apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => sq_nonneg _)
    intro m hm
    obtain ⟨hm, hhi⟩ := Finset.mem_filter.mp hm
    obtain ⟨hm, _⟩ := Finset.mem_filter.mp hm
    apply Finset.mem_filter.mpr
    refine ⟨?_, by omega⟩
    simpa only [show 2 * (2 * M) = 4 * M by omega] using hm

theorem quadratic_wide_rows_growth {ξ : ℝ} (h : QuadraticSieveGrowth ξ)
    (hξ : 1 ≤ ξ) (hξ' : ξ ≤ 2) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ M N : ℕ, 0 < M → 0 < N →
      QuadraticRowBound (quadraticWideRows M) N
        (C * ((M : ℝ) * N) ^ ε *
          ((M : ℝ) + (M : ℝ) ^ (1 - ξ) * (N : ℝ) ^ (2 * ξ - 1))) := by
  obtain ⟨C, hC, hc⟩ := quadratic_dyadic_growth h hξ hξ' ε hε
  refine ⟨C * (1 + 2 * 2 ^ ε), by positivity, ?_⟩
  intro M N hM hN v
  have hMR : (0 : ℝ) < M := by exact_mod_cast hM
  have hNM : (0 : ℝ) < N := by exact_mod_cast hN
  have hE : 0 ≤ quadraticSieveEnergy N v := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hS : 0 ≤ (M : ℝ) ^ (1 - ξ) * (N : ℝ) ^ (2 * ξ - 1) := by positivity
  have hscale : ((2 * M : ℕ) : ℝ) + ((2 * M : ℕ) : ℝ) ^ (1 - ξ) * (N : ℝ) ^ (2 * ξ - 1) ≤
      2 * ((M : ℝ) + (M : ℝ) ^ (1 - ξ) * (N : ℝ) ^ (2 * ξ - 1)) := by
    have hp : ((2 * M : ℕ) : ℝ) ^ (1 - ξ) ≤ (M : ℝ) ^ (1 - ξ) := by
      simp only [Nat.cast_mul, Nat.cast_ofNat]
      rw [Real.mul_rpow (by norm_num) hMR.le]
      have hh : (2 : ℝ) ^ (1 - ξ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith)
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hh (Real.rpow_nonneg hMR.le _)
    have hh := mul_le_mul_of_nonneg_right hp (Real.rpow_nonneg hNM.le (2 * ξ - 1))
    simp only [Nat.cast_mul, Nat.cast_ofNat] at hh ⊢
    nlinarith
  have hprod : (((2 * M : ℕ) : ℝ) * N) ^ ε = 2 ^ ε * ((M : ℝ) * N) ^ ε := by
    simp only [Nat.cast_mul, Nat.cast_ofNat]
    rw [mul_assoc, Real.mul_rpow (by norm_num) (by positivity)]
  have hsecond := hc (2 * M) N (by omega) hN v
  rw [hprod] at hsecond
  have hb : C * (2 ^ ε * ((M : ℝ) * N) ^ ε) *
      (((2 * M : ℕ) : ℝ) + ((2 * M : ℕ) : ℝ) ^ (1 - ξ) * (N : ℝ) ^ (2 * ξ - 1)) *
        quadraticSieveEnergy N v ≤
      C * (2 ^ ε * ((M : ℝ) * N) ^ ε) *
        (2 * ((M : ℝ) + (M : ℝ) ^ (1 - ξ) * (N : ℝ) ^ (2 * ξ - 1))) *
          quadraticSieveEnergy N v := by gcongr
  have hfirst := hc M N hM hN v
  have htotal := (quadraticWideRows_energy M N v).trans (add_le_add hfirst (hsecond.trans hb))
  convert htotal using 1
  ring

theorem quadratic_prime_dilation_image {M Q p m : ℕ} (hQ : 2 ≤ Q)
    (hp : p.Prime) (hpQ : Q < p) (hp2Q : p ≤ 2 * Q)
    (hm : m ∈ (oddSquarefreeRange (2 * M)).filter (M ≤ ·)) (hpm : ¬p ∣ m) :
    p * m ∈ quadraticWideRows (Q * M) := by
  obtain ⟨hm, hlow⟩ := Finset.mem_filter.mp hm
  obtain ⟨hm, ho, hsf⟩ := Finset.mem_filter.mp hm
  obtain ⟨hm₁, hm₂⟩ := Finset.mem_Icc.mp hm
  have hcop := hp.coprime_iff_not_dvd.mpr hpm
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by nlinarith [hp.pos], ?_⟩,
    (hp.odd_of_ne_two (by omega)).mul ho, (Nat.squarefree_mul hcop).mpr ⟨hp.squarefree, hsf⟩⟩, ?_⟩
  · have hh := Nat.mul_le_mul hp2Q hm₂
    nlinarith
  · exact Nat.mul_le_mul hpQ.le hlow

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Quadratic/QuadraticDilationPrimes.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Filter
open scoped Classical BigOperators

theorem quadratic_dilation_primes_sqrt :
    ∀ᶠ Q : ℕ in atTop, 2 ≤ Q ∧ Real.sqrt Q ≤ (sizePrimeBand Q).card := by
  have hlog := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).bound
    (by norm_num : (0 : ℝ) < 1 / 8)
  obtain ⟨A, hA⟩ := eventually_atTop.mp (tendsto_natCast_atTop_atTop.eventually hlog)
  filter_upwards [sizePrimeBand_eventual_bounds, eventually_ge_atTop A] with Q hband hQA
  have hQ : (0 : ℝ) < Q := by exact_mod_cast (by omega : 0 < Q)
  have hh := hA (2 * Q) (by omega)
  simp only [Nat.cast_mul, Nat.cast_ofNat, Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg (by positivity : 0 ≤ 2 * (Q : ℝ)) (1 / 2 : ℝ))] at hh
  rw [← Real.sqrt_eq_rpow, Real.sqrt_mul (by norm_num)] at hh
  have hs2 : Real.sqrt 2 ≤ 2 := by
    have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    nlinarith [Real.sqrt_nonneg (2 : ℝ)]
  have hsmall : 4 * Real.log (2 * (Q : ℝ)) ≤ Real.sqrt Q := by
    have hm := mul_le_mul_of_nonneg_right hs2 (Real.sqrt_nonneg (Q : ℝ))
    nlinarith [le_abs_self (Real.log (2 * (Q : ℝ)))]
  have hden : 0 < 4 * Real.log (2 * (Q : ℝ)) := by
    apply mul_pos (by norm_num)
    apply Real.log_pos
    have : (2 : ℝ) ≤ Q := by exact_mod_cast hband.1
    linarith
  refine ⟨hband.1, le_trans ?_ hband.2.1⟩
  apply (le_div_iff₀ hden).mpr
  have hm := mul_le_mul_of_nonneg_left hsmall (Real.sqrt_nonneg (Q : ℝ))
  simpa only [Real.mul_self_sqrt hQ.le] using hm

theorem quadratic_dilation_prime_supply (δ : ℝ) (hδ : 0 < δ) :
    ∃ C : ℝ, 2 ≤ C ∧ ∀ X Q : ℕ, 0 < X →
      C * (X : ℝ) ^ δ ≤ Q →
        2 ≤ Q ∧ 6 * Nat.log 2 X ≤ (sizePrimeBand Q).card := by
  obtain ⟨Q₀, hQ₀⟩ := eventually_atTop.mp quadratic_dilation_primes_sqrt
  let A := 1 + ((δ / 2) * Real.log 2)⁻¹
  let C := (Q₀ : ℝ) + 2 + (6 * A) ^ 2
  have hA : 0 < A := by dsimp [A]; positivity
  have hC : 2 ≤ C := by dsimp [C]; nlinarith [sq_nonneg (6 * A), Nat.cast_nonneg (α := ℝ) Q₀]
  refine ⟨C, hC, ?_⟩
  intro X Q hX hCQ
  have hXp : (0 : ℝ) < X := by exact_mod_cast hX
  have hX₁ : (1 : ℝ) ≤ X := by exact_mod_cast hX
  have hp : 1 ≤ (X : ℝ) ^ δ := Real.one_le_rpow hX₁ hδ.le
  have hQreal : (Q₀ : ℝ) ≤ Q := by
    have : (Q₀ : ℝ) ≤ C := by dsimp [C]; nlinarith [sq_nonneg (6 * A)]
    have hle := le_mul_of_one_le_right (by linarith : 0 ≤ C) hp
    exact this.trans (hle.trans hCQ)
  have hband := hQ₀ Q (by exact_mod_cast hQreal)
  have hlog : (Nat.log 2 X : ℝ) ≤ A * (X : ℝ) ^ (δ / 2) := by
    have hh := quadratic_dyadic_count_bound (δ / 2) (by positivity) X hX
    dsimp [A]
    push_cast at hh
    linarith
  have hroot : 6 * A * (X : ℝ) ^ (δ / 2) ≤ Real.sqrt Q := by
    apply (Real.le_sqrt (by positivity) (Nat.cast_nonneg Q)).mpr
    have hCbig : (6 * A) ^ 2 ≤ C := by dsimp [C]; nlinarith [Nat.cast_nonneg (α := ℝ) Q₀]
    have he : ((X : ℝ) ^ (δ / 2)) ^ 2 = (X : ℝ) ^ δ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hXp.le]
      congr 1
      ring
    rw [mul_pow, mul_pow, he]
    have hh := mul_le_mul_of_nonneg_right hCbig (Real.rpow_nonneg hXp.le δ)
    nlinarith
  refine ⟨hband.1, ?_⟩
  have hh := (mul_le_mul_of_nonneg_left hlog (by norm_num : (0 : ℝ) ≤ 6)).trans
    (by simpa only [mul_assoc] using hroot.trans hband.2)
  exact_mod_cast hh

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Quadratic/QuadraticDyadicDilation.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped Classical BigOperators

theorem quadratic_dyadic_dilation (δ : ℝ) (hδ : 0 < δ) :
    ∃ C : ℝ, 2 ≤ C ∧ ∀ M N Q : ℕ, 0 < M → 0 < N →
      C * ((2 * (M : ℝ) * N) ^ δ) ≤ Q → ∀ U : ℝ, 0 ≤ U →
      QuadraticRowBound (quadraticWideRows (Q * M)) N U →
      QuadraticRowBound ((oddSquarefreeRange (2 * M)).filter (M ≤ ·)) N (4 * U) := by
  obtain ⟨C, hC, hc⟩ := quadratic_dilation_prime_supply δ hδ
  refine ⟨C, hC, ?_⟩
  intro M N Q hM hN hQ U hU hbound
  have hX : 0 < 2 * M * N := by positivity
  obtain ⟨hQ₂, hcount⟩ := hc (2 * M * N) Q hX
    (by simpa only [Nat.cast_mul, Nat.cast_ofNat] using hQ)
  have hNlog : Nat.log 2 N ≤ Nat.log 2 (2 * M * N) :=
    Nat.log_mono_right (by nlinarith)
  have hMlog : Nat.log 2 (2 * M) ≤ Nat.log 2 (2 * M * N) :=
    Nat.log_mono_right (by nlinarith)
  have hlogpos : 1 ≤ Nat.log 2 (2 * M * N) :=
    Nat.le_log_of_pow_le (by norm_num) (by norm_num; nlinarith)
  apply quadratic_prime_dilation (P := sizePrimeBand Q) (R := 2 * M)
    (fun p hp => (mem_sizePrimeBand.mp hp).1) (by omega)
    (fun m hm => ?_) (fun p hp m hm hpm => ?_)
    (by omega) hU hbound
  · have hi := Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hm).1).1
    exact hi
  · obtain ⟨hp, hpQ, hp2Q⟩ := mem_sizePrimeBand.mp hp
    exact quadratic_prime_dilation_image hQ₂ hp hpQ hp2Q hm hpm

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Quadratic/QuadraticBalancedExponent.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

noncomputable def quadraticImprovedExponent (ξ : ℝ) : ℝ := 2 - 1 / ξ

theorem quadratic_improved_exponent_bounds {ξ : ℝ} (hξ : 1 ≤ ξ) :
    1 ≤ quadraticImprovedExponent ξ ∧ quadraticImprovedExponent ξ ≤ 2 := by
  have hpos : 0 < ξ := by linarith
  have hdiv : 1 / ξ ≤ 1 := (div_le_one hpos).mpr hξ
  unfold quadraticImprovedExponent
  constructor <;> linarith [one_div_pos.mpr hpos]

theorem quadratic_improved_exponent_balance {ξ : ℝ} (hξ : 0 < ξ) :
    quadraticImprovedExponent ξ * ξ = 2 * ξ - 1 := by
  unfold quadraticImprovedExponent
  field_simp

theorem quadratic_balanced_row_power {ξ N L : ℝ} (hξ : 1 ≤ ξ) (hN : 0 < N)
    (hL : N ^ quadraticImprovedExponent ξ ≤ L) :
    L ^ (1 - ξ) * N ^ (2 * ξ - 1) ≤ N ^ quadraticImprovedExponent ξ := by
  have hp : 0 < N ^ quadraticImprovedExponent ξ := Real.rpow_pos_of_pos hN _
  calc
    _ ≤ (N ^ quadraticImprovedExponent ξ) ^ (1 - ξ) * N ^ (2 * ξ - 1) :=
      mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_nonpos hp hL (by linarith)) (by positivity)
    _ = N ^ quadraticImprovedExponent ξ := by
      rw [← Real.rpow_mul hN.le, ← Real.rpow_add hN]
      congr 1
      have hh := quadratic_improved_exponent_balance (by linarith : 0 < ξ)
      nlinarith

noncomputable def quadraticDilationCutoff (C δ p : ℝ) (M N : ℕ) : ℕ :=
  ⌈C * (2 * (M : ℝ) * N) ^ δ * max 1 ((N : ℝ) ^ p / M)⌉₊

theorem quadratic_dilation_cutoff_bounds {C δ p : ℝ} (hC : 1 ≤ C) (hδ : 0 ≤ δ)
    {M N : ℕ} (hM : 0 < M) (hN : 0 < N) :
    C * (2 * (M : ℝ) * N) ^ δ ≤ quadraticDilationCutoff C δ p M N ∧
      (N : ℝ) ^ p ≤ ((quadraticDilationCutoff C δ p M N * M : ℕ) : ℝ) ∧
      ((quadraticDilationCutoff C δ p M N * M : ℕ) : ℝ) ≤
        (C + 1) * (2 * (M : ℝ) * N) ^ δ * ((M : ℝ) + (N : ℝ) ^ p) := by
  let Y := (2 * (M : ℝ) * N) ^ δ
  have hMR : (0 : ℝ) < M := by exact_mod_cast hM
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  have hY : 1 ≤ Y := Real.one_le_rpow (by
    have hM₁ : (1 : ℝ) ≤ M := by exact_mod_cast hM
    have hN₁ : (1 : ℝ) ≤ N := by exact_mod_cast hN
    nlinarith) hδ
  have hlo : C * Y * max 1 ((N : ℝ) ^ p / M) ≤ quadraticDilationCutoff C δ p M N := Nat.le_ceil _
  have hhi : (quadraticDilationCutoff C δ p M N : ℝ) ≤
      C * Y * max 1 ((N : ℝ) ^ p / M) + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have hCY : 1 ≤ C * Y := one_le_mul_of_one_le_of_one_le hC hY
  have hmax : max 1 ((N : ℝ) ^ p / M) * M = max (M : ℝ) ((N : ℝ) ^ p) := by
    rw [max_mul_of_nonneg _ _ hMR.le, one_mul, div_mul_cancel₀ _ hMR.ne']
  refine ⟨?_, ?_, ?_⟩
  · exact (le_mul_of_one_le_right (by positivity) (le_max_left _ _)).trans hlo
  · have hh := mul_le_mul_of_nonneg_right hlo hMR.le
    rw [Nat.cast_mul]
    calc
      _ ≤ max (M : ℝ) ((N : ℝ) ^ p) := le_max_right _ _
      _ ≤ C * Y * max (M : ℝ) ((N : ℝ) ^ p) := le_mul_of_one_le_left (by positivity) hCY
      _ ≤ _ := by simpa only [mul_assoc, hmax] using hh
  · have hh := mul_le_mul_of_nonneg_right hhi hMR.le
    have hm : (M : ℝ) ≤ Y * ((M : ℝ) + (N : ℝ) ^ p) := by nlinarith [Real.rpow_pos_of_pos hNR p]
    have hmaxsum : max (M : ℝ) ((N : ℝ) ^ p) ≤ (M : ℝ) + (N : ℝ) ^ p :=
      max_le (le_add_of_nonneg_right (by positivity)) (le_add_of_nonneg_left hMR.le)
    rw [Nat.cast_mul]
    calc
      _ ≤ C * Y * max (M : ℝ) ((N : ℝ) ^ p) + M := by
        simpa only [add_mul, one_mul, mul_assoc, hmax] using hh
      _ ≤ C * Y * ((M : ℝ) + (N : ℝ) ^ p) + Y * ((M : ℝ) + (N : ℝ) ^ p) := by gcongr
      _ = _ := by dsimp [Y]; ring

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Quadratic/QuadraticDilationPowerCost.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

theorem quadratic_dilation_power_cost {ξ δ a D M N L : ℝ}
    (hξ : 1 ≤ ξ) (hδ : 0 ≤ δ) (hδ' : δ ≤ 1) (ha : 0 ≤ a) (hD : 1 ≤ D)
    (hM : 1 ≤ M) (hN : 1 ≤ N) (hL : N ^ quadraticImprovedExponent ξ ≤ L)
    (hLu : L ≤ D * (2 * M * N) ^ δ * (M + N ^ quadraticImprovedExponent ξ)) :
    (L * N) ^ a * (L + L ^ (1 - ξ) * N ^ (2 * ξ - 1)) ≤
      (3 * D * (4 * D) ^ a) * (M * N) ^ (4 * a + δ) *
        (M + N ^ quadraticImprovedExponent ξ) := by
  let X := M * N
  let H := M + N ^ quadraticImprovedExponent ξ
  have hMp : 0 < M := lt_of_lt_of_le zero_lt_one hM
  have hNp : 0 < N := lt_of_lt_of_le zero_lt_one hN
  have hXp : 0 < X := mul_pos hMp hNp
  have hX : 1 ≤ X := one_le_mul_of_one_le_of_one_le hM hN
  have hHp : 0 < H := by dsimp [H]; positivity
  have hLp : 0 < L := lt_of_lt_of_le (by positivity) hL
  have hMX : M ≤ X := le_mul_of_one_le_right hMp.le hN
  have hNX : N ≤ X := le_mul_of_one_le_left hNp.le hM
  have hH : H ≤ 2 * X ^ 2 := by
    have hp := Real.rpow_le_rpow_of_exponent_le hN (quadratic_improved_exponent_bounds hξ).2
    rw [Real.rpow_two] at hp
    have hs := pow_le_pow_left₀ hNp.le hNX 2
    have hXX := le_self_pow₀ hX (by norm_num : (2 : ℕ) ≠ 0)
    dsimp [H]
    nlinarith
  have htwoX : 1 ≤ 2 * X := by linarith
  have hLpoly : L ≤ 4 * D * X ^ 3 := by
    have hp : (2 * X) ^ δ ≤ 2 * X := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le htwoX hδ'
    calc
      _ ≤ D * (2 * X) ^ δ * H := by simpa only [X, H, mul_assoc] using hLu
      _ ≤ D * (2 * X) * (2 * X ^ 2) := by gcongr
      _ = _ := by ring
  have hLN : L * N ≤ 4 * D * X ^ 4 := by
    calc
      _ ≤ (4 * D * X ^ 3) * X := mul_le_mul hLpoly hNX hNp.le (by positivity)
      _ = _ := by ring
  have hmass : L + L ^ (1 - ξ) * N ^ (2 * ξ - 1) ≤ 3 * D * X ^ δ * H := by
    have hs := quadratic_balanced_row_power hξ hNp hL
    have htwo : (2 : ℝ) ^ δ ≤ 2 := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hδ'
    have hpow : 1 ≤ X ^ δ := Real.one_le_rpow hX hδ
    have hsum : N ^ quadraticImprovedExponent ξ ≤ X ^ δ * H := by
      have hh : N ^ quadraticImprovedExponent ξ ≤ H := le_add_of_nonneg_left hMp.le
      exact hh.trans (le_mul_of_one_le_left hHp.le hpow)
    have hLshort : L ≤ 2 * D * X ^ δ * H := by
      calc
        _ ≤ D * (2 * X) ^ δ * H := by simpa only [X, H, mul_assoc] using hLu
        _ = D * (2 ^ δ * X ^ δ) * H := by rw [Real.mul_rpow (by norm_num) hXp.le]
        _ = (D * X ^ δ * H) * 2 ^ δ := by ring
        _ ≤ (D * X ^ δ * H) * 2 := mul_le_mul_of_nonneg_left htwo (by positivity)
        _ = _ := by ring
    have hDX := mul_le_mul_of_nonneg_right hD (show 0 ≤ X ^ δ * H by positivity)
    nlinarith only [hs, hsum, hLshort, hDX]
  have hpower : (L * N) ^ a ≤ (4 * D) ^ a * X ^ (4 * a) := by
    calc
      _ ≤ (4 * D * X ^ 4) ^ a := Real.rpow_le_rpow (by positivity) hLN ha
      _ = _ := by
        rw [Real.mul_rpow (by positivity) (by positivity)]
        congr 1
        rw [← Real.rpow_natCast X 4, ← Real.rpow_mul hXp.le]
        norm_num
  calc
    _ ≤ ((4 * D) ^ a * X ^ (4 * a)) * (3 * D * X ^ δ * H) :=
      mul_le_mul hpower hmass (by positivity) (by positivity)
    _ = _ := by
      change _ = (3 * D * (4 * D) ^ a) * X ^ (4 * a + δ) * H
      rw [Real.rpow_add hXp]
      ring

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Quadratic/QuadraticDyadicImprovement.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped Classical BigOperators

theorem quadratic_dyadic_improvement {ξ : ℝ} (h : QuadraticSieveGrowth ξ)
    (hξ : 1 ≤ ξ) (hξ' : ξ ≤ 2) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ M N : ℕ, 0 < M → 0 < N →
      QuadraticRowBound ((oddSquarefreeRange (2 * M)).filter (M ≤ ·)) N
        (C * ((M : ℝ) * N) ^ ε * ((M : ℝ) + (N : ℝ) ^ quadraticImprovedExponent ξ)) := by
  let δ := min (ε / 2) 1
  let a := ε / 8
  have hδ : 0 < δ := lt_min (by positivity) (by norm_num)
  have hδ₁ : δ ≤ 1 := min_le_right _ _
  have ha : 0 < a := by dsimp [a]; positivity
  have hexp : 4 * a + δ ≤ ε := by
    have hd := min_le_left (ε / 2) (1 : ℝ)
    dsimp [a, δ]
    linarith
  obtain ⟨C₀, hC₀, hdilate⟩ := quadratic_dyadic_dilation δ hδ
  obtain ⟨B, hB, hwide⟩ := quadratic_wide_rows_growth h hξ hξ' a ha
  let D := C₀ + 1
  let F := 3 * D * (4 * D) ^ a
  have hD : 1 ≤ D := by dsimp [D]; linarith
  have hF : 0 < F := by dsimp [F]; positivity
  refine ⟨4 * B * F, by positivity, ?_⟩
  intro M N hM hN
  let Q := quadraticDilationCutoff C₀ δ (quadraticImprovedExponent ξ) M N
  let L := Q * M
  have hM₁ : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hN₁ : (1 : ℝ) ≤ N := by exact_mod_cast hN
  obtain ⟨hQ, hL, hLu⟩ := quadratic_dilation_cutoff_bounds (by linarith : 1 ≤ C₀) hδ.le hM hN
    (p := quadraticImprovedExponent ξ)
  have hLp : (0 : ℝ) < L := lt_of_lt_of_le (by positivity) hL
  have hLn : 0 < L := by exact_mod_cast hLp
  have hcost := quadratic_dilation_power_cost hξ hδ.le hδ₁ ha.le hD hM₁ hN₁ hL hLu
  have hX : 1 ≤ (M : ℝ) * N := one_le_mul_of_one_le_of_one_le hM₁ hN₁
  have hp : ((M : ℝ) * N) ^ (4 * a + δ) ≤ ((M : ℝ) * N) ^ ε :=
    Real.rpow_le_rpow_of_exponent_le hX hexp
  let U := B * (((L : ℝ) * N) ^ a) *
    ((L : ℝ) + (L : ℝ) ^ (1 - ξ) * (N : ℝ) ^ (2 * ξ - 1))
  have hU : 0 ≤ U := by dsimp [U]; positivity
  have hb := hdilate M N Q hM hN hQ U hU (hwide L N hLn hN)
  apply hb.mono_constant
  have hscale : 0 ≤ (M : ℝ) + (N : ℝ) ^ quadraticImprovedExponent ξ := by positivity
  calc
    4 * U = (4 * B) * ((((L : ℝ) * N) ^ a) *
        ((L : ℝ) + (L : ℝ) ^ (1 - ξ) * (N : ℝ) ^ (2 * ξ - 1))) := by dsimp [U]; ring
    _ ≤ (4 * B) * (F * ((M : ℝ) * N) ^ (4 * a + δ) *
        ((M : ℝ) + (N : ℝ) ^ quadraticImprovedExponent ξ)) :=
      mul_le_mul_of_nonneg_left hcost (by positivity)
    _ ≤ (4 * B) * (F * ((M : ℝ) * N) ^ ε *
        ((M : ℝ) + (N : ℝ) ^ quadraticImprovedExponent ξ)) := by gcongr
    _ = _ := by ring

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Quadratic/QuadraticSieveProof.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

theorem quadratic_sieve_growth_improve {ξ : ℝ} (h : QuadraticSieveGrowth ξ)
    (hξ : 1 ≤ ξ) (hξ' : ξ ≤ 2) : QuadraticSieveGrowth (quadraticImprovedExponent ξ) :=
  quadratic_growth_of_dyadic _ (quadratic_dyadic_improvement h hξ hξ')

noncomputable def quadraticSieveExponent (r : ℕ) : ℝ := 1 + 1 / ((r : ℝ) + 1)

theorem quadraticSieveExponent_bounds (r : ℕ) :
    1 ≤ quadraticSieveExponent r ∧ quadraticSieveExponent r ≤ 2 := by
  have hr : (1 : ℝ) ≤ (r : ℝ) + 1 := by have := Nat.cast_nonneg (α := ℝ) r; linarith
  have hdiv : 1 / ((r : ℝ) + 1) ≤ 1 := (div_le_one (by positivity)).mpr hr
  unfold quadraticSieveExponent
  constructor <;> linarith [one_div_pos.mpr (by positivity : (0 : ℝ) < (r : ℝ) + 1)]

theorem quadraticSieveExponent_step (r : ℕ) :
    quadraticImprovedExponent (quadraticSieveExponent r) = quadraticSieveExponent (r + 1) := by
  have h₁ : (r : ℝ) + 1 ≠ 0 := by positivity
  have h₂ : (r : ℝ) + 2 ≠ 0 := by positivity
  unfold quadraticImprovedExponent quadraticSieveExponent
  push_cast
  field_simp
  ring

theorem quadratic_sieve_growth_sequence (r : ℕ) : QuadraticSieveGrowth (quadraticSieveExponent r) := by
  induction r with
  | zero =>
    convert quadratic_sieve_growth_two using 1
    norm_num [quadraticSieveExponent]
  | succ r ih =>
    rw [← quadraticSieveExponent_step]
    exact quadratic_sieve_growth_improve ih (quadraticSieveExponent_bounds r).1 (quadraticSieveExponent_bounds r).2


theorem publishedQuadraticLargeSieve : PublishedQuadraticLargeSieve := by
  intro ε hε
  obtain ⟨r, hr⟩ := exists_nat_gt (2 / ε)
  have hrp : (0 : ℝ) < (r : ℝ) + 1 := by positivity
  have hsmall : 1 / ((r : ℝ) + 1) ≤ ε / 2 := by
    apply (div_le_iff₀ hrp).mpr
    have hh := (div_lt_iff₀ hε).mp hr
    nlinarith
  obtain ⟨C, hC, hc⟩ := quadratic_sieve_growth_sequence r (ε / 2) (by positivity)
  refine ⟨C, hC, ?_⟩
  intro M N hM hN v
  have hMR : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hNR : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hXp : 0 < (M : ℝ) * N := by positivity
  have hX : 1 ≤ (M : ℝ) * N := one_le_mul_of_one_le_of_one_le hMR hNR
  have hNpow : (N : ℝ) ^ (1 / ((r : ℝ) + 1)) ≤ ((M : ℝ) * N) ^ (ε / 2) := by
    apply (Real.rpow_le_rpow_of_exponent_le hNR hsmall).trans
    exact Real.rpow_le_rpow (Nat.cast_nonneg N)
      (le_mul_of_one_le_left (Nat.cast_nonneg N) hMR) (by positivity)
  have hS : (M : ℝ) + (N : ℝ) ^ quadraticSieveExponent r ≤
      (((M : ℝ) * N) ^ (ε / 2)) * ((M : ℝ) + N) := by
    rw [quadraticSieveExponent, Real.rpow_add (by positivity : (0 : ℝ) < N), Real.rpow_one]
    have hm := mul_le_mul_of_nonneg_right (Real.one_le_rpow hX (by positivity : (0 : ℝ) ≤ ε / 2))
      (Nat.cast_nonneg M)
    have hn := mul_le_mul_of_nonneg_left hNpow (Nat.cast_nonneg N)
    nlinarith only [hm, hn]
  have hp : ((M : ℝ) * N) ^ ε =
      ((M : ℝ) * N) ^ (ε / 2) * ((M : ℝ) * N) ^ (ε / 2) := by
    rw [← Real.rpow_add hXp]
    congr 1
    ring
  apply (hc M N hM hN v).trans
  calc
    _ ≤ C * ((M : ℝ) * N) ^ (ε / 2) *
        ((((M : ℝ) * N) ^ (ε / 2)) * ((M : ℝ) + N)) * quadraticSieveEnergy N v := by
      apply mul_le_mul_of_nonneg_right _ (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      exact mul_le_mul_of_nonneg_left hS (by positivity)
    _ = _ := by rw [hp]; ring

end Ostmann

end OAI

end
