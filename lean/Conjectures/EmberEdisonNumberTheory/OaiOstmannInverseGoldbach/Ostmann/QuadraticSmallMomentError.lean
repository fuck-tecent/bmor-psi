import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.QuadraticEulerCover
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.QuadraticSquarefreePart
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.SignedSquarefreeRange
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.QuadraticSieveWeight
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.QuadraticGcdExpansion
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.QuadraticCorrectionCutoffGeometry
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.QuadraticPrimitivePoisson
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.QuadraticKernelCount
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.QuadraticLogFourierEnvelope
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.SelectedFinalPairDecay
import Mathlib.Algebra.Order.Chebyshev

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Quadratic/QuadraticMainSupport.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped Classical BigOperators

 theorem quadraticMainAlpha_witness {D K w : ℕ} (h : quadraticMainAlpha D K w ≠ 0) :
    ∃ e ∈ D.divisors, ∃ b ∈ oddSquarefreeRange K, e * b = w := by
  by_contra hn
  apply h
  apply Finset.sum_eq_zero
  intro e he
  apply Finset.sum_eq_zero
  intro b hb
  exact ite_eq_right (fun heq => hn ⟨e, he, b, hb, heq⟩)

 theorem quadraticMainBeta_witness {D K w : ℕ} (h : quadraticMainBeta D K w ≠ 0) :
    ∃ u ∈ D.divisors, ∃ v ∈ oddSquarefreeRange K, D.Coprime v ∧ u ^ 2 * v = w := by
  by_contra hn
  apply h
  apply Finset.sum_eq_zero
  intro u hu
  apply Finset.sum_eq_zero
  intro v hv
  obtain ⟨hv, hcop⟩ := Finset.mem_filter.mp hv
  exact ite_eq_right (fun heq => hn ⟨u, hu, v, hv, hcop, heq⟩)

 theorem quadraticMainAlpha_support {D K w : ℕ} (hD : Squarefree D) (hDo : Odd D)
    (h : quadraticMainAlpha D K w ≠ 0) :
    Odd w ∧ w ≤ K * D ∧ quadraticSquarePart w ∣ D := by
  obtain ⟨e, he, b, hb, rfl⟩ := quadraticMainAlpha_witness h
  have hed := Nat.dvd_of_mem_divisors he
  have hes := hD.squarefree_of_dvd hed
  have heo := hDo.of_dvd_nat hed
  obtain ⟨hbr, hbo, hbs⟩ := Finset.mem_filter.mp hb
  refine ⟨heo.mul hbo, ?_, ?_⟩
  · calc
      e * b ≤ D * K := Nat.mul_le_mul (Nat.le_of_dvd (Nat.pos_of_ne_zero hD.ne_zero) hed)
        (Finset.mem_Icc.mp hbr).2
      _ = K * D := Nat.mul_comm _ _
  · rw [(quadraticSquarefreePart_pair hes hbs).1]
    exact (Nat.gcd_dvd_left e b).trans hed

 theorem quadraticMainBeta_support {D K w : ℕ} (hD : Squarefree D) (hDo : Odd D)
    (h : quadraticMainBeta D K w ≠ 0) :
    Odd w ∧ w ≤ K * D ^ 2 ∧ quadraticSquarePart w ∣ D := by
  obtain ⟨u, hu, v, hv, _, rfl⟩ := quadraticMainBeta_witness h
  have hud := Nat.dvd_of_mem_divisors hu
  have huo := hDo.of_dvd_nat hud
  obtain ⟨hvr, hvo, hvs⟩ := Finset.mem_filter.mp hv
  refine ⟨huo.pow.mul hvo, ?_, ?_⟩
  · calc
      u ^ 2 * v ≤ D ^ 2 * K := Nat.mul_le_mul
        (Nat.pow_le_pow_left (Nat.le_of_dvd (Nat.pos_of_ne_zero hD.ne_zero) hud) _)
        (Finset.mem_Icc.mp hvr).2
      _ = K * D ^ 2 := Nat.mul_comm _ _
  · rw [(quadraticSquarefreePart_of_mul_square (Nat.pos_of_mem_divisors hu).ne' hvs).1]
    exact hud


theorem quadraticMainGamma_support {D K w : ℕ} (hD : Squarefree D) (hDo : Odd D)
    (h : quadraticMainGamma D K w ≠ 0) :
    K < w ∧ w ≤ K * D ^ 2 ∧ Odd w ∧ quadraticSquarePart w ∣ D := by
  have hlarge : K < w := by
    by_contra hn
    exact h (quadratic_main_gamma_zero hD hDo (by omega))
  refine ⟨hlarge, ?_⟩
  by_cases ha : quadraticMainAlpha D K w = 0
  · have hb : quadraticMainBeta D K w ≠ 0 := by
      intro hb
      exact h (by simp [quadraticMainGamma, ha, hb])
    obtain ⟨ho, hbound, hdvd⟩ := quadraticMainBeta_support hD hDo hb
    exact ⟨hbound, ho, hdvd⟩
  · obtain ⟨ho, hbound, hdvd⟩ := quadraticMainAlpha_support hD hDo ha
    have hDpos := Nat.pos_of_ne_zero hD.ne_zero
    have hDs : D ≤ D ^ 2 := by nlinarith
    exact ⟨hbound.trans (Nat.mul_le_mul_left K hDs), ho, hdvd⟩

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Quadratic/QuadraticSmallKernels.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped Classical BigOperators

 theorem quadraticSquarePart_le {m : ℕ} (hm : 0 < m) : quadraticSquarePart m ≤ m := by
  have ha := quadraticSquarePart_pos hm
  have hb := quadraticSquarefreePart_pos m
  have he := quadraticSquarePart_factor m
  nlinarith [Nat.mul_le_mul_left (quadraticSquarePart m ^ 2) hb]

 theorem quadraticSquarefreePart_dvd (m : ℕ) : quadraticSquarefreePart m ∣ m :=
  ⟨quadraticSquarePart m ^ 2, by rw [mul_comm, quadraticSquarePart_factor]⟩

 theorem quadraticSquarePart_dvd (m : ℕ) : quadraticSquarePart m ∣ m :=
  ⟨quadraticSquarePart m * quadraticSquarefreePart m,
    by rw [← mul_assoc, ← pow_two, quadraticSquarePart_factor]⟩

noncomputable def quadraticSmallKernelRange (M K : ℕ) : Finset ℕ :=
  (Finset.Icc 1 M).filter fun m => Odd m ∧ quadraticSquarefreePart m ≤ K

def quadraticSmallKernelPairs (M K : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.Icc 1 M).product (oddSquarefreeRange K)).filter
    fun z => Odd z.1 ∧ z.1 ^ 2 * z.2 ≤ M

 theorem sum_quadraticSmallKernelRange {R : Type*} [AddCommMonoid R]
    (M K : ℕ) (f : ℕ → R) :
    (∑ m ∈ quadraticSmallKernelRange M K, f m) =
      ∑ z ∈ quadraticSmallKernelPairs M K, f (z.1 ^ 2 * z.2) := by
  symm
  apply Finset.sum_bij (fun z _ => z.1 ^ 2 * z.2)
  · intro z hz
    obtain ⟨hz, ho, hb⟩ := Finset.mem_filter.mp hz
    obtain ⟨ha, hk⟩ := Finset.mem_product.mp hz
    obtain ⟨hkr, hko, hks⟩ := Finset.mem_filter.mp hk
    have ha0 : z.1 ≠ 0 := by have := (Finset.mem_Icc.mp ha).1; omega
    have hf := (quadraticSquarefreePart_of_mul_square ha0 hks).2
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_Icc.mpr ⟨?_, hb⟩, ?_, ?_⟩
    · exact Nat.mul_pos (pow_pos (Nat.pos_of_ne_zero ha0) _) (Finset.mem_Icc.mp hkr).1
    · exact ho.pow.mul hko
    · rw [hf]
      exact (Finset.mem_Icc.mp hkr).2
  · intro z hz w hw he
    obtain ⟨hz, _, _⟩ := Finset.mem_filter.mp hz
    obtain ⟨hw, _, _⟩ := Finset.mem_filter.mp hw
    obtain ⟨hza, hzb⟩ := Finset.mem_product.mp hz
    obtain ⟨hwa, hwb⟩ := Finset.mem_product.mp hw
    have ha : z.1 ≠ 0 := by have := (Finset.mem_Icc.mp hza).1; omega
    have hc : w.1 ≠ 0 := by have := (Finset.mem_Icc.mp hwa).1; omega
    have hh := quadratic_squarefree_factor_unique ha hc
      (Finset.mem_filter.mp hzb).2.2 (Finset.mem_filter.mp hwb).2.2 he
    exact Prod.ext hh.1 hh.2
  · intro m hm
    obtain ⟨hr, ho, hk⟩ := Finset.mem_filter.mp hm
    have hm0 : 0 < m := (Finset.mem_Icc.mp hr).1
    refine ⟨(quadraticSquarePart m, quadraticSquarefreePart m), ?_, quadraticSquarePart_factor m⟩
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_product.mpr ⟨?_, ?_⟩, ?_, ?_⟩
    · exact Finset.mem_Icc.mpr ⟨quadraticSquarePart_pos hm0,
        (quadraticSquarePart_le hm0).trans (Finset.mem_Icc.mp hr).2⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
        ⟨quadraticSquarefreePart_pos m, hk⟩,
        ho.of_dvd_nat (quadraticSquarefreePart_dvd m), quadraticSquarefreePart_squarefree m⟩
    · exact ho.of_dvd_nat (quadraticSquarePart_dvd m)
    · rw [quadraticSquarePart_factor]
      exact (Finset.mem_Icc.mp hr).2
  · intro _ _
    rfl

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Quadratic/QuadraticSmoothedEnergy.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped Classical BigOperators

noncomputable def quadraticOddRange (R : ℕ) : Finset ℕ :=
  (Finset.Icc 1 R).filter Odd

noncomputable def quadraticRoughKernelRange (R K : ℕ) : Finset ℕ :=
  (quadraticOddRange R).filter (fun m => K < quadraticSquarefreePart m)

noncomputable def quadraticSmoothEnergy (M N : ℕ) (b : ℕ → ℂ) : ℝ :=
  ∑ m ∈ quadraticOddRange (3 * M),
    quadraticSieveBump ((m : ℝ) / M) * ‖quadraticTransposeSum N b m‖ ^ 2

noncomputable def quadraticRoughEnergy (M N K : ℕ) (b : ℕ → ℂ) : ℝ :=
  ∑ m ∈ quadraticRoughKernelRange (3 * M) K,
    quadraticSieveBump ((m : ℝ) / M) * ‖quadraticTransposeSum N b m‖ ^ 2

noncomputable def quadraticSmallEnergy (M N K : ℕ) (b : ℕ → ℂ) : ℝ :=
  ∑ m ∈ quadraticSmallKernelRange (3 * M) K,
    quadraticSieveBump ((m : ℝ) / M) * ‖quadraticTransposeSum N b m‖ ^ 2

theorem quadratic_smooth_energy_split (M N K : ℕ) (b : ℕ → ℂ) :
    quadraticSmoothEnergy M N b =
      quadraticRoughEnergy M N K b + quadraticSmallEnergy M N K b := by
  have hs : (quadraticOddRange (3 * M)).filter
      (fun m => ¬ K < quadraticSquarefreePart m) = quadraticSmallKernelRange (3 * M) K := by
    ext m
    simp only [quadraticOddRange, quadraticSmallKernelRange, Finset.mem_filter, not_lt]
    tauto
  unfold quadraticSmoothEnergy quadraticRoughEnergy quadraticSmallEnergy quadraticRoughKernelRange
  rw [← hs]
  exact (Finset.sum_filter_add_sum_filter_not _ _ _).symm

theorem quadratic_rough_energy_nonneg (M N K : ℕ) (b : ℕ → ℂ) :
    0 ≤ quadraticRoughEnergy M N K b := by
  exact Finset.sum_nonneg (fun m _ => mul_nonneg (quadraticSieveBump_nonneg _) (sq_nonneg _))

theorem quadratic_rough_dyadic_domination {M N K : ℕ} (hM : 0 < M) (hK : K < M)
    (b : ℕ → ℂ) :
    (∑ m ∈ (oddSquarefreeRange (2 * M)).filter (M ≤ ·),
      ‖quadraticTransposeSum N b m‖ ^ 2) ≤ quadraticRoughEnergy M N K b := by
  have hMR : (0 : ℝ) < M := by exact_mod_cast hM
  have hw (m : ℕ) (hm : m ∈ (oddSquarefreeRange (2 * M)).filter (M ≤ ·)) :
      quadraticSieveBump ((m : ℝ) / M) = 1 := by
    obtain ⟨hm, hlo⟩ := Finset.mem_filter.mp hm
    have hhi := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).2
    have hh := quadraticSieveWeight_eq_one (x := (m : ℝ) / M)
      (show (m : ℝ) / M ∈ Set.Icc 1 2 from ⟨
        (le_div_iff₀ hMR).mpr (by simpa only [one_mul] using (show (M : ℝ) ≤ m by exact_mod_cast hlo)),
        (div_le_iff₀ hMR).mpr (by exact_mod_cast hhi)⟩)
    rw [quadraticSieveWeight_apply] at hh
    exact_mod_cast hh
  calc
    _ = ∑ m ∈ (oddSquarefreeRange (2 * M)).filter (M ≤ ·),
        quadraticSieveBump ((m : ℝ) / M) * ‖quadraticTransposeSum N b m‖ ^ 2 := by
      apply Finset.sum_congr rfl
      intro m hm
      rw [hw m hm, one_mul]
    _ ≤ quadraticRoughEnergy M N K b := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro m hm
        obtain ⟨hm, hlo⟩ := Finset.mem_filter.mp hm
        obtain ⟨hi, ho, hsf⟩ := Finset.mem_filter.mp hm
        apply Finset.mem_filter.mpr
        refine ⟨Finset.mem_filter.mpr ⟨?_, ho⟩, ?_⟩
        · apply Finset.mem_Icc.mpr
          obtain ⟨hl, hh⟩ := Finset.mem_Icc.mp hi
          omega
        · rw [(quadraticSquarefreePart_of_squarefree hsf).2]
          omega
      · intro m _ _
        exact mul_nonneg (quadraticSieveBump_nonneg _) (sq_nonneg _)

theorem quadratic_smooth_energy_gcd (M N : ℕ) (b : ℕ → ℂ) :
    (quadraticSmoothEnergy M N b : ℂ) =
      ∑ d ∈ Finset.Icc 1 N, ∑ m ∈ quadraticOddRange (3 * M),
        quadraticSieveWeight ((m : ℝ) / M) *
          (if (m : ℤ).gcd d = 1 then (1 : ℂ) else 0) *
          quadraticGcdKernelSum N d b m := by
  unfold quadraticSmoothEnergy
  push_cast
  simp_rw [quadraticTranspose_norm_sq_gcd, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [quadraticSieveWeight_apply, mul_assoc]

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Quadratic/QuadraticSmoothedSquareSum.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped Classical BigOperators

theorem quadratic_pnat_sum_eq_finite (R : ℕ) (f : ℕ → ℂ) (hzero : f 0 = 0)
    (htail : ∀ n, R < n → f n = 0) :
    (∑' n : ℕ+, f n) = ∑ n ∈ Finset.Icc 1 R, f n := by
  rw [tsum_pnat_eq_tsum_of_eq_zero hzero]
  apply tsum_eq_sum
  intro n hn
  by_cases hz : n = 0
  · simpa only [hz] using hzero
  · apply htail
    simp only [Finset.mem_Icc, not_and_or, not_le] at hn
    omega

theorem quadratic_sieve_weight_square_zero {M b n : ℕ}
    (hM : 0 < M) (hb : 0 < b) (hn : 3 * M < n) :
    quadraticSieveWeight ((n : ℝ) ^ 2 * b / M) = 0 := by
  apply quadraticSieveWeight_eq_zero (Or.inr ?_)
  have hMR : (0 : ℝ) < M := by exact_mod_cast hM
  have hbR : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have hnR : (3 : ℝ) * M < n := by exact_mod_cast hn
  have hn₁ : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hn₂ : (n : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
  have hprod : (n : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 * b := by nlinarith [sq_nonneg (n : ℝ)]
  apply (le_div_iff₀ hMR).mpr
  nlinarith

theorem quadratic_small_square_sum_finite {M b : ℕ} (hM : 0 < M) (hb : 0 < b)
    (q : ℕ) :
    (∑' n : ℕ+, (1 : DirichletCharacter ℂ q) (n : ZMod q) *
      quadraticSieveWeight ((n : ℝ) ^ 2 * b / M)) =
    ∑ n ∈ Finset.Icc 1 (3 * M), (1 : DirichletCharacter ℂ q) (n : ZMod q) *
      quadraticSieveWeight ((n : ℝ) ^ 2 * b / M) := by
  apply quadratic_pnat_sum_eq_finite (3 * M)
    (fun n : ℕ => (1 : DirichletCharacter ℂ q) (n : ZMod q) *
      quadraticSieveWeight ((n : ℝ) ^ 2 * b / M))
  · simp only [Nat.cast_zero, zero_pow (by decide : 2 ≠ 0), zero_mul, zero_div,
      quadraticSieveWeight_zero, mul_zero]
  · intro n hn
    rw [quadratic_sieve_weight_square_zero hM hb hn, mul_zero]

theorem quadratic_small_kernel_sum_rectangular (R K : ℕ) (f : ℕ → ℂ)
    (htail : ∀ n, R < n → f n = 0) :
    (∑ m ∈ quadraticSmallKernelRange R K, f m) =
      ∑ b ∈ oddSquarefreeRange K, ∑ c ∈ Finset.Icc 1 R,
        if Odd c then f (c ^ 2 * b) else 0 := by
  rw [sum_quadraticSmallKernelRange]
  unfold quadraticSmallKernelPairs
  rw [Finset.sum_filter, Finset.product_eq_sprod, Finset.sum_product, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro c _
  by_cases hc : Odd c
  · by_cases hb : c ^ 2 * b ≤ R
    · simp only [hc, hb, and_self, ite_true]
    · simp only [hc, hb, and_false, ite_false, ite_true,
        htail (c ^ 2 * b) (lt_of_not_ge hb)]
  · simp only [hc, false_and, ite_false]

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Quadratic/QuadraticSmallKernelCharacter.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped Classical BigOperators ComplexConjugate

 theorem jacobi_square_mul (a : ℕ) (b : ℤ) {q : ℕ} (hq : q ≠ 0) :
    jacobiSym ((a : ℤ) ^ 2 * b) q =
      if a.Coprime q then jacobiSym b q else 0 := by
  rw [jacobiSym.mul_left, jacobiSym.pow_left]
  split_ifs with h
  · rw [jacobiSym.sq_one (by exact h), one_mul]
  · rw [(jacobiSym.eq_zero_iff).mpr ⟨hq, by exact h⟩,
      zero_pow (by decide : 2 ≠ 0), zero_mul]

 theorem jacobi_pair_square_mul (a b : ℕ) {n₁ n₂ : ℕ}
    (h₁ : Squarefree n₁) (h₂ : Squarefree n₂) :
    (jacobiSym (a ^ 2 * b : ℕ) n₁ : ℂ) * (jacobiSym (a ^ 2 * b : ℕ) n₂ : ℂ) =
      (if a.Coprime (n₁ * n₂) then (1 : ℂ) else 0) *
      (if b.Coprime (n₁.gcd n₂) then (1 : ℂ) else 0) *
      (jacobiSym b (quadraticPairKernel n₁ n₂) : ℂ) := by
  have ht : n₁ * n₂ ≠ 0 := mul_ne_zero h₁.ne_zero h₂.ne_zero
  rw [← Int.cast_mul, ← jacobiSym.mul_right' _ h₁.ne_zero h₂.ne_zero]
  push_cast
  rw [jacobi_square_mul _ _ ht]
  have hb := jacobi_pair_kernel h₁ h₂ (b : ℤ)
  rw [← jacobiSym.mul_right' _ h₁.ne_zero h₂.ne_zero] at hb
  have hb' : jacobiSym (b : ℤ) (n₁ * n₂) =
      if b.Coprime (n₁.gcd n₂) then jacobiSym (b : ℤ) (quadraticPairKernel n₁ n₂) else 0 := hb
  rw [hb']
  split_ifs <;> simp

 theorem quadratic_small_kernel_pair_sum (M K : ℕ) (w : ℕ → ℂ)
    {n₁ n₂ : ℕ} (h₁ : Squarefree n₁) (h₂ : Squarefree n₂) :
    (∑ m ∈ quadraticSmallKernelRange M K,
      w m * (jacobiSym m n₁ : ℂ) * (jacobiSym m n₂ : ℂ)) =
      ∑ z ∈ quadraticSmallKernelPairs M K,
        w (z.1 ^ 2 * z.2) *
        (if z.1.Coprime (n₁ * n₂) then (1 : ℂ) else 0) *
        (if z.2.Coprime (n₁.gcd n₂) then (1 : ℂ) else 0) *
        (jacobiSym z.2 (quadraticPairKernel n₁ n₂) : ℂ) := by
  rw [sum_quadraticSmallKernelRange]
  apply Finset.sum_congr rfl
  intro z _
  rw [mul_assoc (w _) (jacobiSym _ n₁ : ℂ), jacobi_pair_square_mul _ _ h₁ h₂]
  ring

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Quadratic/QuadraticFrequencyTwist.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped Classical BigOperators ComplexConjugate SchwartzMap

noncomputable def quadraticFrequencyTwist (a : ℤ) (c : ℕ) (v : ℕ → ℂ) (n : ℕ) : ℂ :=
  if c.Coprime n then (jacobiSym a n : ℂ) * v n else 0

 theorem quadratic_frequency_character (a : ℤ) (c : ℕ) (m : ℤ) {n : ℕ} (hn : n ≠ 0) :
    (jacobiSym (a * (c : ℤ) ^ 2 * m) n : ℂ) =
      (if c.Coprime n then (jacobiSym a n : ℂ) else 0) * (jacobiSym m n : ℂ) := by
  rw [show a * (c : ℤ) ^ 2 * m = (c : ℤ) ^ 2 * (a * m) by ring,
    jacobi_square_mul c (a * m) hn]
  by_cases hc : c.Coprime n
  · rw [ite_eq_left hc, ite_eq_left hc, jacobiSym.mul_left, Int.cast_mul]
  · rw [ite_eq_right hc, ite_eq_right hc, Int.cast_zero, zero_mul]

 theorem quadratic_frequency_coeff (a : ℤ) (c : ℕ) (m : ℤ)
    (v : ℕ → ℂ) {n : ℕ} (hn : n ≠ 0) :
    v n * (jacobiSym (a * (c : ℤ) ^ 2 * m) n : ℂ) =
      quadraticFrequencyTwist a c v n * (jacobiSym m n : ℂ) := by
  rw [quadratic_frequency_character a c m hn]
  unfold quadraticFrequencyTwist
  split_ifs <;> ring

 theorem quadratic_frequency_conj_coeff (a : ℤ) (c : ℕ) (m : ℤ)
    (v : ℕ → ℂ) {n : ℕ} (hn : n ≠ 0) :
    conj (v n) * (jacobiSym (a * (c : ℤ) ^ 2 * m) n : ℂ) =
      conj (quadraticFrequencyTwist a c v n) * (jacobiSym m n : ℂ) := by
  simpa only [map_mul, map_intCast] using
    congrArg conj (quadratic_frequency_coeff a c m v hn)

 theorem quadraticFrequencyTwist_norm (a : ℤ) (c : ℕ) (v : ℕ → ℂ) (n : ℕ) :
    ‖quadraticFrequencyTwist a c v n‖ ≤ ‖v n‖ := by
  unfold quadraticFrequencyTwist
  split_ifs
  · rw [norm_mul]
    exact (mul_le_mul_of_nonneg_right (norm_jacobi_complex_le a n) (norm_nonneg _)).trans_eq
      (one_mul _)
  · simp

 theorem quadraticFrequencyTwist_moment (a : ℤ) (c N : ℕ) (v : ℕ → ℂ) :
    quadraticDivisorMoment N (quadraticFrequencyTwist a c v) ≤ quadraticDivisorMoment N v := by
  apply Finset.sum_le_sum
  intro n _
  gcongr
  exact quadraticFrequencyTwist_norm a c v n

 theorem quadraticFrequencyTwist_zero (a : ℤ) (c : ℕ) (v : ℕ → ℂ) {n : ℕ}
    (hn : v n = 0) : quadraticFrequencyTwist a c v n = 0 := by
  simp [quadraticFrequencyTwist, hn]

 theorem quadratic_smooth_gauss_frequency_twist (ρ : 𝓢(ℝ, ℂ)) (X : ℝ)
    (N d : ℕ) (v w : ℕ → ℂ) (a : ℤ) (c : ℕ) (m : ℤ) :
    quadraticSmoothGaussDivisor ρ X N d v w (a * (c : ℤ) ^ 2 * m) =
      quadraticSmoothGaussDivisor ρ X N d
        (quadraticFrequencyTwist a c v) (quadraticFrequencyTwist a c w) m := by
  unfold quadraticSmoothGaussDivisor
  apply Finset.sum_congr rfl
  intro s hs
  apply Finset.sum_congr rfl
  intro t ht
  have hs0 := (Finset.mem_filter.mp hs).2.2.ne_zero
  have ht0 := (Finset.mem_filter.mp ht).2.2.ne_zero
  have h₁ := quadratic_frequency_coeff a c m v hs0
  have h₂ := quadratic_frequency_conj_coeff a c m w ht0
  calc
    _ = (if s.Coprime t ∧ d ∣ s * t then (1 : ℂ) else 0) *
        (v s * (jacobiSym (a * (c : ℤ) ^ 2 * m) s : ℂ)) *
        (conj (w t) * (jacobiSym (a * (c : ℤ) ^ 2 * m) t : ℂ)) *
        quadraticGaussMultiplier (s * t) * ρ (X / ((s : ℝ) * t)) := by ring
    _ = _ := by rw [h₁, h₂]; ring

 theorem quadratic_smooth_frequency_twist (ρ : 𝓢(ℝ, ℂ)) (X : ℝ)
    (N d : ℕ) (v w : ℕ → ℂ) (a : ℤ) (c : ℕ) (m : ℤ) :
    quadraticSmoothDivisor ρ X N d v w (a * (c : ℤ) ^ 2 * m) =
      quadraticSmoothDivisor ρ X N d
        (quadraticFrequencyTwist a c v) (quadraticFrequencyTwist a c w) m := by
  unfold quadraticSmoothDivisor
  apply Finset.sum_congr rfl
  intro s hs
  apply Finset.sum_congr rfl
  intro t ht
  have hs0 := (Finset.mem_filter.mp hs).2.2.ne_zero
  have ht0 := (Finset.mem_filter.mp ht).2.2.ne_zero
  have h₁ := quadratic_frequency_coeff a c m v hs0
  have h₂ := quadratic_frequency_conj_coeff a c m w ht0
  calc
    _ = (if s.Coprime t ∧ d ∣ s * t then (1 : ℂ) else 0) *
        (v s * (jacobiSym (a * (c : ℤ) ^ 2 * m) s : ℂ)) *
        (conj (w t) * (jacobiSym (a * (c : ℤ) ^ 2 * m) t : ℂ)) *
        ρ (X / ((s : ℝ) * t)) := by ring
    _ = _ := by rw [h₁, h₂]; ring

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Quadratic/QuadraticSqrtCoefficients.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped Classical BigOperators

noncomputable def quadraticSqrtNormalize (v : ℕ → ℂ) (n : ℕ) : ℂ :=
  v n / (Real.sqrt (n : ℝ) : ℂ)

 theorem quadraticSqrtNormalize_norm_sq (v : ℕ → ℂ) (n : ℕ) :
    ‖quadraticSqrtNormalize v n‖ ^ 2 = ‖v n‖ ^ 2 / (n : ℝ) := by
  rw [quadraticSqrtNormalize, norm_div, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _), div_pow, Real.sq_sqrt (Nat.cast_nonneg n)]

 theorem quadraticSqrtNormalize_zero (v : ℕ → ℂ) {n : ℕ} (hn : v n = 0) :
    quadraticSqrtNormalize v n = 0 := by simp [quadraticSqrtNormalize, hn]

 theorem quadraticSqrtNormalize_energy (N R : ℕ) (hN : 0 < N) (v : ℕ → ℂ)
    (hv : ∀ n < N, v n = 0) :
    quadraticSieveEnergy R (quadraticSqrtNormalize v) ≤ quadraticSieveEnergy R v / N := by
  unfold quadraticSieveEnergy
  rw [Finset.sum_div]
  apply Finset.sum_le_sum
  intro n _
  rw [quadraticSqrtNormalize_norm_sq]
  by_cases hn : n < N
  · simp [hv n hn]
  · apply div_le_div_of_nonneg_left (sq_nonneg _) (by exact_mod_cast hN)
    exact_mod_cast (Nat.le_of_not_gt hn)

 theorem quadraticSqrtNormalize_moment (N R : ℕ) (hN : 0 < N) (v : ℕ → ℂ)
    (hv : ∀ n < N, v n = 0) :
    quadraticDivisorMoment R (quadraticSqrtNormalize v) ≤ quadraticDivisorMoment R v / N := by
  unfold quadraticDivisorMoment
  rw [Finset.sum_div]
  apply Finset.sum_le_sum
  intro n _
  rw [quadraticSqrtNormalize_norm_sq, ← mul_div_assoc]
  by_cases hn : n < N
  · simp [hv n hn]
  · apply div_le_div_of_nonneg_left (by positivity) (by exact_mod_cast hN)
    exact_mod_cast (Nat.le_of_not_gt hn)

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Quadratic/QuadraticCorrectionWeights.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped Classical BigOperators SchwartzMap

theorem quadratic_moebius_root_weight {D B d b : ℕ}
    (hD : 0 < D) (hB : 0 < B) (hd : D ≤ d) (hb : B ≤ b) :
    ‖((ArithmeticFunction.moebius d : ℂ) / d) / (Real.sqrt b : ℂ)‖ ≤
      1 / ((D : ℝ) * Real.sqrt B) := by
  have hμ : ‖(ArithmeticFunction.moebius d : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_intCast]
    exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := d))
  have hDr : 0 < (D : ℝ) := by exact_mod_cast hD
  have hBr : 0 < (B : ℝ) := by exact_mod_cast hB
  have hdr : (D : ℝ) ≤ d := by exact_mod_cast hd
  have hbr : (B : ℝ) ≤ b := by exact_mod_cast hb
  rw [norm_div, norm_div, Complex.norm_natCast, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
  calc
    _ ≤ (1 / (D : ℝ)) / Real.sqrt B := by
      have hfirst : ‖(ArithmeticFunction.moebius d : ℂ)‖ / (d : ℝ) ≤ 1 / (D : ℝ) :=
        div_le_div₀ (by norm_num : (0 : ℝ) ≤ 1) hμ hDr hdr
      exact div_le_div₀ (div_nonneg (by norm_num) hDr.le)
        hfirst (Real.sqrt_pos.2 hBr) (Real.sqrt_le_sqrt hbr)
    _ = _ := by ring

theorem quadratic_correction_band_weight (F : ℕ → ℕ → ℂ) {D B : ℕ}
    (hD : 0 < D) (hB : 0 < B) (U V : ℝ) :
    ‖∑ d ∈ (Finset.Ioc D (2 * D)).filter (fun d : ℕ => U < (d : ℝ) ∧ (d : ℝ) ≤ V),
      ∑ b ∈ (oddSquarefreeRange (2 * B)).filter (fun b => B ≤ b),
        (((ArithmeticFunction.moebius d : ℂ) / d) / (Real.sqrt b : ℂ)) * F d b‖ ≤
      (1 / ((D : ℝ) * Real.sqrt B)) *
        ∑ d ∈ Finset.Ioc D (2 * D), ∑ b ∈ oddSquarefreeRange (2 * B), ‖F d b‖ := by
  let S := (Finset.Ioc D (2 * D)).filter (fun d : ℕ => U < (d : ℝ) ∧ (d : ℝ) ≤ V)
  let R := (oddSquarefreeRange (2 * B)).filter (fun b => B ≤ b)
  let c : ℝ := 1 / ((D : ℝ) * Real.sqrt B)
  calc
    _ ≤ ∑ d ∈ S, ∑ b ∈ R,
        ‖(((ArithmeticFunction.moebius d : ℂ) / d) / (Real.sqrt b : ℂ)) * F d b‖ := by
      apply (norm_sum_le _ _).trans
      exact Finset.sum_le_sum (fun _ _ => norm_sum_le _ _)
    _ ≤ ∑ d ∈ S, ∑ b ∈ R, c * ‖F d b‖ := by
      apply Finset.sum_le_sum
      intro d hd
      apply Finset.sum_le_sum
      intro b hb
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right
        (quadratic_moebius_root_weight hD hB
          (Finset.mem_Ioc.mp (Finset.mem_filter.mp hd).1).1.le
          (Finset.mem_filter.mp hb).2) (norm_nonneg _)
    _ ≤ ∑ d ∈ Finset.Ioc D (2 * D), ∑ b ∈ oddSquarefreeRange (2 * B), c * ‖F d b‖ := by
      apply (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset ..)
        (fun d _ _ => Finset.sum_nonneg (fun b _ => by dsimp [c]; positivity))).trans
      apply Finset.sum_le_sum
      intro d _
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset ..)
        (fun b _ _ => by dsimp [c]; positivity)
    _ = _ := by simp only [← Finset.mul_sum]; rfl

theorem quadratic_middle_correction_band (ρ : 𝓢(ℝ, ℂ)) (a : ℝ) (ha : 1 ≤ |a|)
    (M : ℝ) (e N L : ℕ) (v w : ℕ → ℂ) {D B : ℕ}
    (hD : 0 < D) (hB : 0 < B) (U V T : ℝ)
    (hbound : (∑ d ∈ Finset.Ioc D (2 * D), ∑ b ∈ oddSquarefreeRange (2 * B),
      ‖quadraticMiddleWindow ρ a ha M e N d v w b L‖) ≤ T) :
    ‖∑ d ∈ (Finset.Ioc D (2 * D)).filter (fun d : ℕ => U < (d : ℝ) ∧ (d : ℝ) ≤ V),
      ∑ b ∈ (oddSquarefreeRange (2 * B)).filter (fun b => B ≤ b),
        (((ArithmeticFunction.moebius d : ℂ) / d) / (Real.sqrt b : ℂ)) *
          quadraticMiddleWindow ρ a ha M e N d v w b L‖ ≤
      T / ((D : ℝ) * Real.sqrt B) := by
  apply (quadratic_correction_band_weight
    (fun d b => quadraticMiddleWindow ρ a ha M e N d v w b L) hD hB U V).trans
  simpa only [one_div, div_eq_mul_inv, one_mul, mul_comm] using
    mul_le_mul_of_nonneg_left hbound (by positivity : 0 ≤ 1 / ((D : ℝ) * Real.sqrt B))

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Quadratic/QuadraticSmallKernelWindow.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped Classical BigOperators SchwartzMap FourierTransform

noncomputable def quadraticSmallFourierBound (ρ : 𝓢(ℝ, ℂ)) : ℝ :=
  SchwartzMap.seminorm ℝ 0 0 (𝓕 (quadraticSmallSquareTest ρ))

theorem quadraticSmallFourierBound_nonneg (ρ : 𝓢(ℝ, ℂ)) :
    0 ≤ quadraticSmallFourierBound ρ :=
  (norm_nonneg _).trans ((𝓕 (quadraticSmallSquareTest ρ)).norm_le_seminorm ℝ 0)

theorem quadratic_small_window_bound (ρ : 𝓢(ℝ, ℂ)) (X : ℝ) (L : ℕ) :
    ‖quadraticLatticeWindow (𝓕 (quadraticSmallSquareTest ρ)) X L‖ ≤
      (2 * L + 1) * quadraticSmallFourierBound ρ := by
  have hcard : (Finset.Icc (-(L : ℤ)) L).card = 2 * L + 1 := by
    rw [Int.card_Icc]
    omega
  unfold quadraticLatticeWindow
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _n ∈ Finset.Icc (-(L : ℤ)) L, quadraticSmallFourierBound ρ := by
      apply Finset.sum_le_sum
      intro n _
      by_cases hn : n = 0
      · simp only [hn, ite_true, norm_zero]
        exact quadraticSmallFourierBound_nonneg ρ
      · rw [ite_eq_right hn]
        exact (𝓕 (quadraticSmallSquareTest ρ)).norm_le_seminorm ℝ _
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, hcard]; push_cast; rfl

theorem quadratic_small_kernel_fourier_weight (ρ : 𝓢(ℝ, ℂ)) (X : ℝ) (L : ℕ)
    {E D B d b : ℕ} (hE : 1 ≤ E) (hD : 0 < D) (hB : 0 < B)
    (hd : D ≤ d) (hb : B ≤ b) :
    ‖(((ArithmeticFunction.moebius (E * d) : ℂ) / (E * d : ℕ)) /
        (Real.sqrt b : ℂ)) *
        quadraticLatticeWindow (𝓕 (quadraticSmallSquareTest ρ)) X L‖ ≤
      ((2 * L + 1) * quadraticSmallFourierBound ρ) / ((D : ℝ) * Real.sqrt B) := by
  have hd' : D ≤ E * d := hd.trans (le_mul_of_one_le_left (Nat.zero_le d) hE)
  rw [norm_mul]
  calc
    _ ≤ (1 / ((D : ℝ) * Real.sqrt B)) *
        ((2 * L + 1) * quadraticSmallFourierBound ρ) :=
      mul_le_mul (quadratic_moebius_root_weight hD hB hd' hb)
        (quadratic_small_window_bound ρ X L) (norm_nonneg _) (by positivity)
    _ = _ := by ring

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Quadratic/QuadraticSmallKernelBandBound.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped Classical BigOperators SchwartzMap FourierTransform

theorem quadratic_small_kernel_band_bound (ρ : 𝓢(ℝ, ℂ)) (M U V : ℝ)
    (E B N D L : ℕ) (hE : 1 ≤ E) (hB : 0 < B) (hD : 0 < D)
    (v w : ℕ → ℂ) (K₁ K₂ : ℕ → ℝ) (T : ℝ) (hT : 0 ≤ T)
    (hK₁ : ∀ i ≤ Nat.log 2 (2 * N), 0 ≤ K₁ i)
    (hK₂ : ∀ j ≤ Nat.log 2 (2 * N), 0 ≤ K₂ j)
    (h₁ : ∀ i ≤ Nat.log 2 (2 * N), QuadraticSieveBound (2 * B) (2 * N / 2 ^ i) (K₁ i))
    (h₂ : ∀ j ≤ Nat.log 2 (2 * N), QuadraticSieveBound (2 * B) (2 * N / 2 ^ j) (K₂ j))
    (hcost : ∀ i ≤ Nat.log 2 (2 * N), ∀ j ≤ Nat.log 2 (2 * N),
      D < 4 * (2 ^ i * 2 ^ j) → 2 ^ i * 2 ^ j ≤ 2 * D →
      Real.sqrt (2 * K₁ i * (2 ^ i : ℕ) * quadraticDivisorMoment (2 * N) v) *
        Real.sqrt (2 * K₂ j * (2 ^ j : ℕ) * quadraticDivisorMoment (2 * N) w) ≤ T) :
    ‖∑ d ∈ (Finset.Ioc D (2 * D)).filter
        (fun d : ℕ => U < (E * d : ℕ) ∧ (E * d : ℕ) ≤ V),
      ∑ b ∈ (oddSquarefreeRange (2 * B)).filter (fun b => B ≤ b),
        ((((ArithmeticFunction.moebius (E * d) : ℂ) / (E * d : ℕ)) / (Real.sqrt b : ℂ)) *
          quadraticLatticeWindow (𝓕 (quadraticSmallSquareTest ρ))
            (quadraticSmallScale M b / (E * d : ℕ)) L) *
          quadraticDivisorBilinear (2 * N) (2 * N) d v w b‖ ≤
      (((2 * L + 1) * quadraticSmallFourierBound ρ) / ((D : ℝ) * Real.sqrt B)) *
        ((((Nat.log 2 (2 * N) + 1 : ℕ) : ℝ)) ^ 2 * T) := by
  let S := (Finset.Ioc D (2 * D)).filter
    (fun d : ℕ => U < (E * d : ℕ) ∧ (E * d : ℕ) ≤ V)
  let R := (oddSquarefreeRange (2 * B)).filter (fun b => B ≤ b)
  let C := ((2 * L + 1) * quadraticSmallFourierBound ρ) / ((D : ℝ) * Real.sqrt B)
  have hC : 0 ≤ C := by
    dsimp [C]
    exact div_nonneg (mul_nonneg (by positivity) (quadraticSmallFourierBound_nonneg ρ)) (by positivity)
  have hbound := quadratic_bilinear_uniform_bound (2 * B) (2 * N) (2 * N) D v w
    K₁ K₂ T hT hK₁ hK₂ h₁ h₂ hcost
  calc
    _ ≤ ∑ d ∈ S, ∑ b ∈ R, C * ‖quadraticDivisorBilinear (2 * N) (2 * N) d v w b‖ := by
      apply (norm_sum_le _ _).trans
      apply Finset.sum_le_sum
      intro d hd
      apply (norm_sum_le _ _).trans
      apply Finset.sum_le_sum
      intro b hb
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right
        (quadratic_small_kernel_fourier_weight ρ _ L hE hD hB
          (Finset.mem_Ioc.mp (Finset.mem_filter.mp hd).1).1.le (Finset.mem_filter.mp hb).2)
        (norm_nonneg _)
    _ ≤ ∑ d ∈ Finset.Ioc D (2 * D), ∑ b ∈ oddSquarefreeRange (2 * B),
        C * ‖quadraticDivisorBilinear (2 * N) (2 * N) d v w b‖ := by
      apply (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset ..)
        (fun d _ _ => Finset.sum_nonneg (fun b _ => mul_nonneg hC (norm_nonneg _)))).trans
      exact Finset.sum_le_sum (fun d _ =>
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset ..)
          (fun b _ _ => mul_nonneg hC (norm_nonneg _)))
    _ = C * (∑ d ∈ Finset.Ioc D (2 * D), ∑ b ∈ oddSquarefreeRange (2 * B),
        ‖quadraticDivisorBilinear (2 * N) (2 * N) d v w b‖) := by simp only [Finset.mul_sum]
    _ ≤ C * (((Nat.log 2 (2 * N) + 1 : ℕ) : ℝ) * (Nat.log 2 (2 * N) + 1) * T) :=
      mul_le_mul_of_nonneg_left hbound hC
    _ = _ := by simp only [Nat.cast_add, Nat.cast_one]; ring

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Quadratic/QuadraticSmallKernelHighBound.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped Classical BigOperators

theorem quadratic_small_kernel_high_band_bound (V : ℝ)
    (E B N D : ℕ) (hE : 1 ≤ E) (hB : 0 < B) (hD : 0 < D)
    (v w : ℕ → ℂ) (K₁ K₂ : ℕ → ℝ) (T : ℝ) (hT : 0 ≤ T)
    (hK₁ : ∀ i ≤ Nat.log 2 (2 * N), 0 ≤ K₁ i)
    (hK₂ : ∀ j ≤ Nat.log 2 (2 * N), 0 ≤ K₂ j)
    (h₁ : ∀ i ≤ Nat.log 2 (2 * N), QuadraticSieveBound (2 * B) (2 * N / 2 ^ i) (K₁ i))
    (h₂ : ∀ j ≤ Nat.log 2 (2 * N), QuadraticSieveBound (2 * B) (2 * N / 2 ^ j) (K₂ j))
    (hcost : ∀ i ≤ Nat.log 2 (2 * N), ∀ j ≤ Nat.log 2 (2 * N),
      D < 4 * (2 ^ i * 2 ^ j) → 2 ^ i * 2 ^ j ≤ 2 * D →
      Real.sqrt (2 * K₁ i * (2 ^ i : ℕ) * quadraticDivisorMoment (2 * N) v) *
        Real.sqrt (2 * K₂ j * (2 ^ j : ℕ) * quadraticDivisorMoment (2 * N) w) ≤ T) :
    ‖∑ d ∈ (Finset.Ioc D (2 * D)).filter
        (fun d : ℕ => V < (E * d : ℕ)),
      ∑ b ∈ (oddSquarefreeRange (2 * B)).filter (fun b => B ≤ b),
        (((ArithmeticFunction.moebius (E * d) : ℂ) / (E * d : ℕ)) / (Real.sqrt b : ℂ)) *
          quadraticDivisorBilinear (2 * N) (2 * N) d v w b‖ ≤
      (1 / ((D : ℝ) * Real.sqrt B)) *
        ((((Nat.log 2 (2 * N) + 1 : ℕ) : ℝ)) ^ 2 * T) := by
  let S := (Finset.Ioc D (2 * D)).filter
    (fun d : ℕ => V < (E * d : ℕ))
  let R := (oddSquarefreeRange (2 * B)).filter (fun b => B ≤ b)
  let C := 1 / ((D : ℝ) * Real.sqrt B)
  have hC : 0 ≤ C := by
    dsimp [C]
    positivity
  have hbound := quadratic_bilinear_uniform_bound (2 * B) (2 * N) (2 * N) D v w
    K₁ K₂ T hT hK₁ hK₂ h₁ h₂ hcost
  calc
    _ ≤ ∑ d ∈ S, ∑ b ∈ R, C * ‖quadraticDivisorBilinear (2 * N) (2 * N) d v w b‖ := by
      apply (norm_sum_le _ _).trans
      apply Finset.sum_le_sum
      intro d hd
      apply (norm_sum_le _ _).trans
      apply Finset.sum_le_sum
      intro b hb
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right
        (quadratic_moebius_root_weight hD hB
          ((Finset.mem_Ioc.mp (Finset.mem_filter.mp hd).1).1.le.trans
            (le_mul_of_one_le_left (Nat.zero_le d) hE)) (Finset.mem_filter.mp hb).2)
        (norm_nonneg _)
    _ ≤ ∑ d ∈ Finset.Ioc D (2 * D), ∑ b ∈ oddSquarefreeRange (2 * B),
        C * ‖quadraticDivisorBilinear (2 * N) (2 * N) d v w b‖ := by
      apply (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset ..)
        (fun d _ _ => Finset.sum_nonneg (fun b _ => mul_nonneg hC (norm_nonneg _)))).trans
      exact Finset.sum_le_sum (fun d _ =>
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset ..)
          (fun b _ _ => mul_nonneg hC (norm_nonneg _)))
    _ = C * (∑ d ∈ Finset.Ioc D (2 * D), ∑ b ∈ oddSquarefreeRange (2 * B),
        ‖quadraticDivisorBilinear (2 * N) (2 * N) d v w b‖) := by simp only [Finset.mul_sum]
    _ ≤ C * (((Nat.log 2 (2 * N) + 1 : ℕ) : ℝ) * (Nat.log 2 (2 * N) + 1) * T) :=
      mul_le_mul_of_nonneg_left hbound hC
    _ = _ := by simp only [Nat.cast_add, Nat.cast_one]; ring

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Quadratic/CommonCenterCharacter.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators

theorem jacobi_commonCenter_identity (m p : ℕ) (h x t : ℤ) [Fact p.Prime]
    (hmp : m < p) (hm : 0 < m)
    (ht : (t : ZMod p) = (h : ZMod p) / (m : ZMod p)) :
    jacobiSym (x - t) p = jacobiSym (m : ℤ) p * jacobiSym ((m : ℤ) * x - h) p := by
  have hm0 : (m : ZMod p) ≠ 0 := by
    exact (ZMod.natCast_eq_zero_iff m p).not.mpr (Nat.not_dvd_of_pos_of_lt hm hmp)
  have htm : (m : ZMod p) * (t : ZMod p) = (h : ZMod p) := by
    rw [ht]
    field_simp
  have hmod : (((m : ℤ) * (x - t) : ℤ) : ZMod p) = (((m : ℤ) * x - h : ℤ) : ZMod p) := by
    push_cast
    linear_combination -htm
  have hχ := jacobiSym.mod_left' ((ZMod.intCast_eq_intCast_iff' _ _ p).mp hmod)
  rw [jacobiSym.mul_left] at hχ
  have hcop : (m : ℤ).gcd p = 1 := by
    simpa using ((Fact.out : p.Prime).coprime_iff_not_dvd.mpr
      (Nat.not_dvd_of_pos_of_lt hm hmp) : p.Coprime m).symm
  have hsq := jacobiSym.sq_one hcop
  calc
    _ = jacobiSym (m : ℤ) p ^ 2 * jacobiSym (x - t) p := by rw [hsq, one_mul]
    _ = _ := by rw [← hχ]; ring

noncomputable def commonCenterOrientation (ε : ℕ → ℝ) (m : ℕ) (p : ℕ) : ℂ :=
  (ε p : ℂ) * (jacobiSym (m : ℤ) p : ℂ)

theorem commonCenterOrientation_norm (ε : ℕ → ℝ) (m p : ℕ)
    (hε : ε p = 1 ∨ ε p = -1) : ‖commonCenterOrientation ε m p‖ ≤ 1 := by
  unfold commonCenterOrientation
  rw [norm_mul]
  have he : ‖(ε p : ℂ)‖ = 1 := by rcases hε with h | h <;> simp [h]
  rw [he, one_mul]
  exact norm_jacobi_complex_le _ _

theorem commonCenter_oriented_value (ε : ℕ → ℝ) (t : ℕ → ℤ)
    (m p : ℕ) (h x : ℤ) [Fact p.Prime] (hmp : m < p) (hm : 0 < m)
    (ht : (t p : ZMod p) = (h : ZMod p) / (m : ZMod p)) :
    (orientedQuadraticValue ε t x p : ℂ) =
      commonCenterOrientation ε m p * (jacobiSym ((m : ℤ) * x - h) p : ℂ) := by
  unfold orientedQuadraticValue commonCenterOrientation
  push_cast
  rw [jacobi_commonCenter_identity m p h x (t p) hmp hm ht]
  push_cast
  ring

theorem quadraticPrimeMean_commonCenter (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (ε : ℕ → ℝ) (t : ℕ → ℤ) (m : ℕ) (h x : ℤ) (hm : 0 < m)
    (hmp : ∀ p ∈ P, m < p)
    (ht : ∀ (p : ℕ) (hp : p ∈ P),
      let _ : Fact p.Prime := ⟨hP p hp⟩
      (t p : ZMod p) = (h : ZMod p) / (m : ZMod p)) :
    quadraticPrimeMean P (commonCenterOrientation ε m) ((m : ℤ) * x - h) =
      (((∑ p ∈ P, orientedQuadraticValue ε t x p) / P.card : ℝ) : ℂ) := by
  unfold quadraticPrimeMean
  push_cast
  congr 1
  apply Finset.sum_congr rfl
  intro p hp
  let : Fact p.Prime := ⟨hP p hp⟩
  exact (commonCenter_oriented_value ε t m p h x (hmp p hp) hm (ht p hp)).symm

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Quadratic/QuadraticSmallPairTransform.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped Classical BigOperators

theorem quadratic_principal_nat (q n : ℕ) :
    (1 : DirichletCharacter ℂ q) (n : ZMod q) =
      if n.Coprime q then 1 else 0 := by
  by_cases hn : n.Coprime q
  · rw [ite_eq_left hn]
    exact MulChar.one_apply ((ZMod.isUnit_iff_coprime n q).mpr hn)
  · rw [ite_eq_right hn]
    exact (1 : DirichletCharacter ℂ q).map_nonunit
      (fun h => hn ((ZMod.isUnit_iff_coprime n q).mp h))

theorem quadratic_odd_coprime_mask (q n : ℕ) :
    (1 : DirichletCharacter ℂ (2 * q)) (n : ZMod (2 * q)) =
      (if Odd n then (1 : ℂ) else 0) * (if n.Coprime q then 1 else 0) := by
  rw [quadratic_principal_nat]
  simp only [Nat.coprime_mul_iff_right, Nat.coprime_two_right]
  split_ifs <;> simp_all

theorem quadratic_sieve_weight_linear_zero {M n : ℕ} (hM : 0 < M) (hn : 3 * M < n) :
    quadraticSieveWeight ((n : ℝ) / M) = 0 := by
  apply quadraticSieveWeight_eq_zero (Or.inr ?_)
  apply (le_div_iff₀ (show (0 : ℝ) < M by exact_mod_cast hM)).mpr
  have hh : (3 : ℝ) * M < n := by exact_mod_cast hn
  nlinarith [show (0 : ℝ) < M by exact_mod_cast hM]

theorem quadratic_small_pair_transform {M : ℕ} (hM : 0 < M) (K : ℕ)
    {n₁ n₂ : ℕ} (h₁ : Squarefree n₁) (h₂ : Squarefree n₂) :
    (∑ m ∈ quadraticSmallKernelRange (3 * M) K,
      quadraticSieveWeight ((m : ℝ) / M) *
        (jacobiSym m n₁ : ℂ) * (jacobiSym m n₂ : ℂ)) =
    ∑ b ∈ oddSquarefreeRange K,
      ((if b.Coprime (n₁.gcd n₂) then (1 : ℂ) else 0) *
        (jacobiSym b (quadraticPairKernel n₁ n₂) : ℂ)) *
      ∑' c : ℕ+, (1 : DirichletCharacter ℂ (2 * (n₁ * n₂)))
        (c : ZMod (2 * (n₁ * n₂))) *
        quadraticSieveWeight ((c : ℝ) ^ 2 * b / M) := by
  rw [quadratic_small_kernel_sum_rectangular (3 * M) K _ (by
    intro m hm
    rw [quadratic_sieve_weight_linear_zero hM hm, zero_mul, zero_mul])]
  apply Finset.sum_congr rfl
  intro b hb
  have hb₀ : 0 < b := (Finset.mem_Icc.mp (Finset.mem_filter.mp hb).1).1
  rw [quadratic_small_square_sum_finite hM hb₀, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro c _
  have hj := jacobi_pair_square_mul c b h₁ h₂
  have hmask := quadratic_odd_coprime_mask (n₁ * n₂) c
  rw [hmask]
  simp only [Nat.cast_mul, Nat.cast_pow] at hj ⊢
  by_cases hc : Odd c
  · simp only [hc, ite_true]
    rw [mul_assoc, hj]
    ring
  · simp only [hc, ite_false, zero_mul, mul_zero]

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Quadratic/QuadraticSmallMomentTransform.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped Classical BigOperators ComplexConjugate

theorem quadratic_principal_pair_reduction {n₁ n₂ D : ℕ}
    (hg : n₁.gcd n₂ = D) (c : ℕ) :
    (1 : DirichletCharacter ℂ (2 * (n₁ * n₂))) (c : ZMod (2 * (n₁ * n₂))) =
      (1 : DirichletCharacter ℂ (2 * (quadraticPairKernel n₁ n₂ * D)))
        (c : ZMod (2 * (quadraticPairKernel n₁ n₂ * D))) := by
  rw [quadratic_principal_nat, quadratic_principal_nat,
    ← quadraticPairKernel_factor n₁ n₂, hg]
  simp only [Nat.coprime_mul_iff_right, Nat.coprime_pow_right_iff (by decide : 0 < 2)]
  congr 1
  exact propext (by tauto)

theorem quadratic_pair_sum_gcd {R : Type*} [AddCommMonoid R] (N : ℕ) (F : ℕ × ℕ → R) :
    (∑ z ∈ (oddSquarefreeRange N).product (oddSquarefreeRange N), F z) =
      ∑ D ∈ Finset.Icc 1 N, ∑ z ∈ quadraticGcdPairs N D, F z := by
  have hmaps (z : ℕ × ℕ)
      (hz : z ∈ (oddSquarefreeRange N).product (oddSquarefreeRange N)) :
      z.1.gcd z.2 ∈ Finset.Icc 1 N := by
    have hz₁ := (Finset.mem_product.mp hz).1
    have hr := Finset.mem_Icc.mp (Finset.mem_filter.mp hz₁).1
    exact Finset.mem_Icc.mpr ⟨Nat.gcd_pos_of_pos_left _ hr.1,
      (Nat.gcd_le_left _ hr.1).trans hr.2⟩
  exact (Finset.sum_fiberwise_of_maps_to hmaps F).symm

theorem quadratic_small_energy_pairs (M N K : ℕ) (v : ℕ → ℂ) :
    (quadraticSmallEnergy M N K v : ℂ) =
      ∑ z ∈ (oddSquarefreeRange N).product (oddSquarefreeRange N),
        v z.1 * conj (v z.2) *
        ∑ m ∈ quadraticSmallKernelRange (3 * M) K,
          quadraticSieveWeight ((m : ℝ) / M) *
            (jacobiSym m z.1 : ℂ) * (jacobiSym m z.2 : ℂ) := by
  unfold quadraticSmallEnergy
  push_cast
  simp_rw [quadraticTranspose_norm_sq_expand, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro z _
  apply Finset.sum_congr rfl
  intro m _
  rw [quadraticSieveWeight_apply]
  ring

theorem quadratic_small_moment_transform {M : ℕ} (hM : 0 < M)
    (N K : ℕ) (v : ℕ → ℂ) :
    (quadraticSmallEnergy M N K v : ℂ) =
      ∑ D ∈ Finset.Icc 1 N, ∑ z ∈ quadraticGcdPairs N D,
        v z.1 * conj (v z.2) *
        ∑ b ∈ (oddSquarefreeRange K).filter (D.Coprime ·),
          (jacobiSym b (quadraticPairKernel z.1 z.2) : ℂ) *
          ∑' c : ℕ+, (1 : DirichletCharacter ℂ (2 * (quadraticPairKernel z.1 z.2 * D)))
            (c : ZMod (2 * (quadraticPairKernel z.1 z.2 * D))) *
              quadraticSieveWeight ((c : ℝ) ^ 2 * b / M) := by
  rw [quadratic_small_energy_pairs, quadratic_pair_sum_gcd]
  apply Finset.sum_congr rfl
  intro D _
  apply Finset.sum_congr rfl
  intro z hz
  obtain ⟨hz, hg⟩ := Finset.mem_filter.mp hz
  obtain ⟨hz₁, hz₂⟩ := Finset.mem_product.mp hz
  rw [quadratic_small_pair_transform hM K (Finset.mem_filter.mp hz₁).2.2
    (Finset.mem_filter.mp hz₂).2.2, Finset.sum_filter]
  congr 1
  apply Finset.sum_congr rfl
  intro b _
  rw [hg]
  have hs : (∑' c : ℕ+, (1 : DirichletCharacter ℂ (2 * (z.1 * z.2)))
      (c : ZMod (2 * (z.1 * z.2))) * quadraticSieveWeight ((c : ℝ) ^ 2 * b / M)) =
      ∑' c : ℕ+, (1 : DirichletCharacter ℂ (2 * (quadraticPairKernel z.1 z.2 * D)))
        (c : ZMod (2 * (quadraticPairKernel z.1 z.2 * D))) *
          quadraticSieveWeight ((c : ℝ) ^ 2 * b / M) := by
    apply tsum_congr
    intro c
    rw [quadratic_principal_pair_reduction hg]
  rw [hs]
  by_cases hb : D.Coprime b
  · rw [ite_eq_left hb.symm, ite_eq_left hb, one_mul]
  · rw [ite_eq_right (fun h => hb h.symm), ite_eq_right hb, zero_mul, zero_mul]

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Quadratic/QuadraticGcdRemainder.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped Classical BigOperators ComplexConjugate

theorem quadratic_pair_coefficient_mass (N : ℕ) (v : ℕ → ℂ) :
    (∑ z ∈ (oddSquarefreeRange N).product (oddSquarefreeRange N),
      ‖v z.1‖ * ‖v z.2‖) ≤ (N : ℝ) * quadraticSieveEnergy N v := by
  have he : (∑ z ∈ (oddSquarefreeRange N).product (oddSquarefreeRange N),
      ‖v z.1‖ * ‖v z.2‖) = (∑ n ∈ oddSquarefreeRange N, ‖v n‖) ^ 2 := by
    rw [Finset.product_eq_sprod, Finset.sum_product]
    simp_rw [← Finset.mul_sum]
    rw [← Finset.sum_mul, pow_two]
  rw [he]
  calc
    _ ≤ ((oddSquarefreeRange N).card : ℝ) * quadraticSieveEnergy N v :=
      sq_sum_le_card_mul_sum_sq
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (by exact_mod_cast oddSquarefreeRange_card_le N)
      (Finset.sum_nonneg (fun _ _ => sq_nonneg _))

noncomputable def quadraticGcdRemainder (N : ℕ) (v : ℕ → ℂ)
    (E : ℕ → ℕ × ℕ → ℂ) : ℂ :=
  ∑ D ∈ Finset.Icc 1 N, ∑ z ∈ quadraticGcdPairs N D,
    v z.1 * conj (v z.2) * E D z

theorem quadratic_gcd_remainder_bound (N : ℕ) (v : ℕ → ℂ)
    (E : ℕ → ℕ × ℕ → ℂ) {T : ℝ} (hT : 0 ≤ T)
    (hE : ∀ D ∈ Finset.Icc 1 N, ∀ z ∈ quadraticGcdPairs N D, ‖E D z‖ ≤ T) :
    ‖quadraticGcdRemainder N v E‖ ≤ T * N * quadraticSieveEnergy N v := by
  unfold quadraticGcdRemainder
  calc
    _ ≤ ∑ D ∈ Finset.Icc 1 N, ∑ z ∈ quadraticGcdPairs N D,
        ‖v z.1‖ * ‖v z.2‖ * T := by
      apply (norm_sum_le _ _).trans
      apply Finset.sum_le_sum
      intro D hD
      apply (norm_sum_le _ _).trans
      apply Finset.sum_le_sum
      intro z hz
      simp only [norm_mul, Complex.norm_conj]
      exact mul_le_mul_of_nonneg_left (hE D hD z hz) (by positivity)
    _ = T * ∑ z ∈ (oddSquarefreeRange N).product (oddSquarefreeRange N),
        ‖v z.1‖ * ‖v z.2‖ := by
      rw [← quadratic_pair_sum_gcd]
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro z _
      ring
    _ ≤ T * ((N : ℝ) * quadraticSieveEnergy N v) :=
      mul_le_mul_of_nonneg_left (quadratic_pair_coefficient_mass N v) hT
    _ = _ := by ring

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Quadratic/QuadraticSmallMomentError.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped Classical BigOperators ComplexConjugate

noncomputable def quadraticSmallMomentCore (M N K : ℕ) (J : ℝ) (v : ℕ → ℂ) : ℂ :=
  ∑ D ∈ Finset.Icc 1 N, ∑ z ∈ quadraticGcdPairs N D,
    v z.1 * conj (v z.2) *
    ∑ b ∈ (oddSquarefreeRange K).filter (D.Coprime ·),
      (jacobiSym b (quadraticPairKernel z.1 z.2) : ℂ) *
        quadraticSmallDyadicCore quadraticSieveWeight M b J
          (2 * (quadraticPairKernel z.1 z.2 * D)) b

theorem quadratic_small_dyadic_uniform (A : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (M J : ℝ), 0 < M → 1 ≤ J →
      ∀ q : ℕ, [NeZero q] → q ≠ 1 → ∀ b : ℕ, 0 < b →
      ‖(∑' c : ℕ+, (1 : DirichletCharacter ℂ q) (c : ZMod q) *
        quadraticSieveWeight ((c : ℝ) ^ 2 * b / M)) -
          quadraticSmallDyadicCore quadraticSieveWeight M b J q b‖ ≤
        C * Real.sqrt M / J ^ A := by
  obtain ⟨C, hC, hc⟩ := quadratic_small_dyadic quadraticSieveWeight quadraticSieveWeight_zero A
  refine ⟨C, hC, ?_⟩
  intro M J hM hJ q _ hq b hb
  have hbR : (0 : ℝ) < b := by exact_mod_cast hb
  have hb₁ : (1 : ℝ) ≤ b := by exact_mod_cast hb
  apply (hc M b J hM hbR hJ q b hq le_rfl (by linarith)).trans
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply mul_le_mul_of_nonneg_left _ hC.le
  exact Real.sqrt_le_sqrt (div_le_self hM.le hb₁)

theorem quadratic_small_moment_error (A : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ M N K : ℕ, 0 < M → ∀ J : ℝ, 1 ≤ J → ∀ v : ℕ → ℂ,
      ‖(quadraticSmallEnergy M N K v : ℂ) - quadraticSmallMomentCore M N K J v‖ ≤
        (C * Real.sqrt M * K / J ^ A) * N * quadraticSieveEnergy N v := by
  obtain ⟨C, hC, hc⟩ := quadratic_small_dyadic_uniform A
  refine ⟨C, hC, ?_⟩
  intro M N K hM J hJ v
  let E (D : ℕ) (z : ℕ × ℕ) : ℂ :=
    ∑ b ∈ (oddSquarefreeRange K).filter (D.Coprime ·),
      (jacobiSym b (quadraticPairKernel z.1 z.2) : ℂ) *
        ((∑' c : ℕ+, (1 : DirichletCharacter ℂ (2 * (quadraticPairKernel z.1 z.2 * D)))
          (c : ZMod (2 * (quadraticPairKernel z.1 z.2 * D))) *
          quadraticSieveWeight ((c : ℝ) ^ 2 * b / M)) -
        quadraticSmallDyadicCore quadraticSieveWeight M b J
          (2 * (quadraticPairKernel z.1 z.2 * D)) b)
  have heq : (quadraticSmallEnergy M N K v : ℂ) - quadraticSmallMomentCore M N K J v =
      quadraticGcdRemainder N v E := by
    rw [quadratic_small_moment_transform hM]
    unfold quadraticSmallMomentCore quadraticGcdRemainder E
    simp only [← Finset.sum_sub_distrib, ← mul_sub]
  rw [heq]
  apply quadratic_gcd_remainder_bound N v E (by positivity)
  intro D hD z hz
  have hD₀ : 0 < D := (Finset.mem_Icc.mp hD).1
  have hz' := (Finset.mem_filter.mp hz).1
  obtain ⟨hs, ht⟩ := Finset.mem_product.mp hz'
  have hq₀ : 0 < quadraticPairKernel z.1 z.2 :=
    Nat.pos_of_ne_zero (quadraticPairKernel_squarefree
      (Finset.mem_filter.mp hs).2.2 (Finset.mem_filter.mp ht).2.2).ne_zero
  have hmod : 0 < 2 * (quadraticPairKernel z.1 z.2 * D) := by positivity
  have : NeZero (2 * (quadraticPairKernel z.1 z.2 * D)) := ⟨Nat.ne_of_gt hmod⟩
  have hmod₁ : 2 * (quadraticPairKernel z.1 z.2 * D) ≠ 1 := by omega
  let T : ℝ := C * Real.sqrt M / J ^ A
  have hT : 0 ≤ T := by dsimp [T]; positivity
  have hpoint (b : ℕ) (hb : b ∈ (oddSquarefreeRange K).filter (D.Coprime ·)) :
      ‖(jacobiSym b (quadraticPairKernel z.1 z.2) : ℂ) *
        ((∑' c : ℕ+, (1 : DirichletCharacter ℂ (2 * (quadraticPairKernel z.1 z.2 * D)))
          (c : ZMod (2 * (quadraticPairKernel z.1 z.2 * D))) *
          quadraticSieveWeight ((c : ℝ) ^ 2 * b / M)) -
        quadraticSmallDyadicCore quadraticSieveWeight M b J
          (2 * (quadraticPairKernel z.1 z.2 * D)) b)‖ ≤ T := by
    have hb₀ : 0 < b := (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hb).1).1).1
    have hh := hc M J (by exact_mod_cast hM) hJ _ hmod₁ b hb₀
    have hJac : ‖(jacobiSym b (quadraticPairKernel z.1 z.2) : ℂ)‖ ≤ 1 := by
      rcases jacobiSym.trichotomy (b : ℤ) (quadraticPairKernel z.1 z.2) with h | h | h <;>
        rw [h] <;> norm_num
    rw [norm_mul]
    exact (mul_le_mul hJac hh (norm_nonneg _) zero_le_one).trans_eq (one_mul T)
  calc
    ‖E D z‖ ≤ ∑ b ∈ (oddSquarefreeRange K).filter (D.Coprime ·), T :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum hpoint)
    _ = (((oddSquarefreeRange K).filter (D.Coprime ·)).card : ℝ) * T := by simp
    _ ≤ (K : ℝ) * T := by
      apply mul_le_mul_of_nonneg_right _ hT
      exact_mod_cast (Finset.card_filter_le _ _).trans (oddSquarefreeRange_card_le K)
    _ = C * Real.sqrt M * K / J ^ A := by dsimp [T]; ring

end Ostmann

end OAI

end
