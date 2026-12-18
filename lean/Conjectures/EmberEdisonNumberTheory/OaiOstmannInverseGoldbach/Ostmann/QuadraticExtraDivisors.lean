import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.QuadraticMainExpansion
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.QuadraticSmallMomentError
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.QuadraticSieveWeight
import Mathlib.Data.Nat.Totient
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.QuadraticCorrectionCutoffGeometry
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.QuadraticDivisorDyadicPartition
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.QuadraticBilinearTwist

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Quadratic/QuadraticMainReindex.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped Classical BigOperators

 theorem quadraticMainGamma_reindex {D K : ℕ} (hD : Squarefree D) (hDo : Odd D)
    (F : ℕ → ℂ) :
    (∑ w ∈ Finset.Icc 1 (K * D ^ 2), (quadraticMainGamma D K w : ℂ) * F w) =
      ∑ s ∈ D.divisors, ∑ r ∈ oddSquarefreeRange (K * D ^ 2),
        (quadraticMainGamma D K (s ^ 2 * r) : ℂ) * F (s ^ 2 * r) := by
  let H := K * D ^ 2
  let W := (Finset.Icc 1 H).filter (fun w => quadraticMainGamma D K w ≠ 0)
  let P := (D.divisors.product (oddSquarefreeRange H)).filter
    (fun z => quadraticMainGamma D K (z.1 ^ 2 * z.2) ≠ 0)
  have hleft : (∑ w ∈ Finset.Icc 1 H, (quadraticMainGamma D K w : ℂ) * F w) =
      ∑ w ∈ W, (quadraticMainGamma D K w : ℂ) * F w := by
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro w hw hn
    have hz : quadraticMainGamma D K w = 0 := by
      by_contra hz
      exact hn (Finset.mem_filter.mpr ⟨hw, hz⟩)
    simp [hz]
  have hright : (∑ z ∈ P, (quadraticMainGamma D K (z.1 ^ 2 * z.2) : ℂ) *
      F (z.1 ^ 2 * z.2)) =
      ∑ s ∈ D.divisors, ∑ r ∈ oddSquarefreeRange H,
        (quadraticMainGamma D K (s ^ 2 * r) : ℂ) * F (s ^ 2 * r) := by
    calc
      _ = ∑ z ∈ D.divisors.product (oddSquarefreeRange H),
          (quadraticMainGamma D K (z.1 ^ 2 * z.2) : ℂ) * F (z.1 ^ 2 * z.2) := by
        apply Finset.sum_subset (Finset.filter_subset _ _)
        intro z hz hn
        have hzero : quadraticMainGamma D K (z.1 ^ 2 * z.2) = 0 := by
          by_contra hzero
          exact hn (Finset.mem_filter.mpr ⟨hz, hzero⟩)
        simp [hzero]
      _ = _ := Finset.sum_product _ _ _
  change (∑ w ∈ Finset.Icc 1 H, _) = _
  rw [hleft, ← hright]
  symm
  apply Finset.sum_bij (fun z _ => z.1 ^ 2 * z.2)
  · intro z hz
    obtain ⟨hz, hnonzero⟩ := Finset.mem_filter.mp hz
    obtain ⟨hbig, hbound, _, _⟩ := quadraticMainGamma_support hD hDo hnonzero
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hbound⟩, hnonzero⟩
  · intro z hz y hy heq
    obtain ⟨hz, _⟩ := Finset.mem_filter.mp hz
    obtain ⟨hy, _⟩ := Finset.mem_filter.mp hy
    obtain ⟨hzs, hzr⟩ := Finset.mem_product.mp hz
    obtain ⟨hys, hyr⟩ := Finset.mem_product.mp hy
    have hh := quadratic_squarefree_factor_unique (Nat.pos_of_mem_divisors hzs).ne'
      (Nat.pos_of_mem_divisors hys).ne' (Finset.mem_filter.mp hzr).2.2
      (Finset.mem_filter.mp hyr).2.2 heq
    exact Prod.ext hh.1 hh.2
  · intro w hw
    obtain ⟨hwr, hnonzero⟩ := Finset.mem_filter.mp hw
    obtain ⟨_, _, hodd, hroot⟩ := quadraticMainGamma_support hD hDo hnonzero
    have hwpos := (Finset.mem_Icc.mp hwr).1
    refine ⟨(quadraticSquarePart w, quadraticSquarefreePart w), ?_, quadraticSquarePart_factor w⟩
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨hroot, hD.ne_zero⟩, ?_⟩, ?_⟩
    · apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_Icc.mpr ⟨quadraticSquarefreePart_pos w, ?_⟩,
        hodd.of_dvd_nat (quadraticSquarefreePart_dvd w), quadraticSquarefreePart_squarefree w⟩
      exact (Nat.le_of_dvd hwpos (quadraticSquarefreePart_dvd w)).trans
        (Finset.mem_Icc.mp hwr).2
    · simpa only [quadraticSquarePart_factor] using hnonzero
  · intro _ _
    rfl

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Quadratic/QuadraticMainWeightBound.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped Classical BigOperators

 theorem quadraticMainGamma_weight_bound (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ D K : ℕ, Squarefree D → Odd D → 0 < K → ∀ w : ℕ,
      ‖(quadraticMainGamma D K w : ℂ) / (Real.sqrt (w : ℝ) : ℂ)‖ ≤
        C * ((K * D ^ 2 : ℕ) : ℝ) ^ ε / Real.sqrt (K : ℝ) := by
  obtain ⟨C, hC, hdiv⟩ := quadratic_divisor_bound ε hε
  refine ⟨2 * C, by positivity, ?_⟩
  intro D K hD hDo hK w
  by_cases hz : quadraticMainGamma D K w = 0
  · simp only [hz, Int.cast_zero, zero_div, norm_zero]
    positivity
  obtain ⟨hKw, hwH, _, _⟩ := quadraticMainGamma_support hD hDo hz
  have hw : 0 < w := lt_trans hK hKw
  have hwnorm : ‖(quadraticMainGamma D K w : ℂ)‖ ≤ 2 * (w.divisors.card : ℝ) := by
    rw [Complex.norm_intCast]
    exact_mod_cast quadraticMainGamma_abs_le D K w hw.ne'
  have hn : ‖(quadraticMainGamma D K w : ℂ)‖ ≤
      (2 * C) * ((K * D ^ 2 : ℕ) : ℝ) ^ ε := by
    calc
      _ ≤ 2 * (w.divisors.card : ℝ) := hwnorm
      _ ≤ 2 * (C * (w : ℝ) ^ ε) := mul_le_mul_of_nonneg_left (hdiv w hw.ne') (by norm_num)
      _ ≤ 2 * (C * ((K * D ^ 2 : ℕ) : ℝ) ^ ε) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        apply mul_le_mul_of_nonneg_left _ hC.le
        exact Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hwH) hε.le
      _ = _ := by ring
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
  calc
    _ ≤ (2 * C) * ((K * D ^ 2 : ℕ) : ℝ) ^ ε / Real.sqrt (w : ℝ) :=
      div_le_div_of_nonneg_right hn (Real.sqrt_nonneg _)
    _ ≤ _ := div_le_div_of_nonneg_left (by positivity)
      (Real.sqrt_pos.mpr (by exact_mod_cast hK))
      (Real.sqrt_le_sqrt (by exact_mod_cast hKw.le))

 theorem quadraticMainGamma_weighted_sum_bound (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ D K : ℕ, Squarefree D → Odd D → 0 < K → ∀ F : ℕ → ℂ,
      ‖∑ w ∈ Finset.Icc 1 (K * D ^ 2),
        (quadraticMainGamma D K w : ℂ) * (F w / (Real.sqrt (w : ℝ) : ℂ))‖ ≤
      (C * ((K * D ^ 2 : ℕ) : ℝ) ^ ε / Real.sqrt (K : ℝ)) *
        ∑ s ∈ D.divisors, ∑ r ∈ oddSquarefreeRange (K * D ^ 2), ‖F (s ^ 2 * r)‖ := by
  obtain ⟨C, hC, hb⟩ := quadraticMainGamma_weight_bound ε hε
  refine ⟨C, hC, ?_⟩
  intro D K hD hDo hK F
  rw [quadraticMainGamma_reindex hD hDo]
  apply (norm_sum_le _ _).trans
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro s _
  apply (norm_sum_le _ _).trans
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro r _
  have h := mul_le_mul_of_nonneg_right (hb D K hD hDo hK (s ^ 2 * r))
    (norm_nonneg (F (s ^ 2 * r)))
  simpa only [norm_mul, norm_div, div_mul_eq_mul_div, mul_div_assoc, mul_comm ‖F (s ^ 2 * r)‖] using h

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Quadratic/QuadraticGcdReduction.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped Classical BigOperators

 theorem quadratic_gcd_pair_reindex {N D : ℕ} (hD : Squarefree D) (hDo : Odd D)
    (F : ℕ → ℕ → ℂ) :
    (∑ z ∈ quadraticGcdPairs N D, F z.1 z.2) =
      ∑ z ∈ quadraticGcdPairs (N / D) 1,
        if D.Coprime z.1 ∧ D.Coprime z.2 then F (D * z.1) (D * z.2) else 0 := by
  let P := (quadraticGcdPairs (N / D) 1).filter
    (fun z => D.Coprime z.1 ∧ D.Coprime z.2)
  have hsum : (∑ z ∈ P, F (D * z.1) (D * z.2)) =
      ∑ z ∈ quadraticGcdPairs (N / D) 1,
        if D.Coprime z.1 ∧ D.Coprime z.2 then F (D * z.1) (D * z.2) else 0 := by
    exact Finset.sum_filter _ _
  rw [← hsum]
  symm
  apply Finset.sum_bij (fun z _ => (D * z.1, D * z.2))
  · intro z hz
    obtain ⟨hz, hcop⟩ := Finset.mem_filter.mp hz
    obtain ⟨hz, hg⟩ := Finset.mem_filter.mp hz
    obtain ⟨h₁, h₂⟩ := Finset.mem_product.mp hz
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_product.mpr ⟨
      (mem_oddSquarefreeRange_mul hD hDo).mpr ⟨h₁, hcop.1⟩,
      (mem_oddSquarefreeRange_mul hD hDo).mpr ⟨h₂, hcop.2⟩⟩, ?_⟩
    simp only [Nat.gcd_mul_left, hg, mul_one]
  · intro z _ y _ heq
    apply Prod.ext
    · have hh := congrArg Prod.fst heq
      exact mul_left_cancel₀ hD.ne_zero hh
    · have hh := congrArg Prod.snd heq
      exact mul_left_cancel₀ hD.ne_zero hh
  · intro z hz
    obtain ⟨hz, hg⟩ := Finset.mem_filter.mp hz
    obtain ⟨h₁, h₂⟩ := Finset.mem_product.mp hz
    have hd₁ : D ∣ z.1 := hg ▸ Nat.gcd_dvd_left z.1 z.2
    have hd₂ : D ∣ z.2 := hg ▸ Nat.gcd_dvd_right z.1 z.2
    have he₁ : D * (z.1 / D) = z.1 := Nat.mul_div_cancel' hd₁
    have he₂ : D * (z.2 / D) = z.2 := Nat.mul_div_cancel' hd₂
    have hr₁ := (mem_oddSquarefreeRange_mul hD hDo).mp (he₁ ▸ h₁)
    have hr₂ := (mem_oddSquarefreeRange_mul hD hDo).mp (he₂ ▸ h₂)
    refine ⟨(z.1 / D, z.2 / D), ?_, Prod.ext he₁ he₂⟩
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hr₁.1, hr₂.1⟩, ?_⟩,
      hr₁.2, hr₂.2⟩
    have hc := Nat.coprime_div_gcd_div_gcd
      (Nat.gcd_pos_of_pos_left z.2 (Finset.mem_Icc.mp (Finset.mem_filter.mp h₁).1).1)
    rwa [hg] at hc
  · intro _ _
    rfl

 theorem quadraticPairKernel_mul_coprime {D a b : ℕ} (hD : D ≠ 0)
    (hab : a.Coprime b) : quadraticPairKernel (D * a) (D * b) = a * b := by
  have hg : (D * a).gcd (D * b) = D := by simp [Nat.gcd_mul_left, hab.gcd_eq_one]
  rw [quadraticPairKernel, hg]
  simp only [Nat.mul_div_right _ (Nat.pos_of_ne_zero hD)]

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Quadratic/QuadraticTotientKernel.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped Classical BigOperators ComplexConjugate

noncomputable def quadraticTotientKernelSum (N D : ℕ) (b : ℕ → ℂ) (m : ℤ) : ℂ :=
  ∑ z ∈ quadraticGcdPairs N D, b z.1 * conj (b z.2) *
    ((Nat.totient (quadraticPairKernel z.1 z.2) : ℂ) / quadraticPairKernel z.1 z.2) *
    (jacobiSym m (quadraticPairKernel z.1 z.2) : ℂ)

noncomputable def quadraticTotientCoeff (D s : ℕ) (b : ℕ → ℂ) (n : ℕ) : ℂ :=
  if D.Coprime n ∧ s.Coprime n then (Nat.totient n : ℂ) / n * b (D * n) else 0

 theorem quadratic_totient_kernel_reduction {N D : ℕ} (hD : Squarefree D) (hDo : Odd D)
    (b : ℕ → ℂ) (s : ℕ) (r : ℤ) :
    quadraticTotientKernelSum N D b ((s : ℤ) ^ 2 * r) =
      quadraticGcdKernelSum (N / D) 1 (quadraticTotientCoeff D s b) r := by
  unfold quadraticTotientKernelSum
  have hr := quadratic_gcd_pair_reindex (N := N) hD hDo (fun a c =>
    b a * conj (b c) * ((Nat.totient (quadraticPairKernel a c) : ℂ) / quadraticPairKernel a c) *
      (jacobiSym ((s : ℤ) ^ 2 * r) (quadraticPairKernel a c) : ℂ))
  rw [hr]
  apply Finset.sum_congr rfl
  intro z hz
  obtain ⟨hz, hg⟩ := Finset.mem_filter.mp hz
  obtain ⟨ha, hb⟩ := Finset.mem_product.mp hz
  have hsa := (Finset.mem_filter.mp ha).2.2
  have hsb := (Finset.mem_filter.mp hb).2.2
  have hab : z.1.Coprime z.2 := hg
  have hk : quadraticPairKernel z.1 z.2 = z.1 * z.2 := by
    simp only [quadraticPairKernel, hg, Nat.div_one]
  rw [quadraticPairKernel_mul_coprime hD.ne_zero hab, hk,
    jacobi_square_mul s r (mul_ne_zero hsa.ne_zero hsb.ne_zero)]
  have ht : ((z.1 * z.2).totient : ℂ) / (z.1 * z.2 : ℕ) =
      ((z.1.totient : ℂ) / z.1) * ((z.2.totient : ℂ) / z.2) := by
    rw [Nat.totient_mul hab]
    push_cast
    exact div_mul_div_comm _ _ _ _ |>.symm
  rw [ht]
  by_cases hDa : D.Coprime z.1 <;> by_cases hDb : D.Coprime z.2 <;>
    by_cases hta : s.Coprime z.1 <;> by_cases htb : s.Coprime z.2 <;>
    simp [quadraticTotientCoeff, hDa, hDb, hta, htb, Nat.coprime_mul_iff_right,
      mul_assoc, mul_left_comm, mul_comm]
  rw [ite_eq_left (And.intro hDa hDb), ite_eq_left (And.intro hta htb),
    ite_eq_left (And.intro hDa hta), ite_eq_left (And.intro hDb htb)]
  simp only [map_mul, map_div₀, map_natCast]
  ring

 theorem quadraticTotientCoeff_norm_le (D s : ℕ) (b : ℕ → ℂ) (n : ℕ) :
    ‖quadraticTotientCoeff D s b n‖ ≤ ‖b (D * n)‖ := by
  unfold quadraticTotientCoeff
  split_ifs
  · rw [norm_mul, norm_div, Complex.norm_natCast, Complex.norm_natCast]
    have hratio : (n.totient : ℝ) / n ≤ 1 := by
      by_cases hn : n = 0
      · simp [hn]
      · exact (div_le_one (by exact_mod_cast Nat.pos_of_ne_zero hn)).mpr
          (by exact_mod_cast Nat.totient_le n)
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hratio (norm_nonneg _)
  · simp

 theorem quadraticTotientCoeff_energy_le {D N : ℕ} (hD : Squarefree D) (hDo : Odd D)
    (s : ℕ) (b : ℕ → ℂ) :
    quadraticSieveEnergy (N / D) (quadraticTotientCoeff D s b) ≤ quadraticSieveEnergy N b := by
  have hh : quadraticSieveEnergy (N / D) (quadraticTotientCoeff D s b) ≤
      quadraticSieveEnergy (N / D) (quadraticDivisibilityCoeff D b) := by
    apply Finset.sum_le_sum
    intro n _
    by_cases hc : D.Coprime n
    · rw [quadraticDivisibilityCoeff, ite_eq_left hc]
      have hn := quadraticTotientCoeff_norm_le D s b n
      exact
        (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hn
    · simp [quadraticTotientCoeff, quadraticDivisibilityCoeff, hc]
  apply hh.trans
  rw [quadraticSieveEnergy_divisibility D N hD hDo]
  apply Finset.sum_le_sum
  intro n _
  dsimp only
  split_ifs <;> simp

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Quadratic/QuadraticMainComparison.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped Classical BigOperators

 theorem quadratic_totient_kernel_sum_bound (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ H N D : ℕ, Squarefree D → Odd D → ∀ T : ℝ, 0 ≤ T →
      QuadraticSieveBound H N T → ∀ b : ℕ → ℂ, ∀ s : ℕ,
      (∑ r ∈ oddSquarefreeRange H,
        ‖quadraticTotientKernelSum N D b ((s ^ 2 * r : ℕ) : ℤ)‖) ≤
        C * T * (N : ℝ) ^ ε * quadraticSieveEnergy N b := by
  obtain ⟨C, hC, hc⟩ := quadratic_coprime_bilinear_epsilon ε hε
  refine ⟨C, hC, ?_⟩
  intro H N D hD hDo T hT h b s
  have hr : (∑ r ∈ oddSquarefreeRange H,
      ‖quadraticTotientKernelSum N D b ((s ^ 2 * r : ℕ) : ℤ)‖) =
      ∑ r ∈ oddSquarefreeRange H,
        ‖quadraticGcdKernelSum (N / D) 1 (quadraticTotientCoeff D s b) r‖ := by
    apply Finset.sum_congr rfl
    intro r _
    congr 1
    simpa only [Nat.cast_mul, Nat.cast_pow] using
      quadratic_totient_kernel_reduction hD hDo b s (r : ℤ)
  rw [hr]
  apply (hc H (N / D) T hT (h.mono_second (Nat.div_le_self N D)) _).trans
  apply mul_le_mul
  · apply mul_le_mul_of_nonneg_left _ (by positivity : 0 ≤ C * T)
    exact Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast Nat.div_le_self N D) hε.le
  · exact quadraticTotientCoeff_energy_le hD hDo s b
  · exact Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  · positivity

noncomputable def quadraticMainDifference (N D K : ℕ) (b : ℕ → ℂ) : ℂ :=
  ∑ w ∈ Finset.Icc 1 (K * D ^ 2), (quadraticMainGamma D K w : ℂ) *
    (quadraticTotientKernelSum N D b w / (Real.sqrt (w : ℝ) : ℂ))


theorem quadratic_main_comparison (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ N D K : ℕ, Squarefree D → Odd D → 0 < K →
      ∀ T : ℝ, 0 ≤ T → QuadraticSieveBound (K * D ^ 2) N T → ∀ b : ℕ → ℂ,
      ‖quadraticMainDifference N D K b‖ ≤
        C * ((K * D ^ 2 : ℕ) : ℝ) ^ ε * (N : ℝ) ^ ε * (D : ℝ) ^ ε /
          Real.sqrt (K : ℝ) * T * quadraticSieveEnergy N b := by
  obtain ⟨C₁, hC₁, hc₁⟩ := quadraticMainGamma_weighted_sum_bound ε hε
  obtain ⟨C₂, hC₂, hc₂⟩ := quadratic_totient_kernel_sum_bound ε hε
  obtain ⟨C₃, hC₃, hc₃⟩ := quadratic_divisor_bound ε hε
  refine ⟨C₁ * C₂ * C₃, by positivity, ?_⟩
  intro N D K hD hDo hK T hT h b
  have hs : (∑ s ∈ D.divisors, ∑ r ∈ oddSquarefreeRange (K * D ^ 2),
      ‖quadraticTotientKernelSum N D b ((s ^ 2 * r : ℕ) : ℤ)‖) ≤
      (D.divisors.card : ℝ) * (C₂ * T * (N : ℝ) ^ ε * quadraticSieveEnergy N b) := by
    calc
      _ ≤ ∑ _s ∈ D.divisors,
          C₂ * T * (N : ℝ) ^ ε * quadraticSieveEnergy N b :=
        Finset.sum_le_sum (fun s _ => hc₂ _ _ _ hD hDo T hT h b s)
      _ = _ := by simp
  have he : 0 ≤ quadraticSieveEnergy N b := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hs' := hs.trans (mul_le_mul_of_nonneg_right (hc₃ D hD.ne_zero)
    (by positivity : 0 ≤ C₂ * T * (N : ℝ) ^ ε * quadraticSieveEnergy N b))
  have hw := hc₁ D K hD hDo hK (fun w => quadraticTotientKernelSum N D b w)
  have hh := hw.trans (mul_le_mul_of_nonneg_left hs'
    (by positivity : 0 ≤ C₁ * ((K * D ^ 2 : ℕ) : ℝ) ^ ε / Real.sqrt (K : ℝ)))
  change ‖quadraticMainDifference N D K b‖ ≤ _ at hh
  convert hh using 1
  ring

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Quadratic/QuadraticRootCharacter.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped Classical BigOperators

noncomputable def quadraticRootCharacter (q w : ℕ) : ℂ :=
  (jacobiSym (w : ℤ) q : ℂ) / (Real.sqrt (w : ℝ) : ℂ)

 theorem quadraticRootCharacter_mul (q a b : ℕ) :
    quadraticRootCharacter q (a * b) = quadraticRootCharacter q a * quadraticRootCharacter q b := by
  unfold quadraticRootCharacter
  simp only [Nat.cast_mul, jacobiSym.mul_left, Int.cast_mul,
    Real.sqrt_mul (Nat.cast_nonneg a), Complex.ofReal_mul]
  exact (div_mul_div_comm _ _ _ _).symm

 theorem quadraticRootCharacter_square {D q u : ℕ} (hDq : D.Coprime q) (hu : u ∣ D) :
    quadraticRootCharacter q (u ^ 2) = (1 : ℂ) / u := by
  have hc : (u : ℤ).gcd q = 1 := hDq.of_dvd_left hu
  unfold quadraticRootCharacter
  simp only [Nat.cast_pow, jacobiSym.sq_one' hc, Int.cast_one,
    Real.sqrt_sq (Nat.cast_nonneg u), Complex.ofReal_natCast]

 theorem quadratic_root_square_moebius {D q : ℕ} (hD : D ≠ 0) (hDq : D.Coprime q) :
    (∑ u ∈ D.divisors, (ArithmeticFunction.moebius u : ℂ) * quadraticRootCharacter q (u ^ 2)) =
      (D.totient : ℂ) / D := by
  have hh := congrArg (fun x : ℝ => (x : ℂ)) (quadratic_totient_moebius D hD)
  push_cast at hh
  convert hh using 1
  apply Finset.sum_congr rfl
  intro u hu
  rw [quadraticRootCharacter_square hDq (Nat.dvd_of_mem_divisors hu), mul_one_div]

 theorem quadratic_root_main_identity {D K q : ℕ} (hD : D ≠ 0) (hDq : D.Coprime q) :
    (∑ w ∈ Finset.Icc 1 (K * D ^ 2),
      (quadraticMainGamma D K w : ℂ) * quadraticRootCharacter q w) =
      (∑ e ∈ D.divisors, (ArithmeticFunction.moebius e : ℂ) * quadraticRootCharacter q e) *
        (∑ b ∈ oddSquarefreeRange K, quadraticRootCharacter q b) -
      ((D.totient : ℂ) / D) *
        ∑ v ∈ (oddSquarefreeRange K).filter (D.Coprime ·), quadraticRootCharacter q v := by
  rw [quadraticMainGamma_functional (Nat.pos_of_ne_zero hD)]
  simp_rw [quadraticRootCharacter_mul, ← Finset.mul_sum, ← mul_assoc]
  rw [← Finset.sum_mul, ← Finset.sum_mul, quadratic_root_square_moebius hD hDq]

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Quadratic/QuadraticOriginalMainTerms.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped Classical BigOperators ComplexConjugate

noncomputable def quadraticFirstMain (N D K : ℕ) (b : ℕ → ℂ) : ℂ :=
  ∑ z ∈ quadraticGcdPairs N D,
    b z.1 * conj (b z.2) *
      ((Nat.totient (quadraticPairKernel z.1 z.2) : ℂ) / quadraticPairKernel z.1 z.2) *
      ((∑ e ∈ D.divisors, (ArithmeticFunction.moebius e : ℂ) *
        quadraticRootCharacter (quadraticPairKernel z.1 z.2) e) *
        ∑ v ∈ oddSquarefreeRange K, quadraticRootCharacter (quadraticPairKernel z.1 z.2) v)

noncomputable def quadraticSecondMain (N D K : ℕ) (b : ℕ → ℂ) : ℂ :=
  ∑ z ∈ quadraticGcdPairs N D,
    b z.1 * conj (b z.2) *
      ((Nat.totient (quadraticPairKernel z.1 z.2 * D) : ℂ) / (quadraticPairKernel z.1 z.2 * D)) *
        ∑ v ∈ (oddSquarefreeRange K).filter (D.Coprime ·),
          quadraticRootCharacter (quadraticPairKernel z.1 z.2) v

 theorem quadratic_original_main_difference {N D K : ℕ} (hD : D ≠ 0) (b : ℕ → ℂ) :
    quadraticFirstMain N D K b - quadraticSecondMain N D K b =
      quadraticMainDifference N D K b := by
  symm
  let c : ℕ × ℕ → ℂ := fun z => b z.1 * conj (b z.2) *
    ((Nat.totient (quadraticPairKernel z.1 z.2) : ℂ) / quadraticPairKernel z.1 z.2)
  have hexpand : quadraticMainDifference N D K b =
      ∑ w ∈ Finset.Icc 1 (K * D ^ 2), ∑ z ∈ quadraticGcdPairs N D,
        c z * ((quadraticMainGamma D K w : ℂ) * quadraticRootCharacter
          (quadraticPairKernel z.1 z.2) w) := by
    unfold quadraticMainDifference quadraticTotientKernelSum
    apply Finset.sum_congr rfl
    intro w _
    rw [Finset.sum_div, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro z _
    dsimp only [c, quadraticRootCharacter]
    ring
  rw [hexpand, Finset.sum_comm]
  unfold quadraticFirstMain quadraticSecondMain
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro z hz
  obtain ⟨hz, hg⟩ := Finset.mem_filter.mp hz
  obtain ⟨h₁, h₂⟩ := Finset.mem_product.mp hz
  have hDq := quadraticPairKernel_coprime_gcd
    (Finset.mem_filter.mp h₁).2.2 (Finset.mem_filter.mp h₂).2.2
  rw [hg] at hDq
  rw [← Finset.mul_sum, quadratic_root_main_identity hD hDq]
  have ht : ((quadraticPairKernel z.1 z.2 * D).totient : ℂ) /
      (quadraticPairKernel z.1 z.2 * D : ℕ) =
      ((Nat.totient (quadraticPairKernel z.1 z.2) : ℂ) / quadraticPairKernel z.1 z.2) *
        ((D.totient : ℂ) / D) := by
    rw [Nat.totient_mul hDq.symm]
    push_cast
    exact (div_mul_div_comm _ _ _ _).symm
  simp only [Nat.cast_mul] at ht
  rw [ht]
  dsimp only [c]
  ring

 theorem quadratic_original_main_comparison (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ N D K : ℕ, Squarefree D → Odd D → 0 < K →
      ∀ T : ℝ, 0 ≤ T → QuadraticSieveBound (K * D ^ 2) N T → ∀ b : ℕ → ℂ,
      ‖quadraticFirstMain N D K b - quadraticSecondMain N D K b‖ ≤
        C * ((K * D ^ 2 : ℕ) : ℝ) ^ ε * (N : ℝ) ^ ε * (D : ℝ) ^ ε /
          Real.sqrt (K : ℝ) * T * quadraticSieveEnergy N b := by
  obtain ⟨C, hC, hc⟩ := quadratic_main_comparison ε hε
  refine ⟨C, hC, ?_⟩
  intro N D K hD hDo hK T hT h b
  rw [quadratic_original_main_difference hD.ne_zero]
  exact hc N D K hD hDo hK T hT h b

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Quadratic/QuadraticSmallKernelMain.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open MeasureTheory Set
open scoped Classical BigOperators ComplexConjugate SchwartzMap

theorem quadratic_small_main_factor {M : ℝ} {q D b : ℕ}
    (hM : 0 < M) (hq : Odd q) (hD : Odd D) (_hb : 0 < b) (I : ℂ) :
    (quadraticSmallScale M b : ℂ) *
      (((2 * (q * D)).totient : ℂ) / (2 * (q * D) : ℕ)) * I =
        ((Real.sqrt M : ℂ) / 2 * I) * (((q * D).totient : ℂ) / (q * D : ℕ)) /
          (Real.sqrt b : ℂ) := by
  rw [Nat.totient_two_mul_of_odd (hq.mul hD)]
  unfold quadraticSmallScale
  rw [Real.sqrt_div hM.le, Complex.ofReal_div]
  push_cast
  ring

noncomputable def quadraticSmallTransformedMain (M : ℝ) (N D K : ℕ)
    (ρ : 𝓢(ℝ, ℂ)) (v : ℕ → ℂ) : ℂ :=
  ∑ z ∈ quadraticGcdPairs N D, v z.1 * conj (v z.2) *
    ∑ b ∈ (oddSquarefreeRange K).filter (D.Coprime ·),
      (quadraticSmallScale M b : ℂ) *
        (((2 * (quadraticPairKernel z.1 z.2 * D)).totient : ℂ) /
          (2 * (quadraticPairKernel z.1 z.2 * D) : ℕ)) *
        (∫ x in Ioi (0 : ℝ), ρ (x ^ 2)) * (jacobiSym b (quadraticPairKernel z.1 z.2) : ℂ)

theorem quadratic_small_transformed_main {M : ℝ} (hM : 0 < M)
    (N D K : ℕ) (hD : Odd D) (ρ : 𝓢(ℝ, ℂ)) (v : ℕ → ℂ) :
    quadraticSmallTransformedMain M N D K ρ v =
      ((Real.sqrt M : ℂ) / 2 * (∫ x in Ioi (0 : ℝ), ρ (x ^ 2))) *
        quadraticSecondMain N D K v := by
  unfold quadraticSmallTransformedMain quadraticSecondMain
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro z hz
  obtain ⟨hz, _⟩ := Finset.mem_filter.mp hz
  obtain ⟨hs, ht⟩ := Finset.mem_product.mp hz
  have hq := quadraticPairKernel_odd (Finset.mem_filter.mp hs).2.1 (Finset.mem_filter.mp ht).2.1
  rw [Finset.mul_sum]
  simp_rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b hb
  have hb₀ : 0 < b :=
    (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hb).1).1).1
  rw [quadratic_small_main_factor hM hq hD hb₀]
  unfold quadraticRootCharacter
  push_cast
  ring

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Quadratic/QuadraticSmallMomentMain.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open MeasureTheory Set
open scoped Classical BigOperators ComplexConjugate FourierTransform

noncomputable def quadraticSmallPairCorrection (M J : ℝ) (q b : ℕ) : ℂ :=
  let X := quadraticSmallScale M b
  let U := quadraticSecondLower X J
  let V := quadraticSecondUpper X J
  show ℂ from
  -(X : ℂ) * (∫ x in Ioi (0 : ℝ), quadraticSieveWeight (x ^ 2)) *
    (∑ d ∈ q.divisors.filter (fun d : ℕ => V < (d : ℝ)), (ArithmeticFunction.moebius d : ℂ) / d) +
  (X : ℂ) / 2 *
    (∑ d ∈ q.divisors.filter (fun d : ℕ => U < (d : ℝ) ∧ (d : ℝ) ≤ V),
      ((ArithmeticFunction.moebius d : ℂ) / d) *
        quadraticLatticeWindow (𝓕 (quadraticSmallSquareTest quadraticSieveWeight))
          (X / d) (quadraticSecondWindow J))

theorem quadratic_small_pair_core (M J : ℝ) (q b : ℕ) :
    quadraticSmallDyadicCore quadraticSieveWeight M b J q b =
      (quadraticSmallScale M b : ℂ) * ((q.totient : ℂ) / q) *
        (∫ x in Ioi (0 : ℝ), quadraticSieveWeight (x ^ 2)) +
      quadraticSmallPairCorrection M J q b := by
  unfold quadraticSmallDyadicCore quadraticSmallPoissonCore quadraticSmallPairCorrection
  dsimp only
  simp only [quadraticSmallScale]
  ring_nf

noncomputable def quadraticSmallMomentCorrections (M N K : ℕ) (J : ℝ) (v : ℕ → ℂ) : ℂ :=
  ∑ D ∈ Finset.Icc 1 N, ∑ z ∈ quadraticGcdPairs N D,
    v z.1 * conj (v z.2) * ∑ b ∈ (oddSquarefreeRange K).filter (D.Coprime ·),
      (jacobiSym b (quadraticPairKernel z.1 z.2) : ℂ) *
        quadraticSmallPairCorrection M J (2 * (quadraticPairKernel z.1 z.2 * D)) b

theorem quadratic_small_moment_core_decomposition (M N K : ℕ) (J : ℝ) (v : ℕ → ℂ) :
    quadraticSmallMomentCore M N K J v =
      (∑ D ∈ Finset.Icc 1 N, quadraticSmallTransformedMain M N D K quadraticSieveWeight v) +
        quadraticSmallMomentCorrections M N K J v := by
  unfold quadraticSmallMomentCore quadraticSmallMomentCorrections quadraticSmallTransformedMain
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro D _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro z _
  rw [← mul_add, ← Finset.sum_add_distrib]
  apply congrArg (fun x => v z.1 * conj (v z.2) * x)
  apply Finset.sum_congr rfl
  intro b _
  rw [quadratic_small_pair_core]
  ring

theorem quadraticGcdPairs_empty_of_not_odd (N D : ℕ) (hD : ¬ Odd D) :
    quadraticGcdPairs N D = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro z hz
  obtain ⟨hz, hg⟩ := Finset.mem_filter.mp hz
  have hs := (Finset.mem_product.mp hz).1
  have ho := (Finset.mem_filter.mp hs).2.1
  apply hD
  rw [← hg]
  exact ho.of_dvd_nat (Nat.gcd_dvd_left z.1 z.2)

theorem quadratic_small_moment_original_main {M : ℕ} (hM : 0 < M)
    (N K : ℕ) (J : ℝ) (v : ℕ → ℂ) :
    quadraticSmallMomentCore M N K J v =
      ((Real.sqrt M : ℂ) / 2 * (∫ x in Ioi (0 : ℝ), quadraticSieveWeight (x ^ 2))) *
        (∑ D ∈ Finset.Icc 1 N, quadraticSecondMain N D K v) +
          quadraticSmallMomentCorrections M N K J v := by
  rw [quadratic_small_moment_core_decomposition, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro D _
  by_cases hD : Odd D
  · exact quadratic_small_transformed_main (by exact_mod_cast hM) N D K hD quadraticSieveWeight v
  · have he := quadraticGcdPairs_empty_of_not_odd N D hD
    simp only [quadraticSmallTransformedMain, quadraticSecondMain, he, Finset.sum_empty, mul_zero]

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Quadratic/QuadraticExtraDivisors.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped Classical BigOperators

theorem quadratic_extra_divisor_reindex (N E : ℕ) (hE : 0 < E)
    (F : ℕ → ℕ → ℕ → ℂ) :
    (∑ s ∈ oddSquarefreeRange (2 * N), ∑ t ∈ oddSquarefreeRange (2 * N),
      if s.Coprime t then
        if E.Coprime (s * t) then ∑ d ∈ (E * (s * t)).divisors, F s t d else 0
      else 0) =
    ∑ e ∈ E.divisors, ∑ f ∈ Finset.Icc 1 ((2 * N) ^ 2),
      ∑ s ∈ oddSquarefreeRange (2 * N), ∑ t ∈ oddSquarefreeRange (2 * N),
        if s.Coprime t ∧ f ∣ s * t then
          if E.Coprime (s * t) then F s t (e * f) else 0
        else 0 := by
  have hlocal (s : ℕ) (hs : s ∈ oddSquarefreeRange (2 * N))
      (t : ℕ) (ht : t ∈ oddSquarefreeRange (2 * N)) :
      (if s.Coprime t then
        if E.Coprime (s * t) then ∑ d ∈ (E * (s * t)).divisors, F s t d else 0
       else 0) =
      ∑ e ∈ E.divisors, if s.Coprime t then
        ∑ f ∈ (s * t).divisors, if E.Coprime (s * t) then F s t (e * f) else 0
      else 0 := by
    have hst : 0 < s * t := Nat.mul_pos
      (Finset.mem_Icc.mp (Finset.mem_filter.mp hs).1).1
      (Finset.mem_Icc.mp (Finset.mem_filter.mp ht).1).1
    by_cases hc : s.Coprime t
    · simp only [ite_eq_left hc]
      by_cases he : E.Coprime (s * t)
      · simp only [ite_eq_left he]
        exact quadratic_coprime_divisor_sum hE hst he (F s t)
      · simp only [ite_eq_right he, Finset.sum_const_zero]
    · simp only [ite_eq_right hc, Finset.sum_const_zero]
  calc
    _ = ∑ s ∈ oddSquarefreeRange (2 * N), ∑ t ∈ oddSquarefreeRange (2 * N),
        ∑ e ∈ E.divisors, if s.Coprime t then
          ∑ f ∈ (s * t).divisors, if E.Coprime (s * t) then F s t (e * f) else 0
        else 0 := by
      exact Finset.sum_congr rfl (fun s hs => Finset.sum_congr rfl (fun t ht => hlocal s hs t ht))
    _ = ∑ e ∈ E.divisors,
        ∑ s ∈ oddSquarefreeRange (2 * N), ∑ t ∈ oddSquarefreeRange (2 * N),
          if s.Coprime t then
            ∑ f ∈ (s * t).divisors, if E.Coprime (s * t) then F s t (e * f) else 0
          else 0 := by
      conv_lhs =>
        arg 2
        ext s
        rw [Finset.sum_comm]
      rw [Finset.sum_comm]
    _ = _ := Finset.sum_congr rfl (fun e _ => quadratic_coprime_divisor_reindex N
      (fun s t f => if E.Coprime (s * t) then F s t (e * f) else 0))

end Ostmann

end OAI

end
