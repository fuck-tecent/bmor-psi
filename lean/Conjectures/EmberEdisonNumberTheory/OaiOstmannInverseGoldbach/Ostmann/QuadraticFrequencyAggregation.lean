import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.FixedPivotTopSupport
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.SparseNumericalContradiction
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.QuadraticSieveDuality
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.SquarefreeFrequencyRectangle
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.SquareCharacterMass
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.QuadraticDivisorDyadicPartition

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Quadratic/QuadraticResidueDecomposition.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators SchwartzMap

theorem stdAddChar_nat_ratio {q : ℕ} [NeZero q] (n : ℕ) :
    ZMod.stdAddChar (n : ZMod q) = realAdditivePhase ((n : ℝ) / q) := by
  rw [← Int.cast_natCast, ZMod.stdAddChar_coe]
  unfold realAdditivePhase
  congr 1
  push_cast
  ring

theorem quadratic_phase_integer_part {q : ℕ} [NeZero q] (h₀ s v w : ℕ) (θ : ℝ) :
    realAdditivePhase (((h₀ : ℝ) + θ) * v * (w : ℝ) ^ 2 / q) ^ s =
      ZMod.stdAddChar (((h₀ * s * v : ℕ) : ZMod q) * (w : ZMod q) ^ 2) *
        realAdditivePhase (θ * s * v * (w : ℝ) ^ 2 / q) := by
  rw [original_quadratic_real_phase]
  have he : ((h₀ : ℝ) + θ) * s * v * (w : ℝ) ^ 2 / q =
      (h₀ : ℝ) * s * v * (w : ℝ) ^ 2 / q + θ * s * v * (w : ℝ) ^ 2 / q := by ring
  rw [he, realAdditivePhase_add]
  have hs := stdAddChar_nat_ratio (q := q) (h₀ * s * v * w ^ 2)
  push_cast at hs
  push_cast
  rw [hs]

noncomputable def quadraticResidueAmplitude {q : ℕ} [NeZero q]
    (g : ZMod q → ℂ) (a : ZMod q) (h₀ s v : ℕ) (r : ZMod q) : ℂ :=
  g (a * r ^ 2 * (s : ZMod q)) * ZMod.stdAddChar (((h₀ * s * v : ℕ) : ZMod q) * r ^ 2)

noncomputable def quadraticResidueWave {q : ℕ} (θ : ℝ) (Φ : 𝓢(ℝ, ℂ))
    (R : ℝ) (s v w : ℕ) : ℂ :=
  realAdditivePhase (θ * s * v * (w : ℝ) ^ 2 / q) *
    Φ ((s : ℝ) * v * (w : ℝ) ^ 2 / (R * q))

theorem quadraticDensityTerm_residue_factor {q : ℕ} [NeZero q]
    (g : ZMod q → ℂ) (a : ZMod q) (h₀ s v w : ℕ) (θ R : ℝ) (Φ : 𝓢(ℝ, ℂ)) :
    quadraticDensityTerm g a ((h₀ : ℝ) + θ) Φ R v s w =
      quadraticResidueAmplitude g a h₀ s v (w : ZMod q) *
        quadraticResidueWave (q := q) θ Φ R s v w := by
  rw [quadraticDensityTerm, quadratic_phase_integer_part]
  simp only [quadraticResidueAmplitude, quadraticResidueWave]
  ring

theorem quadraticResidueAmplitude_norm {q : ℕ} [NeZero q]
    (g : ZMod q → ℂ) (a : ZMod q) (h₀ s v : ℕ) (r : ZMod q) :
    ‖quadraticResidueAmplitude g a h₀ s v r‖ = ‖g (a * r ^ 2 * (s : ZMod q))‖ := by
  simp only [quadraticResidueAmplitude, norm_mul, ZMod.stdAddChar_apply, Circle.norm_coe, mul_one]

theorem sum_by_zmod_residues {q : ℕ} [NeZero q] (W : Finset ℕ) (f : ℕ → ℂ) :
    (∑ w ∈ W, f w) = ∑ r : ZMod q, ∑ w ∈ W.filter (fun w : ℕ => (w : ZMod q) = r), f w := by
  classical
  simp only [Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro w _
  simp

theorem quadraticDensitySum_residue_decomposition {q : ℕ} [NeZero q]
    (g : ZMod q → ℂ) (W : Finset ℕ) (a : ZMod q) (h₀ s v : ℕ)
    (θ R : ℝ) (Φ : 𝓢(ℝ, ℂ)) :
    quadraticDensitySum g W a ((h₀ : ℝ) + θ) Φ R v s =
      (Real.sqrt (R * q / ((s : ℝ) * v)) : ℂ)⁻¹ *
        ∑ r : ZMod q, quadraticResidueAmplitude g a h₀ s v r *
          ∑ w ∈ W.filter (fun w : ℕ => (w : ZMod q) = r), quadraticResidueWave (q := q) θ Φ R s v w := by
  rw [quadraticDensitySum, sum_by_zmod_residues (q := q)]
  congr 1
  apply Finset.sum_congr rfl
  intro r _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro w hw
  have hwr := (Finset.mem_filter.mp hw).2
  rw [quadraticDensityTerm_residue_factor, hwr]

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Quadratic/QuadraticFrequencyTerm.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators SchwartzMap

noncomputable def quadraticFrequencyTerm {q : ℕ} [NeZero q]
    (g : ZMod q → ℂ) (a : ZMod q) (θ : ℝ) (Φ : 𝓢(ℝ, ℂ)) (R : ℝ) (u : ℕ) : ℂ :=
  g (a * (u : ZMod q)) * realAdditivePhase (θ * u / q) * Φ ((u : ℝ) / (R * q))

theorem quadraticFrequencyTerm_at_square {q : ℕ} [NeZero q]
    (g : ZMod q → ℂ) (a : ZMod q) (θ : ℝ) (Φ : 𝓢(ℝ, ℂ))
    (R : ℝ) (s v w : ℕ) :
    quadraticFrequencyTerm g a θ Φ R (s * v * w ^ 2) =
      quadraticDensityTerm g (a * (v : ZMod q)) θ Φ R v s w := by
  unfold quadraticFrequencyTerm quadraticDensityTerm
  rw [← realAdditivePhase_nat_mul]
  have hg : a * ((s * v * w ^ 2 : ℕ) : ZMod q) =
      a * (v : ZMod q) * (w : ZMod q) ^ 2 * (s : ZMod q) := by push_cast; ring
  have he : θ * ((s * v * w ^ 2 : ℕ) : ℝ) / q =
      (s : ℝ) * (θ * v * (w : ℝ) ^ 2 / q) := by push_cast; ring
  have hw : ((s * v * w ^ 2 : ℕ) : ℝ) / (R * q) =
      (s : ℝ) * v * (w : ℝ) ^ 2 / (R * q) := by push_cast; ring
  rw [hg, he, hw]

theorem quadraticFrequencyTerm_zero_above {q : ℕ} [NeZero q]
    (g : ZMod q → ℂ) (a : ZMod q) (θ : ℝ) (Φ : 𝓢(ℝ, ℂ))
    (R H : ℝ) (N u : ℕ) (hR : 0 < R)
    (hN : H * R * q ≤ N) (hu : N < u)
    (hΦ : ∀ x : ℝ, H < x → Φ x = 0) :
    quadraticFrequencyTerm g a θ Φ R u = 0 := by
  have hqR : (0 : ℝ) < q := by exact_mod_cast NeZero.pos q
  have hnu : (N : ℝ) < u := by exact_mod_cast hu
  have harg : H < (u : ℝ) / (R * q) := by
    apply (lt_div_iff₀ (mul_pos hR hqR)).mpr
    nlinarith
  simp only [quadraticFrequencyTerm, hΦ _ harg, mul_zero]

theorem quadratic_frequency_normalizer (q s v : ℕ) (R : ℝ)
    (hq : 0 < q) (hs : 0 < s) (hv : 0 < v) (hR : 0 < R) :
    (Real.sqrt (R * q) : ℂ)⁻¹ =
      (Real.sqrt (s : ℝ) : ℂ)⁻¹ * (Real.sqrt (v : ℝ) : ℂ)⁻¹ *
        (Real.sqrt (R * q / ((s : ℝ) * v)) : ℂ)⁻¹ := by
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hsR : (0 : ℝ) < s := by exact_mod_cast hs
  have hvR : (0 : ℝ) < v := by exact_mod_cast hv
  have hsC : (Real.sqrt (s : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr hsR).ne'
  have hvC : (Real.sqrt (v : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr hvR).ne'
  have hRC : (Real.sqrt (R * q) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (mul_pos hR hqR)).ne'
  rw [Real.sqrt_div (by positivity), Real.sqrt_mul hsR.le]
  push_cast
  field_simp

theorem positiveQuadraticMultiples_eq_frequency_cutoff {q : ℕ} [NeZero q]
    (g : ZMod q → ℂ) (a : ZMod q) (θ : ℝ) (Φ : 𝓢(ℝ, ℂ))
    (R H : ℝ) (s v P N : ℕ) (hR : 0 < R) (_hH : 0 ≤ H)
    (hs : 0 < s) (hv : 0 < v) (hP : 0 < P) (hN : 1 ≤ N)
    (hcut : H * R * q ≤ N) (hΦ : ∀ x : ℝ, H < x → Φ x = 0) :
    positiveQuadraticMultiples g (a * (v : ZMod q)) θ Φ R v s P =
      (Real.sqrt (R * q / ((s : ℝ) * v)) : ℂ)⁻¹ *
        ∑ w ∈ (Finset.Icc 1 N).filter (fun w => P ∣ w),
          quadraticFrequencyTerm g a θ Φ R (s * v * w ^ 2) := by
  classical
  have hvR : (0 : ℝ) < v := by exact_mod_cast hv
  rw [positiveQuadraticMultiples_eq_cutoff g (a * (v : ZMod q)) θ Φ R v H s P hP hR hvR hs hΦ]
  congr 1
  have hqR : (0 : ℝ) < q := by exact_mod_cast NeZero.pos q
  have hsR : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have hvR' : (1 : ℝ) ≤ v := by exact_mod_cast hv
  have hNR : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hupper : Real.sqrt (H * R * q / ((s : ℝ) * v)) ≤ N := by
    apply (Real.sqrt_le_iff).mpr
    refine ⟨by positivity, ?_⟩
    apply (div_le_iff₀ (by positivity : 0 < (s : ℝ) * v)).mpr
    have hsv : (1 : ℝ) ≤ (s : ℝ) * v := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left hsv (sq_nonneg (N : ℝ))]
  have hsub : quadraticCompactCutoff q R v H s ⊆ Finset.Icc 1 N := by
    intro w hw
    obtain ⟨hw0, hwW⟩ := Finset.mem_Ioc.mp hw
    refine Finset.mem_Icc.mpr ⟨hw0, ?_⟩
    have hb := (Nat.cast_le.mpr hwW).trans (Nat.floor_le (Real.sqrt_nonneg _))
    exact_mod_cast hb.trans hupper
  calc
    _ = ∑ w ∈ (Finset.Icc 1 N).filter (fun w => P ∣ w),
        quadraticDensityTerm g (a * (v : ZMod q)) θ Φ R v s w := by
      apply Finset.sum_subset (Finset.filter_subset_filter (fun w => P ∣ w) hsub)
      intro w hw hn
      obtain ⟨hw, hpw⟩ := Finset.mem_filter.mp hw
      by_contra hne
      have hm := quadraticDensityTerm_mem_cutoff g (a * (v : ZMod q)) θ Φ R v H s s w
        hR hvR hs le_rfl (Finset.mem_Icc.mp hw).1 hΦ hne
      exact hn (Finset.mem_filter.mpr ⟨hm, hpw⟩)
    _ = _ := by simp_rw [quadraticFrequencyTerm_at_square]

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Quadratic/QuadraticFrequencyExpansion.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators SchwartzMap

theorem quadratic_frequency_expansion {q M : ℕ} [NeZero q]
    (L N : ℕ) (hL : Squarefree L) (hM : 0 < M)
    (χ : DirichletCharacter ℂ M) (hχ : χ.IsQuadratic)
    (g : ZMod q → ℂ) (a : ZMod q) (θ R H : ℝ) (Φ : 𝓢(ℝ, ℂ))
    (hR : 0 < R) (hH : 0 ≤ H) (hN : 1 ≤ N) (hcut : H * R * q ≤ N)
    (hΦ : ∀ x : ℝ, H < x → Φ x = 0) :
    (Real.sqrt (R * q) : ℂ)⁻¹ *
      (∑ u ∈ Finset.Icc 1 N, χ (u : ZMod M) * quadraticFrequencyTerm g a θ Φ R u) =
      ∑ P ∈ M.divisors, (ArithmeticFunction.moebius P : ℂ) *
        ∑ s ∈ squarefreeKernelSupport L N,
          (χ (s : ZMod M) * (Real.sqrt (s : ℝ) : ℂ)⁻¹) *
          ∑ v ∈ L.divisors, (χ (v : ZMod M) * (Real.sqrt (v : ℝ) : ℂ)⁻¹) *
            positiveQuadraticMultiples g (a * (v : ZMod q)) θ Φ R v s P := by
  classical
  rw [rectangular_frequency_moebius_expansion L N hL hM χ hχ _
    (fun u hu => quadraticFrequencyTerm_zero_above g a θ Φ R H N u hR hcut hu hΦ)]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro P hP
  have hPpos : 0 < P := Nat.pos_of_mem_divisors hP
  rw [mul_left_comm, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro s hs
  have hspos := (mem_squarefreeKernelSupport L N s).mp hs |>.1
  rw [← mul_assoc, Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro v hv
  have hvpos : 0 < v := Nat.pos_of_mem_divisors hv
  rw [positiveQuadraticMultiples_eq_frequency_cutoff g a θ Φ R H s v P N hR hH hspos hvpos hPpos hN hcut hΦ,
    quadratic_frequency_normalizer q s v R (NeZero.pos q) hspos hvpos hR]
  ring

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Quadratic/QuadraticResidueExtraction.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators SchwartzMap

theorem quadraticResidueAmplitude_mass {q : ℕ} [NeZero q]
    (g : ZMod q → ℂ) (hg : ∀ x, ¬IsUnit x → g x = 0)
    (henergy : (∑ x : ZMod q, ‖g x‖ ^ 2) ≤ q)
    (a : ZMod q) (h₀ s v : ℕ) :
    (∑ r : ZMod q, ‖quadraticResidueAmplitude g a h₀ s v r‖) ≤
      Real.sqrt ((2 : ℝ) ^ (q.primeFactors.card + 1)) * q := by
  simp only [quadraticResidueAmplitude_norm]
  have he (r : ZMod q) : a * r ^ 2 * (s : ZMod q) = (a * s) * r ^ 2 := by ring
  simp_rw [he]
  exact square_pullback_norm_le q g hg henergy (a * s)

theorem quadraticDensitySum_large_residue {q : ℕ} [NeZero q]
    (g : ZMod q → ℂ) (hg : ∀ x, ¬IsUnit x → g x = 0)
    (henergy : (∑ x : ZMod q, ‖g x‖ ^ 2) ≤ q)
    (W : Finset ℕ) (a : ZMod q) (h₀ s v : ℕ) (θ R A : ℝ) (Φ : 𝓢(ℝ, ℂ))
    (hs : 0 < s) (hv : 0 < v) (hR : 0 < R) (hA : 0 ≤ A)
    (hlarge : (Real.sqrt ((2 : ℝ) ^ (q.primeFactors.card + 1)) * q) * A <
      Real.sqrt (R * q / ((s : ℝ) * v)) *
        ‖quadraticDensitySum g W a ((h₀ : ℝ) + θ) Φ R v s‖) :
    ∃ r : ZMod q, A < ‖∑ w ∈ W.filter (fun w : ℕ => (w : ZMod q) = r),
      quadraticResidueWave (q := q) θ Φ R s v w‖ := by
  have hqR : (0 : ℝ) < q := by exact_mod_cast NeZero.pos q
  have hsR : (0 : ℝ) < s := by exact_mod_cast hs
  have hvR : (0 : ℝ) < v := by exact_mod_cast hv
  have hQ : 0 < Real.sqrt (R * q / ((s : ℝ) * v)) := Real.sqrt_pos.mpr (by positivity)
  rw [quadraticDensitySum_residue_decomposition, norm_mul, norm_inv, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos hQ, ← mul_assoc, mul_inv_cancel₀ hQ.ne', one_mul] at hlarge
  by_contra! hn
  have hb : ‖∑ r : ZMod q, quadraticResidueAmplitude g a h₀ s v r *
      ∑ w ∈ W.filter (fun w : ℕ => (w : ZMod q) = r),
        quadraticResidueWave (q := q) θ Φ R s v w‖ ≤
      (Real.sqrt ((2 : ℝ) ^ (q.primeFactors.card + 1)) * q) * A := by
    apply (norm_sum_le _ _).trans
    calc
      _ ≤ ∑ r : ZMod q, ‖quadraticResidueAmplitude g a h₀ s v r‖ * A := by
        apply Finset.sum_le_sum
        intro r _
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (hn r) (norm_nonneg _)
      _ ≤ _ := by
        rw [← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right (quadraticResidueAmplitude_mass g hg henergy a h₀ s v) hA
  exact (not_lt_of_ge hb) hlarge

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Quadratic/QuadraticCorrectionBlocks.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped Classical BigOperators

theorem quadraticDivisorDyadicBlock_eq_filter (Q j : ℕ) :
    quadraticDivisorDyadicBlock Q j =
      (Finset.Ioc (2 ^ j) (2 * 2 ^ j)).filter (fun d => d ≤ Q) := by
  classical
  ext d
  constructor
  · intro hd
    exact Finset.mem_filter.mpr ⟨quadraticDivisorDyadicBlock_subset Q j hd,
      (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).2⟩
  · intro hd
    obtain ⟨hd, hQ⟩ := Finset.mem_filter.mp hd
    obtain ⟨hlo, hhi⟩ := Finset.mem_Ioc.mp hd
    have hp : 1 ≤ (2 : ℕ) ^ j := one_le_pow₀ (by norm_num)
    have hl : 2 ^ j ≤ d - 1 := by omega
    have hu : d - 1 < 2 ^ (j + 1) := by rw [pow_succ]; omega
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hQ⟩,
      Nat.log_eq_of_pow_le_of_lt_pow hl hu⟩

theorem quadratic_correction_divisor_sum {Q : ℕ} (hQ : 1 ≤ Q) (F : ℕ → ℂ) :
    (∑ d ∈ Finset.Icc 1 Q, F d) = F 1 +
      ∑ j ∈ Finset.range (Nat.log 2 Q + 1),
        ∑ d ∈ Finset.Ioc (2 ^ j) (2 * 2 ^ j), if d ≤ Q then F d else 0 := by
  rw [quadratic_divisor_sum_one_blocks hQ]
  simp_rw [quadraticDivisorDyadicBlock_eq_filter, Finset.sum_filter]

theorem quadratic_correction_divisor_bound {Q : ℕ} (hQ : 1 ≤ Q)
    (F : ℕ → ℂ) (A : ℝ) (T : ℕ → ℝ) (hunit : ‖F 1‖ ≤ A)
    (hblock : ∀ j < Nat.log 2 Q + 1,
      ‖∑ d ∈ Finset.Ioc (2 ^ j) (2 * 2 ^ j), if d ≤ Q then F d else 0‖ ≤ T j) :
    ‖∑ d ∈ Finset.Icc 1 Q, F d‖ ≤ A + ∑ j ∈ Finset.range (Nat.log 2 Q + 1), T j := by
  rw [quadratic_correction_divisor_sum hQ]
  apply (norm_add_le _ _).trans
  exact add_le_add hunit ((norm_sum_le _ _).trans
    (Finset.sum_le_sum fun j hj => hblock j (Finset.mem_range.mp hj)))

theorem quadraticDyadicDivisors_eq_filter (K j : ℕ) :
    quadraticDyadicDivisors K j = (oddSquarefreeRange (2 * 2 ^ j)).filter
      (fun b => 2 ^ j ≤ b ∧ b ≤ K ∧ b < 2 * 2 ^ j) := by
  classical
  ext b
  constructor
  · intro hb
    have hbounds := quadraticDyadicDivisors_bounds hb
    obtain ⟨hb, _⟩ := Finset.mem_filter.mp hb
    obtain ⟨hr, ho, hsf⟩ := Finset.mem_filter.mp hb
    rw [pow_succ] at hbounds
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hr).1, by omega⟩, ho, hsf⟩,
      hbounds.1, (Finset.mem_Icc.mp hr).2, ?_⟩
    omega
  · intro hb
    obtain ⟨hb, hlo, hK, hhi⟩ := Finset.mem_filter.mp hb
    obtain ⟨hr, ho, hsf⟩ := Finset.mem_filter.mp hb
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hr).1, hK⟩, ho, hsf⟩, ?_⟩
    apply Nat.log_eq_of_pow_le_of_lt_pow hlo
    rw [pow_succ]
    omega

theorem quadratic_correction_frequency_sum (K : ℕ) (F : ℕ → ℂ) :
    (∑ b ∈ oddSquarefreeRange K, F b) =
      ∑ j ∈ Finset.range (Nat.log 2 K + 1), ∑ b ∈ oddSquarefreeRange (2 * 2 ^ j),
        if 2 ^ j ≤ b ∧ b ≤ K ∧ b < 2 * 2 ^ j then F b else 0 := by
  rw [← quadratic_dyadic_divisors_sum K F]
  simp_rw [quadraticDyadicDivisors_eq_filter, Finset.sum_filter]


set_option maxHeartbeats 4800000 in
theorem quadratic_correction_rectangle_bound {Q : ℕ} (hQ : 1 ≤ Q) (K : ℕ)
    (F : ℕ → ℕ → ℂ) (A : ℕ → ℝ) (T : ℕ → ℕ → ℝ)
    (hunit : ∀ i < Nat.log 2 K + 1,
      ‖∑ b ∈ oddSquarefreeRange (2 * 2 ^ i),
        if 2 ^ i ≤ b ∧ b ≤ K ∧ b < 2 * 2 ^ i then F 1 b else 0‖ ≤ A i)
    (hblock : ∀ i < Nat.log 2 K + 1, ∀ j < Nat.log 2 Q + 1,
      ‖∑ d ∈ Finset.Ioc (2 ^ j) (2 * 2 ^ j), ∑ b ∈ oddSquarefreeRange (2 * 2 ^ i),
        if d ≤ Q ∧ 2 ^ i ≤ b ∧ b ≤ K ∧ b < 2 * 2 ^ i then F d b else 0‖ ≤ T i j) :
    ‖∑ d ∈ Finset.Icc 1 Q, ∑ b ∈ oddSquarefreeRange K, F d b‖ ≤
      ∑ i ∈ Finset.range (Nat.log 2 K + 1),
        (A i + ∑ j ∈ Finset.range (Nat.log 2 Q + 1), T i j) := by
  classical
  let band (i d : ℕ) : ℂ :=
    ∑ b ∈ oddSquarefreeRange (2 * 2 ^ i),
      if 2 ^ i ≤ b ∧ b ≤ K ∧ b < 2 * 2 ^ i then F d b else 0
  let frequencies := Finset.range (Nat.log 2 K + 1)
  let divisors := Finset.Icc 1 Q
  have hreindex :
      (∑ d ∈ divisors, ∑ b ∈ oddSquarefreeRange K, F d b) =
        ∑ i ∈ frequencies, ∑ d ∈ divisors, band i d :=
    (Finset.sum_congr rfl (fun d _ => quadratic_correction_frequency_sum K (F d))).trans
      Finset.sum_comm
  have hblocks (i j : ℕ) :
      (∑ d ∈ Finset.Ioc (2 ^ j) (2 * 2 ^ j), if d ≤ Q then band i d else 0) =
        ∑ d ∈ Finset.Ioc (2 ^ j) (2 * 2 ^ j), ∑ b ∈ oddSquarefreeRange (2 * 2 ^ i),
          if d ≤ Q ∧ 2 ^ i ≤ b ∧ b ≤ K ∧ b < 2 * 2 ^ i then F d b else 0 := by
    apply Finset.sum_congr rfl
    intro d _
    by_cases hd : d ≤ Q <;> simp [band, hd]
  have hband (i : ℕ) (hi : i ∈ frequencies) :
      ‖∑ d ∈ divisors, band i d‖ ≤
        A i + ∑ j ∈ Finset.range (Nat.log 2 Q + 1), T i j := by
    have hi' : i < Nat.log 2 K + 1 := Finset.mem_range.mp hi
    refine quadratic_correction_divisor_bound hQ (band i) (A i) (T i) (hunit i hi') ?_
    intro j hj
    rw [hblocks i j]
    exact hblock i hi' j hj
  calc
    _ = ‖∑ i ∈ frequencies, ∑ d ∈ divisors, band i d‖ := congrArg norm hreindex
    _ ≤ ∑ i ∈ frequencies, ‖∑ d ∈ divisors, band i d‖ := norm_sum_le _ _
    _ ≤ _ := Finset.sum_le_sum hband

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Quadratic/QuadraticFrequencyAggregation.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped Classical BigOperators

theorem quadratic_correction_frequency_reindex (K Q : ℕ) (F : ℕ → ℕ → ℂ) :
    (∑ d ∈ Finset.Icc 1 Q, ∑ b ∈ oddSquarefreeRange K, F d b) =
      ∑ i ∈ Finset.range (Nat.log 2 K + 1), ∑ d ∈ Finset.Icc 1 Q,
        ∑ b ∈ oddSquarefreeRange (2 * 2 ^ i),
          if 2 ^ i ≤ b ∧ b ≤ K ∧ b < 2 * 2 ^ i then F d b else 0 := by
  calc
    _ = ∑ d ∈ Finset.Icc 1 Q, ∑ i ∈ Finset.range (Nat.log 2 K + 1),
        ∑ b ∈ oddSquarefreeRange (2 * 2 ^ i),
          if 2 ^ i ≤ b ∧ b ≤ K ∧ b < 2 * 2 ^ i then F d b else 0 :=
      Finset.sum_congr rfl (fun d _ => quadratic_correction_frequency_sum K (F d))
    _ = _ := Finset.sum_comm

theorem quadratic_correction_frequency_bound (K Q : ℕ) (F : ℕ → ℕ → ℂ) (c : ℂ)
    (T : ℝ) (hband : ∀ i < Nat.log 2 K + 1,
      ‖c * (∑ d ∈ Finset.Icc 1 Q, ∑ b ∈ oddSquarefreeRange (2 * 2 ^ i),
        if 2 ^ i ≤ b ∧ b ≤ K ∧ b < 2 * 2 ^ i then F d b else 0)‖ ≤ T) :
    ‖c * (∑ d ∈ Finset.Icc 1 Q, ∑ b ∈ oddSquarefreeRange K, F d b)‖ ≤
      ((Nat.log 2 K + 1 : ℕ) : ℝ) * T := by
  rw [quadratic_correction_frequency_reindex, Finset.mul_sum]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _i ∈ Finset.range (Nat.log 2 K + 1), T :=
      Finset.sum_le_sum (fun i hi => hband i (Finset.mem_range.mp hi))
    _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

theorem quadratic_frequency_block_le {K i : ℕ} (hK : 0 < K) (hi : i < Nat.log 2 K + 1) :
    2 ^ i ≤ K :=
  (Nat.pow_le_pow_right (by norm_num) (by omega : i ≤ Nat.log 2 K)).trans
    (Nat.pow_log_le_self 2 hK.ne')

end Ostmann

end OAI

end
