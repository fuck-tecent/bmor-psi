import Conjectures.Erdos.ProgressionsPort.G0048
import Conjectures.Erdos.ProgressionsPort.G0050
import Conjectures.Erdos.ProgressionsPort.G0051

/- Portions of OpenAI, Quasipolynomial Bounds for Arithmetic Progressions,
openai/math at 0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.
Adapted to v4.36.0, combined modules, revised dependencies and computational scope.
See LICENSE, SOURCES and the source manifest for precise file mappings. -/

-- OAI.Combinatorics.Progressions.Fourier.LatticeTorusFourierCoefficient
noncomputable section
namespace OAI

section

namespace Erdos3

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (Λ : Submodule ℤ E) [DiscreteTopology Λ] [IsZLattice ℝ Λ]

theorem latticeBasis_integerCoordinates (b : Module.Basis ι ℤ Λ) (n : ι → ℤ) :
    (b.ofZLatticeBasis ℝ Λ).equivFun.symm (fun i => (n i : ℝ)) = (b.equivFun.symm n : E) := by
  apply (b.ofZLatticeBasis ℝ Λ).equivFun.injective
  ext i
  rw [LinearEquiv.apply_symm_apply]
  change (n i : ℝ) = (b.ofZLatticeBasis ℝ Λ).repr (b.equivFun.symm n : E) i
  rw [Module.Basis.ofZLatticeBasis_repr_apply]
  exact (congrArg (fun z : ℤ => (z : ℝ)) (congrFun (b.equivFun.apply_symm_apply n) i)).symm

theorem latticeGaussian_integer_periodic (b : Module.Basis ι ℤ Λ) (t : ℝ)
    (x : ι → ℝ) (n : ι → ℤ) :
    latticeGaussianMass Λ t ((b.ofZLatticeBasis ℝ Λ).equivFun.symm (fun i => x i + (n i : ℝ))) =
      latticeGaussianMass Λ t ((b.ofZLatticeBasis ℝ Λ).equivFun.symm x) := by
  change latticeGaussianMass Λ t ((b.ofZLatticeBasis ℝ Λ).equivFun.symm (x + (fun i => (n i : ℝ)))) = _
  rw [map_add, latticeBasis_integerCoordinates]
  exact latticeGaussianMass_add_lattice Λ t _ _

noncomputable def latticeGaussianTorus (b : Module.Basis ι ℤ Λ) {t : ℝ} (ht : 0 < t) :
    C(UnitAddTorus ι, ℂ) where
  toFun := integerPeriodicTorusLift (fun x =>
    (latticeGaussianMass Λ t ((b.ofZLatticeBasis ℝ Λ).equivFun.symm x) : ℂ))
  continuous_toFun := continuous_integerPeriodicTorusLift _
    (Complex.continuous_ofReal.comp ((continuous_latticeGaussianMass Λ ht).comp
      (b.ofZLatticeBasis ℝ Λ).equivFunL.symm.continuous))
    (fun x n => congrArg (fun z : ℝ => (z : ℂ)) (latticeGaussian_integer_periodic Λ b t x n))

theorem latticeGaussianTorus_coe (b : Module.Basis ι ℤ Λ) {t : ℝ} (ht : 0 < t)
    (x : ι → ℝ) :
    latticeGaussianTorus Λ b ht (fun i => (x i : UnitAddCircle)) =
      (latticeGaussianMass Λ t ((b.ofZLatticeBasis ℝ Λ).equivFun.symm x) : ℂ) :=
  integerPeriodicTorusLift_coe (fun y =>
    (latticeGaussianMass Λ t ((b.ofZLatticeBasis ℝ Λ).equivFun.symm y) : ℂ))
    (fun y n => congrArg (fun z : ℝ => (z : ℂ)) (latticeGaussian_integer_periodic Λ b t y n)) x

end Erdos3

end

section

namespace Erdos3

open MeasureTheory Module

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (Λ : Submodule ℤ E) [DiscreteTopology Λ] [IsZLattice ℝ Λ]

theorem latticeGaussianTorus_coefficient (b : Basis ι ℤ Λ) {t : ℝ} (ht : 0 < t) (n : ι → ℤ) :
    (ZLattice.covolume Λ : ℂ) * UnitAddTorus.mFourierCoeff (latticeGaussianTorus Λ b ht) n =
      ((((Real.sqrt t) ^ Module.finrank ℝ E)⁻¹ *
        Real.exp (-Real.pi / t * ‖latticeDualPoint Λ b n‖ ^ 2) : ℝ) : ℂ) := by
  classical
  let bR := b.ofZLatticeBasis ℝ Λ
  let f : E → ℂ := fun x => euclideanCharacter (-latticeDualPoint Λ b n) x *
    (latticeGaussianMass Λ t x : ℂ)
  have hsets : Set.pi Set.univ (fun _ : ι => Set.Ioc (0 : ℝ) 1) =ᵐ[volume]
      Set.pi Set.univ (fun _ : ι => Set.Ico (0 : ℝ) 1) :=
    (Measure.ae_eq_set_pi (μ := fun _ : ι => (volume : Measure ℝ))
      (fun _ _ => Ico_ae_eq_Ioc)).symm
  have hcoeff : UnitAddTorus.mFourierCoeff (latticeGaussianTorus Λ b ht) n =
      ∫ x : ι → ℝ in Set.pi Set.univ (fun _ => Set.Ico (0 : ℝ) 1), f (bR.equivFun.symm x) := by
    rw [UnitAddTorus.mFourierCoeff_eq_integral _ _ (fun _ => 0)]
    simp only [zero_add, smul_eq_mul]
    have he : {x : ι → ℝ | ∀ i, x i ∈ Set.Ioc (0 : ℝ) 1} =
        Set.pi Set.univ (fun _ : ι => Set.Ioc (0 : ℝ) 1) := by ext; simp
    rw [he, setIntegral_congr_set hsets]
    apply integral_congr_ae
    filter_upwards [] with x
    rw [latticeGaussianTorus_coe, ← latticeDualPoint_character Λ b (-n) x, latticeDualPoint_neg]
  rw [hcoeff, latticeBasis_integral_cube]
  exact latticeGaussian_integral_character Λ (ZSpan.fundamentalDomain bR)
    (ZSpan.fundamentalDomain_measurableSet bR) (ZSpan.fundamentalDomain_isBounded bR)
    (ZLattice.isAddFundamentalDomain b volume) ht _ (latticeDualPoint_mem Λ b n)

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Polynomial.SchmidtGaussianMean
noncomputable section
namespace OAI

section

namespace Erdos3

theorem one_add_pow_le_exp_one {r : ℕ} {ε : ℝ} (hε : 0 ≤ ε)
    (hbudget : (r : ℝ) * ε ≤ 1) : (1 + ε) ^ r ≤ Real.exp 1 := by
  calc
    _ ≤ (Real.exp ε) ^ r := pow_le_pow_left₀ (by linarith)
      (by simpa only [add_comm] using Real.add_one_le_exp ε) _
    _ = Real.exp ((r : ℝ) * ε) := (Real.exp_nat_mul ε r).symm
    _ ≤ _ := Real.exp_le_exp.mpr hbudget

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

noncomputable def latticeGaussianMean (Λ : Submodule ℤ E) (t : ℝ) (k : ℕ) (α : E) (N : ℕ) : ℝ :=
  (∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), normalizedLatticeGaussian Λ t ((n : ℝ) ^ k • α)) /
    ((Finset.Icc (-(N : ℤ)) (N : ℤ)).card : ℝ)

theorem latticeGaussianMean_nonneg (Λ : Submodule ℤ E) (t : ℝ) (k : ℕ) (α : E) (N : ℕ) :
    0 ≤ latticeGaussianMean Λ t k α N := by
  apply div_nonneg _ (Nat.cast_nonneg _)
  exact Finset.sum_nonneg fun _ _ => normalizedLatticeGaussian_nonneg Λ t _

theorem latticeGaussianMean_of_finrank_zero (Λ : Submodule ℤ E) [DiscreteTopology Λ]
    [IsZLattice ℝ Λ] (hd : Module.finrank ℝ E = 0) (t : ℝ) (k : ℕ) (α : E) (N : ℕ) :
    latticeGaussianMean Λ t k α N = 1 := by
  have hne : (Finset.Icc (-(N : ℤ)) (N : ℤ)).Nonempty := ⟨0, by simp⟩
  have hc : ((Finset.Icc (-(N : ℤ)) (N : ℤ)).card : ℝ) ≠ 0 := by
    exact_mod_cast Finset.card_ne_zero.mpr hne
  simp only [latticeGaussianMean, normalizedLatticeGaussian_of_finrank_zero Λ hd,
    Finset.sum_const, nsmul_eq_mul, mul_one, div_self hc]

theorem latticeGaussianMean_transfer
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
    (Λ : Submodule ℤ E) (Γ : Submodule ℤ F) (t s c C : ℝ) (k : ℕ) (α : E) (β : F) (N : ℕ)
    (h : ∀ n : ℤ, |n| ≤ (N : ℤ) →
      c * normalizedLatticeGaussian Γ s ((n : ℝ) ^ k • β) ≤
        C * normalizedLatticeGaussian Λ t ((n : ℝ) ^ k • α)) :
    c * latticeGaussianMean Γ s k β N ≤ C * latticeGaussianMean Λ t k α N := by
  unfold latticeGaussianMean
  rw [← mul_div_assoc, ← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  simp only [Finset.mul_sum]
  exact Finset.sum_le_sum fun n hn => h n (abs_le.mpr (Finset.mem_Icc.mp hn))

theorem exists_schmidt_gaussian_mean_transfer (Λ : Submodule ℤ E) [DiscreteTopology Λ]
    [IsZLattice ℝ Λ] (ξ : E) (hξ : ξ ≠ 0) (hξdual : ξ ∈ euclideanDualLattice Λ)
    (w : E) (hwΛ : w ∈ Λ) (hw : inner ℝ ξ w = 1)
    (α : E) {N k : ℕ} {t ε : ℝ} (ht : 0 < t) (hε : 0 ≤ ε) (hεone : ε ≤ 1)
    (hbudget : (Module.finrank ℝ (normalFunctional ξ).ker : ℝ) * ε ≤ 1)
    (hsmall : Real.sqrt t * ((N : ℝ) ^ k *
      (CircleFourier.integerDistance ((inner ℝ ξ α : ℝ) : CircleFourier.Circle) / ‖ξ‖)) ≤ ε) :
    ∃ β : (normalFunctional ξ).ker,
      Real.exp (-4 * Real.pi) * Real.sqrt t *
          latticeGaussianMean (latticeHyperplane Λ (normalFunctional ξ))
            (t * (1 + ε) ^ 2) k β N ≤
        Real.exp 1 * ‖ξ‖ * latticeGaussianMean Λ t k α N ∧
      Real.sqrt t * normalizedLatticeGaussian (latticeHyperplane Λ (normalFunctional ξ))
          (t * (1 + ε) ^ 2) 0 ≤
        Real.exp 1 * ‖ξ‖ * normalizedLatticeGaussian Λ t 0 := by
  have hint := (mem_euclideanDualLattice Λ ξ).mp hξdual
  obtain ⟨β, hβ⟩ := exists_normalized_schmidt_hyperplane_transfer Λ ξ hξ hint w hwΛ hw
    α ht hε hεone hsmall
  have hfactor : ‖ξ‖ * (1 + ε) ^ Module.finrank ℝ (normalFunctional ξ).ker ≤
      Real.exp 1 * ‖ξ‖ := by
    simpa only [mul_comm] using
      mul_le_mul_of_nonneg_left (one_add_pow_le_exp_one hε hbudget) (norm_nonneg ξ)
  refine ⟨β, ?_, ?_⟩
  · exact (latticeGaussianMean_transfer Λ _ _ _ _ _ k α β N hβ).trans
      (mul_le_mul_of_nonneg_right hfactor (latticeGaussianMean_nonneg Λ t k α N))
  · exact (normalizedLatticeGaussian_hyperplane_origin_le Λ ξ hξ hint w hwΛ hw ht hε).trans
      (mul_le_mul_of_nonneg_right hfactor (normalizedLatticeGaussian_nonneg Λ t 0))

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.LatticeGaussianPoisson
noncomputable section
namespace OAI

section

namespace Erdos3

open Module

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (Λ : Submodule ℤ E) [DiscreteTopology Λ] [IsZLattice ℝ Λ]

theorem latticeGaussianTorus_coefficient_eq (b : Basis ι ℤ Λ) {t : ℝ} (ht : 0 < t) (n : ι → ℤ) :
    UnitAddTorus.mFourierCoeff (latticeGaussianTorus Λ b ht) n =
      ((latticeGaussianNormalizer Λ t)⁻¹ *
        Real.exp (-Real.pi / t * ‖latticeDualPoint Λ b n‖ ^ 2) : ℝ) := by
  have hc : (ZLattice.covolume Λ : ℂ) ≠ 0 := by
    exact_mod_cast (ZLattice.covolume_pos Λ MeasureTheory.volume).ne'
  have hs : (((Real.sqrt t) ^ Module.finrank ℝ E : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast pow_ne_zero (Module.finrank ℝ E) (Real.sqrt_pos.mpr ht).ne'
  apply mul_left_cancel₀ hc
  rw [latticeGaussianTorus_coefficient, latticeGaussianNormalizer]
  push_cast
  field_simp

theorem summable_latticeGaussianTorus_coefficients (b : Basis ι ℤ Λ) {t : ℝ} (ht : 0 < t) :
    Summable (UnitAddTorus.mFourierCoeff (latticeGaussianTorus Λ b ht)) := by
  have hs := (lattice_gaussian_summable (euclideanDualLattice Λ) (inv_pos.mpr ht) 0).comp_injective
    (latticeDualEquiv Λ b).injective
  have hw : Summable (fun n : ι → ℤ => Real.exp (-Real.pi / t * ‖latticeDualPoint Λ b n‖ ^ 2)) := by
    simpa only [Function.comp_def, zero_sub, norm_neg, latticeDualEquiv_coe, div_eq_mul_inv] using hs
  change Summable (fun n : ι → ℤ => UnitAddTorus.mFourierCoeff (latticeGaussianTorus Λ b ht) n)
  simp_rw [latticeGaussianTorus_coefficient_eq Λ b ht]
  exact Complex.summable_ofReal.mpr (hw.mul_left _)

theorem normalizedLatticeGaussian_poisson_basis (b : Basis ι ℤ Λ) {t : ℝ} (ht : 0 < t) (x : E) :
    (normalizedLatticeGaussian Λ t x : ℂ) =
      ∑' ξ : euclideanDualLattice Λ,
        (Real.exp (-Real.pi / t * ‖(ξ : E)‖ ^ 2) : ℂ) * euclideanCharacter (ξ : E) x := by
  let bR := b.ofZLatticeBasis ℝ Λ
  have hseries := UnitAddTorus.hasSum_mFourier_series_apply_of_summable
    (summable_latticeGaussianTorus_coefficients Λ b ht)
    (fun i => (bR.equivFun x i : UnitAddCircle))
  have hn : (latticeGaussianNormalizer Λ t : ℂ) ≠ 0 := by
    exact_mod_cast (latticeGaussianNormalizer_pos Λ ht).ne'
  have hs : HasSum (fun n : ι → ℤ =>
      (Real.exp (-Real.pi / t * ‖latticeDualPoint Λ b n‖ ^ 2) : ℂ) *
        euclideanCharacter (latticeDualPoint Λ b n) x)
      (normalizedLatticeGaussian Λ t x : ℂ) := by
    convert! hseries.mul_left (latticeGaussianNormalizer Λ t : ℂ) using 1
    · funext n
      simp only [smul_eq_mul]
      rw [latticeGaussianTorus_coefficient_eq Λ b ht,
        ← latticeDualPoint_character Λ b n (bR.equivFun x)]
      change _ = (latticeGaussianNormalizer Λ t : ℂ) *
        (((latticeGaussianNormalizer Λ t)⁻¹ * Real.exp
          (-Real.pi / t * ‖latticeDualPoint Λ b n‖ ^ 2) : ℝ) *
          euclideanCharacter (latticeDualPoint Λ b n) (bR.equivFun.symm (bR.equivFun x)))
      rw [LinearEquiv.symm_apply_apply]
      push_cast
      field_simp
    · rw [latticeGaussianTorus_coe]
      change _ = (latticeGaussianNormalizer Λ t : ℂ) *
        (latticeGaussianMass Λ t (bR.equivFun.symm (bR.equivFun x)) : ℂ)
      rw [LinearEquiv.symm_apply_apply]
      simp only [normalizedLatticeGaussian, Complex.ofReal_mul]
  rw [← hs.tsum_eq]
  simpa only [latticeDualEquiv_coe] using (latticeDualEquiv Λ b).tsum_eq
    (fun ξ : euclideanDualLattice Λ =>
      (Real.exp (-Real.pi / t * ‖(ξ : E)‖ ^ 2) : ℂ) * euclideanCharacter (ξ : E) x)

omit [Fintype ι] in
theorem normalizedLatticeGaussian_poisson {t : ℝ} (ht : 0 < t) (x : E) :
    (normalizedLatticeGaussian Λ t x : ℂ) =
      ∑' ξ : euclideanDualLattice Λ,
        (Real.exp (-Real.pi / t * ‖(ξ : E)‖ ^ 2) : ℂ) * euclideanCharacter (ξ : E) x :=
  normalizedLatticeGaussian_poisson_basis Λ (Module.Free.chooseBasis ℤ Λ) ht x

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Fourier.LatticeGaussianMeanFourier
noncomputable section
namespace OAI

section

namespace Erdos3

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (Λ : Submodule ℤ E) [DiscreteTopology Λ] [IsZLattice ℝ Λ]

omit [MeasurableSpace E] [BorelSpace E] in
theorem latticeGaussian_fourier_summable_norm {t : ℝ} (ht : 0 < t) (x : E) :
    Summable (fun ξ : euclideanDualLattice Λ =>
      ‖(Real.exp (-Real.pi / t * ‖(ξ : E)‖ ^ 2) : ℂ) * euclideanCharacter (ξ : E) x‖) := by
  simpa only [norm_mul, norm_euclideanCharacter, mul_one, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), zero_sub, norm_neg, div_eq_mul_inv] using
    lattice_gaussian_summable (euclideanDualLattice Λ) (inv_pos.mpr ht) 0

omit [MeasurableSpace E] [BorelSpace E] in
theorem latticeGaussian_fourier_summable {t : ℝ} (ht : 0 < t) (x : E) :
    Summable (fun ξ : euclideanDualLattice Λ =>
      (Real.exp (-Real.pi / t * ‖(ξ : E)‖ ^ 2) : ℂ) * euclideanCharacter (ξ : E) x) :=
  (latticeGaussian_fourier_summable_norm Λ ht x).of_norm

theorem normalizedLatticeGaussian_zero_eq_dual {t : ℝ} (ht : 0 < t) :
    normalizedLatticeGaussian Λ t 0 = latticeGaussianMass (euclideanDualLattice Λ) t⁻¹ 0 := by
  apply Complex.ofReal_injective
  rw [normalizedLatticeGaussian_poisson Λ ht]
  simp only [euclideanCharacter_zero, mul_one, latticeGaussianMass, Complex.ofReal_tsum,
    zero_sub, norm_neg, div_eq_mul_inv]

theorem normalizedLatticeGaussian_le_origin {t : ℝ} (ht : 0 < t) (x : E) :
    normalizedLatticeGaussian Λ t x ≤ normalizedLatticeGaussian Λ t 0 := by
  calc
    _ = ‖(normalizedLatticeGaussian Λ t x : ℂ)‖ := by
      simp only [Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (normalizedLatticeGaussian_nonneg Λ t x)]
    _ = ‖∑' ξ : euclideanDualLattice Λ,
        (Real.exp (-Real.pi / t * ‖(ξ : E)‖ ^ 2) : ℂ) * euclideanCharacter (ξ : E) x‖ := by
      rw [normalizedLatticeGaussian_poisson Λ ht]
    _ ≤ ∑' ξ : euclideanDualLattice Λ,
        ‖(Real.exp (-Real.pi / t * ‖(ξ : E)‖ ^ 2) : ℂ) * euclideanCharacter (ξ : E) x‖ :=
      norm_tsum_le_tsum_norm (latticeGaussian_fourier_summable_norm Λ ht x)
    _ = latticeGaussianMass (euclideanDualLattice Λ) t⁻¹ 0 := by
      simp only [norm_mul, norm_euclideanCharacter, mul_one, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), latticeGaussianMass,
        zero_sub, norm_neg, div_eq_mul_inv]
    _ = _ := (normalizedLatticeGaussian_zero_eq_dual Λ ht).symm

theorem normalizedLatticeGaussian_origin_mono {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) :
    normalizedLatticeGaussian Λ s 0 ≤ normalizedLatticeGaussian Λ t 0 := by
  rw [normalizedLatticeGaussian_zero_eq_dual Λ hs,
    normalizedLatticeGaussian_zero_eq_dual Λ (hs.trans_le hst)]
  exact latticeGaussianMass_antitone (euclideanDualLattice Λ) (inv_pos.mpr (hs.trans_le hst))
    (inv_le_inv₀ (hs.trans_le hst) hs |>.mpr hst) 0

end Erdos3

end

section

namespace Erdos3

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem latticeGaussianMean_fourier (Λ : Submodule ℤ E) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    {t : ℝ} (ht : 0 < t) (k : ℕ) (α : E) (N : ℕ) :
    (latticeGaussianMean Λ t k α N : ℂ) =
      ∑' ξ : euclideanDualLattice Λ,
        (Real.exp (-Real.pi / t * ‖(ξ : E)‖ ^ 2) : ℂ) * monomialCharacterMean k α N ξ := by
  unfold monomialCharacterMean
  simp only [← mul_div_assoc, Finset.mul_sum]
  rw [tsum_div_const]
  rw [Summable.tsum_finsetSum (s := Finset.Icc (-(N : ℤ)) (N : ℤ))
    (fun (n : ℤ) _ => latticeGaussian_fourier_summable Λ ht ((n : ℝ) ^ k • α))]
  simp only [← normalizedLatticeGaussian_poisson Λ ht]
  simp only [latticeGaussianMean, Complex.ofReal_div, Complex.ofReal_sum, Complex.ofReal_natCast]

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.GaussianLatticeDistance
noncomputable section
namespace OAI

section

namespace Erdos3

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (Λ : Submodule ℤ E) [DiscreteTopology Λ] [IsZLattice ℝ Λ]

theorem latticeGaussianMass_quarter_temperature {t : ℝ} (ht : 0 < t) :
    latticeGaussianMass Λ (t / 4) 0 ≤
      (2 : ℝ) ^ Module.finrank ℝ E * latticeGaussianMass Λ t 0 := by
  have hmono := normalizedLatticeGaussian_origin_mono Λ (show 0 < t / 4 by positivity)
    (show t / 4 ≤ t by linarith)
  have hsqrt : Real.sqrt (t / 4) = Real.sqrt t / 2 := by
    rw [Real.sqrt_div ht.le]
    norm_num
  have hn := latticeGaussianNormalizer_pos Λ ht
  have htwo : (0 : ℝ) < 2 ^ Module.finrank ℝ E := by positivity
  have hnorm : latticeGaussianNormalizer Λ (t / 4) =
      latticeGaussianNormalizer Λ t / (2 : ℝ) ^ Module.finrank ℝ E := by
    unfold latticeGaussianNormalizer
    rw [hsqrt, div_pow]
    ring
  change latticeGaussianNormalizer Λ (t / 4) * latticeGaussianMass Λ (t / 4) 0 ≤
    latticeGaussianNormalizer Λ t * latticeGaussianMass Λ t 0 at hmono
  rw [hnorm, div_mul_eq_mul_div] at hmono
  have h := (div_le_iff₀ htwo).mp hmono
  nlinarith

noncomputable def latticeGaussianTail (t R : ℝ) : ℝ :=
  ∑' m : Λ, if R < ‖(m : E)‖ then Real.exp (-Real.pi * t * ‖(m : E)‖ ^ 2) else 0

omit [MeasurableSpace E] [BorelSpace E] [IsZLattice ℝ Λ] in
theorem latticeGaussianTail_summable {t : ℝ} (ht : 0 < t) (R : ℝ) :
    Summable (fun m : Λ => if R < ‖(m : E)‖ then Real.exp (-Real.pi * t * ‖(m : E)‖ ^ 2) else 0) := by
  classical
  convert! (lattice_gaussian_summable Λ ht 0).indicator {m : Λ | R < ‖(m : E)‖} using 1
  funext m
  simp only [Set.indicator_apply, Set.mem_ofPred_eq, zero_sub, norm_neg]

theorem latticeGaussianTail_bound {t R : ℝ} (ht : 0 < t) (hR : 0 ≤ R) :
    latticeGaussianTail Λ t R ≤ Real.exp (-Real.pi * t * R ^ 2 / 2) *
      (2 : ℝ) ^ Module.finrank ℝ E * latticeGaussianMass Λ t 0 := by
  classical
  have hpoint (m : Λ) :
      (if R < ‖(m : E)‖ then Real.exp (-Real.pi * t * ‖(m : E)‖ ^ 2) else 0) ≤
        Real.exp (-Real.pi * t * R ^ 2 / 2) * Real.exp (-Real.pi * (t / 4) * ‖(m : E)‖ ^ 2) := by
    split_ifs with hm
    · rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hsq : R ^ 2 ≤ ‖(m : E)‖ ^ 2 := pow_le_pow_left₀ hR hm.le 2
      nlinarith [mul_nonneg (mul_nonneg Real.pi_pos.le ht.le) (sub_nonneg.mpr hsq),
        mul_nonneg (mul_nonneg Real.pi_pos.le ht.le) (sq_nonneg ‖(m : E)‖)]
    · positivity
  have hs := (lattice_gaussian_summable Λ (show 0 < t / 4 by positivity) 0).mul_left
    (Real.exp (-Real.pi * t * R ^ 2 / 2))
  simp only [zero_sub, norm_neg] at hs
  have h := (latticeGaussianTail_summable Λ ht R).tsum_le_tsum hpoint hs
  rw [tsum_mul_left] at h
  have h' : latticeGaussianTail Λ t R ≤ Real.exp (-Real.pi * t * R ^ 2 / 2) *
      latticeGaussianMass Λ (t / 4) 0 := by
    simpa only [latticeGaussianTail, latticeGaussianMass, zero_sub, norm_neg] using h
  exact h'.trans (by
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_left
      (latticeGaussianMass_quarter_temperature Λ ht) (Real.exp_pos _).le)

end Erdos3

end

section

namespace Erdos3

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (Λ : Submodule ℤ E) [DiscreteTopology Λ] [IsZLattice ℝ Λ]

theorem latticeGaussianMass_le_origin {t : ℝ} (ht : 0 < t) (x : E) :
    latticeGaussianMass Λ t x ≤ latticeGaussianMass Λ t 0 := by
  have h := normalizedLatticeGaussian_le_origin Λ ht x
  exact (mul_le_mul_iff_right₀ (latticeGaussianNormalizer_pos Λ ht)).mp h

theorem normalizedLatticeGaussian_le_of_far {t R : ℝ} (ht : 0 < t) (hR : 0 ≤ R)
    (x : E) (hfar : ∀ m : Λ, R ≤ ‖x - (m : E)‖) :
    normalizedLatticeGaussian Λ t x ≤ Real.exp (-Real.pi * t * R ^ 2 / 2) *
      (2 : ℝ) ^ Module.finrank ℝ E * normalizedLatticeGaussian Λ t 0 := by
  have hpoint (m : Λ) : Real.exp (-Real.pi * t * ‖x - (m : E)‖ ^ 2) ≤
      Real.exp (-Real.pi * t * R ^ 2 / 2) * Real.exp (-Real.pi * (t / 4) * ‖x - (m : E)‖ ^ 2) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hsq := pow_le_pow_left₀ hR (hfar m) 2
    nlinarith [mul_nonneg (mul_nonneg Real.pi_pos.le ht.le) (sub_nonneg.mpr hsq),
      mul_nonneg (mul_nonneg Real.pi_pos.le ht.le) (sq_nonneg ‖x - (m : E)‖)]
  have hs := (lattice_gaussian_summable Λ (show 0 < t / 4 by positivity) x).mul_left
    (Real.exp (-Real.pi * t * R ^ 2 / 2))
  have hsum := (lattice_gaussian_summable Λ ht x).tsum_le_tsum hpoint hs
  rw [tsum_mul_left] at hsum
  have hmass : latticeGaussianMass Λ t x ≤ Real.exp (-Real.pi * t * R ^ 2 / 2) *
      ((2 : ℝ) ^ Module.finrank ℝ E * latticeGaussianMass Λ t 0) := by
    exact hsum.trans (mul_le_mul_of_nonneg_left
      ((latticeGaussianMass_le_origin Λ (by positivity : 0 < t / 4) x).trans
        (latticeGaussianMass_quarter_temperature Λ ht)) (Real.exp_pos _).le)
  have hnorm := mul_le_mul_of_nonneg_left hmass (latticeGaussianNormalizer_pos Λ ht).le
  change latticeGaussianNormalizer Λ t * latticeGaussianMass Λ t x ≤ _
  calc
    _ ≤ latticeGaussianNormalizer Λ t * (Real.exp (-Real.pi * t * R ^ 2 / 2) *
        ((2 : ℝ) ^ Module.finrank ℝ E * latticeGaussianMass Λ t 0)) := hnorm
    _ = _ := by change _ = _ * _ * (latticeGaussianNormalizer Λ t * latticeGaussianMass Λ t 0); ring

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.GaussianTailRadius
noncomputable section
namespace OAI

section

namespace Erdos3

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (Λ : Submodule ℤ E) [DiscreteTopology Λ] [IsZLattice ℝ Λ]

theorem normalizedLatticeGaussian_origin_ge_one {t : ℝ} (ht : 0 < t) :
    1 ≤ normalizedLatticeGaussian Λ t 0 := by
  rw [normalizedLatticeGaussian_zero_eq_dual Λ ht]
  have h := (lattice_gaussian_summable (euclideanDualLattice Λ) (inv_pos.mpr ht) 0).le_tsum
    (0 : euclideanDualLattice Λ) (fun _ _ => (Real.exp_pos _).le)
  simpa only [latticeGaussianMass, Submodule.coe_zero, sub_zero, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0),
    mul_zero, Real.exp_zero] using h

theorem exists_short_dual_correlation {t R : ℝ} (ht : 0 < t) (hR : 0 ≤ R)
    (k : ℕ) (α : E) (N : ℕ)
    (htail : Real.exp (-Real.pi / t * R ^ 2 / 2) * (2 : ℝ) ^ Module.finrank ℝ E *
      normalizedLatticeGaussian Λ t 0 ≤ 1 / 4)
    (hsmall : latticeGaussianMean Λ t k α N < 1 / 2) :
    ∃ ξ : E, ξ ∈ euclideanDualLattice Λ ∧ ξ ≠ 0 ∧ ‖ξ‖ ≤ R ∧
      (8 * normalizedLatticeGaussian Λ t 0)⁻¹ < ‖monomialCharacterMean k α N ξ‖ := by
  classical
  let A := normalizedLatticeGaussian Λ t 0
  let w : euclideanDualLattice Λ → ℝ := fun ξ => Real.exp (-Real.pi / t * ‖(ξ : E)‖ ^ 2)
  let c : euclideanDualLattice Λ → ℂ := fun ξ => monomialCharacterMean k α N (ξ : E)
  have hA : 0 < A := normalizedLatticeGaussian_pos Λ ht 0
  have hw : Summable w := by
    simpa only [w, zero_sub, norm_neg, div_eq_mul_inv] using
      lattice_gaussian_summable (euclideanDualLattice Λ) (inv_pos.mpr ht) 0
  have hwA : (∑' ξ, w ξ) = A := by
    rw [show A = latticeGaussianMass (euclideanDualLattice Λ) t⁻¹ 0 from
      normalizedLatticeGaussian_zero_eq_dual Λ ht]
    simp only [w, latticeGaussianMass, zero_sub, norm_neg, div_eq_mul_inv]
  have htailsum : (∑' ξ : euclideanDualLattice Λ, if ‖(ξ : E)‖ ≤ R then 0 else w ξ) ≤ (1 / 4 : ℝ) := by
    have h := latticeGaussianTail_bound (euclideanDualLattice Λ) (inv_pos.mpr ht) hR
    rw [← normalizedLatticeGaussian_zero_eq_dual Λ ht] at h
    have he : (∑' ξ : euclideanDualLattice Λ, if ‖(ξ : E)‖ ≤ R then 0 else w ξ) =
        latticeGaussianTail (euclideanDualLattice Λ) t⁻¹ R := by
      apply tsum_congr
      intro ξ
      simp only [w, ← not_lt, ite_not, div_eq_mul_inv]
    rw [he]
    exact h.trans (by simpa only [div_eq_mul_inv] using htail)
  have hδA : (8 * A)⁻¹ * A = (1 / 8 : ℝ) := by field_simp
  have hmean : (∑' ξ, (w ξ : ℂ) * c ξ).re = latticeGaussianMean Λ t k α N := by
    have h := congrArg Complex.re (latticeGaussianMean_fourier Λ ht k α N)
    simpa only [Complex.ofReal_re, w, c] using h.symm
  obtain ⟨ξ, hξ, hξR, hlarge⟩ := exists_large_allowed_coefficient w c
    (fun ξ => ‖(ξ : E)‖ ≤ R) (0 : euclideanDualLattice Λ)
    hw (fun ξ => (Real.exp_pos _).le) (by simp [w]) (by simp [c])
    (fun ξ => monomialCharacterMean_norm_le_one k α N ξ) (by positivity : 0 ≤ (8 * A)⁻¹)
    hwA.le htailsum (by rw [hmean, hδA]; linarith)
  refine ⟨ξ, ξ.property, ?_, hξR, hlarge⟩
  intro he
  exact hξ (Subtype.ext he)

end Erdos3

end

section

namespace Erdos3

noncomputable def schmidtRadiusFactor (d : ℕ) (A : ℝ) : ℝ :=
  4 * ((d : ℝ) + Real.log A + 1)

theorem schmidtRadiusFactor_pos (d : ℕ) {A : ℝ} (hA : 1 ≤ A) :
    0 < schmidtRadiusFactor d A := by
  have hlog := Real.log_nonneg hA
  unfold schmidtRadiusFactor
  positivity

theorem gaussian_tail_radius_bound (d : ℕ) {A : ℝ} (hA : 1 ≤ A) :
    Real.exp (-Real.pi * (schmidtRadiusFactor d A) ^ 2 / 2) * (2 : ℝ) ^ d * A ≤ 1 / 4 := by
  have hApos : 0 < A := lt_of_lt_of_le zero_lt_one hA
  have hlog := Real.log_nonneg hA
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have htwo : (2 : ℝ) ^ d ≤ Real.exp (d : ℝ) := by
    have he : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) he d
    simpa only [← Real.exp_nat_mul, mul_one] using h
  have hexponent : -Real.pi * (schmidtRadiusFactor d A) ^ 2 / 2 + d + Real.log A ≤ -4 := by
    have hp : 1 ≤ Real.pi := by linarith [Real.pi_gt_three]
    have hsq := mul_nonneg (sub_nonneg.mpr hp) (sq_nonneg (schmidtRadiusFactor d A))
    unfold schmidtRadiusFactor at *
    nlinarith [sq_nonneg ((d : ℝ) + Real.log A)]
  have hsmall : Real.exp (-4 : ℝ) ≤ 1 / 4 := by
    rw [Real.exp_neg]
    rw [inv_eq_one_div]
    apply (div_le_iff₀ (Real.exp_pos 4)).mpr
    nlinarith [Real.add_one_le_exp (4 : ℝ)]
  calc
    _ ≤ Real.exp (-Real.pi * (schmidtRadiusFactor d A) ^ 2 / 2) * Real.exp (d : ℝ) * A :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left htwo (Real.exp_pos _).le) hApos.le
    _ = Real.exp (-Real.pi * (schmidtRadiusFactor d A) ^ 2 / 2 + d + Real.log A) := by
      rw [Real.exp_add, Real.exp_add, Real.exp_log hApos]
    _ ≤ Real.exp (-4 : ℝ) := Real.exp_le_exp.mpr hexponent
    _ ≤ _ := hsmall

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem exists_logarithmically_short_dual_correlation (Λ : Submodule ℤ E) [DiscreteTopology Λ]
    [IsZLattice ℝ Λ] {t : ℝ} (ht : 0 < t) (k : ℕ) (α : E) (N : ℕ)
    (hsmall : latticeGaussianMean Λ t k α N < 1 / 2) :
    ∃ ξ : E, ξ ∈ euclideanDualLattice Λ ∧ ξ ≠ 0 ∧
      ‖ξ‖ ≤ Real.sqrt t * schmidtRadiusFactor (Module.finrank ℝ E) (normalizedLatticeGaussian Λ t 0) ∧
      (8 * normalizedLatticeGaussian Λ t 0)⁻¹ < ‖monomialCharacterMean k α N ξ‖ := by
  have hA := normalizedLatticeGaussian_origin_ge_one Λ ht
  have hfactor := schmidtRadiusFactor_pos (Module.finrank ℝ E) hA
  apply exists_short_dual_correlation Λ ht (mul_nonneg (Real.sqrt_nonneg _) hfactor.le) k α N _ hsmall
  have h := gaussian_tail_radius_bound (Module.finrank ℝ E) hA
  have he : -Real.pi / t *
      (Real.sqrt t * schmidtRadiusFactor (Module.finrank ℝ E) (normalizedLatticeGaussian Λ t 0)) ^ 2 / 2 =
      -Real.pi * (schmidtRadiusFactor (Module.finrank ℝ E) (normalizedLatticeGaussian Λ t 0)) ^ 2 / 2 := by
    rw [mul_pow, Real.sq_sqrt ht.le]
    field_simp
  rwa [he]

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.LatticeGaussianDilation
noncomputable section
namespace OAI

section

namespace Erdos3

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem latticeGaussianMean_dilation (Λ : Submodule ℤ E) (t : ℝ) (k : ℕ) (α : E)
    (a : ℤ) (ha : a ≠ 0) (H N : ℕ) (hsize : |(a : ℝ)| * H ≤ N) :
    (2 * (H : ℝ) + 1) * latticeGaussianMean Λ t k ((a : ℝ) ^ k • α) H ≤
      (2 * (N : ℝ) + 1) * latticeGaussianMean Λ t k α N := by
  have h := symmetricInterval_sum_dilation
    (fun n => normalizedLatticeGaussian Λ t ((n : ℝ) ^ k • α))
    (fun n => normalizedLatticeGaussian_nonneg Λ t _) a ha H N hsize
  have hid (n : ℤ) : ((a * n : ℤ) : ℝ) ^ k • α =
      (n : ℝ) ^ k • ((a : ℝ) ^ k • α) := by
    rw [Int.cast_mul, mul_pow, smul_smul, mul_comm]
  simp only [hid] at h
  unfold latticeGaussianMean
  simp only [symmetricInterval_card, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
  rw [mul_div_cancel₀ _ (by positivity : 2 * (H : ℝ) + 1 ≠ 0),
    mul_div_cancel₀ _ (by positivity : 2 * (N : ℝ) + 1 ≠ 0)]
  exact h

theorem latticeGaussianMean_dilation_loss (Λ : Submodule ℤ E) (t : ℝ) (k : ℕ) (α : E)
    (a : ℤ) (ha : a ≠ 0) (H N : ℕ) {K : ℝ}
    (hsize : |(a : ℝ)| * H ≤ N) (hK : 1 ≤ K) (hlength : (N : ℝ) ≤ 2 * K * H) :
    latticeGaussianMean Λ t k ((a : ℝ) ^ k • α) H ≤
      2 * K * latticeGaussianMean Λ t k α N := by
  have h := latticeGaussianMean_dilation Λ t k α a ha H N hsize
  have hratio : 2 * (N : ℝ) + 1 ≤ 2 * K * (2 * H + 1) := by nlinarith
  have hnonneg := latticeGaussianMean_nonneg Λ t k α N
  have hh : 0 < 2 * (H : ℝ) + 1 := by positivity
  have hupper := mul_le_mul_of_nonneg_right hratio hnonneg
  nlinarith

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Polynomial.SchmidtShortDualVector
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators
open CircleFourier

theorem norm_linear_interval_sum (u v : ℤ) (a b : ℝ) :
    ‖∑ x ∈ Finset.Ico u v,
      character (((x : ℝ) * a + b : ℝ) : CircleFourier.Circle)‖ =
      ‖geometricCharacterSum (v - u).toNat (a : CircleFourier.Circle)‖ := by
  rw [sum_integerInterval_eq_range]
  have heq (n : ℕ) :
      character ((((u + (n : ℤ) : ℤ) : ℝ) * a + b : ℝ) : CircleFourier.Circle) =
        character (((u : ℝ) * a + b : ℝ) : CircleFourier.Circle) *
          character (n • (a : CircleFourier.Circle)) := by
    have hr : ((u + (n : ℤ) : ℤ) : ℝ) * a + b = (u : ℝ) * a + b + n • a := by
      simp only [Int.cast_add, Int.cast_natCast, nsmul_eq_mul]
      ring
    rw [hr, AddCircle.coe_add, AddCircle.coe_nsmul, character_add]
  simp_rw [heq]
  rw [← Finset.mul_sum, norm_mul, norm_character, one_mul]
  rfl

theorem linear_interval_inverse (u v : ℤ) (a b : ℝ) {S : ℝ} (hS : 0 < S)
    (hlarge : S ≤ ‖∑ x ∈ Finset.Ico u v,
      character (((x : ℝ) * a + b : ℝ) : CircleFourier.Circle)‖) :
    integerDistance (a : CircleFourier.Circle) ≤ 1 / (2 * S) := by
  rw [norm_linear_interval_sum] at hlarge
  have h := two_mul_integerDistance_mul_norm_geometricCharacterSum_le_one
    (v - u).toNat (a : CircleFourier.Circle)
  have hmul := mul_le_mul_of_nonneg_left hlarge
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2)
      (integerDistance_nonneg (a : CircleFourier.Circle)))
  apply (le_div_iff₀ (by positivity : 0 < 2 * S)).mpr
  nlinarith only [h, hmul]

theorem polynomial_linear_eval (P : Polynomial ℝ) (hP : P.natDegree ≤ 1) (x : ℝ) :
    P.eval x = x * P.coeff 1 + P.coeff 0 := by
  conv_lhs => rw [Polynomial.eq_X_add_C_of_natDegree_le_one hP]
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  ring

theorem linear_polynomial_interval_inverse (P : Polynomial ℝ) (hP : P.natDegree ≤ 1)
    (u v : ℤ) {S : ℝ} (hS : 0 < S)
    (hlarge : S ≤ ‖∑ x ∈ Finset.Ico u v,
      character ((P.eval (x : ℝ) : ℝ) : CircleFourier.Circle)‖) :
    integerDistance (P.coeff 1 : CircleFourier.Circle) ≤ 1 / (2 * S) := by
  simp_rw [polynomial_linear_eval P hP] at hlarge
  exact linear_interval_inverse u v (P.coeff 1) (P.coeff 0) hS hlarge

end Erdos3

end

section

namespace Erdos3

open Polynomial
open scoped NNReal

theorem affine_comp_top_coeff (P : Polynomial ℝ) {k : ℕ} (hP : P.natDegree ≤ k)
    (a q : ℝ) (hq : q ≠ 0) :
    (P.comp (C q * X + C a)).coeff k = P.coeff k * q ^ k := by
  have hdeg : (P.comp (C q * X + C a)).natDegree = P.natDegree := by
    rw [natDegree_comp, natDegree_linear hq, mul_one]
  by_cases heq : P.natDegree = k
  · have hc := coeff_comp_degree_mul_degree (p := P) (q := C q * X + C a)
      (by rw [natDegree_linear hq]; decide)
    rw [natDegree_linear hq, mul_one, leadingCoeff_linear hq, heq] at hc
    simpa only [Polynomial.leadingCoeff, heq] using hc
  · have hlt : P.natDegree < k := lt_of_le_of_ne hP heq
    rw [coeff_eq_zero_of_natDegree_lt (hdeg ▸ hlt),
      coeff_eq_zero_of_natDegree_lt hlt, zero_mul]

noncomputable def affinePhaseRemainder (P : Polynomial ℝ) (k : ℕ) (a q : ℝ) :
    Polynomial ℝ := (P.comp (C q * X + C a)).erase k

theorem affinePhaseRemainder_degree (P : Polynomial ℝ) {k : ℕ}
    (hP : P.natDegree ≤ k + 1) (a q : ℝ) (hq : q ≠ 0) :
    (affinePhaseRemainder P (k + 1) a q).natDegree ≤ k := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro n hn
  by_cases heq : n = k + 1
  · simp [affinePhaseRemainder, heq]
  · rw [affinePhaseRemainder, erase_ne _ heq]
    apply coeff_eq_zero_of_natDegree_lt
    rw [natDegree_comp, natDegree_linear hq, mul_one]
    omega

theorem affinePhaseRemainder_eval (P : Polynomial ℝ) {k : ℕ}
    (hP : P.natDegree ≤ k) (a q x : ℝ) (hq : q ≠ 0) :
    P.eval (a + q * x) = (affinePhaseRemainder P k a q).eval x +
      (P.coeff k * q ^ k) * x ^ k := by
  have heq := congrArg (fun Q : Polynomial ℝ => Q.eval x)
    (monomial_add_erase (P.comp (C q * X + C a)) k)
  rw [eval_add, eval_monomial, affine_comp_top_coeff P hP a q hq] at heq
  simpa only [affinePhaseRemainder, eval_comp, eval_add, eval_mul, eval_C, eval_X,
    add_comm (q * x) a, add_comm] using heq.symm

theorem affinePhaseRemainder_error (P : Polynomial ℝ) {k H : ℕ}
    (hP : P.natDegree ≤ k) (a q : ℝ) (hq : q ≠ 0) (m : ℤ) {τ : ℝ}
    (hτ : 0 ≤ τ) (happrox : |P.coeff k * q ^ k - m| ≤ τ)
    {j : ℕ} (hj : j < H) :
    |P.eval (a + q * j) -
      ((affinePhaseRemainder P k a q).eval (j : ℝ) + ((m * (j : ℤ) ^ k : ℤ) : ℝ))| ≤
      τ * (H : ℝ) ^ k := by
  have hjR : (j : ℝ) ≤ H := by exact_mod_cast hj.le
  calc
    _ = |(P.coeff k * q ^ k - m) * (j : ℝ) ^ k| := by
      rw [affinePhaseRemainder_eval P hP a q j hq]
      push_cast
      congr 1
      ring
    _ = |P.coeff k * q ^ k - m| * (j : ℝ) ^ k := by
      rw [abs_mul, abs_of_nonneg (pow_nonneg (Nat.cast_nonneg j : (0 : ℝ) ≤ j) k)]
    _ ≤ τ * (H : ℝ) ^ k :=
      mul_le_mul happrox (pow_le_pow_left₀ (Nat.cast_nonneg _) hjR k)
        (pow_nonneg (Nat.cast_nonneg _) _) hτ

theorem polynomial_torus_degree_reduction {ι : Type*} [Fintype ι]
    (P : ι → Polynomial ℝ) {k H : ℕ} (hP : ∀ i, (P i).natDegree ≤ k + 1)
    (a q : ℝ) (hq : q ≠ 0) (m : ι → ℤ) {τ : ℝ} (hτ : 0 ≤ τ)
    (happrox : ∀ i, |(P i).coeff (k + 1) * q ^ (k + 1) - m i| ≤ τ)
    {F : (ι → ℝ) → ℝ} {L : ℝ≥0} (hF : LipschitzWith L F)
    (hperiod : ∀ x : ι → ℝ, ∀ m : ι → ℤ, F (fun i => x i + m i) = F x) :
    ∃ R : ι → Polynomial ℝ, (∀ i, (R i).natDegree ≤ k) ∧
      ∀ j < H, dist (F (fun i => (P i).eval (a + q * j)))
        (F (fun i => (R i).eval (j : ℝ))) ≤ L * (τ * (H : ℝ) ^ (k + 1)) := by
  refine ⟨fun i => affinePhaseRemainder (P i) (k + 1) a q,
    fun i => affinePhaseRemainder_degree (P i) (hP i) a q hq, ?_⟩
  intro j hj
  apply periodic_lipschitz_dist_le_of_integer_approx hF hperiod
    _ _ (fun i => m i * (j : ℤ) ^ (k + 1)) (mul_nonneg hτ (by positivity))
  intro i
  exact affinePhaseRemainder_error (P i) (hP i) a q hq (m i) hτ (happrox i) hj

end Erdos3

end

section

namespace Erdos3

open Polynomial

noncomputable def polynomialShiftDifference (P : Polynomial ℝ) (h : ℝ) : Polynomial ℝ :=
  P - P.comp (X + C h)

theorem polynomialShiftDifference_eval (P : Polynomial ℝ) (h x : ℝ) :
    (polynomialShiftDifference P h).eval x = P.eval x - P.eval (x + h) := by
  simp only [polynomialShiftDifference, eval_sub, eval_comp, eval_add, eval_X, eval_C]

theorem polynomialShiftDifference_degree (P : Polynomial ℝ) {k : ℕ}
    (hP : P.natDegree ≤ k + 1) (h : ℝ) :
    (polynomialShiftDifference P h).natDegree ≤ k := by
  have htop : (P.comp (X + C h)).coeff (k + 1) = P.coeff (k + 1) := by
    simpa only [C_1, one_mul, one_pow, mul_one] using
      affine_comp_top_coeff P hP h 1 one_ne_zero
  have hdeg : (P.comp (X + C h)).natDegree = P.natDegree := by
    rw [natDegree_comp, natDegree_X_add_C, mul_one]
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro n hn
  rw [polynomialShiftDifference, coeff_sub]
  by_cases heq : n = k + 1
  · rw [heq, htop, sub_self]
  · have hlt : P.natDegree < n := by omega
    rw [coeff_eq_zero_of_natDegree_lt hlt,
      coeff_eq_zero_of_natDegree_lt (hdeg.trans_lt hlt), sub_self]

theorem affine_shift_next_coeff (P : Polynomial ℝ) {k : ℕ}
    (hP : P.natDegree ≤ k + 1) (h : ℝ) :
    (P.comp (X + C h)).coeff k = P.coeff k + (k + 1 : ℝ) * h * P.coeff (k + 1) := by
  have hD : (hasseDeriv k P).natDegree ≤ 1 := by
    apply (natDegree_hasseDeriv_le P k).trans
    omega
  rw [← taylor_apply, taylor_coeff]
  conv_lhs => rw [eq_X_add_C_of_natDegree_le_one hD]
  simp only [eval_add, eval_mul, eval_C, eval_X, hasseDeriv_coeff, zero_add,
    Nat.choose_self, Nat.cast_one, one_mul]
  rw [Nat.add_comm 1 k, Nat.choose_succ_self_right]
  push_cast
  ring

theorem polynomialShiftDifference_top_coeff (P : Polynomial ℝ) {k : ℕ}
    (hP : P.natDegree ≤ k + 1) (h : ℝ) :
    (polynomialShiftDifference P h).coeff k = -(k + 1 : ℝ) * h * P.coeff (k + 1) := by
  rw [polynomialShiftDifference, coeff_sub, affine_shift_next_coeff P hP h]
  ring

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators
open CircleFourier

noncomputable def intervalPolynomialPhase (N : ℕ) (P : Polynomial ℝ) (x : ℤ) : ℂ :=
  if x ∈ Finset.Ico (0 : ℤ) (N : ℤ) then character ((P.eval (x : ℝ) : ℝ) : CircleFourier.Circle) else 0

theorem intervalPolynomialPhase_support (N : ℕ) (P : Polynomial ℝ) (x : ℤ)
    (hx : x ∉ Finset.Ico (0 : ℤ) (N : ℤ)) : intervalPolynomialPhase N P x = 0 := by
  simp only [intervalPolynomialPhase, ite_eq_right hx]

theorem intervalPolynomialPhase_norm_le (N : ℕ) (P : Polynomial ℝ) (x : ℤ) :
    ‖intervalPolynomialPhase N P x‖ ≤ 1 := by
  unfold intervalPolynomialPhase
  split_ifs <;> simp only [norm_character, norm_zero, le_refl, zero_le_one]

theorem intervalPolynomialPhase_sum (N : ℕ) (P : Polynomial ℝ) :
    (∑ x ∈ Finset.Ico (0 : ℤ) (N : ℤ), intervalPolynomialPhase N P x) =
      ∑ x ∈ Finset.Ico (0 : ℤ) (N : ℤ), character ((P.eval (x : ℝ) : ℝ) : CircleFourier.Circle) := by
  apply Finset.sum_congr rfl
  intro x hx
  simp only [intervalPolynomialPhase, ite_eq_left hx]

theorem integerInterval_overlap (N : ℕ) (h : ℤ) :
    (Finset.Ico (0 : ℤ) (N : ℤ)).filter (fun x => x + h ∈ Finset.Ico (0 : ℤ) (N : ℤ)) =
      Finset.Ico (max 0 (-h)) (min (N : ℤ) ((N : ℤ) - h)) := by
  ext x
  simp only [Finset.mem_filter, Finset.mem_Ico, max_le_iff, lt_min_iff]
  omega

theorem intervalPolynomialPhase_correlation (N : ℕ) (P : Polynomial ℝ) (h : ℤ) :
    shiftCorrelation (Finset.Ico (0 : ℤ) (N : ℤ)) (intervalPolynomialPhase N P) h =
      ∑ x ∈ Finset.Ico (max 0 (-h)) (min (N : ℤ) ((N : ℤ) - h)),
        character (((polynomialShiftDifference P (h : ℝ)).eval (x : ℝ) : ℝ) : CircleFourier.Circle) := by
  rw [← integerInterval_overlap, Finset.sum_filter]
  unfold shiftCorrelation
  apply Finset.sum_congr rfl
  intro x hx
  by_cases hxh : x + h ∈ Finset.Ico (0 : ℤ) (N : ℤ)
  · simp only [intervalPolynomialPhase, ite_eq_left hx, ite_eq_left hxh,
      polynomialShiftDifference_eval, Int.cast_add]
    rw [AddCircle.coe_sub, sub_eq_add_neg, character_add, character_neg]
  · simp only [intervalPolynomialPhase, ite_eq_left hx, ite_eq_right hxh,
      star_zero, mul_zero]

theorem integerInterval_overlap_card_lower (N H : ℕ) (h : ℤ)
    (hh : |h| < (H : ℤ)) :
    N - H ≤ (Finset.Ico (max 0 (-h)) (min (N : ℤ) ((N : ℤ) - h))).card := by
  simp only [Int.card_Ico]
  have hbounds := abs_lt.mp hh
  omega

theorem polynomial_weyl_step (P : Polynomial ℝ) {k N H : ℕ}
    (hP : P.natDegree ≤ k + 1) (hN : 0 < N) (hH : H ≤ N)
    {δ : ℝ} (hδ : 0 < δ) (hshift : 8 ≤ δ ^ 2 * H)
    (hscore : δ * N ≤ ‖∑ x ∈ Finset.Ico (0 : ℤ) (N : ℤ),
      character ((P.eval (x : ℝ) : ℝ) : CircleFourier.Circle)‖) :
    ∃ (h : ℤ) (R : Polynomial ℝ), h ≠ 0 ∧ |h| < (H : ℤ) ∧ R.natDegree ≤ k ∧
      R.coeff k = -(k + 1 : ℝ) * (h : ℝ) * P.coeff (k + 1) ∧
      N - H ≤ (Finset.Ico (max 0 (-h)) (min (N : ℤ) ((N : ℤ) - h))).card ∧
      δ ^ 2 * N / 4 ≤ ‖∑ x ∈ Finset.Ico (max 0 (-h)) (min (N : ℤ) ((N : ℤ) - h)),
        character ((R.eval (x : ℝ) : ℝ) : CircleFourier.Circle)‖ := by
  obtain ⟨h, hh, hbound, hcorr⟩ := exists_large_interval_shift (intervalPolynomialPhase N P)
    hN hH (intervalPolynomialPhase_support N P)
    (fun x _ => intervalPolynomialPhase_norm_le N P x) hδ hshift
    (by rwa [intervalPolynomialPhase_sum])
  refine ⟨h, polynomialShiftDifference P (h : ℝ), hh, hbound,
    polynomialShiftDifference_degree P hP (h : ℝ),
    polynomialShiftDifference_top_coeff P hP (h : ℝ),
    integerInterval_overlap_card_lower N H h hbound, ?_⟩
  rwa [intervalPolynomialPhase_correlation] at hcorr

theorem many_polynomial_weyl_shifts (P : Polynomial ℝ) {k N H : ℕ}
    (hP : P.natDegree ≤ k + 1) (hN : 0 < N) (hH : H ≤ N)
    {δ : ℝ} (hδ : 0 < δ) (hshift : 8 ≤ δ ^ 2 * H)
    (hscore : δ * N ≤ ‖∑ x ∈ Finset.Ico (0 : ℤ) (N : ℤ),
      character ((P.eval (x : ℝ) : ℝ) : CircleFourier.Circle)‖) :
    ∃ D : Finset ℤ, δ ^ 2 * H / 8 ≤ (D.card : ℝ) ∧
      ∀ h ∈ D, h ≠ 0 ∧ |h| < (H : ℤ) ∧
        ∃ R : Polynomial ℝ, R.natDegree ≤ k ∧
          R.coeff k = -(k + 1 : ℝ) * (h : ℝ) * P.coeff (k + 1) ∧
          N - H ≤ (Finset.Ico (max 0 (-h)) (min (N : ℤ) ((N : ℤ) - h))).card ∧
          δ ^ 2 * N / 8 ≤ ‖∑ x ∈ Finset.Ico (max 0 (-h)) (min (N : ℤ) ((N : ℤ) - h)),
            character ((R.eval (x : ℝ) : ℝ) : CircleFourier.Circle)‖ := by
  obtain ⟨D, hD, hgood⟩ := many_large_interval_shifts (intervalPolynomialPhase N P)
    hN hH (intervalPolynomialPhase_support N P)
    (fun x _ => intervalPolynomialPhase_norm_le N P x) hδ hshift
    (by rwa [intervalPolynomialPhase_sum])
  refine ⟨D, hD, ?_⟩
  intro h hh
  obtain ⟨hne, hbound, hcorr⟩ := hgood h hh
  refine ⟨hne, hbound, polynomialShiftDifference P (h : ℝ),
    polynomialShiftDifference_degree P hP (h : ℝ),
    polynomialShiftDifference_top_coeff P hP (h : ℝ),
    integerInterval_overlap_card_lower N H h hbound, ?_⟩
  rwa [intervalPolynomialPhase_correlation] at hcorr

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators
open Polynomial CircleFourier

theorem polynomial_translate_degree (P : Polynomial ℝ) (u : ℝ) :
    (P.comp (X + C u)).natDegree = P.natDegree := by
  rw [natDegree_comp, natDegree_X_add_C, mul_one]

theorem polynomial_translate_top_coeff (P : Polynomial ℝ) {k : ℕ}
    (hP : P.natDegree ≤ k) (u : ℝ) :
    (P.comp (X + C u)).coeff k = P.coeff k := by
  simpa only [C_1, one_mul, one_pow, mul_one] using affine_comp_top_coeff P hP u 1 one_ne_zero

theorem polynomial_interval_sum_translate (P : Polynomial ℝ) (u v : ℤ) :
    (∑ x ∈ Finset.Ico u v, character ((P.eval (x : ℝ) : ℝ) : CircleFourier.Circle)) =
      ∑ x ∈ Finset.Ico (0 : ℤ) ((v - u).toNat : ℤ),
        character (((P.comp (X + C (u : ℝ))).eval (x : ℝ) : ℝ) : CircleFourier.Circle) := by
  rw [sum_integerInterval_eq_range, sum_integerInterval_eq_range]
  simp only [sub_zero, Int.toNat_natCast, zero_add]
  apply Finset.sum_congr rfl
  intro n hn
  simp only [Int.cast_add, Int.cast_natCast, eval_comp, eval_add, eval_X, eval_C]
  rw [add_comm (n : ℝ) (u : ℝ)]

theorem integerInterval_overlap_length (N : ℕ) (h : ℤ) :
    (Finset.Ico (max 0 (-h)) (min (N : ℤ) ((N : ℤ) - h))).card =
      (min (N : ℤ) ((N : ℤ) - h) - max 0 (-h)).toNat := Int.card_Ico _ _

theorem integerInterval_overlap_card_le (N : ℕ) (h : ℤ) :
    (Finset.Ico (max 0 (-h)) (min (N : ℤ) ((N : ℤ) - h))).card ≤ N := by
  rw [← integerInterval_overlap]
  have hh := Finset.card_filter_le (Finset.Ico (0 : ℤ) (N : ℤ))
    (fun x => x + h ∈ Finset.Ico (0 : ℤ) (N : ℤ))
  simpa only [Int.card_Ico, sub_zero, Int.toNat_natCast] using hh

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators
open CircleFourier

theorem quadratic_weyl_many_multiples (P : Polynomial ℝ) {N H : ℕ}
    (hP : P.natDegree ≤ 2) (hN : 0 < N) (hH : H ≤ N)
    {δ : ℝ} (hδ : 0 < δ) (hshift : 8 ≤ δ ^ 2 * H)
    (hscore : δ * N ≤ ‖∑ x ∈ Finset.Ico (0 : ℤ) (N : ℤ),
      character ((P.eval (x : ℝ) : ℝ) : CircleFourier.Circle)‖) :
    ∃ D : Finset ℤ, δ ^ 2 * H / 8 ≤ (D.card : ℝ) ∧
      ∀ h ∈ D, h ≠ 0 ∧ |h| < (H : ℤ) ∧
        |2 * (h : ℝ) * P.coeff 2 - round (2 * (h : ℝ) * P.coeff 2)| ≤
          4 / (δ ^ 2 * N) := by
  obtain ⟨D, hD, hgood⟩ := many_polynomial_weyl_shifts P (k := 1) hP hN hH hδ hshift hscore
  refine ⟨D, hD, ?_⟩
  intro h hh
  obtain ⟨hne, hbound, R, hR, hcoeff, _, hlarge⟩ := hgood h hh
  refine ⟨hne, hbound, ?_⟩
  have hpos : (0 : ℝ) < δ ^ 2 * N := mul_pos (sq_pos_of_pos hδ) (Nat.cast_pos.mpr hN)
  have happrox := linear_polynomial_interval_inverse R hR _ _ (div_pos hpos (by norm_num)) hlarge
  have hcoeff' : R.coeff 1 = -(2 * (h : ℝ) * P.coeff 2) := by
    rw [hcoeff]
    ring
  rw [hcoeff', AddCircle.coe_neg, integerDistance_neg, integerDistance_coe] at happrox
  convert happrox using 1
  field_simp
  ring

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators
open CircleFourier

noncomputable def polynomialExponentialSum (P : Polynomial ℝ) (N : ℕ) : ℂ :=
  ∑ x ∈ Finset.Ico (0 : ℤ) (N : ℤ), character ((P.eval (x : ℝ) : ℝ) : CircleFourier.Circle)

def LeadingWeylBound (k B K : ℕ) : Prop :=
  ∀ (P : Polynomial ℝ), P.natDegree ≤ k → ∀ N : ℕ, 0 < N → K ≤ N →
    (N : ℝ) / B ≤ ‖polynomialExponentialSum P N‖ →
    ∃ q : ℕ, 0 < q ∧ q ≤ K ∧ ∃ p : ℤ,
      |(q : ℝ) * P.coeff k - p| ≤ (K : ℝ) / (N : ℝ) ^ k

theorem leadingWeylBound_one {B : ℕ} (hB : 1 ≤ B) : LeadingWeylBound 1 B B := by
  intro P hP N hN hBN hscore
  have hBR : (0 : ℝ) < B := by exact_mod_cast hB
  have hNR : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have h := linear_polynomial_interval_inverse P hP 0 N (div_pos hNR hBR) hscore
  rw [integerDistance_coe] at h
  refine ⟨1, by decide, hB, round (P.coeff 1), ?_⟩
  simp only [Nat.cast_one, one_mul, pow_one]
  calc
    _ ≤ 1 / (2 * ((N : ℝ) / B)) := h
    _ = (B : ℝ) / (2 * N) := by field_simp
    _ ≤ (B : ℝ) / N := div_le_div_of_nonneg_left hBR.le hNR (by linarith)

theorem LeadingWeylBound.on_integer_interval {k B K : ℕ} (hbound : LeadingWeylBound k B K)
    (P : Polynomial ℝ) (hP : P.natDegree ≤ k) (u v : ℤ)
    (hM : 0 < (v - u).toNat) (hKM : K ≤ (v - u).toNat)
    (hscore : ((v - u).toNat : ℝ) / B ≤
      ‖∑ x ∈ Finset.Ico u v, character ((P.eval (x : ℝ) : ℝ) : CircleFourier.Circle)‖) :
    ∃ q : ℕ, 0 < q ∧ q ≤ K ∧ ∃ p : ℤ,
      |(q : ℝ) * P.coeff k - p| ≤ (K : ℝ) / ((v - u).toNat : ℝ) ^ k := by
  rw [polynomial_interval_sum_translate] at hscore
  obtain ⟨q, hq, hqK, p, hp⟩ := hbound (P.comp (Polynomial.X + Polynomial.C (u : ℝ)))
    (by rwa [polynomial_translate_degree]) (v - u).toNat hM hKM hscore
  rw [polynomial_translate_top_coeff P hP] at hp
  exact ⟨q, hq, hqK, p, hp⟩

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators
open CircleFourier

theorem quadratic_weyl_inverse_with_denominator_scale (P : Polynomial ℝ) {N Q : ℕ}
    (hP : P.natDegree ≤ 2) (hN : 0 < N) (hQ : 0 < Q)
    {δ : ℝ} (hδ : 0 < δ) (hδone : δ ≤ 1)
    (hQsize : 32 ≤ δ ^ 2 * Q) (hNsize : 512 * Q ≤ δ ^ 4 * N)
    (hscore : δ * N ≤ ‖∑ x ∈ Finset.Ico (0 : ℤ) (N : ℤ),
      character ((P.eval (x : ℝ) : ℝ) : CircleFourier.Circle)‖) :
    ∃ q : ℕ, 0 < q ∧ q ≤ 2 * Q ∧ ∃ p : ℤ,
      |(q : ℝ) * P.coeff 2 - p| ≤ 768 * Q / (δ ^ 4 * (N : ℝ) ^ 2) := by
  have hδsq : 0 < δ ^ 2 := sq_pos_of_pos hδ
  have hδsqone : δ ^ 2 ≤ 1 := by nlinarith
  have hNR : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hQR : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
  have hden : 0 < δ ^ 2 * N := mul_pos hδsq hNR
  have hNH : 32 ≤ δ ^ 2 * N := by
    have hpower : δ ^ 4 ≤ δ ^ 2 := by nlinarith [sq_nonneg (δ ^ 2 - 1)]
    have hh := mul_le_mul_of_nonneg_right hpower hNR.le
    nlinarith only [hNsize, hQR, hh]
  obtain ⟨D, hD, hgood⟩ := quadratic_weyl_many_multiples P hP hN le_rfl hδ
    (by linarith only [hNH]) hscore
  have hfrac : (Q : ℝ) * (4 / (δ ^ 2 * N)) ≤ δ ^ 2 / 128 := by
    rw [← mul_div_assoc]
    apply (div_le_iff₀ hden).mpr
    nlinarith only [hNsize]
  have hsmall : 16 * ((Q : ℝ) * (4 / (δ ^ 2 * N))) ≤ δ ^ 2 / 8 := by
    linarith only [hfrac]
  have hcap : (Q : ℝ) * (4 / (δ ^ 2 * N)) ≤ 1 := by
    linarith only [hfrac, hδsqone]
  have hclose : ∀ h ∈ D,
      |(h : ℝ) * (2 * P.coeff 2) - round ((h : ℝ) * (2 * P.coeff 2))| ≤
        4 / (δ ^ 2 * N) := by
    intro h hh
    have hid : (h : ℝ) * (2 * P.coeff 2) = 2 * (h : ℝ) * P.coeff 2 := by ring
    rw [hid]
    exact (hgood h hh).2.2
  obtain ⟨q, hq, hqQ, p, happrox⟩ := many_multiples_rational_approximation D
    (fun h => round ((h : ℝ) * (2 * P.coeff 2))) hN hQ
    (div_pos hδsq (by norm_num)) (div_nonneg (by norm_num) hden.le)
    (by nlinarith only [hQsize]) (by nlinarith only [hNH]) hsmall hcap
    (by convert hD using 1; ring) (fun h hh => (hgood h hh).2.1.le) hclose
  refine ⟨2 * q, by omega, by omega, p, ?_⟩
  have hlhs : ((2 * q : ℕ) : ℝ) * P.coeff 2 = (q : ℝ) * (2 * P.coeff 2) := by
    push_cast
    ring
  have hrhs : 24 * (Q : ℝ) * (4 / (δ ^ 2 * N)) / ((δ ^ 2 / 8) * N) =
      768 * Q / (δ ^ 4 * (N : ℝ) ^ 2) := by
    field_simp
    ring
  rw [hlhs, ← hrhs]
  exact happrox

theorem quadratic_weyl_inverse (P : Polynomial ℝ) {N : ℕ}
    (hP : P.natDegree ≤ 2) (hN : 0 < N)
    {δ : ℝ} (hδ : 0 < δ) (hδone : δ ≤ 1) (hNsize : 32768 ≤ δ ^ 6 * N)
    (hscore : δ * N ≤ ‖∑ x ∈ Finset.Ico (0 : ℤ) (N : ℤ),
      character ((P.eval (x : ℝ) : ℝ) : CircleFourier.Circle)‖) :
    ∃ q : ℕ, 0 < q ∧ (q : ℝ) ≤ 66 / δ ^ 2 ∧ ∃ p : ℤ,
      |(q : ℝ) * P.coeff 2 - p| ≤ 25344 / (δ ^ 6 * (N : ℝ) ^ 2) := by
  let Q := ⌈32 / δ ^ 2⌉₊
  have hδsq : 0 < δ ^ 2 := sq_pos_of_pos hδ
  have hδsqone : δ ^ 2 ≤ 1 := by nlinarith
  have hQ : 0 < Q := Nat.ceil_pos.mpr (div_pos (by norm_num) hδsq)
  have hQsize : 32 ≤ δ ^ 2 * Q := by
    have h := (div_le_iff₀ hδsq).mp (Nat.le_ceil (32 / δ ^ 2))
    simpa only [mul_comm] using h
  have hQbound : (Q : ℝ) * δ ^ 2 ≤ 33 := by
    have hc := Nat.ceil_lt_add_one (show 0 ≤ 32 / δ ^ 2 by positivity)
    have hm := mul_lt_mul_of_pos_right hc hδsq
    have hid : (32 / δ ^ 2 + 1) * δ ^ 2 = 32 + δ ^ 2 := by
      field_simp
    rw [hid] at hm
    change (Q : ℝ) * δ ^ 2 < 32 + δ ^ 2 at hm
    linarith only [hm, hδsqone]
  have hsize : 512 * (Q : ℝ) ≤ δ ^ 4 * N := by
    apply (mul_le_mul_iff_left₀ hδsq).mp
    nlinarith only [hNsize, hQbound]
  obtain ⟨q, hq, hqQ, p, happrox⟩ := quadratic_weyl_inverse_with_denominator_scale
    P hP hN hQ hδ hδone hQsize hsize hscore
  refine ⟨q, hq, ?_, p, happrox.trans ?_⟩
  · apply (le_div_iff₀ hδsq).mpr
    have hqQ' : (q : ℝ) ≤ 2 * Q := by exact_mod_cast hqQ
    have hm := mul_le_mul_of_nonneg_right hqQ' hδsq.le
    nlinarith only [hm, hQbound]
  · have hid : 768 * (Q : ℝ) / (δ ^ 4 * (N : ℝ) ^ 2) =
        (768 * ((Q : ℝ) * δ ^ 2)) / (δ ^ 6 * (N : ℝ) ^ 2) := by
      field_simp
    rw [hid]
    apply div_le_div_of_nonneg_right _ (by positivity)
    nlinarith only [hQbound]

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators
open CircleFourier

theorem LeadingWeylBound.step {k B K : ℕ} (hk : 0 < k) (hB : 2 ≤ B) (hK : 0 < K)
    (ih : LeadingWeylBound k (8 * B ^ 2) K) :
    LeadingWeylBound (k + 1) B (weylNextBudget k B K) := by
  classical
  intro P hP N hN hbudget hscore
  obtain ⟨hb₁, hb₂, hb₃, hb₄, hb₅, hb₆⟩ := weylNextBudget_bounds k B K
  have h₂K := hb₁.trans hbudget
  have h₃₂ := hb₂.trans hbudget
  have hQbound := hb₃.trans hbudget
  have hsmallbound := hb₄.trans hbudget
  have hBpos : 0 < B := by omega
  have hBsq : 0 < B ^ 2 := pow_pos hBpos 2
  have hN₂ : 2 ≤ N := by omega
  have hBR : (0 : ℝ) < B := Nat.cast_pos.mpr hBpos
  have hKR : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hNR : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hδ : 0 < 1 / (B : ℝ) := one_div_pos.mpr hBR
  have hshift : 8 ≤ (1 / (B : ℝ)) ^ 2 * (N / 2 : ℕ) := by
    have hh : 8 * B ^ 2 ≤ N / 2 := by omega
    have hhR : (8 : ℝ) * (B : ℝ) ^ 2 ≤ (N / 2 : ℕ) := by exact_mod_cast hh
    calc
      8 ≤ (N / 2 : ℕ) / (B : ℝ) ^ 2 := (le_div_iff₀ (by positivity)).mpr hhR
      _ = (1 / (B : ℝ)) ^ 2 * (N / 2 : ℕ) := by field_simp
  have hscore' : (1 / (B : ℝ)) * N ≤ ‖polynomialExponentialSum P N‖ := by
    have hid : (1 / (B : ℝ)) * N = (N : ℝ) / B := by ring
    rwa [hid]
  obtain ⟨D, hDsize, hDgood⟩ := many_polynomial_weyl_shifts P hP hN (Nat.div_le_self N 2)
    hδ hshift hscore'
  let α : ℝ := -(k + 1 : ℝ) * P.coeff (k + 1)
  have hchoice : ∀ h : ℤ, ∃ (q : ℕ) (p : ℤ), (0 < q ∧ q ≤ K) ∧
      (h ∈ D → |(q : ℝ) * ((h : ℝ) * α) - p| ≤ weylShiftError k N K) := by
    intro h
    by_cases hh : h ∈ D
    · obtain ⟨hne, hshort, R, hR, hcoeff, hlength, hlarge⟩ := hDgood h hh
      let u := max 0 (-h)
      let v := min (N : ℤ) ((N : ℤ) - h)
      let M := (v - u).toNat
      have hML : N - N / 2 ≤ M := by
        simpa only [Int.card_Ico] using hlength
      have hKM : K ≤ M := by omega
      have hM : 0 < M := lt_of_lt_of_le hK hKM
      have hMN : M ≤ N := by
        simpa only [Int.card_Ico] using integerInterval_overlap_card_le N h
      have hMbias : (M : ℝ) / (8 * B ^ 2 : ℕ) ≤
          ‖∑ x ∈ Finset.Ico u v, character ((R.eval (x : ℝ) : ℝ) : CircleFourier.Circle)‖ := by
        calc
          _ ≤ (N : ℝ) / (8 * B ^ 2 : ℕ) :=
            div_le_div_of_nonneg_right (Nat.cast_le.mpr hMN) (by positivity)
          _ = (1 / (B : ℝ)) ^ 2 * N / 8 := by push_cast; field_simp
          _ ≤ _ := hlarge
      obtain ⟨q, hq, hqK, p, hp⟩ := ih.on_integer_interval R hR u v hM hKM hMbias
      refine ⟨q, p, ⟨hq, hqK⟩, fun _ => ?_⟩
      have hid : R.coeff k = (h : ℝ) * α := by rw [hcoeff]; dsimp [α]; ring
      rw [hid] at hp
      exact hp.trans (weylShiftError_of_half_length hM hN (by omega))
    · exact ⟨1, 0, ⟨by decide, hK⟩, fun hd => (hh hd).elim⟩
  choose q p hq hp using hchoice
  have hsmall := weylShiftError_small hk hBpos hK hN hsmallbound
  have hρ := weylShiftDensity_pos hBpos hK
  have hρone := weylShiftDensity_le_one hBpos hK
  have hρQ := weylShiftDensity_mul_denom hBpos hK
  have hρN : 4 ≤ weylShiftDensity B K * N := by
    rw [← hρQ]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hQbound) hρ.le
  obtain ⟨r, hr, hrQK, m, hm⟩ := varying_denominator_multiples_approximation D q p
    hN hK (weylShiftDenom_pos hBpos hK) hρ
    (by unfold weylShiftError; positivity) hρQ.ge hρN hsmall
    (by linarith only [hsmall, hρone])
    ((weylShiftDensity_card_bound hBpos hK hN₂).trans hDsize)
    (fun h hh => (hDgood h hh).2.1.le.trans (by exact_mod_cast Nat.div_le_self N 2))
    (fun h _ => hq h) hp
  refine ⟨(k + 1) * r, Nat.mul_pos (by omega) hr, ?_, -m, ?_⟩
  · calc
      (k + 1) * r ≤ (k + 1) * (weylShiftDenom B K * K) := Nat.mul_le_mul_left _ hrQK
      _ = 128 * (k + 1) * B ^ 2 * K ^ 2 := by unfold weylShiftDenom; ring
      _ ≤ _ := hb₅
  · have hid : (((k + 1) * r : ℕ) : ℝ) * P.coeff (k + 1) - ((-m : ℤ) : ℝ) =
        -((r : ℝ) * α - m) := by dsimp [α]; push_cast; ring
    rw [hid, abs_neg]
    apply hm.trans
    rw [weylShiftError_output]
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact_mod_cast hb₆

end Erdos3

end

section

namespace Erdos3

theorem leadingWeylBound_all_degrees (j : ℕ) {B : ℕ} (hB : 2 ≤ B) :
    LeadingWeylBound (j + 1) B (weylBudget j B) := by
  induction j generalizing B with
  | zero => exact leadingWeylBound_one (by omega)
  | succ j ih =>
    have hB' : 2 ≤ 8 * B ^ 2 := by
      have : 0 < B ^ 2 := pow_pos (by omega) 2
      omega
    exact LeadingWeylBound.step (by omega) hB (weylBudget_pos j (by omega)) (ih hB')

theorem polynomial_weyl_inverse (j : ℕ) (P : Polynomial ℝ) {B N : ℕ}
    (hB : 2 ≤ B) (hP : P.natDegree ≤ j + 1) (hN : 0 < N)
    (hsize : weylBudget j B ≤ N)
    (hscore : (N : ℝ) / B ≤ ‖polynomialExponentialSum P N‖) :
    ∃ q : ℕ, 0 < q ∧ q ≤ weylBudget j B ∧ ∃ p : ℤ,
      |(q : ℝ) * P.coeff (j + 1) - p| ≤ (weylBudget j B : ℝ) / (N : ℝ) ^ (j + 1) :=
  leadingWeylBound_all_degrees j hB P hP N hN hsize hscore

end Erdos3

end

section

namespace Erdos3

theorem exists_reciprocal_bias_integer {δ : ℝ} (hδ : 0 < δ) (hδone : δ ≤ 1) :
    ∃ B : ℕ, 2 ≤ B ∧ (B : ℝ) ≤ 3 / δ ∧ 1 ≤ δ * B := by
  let B := ⌈2 / δ⌉₊
  have hlo : 2 / δ ≤ (B : ℝ) := Nat.le_ceil _
  have hhi : (B : ℝ) < 2 / δ + 1 := Nat.ceil_lt_add_one (by positivity)
  have htwo : (2 : ℝ) ≤ 2 / δ := (le_div_iff₀ hδ).mpr (by linarith)
  refine ⟨B, by exact_mod_cast htwo.trans hlo, ?_, ?_⟩
  · have hb := mul_lt_mul_of_pos_right hhi hδ
    have hid : (2 / δ + 1) * δ = 2 + δ := by field_simp
    rw [hid] at hb
    apply (le_div_iff₀ hδ).mpr
    linarith
  · have hb := (div_le_iff₀ hδ).mp hlo
    nlinarith only [hb]

theorem polynomial_weyl_inverse_power_bound (j : ℕ) :
    ∃ C d : ℕ, 0 < C ∧ 0 < d ∧
      ∀ (P : Polynomial ℝ) (N : ℕ) (δ : ℝ),
        P.natDegree ≤ j + 1 → 0 < N → 0 < δ → δ ≤ 1 →
        (C : ℝ) ≤ δ ^ d * N →
        δ * N ≤ ‖polynomialExponentialSum P N‖ →
        ∃ q : ℕ, 0 < q ∧ (q : ℝ) ≤ C / δ ^ d ∧ ∃ p : ℤ,
          |(q : ℝ) * P.coeff (j + 1) - p| ≤ C / (δ ^ d * (N : ℝ) ^ (j + 1)) := by
  obtain ⟨A, d, hA, hd, hbudget⟩ := weylBudget_polynomial_bound j
  refine ⟨A * 3 ^ d, d, by positivity, hd, ?_⟩
  intro P N δ hP hN hδ hδone hsize hscore
  obtain ⟨B, hB, hBupper, hBlower⟩ := exists_reciprocal_bias_integer hδ hδone
  have hBR : (0 : ℝ) < B := by exact_mod_cast (show 0 < B by omega)
  have hNR : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hδd : 0 < δ ^ d := pow_pos hδ d
  have hbudgetR : (weylBudget j B : ℝ) ≤ (A * 3 ^ d : ℕ) / δ ^ d := by
    have hp := pow_le_pow_left₀ (Nat.cast_nonneg B : (0 : ℝ) ≤ B) hBupper d
    have hbp : (weylBudget j B : ℝ) ≤ (A : ℝ) * (B : ℝ) ^ d := by
      exact_mod_cast hbudget B (by omega)
    apply hbp.trans
    have hm := mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg (α := ℝ) A)
    simpa only [div_pow, mul_div_assoc, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using hm
  have hsizeB : weylBudget j B ≤ N := by
    have hs : ((A * 3 ^ d : ℕ) : ℝ) / δ ^ d ≤ N := (div_le_iff₀ hδd).mpr (by nlinarith only [hsize])
    exact_mod_cast hbudgetR.trans hs
  have hscoreB : (N : ℝ) / B ≤ ‖polynomialExponentialSum P N‖ := by
    apply le_trans _ hscore
    apply (div_le_iff₀ hBR).mpr
    have hm := mul_le_mul_of_nonneg_right hBlower hNR.le
    nlinarith only [hm]
  obtain ⟨q, hq, hqbound, p, hp⟩ := polynomial_weyl_inverse j P hB hP hN hsizeB hscoreB
  refine ⟨q, hq, (Nat.cast_le.mpr hqbound).trans hbudgetR, p, hp.trans ?_⟩
  calc
    (weylBudget j B : ℝ) / (N : ℝ) ^ (j + 1) ≤
        (((A * 3 ^ d : ℕ) : ℝ) / δ ^ d) / (N : ℝ) ^ (j + 1) :=
      div_le_div_of_nonneg_right hbudgetR (by positivity)
    _ = _ := by rw [div_div]

end Erdos3

end

section

namespace Erdos3

open Polynomial CircleFourier

def PolynomialIntervalPowerBound (k C d : ℕ) : Prop :=
      ∀ (P : Polynomial ℝ) (u v : ℤ) (δ : ℝ),
        P.natDegree ≤ k → 0 < (v - u).toNat → 0 < δ → δ ≤ 1 →
        (C : ℝ) ≤ δ ^ d * (v - u).toNat →
        δ * (v - u).toNat ≤
          ‖∑ n ∈ Finset.Ico u v, character ((P.eval (n : ℝ) : ℝ) : CircleFourier.Circle)‖ →
        ∃ q : ℕ, 0 < q ∧ (q : ℝ) ≤ C / δ ^ d ∧ ∃ p : ℤ,
          |(q : ℝ) * P.coeff k - p| ≤ C / (δ ^ d * ((v - u).toNat : ℝ) ^ k)

theorem polynomial_weyl_inverse_power_interval (j : ℕ) :
    ∃ C d : ℕ, 0 < C ∧ 0 < d ∧ PolynomialIntervalPowerBound (j + 1) C d := by
  obtain ⟨C, d, hC, hd, hW⟩ := polynomial_weyl_inverse_power_bound j
  refine ⟨C, d, hC, hd, ?_⟩
  intro P u v δ hP hN hδ hδone hsize hscore
  rw [polynomial_interval_sum_translate] at hscore
  obtain ⟨q, hq, hqbound, p, hp⟩ := hW (P.comp (X + Polynomial.C (u : ℝ)))
    (v - u).toNat δ (by rwa [polynomial_translate_degree]) hN hδ hδone hsize hscore
  rw [polynomial_translate_top_coeff P hP] at hp
  exact ⟨q, hq, hqbound, p, hp⟩

end Erdos3

end

section

namespace Erdos3

open Polynomial CircleFourier

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem PolynomialIntervalPowerBound.monomial_character_mean {k C d : ℕ}
    (hW : PolynomialIntervalPowerBound k C d) (α ξ : E) (N : ℕ) {δ : ℝ}
    (hδ : 0 < δ) (hδone : δ ≤ 1) (hsize : (C : ℝ) ≤ δ ^ d * (2 * N + 1))
    (hscore : δ ≤ ‖monomialCharacterMean k α N ξ‖) :
    ∃ q : ℕ, 0 < q ∧ (q : ℝ) ≤ C / δ ^ d ∧ ∃ p : ℤ,
      |(q : ℝ) * inner ℝ ξ α - p| ≤ C / (δ ^ d * (2 * (N : ℝ) + 1) ^ k) := by
  let P : Polynomial ℝ := Polynomial.C (inner ℝ ξ α) * X ^ k
  have hP : P.natDegree ≤ k := natDegree_C_mul_X_pow_le _ _
  have hlength : (((N : ℤ) + 1 - -(N : ℤ)).toNat) = 2 * N + 1 := by omega
  have hset : Finset.Ico (-(N : ℤ)) ((N : ℤ) + 1) = Finset.Icc (-(N : ℤ)) (N : ℤ) := by
    ext n
    simp only [Finset.mem_Ico, Finset.mem_Icc]
    omega
  have hcard : (Finset.Icc (-(N : ℤ)) (N : ℤ)).card = 2 * N + 1 := by
    rw [← hset, Int.card_Ico, hlength]
  have hsum : (∑ n ∈ Finset.Ico (-(N : ℤ)) ((N : ℤ) + 1), character ((P.eval (n : ℝ) : ℝ) : CircleFourier.Circle)) =
      ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), euclideanCharacter ξ ((n : ℝ) ^ k • α) := by
    rw [hset]
    apply Finset.sum_congr rfl
    intro n _
    simp only [P, eval_mul, eval_C, eval_pow, eval_X, euclideanCharacter, inner_smul_right]
    rw [mul_comm (inner ℝ ξ α)]
  have hscore' : δ * ((N : ℤ) + 1 - -(N : ℤ)).toNat ≤
      ‖∑ n ∈ Finset.Ico (-(N : ℤ)) ((N : ℤ) + 1), character ((P.eval (n : ℝ) : ℝ) : CircleFourier.Circle)‖ := by
    rw [monomialCharacterMean, norm_div, Complex.norm_natCast, hcard] at hscore
    rw [hsum, hlength]
    exact (le_div_iff₀ (by positivity : (0 : ℝ) < (2 * N + 1 : ℕ))).mp hscore
  obtain ⟨q, hq, hqbound, p, hp⟩ := hW P (-(N : ℤ)) ((N : ℤ) + 1) δ hP
    (by rw [hlength]; omega) hδ hδone (by simpa only [hlength, Nat.cast_add, Nat.cast_mul,
      Nat.cast_ofNat, Nat.cast_one] using hsize) hscore'
  refine ⟨q, hq, hqbound, p, ?_⟩
  simpa only [P, coeff_C_mul_X_pow, ite_true, hlength, Nat.cast_add, Nat.cast_mul,
    Nat.cast_ofNat, Nat.cast_one] using hp

end Erdos3

end

section

namespace Erdos3

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem PolynomialIntervalPowerBound.short_dual_vector {k C d : ℕ}
    (hW : PolynomialIntervalPowerBound k C d)
    (Λ : Submodule ℤ E) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    {t : ℝ} (ht : 0 < t) (α : E) (N : ℕ)
    (hsize : (C : ℝ) * (8 * normalizedLatticeGaussian Λ t 0) ^ d ≤ 2 * N + 1)
    (hsmall : latticeGaussianMean Λ t k α N < 1 / 2) :
    ∃ ξ : E, ξ ∈ euclideanDualLattice Λ ∧ ξ ≠ 0 ∧
      ‖ξ‖ ≤ Real.sqrt t * schmidtRadiusFactor (Module.finrank ℝ E) (normalizedLatticeGaussian Λ t 0) ∧
      ∃ q : ℕ, 0 < q ∧ (q : ℝ) ≤ C * (8 * normalizedLatticeGaussian Λ t 0) ^ d ∧
        ∃ p : ℤ, |(q : ℝ) * inner ℝ ξ α - p| ≤
          C * (8 * normalizedLatticeGaussian Λ t 0) ^ d / (2 * (N : ℝ) + 1) ^ k := by
  obtain ⟨ξ, hξΛ, hξ, hnorm, hscore⟩ :=
    exists_logarithmically_short_dual_correlation Λ ht k α N hsmall
  have hA := normalizedLatticeGaussian_origin_ge_one Λ ht
  let B := 8 * normalizedLatticeGaussian Λ t 0
  have hB : 0 < B := by dsimp [B]; linarith
  have hBone : 1 ≤ B := by dsimp [B]; linarith
  have hδone : B⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hBone
  have hsize' : (C : ℝ) ≤ (B⁻¹) ^ d * (2 * N + 1) := by
    rw [inv_pow, inv_mul_eq_div]
    exact (le_div_iff₀ (pow_pos hB d)).mpr hsize
  obtain ⟨q, hq, hqbound, p, hp⟩ := hW.monomial_character_mean α ξ N (inv_pos.mpr hB) hδone
    hsize' hscore.le
  refine ⟨ξ, hξΛ, hξ, hnorm, q, hq, ?_, p, ?_⟩
  · simpa only [B, inv_pow, div_inv_eq_mul] using hqbound
  · simpa only [B, div_mul_eq_div_div, inv_pow, div_inv_eq_mul] using hp

theorem schmidt_short_dual_vector (j : ℕ) :
    ∃ C d : ℕ, 0 < C ∧ 0 < d ∧
      ∀ (Λ : Submodule ℤ E) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
        (t : ℝ) (α : E) (N : ℕ), 0 < t →
        (C : ℝ) * (8 * normalizedLatticeGaussian Λ t 0) ^ d ≤ 2 * N + 1 →
        latticeGaussianMean Λ t (j + 1) α N < 1 / 2 →
        ∃ ξ : E, ξ ∈ euclideanDualLattice Λ ∧ ξ ≠ 0 ∧
          ‖ξ‖ ≤ Real.sqrt t * schmidtRadiusFactor (Module.finrank ℝ E) (normalizedLatticeGaussian Λ t 0) ∧
          ∃ q : ℕ, 0 < q ∧ (q : ℝ) ≤ C * (8 * normalizedLatticeGaussian Λ t 0) ^ d ∧
            ∃ p : ℤ, |(q : ℝ) * inner ℝ ξ α - p| ≤
              C * (8 * normalizedLatticeGaussian Λ t 0) ^ d / (2 * (N : ℝ) + 1) ^ (j + 1) := by
  obtain ⟨C, d, hC, hd, hW⟩ := polynomial_weyl_inverse_power_interval j
  exact ⟨C, d, hC, hd, fun Λ _ _ t α N ht hsize hsmall =>
    hW.short_dual_vector Λ ht α N hsize hsmall⟩

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.GaussianNonzeroIndex
noncomputable section
namespace OAI

section

namespace Erdos3

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem latticeGaussianMean_zero_term (Λ : Submodule ℤ E) (t : ℝ) (j N : ℕ) (α : E) :
    normalizedLatticeGaussian Λ t 0 ≤
      (2 * (N : ℝ) + 1) * latticeGaussianMean Λ t (j + 1) α N := by
  have h := Finset.single_le_sum
    (f := fun n : ℤ => normalizedLatticeGaussian Λ t ((n : ℝ) ^ (j + 1) • α))
    (fun n _ => normalizedLatticeGaussian_nonneg Λ t _) (by simp : (0 : ℤ) ∈ Finset.Icc (-(N : ℤ)) (N : ℤ))
  simp only [Int.cast_zero, zero_pow (Nat.succ_ne_zero j), zero_smul] at h
  unfold latticeGaussianMean
  simp only [symmetricInterval_card, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
  rw [mul_div_cancel₀ _ (by positivity : 2 * (N : ℝ) + 1 ≠ 0)]
  exact h

end Erdos3

end

section

namespace Erdos3

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem exists_nonzero_index_of_gaussian_mean (Λ : Submodule ℤ E) (t : ℝ)
    (α : E) (j N : ℕ) {D B : ℝ} (hD : 0 < D) (hB : 0 ≤ B)
    (hmean : 1 ≤ D * latticeGaussianMean Λ t (j + 1) α N)
    (hlength : 2 * D * normalizedLatticeGaussian Λ t 0 < 2 * (N : ℝ) + 1)
    (hsmall : 2 * D * B < 1) :
    ∃ n : ℤ, n ≠ 0 ∧ |n| ≤ (N : ℤ) ∧ B < normalizedLatticeGaussian Λ t ((n : ℝ) ^ (j + 1) • α) := by
  classical
  by_contra! hnone
  let s := Finset.Icc (-(N : ℤ)) (N : ℤ)
  let f := fun n : ℤ => normalizedLatticeGaussian Λ t ((n : ℝ) ^ (j + 1) • α)
  let A := normalizedLatticeGaussian Λ t 0
  have hpoint (n : ℤ) (hn : n ∈ s) : f n ≤ (if n = 0 then A else 0) + B := by
    by_cases hzero : n = 0
    · subst n
      simp only [f, Int.cast_zero, zero_pow (Nat.succ_ne_zero j), zero_smul, ite_true]
      dsimp [A]
      linarith
    · simp only [hzero, ite_false, zero_add]
      exact hnone n hzero (abs_le.mpr (Finset.mem_Icc.mp hn))
  have hsum := Finset.sum_le_sum hpoint
  have h0 : (0 : ℤ) ∈ s := by simp [s]
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', h0, ite_true,
    Finset.sum_const, nsmul_eq_mul] at hsum
  have hc : (s.card : ℝ) = 2 * (N : ℝ) + 1 := by
    simp only [s, symmetricInterval_card, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
  rw [hc] at hsum
  have hmean' : (2 * (N : ℝ) + 1) * latticeGaussianMean Λ t (j + 1) α N = ∑ n ∈ s, f n := by
    unfold latticeGaussianMean
    change (2 * (N : ℝ) + 1) * ((∑ n ∈ s, f n) / (s.card : ℝ)) = _
    rw [hc, mul_div_cancel₀ _ (by positivity : 2 * (N : ℝ) + 1 ≠ 0)]
  have hlower := mul_le_mul_of_nonneg_left hmean (show 0 ≤ 2 * (N : ℝ) + 1 by positivity)
  have hupper := mul_le_mul_of_nonneg_left hsum hD.le
  have htail := mul_lt_mul_of_pos_right hsmall (show 0 < 2 * (N : ℝ) + 1 by positivity)
  dsimp [A] at hupper
  nlinarith [hmean']

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.TemperaturePrimitiveNormal
noncomputable section
namespace OAI

section

namespace Erdos3

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem dualLattice_sqrt_temperature_le (Λ : Submodule ℤ E) [DiscreteTopology Λ]
    [IsZLattice ℝ Λ] (ζ : E) (hζ : ζ ≠ 0) (hζdual : ζ ∈ euclideanDualLattice Λ)
    {t : ℝ} (ht : 0 < t) :
    Real.sqrt t ≤ ‖ζ‖ * (Real.exp Real.pi * normalizedLatticeGaussian Λ t 0) := by
  have h := latticeGaussianMass_mul_scaled_norm_ge (euclideanDualLattice Λ)
    ζ hζdual hζ (inv_pos.mpr ht)
  rw [← normalizedLatticeGaussian_zero_eq_dual Λ ht, Real.sqrt_inv] at h
  have hs : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
  have hmul := mul_le_mul_of_nonneg_left h hs.le
  have hid : Real.sqrt t *
      (Real.sqrt t⁻¹ * ‖ζ‖ * normalizedLatticeGaussian Λ t 0) =
      ‖ζ‖ * normalizedLatticeGaussian Λ t 0 := by
    rw [Real.sqrt_inv]
    field_simp
  rw [Real.sqrt_inv] at hid
  rw [hid] at hmul
  have hh := mul_le_mul_of_nonneg_left hmul (Real.exp_pos Real.pi).le
  have he : Real.exp Real.pi * Real.exp (-Real.pi) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  calc
    _ = Real.exp Real.pi * (Real.sqrt t * Real.exp (-Real.pi)) := by rw [mul_left_comm, he, mul_one]
    _ ≤ Real.exp Real.pi * (‖ζ‖ * normalizedLatticeGaussian Λ t 0) := hh
    _ = _ := by ring

theorem exists_temperature_bounded_primitive_normal
    (Λ : Submodule ℤ E) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    (ξ : E) (hξ : ξ ≠ 0) (hξdual : ξ ∈ euclideanDualLattice Λ)
    {t L : ℝ} (ht : 0 < t) (hL : 0 ≤ L) (hnorm : ‖ξ‖ ≤ Real.sqrt t * L) :
    ∃ (m : ℤ) (ζ w : E), m ≠ 0 ∧ ξ = (m : ℝ) • ζ ∧ ζ ≠ 0 ∧
      ‖ζ‖ ≤ Real.sqrt t * L ∧ ζ ∈ euclideanDualLattice Λ ∧
      w ∈ Λ ∧ inner ℝ ζ w = 1 ∧
      Real.sqrt t ≤ ‖ζ‖ * (Real.exp Real.pi * normalizedLatticeGaussian Λ t 0) ∧
      |(m : ℝ)| ≤ L * (Real.exp Real.pi * normalizedLatticeGaussian Λ t 0) := by
  obtain ⟨m, ζ, w, hm, hsplit, hζ, hζnorm, hint, hwΛ, hw⟩ :=
    exists_primitive_lattice_normal Λ (IsZLattice.span_top (K := ℝ)) ξ hξ
      ((mem_euclideanDualLattice Λ ξ).mp hξdual)
  have hζdual := (mem_euclideanDualLattice Λ ζ).mpr hint
  have hs := dualLattice_sqrt_temperature_le Λ ζ hζ hζdual ht
  refine ⟨m, ζ, w, hm, hsplit, hζ, hζnorm.trans hnorm, hζdual, hwΛ, hw, hs, ?_⟩
  have hbound : |(m : ℝ)| * ‖ζ‖ ≤
      (L * (Real.exp Real.pi * normalizedLatticeGaussian Λ t 0)) * ‖ζ‖ := by
    calc
      |(m : ℝ)| * ‖ζ‖ = ‖ξ‖ := by rw [hsplit, norm_smul, Real.norm_eq_abs]
      _ ≤ Real.sqrt t * L := hnorm
      _ ≤ (‖ζ‖ * (Real.exp Real.pi * normalizedLatticeGaussian Λ t 0)) * L :=
        mul_le_mul_of_nonneg_right hs hL
      _ = _ := by ring
  nlinarith [norm_pos_iff.mpr hζ]

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.StandardLatticeGaussianBound
noncomputable section
namespace OAI

section

namespace Erdos3

variable (ι : Type*) [Fintype ι]

theorem standardLatticeGaussian_mass_bound {t : ℝ} (ht : 0 < t) :
    latticeGaussianMass (standardEuclideanLattice ι) t⁻¹ 0 ≤ (1 + 2 * t) ^ Fintype.card ι := by
  classical
  have hpoint (z : ι → ℤ) :
      Real.exp (-Real.pi * t⁻¹ * ‖(0 : EuclideanSpace ℝ ι) -
          (standardEuclideanEquiv ι z : EuclideanSpace ℝ ι)‖ ^ 2) =
        ∏ i, Real.exp (-Real.pi / t * (z i : ℝ) ^ 2) := by
    change Real.exp (-Real.pi * t⁻¹ * ‖(0 : EuclideanSpace ℝ ι) -
      (standardEuclideanPoint ι z : EuclideanSpace ℝ ι)‖ ^ 2) = _
    rw [zero_sub, norm_neg, EuclideanSpace.real_norm_sq_eq, Finset.mul_sum, Real.exp_sum]
    simp only [standardEuclideanPoint_apply, div_eq_mul_inv]
  unfold latticeGaussianMass
  rw [← (standardEuclideanEquiv ι).tsum_eq]
  simp_rw [hpoint]
  apply Real.tsum_le_of_sum_le
  · intro z
    exact Finset.prod_nonneg fun i _ => (Real.exp_pos _).le
  · intro s
    exact finite_product_mass_bound (fun n : ℤ => Real.exp (-Real.pi / t * (n : ℝ) ^ 2))
      (fun _ => (Real.exp_pos _).le) (integer_gaussian_sum_bound ht) s

theorem standardLatticeGaussian_origin_bound {t : ℝ} (ht : 0 < t) :
    normalizedLatticeGaussian (standardEuclideanLattice ι) t 0 ≤ (1 + 2 * t) ^ Fintype.card ι := by
  rw [normalizedLatticeGaussian_zero_eq_dual _ ht, standardEuclideanLattice_self_dual]
  exact standardLatticeGaussian_mass_bound ι ht

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.PrimitiveNormalDilation
noncomputable section
namespace OAI

section

namespace Erdos3

theorem integerDistance_le_abs_sub_integer (x : ℝ) (p : ℤ) :
    CircleFourier.integerDistance (x : CircleFourier.Circle) ≤ |x - p| := by
  rw [CircleFourier.integerDistance_coe]
  exact round_le x p

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem primitiveNormal_dilation_identity (α ξ ζ : E) (m p : ℤ) (q j : ℕ)
    (hξ : ξ = (m : ℝ) • ζ) :
    inner ℝ ζ ((((q : ℤ) * m : ℤ) : ℝ) ^ (j + 1) • α) -
        (((q : ℤ) * m) ^ j * p : ℤ) =
      ((((q : ℤ) * m : ℤ) : ℝ) ^ j) * ((q : ℝ) * inner ℝ ξ α - p) := by
  rw [hξ, inner_smul_right, real_inner_smul_left, pow_succ]
  push_cast
  ring

theorem primitiveNormal_dilation_error (α ξ ζ : E) (m p : ℤ) (q j : ℕ)
    (hξ : ξ = (m : ℝ) • ζ) {η : ℝ}
    (happrox : |(q : ℝ) * inner ℝ ξ α - p| ≤ η) :
    CircleFourier.integerDistance
        ((inner ℝ ζ ((((q : ℤ) * m : ℤ) : ℝ) ^ (j + 1) • α) : ℝ) : CircleFourier.Circle) ≤
      |(((q : ℤ) * m : ℤ) : ℝ)| ^ j * η := by
  calc
    _ ≤ |inner ℝ ζ ((((q : ℤ) * m : ℤ) : ℝ) ^ (j + 1) • α) -
        (((q : ℤ) * m) ^ j * p : ℤ)| := integerDistance_le_abs_sub_integer _ _
    _ = |(((q : ℤ) * m : ℤ) : ℝ)| ^ j * |(q : ℝ) * inner ℝ ξ α - p| := by
      rw [primitiveNormal_dilation_identity α ξ ζ m p q j hξ, abs_mul, abs_pow]
    _ ≤ _ := mul_le_mul_of_nonneg_left happrox (pow_nonneg (abs_nonneg _) _)

variable [FiniteDimensional ℝ E]

theorem exists_primitive_dilated_hyperplane_transfer (Λ : Submodule ℤ E) [DiscreteTopology Λ]
    (α ξ ζ : E) (m p : ℤ) (q j H : ℕ) (hξ : ξ = (m : ℝ) • ζ) (hζ : ζ ≠ 0)
    (w : E) (hwΛ : w ∈ Λ) (hw : inner ℝ ζ w = 1)
    {t ε η : ℝ} (ht : 0 < t) (hε : 0 ≤ ε) (hεone : ε ≤ 1)
    (happrox : |(q : ℝ) * inner ℝ ξ α - p| ≤ η)
    (hroom : Real.sqrt t * ((H : ℝ) ^ (j + 1) *
      (|(((q : ℤ) * m : ℤ) : ℝ)| ^ j * η / ‖ζ‖)) ≤ ε) :
    ∃ β : (normalFunctional ζ).ker, ∀ n : ℤ, |n| ≤ (H : ℤ) →
      Real.exp (-4 * Real.pi) *
          latticeGaussianMass (latticeHyperplane Λ (normalFunctional ζ)) (t * (1 + ε) ^ 2)
            ((n : ℝ) ^ (j + 1) • β) ≤
        latticeGaussianMass Λ t
          ((n : ℝ) ^ (j + 1) • ((((q : ℤ) * m : ℤ) : ℝ) ^ (j + 1) • α)) := by
  apply exists_schmidt_hyperplane_transfer_at_temperature Λ ζ hζ w hwΛ hw _ ht hε hεone
  apply le_trans _ hroom
  apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg (Nat.cast_nonneg _) _)
  exact div_le_div_of_nonneg_right (primitiveNormal_dilation_error α ξ ζ m p q j hξ happrox)
    (norm_nonneg ζ)

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Polynomial.PolynomialCoordinatePartition
noncomputable section
namespace OAI

section

namespace Erdos3

noncomputable def schmidtStepFactor (C e d : ℕ) (A : ℝ) : ℝ :=
  1 + (C : ℝ) * (8 * A) ^ e * (Real.exp Real.pi * A) *
    (schmidtRadiusFactor d A + (d : ℝ) + 1)

theorem schmidtStepFactor_bounds (C e d : ℕ) {A : ℝ} (hA : 1 ≤ A) :
    1 ≤ schmidtStepFactor C e d A ∧
    (C : ℝ) * (8 * A) ^ e ≤ schmidtStepFactor C e d A ∧
    (C : ℝ) * (8 * A) ^ e * (schmidtRadiusFactor d A * (Real.exp Real.pi * A)) ≤
      schmidtStepFactor C e d A ∧
    (C : ℝ) * (8 * A) ^ e * (Real.exp Real.pi * A) ≤
      ((d : ℝ) + 1)⁻¹ * schmidtStepFactor C e d A := by
  have hA0 : 0 ≤ A := by linarith
  have hB : 0 ≤ (C : ℝ) * (8 * A) ^ e := by positivity
  have hL : 1 ≤ schmidtRadiusFactor d A := by
    unfold schmidtRadiusFactor
    nlinarith [Real.log_nonneg hA, Nat.cast_nonneg (α := ℝ) d]
  have hS : 1 ≤ Real.exp Real.pi * A := by
    have he : 1 ≤ Real.exp Real.pi := by linarith [Real.add_one_le_exp Real.pi, Real.pi_pos]
    nlinarith
  have hR : 0 < (d : ℝ) + 1 := by positivity
  have hBS : 0 ≤ (C : ℝ) * (8 * A) ^ e * (Real.exp Real.pi * A) := by positivity
  have hQ : (C : ℝ) * (8 * A) ^ e * (schmidtRadiusFactor d A * (Real.exp Real.pi * A)) ≤
      schmidtStepFactor C e d A := by
    unfold schmidtStepFactor
    nlinarith [mul_nonneg hBS hR.le]
  refine ⟨?_, ?_, hQ, ?_⟩
  · unfold schmidtStepFactor
    have : 0 ≤ schmidtRadiusFactor d A + (d : ℝ) + 1 := by linarith
    nlinarith [mul_nonneg hBS this]
  · calc
      _ ≤ (C : ℝ) * (8 * A) ^ e * (Real.exp Real.pi * A) := le_mul_of_one_le_right hB hS
      _ ≤ ((C : ℝ) * (8 * A) ^ e * (Real.exp Real.pi * A)) * schmidtRadiusFactor d A :=
        le_mul_of_one_le_right hBS hL
      _ ≤ schmidtStepFactor C e d A := by nlinarith [hQ]
  · rw [inv_mul_eq_div]
    apply (le_div_iff₀ hR).mpr
    unfold schmidtStepFactor
    nlinarith [mul_nonneg hBS (by linarith : 0 ≤ schmidtRadiusFactor d A)]

theorem schmidt_step_epsilon_bounds (d : ℕ) :
    0 < ((d : ℝ) + 1)⁻¹ ∧ ((d : ℝ) + 1)⁻¹ ≤ 1 := by
  have hd : (1 : ℝ) ≤ (d : ℝ) + 1 := by have := Nat.cast_nonneg (α := ℝ) d; linarith
  exact ⟨inv_pos.mpr (by positivity), inv_le_one_of_one_le₀ hd⟩

theorem schmidt_step_epsilon_budget {r d : ℕ} (hr : r ≤ d) :
    (r : ℝ) * ((d : ℝ) + 1)⁻¹ ≤ 1 := by
  rw [← div_eq_mul_inv]
  apply (div_le_iff₀ (by positivity : 0 < (d : ℝ) + 1)).mpr
  have hr' : (r : ℝ) ≤ d := by exact_mod_cast hr
  linarith

end Erdos3

end

section

namespace Erdos3

theorem schmidtRadiusFactor_mono {d D : ℕ} {A U : ℝ} (hd : d ≤ D)
    (hA : 0 < A) (hAU : A ≤ U) :
    schmidtRadiusFactor d A ≤ schmidtRadiusFactor D U := by
  have hlog := Real.log_le_log hA hAU
  have hd' : (d : ℝ) ≤ D := by exact_mod_cast hd
  unfold schmidtRadiusFactor
  linarith

theorem schmidtStepFactor_mono (C e : ℕ) {d D : ℕ} {A U : ℝ} (hd : d ≤ D)
    (hA : 1 ≤ A) (hAU : A ≤ U) :
    schmidtStepFactor C e d A ≤ schmidtStepFactor C e D U := by
  have hA0 : 0 ≤ A := by linarith
  have hU0 : 0 ≤ U := hA0.trans hAU
  have hL0 := (schmidtRadiusFactor_pos d hA).le
  have hL := schmidtRadiusFactor_mono hd (by linarith : 0 < A) hAU
  have hd' : (d : ℝ) ≤ D := by exact_mod_cast hd
  have hB := pow_le_pow_left₀ (by positivity : 0 ≤ 8 * A)
    (by linarith : 8 * A ≤ 8 * U) e
  have hC := mul_le_mul_of_nonneg_left hB (Nat.cast_nonneg C : (0 : ℝ) ≤ C)
  have hS := mul_le_mul_of_nonneg_left hAU (Real.exp_pos Real.pi).le
  have hBS := mul_le_mul hC hS (by positivity) (by positivity)
  have hlast : schmidtRadiusFactor d A + (d : ℝ) + 1 ≤
      schmidtRadiusFactor D U + (D : ℝ) + 1 := by linarith
  unfold schmidtStepFactor
  exact add_le_add_right (mul_le_mul hBS hlast (by positivity) (by positivity)) 1

end Erdos3

end

section

namespace Erdos3

noncomputable def schmidtMassMultiplier (d : ℕ) (A : ℝ) : ℝ :=
  Real.exp 10 * ((d : ℝ) + Real.log A + 1) ^ 2

noncomputable def schmidtMassCeiling (d : ℕ) (A : ℝ) : ℝ :=
  A * (schmidtMassMultiplier d A) ^ d

theorem schmidtMassMultiplier_ge_one (d : ℕ) {A : ℝ} (hA : 1 ≤ A) :
    1 ≤ schmidtMassMultiplier d A := by
  have hZ : 1 ≤ (d : ℝ) + Real.log A + 1 := by
    have := Real.log_nonneg hA
    have := Nat.cast_nonneg (α := ℝ) d
    linarith
  have hsq : 1 ≤ ((d : ℝ) + Real.log A + 1) ^ 2 := one_le_pow₀ hZ
  have he : 1 ≤ Real.exp (10 : ℝ) := by linarith [Real.add_one_le_exp (10 : ℝ)]
  change 1 ≤ Real.exp 10 * ((d : ℝ) + Real.log A + 1) ^ 2
  nlinarith

theorem schmidtMassCeiling_ge (d : ℕ) {A : ℝ} (hA : 1 ≤ A) :
    A ≤ schmidtMassCeiling d A :=
  le_mul_of_one_le_right (by linarith) (one_le_pow₀ (schmidtMassMultiplier_ge_one d hA))

theorem schmidtMassBudget_closes (d : ℕ) {A : ℝ} (hA : 1 ≤ A) :
    Real.exp 1 * schmidtRadiusFactor d (schmidtMassCeiling d A) ≤
      schmidtMassMultiplier d A := by
  let Z := (d : ℝ) + Real.log A + 1
  have hApos : 0 < A := by linarith
  have hZ : 1 ≤ Z := by
    dsimp [Z]
    have := Real.log_nonneg hA
    have := Nat.cast_nonneg (α := ℝ) d
    linarith
  have hZpos : 0 < Z := by linarith
  have hDZ : (d : ℝ) ≤ Z := by dsimp [Z]; linarith [Real.log_nonneg hA]
  have hZsq : Z ≤ Z ^ 2 := by nlinarith
  have hDsq : (d : ℝ) ≤ Z ^ 2 := hDZ.trans hZsq
  have hDlog : (d : ℝ) * Real.log Z ≤ Z ^ 2 := by
    have h := mul_le_mul hDZ (Real.log_le_self hZpos.le) (Real.log_nonneg hZ) hZpos.le
    nlinarith
  have hMpos : 0 < schmidtMassMultiplier d A := by
    have := schmidtMassMultiplier_ge_one d hA
    linarith
  have hlogM : Real.log (schmidtMassMultiplier d A) = 10 + 2 * Real.log Z := by
    change Real.log (Real.exp 10 * Z ^ 2) = _
    rw [Real.log_mul (Real.exp_pos _).ne' (pow_pos hZpos 2).ne', Real.log_exp, Real.log_pow]
    norm_num
  have hlogU : Real.log (schmidtMassCeiling d A) = Real.log A + (d : ℝ) * (10 + 2 * Real.log Z) := by
    unfold schmidtMassCeiling
    rw [Real.log_mul hApos.ne' (pow_pos hMpos d).ne', Real.log_pow, hlogM]
  have hLU : schmidtRadiusFactor d (schmidtMassCeiling d A) ≤ 52 * Z ^ 2 := by
    unfold schmidtRadiusFactor
    rw [hlogU]
    have hZeq : (d : ℝ) + Real.log A + 1 = Z := rfl
    nlinarith
  have he : 52 * Real.exp (1 : ℝ) ≤ Real.exp (10 : ℝ) := by
    have htwo : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have hpow := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) htwo 9
    rw [← Real.exp_nat_mul] at hpow
    norm_num at hpow
    calc
      _ ≤ Real.exp 9 * Real.exp 1 := mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_add]; norm_num
  calc
    _ ≤ Real.exp 1 * (52 * Z ^ 2) := mul_le_mul_of_nonneg_left hLU (Real.exp_pos _).le
    _ ≤ Real.exp 10 * Z ^ 2 := by nlinarith [mul_le_mul_of_nonneg_right he (sq_nonneg Z)]
    _ = _ := rfl

end Erdos3

end

section

namespace Erdos3

noncomputable def schmidtDegreeConstant (C e : ℕ) : ℝ :=
  (10 + 8 * Real.exp (4 * Real.pi + 1)) *
    (1 + 2 * Real.exp Real.pi * (C : ℝ) * (8 : ℝ) ^ e)

theorem schmidt_uniform_cost_bounds (C e d : ℕ) {U M : ℝ}
    (hU : 1 ≤ U) (hM : 1 ≤ M) (hLM : Real.exp 1 * schmidtRadiusFactor d U ≤ M) :
    let V := schmidtDegreeConstant C e * U ^ (e + 1) * M ^ 2
    2 ≤ V ∧ 4 * schmidtStepFactor C e d U + 1 ≤ V ∧
      2 * Real.exp (4 * Real.pi + 1) * schmidtRadiusFactor d U * schmidtStepFactor C e d U ≤ V := by
  let b := 2 * Real.exp Real.pi * (C : ℝ) * (8 : ℝ) ^ e
  let X := (1 + b) * U ^ (e + 1) * M
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have hU0 : 0 ≤ U := by linarith
  have hM0 : 0 ≤ M := by linarith
  have hL0 := (schmidtRadiusFactor_pos d hU).le
  have he1 : 1 ≤ Real.exp (1 : ℝ) := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hL : schmidtRadiusFactor d U ≤ M := by nlinarith
  have hd : (d : ℝ) + 1 ≤ schmidtRadiusFactor d U := by
    unfold schmidtRadiusFactor
    have := Real.log_nonneg hU
    have := Nat.cast_nonneg (α := ℝ) d
    linarith
  have hpow : 1 ≤ U ^ (e + 1) := one_le_pow₀ hU
  have hUM : 1 ≤ U ^ (e + 1) * M := by nlinarith
  have hX : 1 ≤ X := by dsimp [X]; nlinarith
  have hK : schmidtStepFactor C e d U ≤ X := by
    have hfactor : schmidtRadiusFactor d U + (d : ℝ) + 1 ≤ 2 * M := by linarith
    have hmult := mul_le_mul_of_nonneg_left hfactor
      (show 0 ≤ (C : ℝ) * (8 * U) ^ e * (Real.exp Real.pi * U) by positivity)
    have hid : (C : ℝ) * (8 * U) ^ e * (Real.exp Real.pi * U) * (2 * M) =
        b * (U ^ (e + 1) * M) := by dsimp [b]; rw [mul_pow, pow_succ]; ring
    rw [hid] at hmult
    dsimp [schmidtStepFactor, X]
    nlinarith
  have hXM : X ≤ X * M := le_mul_of_one_le_right (by linarith) hM
  have hXM0 : 0 ≤ X * M := by positivity
  have hVeq : schmidtDegreeConstant C e * U ^ (e + 1) * M ^ 2 =
      (10 + 8 * Real.exp (4 * Real.pi + 1)) * (X * M) := by
    dsimp [schmidtDegreeConstant, X, b]
    ring
  dsimp only
  rw [hVeq]
  have hVlarge : 5 * X ≤ (10 + 8 * Real.exp (4 * Real.pi + 1)) * (X * M) := by
    nlinarith [mul_nonneg (Real.exp_pos (4 * Real.pi + 1)).le hXM0]
  refine ⟨by linarith, by linarith, ?_⟩
  have hK0 := (schmidtStepFactor_bounds C e d hU).1.trans' (by norm_num : (0 : ℝ) ≤ 1)
  have hLK := mul_le_mul hL hK hK0 hM0
  have hscaled := mul_le_mul_of_nonneg_left hLK
    (show 0 ≤ 2 * Real.exp (4 * Real.pi + 1) by positivity)
  nlinarith [mul_nonneg (Real.exp_pos (4 * Real.pi + 1)).le hXM0]

end Erdos3

end

section

namespace Erdos3

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem schmidt_primitive_dilation_room (α ξ ζ : E) (m p : ℤ) (q j H N : ℕ)
    (hξ : ξ = (m : ℝ) • ζ) (hζ : ζ ≠ 0) (hN : 0 < N)
    {t Q B S ε : ℝ} (hQ : 0 ≤ Q) (hB : 0 ≤ B) (hS : 0 ≤ S)
    (hs : Real.sqrt t ≤ ‖ζ‖ * S)
    (ha : |(((q : ℤ) * m : ℤ) : ℝ)| ≤ Q)
    (happrox : |(q : ℝ) * inner ℝ ξ α - p| ≤ B / (2 * (N : ℝ) + 1) ^ (j + 1))
    (hHQ : (H : ℝ) * Q ≤ N) (hHBS : (H : ℝ) * B * S ≤ ε * N) :
    Real.sqrt t * ((H : ℝ) ^ (j + 1) *
      (CircleFourier.integerDistance
        ((inner ℝ ζ ((((q : ℤ) * m : ℤ) : ℝ) ^ (j + 1) • α) : ℝ) : CircleFourier.Circle) /
        ‖ζ‖)) ≤ ε := by
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  have hnorm : 0 < ‖ζ‖ := norm_pos_iff.mpr hζ
  have happrox' : |(q : ℝ) * inner ℝ ξ α - p| ≤ B / (N : ℝ) ^ (j + 1) := by
    apply happrox.trans
    exact div_le_div_of_nonneg_left hB (pow_pos hNR _) (pow_le_pow_left₀ hNR.le (by linarith) _)
  have herr := primitiveNormal_dilation_error α ξ ζ m p q j hξ happrox'
  have hs' : Real.sqrt t / ‖ζ‖ ≤ S := (div_le_iff₀ hnorm).mpr (by nlinarith [hs])
  have hpow := pow_le_pow_left₀ (abs_nonneg (((q : ℤ) * m : ℤ) : ℝ)) ha j
  have herr' := herr.trans (mul_le_mul_of_nonneg_right hpow (div_nonneg hB (pow_nonneg hNR.le _)))
  calc
    _ = ((H : ℝ) ^ (j + 1) * CircleFourier.integerDistance
        ((inner ℝ ζ ((((q : ℤ) * m : ℤ) : ℝ) ^ (j + 1) • α) : ℝ) : CircleFourier.Circle)) *
        (Real.sqrt t / ‖ζ‖) := by ring
    _ ≤ ((H : ℝ) ^ (j + 1) * (Q ^ j * (B / (N : ℝ) ^ (j + 1)))) * S := by
      apply mul_le_mul
      · exact mul_le_mul_of_nonneg_left herr' (by positivity)
      · exact hs'
      · exact div_nonneg (Real.sqrt_nonneg _) hnorm.le
      · positivity
    _ = (H : ℝ) ^ (j + 1) * Q ^ j * (B / (N : ℝ) ^ (j + 1)) * S := by ring
    _ ≤ ε := schmidt_monomial_interval_budget j (Nat.cast_nonneg _) hNR hQ hB hS hHQ hHBS

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem exists_schmidt_dilated_mean_transfer
    (Λ : Submodule ℤ E) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    (α ξ ζ w : E) (m p : ℤ) (q j H N : ℕ)
    (hm : m ≠ 0) (hq : 0 < q) (hξ : ξ = (m : ℝ) • ζ)
    (hζ : ζ ≠ 0) (hζdual : ζ ∈ euclideanDualLattice Λ) (hwΛ : w ∈ Λ) (hw : inner ℝ ζ w = 1)
    (hN : 0 < N) {t Q B S ε L K : ℝ}
    (ht : 0 < t) (hQ : 0 ≤ Q) (hB : 0 ≤ B) (hS : 0 ≤ S) (hL : 0 ≤ L)
    (hε : 0 ≤ ε) (hεone : ε ≤ 1)
    (hbudget : (Module.finrank ℝ (normalFunctional ζ).ker : ℝ) * ε ≤ 1)
    (hs : Real.sqrt t ≤ ‖ζ‖ * S) (hnorm : ‖ζ‖ ≤ Real.sqrt t * L)
    (ha : |(((q : ℤ) * m : ℤ) : ℝ)| ≤ Q)
    (happrox : |(q : ℝ) * inner ℝ ξ α - p| ≤ B / (2 * (N : ℝ) + 1) ^ (j + 1))
    (hHQ : (H : ℝ) * Q ≤ N) (hHBS : (H : ℝ) * B * S ≤ ε * N)
    (hK : 1 ≤ K) (hlength : (N : ℝ) ≤ 2 * K * H) :
    ∃ β : (normalFunctional ζ).ker,
      latticeGaussianMean (latticeHyperplane Λ (normalFunctional ζ))
          (t * (1 + ε) ^ 2) (j + 1) β H ≤
        (2 * Real.exp (4 * Real.pi + 1) * L * K) * latticeGaussianMean Λ t (j + 1) α N ∧
      normalizedLatticeGaussian (latticeHyperplane Λ (normalFunctional ζ))
          (t * (1 + ε) ^ 2) 0 ≤ Real.exp 1 * L * normalizedLatticeGaussian Λ t 0 := by
  have hroom := schmidt_primitive_dilation_room α ξ ζ m p q j H N hξ hζ hN
    hQ hB hS hs ha happrox hHQ hHBS
  obtain ⟨β, hmean, hmass⟩ := exists_schmidt_gaussian_mean_transfer Λ ζ hζ hζdual w hwΛ hw
    ((((q : ℤ) * m : ℤ) : ℝ) ^ (j + 1) • α) ht hε hεone hbudget hroom
  have ha0 : (q : ℤ) * m ≠ 0 := mul_ne_zero (by exact_mod_cast hq.ne') hm
  have hsize : |(((q : ℤ) * m : ℤ) : ℝ)| * H ≤ N := by
    calc
      _ ≤ Q * H := mul_le_mul_of_nonneg_right ha (Nat.cast_nonneg _)
      _ ≤ N := by nlinarith [hHQ]
  have hdilate := latticeGaussianMean_dilation_loss Λ t (j + 1) α ((q : ℤ) * m) ha0 H N
    hsize hK hlength
  have hspos : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
  have hmean0 := latticeGaussianMean_nonneg Λ t (j + 1) α N
  have hmass0 := normalizedLatticeGaussian_nonneg Λ t 0
  have hnorm' := mul_le_mul_of_nonneg_left hnorm (Real.exp_pos 1).le
  have hmean' := hmean.trans (mul_le_mul hnorm' hdilate
    (latticeGaussianMean_nonneg Λ t (j + 1) _ H) (by positivity))
  have hmass' := hmass.trans (mul_le_mul_of_nonneg_right hnorm' hmass0)
  refine ⟨β, ?_, ?_⟩
  · have hh := mul_le_mul_of_nonneg_left hmean' (Real.exp_pos (4 * Real.pi)).le
    have he : Real.exp (4 * Real.pi) * Real.exp (-4 * Real.pi) = 1 := by
      rw [← Real.exp_add]
      ring_nf
      exact Real.exp_zero
    have he' : Real.exp (4 * Real.pi) * Real.exp 1 = Real.exp (4 * Real.pi + 1) :=
      (Real.exp_add _ _).symm
    have hleft : Real.exp (4 * Real.pi) *
        (Real.exp (-4 * Real.pi) * Real.sqrt t *
          latticeGaussianMean (latticeHyperplane Λ (normalFunctional ζ))
            (t * (1 + ε) ^ 2) (j + 1) β H) =
        Real.sqrt t * latticeGaussianMean (latticeHyperplane Λ (normalFunctional ζ))
          (t * (1 + ε) ^ 2) (j + 1) β H := by rw [← mul_assoc, ← mul_assoc, he, one_mul]
    rw [hleft] at hh
    have hright : Real.exp (4 * Real.pi) *
        (Real.exp 1 * (Real.sqrt t * L) * (2 * K * latticeGaussianMean Λ t (j + 1) α N)) =
        Real.sqrt t * ((2 * Real.exp (4 * Real.pi + 1) * L * K) *
          latticeGaussianMean Λ t (j + 1) α N) := by rw [← he']; ring
    rw [hright] at hh
    exact (mul_le_mul_iff_right₀ hspos).mp hh
  · have hright : Real.exp 1 * (Real.sqrt t * L) * normalizedLatticeGaussian Λ t 0 =
        Real.sqrt t * (Real.exp 1 * L * normalizedLatticeGaussian Λ t 0) := by ring
    rw [hright] at hmass'
    exact (mul_le_mul_iff_right₀ hspos).mp hmass'

end Erdos3

end

section

namespace Erdos3

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem PolynomialIntervalPowerBound.dimension_reduction {j C e : ℕ}
    (hW : PolynomialIntervalPowerBound (j + 1) C e)
    (Λ : Submodule ℤ E) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    {t : ℝ} (ht : 0 < t) (α : E) (N : ℕ)
    (hN : 2 * schmidtStepFactor C e (Module.finrank ℝ E) (normalizedLatticeGaussian Λ t 0) ≤ N)
    (hsmall : latticeGaussianMean Λ t (j + 1) α N < 1 / 2) :
    let A := normalizedLatticeGaussian Λ t 0
    let d := Module.finrank ℝ E
    let L := schmidtRadiusFactor d A
    let K := schmidtStepFactor C e d A
    let ε := ((d : ℝ) + 1)⁻¹
    ∃ (ζ : E) (H : ℕ) (β : (normalFunctional ζ).ker),
      ζ ≠ 0 ∧ ζ ∈ euclideanDualLattice Λ ∧
      IsZLattice ℝ (latticeHyperplane Λ (normalFunctional ζ)) ∧
      Module.finrank ℝ (normalFunctional ζ).ker + 1 = d ∧
      0 < H ∧ K * H ≤ N ∧ (N : ℝ) ≤ 2 * K * H ∧
      latticeGaussianMean (latticeHyperplane Λ (normalFunctional ζ))
          (t * (1 + ε) ^ 2) (j + 1) β H ≤
        (2 * Real.exp (4 * Real.pi + 1) * L * K) * latticeGaussianMean Λ t (j + 1) α N ∧
      normalizedLatticeGaussian (latticeHyperplane Λ (normalFunctional ζ))
          (t * (1 + ε) ^ 2) 0 ≤ Real.exp 1 * L * A := by
  let A := normalizedLatticeGaussian Λ t 0
  let d := Module.finrank ℝ E
  let L := schmidtRadiusFactor d A
  let K := schmidtStepFactor C e d A
  let ε := ((d : ℝ) + 1)⁻¹
  let B := (C : ℝ) * (8 * A) ^ e
  let S := Real.exp Real.pi * A
  have hA : 1 ≤ A := normalizedLatticeGaussian_origin_ge_one Λ ht
  have hA0 : 0 ≤ A := by linarith
  have hL : 0 < L := schmidtRadiusFactor_pos d hA
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hS : 0 ≤ S := by dsimp [S]; positivity
  obtain ⟨hK, hBK, hQK, hSK⟩ := schmidtStepFactor_bounds C e d hA
  change 1 ≤ K at hK
  change B ≤ K at hBK
  change B * (L * S) ≤ K at hQK
  change B * S ≤ ε * K at hSK
  change 2 * K ≤ N at hN
  have hKpos : 0 < K := by linarith
  have hNpos : 0 < N := by
    have : (0 : ℝ) < N := by linarith
    exact_mod_cast this
  have hsize : B ≤ 2 * (N : ℝ) + 1 := by linarith
  obtain ⟨ξ, hξdual, hξ, hξnorm, q, hq, hqB, p, hp⟩ :=
    hW.short_dual_vector Λ ht α N hsize hsmall
  obtain ⟨m, ζ, w, hm, hsplit, hζ, hζnorm, hζdual, hwΛ, hw, hs, hmLS⟩ :=
    exists_temperature_bounded_primitive_normal Λ ξ hξ hξdual ht hL.le hξnorm
  change Real.sqrt t ≤ ‖ζ‖ * S at hs
  change |(m : ℝ)| ≤ L * S at hmLS
  have hqB' : (q : ℝ) ≤ B := hqB
  have ha : |(((q : ℤ) * m : ℤ) : ℝ)| ≤ B * (L * S) := by
    rw [Int.cast_mul, Int.cast_natCast, abs_mul, Nat.abs_cast]
    exact mul_le_mul hqB' hmLS (abs_nonneg _) hB
  obtain ⟨H, hH, hHN, hNH⟩ := exists_schmidt_shorter_interval hKpos N hN
  have hHQ : (H : ℝ) * (B * (L * S)) ≤ N := by
    have hh := mul_le_mul_of_nonneg_left hQK (Nat.cast_nonneg H : (0 : ℝ) ≤ H)
    nlinarith [hh]
  obtain ⟨hε, hεone⟩ := schmidt_step_epsilon_bounds d
  have hHBS : (H : ℝ) * B * S ≤ ε * N := by
    have hh := mul_le_mul_of_nonneg_left hSK (Nat.cast_nonneg H : (0 : ℝ) ≤ H)
    have hh' := mul_le_mul_of_nonneg_left hHN hε.le
    nlinarith [hh, hh']
  have hdim : Module.finrank ℝ (normalFunctional ζ).ker + 1 = d :=
    hyperplane_finrank (normalFunctional ζ) w hw
  have hbudget : (Module.finrank ℝ (normalFunctional ζ).ker : ℝ) * ε ≤ 1 :=
    schmidt_step_epsilon_budget (by omega : Module.finrank ℝ (normalFunctional ζ).ker ≤ d)
  have hΓ := latticeHyperplane_isZLattice Λ (normalFunctional ζ)
    ((mem_euclideanDualLattice Λ ζ).mp hζdual) w hwΛ hw
  obtain ⟨β, hmean, hmass⟩ := exists_schmidt_dilated_mean_transfer Λ α ξ ζ w m p q j H N
    hm hq hsplit hζ hζdual hwΛ hw hNpos ht (by positivity) hB hS hL.le
    hε.le hεone hbudget hs hζnorm ha hp hHQ hHBS hK hNH
  exact ⟨ζ, H, β, hζ, hζdual, hΓ, hdim, hH, hHN, hNH, hmean, hmass⟩

end Erdos3

end

section

namespace Erdos3

theorem one_le_power_mul_of_one_le_mul {V F : ℝ} (hV : 1 ≤ V) (hF : 0 ≤ F)
    (h : 1 ≤ V * F) (d : ℕ) : 1 ≤ V ^ (d + 1) * F := by
  calc
    1 ≤ V * F := h
    _ ≤ V ^ d * (V * F) :=
      le_mul_of_one_le_left (mul_nonneg (by linarith) hF) (one_le_pow₀ hV)
    _ = V ^ (d + 1) * F := by rw [pow_succ]; ring

theorem PolynomialIntervalPowerBound.gaussian_mean_iteration
    {j C e D : ℕ} (hW : PolynomialIntervalPowerBound (j + 1) C e)
    {M U V : ℝ} (hM : 1 ≤ M) (hU : 1 ≤ U)
    (hLM : Real.exp 1 * schmidtRadiusFactor D U ≤ M)
    (hV : 2 ≤ V) (hKV : 4 * schmidtStepFactor C e D U + 1 ≤ V)
    (hTV : 2 * Real.exp (4 * Real.pi + 1) * schmidtRadiusFactor D U *
      schmidtStepFactor C e D U ≤ V) (d : ℕ) :
    ∀ (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
      (Λ : Submodule ℤ E) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
      {t : ℝ}, 0 < t → ∀ (α : E) (N : ℕ),
      Module.finrank ℝ E = d → d ≤ D →
      normalizedLatticeGaussian Λ t 0 * M ^ d ≤ U →
      1 ≤ V ^ (d + 1) * latticeGaussianMean Λ t (j + 1) α N := by
  have hVone : 1 ≤ V := by linarith
  have hV0 : 0 ≤ V := by linarith
  have hM0 : 0 ≤ M := by linarith
  induction d with
  | zero =>
    intro E _ _ _ _ _ Λ _ _ t ht α N hdim hd hmass
    rw [latticeGaussianMean_of_finrank_zero Λ hdim]
    simpa using hVone
  | succ d ih =>
    intro E _ _ _ _ _ Λ _ _ t ht α N hdim hd hmass
    have hA := normalizedLatticeGaussian_origin_ge_one Λ ht
    have hA0 : 0 ≤ normalizedLatticeGaussian Λ t 0 := by linarith
    have hAU : normalizedLatticeGaussian Λ t 0 ≤ U := by
      exact (le_mul_of_one_le_right hA0 (one_le_pow₀ hM)).trans hmass
    have hdimD : Module.finrank ℝ E ≤ D := by omega
    have hL := schmidtRadiusFactor_mono hdimD (by linarith : 0 < normalizedLatticeGaussian Λ t 0) hAU
    have hK := schmidtStepFactor_mono C e hdimD hA hAU
    have hF0 := latticeGaussianMean_nonneg Λ t (j + 1) α N
    by_cases hsmall : latticeGaussianMean Λ t (j + 1) α N < 1 / 2
    · by_cases hN : 2 * schmidtStepFactor C e (Module.finrank ℝ E)
          (normalizedLatticeGaussian Λ t 0) ≤ (N : ℝ)
      · obtain ⟨ζ, H, β, hζ, hζdual, hΓ, hdrop, hH, hHN, hNH, hmean, hmass'⟩ :=
          hW.dimension_reduction Λ ht α N hN hsmall
        let : IsZLattice ℝ (latticeHyperplane Λ (normalFunctional ζ)) := hΓ
        have hdim' : Module.finrank ℝ (normalFunctional ζ).ker = d := by omega
        have ht' : 0 < t * (1 + ((Module.finrank ℝ E : ℝ) + 1)⁻¹) ^ 2 := by positivity
        have hLM' : Real.exp 1 * schmidtRadiusFactor (Module.finrank ℝ E)
            (normalizedLatticeGaussian Λ t 0) ≤ M :=
          (mul_le_mul_of_nonneg_left hL (Real.exp_pos 1).le).trans hLM
        have hmassM := hmass'.trans (mul_le_mul_of_nonneg_right hLM' hA0)
        have hinvariant : normalizedLatticeGaussian (latticeHyperplane Λ (normalFunctional ζ))
            (t * (1 + ((Module.finrank ℝ E : ℝ) + 1)⁻¹) ^ 2) 0 * M ^ d ≤ U := by
          calc
            _ ≤ (M * normalizedLatticeGaussian Λ t 0) * M ^ d :=
              mul_le_mul_of_nonneg_right hmassM (pow_nonneg hM0 _)
            _ = normalizedLatticeGaussian Λ t 0 * M ^ (d + 1) := by rw [pow_succ]; ring
            _ ≤ U := hmass
        have hih := ih (normalFunctional ζ).ker (latticeHyperplane Λ (normalFunctional ζ))
          ht' β H hdim' (by omega) hinvariant
        have hT : 2 * Real.exp (4 * Real.pi + 1) *
            schmidtRadiusFactor (Module.finrank ℝ E) (normalizedLatticeGaussian Λ t 0) *
            schmidtStepFactor C e (Module.finrank ℝ E) (normalizedLatticeGaussian Λ t 0) ≤ V := by
          apply le_trans _ hTV
          apply mul_le_mul
          · exact mul_le_mul_of_nonneg_left hL (by positivity)
          · exact hK
          · exact (schmidtStepFactor_bounds C e (Module.finrank ℝ E) hA).1.trans' (by norm_num)
          · have := (schmidtRadiusFactor_pos D hU).le; positivity
        have hmeanV := hmean.trans (mul_le_mul_of_nonneg_right hT hF0)
        calc
          1 ≤ V ^ (d + 1) * latticeGaussianMean (latticeHyperplane Λ (normalFunctional ζ))
              (t * (1 + ((Module.finrank ℝ E : ℝ) + 1)⁻¹) ^ 2) (j + 1) β H := hih
          _ ≤ V ^ (d + 1) * (V * latticeGaussianMean Λ t (j + 1) α N) :=
            mul_le_mul_of_nonneg_left hmeanV (pow_nonneg hV0 _)
          _ = V ^ (d + 1 + 1) * latticeGaussianMean Λ t (j + 1) α N := by rw [pow_succ]; ring
      · have hzero := hA.trans (latticeGaussianMean_zero_term Λ t j N α)
        have hNV : 2 * (N : ℝ) + 1 ≤ V := by linarith
        have hVF := hzero.trans (mul_le_mul_of_nonneg_right hNV hF0)
        exact one_le_power_mul_of_one_le_mul hVone hF0 hVF (d + 1)
    · have hVF : 1 ≤ V * latticeGaussianMean Λ t (j + 1) α N := by nlinarith
      exact one_le_power_mul_of_one_le_mul hVone hF0 hVF (d + 1)

end Erdos3

end

section

namespace Erdos3

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem PolynomialIntervalPowerBound.gaussian_mean_lower_bound {j C e : ℕ}
    (hW : PolynomialIntervalPowerBound (j + 1) C e)
    (Λ : Submodule ℤ E) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    {t : ℝ} (ht : 0 < t) (α : E) (N : ℕ) :
    let A := normalizedLatticeGaussian Λ t 0
    let d := Module.finrank ℝ E
    let M := schmidtMassMultiplier d A
    1 ≤ (schmidtDegreeConstant C e * A ^ (e + 1) * M ^ (d * (e + 1) + 2)) ^ (d + 1) *
      latticeGaussianMean Λ t (j + 1) α N := by
  let A := normalizedLatticeGaussian Λ t 0
  let d := Module.finrank ℝ E
  let M := schmidtMassMultiplier d A
  let U := schmidtMassCeiling d A
  have hA : 1 ≤ A := normalizedLatticeGaussian_origin_ge_one Λ ht
  have hM : 1 ≤ M := schmidtMassMultiplier_ge_one d hA
  have hU : 1 ≤ U := hA.trans (schmidtMassCeiling_ge d hA)
  have hLM := schmidtMassBudget_closes d hA
  obtain ⟨hV, hKV, hTV⟩ := schmidt_uniform_cost_bounds C e d hU hM hLM
  have h := hW.gaussian_mean_iteration hM hU hLM hV hKV hTV d E Λ ht α N rfl le_rfl le_rfl
  have hid : schmidtDegreeConstant C e * U ^ (e + 1) * M ^ 2 =
      schmidtDegreeConstant C e * A ^ (e + 1) * M ^ (d * (e + 1) + 2) := by
    change schmidtDegreeConstant C e * (A * M ^ d) ^ (e + 1) * M ^ 2 = _
    rw [mul_pow, ← pow_mul, pow_add]
    ring
  rw [hid] at h
  exact h

theorem schmidt_gaussian_mean_lower_bound (j : ℕ) :
    ∃ C e : ℕ, 0 < C ∧ 0 < e ∧
      ∀ (F : Type*) [NormedAddCommGroup F] [InnerProductSpace ℝ F]
        [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
        (Λ : Submodule ℤ F) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
        (t : ℝ) (α : F) (N : ℕ), 0 < t →
        let A := normalizedLatticeGaussian Λ t 0
        let d := Module.finrank ℝ F
        let M := schmidtMassMultiplier d A
        1 ≤ (schmidtDegreeConstant C e * A ^ (e + 1) * M ^ (d * (e + 1) + 2)) ^ (d + 1) *
          latticeGaussianMean Λ t (j + 1) α N := by
  obtain ⟨C, e, hC, he, hW⟩ := polynomial_weyl_inverse_power_interval j
  exact ⟨C, e, hC, he, fun F _ _ _ _ _ Λ _ _ t α N ht =>
    hW.gaussian_mean_lower_bound Λ ht α N⟩

end Erdos3

end

section

namespace Erdos3

noncomputable def schmidtMeanDenominator (C e d : ℕ) (A : ℝ) : ℝ :=
  (schmidtDegreeConstant C e * A ^ (e + 1) *
    (schmidtMassMultiplier d A) ^ (d * (e + 1) + 2)) ^ (d + 1)

theorem schmidtMeanDenominator_pos (C e d : ℕ) {A : ℝ} (hA : 1 ≤ A) :
    0 < schmidtMeanDenominator C e d A := by
  have hApos : 0 < A := by linarith
  have hMpos : 0 < schmidtMassMultiplier d A := by
    have := schmidtMassMultiplier_ge_one d hA
    linarith
  unfold schmidtMeanDenominator schmidtDegreeConstant
  positivity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem exists_positive_lattice_approx_of_gaussian_mean
    (Λ : Submodule ℤ E) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    (α : E) (j N : ℕ) {t R D : ℝ} (ht : 0 < t) (hR : 0 ≤ R) (hD : 0 < D)
    (hmean : 1 ≤ D * latticeGaussianMean Λ t (j + 1) α N)
    (hlength : 2 * D * normalizedLatticeGaussian Λ t 0 < 2 * (N : ℝ) + 1)
    (htail : 2 * D * (Real.exp (-Real.pi * t * R ^ 2 / 2) *
      (2 : ℝ) ^ Module.finrank ℝ E * normalizedLatticeGaussian Λ t 0) < 1) :
    ∃ q : ℕ, 0 < q ∧ q ≤ N ∧ ∃ v ∈ Λ, ‖(q : ℝ) ^ (j + 1) • α - v‖ < R := by
  obtain ⟨n, hn, hnN, hscore⟩ := exists_nonzero_index_of_gaussian_mean Λ t α j N hD
    (show 0 ≤ Real.exp (-Real.pi * t * R ^ 2 / 2) *
      (2 : ℝ) ^ Module.finrank ℝ E * normalizedLatticeGaussian Λ t 0 from
      mul_nonneg (by positivity) (normalizedLatticeGaussian_nonneg Λ t 0)) hmean hlength htail
  have hnear : ∃ m : Λ, ‖(n : ℝ) ^ (j + 1) • α - (m : E)‖ < R := by
    by_contra! hfar
    exact (normalizedLatticeGaussian_le_of_far Λ ht hR _ hfar).not_gt hscore
  obtain ⟨m, hm⟩ := hnear
  exact exists_positive_monomial_index Λ α (j + 1) N n hn hnN (m : E) m.property hm

theorem PolynomialIntervalPowerBound.lattice_recurrence {j C e : ℕ}
    (hW : PolynomialIntervalPowerBound (j + 1) C e)
    (Λ : Submodule ℤ E) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    (α : E) (N : ℕ) {t R : ℝ} (ht : 0 < t) (hR : 0 ≤ R)
    (hlength : 2 * schmidtMeanDenominator C e (Module.finrank ℝ E) (normalizedLatticeGaussian Λ t 0) *
      normalizedLatticeGaussian Λ t 0 < 2 * (N : ℝ) + 1)
    (htail : 2 * schmidtMeanDenominator C e (Module.finrank ℝ E) (normalizedLatticeGaussian Λ t 0) *
      (Real.exp (-Real.pi * t * R ^ 2 / 2) * (2 : ℝ) ^ Module.finrank ℝ E *
        normalizedLatticeGaussian Λ t 0) < 1) :
    ∃ q : ℕ, 0 < q ∧ q ≤ N ∧ ∃ v ∈ Λ, ‖(q : ℝ) ^ (j + 1) • α - v‖ < R := by
  exact exists_positive_lattice_approx_of_gaussian_mean Λ α j N ht hR
    (schmidtMeanDenominator_pos C e _ (normalizedLatticeGaussian_origin_ge_one Λ ht))
    (hW.gaussian_mean_lower_bound Λ ht α N) hlength htail

end Erdos3

end

section

namespace Erdos3

def schmidtRecurrenceExponent (e : ℕ) : ℕ := 15 * (e + 1) + 23

theorem schmidt_recurrence_mass_bounds (d : ℕ) {A X : ℝ}
    (hX : 2 ≤ X) (hd : (d : ℝ) + 1 ≤ X) (hconst : 121 * Real.exp 10 ≤ X)
    (hA : 1 ≤ A) (hAU : A ≤ (1 + 2 * X ^ 8) ^ d) :
    A ≤ X ^ (10 * d) ∧ schmidtMassMultiplier d A ≤ X ^ 5 := by
  have hX0 : 0 ≤ X := by linarith
  have hX1 : 1 ≤ X := by linarith
  have hX8 : 1 ≤ X ^ 8 := one_le_pow₀ hX1
  have hX2 : 3 ≤ X ^ 2 := by nlinarith
  have hbase : 1 + 2 * X ^ 8 ≤ X ^ 10 := by
    have h := mul_le_mul_of_nonneg_right hX2 (pow_nonneg hX0 8)
    have heq : X ^ 2 * X ^ 8 = X ^ 10 := by ring
    rw [heq] at h
    nlinarith
  have hAX : A ≤ X ^ (10 * d) := by
    calc
      A ≤ (1 + 2 * X ^ 8) ^ d := hAU
      _ ≤ (X ^ 10) ^ d := pow_le_pow_left₀ (by positivity) hbase d
      _ = _ := (pow_mul X 10 d).symm
  refine ⟨hAX, ?_⟩
  have hApos : 0 < A := by linarith
  have hlogA : Real.log A ≤ (10 * (d : ℝ)) * Real.log X := by
    have h := Real.log_le_log hApos hAX
    simpa only [Real.log_pow, Nat.cast_mul, Nat.cast_ofNat] using h
  have hdX : (d : ℝ) ≤ X := by linarith
  have hlogX0 := Real.log_nonneg hX1
  have hprod : (d : ℝ) * Real.log X ≤ X ^ 2 := by
    have h := mul_le_mul hdX (Real.log_le_self hX0) hlogX0 hX0
    nlinarith
  have hZ0 : 0 ≤ (d : ℝ) + Real.log A + 1 := by
    have := Real.log_nonneg hA
    positivity
  have hZ : (d : ℝ) + Real.log A + 1 ≤ 11 * X ^ 2 := by nlinarith
  have hsq := pow_le_pow_left₀ hZ0 hZ 2
  calc
    schmidtMassMultiplier d A ≤ Real.exp 10 * (11 * X ^ 2) ^ 2 :=
      mul_le_mul_of_nonneg_left hsq (Real.exp_pos _).le
    _ = (121 * Real.exp 10) * X ^ 4 := by ring
    _ ≤ X * X ^ 4 := mul_le_mul_of_nonneg_right hconst (pow_nonneg hX0 4)
    _ = X ^ 5 := by ring

theorem schmidt_recurrence_denominator_bound (C e d : ℕ) {A X : ℝ}
    (hX : 2 ≤ X) (hA : 1 ≤ A) (hc : schmidtDegreeConstant C e ≤ X)
    (hAX : A ≤ X ^ (10 * d)) (hMX : schmidtMassMultiplier d A ≤ X ^ 5) :
    2 * schmidtMeanDenominator C e d A * (2 : ℝ) ^ d * A ≤
      X ^ (schmidtRecurrenceExponent e * (d + 1) ^ 2) := by
  have hX0 : 0 ≤ X := by linarith
  have hX1 : 1 ≤ X := by linarith
  have hA0 : 0 ≤ A := by linarith
  have hc0 : 0 ≤ schmidtDegreeConstant C e := by unfold schmidtDegreeConstant; positivity
  have hM0 : 0 ≤ schmidtMassMultiplier d A := by unfold schmidtMassMultiplier; positivity
  have hinner : schmidtDegreeConstant C e * A ^ (e + 1) *
      schmidtMassMultiplier d A ^ (d * (e + 1) + 2) ≤ X ^ (15 * d * (e + 1) + 11) := by
    have hmul := mul_le_mul (mul_le_mul hc (pow_le_pow_left₀ hA0 hAX (e + 1))
      (pow_nonneg hA0 _) hX0)
      (pow_le_pow_left₀ hM0 hMX (d * (e + 1) + 2))
      (pow_nonneg hM0 _) (by positivity)
    calc
      _ ≤ X * (X ^ (10 * d)) ^ (e + 1) * (X ^ 5) ^ (d * (e + 1) + 2) := hmul
      _ = X ^ (15 * d * (e + 1) + 11) := by
        rw [← pow_mul, ← pow_mul, ← pow_succ', ← pow_add]
        congr 1
        ring
  have hD := pow_le_pow_left₀ (by positivity) hinner (d + 1)
  change schmidtMeanDenominator C e d A ≤ (X ^ (15 * d * (e + 1) + 11)) ^ (d + 1) at hD
  rw [← pow_mul] at hD
  have hD0 := (schmidtMeanDenominator_pos C e d hA).le
  have htwo := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hX d
  have htotal := mul_le_mul (mul_le_mul (mul_le_mul hX hD hD0 hX0) htwo
    (by positivity) (by positivity)) hAX hA0 (by positivity)
  calc
    _ ≤ X * X ^ ((15 * d * (e + 1) + 11) * (d + 1)) * X ^ d * X ^ (10 * d) := htotal
    _ = X ^ (((15 * d * (e + 1) + 11) * (d + 1) + 1) + d + 10 * d) := by
      rw [← pow_succ', ← pow_add, ← pow_add]
    _ ≤ _ := by
      apply pow_le_pow_right₀ hX1
      unfold schmidtRecurrenceExponent
      nlinarith

end Erdos3

end

section

namespace Erdos3

theorem monomial_recurrence_tail_budget (p d : ℕ) {X R : ℝ}
    (hX : 2 ≤ X) (hd : (d : ℝ) + 1 ≤ X) (hp : (p : ℝ) ≤ X)
    (hXR : 1 ≤ X * R) :
    X ^ (p * (d + 1) ^ 2) * Real.exp (-Real.pi * X ^ 8 * R ^ 2 / 2) < 1 := by
  have hX0 : 0 ≤ X := by linarith
  have hXpos : 0 < X := by linarith
  have hlog0 : 0 ≤ Real.log X := Real.log_nonneg (by linarith)
  have hlog : Real.log X ≤ X := Real.log_le_self hX0
  have hsq := pow_le_pow_left₀ (show 0 ≤ (d : ℝ) + 1 by positivity) hd 2
  have hdegree : (p : ℝ) * ((d : ℝ) + 1) ^ 2 ≤ X ^ 3 := by
    have h := mul_le_mul hp hsq (sq_nonneg _) hX0
    nlinarith
  have hexponent : ((p * (d + 1) ^ 2 : ℕ) : ℝ) * Real.log X ≤ X ^ 4 := by
    have h := mul_le_mul hdegree hlog hlog0 (pow_nonneg hX0 3)
    push_cast
    nlinarith
  have hpower : X ^ (p * (d + 1) ^ 2) ≤ Real.exp (X ^ 4) := by
    calc
      _ = Real.exp (((p * (d + 1) ^ 2 : ℕ) : ℝ) * Real.log X) := by
        rw [Real.exp_nat_mul, Real.exp_log hXpos]
      _ ≤ _ := Real.exp_le_exp.mpr hexponent
  have hXR2 : 1 ≤ (X * R) ^ 2 := one_le_pow₀ hXR
  have henergy : X ^ 6 ≤ X ^ 8 * R ^ 2 := by
    have h := mul_le_mul_of_nonneg_left hXR2 (pow_nonneg hX0 6)
    nlinarith [show X ^ 6 * (X * R) ^ 2 = X ^ 8 * R ^ 2 by ring]
  have h6 : 4 * X ^ 4 ≤ X ^ 6 := by
    have hx2 : (4 : ℝ) ≤ X ^ 2 := by nlinarith
    have h := mul_le_mul_of_nonneg_right hx2 (pow_nonneg hX0 4)
    nlinarith [show X ^ 2 * X ^ 4 = X ^ 6 by ring]
  have hnegative : X ^ 4 + (-Real.pi * X ^ 8 * R ^ 2 / 2) < 0 := by
    have hE0 : 0 ≤ X ^ 8 * R ^ 2 := by positivity
    have hpi := mul_nonneg (show 0 ≤ Real.pi - 3 by linarith [Real.pi_gt_three]) hE0
    have h4 : 0 < X ^ 4 := pow_pos hXpos _
    nlinarith
  calc
    _ ≤ Real.exp (X ^ 4) * Real.exp (-Real.pi * X ^ 8 * R ^ 2 / 2) :=
      mul_le_mul_of_nonneg_right hpower (Real.exp_pos _).le
    _ = Real.exp (X ^ 4 + (-Real.pi * X ^ 8 * R ^ 2 / 2)) := (Real.exp_add _ _).symm
    _ < 1 := Real.exp_lt_one_iff.mpr hnegative

theorem schmidt_recurrence_numeric_conditions (C e d N : ℕ) {A X R : ℝ}
    (hX : 2 ≤ X) (hd : (d : ℝ) + 1 ≤ X) (hp : (schmidtRecurrenceExponent e : ℝ) ≤ X)
    (hconst : 121 * Real.exp 10 ≤ X) (hc : schmidtDegreeConstant C e ≤ X)
    (hXR : 1 ≤ X * R) (hA : 1 ≤ A) (hAU : A ≤ (1 + 2 * X ^ 8) ^ d)
    (hN : X ^ (schmidtRecurrenceExponent e * (d + 1) ^ 2) ≤ N) :
    2 * schmidtMeanDenominator C e d A * A < 2 * (N : ℝ) + 1 ∧
      2 * schmidtMeanDenominator C e d A *
        (Real.exp (-Real.pi * X ^ 8 * R ^ 2 / 2) * (2 : ℝ) ^ d * A) < 1 := by
  obtain ⟨hAX, hMX⟩ := schmidt_recurrence_mass_bounds d hX hd hconst hA hAU
  have hbound := schmidt_recurrence_denominator_bound C e d hX hA hc hAX hMX
  have hD0 := (schmidtMeanDenominator_pos C e d hA).le
  have hA0 : 0 ≤ A := by linarith
  constructor
  · have htwo : 1 ≤ (2 : ℝ) ^ d := one_le_pow₀ (by norm_num)
    have hmul := mul_le_mul_of_nonneg_left htwo (show 0 ≤ 2 * schmidtMeanDenominator C e d A * A by positivity)
    nlinarith [Nat.cast_nonneg (α := ℝ) N]
  · have hmul := mul_le_mul_of_nonneg_right hbound
      (Real.exp_pos (-Real.pi * X ^ 8 * R ^ 2 / 2)).le
    have htail := monomial_recurrence_tail_budget (schmidtRecurrenceExponent e) d hX hd hp hXR
    nlinarith

end Erdos3

end

section

namespace Erdos3

noncomputable def schmidtRecurrenceBase (C e : ℕ) : ℝ :=
  2 + 121 * Real.exp 10 + schmidtDegreeConstant C e + schmidtRecurrenceExponent e

theorem schmidtRecurrenceBase_bounds (C e : ℕ) :
    2 ≤ schmidtRecurrenceBase C e ∧ 121 * Real.exp 10 ≤ schmidtRecurrenceBase C e ∧
      schmidtDegreeConstant C e ≤ schmidtRecurrenceBase C e ∧
      (schmidtRecurrenceExponent e : ℝ) ≤ schmidtRecurrenceBase C e := by
  have hc : 0 ≤ schmidtDegreeConstant C e := by unfold schmidtDegreeConstant; positivity
  have hp : (0 : ℝ) ≤ schmidtRecurrenceExponent e := Nat.cast_nonneg _
  have he := (Real.exp_pos (10 : ℝ)).le
  unfold schmidtRecurrenceBase
  constructor
  · linarith
  constructor
  · linarith
  constructor <;> linarith

theorem PolynomialIntervalPowerBound.simultaneous_monomial_recurrence_at_scale
    {j C e : ℕ} (hW : PolynomialIntervalPowerBound (j + 1) C e)
    {ι : Type*} [Fintype ι] (α : ι → ℝ) (N : ℕ) {X R : ℝ}
    (hX : schmidtRecurrenceBase C e ≤ X) (hd : (Fintype.card ι : ℝ) + 1 ≤ X)
    (hR : 0 < R) (hXR : 1 ≤ X * R)
    (hN : X ^ (schmidtRecurrenceExponent e * (Fintype.card ι + 1) ^ 2) ≤ N) :
    ∃ q : ℕ, 0 < q ∧ q ≤ N ∧ ∃ m : ι → ℤ, ∀ i, |(q : ℝ) ^ (j + 1) * α i - m i| < R := by
  obtain ⟨h2, hconst, hc, hp⟩ := schmidtRecurrenceBase_bounds C e
  have hXpos : 0 < X := by linarith
  have ht : 0 < X ^ 8 := pow_pos hXpos _
  let a : EuclideanSpace ℝ ι := WithLp.toLp 2 α
  have hA := normalizedLatticeGaussian_origin_ge_one (standardEuclideanLattice ι) ht
  have hAU := standardLatticeGaussian_origin_bound ι ht
  obtain ⟨hlength, htail⟩ := schmidt_recurrence_numeric_conditions C e (Fintype.card ι) N
    (h2.trans hX) hd (hp.trans hX) (hconst.trans hX) (hc.trans hX) hXR hA hAU hN
  obtain ⟨q, hq, hqN, v, hv, hclose⟩ := hW.lattice_recurrence (standardEuclideanLattice ι) a N ht hR.le
    (by simpa only [finrank_euclideanSpace] using hlength)
    (by simpa only [finrank_euclideanSpace] using htail)
  choose m hm using (mem_standardEuclideanLattice ι v).mp hv
  refine ⟨q, hq, hqN, m, fun i => ?_⟩
  calc
    |(q : ℝ) ^ (j + 1) * α i - m i| = ‖((q : ℝ) ^ (j + 1) • a - v) i‖ := by
      change _ = |(q : ℝ) ^ (j + 1) * α i - v i|
      rw [hm i]
    _ ≤ ‖(q : ℝ) ^ (j + 1) • a - v‖ := PiLp.norm_apply_le _ i
    _ < R := hclose

theorem PolynomialIntervalPowerBound.simultaneous_monomial_recurrence
    {j C e : ℕ} (hW : PolynomialIntervalPowerBound (j + 1) C e)
    {ι : Type*} [Fintype ι] (α : ι → ℝ) (N : ℕ) {R : ℝ}
    (hR : 0 < R) (hR1 : R ≤ 1)
    (hN : (schmidtRecurrenceBase C e * ((Fintype.card ι : ℝ) + 1) / R) ^
      (schmidtRecurrenceExponent e * (Fintype.card ι + 1) ^ 2) ≤ N) :
    ∃ q : ℕ, 0 < q ∧ q ≤ N ∧ ∃ m : ι → ℤ, ∀ i, |(q : ℝ) ^ (j + 1) * α i - m i| < R := by
  have hK := (schmidtRecurrenceBase_bounds C e).1
  have hd : (1 : ℝ) ≤ (Fintype.card ι : ℝ) + 1 := by have := Nat.cast_nonneg (α := ℝ) (Fintype.card ι); linarith
  have hK0 : 0 ≤ schmidtRecurrenceBase C e := by linarith
  have hd0 : 0 ≤ (Fintype.card ι : ℝ) + 1 := by linarith
  have hbase : schmidtRecurrenceBase C e ≤
      schmidtRecurrenceBase C e * ((Fintype.card ι : ℝ) + 1) / R := by
    apply (le_div_iff₀ hR).mpr
    nlinarith
  have hdim : (Fintype.card ι : ℝ) + 1 ≤
      schmidtRecurrenceBase C e * ((Fintype.card ι : ℝ) + 1) / R := by
    apply (le_div_iff₀ hR).mpr
    nlinarith
  have hprod : 1 ≤ (schmidtRecurrenceBase C e * ((Fintype.card ι : ℝ) + 1) / R) * R := by
    rw [div_mul_cancel₀ _ hR.ne']
    nlinarith
  exact hW.simultaneous_monomial_recurrence_at_scale α N hbase hdim hR hprod hN

theorem simultaneous_monomial_recurrence (j : ℕ) :
    ∃ (K : ℝ) (p : ℕ), 1 ≤ K ∧ 0 < p ∧
      ∀ (ι : Type*) [Fintype ι] (α : ι → ℝ) (N : ℕ) (R : ℝ), 0 < R → R ≤ 1 →
        (K * ((Fintype.card ι : ℝ) + 1) / R) ^ (p * (Fintype.card ι + 1) ^ 2) ≤ N →
        ∃ q : ℕ, 0 < q ∧ q ≤ N ∧ ∃ m : ι → ℤ, ∀ i, |(q : ℝ) ^ (j + 1) * α i - m i| < R := by
  obtain ⟨C, e, hC, he, hW⟩ := polynomial_weyl_inverse_power_interval j
  refine ⟨schmidtRecurrenceBase C e, schmidtRecurrenceExponent e,
    (show 1 ≤ schmidtRecurrenceBase C e by linarith [(schmidtRecurrenceBase_bounds C e).1]), ?_, ?_⟩
  · unfold schmidtRecurrenceExponent
    omega
  · intro ι _ α N R hR hR1 hN
    exact hW.simultaneous_monomial_recurrence α N hR hR1 hN

end Erdos3

end

section

namespace Erdos3

open Polynomial

theorem PolynomialIntervalPowerBound.polynomial_coordinate_reduction
    {j C e : ℕ} (hW : PolynomialIntervalPowerBound (j + 1) C e)
    {ι : Type*} [Fintype ι] (P : ι → Polynomial ℝ)
    (hP : ∀ i, (P i).natDegree ≤ j + 1) (H : ℕ) (hH : 0 < H)
    (hsize : schmidtRecurrenceBase C e * ((Fintype.card ι : ℝ) + 1) ≤ H) :
    ∃ q : ℕ, 0 < q ∧
      q ≤ H ^ ((j + 3) * schmidtRecurrenceExponent e * (Fintype.card ι + 1) ^ 2) ∧
      ∃ m : ι → ℤ, ∀ a : ℝ, ∃ R : ι → Polynomial ℝ,
        (∀ i, (R i).natDegree ≤ j) ∧ ∀ n < H, ∀ i,
          |(P i).eval (a + q * n) -
            ((R i).eval (n : ℝ) + ((m i * (n : ℤ) ^ (j + 1) : ℤ) : ℝ))| ≤ 1 / (H : ℝ) := by
  have hHR : (0 : ℝ) < H := by exact_mod_cast hH
  have hH1 : (1 : ℝ) ≤ H := by exact_mod_cast hH
  let τ := 1 / (H : ℝ) ^ (j + 2)
  let Q := H ^ ((j + 3) * schmidtRecurrenceExponent e * (Fintype.card ι + 1) ^ 2)
  have hτ : 0 < τ := by dsimp [τ]; positivity
  have hτ1 : τ ≤ 1 := by
    dsimp [τ]
    have hp : (1 : ℝ) ≤ (H : ℝ) ^ (j + 2) := one_le_pow₀ hH1
    simpa only [div_one] using one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1) hp
  have hbase : schmidtRecurrenceBase C e * ((Fintype.card ι : ℝ) + 1) / τ ≤ (H : ℝ) ^ (j + 3) := by
    dsimp [τ]
    rw [one_div, div_inv_eq_mul]
    exact (mul_le_mul_of_nonneg_right hsize (pow_nonneg hHR.le (j + 2))).trans_eq
      (pow_succ' (H : ℝ) (j + 2)).symm
  have hQ : (schmidtRecurrenceBase C e * ((Fintype.card ι : ℝ) + 1) / τ) ^
      (schmidtRecurrenceExponent e * (Fintype.card ι + 1) ^ 2) ≤ (Q : ℝ) := by
    have hnonneg : 0 ≤ schmidtRecurrenceBase C e * ((Fintype.card ι : ℝ) + 1) / τ := by
      have := (schmidtRecurrenceBase_bounds C e).1
      positivity
    have h := pow_le_pow_left₀ hnonneg hbase (schmidtRecurrenceExponent e * (Fintype.card ι + 1) ^ 2)
    simpa only [Q, Nat.cast_pow, ← pow_mul, Nat.mul_assoc] using h
  obtain ⟨q, hq, hqQ, m, hm⟩ := hW.simultaneous_monomial_recurrence
    (fun i => (P i).coeff (j + 1)) Q hτ hτ1 hQ
  have hqR : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  refine ⟨q, hq, hqQ, m, fun a => ⟨(fun i => affinePhaseRemainder (P i) (j + 1) a q),
    (fun i => affinePhaseRemainder_degree (P i) (hP i) a q hqR), ?_⟩⟩
  intro n hn i
  have hm' : |(P i).coeff (j + 1) * (q : ℝ) ^ (j + 1) - m i| ≤ τ := by
    simpa only [mul_comm] using (hm i).le
  have h := affinePhaseRemainder_error (P i) (hP i) a q hqR (m i) hτ.le hm' hn
  have hid : τ * (H : ℝ) ^ (j + 1) = 1 / (H : ℝ) := by
    dsimp [τ]
    rw [show j + 2 = (j + 1) + 1 by omega, pow_succ]
    field_simp
  simpa only [hid] using h

end Erdos3

end

section

namespace Erdos3

open Polynomial
open scoped NNReal

theorem PolynomialIntervalPowerBound.polynomial_progression_reduction
    {j C e : ℕ} (hW : PolynomialIntervalPowerBound (j + 1) C e)
    {ι : Type*} [Fintype ι] (P : ι → Polynomial ℝ)
    (hP : ∀ i, (P i).natDegree ≤ j + 1) (H : ℕ) (hH : 0 < H)
    (hsize : schmidtRecurrenceBase C e * ((Fintype.card ι : ℝ) + 1) ≤ H)
    {F : (ι → ℝ) → ℝ} {L : ℝ≥0} (hF : LipschitzWith L F)
    (hperiod : ∀ x : ι → ℝ, ∀ m : ι → ℤ, F (fun i => x i + m i) = F x) :
    ∃ q : ℕ, 0 < q ∧
      q ≤ H ^ ((j + 3) * schmidtRecurrenceExponent e * (Fintype.card ι + 1) ^ 2) ∧
      ∀ a : ℝ, ∃ R : ι → Polynomial ℝ, (∀ i, (R i).natDegree ≤ j) ∧
        ∀ n < H, dist (F (fun i => (P i).eval (a + q * n)))
          (F (fun i => (R i).eval (n : ℝ))) ≤ (L : ℝ) / H := by
  have hHR : (0 : ℝ) < H := by exact_mod_cast hH
  have hH1 : (1 : ℝ) ≤ H := by exact_mod_cast hH
  let τ := 1 / (H : ℝ) ^ (j + 2)
  let Q := H ^ ((j + 3) * schmidtRecurrenceExponent e * (Fintype.card ι + 1) ^ 2)
  have hτ : 0 < τ := by dsimp [τ]; positivity
  have hτ1 : τ ≤ 1 := by
    dsimp [τ]
    have hp : (1 : ℝ) ≤ (H : ℝ) ^ (j + 2) := one_le_pow₀ hH1
    simpa only [div_one] using one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1) hp
  have hbase : schmidtRecurrenceBase C e * ((Fintype.card ι : ℝ) + 1) / τ ≤ (H : ℝ) ^ (j + 3) := by
    dsimp [τ]
    rw [one_div, div_inv_eq_mul]
    calc
      _ ≤ (H : ℝ) * (H : ℝ) ^ (j + 2) :=
        mul_le_mul_of_nonneg_right hsize (pow_nonneg hHR.le (j + 2))
      _ = _ := (pow_succ' (H : ℝ) (j + 2)).symm
  have hQ : (schmidtRecurrenceBase C e * ((Fintype.card ι : ℝ) + 1) / τ) ^
      (schmidtRecurrenceExponent e * (Fintype.card ι + 1) ^ 2) ≤ (Q : ℝ) := by
    have hnonneg : 0 ≤ schmidtRecurrenceBase C e * ((Fintype.card ι : ℝ) + 1) / τ := by
      have := (schmidtRecurrenceBase_bounds C e).1
      positivity
    have h := pow_le_pow_left₀ hnonneg hbase (schmidtRecurrenceExponent e * (Fintype.card ι + 1) ^ 2)
    simpa only [Q, Nat.cast_pow, ← pow_mul, Nat.mul_assoc] using h
  obtain ⟨q, hq, hqQ, m, hm⟩ := hW.simultaneous_monomial_recurrence
    (fun i => (P i).coeff (j + 1)) Q hτ hτ1 hQ
  refine ⟨q, hq, hqQ, fun a => ?_⟩
  have hqR : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  have hm' (i : ι) : |(P i).coeff (j + 1) * (q : ℝ) ^ (j + 1) - m i| ≤ τ := by
    simpa only [mul_comm] using (hm i).le
  obtain ⟨R, hR, herror⟩ := polynomial_torus_degree_reduction P hP a (q : ℝ) hqR m hτ.le hm' hF hperiod
  refine ⟨R, hR, fun n hn => ?_⟩
  have herr := herror n hn
  have hid : (L : ℝ) * (τ * (H : ℝ) ^ (j + 1)) = (L : ℝ) / H := by
    dsimp [τ]
    rw [show j + 2 = (j + 1) + 1 by omega, pow_succ]
    field_simp
  simpa only [hid] using herr

end Erdos3

end

section

namespace Erdos3

universe u

open Polynomial

def PolynomialCoordinatePartitionBound (k : ℕ) (K : ℝ) (p : ℕ) : Prop :=
  ∀ (ι : Type u) [Fintype ι] (P : ι → Polynomial ℝ),
    (∀ i, (P i).natDegree ≤ k) → ∀ (N H : ℕ), 0 < H →
    K * ((Fintype.card ι : ℝ) + 1) ≤ H →
    H ^ (p * (Fintype.card ι + 1) ^ (2 * k)) ≤ N →
    ∃ (Q : FiniteProgressionPartition N) (z : Q.Label → ι → ℝ) (m : Q.Label → ℕ → ι → ℤ),
      Fintype.card Q.Label * H ≤ 2 ^ k * N ∧
      ∀ i n, n < Q.length i → ∀ j,
        |(P j).eval ((Q.start i + Q.step i * n : ℕ) : ℝ) - m i n j - z i j| ≤ (k : ℝ) / H

theorem polynomialCoordinatePartitionBound_zero : PolynomialCoordinatePartitionBound.{u} 0 1 1 := by
  intro ι _ P hP N H hH hscale hsize
  have hHN : H ≤ N := by simpa using hsize
  refine ⟨FiniteProgressionPartition.whole N, (fun _ j => (P j).coeff 0), (fun _ _ _ => 0), ?_, ?_⟩
  · have hcard : Fintype.card (FiniteProgressionPartition.whole N).Label = 1 := by
      let : Unique (FiniteProgressionPartition.whole N).Label := inferInstanceAs (Unique Unit)
      exact Fintype.card_unique
    rw [hcard]
    simpa using hHN
  · intro i n hn j
    have heq (x : ℝ) : (P j).eval x = (P j).coeff 0 := by
      simpa only [eval_C] using congrArg (fun Q : Polynomial ℝ => Q.eval x)
        (eq_C_of_natDegree_le_zero (hP j))
    rw [heq]
    simp

theorem PolynomialCoordinatePartitionBound.step {k p C e : ℕ} {K : ℝ}
    (hp : 0 < p) (hpartition : PolynomialCoordinatePartitionBound.{u} k K p)
    (hW : PolynomialIntervalPowerBound (k + 1) C e) :
    PolynomialCoordinatePartitionBound.{u} (k + 1) (max K (schmidtRecurrenceBase C e))
      (p * ((k + 3) * schmidtRecurrenceExponent e + 1)) := by
  intro ι _ P hP N H hH hscale hsize
  let d := Fintype.card ι
  let r := p * (d + 1) ^ (2 * k)
  let T := H ^ r
  have hr : 0 < r := Nat.mul_pos hp (pow_pos (by omega : 0 < d + 1) _)
  have hT : 0 < T := pow_pos hH _
  have hHT : H ≤ T := by
    simpa only [pow_one] using (show H ^ 1 ≤ H ^ r from pow_le_pow_right₀ (by omega) (by omega))
  have hscaleK : K * ((Fintype.card ι : ℝ) + 1) ≤ H :=
    (mul_le_mul_of_nonneg_right (le_max_left K _) (by positivity)).trans hscale
  have hscaleW : schmidtRecurrenceBase C e * ((Fintype.card ι : ℝ) + 1) ≤ T := by
    have h := (mul_le_mul_of_nonneg_right (le_max_right K _) (by positivity)).trans hscale
    exact h.trans (by exact_mod_cast hHT)
  have hsizeT : T ^ (((k + 3) * schmidtRecurrenceExponent e * (d + 1) ^ 2) + 1) ≤ N := by
    apply le_trans _ hsize
    change (H ^ r) ^ _ ≤ H ^ _
    rw [← pow_mul]
    exact pow_le_pow_right₀ (by omega) (polynomial_partition_exponent_step k p (schmidtRecurrenceExponent e) d)
  obtain ⟨q, hq, hqbound, top, hreduce⟩ := hW.polynomial_coordinate_reduction P hP T hT hscaleW
  have hfit : q * T ≤ N := by
    calc
      _ ≤ T ^ ((k + 3) * schmidtRecurrenceExponent e * (d + 1) ^ 2) * T :=
        Nat.mul_le_mul_right T hqbound
      _ = T ^ (((k + 3) * schmidtRecurrenceExponent e * (d + 1) ^ 2) + 1) := (pow_succ _ _).symm
      _ ≤ N := hsizeT
  let B := FiniteProgressionPartition.blocks N q T hq hT
  have hBlength (i : B.Label) : B.length i ≤ T := truncatedProgressionLength_le _ _ _ _
  have hBcard : Fintype.card B.Label * T ≤ 2 * N := progressionBlock_label_count_mul_le_twice hfit
  choose R hRdegree hRerror using (fun i : B.Label => hreduce (B.start i : ℝ))
  have hlocal (i : B.Label) := hpartition ι (R i) (hRdegree i) T H hH hscaleK le_rfl
  choose Q z m hQcard hQerror using hlocal
  let child (i : B.Label) := (Q i).restrict (B.length i) (hBlength i)
  let result := B.bind child
  let index (i : result.Label) (n : ℕ) := (child i.1).start i.2 + (child i.1).step i.2 * n
  let integers (i : result.Label) (n : ℕ) (j : ι) : ℤ :=
    top j * (index i n : ℤ) ^ (k + 1) + m i.1 i.2 n j
  refine ⟨result, (fun i => z i.1 i.2), integers, ?_, ?_⟩
  · have hchild (i : B.Label) : Fintype.card (child i).Label * H ≤ 2 ^ k * T := hQcard i
    calc
      Fintype.card result.Label * H ≤ Fintype.card B.Label * (2 ^ k * T) :=
        B.bind_card_mul_le child H _ hchild
      _ = 2 ^ k * (Fintype.card B.Label * T) := by ring
      _ ≤ 2 ^ k * (2 * N) := Nat.mul_le_mul_left _ hBcard
      _ = 2 ^ (k + 1) * N := by rw [pow_succ]; ring
  · rintro ⟨i, j⟩ n hn a
    let s := index ⟨i, j⟩ n
    have hsB : s < B.length i := (child i).point_lt j hn
    have hsT : s < T := hsB.trans_le (hBlength i)
    have houter := hRerror i s hsT a
    have hnQ : n < (Q i).length j := hn.trans_le ((Q i).restrict_length_le _ (hBlength i) j)
    have hinner := hQerror i j n hnQ a
    change |(R i a).eval (s : ℝ) - m i j n a - z i j a| ≤ (k : ℝ) / H at hinner
    have hindex : result.start ⟨i, j⟩ + result.step ⟨i, j⟩ * n = B.start i + q * s := by
      change (B.start i + q * (child i).start j) + (q * (child i).step j) * n = _
      dsimp [s, index]
      ring
    rw [hindex]
    have houter' : |(P a).eval ((B.start i + q * s : ℕ) : ℝ) -
        ((R i a).eval (s : ℝ) + ((top a * (s : ℤ) ^ (k + 1) : ℤ) : ℝ))| ≤ 1 / (T : ℝ) := by
      simpa only [Nat.cast_add, Nat.cast_mul] using houter
    have hid : (P a).eval ((B.start i + q * s : ℕ) : ℝ) - integers ⟨i, j⟩ n a - z i j a =
        ((P a).eval ((B.start i + q * s : ℕ) : ℝ) -
          ((R i a).eval (s : ℝ) + ((top a * (s : ℤ) ^ (k + 1) : ℤ) : ℝ))) +
        ((R i a).eval (s : ℝ) - m i j n a - z i j a) := by
      dsimp [integers, s]
      push_cast
      ring
    rw [hid]
    calc
      _ ≤ |(P a).eval ((B.start i + q * s : ℕ) : ℝ) -
          ((R i a).eval (s : ℝ) + ((top a * (s : ℤ) ^ (k + 1) : ℤ) : ℝ))| +
          |(R i a).eval (s : ℝ) - m i j n a - z i j a| := abs_add_le _ _
      _ ≤ 1 / (T : ℝ) + (k : ℝ) / H := add_le_add houter' hinner
      _ ≤ _ := by simpa only [mul_one] using polynomial_partition_error_step k (by norm_num : (0 : ℝ) ≤ 1) hH hHT

theorem exists_polynomial_coordinate_partition_bound (k : ℕ) :
    ∃ (K : ℝ) (p : ℕ), 1 ≤ K ∧ 0 < p ∧ PolynomialCoordinatePartitionBound.{u} k K p := by
  induction k with
  | zero => exact ⟨1, 1, le_rfl, by decide, polynomialCoordinatePartitionBound_zero⟩
  | succ k ih =>
    obtain ⟨K, p, hK, hp, hpartition⟩ := ih
    obtain ⟨C, e, hC, he, hW⟩ := polynomial_weyl_inverse_power_interval k
    exact ⟨max K (schmidtRecurrenceBase C e), p * ((k + 3) * schmidtRecurrenceExponent e + 1),
      hK.trans (le_max_left _ _), Nat.mul_pos hp (by omega), hpartition.step hp hW⟩

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Linear.PreparedDeckRankCardinality
noncomputable section
namespace OAI

section

namespace Erdos3

variable {J I E : Type*} [Fintype J] [Fintype I] [Fintype E]

theorem standardLatticeSection_basis_card_eq
    (W : Submodule ℝ (EuclideanSpace ℝ J))
    [IsZLattice ℝ (latticeSection (standardEuclideanLattice J) W)]
    (o : OrthonormalBasis I ℝ W)
    (bW : Module.Basis E ℤ (latticeSection (standardEuclideanLattice J) W)) :
    Fintype.card E = Fintype.card I := by
  rw [← Module.finrank_eq_card_basis bW, ZLattice.rank ℝ,
    Module.finrank_eq_card_basis o.toBasis]

theorem preparedDeckBasis_card_eq
    (U : Submodule ℝ (J → ℝ))
    [IsZLattice ℝ (latticeSection (standardEuclideanLattice J) (euclideanSubspace U))]
    (o : OrthonormalBasis I ℝ (euclideanSubspace U))
    (bW : Module.Basis E ℤ (latticeSection (standardEuclideanLattice J) (euclideanSubspace U))) :
    Fintype.card E = Fintype.card I :=
  standardLatticeSection_basis_card_eq (euclideanSubspace U) o bW

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Dynamics.AllocatedCandidateNativeMajorBudget
noncomputable section
namespace OAI

section

namespace Erdos3

def allocatedCandidateNativeMajorBudget (pNative v : ℝ) : ℝ :=
  productNiltestBudget pNative + pNative + v + 2

theorem allocatedCandidateNativeMajorBudget_bounds {pNative v : ℝ}
    (hpNative : 0 ≤ pNative) (hv : 0 ≤ v) :
    0 ≤ allocatedCandidateNativeMajorBudget pNative v ∧
      pNative ≤ allocatedCandidateNativeMajorBudget pNative v ∧
      productNiltestBudget pNative ≤ allocatedCandidateNativeMajorBudget pNative v ∧
      v ≤ allocatedCandidateNativeMajorBudget pNative v := by
  have hproduct : 0 ≤ productNiltestBudget pNative :=
    (sq_nonneg (pNative + 2)).trans (productNiltestBudget_geometry hpNative)
  unfold allocatedCandidateNativeMajorBudget
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

theorem allocatedCandidateNativeMajorBudget_nonneg {pNative v : ℝ}
    (hpNative : 0 ≤ pNative) (hv : 0 ≤ v) :
    0 ≤ allocatedCandidateNativeMajorBudget pNative v :=
  (allocatedCandidateNativeMajorBudget_bounds hpNative hv).1

theorem allocatedCandidateNativeMajorBudget_native_le {pNative v : ℝ}
    (hpNative : 0 ≤ pNative) (hv : 0 ≤ v) :
    pNative ≤ allocatedCandidateNativeMajorBudget pNative v :=
  (allocatedCandidateNativeMajorBudget_bounds hpNative hv).2.1

theorem allocatedCandidateNativeMajorBudget_product_le {pNative v : ℝ}
    (hpNative : 0 ≤ pNative) (hv : 0 ≤ v) :
    productNiltestBudget pNative ≤ allocatedCandidateNativeMajorBudget pNative v :=
  (allocatedCandidateNativeMajorBudget_bounds hpNative hv).2.2.1

theorem allocatedCandidateNativeMajorBudget_parameter_le {pNative v : ℝ}
    (hpNative : 0 ≤ pNative) (hv : 0 ≤ v) :
    v ≤ allocatedCandidateNativeMajorBudget pNative v :=
  (allocatedCandidateNativeMajorBudget_bounds hpNative hv).2.2.2

theorem allocatedCandidateNativeMajorBudget_mono {pNative qNative v w : ℝ}
    (hpNative : 0 ≤ pNative) (hNative : pNative ≤ qNative) (hvw : v ≤ w) :
    allocatedCandidateNativeMajorBudget pNative v ≤
      allocatedCandidateNativeMajorBudget qNative w := by
  unfold allocatedCandidateNativeMajorBudget productNiltestBudget productObservableLipBudget
  gcongr

theorem exists_allocated_candidate_native_major_budget (Cnative : ℕ) :
    ∃ Cmajor : ℕ, 2 ≤ Cmajor ∧ ∀ t v pNative : ℝ,
      0 ≤ t → 0 ≤ v → v ≤ t → 0 ≤ pNative →
      pNative ≤ (t + Cnative) ^ Cnative →
      allocatedCandidateNativeMajorBudget pNative v ≤ (t + Cmajor) ^ Cmajor := by
  let X : Polynomial ℕ := Polynomial.X
  let N := (X + Polynomial.C Cnative) ^ Cnative
  let P := (N + 2) ^ 2 + N + (N + (N ^ 2 + N + 3) ^ 2) + N ^ 2 + 4 + N + X + 2
  obtain ⟨Cmajor, hCmajor, hbudget⟩ := exists_natPolynomial_eval_budget P
  refine ⟨Cmajor, hCmajor, ?_⟩
  intro t v pNative ht _hv hvt hpNative hNative
  apply (allocatedCandidateNativeMajorBudget_mono hpNative hNative hvt).trans
  simpa [P, N, X, Polynomial.eval₂_pow, allocatedCandidateNativeMajorBudget,
    productNiltestBudget, productObservableLipBudget] using hbudget t ht

theorem exists_allocated_candidate_promoted_native_major_budget (Cnative : ℕ) :
    ∃ Cmajor : ℕ, 2 ≤ Cmajor ∧ ∀ t v pNative : ℝ,
      0 ≤ t → 0 ≤ v → v ≤ t → 0 ≤ pNative →
      pNative ≤ (t + Cnative) ^ Cnative →
      allocatedCandidateNativeMajorBudget (pNative + v + 2) v ≤
        (t + Cmajor) ^ Cmajor := by
  let X : Polynomial ℕ := Polynomial.X
  let N := (X + Polynomial.C Cnative) ^ Cnative + X + 2
  let P := (N + 2) ^ 2 + N + (N + (N ^ 2 + N + 3) ^ 2) + N ^ 2 + 4 + N + X + 2
  obtain ⟨Cmajor, hCmajor, hbudget⟩ := exists_natPolynomial_eval_budget P
  refine ⟨Cmajor, hCmajor, ?_⟩
  intro t v pNative ht hv hvt hpNative hNative
  have hpromoted : pNative + v + 2 ≤ (t + Cnative) ^ Cnative + t + 2 := by
    linarith
  apply (allocatedCandidateNativeMajorBudget_mono (by linarith) hpromoted hvt).trans
  simpa [P, N, X, Polynomial.eval₂_pow, allocatedCandidateNativeMajorBudget,
    productNiltestBudget, productObservableLipBudget] using hbudget t ht

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.UniformCoordinatePartition
noncomputable section
namespace OAI

section

namespace Erdos3

universe u

theorem PolynomialCoordinatePartitionBound.mono {h p p' : ℕ} {K K' : ℝ}
    (hpartition : PolynomialCoordinatePartitionBound.{u} h K p)
    (hK : K ≤ K') (hp : p ≤ p') : PolynomialCoordinatePartitionBound.{u} h K' p' := by
  intro ι _ P hP N H hH hscale hsize
  apply hpartition ι P hP N H hH
  · exact (mul_le_mul_of_nonneg_right hK (by positivity)).trans hscale
  · exact (Nat.pow_le_pow_right hH (Nat.mul_le_mul_right _ hp)).trans hsize

theorem exists_uniform_coordinate_partition_bound (s : ℕ) :
    ∃ (K : ℝ) (p : ℕ), 1 ≤ K ∧ 0 < p ∧
      ∀ h ≤ s, PolynomialCoordinatePartitionBound.{u} h K p := by
  induction s with
  | zero =>
    refine ⟨1, 1, le_rfl, by omega, ?_⟩
    intro h hh
    have heq : h = 0 := by omega
    subst h
    exact polynomialCoordinatePartitionBound_zero
  | succ s ih =>
    obtain ⟨K, p, hK, hp, hpart⟩ := ih
    obtain ⟨K', p', hK', hp', hpart'⟩ := exists_polynomial_coordinate_partition_bound.{u} (s + 1)
    refine ⟨max K K', p + p', hK.trans (le_max_left _ _), by omega, ?_⟩
    intro h hh
    by_cases hs : h ≤ s
    · exact (hpart h hs).mono (le_max_left _ _) (by omega)
    · have heq : h = s + 1 := by omega
      subst h
      exact hpart'.mono (le_max_right _ _) (by omega)

end Erdos3

end

end OAI
end

