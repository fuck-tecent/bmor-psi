import Conjectures.Goldbach.Anon16Fermat5p19.MixedDual

noncomputable section
open NumberField NumberField.InfinitePlace NumberField.mixedEmbedding Algebra Module MeasureTheory
open scoped nonZeroDivisors Classical ComplexConjugate
namespace Fermat519.Mixed
variable {K : Type*} [Field K] [NumberField K]

def archBasis (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) : (Idx I → ℝ) ≃L[ℝ] mixedSpace K :=
  (fractionalIdealLatticeBasis K I).equivFun.symm.toContinuousLinearEquiv

theorem map_archBasis (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    Measure.map (archBasis I) volume =
      ENNReal.ofReal (ZLattice.covolume (idealLattice K I))⁻¹ • volume := by
  let b := fractionalIdealLatticeBasis K I
  have hb : (Pi.basisFun ℝ (Idx I)).map (archBasis I).toLinearEquiv = b := by
    ext1 i
    change b.equivFun.symm (Pi.basisFun ℝ (Idx I) i) = b i
    apply b.equivFun.symm_apply_eq.mpr
    ext j
    simp [Pi.basisFun_apply, Pi.single_apply, eq_comm]
  have hvol : volume = (Pi.basisFun ℝ (Idx I)).addHaar := by
    rw [Basis.addHaar_def, Basis.parallelepiped_basisFun, addHaarMeasure_eq_volume_pi]
  rw [hvol, Basis.map_addHaar, hb]
  let c := ZLattice.covolume (idealLattice K I)
  have hc : 0 < c := ZLattice.covolume_pos (idealLattice K I) volume
  have hv : volume (ZSpan.fundamentalDomain b) = ENNReal.ofReal c := by
    unfold c
    rw [ZLattice.covolume_eq_measure_fundamentalDomain _ _ (fundamentalDomain_idealLattice K I),
      measureReal_def, ENNReal.ofReal_toReal (ZSpan.fundamentalDomain_isBounded _).measure_lt_top.ne]
  have hp : volume (b.parallelepiped : Set (mixedSpace K)) = ENNReal.ofReal c := by
    rw [Basis.coe_parallelepiped, ← measure_congr (ZSpan.fundamentalDomain_ae_parallelepiped b volume)]
    exact hv
  have : SigmaFinite (ENNReal.ofReal c⁻¹ • (volume : Measure (mixedSpace K))) :=
    inferInstanceAs (SigmaFinite ((Real.toNNReal c⁻¹) • (volume : Measure (mixedSpace K))))
  change b.addHaar = ENNReal.ofReal c⁻¹ • volume
  rw [Basis.addHaar_eq_iff]
  change ENNReal.ofReal c⁻¹ * volume (b.parallelepiped : Set (mixedSpace K)) = 1
  rw [hp, ENNReal.ofReal_inv_of_pos hc,
    ENNReal.inv_mul_cancel (ENNReal.ofReal_ne_zero_iff.mpr hc) ENNReal.ofReal_ne_top]

theorem norm_dualI (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    FractionalIdeal.absNorm (dualI I).val =
      ((NumberField.discr K).natAbs : ℚ)⁻¹ * (FractionalIdeal.absNorm I.val)⁻¹ := by
  rw [dualI_formula, map_mul, map_inv₀, map_inv₀, FractionalIdeal.coeIdeal_absNorm,
    NumberField.absNorm_differentIdeal K (𝓞 K)]

def primalElem (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) (m : Idx I → ℤ) : K :=
  (basisOfFractionalIdeal K I).equivFun.symm (fun i => (m i : ℚ))

theorem primal_repr (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) (m : Idx I → ℤ) (i : Idx I) :
    (basisOfFractionalIdeal K I).repr (primalElem I m) i = m i := by
  rw [← Module.Basis.equivFun_apply, primalElem, LinearEquiv.apply_symm_apply]

theorem primalElem_mem (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) (m : Idx I → ℤ) :
    primalElem I m ∈ (I : Set K) := by
  rw [← mem_span_basisOfFractionalIdeal K, Module.Basis.mem_span_iff_repr_mem]
  intro i
  exact ⟨m i, by rw [primal_repr];simp⟩

def primalEquiv (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    (Idx I → ℤ) ≃ (I : Submodule (𝓞 K) K) :=
  Equiv.ofBijective (fun m => ⟨primalElem I m, primalElem_mem I m⟩) (by
    constructor
    · intro x y h
      have h' : primalElem I x = primalElem I y := congrArg Subtype.val h
      ext i
      have : (x i : ℚ) = y i := by rw [← primal_repr I x i, h', primal_repr]
      exact_mod_cast this
    · intro v
      have hv : v.val ∈ (I : Set K) := v.property
      rw [← mem_span_basisOfFractionalIdeal K, Module.Basis.mem_span_iff_repr_mem] at hv
      choose n hn using hv
      refine ⟨n, Subtype.ext ?_⟩
      change primalElem I n = v.val
      apply (basisOfFractionalIdeal K I).equivFun.injective
      funext i
      rw [Module.Basis.equivFun_apply,primal_repr]
      simpa using hn i)

theorem archBasis_int (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) (m : Idx I → ℤ) :
    archBasis I (fun i => (m i : ℝ)) = mixedEmbedding K (primalElem I m) := by
  change (fractionalIdealLatticeBasis K I).equivFun.symm _ = _
  rw [primalElem, Basis.equivFun_symm_apply, Basis.equivFun_symm_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [fractionalIdealLatticeBasis_apply, Int.cast_smul_eq_zsmul ℝ, Int.cast_smul_eq_zsmul ℚ,
    map_zsmul]

end Fermat519.Mixed
