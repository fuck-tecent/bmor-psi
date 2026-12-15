import Conjectures.Goldbach.Anon16Fermat5p19.MixedVol
noncomputable section
open NumberField NumberField.InfinitePlace NumberField.mixedEmbedding Algebra Module MeasureTheory
open scoped nonZeroDivisors Classical ComplexConjugate
namespace Fermat519.Mixed
variable {K : Type*} [Field K] [NumberField K]

theorem dot_comm (x y : mixedSpace K) : dot x y = dot y x := by
  unfold dot
  congr 1
  · exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  · refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]
    ring

def reflect (K : Type*) [Field K] [NumberField K] : mixedSpace K →ₗ[ℝ] mixedSpace K where
  toFun := dualCoord
  map_add' x y := by
    apply Prod.ext
    · rfl
    · ext1 i
      change 2 * conj (x.2 i + y.2 i) = 2 * conj (x.2 i) + 2 * conj (y.2 i)
      rw [map_add, mul_add]
  map_smul' a x := by
    apply Prod.ext
    · rfl
    · ext1 i
      change 2 * conj (a • x.2 i) = a • (2 * conj (x.2 i))
      rw [Complex.real_smul, Complex.real_smul, map_mul, Complex.conj_ofReal, mul_left_comm]

def freqMap (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) : (Idx I → ℝ) →ₗ[ℝ] mixedSpace K where
  toFun m := ∑ i, m i • dualCoord (mixedEmbedding K ((basisOfFractionalIdeal K I).traceDual i))
  map_add' m n := by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' a m := by simp only [Pi.smul_apply, smul_smul, Finset.smul_sum, RingHom.id_apply,
    smul_eq_mul]

theorem freq_pair (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) (m : Idx I → ℝ) (i : Idx I) :
    dot (fractionalIdealLatticeBasis K I i) (freqMap I m) = m i := by
  rw [dot_comm]
  change dot (∑ j, m j • dualCoord (mixedEmbedding K ((basisOfFractionalIdeal K I).traceDual j))) _ = _
  rw [dot_sum_left]
  refine Eq.trans (b := ∑ j, m j * (if i = j then 1 else 0)) (Finset.sum_congr rfl (fun j _ => ?_)) ?_
  · rw [dot_smul_left, dot_comm, pairing]
  · simp

theorem freq_injective (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) : Function.Injective (freqMap I) := by
  intro a b e
  ext i
  rw [← freq_pair I a i,e,freq_pair]

def archDual (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) : (Idx I → ℝ) ≃L[ℝ] mixedSpace K :=
  ((freqMap I).linearEquivOfInjective (freq_injective I)
    (archBasis I).toLinearEquiv.finrank_eq).toContinuousLinearEquiv

theorem archDual_int (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) (m : Idx I → ℤ) :
    archDual I (fun i => (m i : ℝ)) = dualCoord (mixedEmbedding K (dualElem I m)) := by
  change (∑ i, (m i : ℝ) • dualCoord (mixedEmbedding K ((basisOfFractionalIdeal K I).traceDual i))) =
    reflect K (mixedEmbedding K (dualElem I m))
  rw [dualElem, Module.Basis.equivFun_symm_apply, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Int.cast_smul_eq_zsmul ℝ, Int.cast_smul_eq_zsmul ℚ, map_zsmul, map_zsmul]
  rfl

theorem arch_pair (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) (x m : Idx I → ℝ) :
    dot (archBasis I x) (archDual I m) = ∑ i, m i * x i := by
  change dot ((fractionalIdealLatticeBasis K I).equivFun.symm x) (freqMap I m) = _
  rw [Basis.equivFun_symm_apply,dot_sum_left]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [dot_smul_left, freq_pair, mul_comm]

end Fermat519.Mixed
