import Conjectures.Goldbach.Anon16Fermat5p19.MixedArch
import Conjectures.Goldbach.Anon16Fermat5p19.GaussianFE

noncomputable section
open NumberField NumberField.InfinitePlace NumberField.mixedEmbedding Algebra Module MeasureTheory
open scoped nonZeroDivisors Classical ComplexConjugate
namespace Fermat519.Mixed
open Fermat519.Poisson
variable {K : Type*} [Field K] [NumberField K]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem reindex_ideal (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) (f : mixedSpace K → ℂ) :
    (∑' n : Idx I → ℤ, f (archBasis I (ic n))) =
      ∑' z : (I : Submodule (𝓞 K) K), f (mixedEmbedding K z) := by
  rw [← (primalEquiv I).tsum_eq (fun z => f (mixedEmbedding K z))]
  refine tsum_congr fun n => ?_
  exact congrArg f (archBasis_int I n)

theorem reindex_dual (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) (f : mixedSpace K → ℂ) :
    (∑' n : Idx I → ℤ, f (archDual I (ic n))) =
      ∑' z : (dualI I : Submodule (𝓞 K) K), f (dualCoord (mixedEmbedding K z)) := by
  rw [← (dualEquiv I).tsum_eq (fun z => f (dualCoord (mixedEmbedding K z)))]
  refine tsum_congr fun n => ?_
  exact congrArg f (archDual_int I n)

theorem ideal_summable (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) (e : mixedSpace K ≃L[ℝ] E) :
    Summable (fun z : (I : Submodule (𝓞 K) K) => gauss (e (mixedEmbedding K z))) := by
  obtain ⟨a,ha,h⟩ := gauss_bound ((archBasis I).trans e)
  apply (primalEquiv I).summable_iff.mp
  have hs : Summable (fun n : Idx I → ℤ => gauss (e (archBasis I (ic n)))) := by
    simpa only [add_zero] using! Gauss.torus_summable ha h 0
  refine hs.congr fun n => ?_
  exact congrArg (fun x => gauss (e x)) (archBasis_int I n)

theorem ideal_poisson [MeasurableSpace E] [BorelSpace E]
    (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) (e w : mixedSpace K ≃L[ℝ] E)
    {c : ℝ} (hc : 0 < c)
    (hvol : Measure.map e volume = ENNReal.ofReal c • volume)
    (hdual : ∀ x y, inner ℝ (e x) (w y) = dot x y) :
    (∑' z : (I : Submodule (𝓞 K) K), gauss (e (mixedEmbedding K z))) =
      (↑((ZLattice.covolume (idealLattice K I))⁻¹ * c : ℝ) : ℂ) *
      ∑' z : (dualI I : Submodule (𝓞 K) K), gauss (w (dualCoord (mixedEmbedding K z))) := by
  let v := (ZLattice.covolume (idealLattice K I))⁻¹
  have hv : 0 < v := inv_pos.mpr (ZLattice.covolume_pos (idealLattice K I) volume)
  have hm : Measure.map ((archBasis I).trans e) volume = ENNReal.ofReal (v * c) • volume := by
    change Measure.map (e ∘ archBasis I) volume = _
    rw [← Measure.map_map e.continuous.measurable (archBasis I).continuous.measurable,
      map_archBasis, Measure.map_smul, hvol, smul_smul, ENNReal.ofReal_mul hv.le]
    exact e.continuous.aemeasurable
  rw [← reindex_ideal I (fun x => gauss (e x)), ← reindex_dual I (fun x => gauss (w x))]
  exact gauss_poisson ((archBasis I).trans e) ((archDual I).trans w) (mul_pos hv hc) hm
    (fun x n => (hdual (archBasis I x) (archDual I (ic n))).trans (arch_pair I x (ic n)))

end Fermat519.Mixed
