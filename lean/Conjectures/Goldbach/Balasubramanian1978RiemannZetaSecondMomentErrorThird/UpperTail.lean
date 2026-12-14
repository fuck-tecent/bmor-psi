import Mathlib.Analysis.MellinTransform
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Conjectures.Goldbach.Balasubramanian1978RiemannZetaSecondMomentErrorThird.LocallyIntegrable

/- Derived from TauCeti.Analysis.MellinTransform.UpperTail at v4.36.0.
Adapted to the project module layout for this proof. Apache License 2.0; see the entry file.
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Authors: The Tau Ceti contributors
-/
section
open Set Filter MeasureTheory Complex Asymptotics
open scoped Topology
namespace TauCeti
private theorem upperTail_mellin_regular {g : ℝ → ℂ} {r : ℝ} {s : ℂ}
    (hg : LocallyIntegrableOn g (Ici 1)) (hO : g =O[atTop] fun t ↦ t ^ r)
    (hs : r < s.re) :
    MellinConvergent ((Ici 1).indicator g) (-s) ∧
      MellinConvergent (fun t : ℝ ↦ Real.log t • (Ici 1).indicator g t) (-s) ∧
      HasDerivAt (mellin ((Ici 1).indicator g))
        (mellin (fun t : ℝ ↦ Real.log t • (Ici 1).indicator g t) (-s)) (-s) := by
  have hlocal : LocallyIntegrableOn ((Ici 1).indicator g) (Ioi 0) :=
    hg.indicator_of_isClosed measurableSet_Ici.nullMeasurableSet
      isOpen_Ioi.isLocallyClosed isClosed_Ici Set.inter_subset_right (by
        filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
        exact fun hn ↦ (hn ht).elim)
  have htop : (Ici 1).indicator g =O[atTop] fun t ↦ t ^ (-(-r)) := by
    rw [neg_neg]
    refine hO.congr' ?_ EventuallyEq.rfl
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
    exact (Set.indicator_of_mem ht g).symm
  have hbot : (Ici 1).indicator g =O[𝓝[>] 0] fun t ↦ t ^ (-((-s).re - 1)) := by
    apply IsBigO.of_bound 0
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    simp only [Set.indicator_of_notMem (Set.notMem_Ici.mpr ht.2) g,
      norm_zero, zero_mul, le_refl]
  have hstrip : (-s).re < -r := by simpa using hs
  exact ⟨mellinConvergent_of_isBigO_rpow hlocal htop hstrip hbot (sub_one_lt (-s).re),
    mellin_hasDerivAt_of_isBigO_rpow hlocal htop hstrip hbot (sub_one_lt (-s).re)⟩
theorem integrableOn_mul_cpow_of_isBigO {g : ℝ → ℂ} {r : ℝ}
    (hg : LocallyIntegrableOn g (Set.Ici 1)) (hO : g =O[atTop] fun t ↦ t ^ r) {s : ℂ}
    (hs : r < s.re) :
    IntegrableOn (fun t : ℝ ↦ g t * (t : ℂ) ^ (-(s + 1))) (Set.Ioi 1) := by
  have hconv := (upperTail_mellin_regular hg hO hs).1
  refine (hconv.mono_set (Set.Ioi_subset_Ioi zero_le_one)).congr_fun (fun t ht ↦ ?_)
    measurableSet_Ioi
  dsimp only
  rw [Set.indicator_of_mem (Set.mem_Ici.mpr (Set.mem_Ioi.mp ht).le), smul_eq_mul, mul_comm,
    neg_add']
end TauCeti
