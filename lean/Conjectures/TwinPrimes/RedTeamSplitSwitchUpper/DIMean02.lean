import Mathlib
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack30
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack62
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack63
import Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DIAux00
import Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DIAux01
import Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DIMean00
import Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DIMean01
import Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DIProbe00

/-
Adapted for version 4.36 from github.com/Galuisss/erdos-287-lean,
revision 5c8d4de04cfcc78f4fe458a526186930c3f3a6ef.
Copyright the Erdos287 contributors. Apache-2.0, see LICENSE.
Selected declarations, adjusted proofs and imports.
-/

-- Adapted from Erdos287.ClassicalDI.IntervalMean.Mass
section
namespace Erdos287.ClassicalDI.IntervalMean

noncomputable section

open MeasureTheory Set MaassPoincare KuznetsovRadial SpectralResolution SpectralProbe

set_option maxHeartbeats 2600000 in
theorem surfaceMass_scale {N : ℕ} (hN : 0 < N) {Y Z : ℝ}
    (hY : 0 < Y) (hZ : 0 < Z) (I : Finset ℤ) (a : ℤ → ℂ)
    (hn0 : ∀ n ∈ I, n ≠ 0) :
    surfaceMass hN Z I a hn0 ≤
      (max 1 (Z / Y)) ^ (1 / 2 : ℝ) * surfaceMass hN Y I a hn0 := by
  let μ := surfaceSpectralMeasure hN
    (bandCoefficientVector hN (1 / 4) I (fun n => star (a n)) hn0)
  have hc (W : ℝ) (hW : 0 < W) : Continuous (fun x : ℝ => W ^ (2 * Real.sqrt (1 / 4 - x))) :=
    (Real.continuous_const_rpow hW.ne').comp
      (continuous_const.mul (Real.continuous_sqrt.comp (continuous_const.sub continuous_id)))
  have hi (W : ℝ) (hW : 0 < W) :
      IntegrableOn (fun x : ℝ => W ^ (2 * Real.sqrt (1 / 4 - x))) exceptionalBand μ :=
    ((hc W hW).continuousOn.integrableOn_compact isCompact_Icc).mono_set Ico_subset_Icc_self
  change (∫ x in exceptionalBand, Z ^ (2 * Real.sqrt (1 / 4 - x)) ∂μ) ≤
    (max 1 (Z / Y)) ^ (1 / 2 : ℝ) * ∫ x in exceptionalBand, Y ^ (2 * Real.sqrt (1 / 4 - x)) ∂μ
  rw [← integral_const_mul]
  apply setIntegral_mono_on (hi Z hZ) ((hi Y hY).const_mul _) measurableSet_exceptionalBand
  intro x hx
  have hs := exceptionalBand_parameter hx
  have hp : (Z / Y) ^ (2 * Real.sqrt (1 / 4 - x)) ≤ (max 1 (Z / Y)) ^ (1 / 2 : ℝ) :=
    (Real.rpow_le_rpow (div_nonneg hZ.le hY.le) (le_max_right _ _) (by positivity)).trans
      (Real.rpow_le_rpow_of_exponent_le (le_max_left _ _) (by linarith [hs.2]))
  have he : (Z / Y) ^ (2 * Real.sqrt (1 / 4 - x)) * Y ^ (2 * Real.sqrt (1 / 4 - x)) =
      Z ^ (2 * Real.sqrt (1 / 4 - x)) := by
    rw [← Real.mul_rpow (div_nonneg hZ.le hY.le) hY.le, div_mul_cancel₀ Z hY.ne']
  rw [← he]
  exact mul_le_mul_of_nonneg_right hp (Real.rpow_nonneg hY.le _)

set_option maxHeartbeats 2600000 in
theorem mean_scale (L : ℝ) {Y Z : ℝ} (hY : 0 < Y) (hZ : 0 < Z)
    (I : Finset ℤ) (a : ℤ → ℂ) (hn0 : ∀ n ∈ I, n ≠ 0) :
    mean L Z I a hn0 ≤ (max 1 (Z / Y)) ^ (1 / 2 : ℝ) * mean L Y I a hn0 := by
  unfold mean
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum (fun N _ => surfaceMass_scale _ hY hZ I a hn0)

set_option maxHeartbeats 2600000 in
def coefficientVector {N : ℕ} (hN : 0 < N) (I : Finset ℤ) (a : ℤ → ℂ)
    (hn0 : ∀ n ∈ I, n ≠ 0) : Lp ℂ 2 (quotientArea N) :=
  subbandCoefficientVector hN (1 / 4) exceptionalBand measurableSet_exceptionalBand I a hn0

set_option maxHeartbeats 2600000 in
def growthVector {N : ℕ} (hN : 0 < N) (Y : ℝ) (hY : 0 < Y)
    (I : Finset ℤ) (a : ℤ → ℂ) (hn0 : ∀ n ∈ I, n ≠ 0) : Lp ℂ 2 (quotientArea N) :=
  cfcHom (bandLaplacian_isSelfAdjoint hN (1 / 4))
    (exceptionalHalfGrowthProfile (bandLaplacian hN (1 / 4)) Y hY)
    (coefficientVector hN I a hn0)

set_option maxHeartbeats 2600000 in
theorem growthVector_norm_sq {N : ℕ} (hN : 0 < N) (Y : ℝ) (hY : 0 < Y)
    (I : Finset ℤ) (a : ℤ → ℂ) (hn0 : ∀ n ∈ I, n ≠ 0) :
    ‖growthVector hN Y hY I a hn0‖ ^ 2 = surfaceMass hN Y I a hn0 := by
  let M := bandLaplacian hN (1 / 4)
  let hM := bandLaplacian_isSelfAdjoint hN (1 / 4)
  change ‖continuousOrbit M hM (coefficientVector hN I a hn0)
    (exceptionalHalfGrowthProfile M Y hY)‖ ^ 2 = _
  rw [continuousOrbit_norm_sq]
  simp_rw [exceptionalHalfGrowthProfile_sq]
  have hw : Continuous (fun x : ℝ => Y ^ (2 * Real.sqrt (1 / 4 - x))) :=
    (Real.continuous_const_rpow hY.ne').comp
      (continuous_const.mul (Real.continuous_sqrt.comp (continuous_const.sub continuous_id)))
  have he := integral_band_scalarMeasure_projection hN (1 / 4) hM exceptionalBand
    measurableSet_exceptionalBand exceptionalBand_subset
    (bandCoefficientVector hN (1 / 4) I (fun n => star (a n)) hn0)
    (fun x : ℝ => Y ^ (2 * Real.sqrt (1 / 4 - x))) hw.stronglyMeasurable
  exact he

end

end Erdos287.ClassicalDI.IntervalMean
end

-- Adapted from Erdos287.ClassicalDI.IntervalMean.LevelGeometricExchange
section
namespace Erdos287.ClassicalDI.IntervalMean

noncomputable section

open MeasureTheory Set Filter MaassPoincare KuznetsovRadial BesselTransform

open SpectralProbe Tests

open scoped Topology

set_option maxHeartbeats 2600000 in
theorem mem_physicalLevelMultipliers_iff (c l : ℕ+) {n m : ℤ} (hn : 0 < n) (hm : 0 < m)
    {d : ℝ} (hd : 0 < d) :
    l ∈ physicalLevelMultipliers c hn.ne' hm.ne' hd ↔
      d ≤ 4 * Real.pi * Real.sqrt ((n : ℝ) * m) / ((l : ℝ) * (c : ℝ)) := by
  rw [physicalLevelMultipliers, Finset.mem_map_equiv, Equiv.symm_symm,
    mem_ordinaryPhysicalModuli_iff hn.ne' hm.ne' hd, levelModulusEquiv_physicalArgument c l hn hm]

set_option maxHeartbeats 2600000 in
theorem full_multiplier_sum_eq_ordinary (c : ℕ+) {n m : ℤ} (hn : 0 < n) (hm : 0 < m)
    {d : ℝ} (hd : 0 < d) (φ : ℝ → ℂ) (hφ : ∀ x, 0 < x → x < d → φ x = 0)
    (S : Finset ℕ+) (hS : physicalLevelMultipliers c hn.ne' hm.ne' hd ⊆ S) :
    (∑ l ∈ S, levelKloostermanCoefficient l c n m *
      φ (4 * Real.pi * Real.sqrt ((n : ℝ) * m) / ((l : ℝ) * (c : ℝ)))) =
      ordinaryPhysicalGeometricSum (c : ℕ) hn.ne' hm.ne' hd φ := by
  classical
  rw [← ordinaryPhysicalGeometricSum_eq_multipliers c hn hm hd φ]
  symm
  apply Finset.sum_subset hS
  intro l hl hnot
  have hx : 0 < 4 * Real.pi * Real.sqrt ((n : ℝ) * m) / ((l : ℝ) * (c : ℝ)) := by
    have hnR : (0 : ℝ) < n := by exact_mod_cast hn
    have hmR : (0 : ℝ) < m := by exact_mod_cast hm
    have hlR : (0 : ℝ) < l := by exact_mod_cast l.pos
    have hcR : (0 : ℝ) < c := by exact_mod_cast c.pos
    positivity
  have hlt := lt_of_not_ge (fun hh ↦ hnot ((mem_physicalLevelMultipliers_iff c l hn hm hd).mpr hh))
  rw [hφ _ hx hlt, mul_zero]

set_option maxHeartbeats 2600000 in
def exchangeLevelMultipliers (T : Finset ℕ+) {n m : ℤ} (hn : n ≠ 0) (hm : m ≠ 0)
    {d : ℝ} (hd : 0 < d) : Finset ℕ+ := by
  classical
  exact T.biUnion (fun c ↦ physicalLevelMultipliers c hn hm hd)

set_option maxHeartbeats 2600000 in
theorem complete_level_geometric_mellin_exchange {Y L : ℝ} (g : LogTest Y)
    (hY : 0 < Y) (hL : 0 < L) (T : Finset ℕ+) {n m : ℤ}
    (hn : 0 < n) (hm : 0 < m) (a b : ℤ → ℂ) :
    (∑ l ∈ exchangeLevelMultipliers T hn.ne' hm.ne' (div_pos (Real.exp_pos (-10)) hY),
      ∑ c ∈ T, levelKloostermanCoefficient l c n m *
        (star (a m) * b n * (Tests.levelWeight (Real.log ((l : ℝ) / L)) *
          g.physical (4 * Real.pi * Real.sqrt ((n : ℝ) * m) / ((l : ℝ) * (c : ℝ)))))) =
      ∫ s : ℝ, Tests.levelFourierDensity s *
        ∑ c ∈ T, levelMellinPhase Y L c s * star (spectralTwist a (-s / 2) m) *
          spectralTwist b (s / 2) n *
            ordinaryPhysicalGeometricSum (c : ℕ) hn.ne' hm.ne'
              (div_pos (Real.exp_pos (-10)) hY) (g.mellinTwist s).physical := by
  classical
  let hd := div_pos (Real.exp_pos (-10)) hY
  let S := exchangeLevelMultipliers T hn.ne' hm.ne' hd
  rw [finite_level_mellin_exchange g hY hL S T hn hm a b]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro s
  dsimp only
  congr 1
  apply Finset.sum_congr rfl
  intro c hc
  have hS : physicalLevelMultipliers c hn.ne' hm.ne' hd ⊆ S := by
    intro l hl
    exact Finset.mem_biUnion.mpr ⟨c, hc, hl⟩
  have hφ : ∀ x, 0 < x → x < Real.exp (-10) / Y → (g.mellinTwist s).physical x = 0 := by
    intro x hx hxd
    by_contra hne
    exact (not_le_of_gt hxd) (logTest_physical_support (g.mellinTwist s) hY hne).1
  have he := full_multiplier_sum_eq_ordinary c hn hm hd (g.mellinTwist s).physical hφ S hS
  have hfactor : (∑ l ∈ S, levelKloostermanCoefficient l c n m *
        star (spectralTwist a (-s / 2) m) * spectralTwist b (s / 2) n *
        (g.mellinTwist s).physical (4 * Real.pi * Real.sqrt ((n : ℝ) * m) / ((l : ℝ) * (c : ℝ)))) =
      (star (spectralTwist a (-s / 2) m) * spectralTwist b (s / 2) n) *
        ∑ l ∈ S, levelKloostermanCoefficient l c n m *
          (g.mellinTwist s).physical (4 * Real.pi * Real.sqrt ((n : ℝ) * m) / ((l : ℝ) * (c : ℝ))) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro l hl
    ring
  rw [hfactor, he]
  ring

end

end Erdos287.ClassicalDI.IntervalMean
end

-- Adapted from Erdos287.ClassicalDI.IntervalMean.SmoothRectangle
section
namespace Erdos287.ClassicalDI.IntervalMean

noncomputable section

open MeasureTheory Set Finset SpectralProbe

set_option maxHeartbeats 2600000 in
def smoothRectangle (q : ℕ+) (Y : ℝ) (A B : ℤ) (M N : ℕ) : ℂ :=
  ∑ j ∈ range M, ∑ k ∈ range N,
    positiveKloostermanCoefficient q (A + (j : ℤ)) (B + (k : ℤ)) *
      (Tests.phi Y (4 * Real.pi * Real.sqrt (((A : ℝ) + j) * ((B : ℝ) + k)) / (q : ℝ)) : ℂ)

set_option maxHeartbeats 2600000 in
theorem conjugated_rectangle_eq (q : ℕ+) (A B : ℤ) (M N : ℕ) (t : ℝ) :
    star (positiveTwistedRectangle q A B M N (-t)) =
      ∑ j ∈ range M, ∑ k ∈ range N,
        logPhase t ((A : ℝ) + j) * logPhase t ((B : ℝ) + k) *
          (by
            letI : NeZero (q : ℕ) := ⟨q.pos.ne'⟩
            exact star (Kloosterman.sum (q : ℕ)
              ((A : ZMod (q : ℕ)) + (j : ZMod (q : ℕ)))
              ((B : ZMod (q : ℕ)) + (k : ZMod (q : ℕ))))) := by
  rw [positiveTwistedRectangle_eq_sum]
  simp only [star_sum, star_mul', star_logPhase, neg_neg]

set_option maxHeartbeats 2600000 in
theorem normalized_rectangle_eq (q : ℕ+) (A B : ℤ) (M N : ℕ) (t : ℝ) :
    (∑ j ∈ range M, ∑ k ∈ range N,
      positiveKloostermanCoefficient q (A + (j : ℤ)) (B + (k : ℤ)) *
        (logPhase t ((A : ℝ) + j) * logPhase t ((B : ℝ) + k))) =
      (((q : ℕ) : ℂ)⁻¹) * star (positiveTwistedRectangle q A B M N (-t)) := by
  letI : NeZero (q : ℕ) := ⟨q.pos.ne'⟩
  rw [conjugated_rectangle_eq, mul_sum]
  apply sum_congr rfl
  intro j hj
  rw [mul_sum]
  apply sum_congr rfl
  intro k hk
  unfold positiveKloostermanCoefficient SpectralProbe.positiveKloostermanCoefficient
  simp only [Int.cast_add, Int.cast_natCast, div_eq_mul_inv]
  ring

set_option maxHeartbeats 2600000 in
theorem normalized_rectangle_factor (q : ℕ+) (A B : ℤ) (M N : ℕ) (t : ℝ) (z : ℂ) :
    (∑ j ∈ range M, ∑ k ∈ range N,
      positiveKloostermanCoefficient q (A + (j : ℤ)) (B + (k : ℤ)) *
        (z * logPhase t ((A : ℝ) + j) * logPhase t ((B : ℝ) + k))) =
      (((q : ℕ) : ℂ)⁻¹) * z * star (positiveTwistedRectangle q A B M N (-t)) := by
  calc
    _ = z * (∑ j ∈ range M, ∑ k ∈ range N,
        positiveKloostermanCoefficient q (A + (j : ℤ)) (B + (k : ℤ)) *
          (logPhase t ((A : ℝ) + j) * logPhase t ((B : ℝ) + k))) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro j hj
      rw [mul_sum]
      apply sum_congr rfl
      intro k hk
      ring
    _ = _ := by rw [normalized_rectangle_eq]; ring

set_option maxHeartbeats 2600000 in
theorem smoothRectangle_fourier {Y : ℝ} (hY : 0 < Y) (q : ℕ+) {A B : ℤ}
    (hA : 0 < A) (hB : 0 < B) (M N : ℕ) :
    smoothRectangle q Y A B M N =
      ∫ t : ℝ, (((q : ℕ) : ℂ)⁻¹) * Tests.densityFourierDensity t * unitPhase (t * testMellinCenter Y q) *
        star (positiveTwistedRectangle q A B M N (-(t / 2))) := by
  have hA0 : (0 : ℝ) < A := by exact_mod_cast hA
  have hB0 : (0 : ℝ) < B := by exact_mod_cast hB
  have hF (j k : ℕ) : Integrable (fun t : ℝ =>
      positiveKloostermanCoefficient q (A + (j : ℤ)) (B + (k : ℤ)) *
        (Tests.densityFourierDensity t * unitPhase (t * testMellinCenter Y q) *
          logPhase (t / 2) ((A : ℝ) + j) * logPhase (t / 2) ((B : ℝ) + k))) :=
    (phi_fourier_integrable Y q ((A : ℝ) + j) ((B : ℝ) + k)).const_mul _
  calc
    _ = ∑ j ∈ range M, ∑ k ∈ range N, ∫ t : ℝ,
        positiveKloostermanCoefficient q (A + (j : ℤ)) (B + (k : ℤ)) *
          (Tests.densityFourierDensity t * unitPhase (t * testMellinCenter Y q) *
            logPhase (t / 2) ((A : ℝ) + j) * logPhase (t / 2) ((B : ℝ) + k)) := by
      unfold smoothRectangle
      apply sum_congr rfl
      intro j hj
      apply sum_congr rfl
      intro k hk
      rw [phi_fourier_separation hY (by positivity) (by positivity) q, integral_const_mul]
    _ = ∫ t : ℝ, ∑ j ∈ range M, ∑ k ∈ range N,
        positiveKloostermanCoefficient q (A + (j : ℤ)) (B + (k : ℤ)) *
          (Tests.densityFourierDensity t * unitPhase (t * testMellinCenter Y q) *
            logPhase (t / 2) ((A : ℝ) + j) * logPhase (t / 2) ((B : ℝ) + k)) := by
      rw [integral_finsetSum _ (fun j _ => integrable_finsetSum _ (fun k _ => hF j k))]
      apply sum_congr rfl
      intro j hj
      exact (integral_finsetSum _ (fun k _ => hF j k)).symm
    _ = _ := by
      apply integral_congr_ae
      apply Filter.Eventually.of_forall
      intro t
      calc
        _ = (Tests.densityFourierDensity t * unitPhase (t * testMellinCenter Y q)) *
            (∑ j ∈ range M, ∑ k ∈ range N,
              positiveKloostermanCoefficient q (A + (j : ℤ)) (B + (k : ℤ)) *
                (logPhase (t / 2) ((A : ℝ) + j) * logPhase (t / 2) ((B : ℝ) + k))) := by
          rw [mul_sum]
          apply sum_congr rfl
          intro j hj
          rw [mul_sum]
          apply sum_congr rfl
          intro k hk
          ring
        _ = _ := by rw [normalized_rectangle_eq]; ring

set_option maxHeartbeats 2600000 in
theorem smoothRectangle_fourier_integrable (Y : ℝ) (q : ℕ+) (A B : ℤ) (M N : ℕ) :
    Integrable (fun t : ℝ => (((q : ℕ) : ℂ)⁻¹) * Tests.densityFourierDensity t * unitPhase (t * testMellinCenter Y q) *
      star (positiveTwistedRectangle q A B M N (-(t / 2)))) := by
  have hF (j k : ℕ) : Integrable (fun t : ℝ =>
      positiveKloostermanCoefficient q (A + (j : ℤ)) (B + (k : ℤ)) *
        (Tests.densityFourierDensity t * unitPhase (t * testMellinCenter Y q) *
          logPhase (t / 2) ((A : ℝ) + j) * logPhase (t / 2) ((B : ℝ) + k))) :=
    (phi_fourier_integrable Y q ((A : ℝ) + j) ((B : ℝ) + k)).const_mul _
  apply (integrable_finsetSum (range M) (fun j _ => integrable_finsetSum (range N) (fun k _ => hF j k))).congr
  apply Filter.Eventually.of_forall
  intro t
  simpa only [mul_assoc] using normalized_rectangle_factor q A B M N (t / 2)
    (Tests.densityFourierDensity t * unitPhase (t * testMellinCenter Y q))

end

end Erdos287.ClassicalDI.IntervalMean
end

-- Adapted from Erdos287.ClassicalDI.IntervalMean.Columns
section
namespace Erdos287.ClassicalDI.IntervalMean

noncomputable section

open MeasureTheory Set MaassPoincare KuznetsovRadial SpectralResolution SpectralProbe

set_option maxHeartbeats 2600000 in
def growthColumn {N : ℕ} (hN : 0 < N) (Y : ℝ) (hY : 0 < Y) (n : ℤ) :
    Lp ℂ 2 (quotientArea N) :=
  cfcHom (bandLaplacian_isSelfAdjoint hN (1 / 4))
    (exceptionalHalfGrowthProfile (bandLaplacian hN (1 / 4)) Y hY)
    (surfaceSpectralProjection hN exceptionalBand measurableSet_exceptionalBand
      (bandCoefficientAt hN (1 / 4) n))

set_option maxHeartbeats 2600000 in
theorem growthVector_eq_sum {N : ℕ} (hN : 0 < N) (Y : ℝ) (hY : 0 < Y)
    (I : Finset ℤ) (a : ℤ → ℂ) (hn0 : ∀ n ∈ I, n ≠ 0) :
    growthVector hN Y hY I a hn0 = ∑ n ∈ I, star (a n) • growthColumn hN Y hY n := by
  unfold growthVector coefficientVector subbandCoefficientVector
  rw [bandCoefficientVector_eq_sum]
  simp only [map_sum, map_smul, growthColumn, starRingEnd_apply]

set_option maxHeartbeats 2600000 in
abbrev WindowSpace (L : ℝ) :=
  PiLp 2 (fun N : levelWindow L => Lp ℂ 2 (quotientArea N.val))

set_option maxHeartbeats 2600000 in
def windowColumn (L Y : ℝ) (hY : 0 < Y) (n : ℤ) : WindowSpace L :=
  WithLp.toLp 2 (fun N => growthColumn (levelWindow_pos N.property) Y hY n)

set_option maxHeartbeats 2600000 in
def windowSum (L Y : ℝ) (hY : 0 < Y) (I : Finset ℤ) (a : ℤ → ℂ) : WindowSpace L :=
  ∑ n ∈ I, star (a n) • windowColumn L Y hY n

set_option maxHeartbeats 2600000 in
theorem windowSum_apply (L Y : ℝ) (hY : 0 < Y) (I : Finset ℤ) (a : ℤ → ℂ)
    (N : levelWindow L) :
    windowSum L Y hY I a N =
      ∑ n ∈ I, star (a n) • growthColumn (levelWindow_pos N.property) Y hY n := by
  classical
  unfold windowSum
  change (PiLp.projₗ 2 (𝕜 := ℂ)
    (fun N : levelWindow L => Lp ℂ 2 (quotientArea N.val)) N)
    (∑ n ∈ I, star (a n) • windowColumn L Y hY n) = _
  rw [map_sum]
  simp only [map_smul, PiLp.projₗ_apply, windowColumn, PiLp.toLp_apply]

set_option maxHeartbeats 2600000 in
theorem windowSum_norm_sq (L Y : ℝ) (hY : 0 < Y) (I : Finset ℤ)
    (a : ℤ → ℂ) (hn0 : ∀ n ∈ I, n ≠ 0) :
    ‖windowSum L Y hY I a‖ ^ 2 = mean L Y I a hn0 := by
  rw [PiLp.norm_sq_eq_of_L2]
  unfold mean
  apply Finset.sum_congr rfl
  intro N hN
  rw [windowSum_apply, ← growthVector_eq_sum, growthVector_norm_sq]

set_option maxHeartbeats 2600000 in
theorem windowSum_one (L Y : ℝ) (hY : 0 < Y) (I : Finset ℤ) :
    windowSum L Y hY I (fun _ => 1) = ∑ n ∈ I, windowColumn L Y hY n := by
  simp only [windowSum, star_one, one_smul]

end

end Erdos287.ClassicalDI.IntervalMean
end

-- Adapted from Erdos287.ClassicalDI.IntervalMean.SourceLevelExchange
section
namespace Erdos287.ClassicalDI.IntervalMean

noncomputable section

open MeasureTheory Set MaassPoincare KuznetsovRadial BesselTransform

open SpectralProbe Tests

open scoped Topology

set_option maxHeartbeats 1200000 in
def sourceExchangeLevels (L P Y : ℝ) : Finset ℕ+ := by
  classical
  exact (positiveLevelRange ⌊100000 * (P * Y / L)⌋₊).filter (fun c ↦ P * Y / L < (c : ℝ))

set_option maxHeartbeats 1200000 in
theorem mem_sourceExchangeLevels (L P Y : ℝ) (c : ℕ+) :
    c ∈ sourceExchangeLevels L P Y ↔ P * Y / L < (c : ℝ) ∧ (c : ℝ) ≤ 100000 * (P * Y / L) := by
  classical
  simp only [sourceExchangeLevels, Finset.mem_filter, mem_positiveLevelRange_floor]
  exact and_comm

set_option maxHeartbeats 1200000 in
theorem physicalLevelMultipliers_symm (c l : ℕ+) {n m : ℤ} (hn : 0 < n) (hm : 0 < m)
    {d : ℝ} (hd : 0 < d) :
    l ∈ physicalLevelMultipliers c hn.ne' hm.ne' hd ↔
      c ∈ physicalLevelMultipliers l hn.ne' hm.ne' hd := by
  rw [mem_physicalLevelMultipliers_iff c l hn hm hd, mem_physicalLevelMultipliers_iff l c hn hm hd]
  rw [mul_comm (l : ℝ) (c : ℝ)]

set_option maxHeartbeats 1200000 in
theorem source_level_geometric_exchange {Y L P : ℝ} (hY : 1 ≤ Y) (hL : 0 < L) (hP : 0 < P)
    {n m : ℤ} (hn : 0 < n) (hm : 0 < m)
    (hnP : P ≤ (n : ℝ)) (hnP' : (n : ℝ) ≤ 2 * P)
    (hmP : P ≤ (m : ℝ)) (hmP' : (m : ℝ) ≤ 2 * P) (a b : ℤ → ℂ) :
    (∑ l ∈ positiveLevelRange ⌊9 * L⌋₊, star (a m) * b n *
      (Tests.levelWeight (Real.log ((l : ℝ) / L)) *
        ordinaryPhysicalGeometricSum (l : ℕ) hn.ne' hm.ne'
          (div_pos (Real.exp_pos (-10)) (lt_of_lt_of_le zero_lt_one hY)) (Tests.logTest Y hY).physical)) =
      ∫ s : ℝ, Tests.levelFourierDensity s *
        ∑ c ∈ sourceExchangeLevels L P Y, levelMellinPhase Y L c s *
          star (spectralTwist a (-s / 2) m) * spectralTwist b (s / 2) n *
            ordinaryPhysicalGeometricSum (c : ℕ) hn.ne' hm.ne'
              (div_pos (Real.exp_pos (-10)) (lt_of_lt_of_le zero_lt_one hY))
              ((Tests.logTest Y hY).mellinTwist s).physical := by
  classical
  let hY0 := lt_of_lt_of_le zero_lt_one hY
  let hd := div_pos (Real.exp_pos (-10)) hY0
  let g := Tests.logTest Y hY
  let R := positiveLevelRange ⌊9 * L⌋₊
  let T := sourceExchangeLevels L P Y
  let S := exchangeLevelMultipliers T hn.ne' hm.ne' hd
  let x : ℕ+ → ℕ+ → ℝ := fun l c ↦
    4 * Real.pi * Real.sqrt ((n : ℝ) * m) / ((l : ℝ) * (c : ℝ))
  let F : ℕ+ → ℕ+ → ℂ := fun l c ↦ levelKloostermanCoefficient l c n m *
    (star (a m) * b n * (Tests.levelWeight (Real.log ((l : ℝ) / L)) * g.physical (x l c)))
  have hp (l : ℕ+) : (0 : ℝ) < l := by exact_mod_cast l.pos
  have hnonzero (l c : ℕ+) (hf : F l c ≠ 0) :
      Tests.levelWeight (Real.log ((l : ℝ) / L)) ≠ 0 ∧ g.physical (x l c) ≠ 0 := by
    constructor <;> intro hh <;> exact hf (by simp only [F, hh, zero_mul, mul_zero])
  have hR (l c : ℕ+) (hf : F l c ≠ 0) : l ∈ R := by
    apply (mem_positiveLevelRange_floor (9 * L) l).mpr
    exact (Tests.levelWeight_level_support hL (hp l) (hnonzero l c hf).1).2
  have hT (l c : ℕ+) (hf : F l c ≠ 0) : c ∈ T := by
    have hh := hnonzero l c hf
    have hφ : Tests.phi Y (x l c) ≠ 0 := by
      intro he
      apply hh.2
      simp only [g, Tests.logTest_physical, he, Complex.ofReal_zero]
    apply (mem_sourceExchangeLevels L P Y c).mpr
    exact Tests.source_geometric_modulus_window hL (hp l) (hp c) hP hY hnP hnP' hmP hmP' hh.1 hφ
  have hphys (l c : ℕ+) (hf : F l c ≠ 0) : l ∈ physicalLevelMultipliers c hn.ne' hm.ne' hd := by
    apply (mem_physicalLevelMultipliers_iff c l hn hm hd).mpr
    exact (logTest_physical_support g hY0 (hnonzero l c hf).2).1
  have hS (c : ℕ+) (hc : c ∈ T) (l : ℕ+) (hf : F l c ≠ 0) : l ∈ S :=
    Finset.mem_biUnion.mpr ⟨c, hc, hphys l c hf⟩
  have hrow (l : ℕ+) : star (a m) * b n *
      (Tests.levelWeight (Real.log ((l : ℝ) / L)) *
        ordinaryPhysicalGeometricSum (l : ℕ) hn.ne' hm.ne' hd g.physical) =
      ∑ c ∈ physicalLevelMultipliers l hn.ne' hm.ne' hd, F l c := by
    rw [← ordinaryPhysicalGeometricSum_eq_multipliers l hn hm hd g.physical,
      Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro c hc
    rw [SpectralProbe.levelKloostermanCoefficient_comm c l n m]
    dsimp only [F, x]
    rw [mul_comm (c : ℝ) (l : ℝ)]
    ring
  calc
    _ = ∑ l ∈ R, ∑ c ∈ physicalLevelMultipliers l hn.ne' hm.ne' hd, F l c :=
      Finset.sum_congr rfl (fun l hl ↦ hrow l)
    _ = ∑ l ∈ R, ∑ c ∈ T, F l c := by
      apply Finset.sum_congr rfl
      intro l hl
      apply sum_eq_sum_of_nonzero_support
      · intro c hc hf
        exact hT l c hf
      · intro c hc hf
        exact (physicalLevelMultipliers_symm c l hn hm hd).mp (hphys l c hf)
    _ = ∑ c ∈ T, ∑ l ∈ R, F l c := Finset.sum_comm
    _ = ∑ c ∈ T, ∑ l ∈ S, F l c := by
      apply Finset.sum_congr rfl
      intro c hc
      apply sum_eq_sum_of_nonzero_support
      · intro l hl hf
        exact hS c hc l hf
      · intro l hl hf
        exact hR l c hf
    _ = ∑ l ∈ S, ∑ c ∈ T, F l c := Finset.sum_comm
    _ = _ := complete_level_geometric_mellin_exchange g hY0 hL T hn hm a b

end

end Erdos287.ClassicalDI.IntervalMean
end

-- Adapted from Erdos287.ClassicalDI.IntervalMean.SmoothMean
section
namespace Erdos287.ClassicalDI.IntervalMean

noncomputable section

open MeasureTheory Set Finset SpectralProbe

set_option maxHeartbeats 2600000 in
def rectangleFrequency (q : ℕ+) (Y : ℝ) (A B : ℤ) (M N : ℕ) (t : ℝ) : ℂ :=
  (((q : ℕ) : ℂ)⁻¹) * Tests.densityFourierDensity t * unitPhase (t * testMellinCenter Y q) *
    star (positiveTwistedRectangle q A B M N (-(t / 2)))

set_option maxHeartbeats 2600000 in
theorem rectangleFrequency_norm (q : ℕ+) (Y : ℝ) (A B : ℤ) (M N : ℕ) (t : ℝ) :
    ‖rectangleFrequency q Y A B M N t‖ = ((q : ℕ) : ℝ)⁻¹ * ‖Tests.densityFourierDensity t‖ *
      ‖positiveTwistedRectangle q A B M N (-(t / 2))‖ := by
  simp only [rectangleFrequency, norm_mul, norm_inv, Complex.norm_natCast, unitPhase_norm, norm_star, mul_one]

set_option maxHeartbeats 2600000 in
theorem smooth_mean_integrand_integrable (Y : ℝ) (q : ℕ+) (A B : ℤ) (M N : ℕ) :
    Integrable (fun t : ℝ => ‖Tests.densityFourierDensity t‖ *
      ((((q : ℕ).divisors.card : ℝ) / ((q : ℕ) : ℝ)) *
        ‖positiveTwistedRectangle q A B M N (-(t / 2))‖)) := by
  have h := (smoothRectangle_fourier_integrable Y q A B M N).norm.const_mul
    (((q : ℕ).divisors.card : ℝ))
  apply h.congr
  apply Filter.Eventually.of_forall
  intro t
  have he := rectangleFrequency_norm q Y A B M N t
  change (((q : ℕ).divisors.card : ℝ)) * ‖rectangleFrequency q Y A B M N t‖ = _
  rw [he]
  simp only [div_eq_mul_inv]
  ring

set_option maxHeartbeats 2600000 in
theorem smooth_rectangle_norm_integral {Y : ℝ} (hY : 0 < Y) (q : ℕ+) {A B : ℤ}
    (hA : 0 < A) (hB : 0 < B) (M N : ℕ) :
    (((q : ℕ).divisors.card : ℝ)) * ‖smoothRectangle q Y A B M N‖ ≤
      ∫ t : ℝ, ‖Tests.densityFourierDensity t‖ *
        ((((q : ℕ).divisors.card : ℝ) / ((q : ℕ) : ℝ)) *
          ‖positiveTwistedRectangle q A B M N (-(t / 2))‖) := by
  rw [smoothRectangle_fourier hY q hA hB M N]
  calc
    _ ≤ (((q : ℕ).divisors.card : ℝ)) *
        (∫ t : ℝ, ‖rectangleFrequency q Y A B M N t‖) :=
      mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (Nat.cast_nonneg _)
    _ = ∫ t : ℝ, (((q : ℕ).divisors.card : ℝ)) * ‖rectangleFrequency q Y A B M N t‖ :=
      (integral_const_mul _ _).symm
    _ = _ := by
      apply integral_congr_ae
      apply Filter.Eventually.of_forall
      intro t
      change (((q : ℕ).divisors.card : ℝ)) * ‖rectangleFrequency q Y A B M N t‖ =
        ‖Tests.densityFourierDensity t‖ *
          ((((q : ℕ).divisors.card : ℝ) / ((q : ℕ) : ℝ)) *
            ‖positiveTwistedRectangle q A B M N (-(t / 2))‖)
      rw [rectangleFrequency_norm]
      simp only [div_eq_mul_inv]
      ring

set_option maxHeartbeats 2600000 in
theorem complete_smooth_rectangle_mean {Y : ℝ} (hY : 0 < Y) {K : ℕ} (hK : 0 < K)
    {A B : ℤ} (hA : 0 < A) (hB : 0 < B) (M N : ℕ)
    (hM : (A : ℝ) + ((M - 1 : ℕ) : ℝ) ≤ 2 * (A : ℝ))
    (hN : (B : ℝ) + ((N - 1 : ℕ) : ℝ) ≤ 2 * (B : ℝ)) :
    (∑ q ∈ positiveLevelRange K, (((q : ℕ).divisors.card : ℝ)) *
      ‖smoothRectangle q Y A B M N‖) ≤ (10 : ℝ) ^ (15 : ℕ) * rectangleBudget K M N := by
  have hI := integrable_finsetSum (positiveLevelRange K)
    (fun q _ => smooth_mean_integrand_integrable Y q A B M N)
  have hBudget := rectangleBudget_nonneg hK M N
  have hR : Integrable (fun t : ℝ => ‖Tests.densityFourierDensity t‖ * (1 + |t|) ^ 2 * rectangleBudget K M N) := by
    apply (Tests.densityFourierDensity_second_integrable.mul_const (rectangleBudget K M N)).congr
    apply Filter.Eventually.of_forall
    intro t
    ring
  calc
    _ ≤ ∑ q ∈ positiveLevelRange K, ∫ t : ℝ, ‖Tests.densityFourierDensity t‖ *
        ((((q : ℕ).divisors.card : ℝ) / ((q : ℕ) : ℝ)) *
          ‖positiveTwistedRectangle q A B M N (-(t / 2))‖) :=
      sum_le_sum (fun q _ => smooth_rectangle_norm_integral hY q hA hB M N)
    _ = ∫ t : ℝ, ∑ q ∈ positiveLevelRange K, ‖Tests.densityFourierDensity t‖ *
        ((((q : ℕ).divisors.card : ℝ) / ((q : ℕ) : ℝ)) *
          ‖positiveTwistedRectangle q A B M N (-(t / 2))‖) :=
      (integral_finsetSum _ (fun q _ => smooth_mean_integrand_integrable Y q A B M N)).symm
    _ ≤ ∫ t : ℝ, ‖Tests.densityFourierDensity t‖ * (1 + |t|) ^ 2 * rectangleBudget K M N := by
      apply integral_mono hI hR
      intro t
      change (∑ q ∈ positiveLevelRange K, ‖Tests.densityFourierDensity t‖ *
        ((((q : ℕ).divisors.card : ℝ) / ((q : ℕ) : ℝ)) *
          ‖positiveTwistedRectangle q A B M N (-(t / 2))‖)) ≤ _
      rw [← mul_sum]
      have h := mul_le_mul_of_nonneg_left
        (complete_rectangle_frequency_bound hK hA hB M N t hM hN) (norm_nonneg (Tests.densityFourierDensity t))
      convert h using 1 <;> ring
    _ = rectangleBudget K M N * ∫ t : ℝ, (1 + |t|) ^ 2 * ‖Tests.densityFourierDensity t‖ := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      apply Filter.Eventually.of_forall
      intro t
      ring
    _ ≤ rectangleBudget K M N * (10 : ℝ) ^ (15 : ℕ) :=
      mul_le_mul_of_nonneg_left Tests.densityFourierDensity_second_moment_le hBudget
    _ = _ := by ring

end

end Erdos287.ClassicalDI.IntervalMean
end

-- Adapted from Erdos287.ClassicalDI.IntervalMean.Envelope
section
namespace Erdos287.ClassicalDI.IntervalMean

noncomputable section

open Finset

open scoped Classical

set_option maxHeartbeats 2600000 in
theorem isInterval_empty : IsInterval (∅ : Finset ℤ) := ⟨1, 0, by decide⟩

set_option maxHeartbeats 2600000 in
def subintervals (I : Finset ℤ) : Finset (Finset ℤ) :=
  I.powerset.filter IsInterval

set_option maxHeartbeats 2600000 in
theorem mem_subintervals {I J : Finset ℤ} : J ∈ subintervals I ↔ J ⊆ I ∧ IsInterval J := by
  classical
  simp only [subintervals, mem_filter, mem_powerset]

set_option maxHeartbeats 2600000 in
theorem subintervals_nonempty (I : Finset ℤ) : (subintervals I).Nonempty := by
  exact ⟨∅, mem_subintervals.mpr ⟨empty_subset _, isInterval_empty⟩⟩

set_option maxHeartbeats 2600000 in
def envelope (L Y : ℝ) (hY : 0 < Y) (I : Finset ℤ) : ℝ :=
  (subintervals I).sup' (subintervals_nonempty I)
    (fun J => ‖windowSum L Y hY J (fun _ => 1)‖ ^ 2)

set_option maxHeartbeats 2600000 in
theorem le_envelope (L Y : ℝ) (hY : 0 < Y) {I J : Finset ℤ}
    (hJI : J ⊆ I) (hJ : IsInterval J) :
    ‖windowSum L Y hY J (fun _ => 1)‖ ^ 2 ≤ envelope L Y hY I := by
  exact le_sup' (f := fun J => ‖windowSum L Y hY J (fun _ => 1)‖ ^ 2)
    (mem_subintervals.mpr ⟨hJI, hJ⟩)

set_option maxHeartbeats 2600000 in
theorem envelope_nonneg (L Y : ℝ) (hY : 0 < Y) (I : Finset ℤ) :
    0 ≤ envelope L Y hY I := by
  exact (sq_nonneg _).trans (le_envelope L Y hY (empty_subset I) isInterval_empty)

set_option maxHeartbeats 2600000 in
theorem norm_windowSum_le_sqrt_envelope (L Y : ℝ) (hY : 0 < Y) {I J : Finset ℤ}
    (hJI : J ⊆ I) (hJ : IsInterval J) :
    ‖windowSum L Y hY J (fun _ => 1)‖ ≤ Real.sqrt (envelope L Y hY I) := by
  apply (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
  rw [Real.sq_sqrt (envelope_nonneg L Y hY I)]
  exact le_envelope L Y hY hJI hJ

set_option maxHeartbeats 2600000 in
def frequencyWindow (P : ℝ) : Finset ℤ := Icc ⌈P⌉ ⌊2 * P⌋

set_option maxHeartbeats 2600000 in
theorem inWindow_subset {I : Finset ℤ} {P : ℝ} (hI : InWindow I P) :
    I ⊆ frequencyWindow P := by
  intro n hn
  exact mem_Icc.mpr ⟨Int.ceil_le.mpr (hI n hn).1, Int.le_floor.mpr (hI n hn).2⟩

set_option maxHeartbeats 2600000 in
theorem frequencyWindow_inWindow (P : ℝ) : InWindow (frequencyWindow P) P := by
  intro n hn
  obtain ⟨hl, hu⟩ := mem_Icc.mp hn
  exact ⟨(Int.le_ceil P).trans (by exact_mod_cast hl),
    (by exact_mod_cast hu : (n : ℝ) ≤ (⌊2 * P⌋ : ℤ)).trans (Int.floor_le _)⟩

set_option maxHeartbeats 2600000 in
def intervalSup (L Y P : ℝ) (hY : 0 < Y) : ℝ := envelope L Y hY (frequencyWindow P)

set_option maxHeartbeats 2600000 in
theorem intervalSup_nonneg (L Y P : ℝ) (hY : 0 < Y) : 0 ≤ intervalSup L Y P hY :=
  envelope_nonneg L Y hY _

set_option maxHeartbeats 2600000 in
theorem intervalMean_le_sup (L Y : ℝ) (hY : 0 < Y) {I : Finset ℤ} {P : ℝ}
    (hI : IsInterval I) (hIP : InWindow I P) (hn0 : ∀ n ∈ I, n ≠ 0) :
    mean L Y I (fun _ => 1) hn0 ≤ intervalSup L Y P hY := by
  rw [← windowSum_norm_sq L Y hY I _ hn0]
  exact le_envelope L Y hY (inWindow_subset hIP) hI

set_option maxHeartbeats 2600000 in
theorem intervalSup_le (L Y : ℝ) (hY : 0 < Y) {P B : ℝ} (hP : 0 < P)
    (h : ∀ I : Finset ℤ, IsInterval I → (hIP : InWindow I P) →
      mean L Y I (fun _ => 1) (nonzero_of_inWindow hP hIP) ≤ B) :
    intervalSup L Y P hY ≤ B := by
  apply sup'_le (subintervals_nonempty (frequencyWindow P))
    (fun I => ‖windowSum L Y hY I (fun _ => 1)‖ ^ 2)
  intro I hI
  have hmem := mem_subintervals.mp hI
  have hIP : InWindow I P := fun n hn => frequencyWindow_inWindow P n (hmem.1 hn)
  rw [windowSum_norm_sq L Y hY I _ (nonzero_of_inWindow hP hIP)]
  exact h I hmem.2 hIP

end

end Erdos287.ClassicalDI.IntervalMean
end

-- Adapted from Erdos287.ClassicalDI.IntervalMean.Geometry
section
namespace Erdos287.ClassicalDI.IntervalMean

noncomputable section

open MeasureTheory Set Filter MaassPoincare KuznetsovRadial BesselTransform

open SpectralProbe Tests

open scoped Topology ComplexConjugate

set_option maxHeartbeats 1800000 in
def physicalBilinear {Y : ℝ} (g : LogTest Y) (hY : 0 < Y) (N : ℕ+) (I : Finset ℤ)
    (a b : ℤ → ℂ) (hn0 : ∀ n ∈ I, n ≠ 0) : ℂ :=
  ∑ n : I, ∑ m : I, star (a m) * b n * ordinaryPhysicalGeometricSum (N : ℕ)
    (hn0 n n.property) (hn0 m m.property) (div_pos (Real.exp_pos (-10)) hY) g.physical

set_option maxHeartbeats 1800000 in
def sourceGeometry {Y : ℝ} (hY : 1 ≤ Y) (L : ℝ) (I : Finset ℤ)
    (a : ℤ → ℂ) (hn0 : ∀ n ∈ I, n ≠ 0) : ℂ :=
  ∑ l ∈ positiveLevelRange ⌊9 * L⌋₊, Tests.levelWeight (Real.log ((l : ℝ) / L)) *
    physicalBilinear (Tests.logTest Y hY) (zero_lt_one.trans_le hY) l I a a hn0

set_option maxHeartbeats 1800000 in
def geometryExchangeIntegrand {Y : ℝ} (hY : 1 ≤ Y) (L P : ℝ) (I : Finset ℤ)
    (a : ℤ → ℂ) (hn0 : ∀ n ∈ I, n ≠ 0) (s : ℝ) : ℂ :=
  Tests.levelFourierDensity s * ∑ c ∈ sourceExchangeLevels L P Y, levelMellinPhase Y L c s *
    physicalBilinear ((Tests.logTest Y hY).mellinTwist s) (zero_lt_one.trans_le hY) c I
      (spectralTwist a (-s / 2)) (spectralTwist a (s / 2)) hn0

set_option maxHeartbeats 1800000 in
lemma physical_geometric_mellin_term_integrable {Y L : ℝ} (g : LogTest Y) (hY : 0 < Y)
    (hL : 0 < L) (c : ℕ+) {n m : ℤ} (hn : 0 < n) (hm : 0 < m) (a b : ℤ → ℂ) :
    Integrable (fun s : ℝ => Tests.levelFourierDensity s * levelMellinPhase Y L c s *
      star (spectralTwist a (-s / 2) m) * spectralTwist b (s / 2) n *
        ordinaryPhysicalGeometricSum (c : ℕ) hn.ne' hm.ne' (div_pos (Real.exp_pos (-10)) hY)
          (g.mellinTwist s).physical) := by
  classical
  let hd := div_pos (Real.exp_pos (-10)) hY
  let S := physicalLevelMultipliers c hn.ne' hm.ne' hd
  have hp (k : ℕ+) : (0 : ℝ) < k := by exact_mod_cast k.pos
  have hi (l : ℕ+) : Integrable (fun s : ℝ => levelKloostermanCoefficient l c n m *
      (Tests.levelFourierDensity s * levelMellinPhase Y L c s *
        star (spectralTwist a (-s / 2) m) * spectralTwist b (s / 2) n *
          (g.mellinTwist s).physical (4 * Real.pi * Real.sqrt ((n : ℝ) * m) / ((l : ℝ) * (c : ℝ))))) :=
    (geometric_level_mellin_integrable g hY hL (hp l) (hp c) hn hm a b).const_mul _
  apply (integrable_finsetSum S (fun l hl => hi l)).congr
  apply Eventually.of_forall
  intro s
  dsimp only
  rw [← ordinaryPhysicalGeometricSum_eq_multipliers c hn hm hd (g.mellinTwist s).physical]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro l hl
  ring

set_option maxHeartbeats 1800000 in
theorem geometryExchangeIntegrand_integrable {L P Y : ℝ} (hL : 0 < L) (hY : 1 ≤ Y)
    (I : Finset ℤ) (a : ℤ → ℂ) (hn : ∀ n ∈ I, 0 < n) :
    Integrable (geometryExchangeIntegrand hY L P I a (fun n hnI => (hn n hnI).ne')) := by
  classical
  have hi (c : ℕ+) (n m : I) := physical_geometric_mellin_term_integrable
    (Tests.logTest Y hY) (zero_lt_one.trans_le hY) hL c (hn n n.property) (hn m m.property) a a
  apply (integrable_finsetSum (sourceExchangeLevels L P Y) (fun c hc =>
    integrable_finsetSum Finset.univ (fun n hnI => integrable_finsetSum Finset.univ (fun m hmI => hi c n m)))).congr
  apply Eventually.of_forall
  intro s
  simp only [geometryExchangeIntegrand, physicalBilinear, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro c hc
  apply Finset.sum_congr rfl
  intro n hnI
  apply Finset.sum_congr rfl
  intro m hmI
  ring

set_option maxHeartbeats 1800000 in
theorem sourceGeometry_eq_mellin {L P Y : ℝ} (hL : 0 < L) (hP : 0 < P) (hY : 1 ≤ Y)
    (I : Finset ℤ) (a : ℤ → ℂ) (hn : ∀ n ∈ I, 0 < n)
    (hnPlo : ∀ n ∈ I, P ≤ (n : ℝ)) (hnPhi : ∀ n ∈ I, (n : ℝ) ≤ 2 * P) :
    sourceGeometry hY L I a (fun n hnI => (hn n hnI).ne') =
      ∫ s : ℝ, geometryExchangeIntegrand hY L P I a (fun n hnI => (hn n hnI).ne') s := by
  classical
  let hn0 : ∀ n ∈ I, n ≠ 0 := fun n hnI => (hn n hnI).ne'
  have hi (n m : I) : Integrable (fun s : ℝ => Tests.levelFourierDensity s *
      ∑ c ∈ sourceExchangeLevels L P Y, levelMellinPhase Y L c s *
        star (spectralTwist a (-s / 2) m) * spectralTwist a (s / 2) n *
          ordinaryPhysicalGeometricSum (c : ℕ) (hn0 n n.property) (hn0 m m.property)
            (div_pos (Real.exp_pos (-10)) (zero_lt_one.trans_le hY)) ((Tests.logTest Y hY).mellinTwist s).physical) := by
    apply (integrable_finsetSum (sourceExchangeLevels L P Y) (fun c hc =>
      physical_geometric_mellin_term_integrable (Tests.logTest Y hY) (zero_lt_one.trans_le hY) hL c
        (hn n n.property) (hn m m.property) a a)).congr
    apply Eventually.of_forall
    intro s
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro c hc
    ring
  have he (n m : I) := source_level_geometric_exchange hY hL hP (hn n n.property) (hn m m.property)
    (hnPlo n n.property) (hnPhi n n.property) (hnPlo m m.property) (hnPhi m m.property) a a
  calc
    _ = ∑ n : I, ∑ m : I, ∑ l ∈ positiveLevelRange ⌊9 * L⌋₊,
        star (a m) * a n * (Tests.levelWeight (Real.log ((l : ℝ) / L)) *
          ordinaryPhysicalGeometricSum (l : ℕ) (hn0 n n.property) (hn0 m m.property)
            (div_pos (Real.exp_pos (-10)) (zero_lt_one.trans_le hY)) (Tests.logTest Y hY).physical) := by
      unfold sourceGeometry physicalBilinear
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro n hnI
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro m hmI
      apply Finset.sum_congr rfl
      intro l hl
      ring
    _ = ∑ n : I, ∑ m : I, ∫ s : ℝ, Tests.levelFourierDensity s *
        ∑ c ∈ sourceExchangeLevels L P Y, levelMellinPhase Y L c s *
          star (spectralTwist a (-s / 2) m) * spectralTwist a (s / 2) n *
            ordinaryPhysicalGeometricSum (c : ℕ) (hn0 n n.property) (hn0 m m.property)
              (div_pos (Real.exp_pos (-10)) (zero_lt_one.trans_le hY)) ((Tests.logTest Y hY).mellinTwist s).physical := by
      exact Finset.sum_congr rfl (fun n _ => Finset.sum_congr rfl (fun m _ => he n m))
    _ = ∫ s : ℝ, ∑ n : I, ∑ m : I, Tests.levelFourierDensity s *
        ∑ c ∈ sourceExchangeLevels L P Y, levelMellinPhase Y L c s *
          star (spectralTwist a (-s / 2) m) * spectralTwist a (s / 2) n *
            ordinaryPhysicalGeometricSum (c : ℕ) (hn0 n n.property) (hn0 m m.property)
              (div_pos (Real.exp_pos (-10)) (zero_lt_one.trans_le hY)) ((Tests.logTest Y hY).mellinTwist s).physical := by
      rw [integral_finsetSum _ (fun n _ => integrable_finsetSum _ (fun m _ => hi n m))]
      apply Finset.sum_congr rfl
      intro n hnI
      exact (integral_finsetSum _ (fun m _ => hi n m)).symm
    _ = _ := by
      apply integral_congr_ae
      apply Eventually.of_forall
      intro s
      unfold geometryExchangeIntegrand physicalBilinear
      simp only [Finset.mul_sum]
      conv_lhs =>
        arg 2
        ext n
        rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro c hc
      apply Finset.sum_congr rfl
      intro n hnI
      apply Finset.sum_congr rfl
      intro m hmI
      ring

end

end Erdos287.ClassicalDI.IntervalMean
end

-- Adapted from Erdos287.ClassicalDI.IntervalMean.LevelBudget
section
namespace Erdos287.ClassicalDI.IntervalMean

noncomputable section

open Set SpectralProbe Tests

set_option maxHeartbeats 2600000 in
lemma levelWeight_norm_le_one (x : ℝ) : ‖Tests.levelWeight x‖ ≤ 1 := by
  rw [Tests.levelWeight, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Tests.levelWeightReal_bounds x).1]
  exact (Tests.levelWeightReal_bounds x).2

set_option maxHeartbeats 2600000 in
theorem source_level_factor_sum_le {L P : ℝ} (hL : 0 < L) (hP : 0 ≤ P) :
    (∑ l ∈ positiveLevelRange ⌊9 * L⌋₊,
      ‖Tests.levelWeight (Real.log ((l : ℝ) / L))‖ * (1 + P / (l : ℝ))) ≤ 27 * (L + P) := by
  classical
  have hpoint (l : ℕ+) :
      ‖Tests.levelWeight (Real.log ((l : ℝ) / L))‖ * (1 + P / (l : ℝ)) ≤ 1 + 3 * P / L := by
    have hl : (0 : ℝ) < l := by exact_mod_cast l.pos
    by_cases hw : Tests.levelWeight (Real.log ((l : ℝ) / L)) = 0
    · simp only [hw, norm_zero, zero_mul]
      positivity
    · have hs := (Tests.levelWeight_level_support hL hl hw).1
      have hd : P / (l : ℝ) ≤ 3 * P / L := by
        apply (div_le_div_iff₀ hl hL).mpr
        nlinarith [mul_nonneg hP (by linarith : 0 ≤ 3 * (l : ℝ) - L)]
      calc
        _ ≤ 1 * (1 + P / (l : ℝ)) :=
          mul_le_mul_of_nonneg_right (levelWeight_norm_le_one _) (by positivity)
        _ ≤ _ := by linarith
  have hc : ((positiveLevelRange ⌊9 * L⌋₊).card : ℝ) ≤ 9 * L := by
    rw [positiveLevelRange_card]
    exact Nat.floor_le (by positivity)
  calc
    _ ≤ ∑ _l ∈ positiveLevelRange ⌊9 * L⌋₊, (1 + 3 * P / L) := Finset.sum_le_sum (fun l _ => hpoint l)
    _ = ((positiveLevelRange ⌊9 * L⌋₊).card : ℝ) * (1 + 3 * P / L) := by simp; ring
    _ ≤ 9 * L * (1 + 3 * P / L) := mul_le_mul_of_nonneg_right hc (by positivity)
    _ = 9 * L + 27 * P := by field_simp; ring
    _ ≤ _ := by linarith

set_option maxHeartbeats 2600000 in
theorem exchange_level_factor_sum_le {L P Y : ℝ} (hL : 0 < L) (hP : 0 < P) (hY : 0 < Y) :
    (∑ c ∈ sourceExchangeLevels L P Y, (1 + P / (c : ℝ))) ≤
      100000 * (P * Y / L + P) := by
  classical
  let C := P * Y / L
  have hC : 0 < C := div_pos (mul_pos hP hY) hL
  have hc : ((sourceExchangeLevels L P Y).card : ℝ) ≤ 100000 * C := by
    have hh : (sourceExchangeLevels L P Y).card ≤ (positiveLevelRange ⌊100000 * C⌋₊).card :=
      Finset.card_le_card (Finset.filter_subset _ _)
    apply (Nat.cast_le.mpr hh).trans
    rw [positiveLevelRange_card]
    exact Nat.floor_le (by positivity)
  have hpoint (c : ℕ+) (hc : c ∈ sourceExchangeLevels L P Y) : 1 + P / (c : ℝ) ≤ 1 + P / C := by
    have hh := (mem_sourceExchangeLevels L P Y c).mp hc
    exact add_le_add_right (div_le_div_of_nonneg_left hP.le hC hh.1.le) 1
  calc
    _ ≤ ∑ _c ∈ sourceExchangeLevels L P Y, (1 + P / C) := Finset.sum_le_sum hpoint
    _ = ((sourceExchangeLevels L P Y).card : ℝ) * (1 + P / C) := by simp; ring
    _ ≤ (100000 * C) * (1 + P / C) := mul_le_mul_of_nonneg_right hc (by positivity)
    _ = 100000 * (C + P) := by field_simp

end

end Erdos287.ClassicalDI.IntervalMean
end

-- Adapted from Erdos287.ClassicalDI.IntervalMean.Twist
section
namespace Erdos287.ClassicalDI.IntervalMean

noncomputable section

open Finset SpectralProbe

open scoped Classical

set_option maxHeartbeats 2600000 in
theorem sum_Icc_eq_range {H : Type*} [AddCommMonoid H] (f : ℤ → H) (a b : ℤ) :
    (∑ n ∈ Icc a b, f n) = ∑ i ∈ range (b + 1 - a).toNat, f (a + (i : ℤ)) := by
  rw [Int.Icc_eq_finset_map, sum_map]
  rfl

set_option maxHeartbeats 2600000 in
theorem sum_prefix_eq_range {H : Type*} [AddCommMonoid H] (f : ℤ → H) (a : ℤ) (k : ℕ) :
    (∑ n ∈ Ico a (a + k), f n) = ∑ i ∈ range k, f (a + (i : ℤ)) := by
  rw [Int.Ico_eq_finset_map, sum_map]
  have he : (a + (k : ℤ) - a).toNat = k := by omega
  rw [he]
  rfl

set_option maxHeartbeats 2600000 in
theorem prefix_isInterval (a : ℤ) (k : ℕ) : IsInterval (Ico a (a + k)) := by
  refine ⟨a, a + k - 1, ?_⟩
  ext n
  simp only [mem_Ico, mem_Icc]
  omega

set_option maxHeartbeats 2600000 in
theorem star_spectralTwist_one (t : ℝ) {n : ℤ} (hn : 0 < n) :
    star (spectralTwist (fun _ => 1) t n) = logPhase (-t) (n : ℝ) := by
  have hnat : (n.natAbs : ℝ) = (n : ℝ) := by
    rw [Nat.cast_natAbs, abs_of_nonneg (by exact_mod_cast hn.le)]
  simp only [spectralTwist, one_mul, Complex.star_def, ← Complex.exp_conj,
    map_mul, Complex.conj_I, Complex.conj_ofReal, hnat, logPhase, unitPhase]
  congr 1
  push_cast
  ring

set_option maxHeartbeats 2600000 in
theorem windowSum_twist_Icc (L Y : ℝ) (hY : 0 < Y) (t : ℝ) {a b : ℤ} (ha : 0 < a) :
    windowSum L Y hY (Icc a b) (spectralTwist (fun _ => 1) t) =
      ∑ i ∈ range (b + 1 - a).toNat,
        logPhase (-t) ((a : ℝ) + i) • windowColumn L Y hY (a + (i : ℤ)) := by
  unfold windowSum
  rw [sum_Icc_eq_range]
  apply sum_congr rfl
  intro i hi
  rw [star_spectralTwist_one t (show 0 < a + (i : ℤ) by omega)]
  simp only [Int.cast_add, Int.cast_natCast]

set_option maxHeartbeats 2600000 in
theorem norm_windowSum_twist_le (L Y : ℝ) (hY : 0 < Y) {I : Finset ℤ} {P : ℝ}
    (hP : 0 < P) (hI : IsInterval I) (hIP : InWindow I P) (t : ℝ) :
    ‖windowSum L Y hY I (spectralTwist (fun _ => 1) t)‖ ≤
      (1 + |t| * Real.log 2) * Real.sqrt (envelope L Y hY I) := by
  obtain ⟨a, b, rfl⟩ := hI
  by_cases hab : a ≤ b
  · have haI : a ∈ Icc a b := mem_Icc.mpr ⟨le_rfl, hab⟩
    have hbI : b ∈ Icc a b := mem_Icc.mpr ⟨hab, le_rfl⟩
    have haR : 0 < (a : ℝ) := hP.trans_le (hIP a haI).1
    have ha : 0 < a := by exact_mod_cast haR
    let n := (b + 1 - a).toNat
    have hlenInt : a + ((n - 1 : ℕ) : ℤ) = b := by dsimp only [n]; omega
    have hlen : (a : ℝ) + ((n - 1 : ℕ) : ℝ) ≤ 2 * (a : ℝ) := by
      have hcast : (a : ℝ) + ((n - 1 : ℕ) : ℝ) = (b : ℝ) := by exact_mod_cast hlenInt
      rw [hcast]
      linarith [(hIP b hbI).2, (hIP a haI).1]
    have hpartial (k : ℕ) (hk : k ≤ n) :
        ‖∑ i ∈ range k, windowColumn L Y hY (a + (i : ℤ))‖ ≤
          Real.sqrt (envelope L Y hY (Icc a b)) := by
      have hsub : Ico a (a + k) ⊆ Icc a b := by
        intro x hx
        have hmem := mem_Ico.mp hx
        apply mem_Icc.mpr
        dsimp only [n] at hk
        omega
      rw [← sum_prefix_eq_range, ← windowSum_one]
      exact norm_windowSum_le_sqrt_envelope L Y hY hsub (prefix_isInterval a k)
    rw [windowSum_twist_Icc L Y hY t ha]
    have h := norm_sum_range_logPhase_smul_le
      (fun i => windowColumn L Y hY (a + (i : ℤ))) (-t) haR n hlen
      (Real.sqrt_nonneg _) hpartial
    simpa only [abs_neg] using h
  · have he : Icc a b = ∅ := Icc_eq_empty_of_lt (lt_of_not_ge hab)
    rw [he]
    simp only [windowSum, sum_empty, norm_zero]
    exact mul_nonneg (by positivity) (Real.sqrt_nonneg _)

set_option maxHeartbeats 2600000 in
theorem interval_twist_bound (L Y : ℝ) (hY : 0 < Y) {I : Finset ℤ} {P : ℝ}
    (hP : 0 < P) (hI : IsInterval I) (hIP : InWindow I P) (t : ℝ)
    (hn0 : ∀ n ∈ I, n ≠ 0) :
    mean L Y I (spectralTwist (fun _ => 1) t) hn0 ≤
      (1 + |t| * Real.log 2) ^ 2 * intervalSup L Y P hY := by
  rw [← windowSum_norm_sq L Y hY I _ hn0]
  have hnorm := norm_windowSum_twist_le L Y hY hP hI hIP t
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
  rw [mul_pow, Real.sq_sqrt (envelope_nonneg L Y hY I)] at hsq
  have henv : envelope L Y hY I ≤ intervalSup L Y P hY := by
    apply sup'_le (subintervals_nonempty I)
      (fun J => ‖windowSum L Y hY J (fun _ => 1)‖ ^ 2)
    intro J hJ
    have hmem := mem_subintervals.mp hJ
    exact le_envelope L Y hY (hmem.1.trans (inWindow_subset hIP)) hmem.2
  exact hsq.trans (mul_le_mul_of_nonneg_left henv (sq_nonneg _))

end

end Erdos287.ClassicalDI.IntervalMean
end

-- Adapted from Erdos287.ClassicalDI.IntervalMean.Scale
section
namespace Erdos287.ClassicalDI.IntervalMean

noncomputable section

set_option maxHeartbeats 2600000 in
theorem intervalSup_scale (L : ℝ) {P Y Z : ℝ} (hP : 0 < P) (hY : 0 < Y) (hZ : 0 < Z) :
    intervalSup L Z P hZ ≤ (max 1 (Z / Y)) ^ (1 / 2 : ℝ) * intervalSup L Y P hY := by
  apply intervalSup_le L Z hZ hP
  intro I hI hIP
  exact (mean_scale L hY hZ I (fun _ => 1) (nonzero_of_inWindow hP hIP)).trans
    (mul_le_mul_of_nonneg_left (intervalMean_le_sup L Y hY hI hIP _)
      (Real.rpow_nonneg (zero_le_one.trans (le_max_left _ _)) _))

set_option maxHeartbeats 2600000 in
theorem intervalSup_scale_of_le (L : ℝ) {P Y Z : ℝ} (hP : 0 < P) (hY : 0 < Y) (hYZ : Y ≤ Z) :
    intervalSup L Z P (hY.trans_le hYZ) ≤ (Z / Y) ^ (1 / 2 : ℝ) * intervalSup L Y P hY := by
  have h := intervalSup_scale L hP hY (hY.trans_le hYZ)
  have hratio : 1 ≤ Z / Y := (le_div_iff₀ hY).mpr (by simpa using hYZ)
  simpa only [max_eq_right hratio] using h

end

end Erdos287.ClassicalDI.IntervalMean
end

-- Adapted from Erdos287.ClassicalDI.IntervalMean.InitialGeometry
section
namespace Erdos287.ClassicalDI.IntervalMean

noncomputable section

open MeasureTheory Set Finset SpectralProbe MaassPoincare KuznetsovRadial BesselTransform

open scoped Classical

set_option maxHeartbeats 2600000 in
def physicalRectangle (q : ℕ+) (Y : ℝ) (I : Finset ℤ) : ℂ :=
  ∑ n ∈ I, ∑ m ∈ I, positiveKloostermanCoefficient q n m *
    (Tests.phi Y (4 * Real.pi * Real.sqrt ((n : ℝ) * m) / (q : ℝ)) : ℂ)

set_option maxHeartbeats 2600000 in
theorem weighted_physical_sum_eq {L P Y : ℝ} (hL : 0 < L) (hP : 0 < P) (hY : 1 ≤ Y)
    (l : ℕ+) {n m : ℤ} (hn : 0 < n) (hm : 0 < m)
    (hnP : P ≤ (n : ℝ)) (hnP' : (n : ℝ) ≤ 2 * P)
    (hmP : P ≤ (m : ℝ)) (hmP' : (m : ℝ) ≤ 2 * P) :
    Tests.levelWeight (Real.log ((l : ℝ) / L)) * ordinaryPhysicalGeometricSum (l : ℕ) hn.ne' hm.ne'
      (div_pos (Real.exp_pos (-10)) (zero_lt_one.trans_le hY)) (Tests.logTest Y hY).physical =
      ∑ c ∈ sourceExchangeLevels L P Y,
        Tests.levelWeight (Real.log ((l : ℝ) / L)) * levelKloostermanCoefficient l c n m *
          (Tests.logTest Y hY).physical (4 * Real.pi * Real.sqrt ((n : ℝ) * m) / ((l : ℝ) * (c : ℝ))) := by
  let hY0 := zero_lt_one.trans_le hY
  let hd := div_pos (Real.exp_pos (-10)) hY0
  let g := Tests.logTest Y hY
  let x := fun c : ℕ+ => 4 * Real.pi * Real.sqrt ((n : ℝ) * m) / ((l : ℝ) * (c : ℝ))
  let F := fun c : ℕ+ => Tests.levelWeight (Real.log ((l : ℝ) / L)) *
    levelKloostermanCoefficient l c n m * g.physical (x c)
  have hp (c : ℕ+) : (0 : ℝ) < c := by exact_mod_cast c.pos
  have hnonzero (c : ℕ+) (hf : F c ≠ 0) :
      Tests.levelWeight (Real.log ((l : ℝ) / L)) ≠ 0 ∧ g.physical (x c) ≠ 0 := by
    constructor <;> intro hz <;> exact hf (by simp only [F, hz, zero_mul, mul_zero])
  have hT (c : ℕ+) (hf : F c ≠ 0) : c ∈ sourceExchangeLevels L P Y := by
    have hh := hnonzero c hf
    have hφ : Tests.phi Y (x c) ≠ 0 := by
      intro hz
      exact hh.2 (by simp only [g, Tests.logTest_physical, hz, Complex.ofReal_zero])
    exact (mem_sourceExchangeLevels L P Y c).mpr
      (Tests.source_geometric_modulus_window hL (hp l) (hp c) hP hY hnP hnP' hmP hmP' hh.1 hφ)
  have hS (c : ℕ+) (hf : F c ≠ 0) : c ∈ physicalLevelMultipliers l hn.ne' hm.ne' hd := by
    apply (mem_physicalLevelMultipliers_iff l c hn hm hd).mpr
    have h := (logTest_physical_support g hY0 (hnonzero c hf).2).1
    simpa only [x, mul_comm] using h
  calc
    _ = ∑ c ∈ physicalLevelMultipliers l hn.ne' hm.ne' hd, F c := by
      rw [← ordinaryPhysicalGeometricSum_eq_multipliers l hn hm hd g.physical, mul_sum]
      apply sum_congr rfl
      intro c hc
      rw [SpectralProbe.levelKloostermanCoefficient_comm c l n m]
      dsimp only [F, x]
      rw [mul_comm (c : ℝ) (l : ℝ)]
      ring
    _ = _ := sum_eq_sum_of_nonzero_support _ _ F (fun c _ hf => hT c hf) (fun c _ hf => hS c hf)

set_option maxHeartbeats 2600000 in
theorem sourceGeometry_eq_rectangles {L P Y : ℝ} (hL : 0 < L) (hP : 0 < P) (hY : 1 ≤ Y)
    (I : Finset ℤ) (hn : ∀ n ∈ I, 0 < n) (hIP : InWindow I P) :
    sourceGeometry hY L I (fun _ => 1) (fun n hnI => (hn n hnI).ne') =
      ∑ p ∈ (positiveLevelRange ⌊9 * L⌋₊) ×ˢ (sourceExchangeLevels L P Y),
        Tests.levelWeight (Real.log ((p.1 : ℝ) / L)) * physicalRectangle (p.1 * p.2) Y I := by
  classical
  unfold sourceGeometry physicalBilinear
  simp only [star_one, one_mul]
  rw [sum_product]
  apply sum_congr rfl
  intro l hl
  simp only [mul_sum]
  have he (n m : I) := weighted_physical_sum_eq hL hP hY l (hn n n.property) (hn m m.property)
    (hIP n n.property).1 (hIP n n.property).2 (hIP m m.property).1 (hIP m m.property).2
  simp_rw [he]
  conv_lhs =>
    arg 2
    ext n
    rw [sum_comm]
  rw [sum_comm]
  apply sum_congr rfl
  intro c hc
  unfold physicalRectangle
  simp only [mul_sum]
  rw [← sum_coe_sort I]
  apply sum_congr rfl
  intro n hnI
  rw [← sum_coe_sort I]
  apply sum_congr rfl
  intro m hmI
  rw [Tests.logTest_physical]
  simp only [levelKloostermanCoefficient, SpectralProbe.levelKloostermanCoefficient,
    PNat.mul_coe, Nat.cast_mul]
  ring

set_option maxHeartbeats 2600000 in
theorem source_product_moduli_bound {L P Y : ℝ} (hL : 0 < L) (hP : 0 < P) (hY : 0 < Y)
    (p : ℕ+ × ℕ+) (hp : p ∈ (positiveLevelRange ⌊9 * L⌋₊) ×ˢ (sourceExchangeLevels L P Y)) :
    p.1 * p.2 ∈ positiveLevelRange ⌈1000000 * (P * Y)⌉₊ := by
  have hh := mem_product.mp hp
  have hl := (mem_positiveLevelRange_floor _ _).mp hh.1
  have hc := (mem_sourceExchangeLevels L P Y p.2).mp hh.2
  have hl0 : (0 : ℝ) < p.1 := by exact_mod_cast p.1.pos
  have hc0 : (0 : ℝ) < p.2 := by exact_mod_cast p.2.pos
  have hm := mul_le_mul hl hc.2 hc0.le (by positivity : 0 ≤ 9 * L)
  have he : 9 * L * (100000 * (P * Y / L)) = 900000 * (P * Y) := by field_simp <;> ring
  rw [he] at hm
  apply (mem_positiveLevelRange _ _).mpr
  have hcast : (((p.1 * p.2 : ℕ+) : ℕ) : ℝ) = (p.1 : ℝ) * (p.2 : ℝ) := by
    simp only [PNat.mul_coe, Nat.cast_mul]
  have hle : (((p.1 * p.2 : ℕ+) : ℕ) : ℝ) ≤ (⌈1000000 * (P * Y)⌉₊ : ℝ) := by
    rw [hcast]
    have hwide : 900000*(P*Y)≤1000000*(P*Y) := by nlinarith [mul_pos hP hY]
    exact hm.trans (hwide.trans (Nat.le_ceil _))
  exact_mod_cast hle

end

end Erdos287.ClassicalDI.IntervalMean
end

-- Adapted from Erdos287.ClassicalDI.IntervalMean.Exchange.Levels
section
namespace Erdos287.ClassicalDI.IntervalMean

noncomputable section

open MeasureTheory Set SpectralProbe

open scoped Classical

set_option maxHeartbeats 2600000 in
def exchangeIntervalSup (C Y P : ℝ) (hY : 0 < Y) : ℝ :=
  Finset.univ.sup' (by exact ⟨(0 : Fin 18),Finset.mem_univ _⟩)
    (fun i : Fin 18 => intervalSup ((2 : ℝ)^i.val*C) Y P hY)

set_option maxHeartbeats 2600000 in
lemma intervalSup_le_exchangeIntervalSup (C Y P : ℝ) (hY : 0 < Y) (i : Fin 18) :
    intervalSup ((2 : ℝ)^i.val*C) Y P hY ≤ exchangeIntervalSup C Y P hY :=
  Finset.le_sup' (fun i : Fin 18 => intervalSup ((2 : ℝ)^i.val*C) Y P hY) (Finset.mem_univ i)

set_option maxHeartbeats 2600000 in
lemma exchangeIntervalSup_nonneg (C Y P : ℝ) (hY : 0 < Y) :
    0 ≤ exchangeIntervalSup C Y P hY :=
  (intervalSup_nonneg C Y P hY).trans (by simpa using intervalSup_le_exchangeIntervalSup C Y P hY (0 : Fin 18))

set_option maxHeartbeats 2600000 in
def positiveWindow (L : ℝ) : Finset ℕ+ :=
  (positiveLevelRange ⌊2*L⌋₊).filter (fun c => L≤(c : ℝ) ∧ (c : ℝ)<2*L)

set_option maxHeartbeats 2600000 in
lemma mem_positiveWindow (L : ℝ) (c : ℕ+) :
    c∈positiveWindow L ↔ L≤(c : ℝ) ∧ (c : ℝ)<2*L := by
  simp only [positiveWindow,Finset.mem_filter]
  constructor
  · exact And.right
  · intro hc
    exact ⟨(mem_positiveLevelRange_floor _ _).mpr hc.2.le,hc⟩

set_option maxHeartbeats 2600000 in
lemma exchange_level_dyadic_cover {C : ℝ} (hC : 0 < C) (c : ℕ+)
    (hc : C≤(c : ℝ) ∧ (c : ℝ)≤100000*C) :
    ∃ i : Fin 18, c∈positiveWindow ((2 : ℝ)^i.val*C) := by
  have hratio : 1≤(c : ℝ)/C := (le_div_iff₀ hC).mpr (by simpa using hc.1)
  obtain ⟨i,hi,hi'⟩ := exists_nat_pow_near hratio (by norm_num : (1 : ℝ)<2)
  have hipow : (2 : ℝ)^i ≤ 100000 := hi.trans ((div_le_iff₀ hC).mpr hc.2)
  have hi18 : i<18 := by
    by_contra hh
    have hp : (2 : ℝ)^18 ≤ (2 : ℝ)^i := pow_le_pow_right₀ (by norm_num : (1 : ℝ)≤2) (by omega)
    norm_num at hp hipow ⊢
    linarith
  refine ⟨⟨i,hi18⟩,(mem_positiveWindow _ _).mpr ⟨?_,?_⟩⟩
  · exact (le_div_iff₀ hC).mp hi
  · have hh := (div_lt_iff₀ hC).mp hi'
    rw [pow_succ] at hh
    convert hh using 1 <;> ring

set_option maxHeartbeats 2600000 in
lemma sum_positiveWindow_eq_mean {Y : ℝ} (L : ℝ) (I : Finset ℤ) (a : ℤ → ℂ)
    (hn0 : ∀ n∈I,n≠0) :
    (∑ c∈positiveWindow L, surfaceMass c.pos Y I a hn0)=mean L Y I a hn0 := by
  let emb : levelWindow L ↪ ℕ+ :=
    ⟨fun N => ⟨N.val,levelWindow_pos N.property⟩,fun a b h => Subtype.ext (congrArg PNat.val h)⟩
  have he : (levelWindow L).attach.map emb=positiveWindow L := by
    ext c
    constructor
    · intro hc
      obtain ⟨N,hN,rfl⟩ := Finset.mem_map.mp hc
      exact (mem_positiveWindow _ _).mpr ⟨levelWindow_lower N.property,levelWindow_upper N.property⟩
    · intro hc
      have hh := (mem_positiveWindow _ _).mp hc
      have hnat : c.val∈levelWindow L := by
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨c.pos,(Nat.le_floor_iff (by linarith : 0≤2*L)).mpr hh.2.le⟩,hh⟩
      exact Finset.mem_map.mpr ⟨⟨c.val,hnat⟩,Finset.mem_attach _ _,rfl⟩
  rw [← he,Finset.sum_map]
  rfl

end

end Erdos287.ClassicalDI.IntervalMean

namespace Erdos287.ClassicalDI.IntervalMean

noncomputable section

open MeasureTheory Set SpectralProbe

open scoped Classical

set_option maxHeartbeats 2600000 in
lemma sum_sourceExchangeLevels_le_dyadic {L P Y : ℝ} (hL : 0 < L) (hP : 0 < P) (hY : 0 < Y)
    (F : ℕ+ → ℝ) (hF : ∀ c,0≤F c) :
    (∑ c∈sourceExchangeLevels L P Y,F c) ≤
      ∑ i : Fin 18, ∑ c∈positiveWindow ((2 : ℝ)^i.val*(P*Y/L)),F c := by
  have hC : 0 < P*Y/L := by positivity
  have hpoint (c : ℕ+) (hc : c∈sourceExchangeLevels L P Y) :
      F c ≤ ∑ i : Fin 18, if c∈positiveWindow ((2 : ℝ)^i.val*(P*Y/L)) then F c else 0 := by
    have hh := (mem_sourceExchangeLevels L P Y c).mp hc
    obtain ⟨i,hi⟩ := exchange_level_dyadic_cover hC c ⟨hh.1.le,hh.2⟩
    have h := Finset.single_le_sum (s:=Finset.univ)
      (f:=fun j : Fin 18 => if c∈positiveWindow ((2 : ℝ)^j.val*(P*Y/L)) then F c else 0)
      (fun j _ => by split_ifs <;> simp only [hF c,le_refl]) (Finset.mem_univ i)
    simpa only [ite_eq_left hi] using h
  calc
    _ ≤ ∑ c∈sourceExchangeLevels L P Y,
        ∑ i : Fin 18, if c∈positiveWindow ((2 : ℝ)^i.val*(P*Y/L)) then F c else 0 :=
      Finset.sum_le_sum hpoint
    _ = ∑ i : Fin 18, ∑ c∈sourceExchangeLevels L P Y,
        if c∈positiveWindow ((2 : ℝ)^i.val*(P*Y/L)) then F c else 0 := Finset.sum_comm
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro i hi
      rw [← Finset.sum_filter]
      exact Finset.sum_le_sum_of_subset_of_nonneg
        (fun c hc => (Finset.mem_filter.mp hc).2) (fun c _ _ => hF c)

set_option maxHeartbeats 2600000 in
lemma sum_sourceExchangeLevels_twist_le {L P Y : ℝ} (hL : 0 < L) (hP : 0 < P) (hY : 0 < Y)
    {I : Finset ℤ} (hI : IsInterval I) (hIP : InWindow I P) (t : ℝ)
    (hn0 : ∀ n∈I,n≠0) :
    (∑ c∈sourceExchangeLevels L P Y, surfaceMass c.pos Y I (spectralTwist (fun _=>1) t) hn0) ≤
      18*(1+|t| *Real.log 2)^2*exchangeIntervalSup (P*Y/L) Y P hY := by
  have hh := sum_sourceExchangeLevels_le_dyadic hL hP hY
    (fun c => surfaceMass c.pos Y I (spectralTwist (fun _=>1) t) hn0)
    (fun c => surfaceMass_nonneg c.pos hY.le I _ hn0)
  calc
    _ ≤ ∑ i : Fin 18, mean ((2 : ℝ)^i.val*(P*Y/L)) Y I (spectralTwist (fun _=>1) t) hn0 := by
      simpa only [sum_positiveWindow_eq_mean] using hh
    _ ≤ ∑ i : Fin 18, (1+|t| *Real.log 2)^2*intervalSup ((2 : ℝ)^i.val*(P*Y/L)) Y P hY :=
      Finset.sum_le_sum (fun i _ => interval_twist_bound _ _ hY hP hI hIP t hn0)
    _ ≤ ∑ _i : Fin 18, (1+|t| *Real.log 2)^2*exchangeIntervalSup (P*Y/L) Y P hY :=
      Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left
        (intervalSup_le_exchangeIntervalSup _ _ _ hY i) (sq_nonneg _))
    _ = _ := by simp; ring

end

end Erdos287.ClassicalDI.IntervalMean

namespace Erdos287.ClassicalDI.IntervalMean

noncomputable section

set_option maxHeartbeats 2600000 in
lemma exchangeIntervalSup_le (C Y P B : ℝ) (hY : 0 < Y)
    (h : ∀ i : Fin 18, intervalSup ((2 : ℝ)^i.val*C) Y P hY≤B) :
    exchangeIntervalSup C Y P hY≤B := by
  exact Finset.sup'_le _ _ (fun i _ => h i)

end

end Erdos287.ClassicalDI.IntervalMean
end

-- Adapted from Erdos287.ClassicalDI.IntervalMean.InitialProduct
section
namespace Erdos287.ClassicalDI.IntervalMean

noncomputable section

open MeasureTheory Set Finset SpectralProbe

open scoped Classical

set_option maxHeartbeats 2600000 in
theorem norm_sourceGeometry_le_product_divisors {L P Y : ℝ}
    (hL : 0 < L) (hP : 0 < P) (hY : 1 ≤ Y) (I : Finset ℤ)
    (hn : ∀ n∈I,0<n) (hIP : InWindow I P) :
    ‖sourceGeometry hY L I (fun _=>1) (fun n hnI => (hn n hnI).ne')‖ ≤
      ∑ q∈positiveLevelRange ⌈1000000*(P*Y)⌉₊,
        ((q : ℕ).divisors.card : ℝ)*‖physicalRectangle q Y I‖ := by
  rw [sourceGeometry_eq_rectangles hL hP hY I hn hIP]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ p∈(positiveLevelRange ⌊9*L⌋₊) ×ˢ sourceExchangeLevels L P Y,
        ‖physicalRectangle (p.1*p.2) Y I‖ := by
      apply sum_le_sum
      intro p hp
      rw [norm_mul,Tests.levelWeight,Complex.norm_real,Real.norm_eq_abs,
        abs_of_nonneg (Tests.levelWeightReal_bounds _).1]
      exact mul_le_of_le_one_left (norm_nonneg _) (Tests.levelWeightReal_bounds _).2
    _ ≤ _ := TwoExchange.sum_product_levels_le_divisors _ _ _
      (fun q=>‖physicalRectangle q Y I‖)
      (source_product_moduli_bound hL hP (zero_lt_one.trans_le hY)) (fun _ _=>norm_nonneg _)

end

end Erdos287.ClassicalDI.IntervalMean
end

-- Adapted from Erdos287.ClassicalDI.IntervalMean.InitialRectangleBridge
section
namespace Erdos287.ClassicalDI.IntervalMean

noncomputable section

open Finset

set_option maxHeartbeats 2600000 in
theorem physicalRectangle_Icc_eq_smoothRectangle (q : ℕ+) (Y : ℝ) (A B : ℤ) :
    physicalRectangle q Y (Icc A B)=
      smoothRectangle q Y A A (Icc A B).card (Icc A B).card := by
  unfold physicalRectangle smoothRectangle
  rw [Int.card_Icc,Int.Icc_eq_finset_map]
  simp only [sum_map,Function.Embedding.trans_apply,Nat.castEmbedding_apply,
    addLeftEmbedding_apply,Int.cast_add,Int.cast_natCast]

set_option maxHeartbeats 2600000 in
lemma Icc_rectangle_dyadic {P : ℝ} (hP : 0<P) {A B : ℤ} (hab : A≤B)
    (hIP : InWindow (Icc A B) P) :
    0<A ∧ (A : ℝ)+(((Icc A B).card-1 : ℕ) : ℝ)≤2*(A : ℝ) := by
  have ha := hIP A (mem_Icc.mpr ⟨le_rfl,hab⟩)
  have hb := hIP B (mem_Icc.mpr ⟨hab,le_rfl⟩)
  have hlen : (((Icc A B).card-1 : ℕ) : ℤ)=B-A := by rw [Int.card_Icc]; omega
  have hlenR : (((Icc A B).card-1 : ℕ) : ℝ)=(B : ℝ)-A := by exact_mod_cast hlen
  refine ⟨by exact_mod_cast hP.trans_le ha.1,?_⟩
  rw [hlenR]
  linarith

end

end Erdos287.ClassicalDI.IntervalMean
end

-- Adapted from Erdos287.ClassicalDI.IntervalMean.IntervalFacts
section
namespace Erdos287.ClassicalDI.IntervalMean

noncomputable section

open Finset SpectralProbe SpectralProbe.ExchangeBudget

set_option maxHeartbeats 2600000 in
theorem interval_card_le {I : Finset ℤ} {P : ℝ} (hP : 1 ≤ P)
    (hI : IsInterval I) (hIP : InWindow I P) : (I.card : ℝ) ≤ 2 * P := by
  obtain ⟨a, b, rfl⟩ := hI
  by_cases hab : a ≤ b
  · have ha := hIP a (mem_Icc.mpr ⟨le_rfl, hab⟩)
    have hb := hIP b (mem_Icc.mpr ⟨hab, le_rfl⟩)
    have hc : (((Icc a b).card : ℕ) : ℤ) = b + 1 - a := by
      rw [Int.card_Icc, Int.toNat_of_nonneg (by omega)]
    have hcR : ((Icc a b).card : ℝ) = (b : ℝ) + 1 - a := by exact_mod_cast hc
    rw [hcR]
    linarith [ha.1, hb.2]
  · rw [Icc_eq_empty_of_lt (lt_of_not_ge hab)]
    simp only [card_empty, Nat.cast_zero]
    linarith

set_option maxHeartbeats 2600000 in
theorem interval_coefficientMass_le {I : Finset ℤ} {P : ℝ} (hP : 1 ≤ P)
    (hI : IsInterval I) (hIP : InWindow I P) : coefficientMass I (fun _ => 1) ≤ 2 * P := by
  have h := interval_card_le hP hI hIP
  simpa only [coefficientMass, norm_one, one_pow, sum_const, nsmul_eq_mul, mul_one] using h

end

end Erdos287.ClassicalDI.IntervalMean
end

-- Adapted from Erdos287.ClassicalDI.IntervalMean.InitialSourceBound
section
namespace Erdos287.ClassicalDI.IntervalMean

noncomputable section

open MeasureTheory Finset SpectralProbe

set_option maxHeartbeats 1800000 in
theorem norm_sourceGeometry_initial_Icc {L P Y : ℝ} (hL : 1≤L) (hP : 1≤P) (hY : 1≤Y)
    {A B : ℤ} (hab : A≤B) (hIP : InWindow (Icc A B) P)
    (hn : ∀ n∈Icc A B,0<n) :
    ‖sourceGeometry hY L (Icc A B) (fun _=>1) (fun n hnI => (hn n hnI).ne')‖ ≤
      (initialConstant/32)*(2*L*P*Y)^epsilon*P*(P+Y) := by
  let M := (Icc A B).card
  let K := initialModulus P Y
  have hK : 0<K := initialModulus_pos hP hY
  have hbox := Icc_rectangle_dyadic (zero_lt_one.trans_le hP) hab hIP
  have hm := complete_smooth_rectangle_mean (zero_lt_one.trans_le hY) hK hbox.1 hbox.1 M M hbox.2 hbox.2
  have hg := norm_sourceGeometry_le_product_divisors (zero_lt_one.trans_le hL)
    (zero_lt_one.trans_le hP) hY (Icc A B) hn hIP
  simp only [physicalRectangle_Icc_eq_smoothRectangle] at hg
  have hstart : ‖sourceGeometry hY L (Icc A B) (fun _=>1) (fun n hnI => (hn n hnI).ne')‖ ≤
      (10 : ℝ)^15*rectangleBudget K M M := hg.trans hm
  have hM : (M : ℝ)≤2*P := interval_card_le hP ⟨A,B,rfl⟩ hIP
  calc
    _ ≤ (10 : ℝ)^15*(4*(divisorMaximum K : ℝ)*(divisorMaximum (5*K^2) : ℝ)*
        ((M : ℝ)*M+K)*(1+Real.log K)^2) :=
      hstart.trans (mul_le_mul_of_nonneg_left (rectangleBudget_bound hK M M) (by positivity))
    _ ≤ _ := initial_rectangle_budget_absorption hL hP hY hM

set_option maxHeartbeats 1800000 in
theorem norm_sourceGeometry_initial {L P Y : ℝ} (hL : 1≤L) (hP : 1≤P) (hY : 1≤Y)
    {I : Finset ℤ} (hI : IsInterval I) (hIP : InWindow I P) (hn : ∀ n∈I,0<n) :
    ‖sourceGeometry hY L I (fun _=>1) (fun n hnI => (hn n hnI).ne')‖ ≤
      (initialConstant/32)*(2*L*P*Y)^epsilon*P*(P+Y) := by
  obtain ⟨A,B,rfl⟩ := hI
  by_cases hab : A≤B
  · exact norm_sourceGeometry_initial_Icc hL hP hY hab hIP hn
  · have he : Icc A B=∅ := Icc_eq_empty_of_lt (lt_of_not_ge hab)
    have hz : sourceGeometry hY L (Icc A B) (fun _=>1) (fun n hnI => (hn n hnI).ne')=0 := by
      unfold sourceGeometry physicalBilinear
      apply Finset.sum_eq_zero
      intro l hl
      apply mul_eq_zero_of_right
      apply Finset.sum_eq_zero
      intro n hnI
      have hh := Finset.mem_Icc.mp n.property
      omega
    rw [hz,norm_zero]
    have hC := initialConstant_pos
    positivity

end

end Erdos287.ClassicalDI.IntervalMean
end
