import Conjectures.Goldbach.AlpogeAquilaOddQuadraticSplineCapFourVariation.VerifiedGrid
import Conjectures.Goldbach.AlpogeAquilaOddQuadraticSplineCapFourVariation.SpectralOperator
import Conjectures.Goldbach.AlpogeAquilaOddQuadraticSplineCapFourVariation.OrbitSmooth

section

noncomputable section

open Set MeasureTheory

namespace AquilaSpline
namespace KernelCert

def grains (j : ℕ) : ℕ := 3*(tick (j+1-64)).toNat / (4*(j+1))

def fineMass (j : ℕ) : ℝ := (grains j : ℝ)/4294967296

def fineLo (j : ℕ) := gridPt 64 j

def fineHi (j : ℕ) := gridPt 64 (j+1)

def coarseLo (j : ℕ) := gridPt 16 (j/4)

def coarseHi (j : ℕ) := gridPt 16 (j/4+1)

def fineSet : Finset ℕ := Finset.Ico 64 4096

theorem fineMass_nonneg (j : ℕ) : 0 ≤ fineMass j := by unfold fineMass; positivity

theorem fine_width (j : ℕ) : fineHi j-fineLo j = 1/64 := by
  simpa [fineHi,fineLo] using gridPt_len (by decide : 0 < 64) j

theorem coarse_width (j : ℕ) : coarseHi j-coarseLo j = 1/16 := by
  simpa [coarseHi,coarseLo] using gridPt_len (by decide : 0 < 16) (j/4)

theorem fine_in_coarse (j : ℕ) : coarseLo j ≤ fineLo j ∧ fineHi j ≤ coarseHi j := by
  have h₁ : 4*(j/4) ≤ j := by omega
  have h₂ : j+1 ≤ 4*(j/4+1) := by omega
  have h₁' : (4:ℝ)*(j/4:ℕ) ≤ j := by exact_mod_cast h₁
  have h₂' : (j:ℝ)+1 ≤ 4*((j/4:ℕ)+1) := by exact_mod_cast h₂
  unfold coarseLo coarseHi fineLo fineHi gridPt
  push_cast
  constructor <;> linarith

theorem mass_le_unitQ {j : ℕ} (hj : j ∈ fineSet) {z : ℝ} (hz : z ∈ Ioc (fineLo j) (fineHi j)) :
    64*fineMass j ≤ unitQ z := by
  have hj₀ := (Finset.mem_Ico.mp hj).1
  have hj₁ := (Finset.mem_Ico.mp hj).2
  have hc := certifiedG_le (j+1-64) (by omega)
  have hg := (signed_row_numbers (j+1-64) (by omega)).1
  have he : gridPt 64 (j+1-64) = fineHi j-1 := by
    unfold gridPt fineHi
    rw [Nat.cast_sub (by omega)]
    unfold gridPt
    push_cast
    ring
  unfold negativeSample at hc
  rw [he] at hc
  have hcum := negative_cumulative_anti (by norm_num : (0:ℝ)<3/4) (by norm_num)
    (show z-1 ≤ fineHi j-1 by linarith [hz.2])
  have hG := hc.trans hcum
  have hN := Nat.div_mul_le_self (3*(tick (j+1-64)).toNat) (4*(j+1))
  change grains j * (4*(j+1)) ≤ 3*(tick (j+1-64)).toNat at hN
  have hN' : (grains j:ℝ)*(4*((j:ℝ)+1)) ≤ 3*(tick (j+1-64):ℝ) := by
    have he' : ((tick (j+1-64)).toNat : ℤ) = tick (j+1-64) := Int.toNat_of_nonneg hg
    exact_mod_cast (show (grains j:ℤ)*(4*((j:ℤ)+1)) ≤ 3*tick (j+1-64) by
      rw [← he']; exact_mod_cast hN)
  have hz₁ : 1 ≤ z := by
    have hl : (64:ℝ) ≤ (j:ℝ) := by exact_mod_cast hj₀
    have hp := hz.1
    change (j:ℝ)/64 < z at hp
    linarith
  have hz₀ : 0 < z := by linarith
  rw [unitQ,qDensity_eq hz₁,div_one]
  apply (le_div_iff₀ hz₀).mpr
  have hs := mul_le_mul_of_nonneg_left hz.2 (mul_nonneg (by norm_num : (0:ℝ) ≤ 64) (fineMass_nonneg j))
  unfold fineHi gridPt fineMass at hs
  unfold fineMass
  unfold certifiedG at hG
  push_cast at hs
  nlinarith only [hs,hN',hG]

end KernelCert
end AquilaSpline

end
end

section

noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace AquilaSpline
namespace KernelCert

def cell (j : ℕ) := Ioc (fineLo j) (fineHi j)

def cellDensity (j : ℕ) : ℝ → ℝ := (cell j).indicator (fun _ ↦ 64*fineMass j)

def rectDensity (z : ℝ) : ℝ := ∑ j ∈ fineSet, cellDensity j z

def retained : ℝ := ∑ j ∈ fineSet, fineMass j

theorem cell_unique {z : ℝ} {j k : ℕ} (hj : z ∈ cell j) (hk : z ∈ cell k) : j = k := by
  have hjl := hj.1
  have hjh := hj.2
  have hkl := hk.1
  have hkh := hk.2
  simp only [fineLo,fineHi,gridPt] at hjl hjh hkl hkh
  push_cast at hjh hkh
  by_contra hn
  rcases lt_or_gt_of_ne hn with h | h
  · have h' : (j:ℝ)+1 ≤ k := by exact_mod_cast h
    linarith
  · have h' : (k:ℝ)+1 ≤ j := by exact_mod_cast h
    linarith

theorem rectDensity_le (z : ℝ) : rectDensity z ≤ unitQ z := by
  unfold rectDensity
  by_cases hx : ∃ j ∈ fineSet, z ∈ cell j
  · obtain ⟨j,hj,hz⟩ := hx
    rw [Finset.sum_eq_single_of_mem j hj]
    · simpa only [cellDensity,indicator_of_mem hz] using mass_le_unitQ hj hz
    · intro k _ hk
      exact indicator_of_notMem (fun h ↦ hk (cell_unique h hz)) _
  · rw [Finset.sum_eq_zero (fun j hj ↦ show cellDensity j z = 0 from indicator_of_notMem (fun h ↦ hx ⟨j,hj,h⟩) _)]
    exact unitQ_nonneg _

theorem cell_integrable (j : ℕ) : Integrable (cellDensity j) := by
  exact (integrableOn_const (by simp [cell])).integrable_indicator measurableSet_Ioc

theorem rect_integrable : Integrable rectDensity := integrable_finsetSum _ (fun j _ ↦ cell_integrable j)

theorem cell_integral (j : ℕ) : (∫ z, cellDensity j z) = fineMass j := by
  rw [cellDensity,cell,integral_indicator measurableSet_Ioc,setIntegral_const]
  simp [Measure.real,Real.volume_Ioc,fine_width,smul_eq_mul]

theorem rect_integral : (∫ z, rectDensity z) = retained := by
  unfold rectDensity retained
  rw [integral_finsetSum _ (fun j _ ↦ cell_integrable j)]
  simp only [cell_integral]

theorem unitQ_mass : Integrable unitQ ∧ (∫ z, unitQ z) = 1 :=
  qDensity_mass (by norm_num : (0:ℝ)<1) (by norm_num : (0:ℝ)<3/4) (by norm_num)

theorem kernelAverage_density (s : ℝ) (f : RealL2) :
    kernelAverage s f = ∫ z, unitQ z • translateL (s*z) f := by
  change (∫ z, translateL (s*z) f ∂kernelLaw) = _
  rw [kernelLaw,integral_withDensity_eq_integral_toReal_smul unitQ_measurable.ennreal_ofReal
    (ae_of_all _ (fun _ ↦ ENNReal.ofReal_lt_top))]
  simp_rw [ENNReal.toReal_ofReal (unitQ_nonneg _)]

theorem weighted_integrable {q : ℝ → ℝ} (hq : Integrable q) (s : ℝ) (f : RealL2) :
    Integrable (fun z ↦ q z • translateL (s*z) f) :=
  hq.smul_bdd ‖f‖ (((translateL_cont f).comp (continuous_const.mul continuous_id)).aestronglyMeasurable)
    (ae_of_all _ fun z ↦ (translateL_norm _ _).le)

def cellAverage (j : ℕ) (s : ℝ) (f : RealL2) : RealL2 :=
  ∫ z, cellDensity j z • translateL (s*z) f

def rectAverage (s : ℝ) (f : RealL2) : RealL2 := ∑ j ∈ fineSet, cellAverage j s f

theorem rectAverage_integral (s : ℝ) (f : RealL2) :
    rectAverage s f = ∫ z, rectDensity z • translateL (s*z) f := by
  unfold rectAverage cellAverage rectDensity
  simp_rw [Finset.sum_smul]
  rw [integral_finsetSum _ (fun j _ ↦ weighted_integrable (cell_integrable j) s f)]

theorem residual_norm (s : ℝ) (f : RealL2) :
    ‖kernelAverage s f-rectAverage s f‖ ≤ (1-retained)*‖f‖ := by
  rw [kernelAverage_density,rectAverage_integral,← integral_sub (weighted_integrable unitQ_mass.1 s f)
    (weighted_integrable rect_integrable s f)]
  simp_rw [← sub_smul]
  apply (norm_integral_le_integral_norm _).trans_eq
  simp_rw [norm_smul,translateL_norm,Real.norm_of_nonneg (sub_nonneg.mpr (rectDensity_le _))]
  rw [integral_mul_const,integral_sub unitQ_mass.1 rect_integrable,unitQ_mass.2,rect_integral]

theorem retained_le : retained ≤ 1 :=
  rect_integral ▸ unitQ_mass.2 ▸ integral_mono rect_integrable unitQ_mass.1 rectDensity_le

theorem retained_nonneg : 0 ≤ retained := Finset.sum_nonneg (fun j _ ↦ fineMass_nonneg j)

end KernelCert
end AquilaSpline

end
end

section

noncomputable section

open Set MeasureTheory

namespace AquilaSpline
namespace KernelCert

def mid (j : ℕ) : ℝ := (fineLo j+fineHi j)/2

def path (s : ℝ) (f : RealL2) (z : ℝ) : RealL2 := translateL (s*z) f

def chordPath (j : ℕ) (s : ℝ) (f : RealL2) (z : ℝ) : RealL2 :=
  chord (coarseLo j) (coarseHi j) z (path s f (coarseLo j)) (path s f (coarseHi j))

def projected (s : ℝ) (f : RealL2) : RealL2 :=
  f-∑ j ∈ fineSet, fineMass j • chordPath j s f (mid j)

theorem path_cont (s : ℝ) (f : RealL2) : Continuous (path s f) :=
  (translateL_cont f).comp (continuous_const.mul continuous_id)

theorem chordPath_cont (j : ℕ) (s : ℝ) (f : RealL2) : Continuous (chordPath j s f) := by
  unfold chordPath chord
  fun_prop

theorem fine_strict (j : ℕ) : fineLo j < fineHi j := by linarith [fine_width j]

theorem coarse_strict (j : ℕ) : coarseLo j < coarseHi j := by linarith [coarse_width j]

theorem chord_mean {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (a b c d : ℝ) (u v : E) :
    (∫ x in c..d, chord a b x u v) = (d-c) • chord a b ((c+d)/2) u v := by
  unfold chord
  rw [intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; fun_prop)
    (by apply Continuous.intervalIntegrable; fun_prop),
    intervalIntegral.integral_smul_const,intervalIntegral.integral_smul_const,
    intervalIntegral.integral_div,intervalIntegral.integral_div,
    intervalIntegral.integral_sub (f := fun _ : ℝ ↦ b) (g := fun x : ℝ ↦ x) (continuous_const.intervalIntegrable c d) (continuous_id.intervalIntegrable c d),
    intervalIntegral.integral_sub (f := fun x : ℝ ↦ x) (g := fun _ : ℝ ↦ a) (continuous_id.intervalIntegrable c d) (continuous_const.intervalIntegrable c d),
    integral_id,intervalIntegral.integral_const,intervalIntegral.integral_const,
    smul_add,smul_smul,smul_smul]
  simp only [smul_eq_mul]
  congr 1 <;> congr 1 <;> ring

theorem cell_smul (j : ℕ) (F : ℝ → RealL2) :
    (∫ z, cellDensity j z • F z) = (64*fineMass j) • ∫ z in fineLo j..fineHi j, F z := by
  have he : (fun z ↦ cellDensity j z • F z) = (cell j).indicator (fun z ↦ (64*fineMass j) • F z) := by
    funext z
    by_cases hz : z ∈ cell j <;> simp [cellDensity,hz]
  rw [he,cell,integral_indicator measurableSet_Ioc,integral_smul,
    intervalIntegral.integral_of_le (fine_strict j).le]

theorem cell_projection (j : ℕ) (s : ℝ) (f : RealL2) {E : ℝ}
    (hE : ∀ z ∈ cell j, ‖path s f z-chordPath j s f z‖ ≤ E) :
    ‖cellAverage j s f-fineMass j • chordPath j s f (mid j)‖ ≤ fineMass j*E := by
  have hm : (∫ z in fineLo j..fineHi j, chordPath j s f z) =
      (1/64:ℝ) • chordPath j s f (mid j) := by
    simpa only [chordPath,mid,fine_width] using chord_mean (coarseLo j) (coarseHi j) (fineLo j) (fineHi j)
      (path s f (coarseLo j)) (path s f (coarseHi j))
  have hh : fineMass j • chordPath j s f (mid j) =
      (64*fineMass j) • ∫ z in fineLo j..fineHi j, chordPath j s f z := by
    rw [hm,smul_smul]
    congr 1
    ring
  have ha : 0 ≤ 64*fineMass j := mul_nonneg (by norm_num) (fineMass_nonneg j)
  rw [cellAverage,cell_smul,hh,← smul_sub]
  change ‖(64*fineMass j) • ((∫ z in fineLo j..fineHi j, path s f z)-
    ∫ z in fineLo j..fineHi j, chordPath j s f z)‖ ≤ _
  rw [norm_smul,Real.norm_of_nonneg ha,← intervalIntegral.integral_sub
    ((path_cont s f).intervalIntegrable _ _) ((chordPath_cont j s f).intervalIntegrable _ _)]
  have hB := intervalIntegral.norm_integral_le_of_norm_le (μ := volume) (fine_strict j).le
    (f := fun z ↦ path s f z-chordPath j s f z) (g := fun _ ↦ E)
    (ae_of_all _ hE) intervalIntegrable_const
  rw [intervalIntegral.integral_const,fine_width,smul_eq_mul] at hB
  calc
    _ ≤ (64*fineMass j)*(1/64*E) := mul_le_mul_of_nonneg_left hB ha
    _ = _ := by ring

theorem projection_bound (s : ℝ) (f : RealL2) {E : ℝ} (hE : 0 ≤ E)
    (h : ∀ j ∈ fineSet, ∀ z ∈ cell j, ‖path s f z-chordPath j s f z‖ ≤ E) :
    ‖spectralMap s f‖ ≤ ‖projected s f‖+(1-retained)*‖f‖+E := by
  let v := ∑ j ∈ fineSet, fineMass j • chordPath j s f (mid j)
  have hb : ‖rectAverage s f-v‖ ≤ retained*E := by
    unfold rectAverage v retained
    rw [← Finset.sum_sub_distrib,Finset.sum_mul]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum (fun j hj ↦ cell_projection j s f (h j hj)))
  have he : spectralMap s f = projected s f-(kernelAverage s f-rectAverage s f)-(rectAverage s f-v) := by
    change f-kernelAverage s f = f-v-(kernelAverage s f-rectAverage s f)-(rectAverage s f-v)
    abel
  rw [he]
  have h₂ := norm_sub_le (projected s f) (kernelAverage s f-rectAverage s f)
  have h₃ := norm_sub_le (projected s f-(kernelAverage s f-rectAverage s f)) (rectAverage s f-v)
  have h₄ : retained*E ≤ E := by simpa only [one_mul] using mul_le_mul_of_nonneg_right retained_le hE
  linarith only [h₂,h₃,hb,h₄,residual_norm s f]

theorem chord_scale {a b s z : ℝ} (hs : s ≠ 0) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (u v : E) :
    chord (s*a) (s*b) (s*z) u v = chord a b z u v := by
  unfold chord
  rw [← mul_sub,← mul_sub,← mul_sub,mul_div_mul_left _ _ hs,mul_div_mul_left _ _ hs]

theorem smooth_projection {s : ℝ} (hs : 0 < s) {f f' f'' : RealL2} (h₁ : orbitSlope f f') (h₂ : orbitSlope f' f'') :
    ‖spectralMap s f‖ ≤ ‖projected s f‖+(1-retained)*‖f‖+s^2/(8*16^2)*‖f''‖ := by
  apply projection_bound s f (by positivity)
  intro j _ z hz
  obtain ⟨hl,hh⟩ := fine_in_coarse j
  have hz' : z ∈ Icc (coarseLo j) (coarseHi j) := ⟨hl.trans hz.1.le,hz.2.trans hh⟩
  have hC := chord_error (orbit_square_error h₁ h₂) (mul_lt_mul_of_pos_left (coarse_strict j) hs)
    (show s*z ∈ Icc (s*coarseLo j) (s*coarseHi j) from
      ⟨mul_le_mul_of_nonneg_left hz'.1 hs.le,mul_le_mul_of_nonneg_left hz'.2 hs.le⟩)
  rw [chord_scale hs.ne'] at hC
  apply hC.trans
  have hv := sq_nonneg (2*z-coarseHi j-coarseLo j)
  have hw := coarse_width j
  have hm : (z-coarseLo j)*(coarseHi j-z) ≤ 1/(4*16^2:ℝ) := by
    rw [show coarseHi j = coarseLo j+1/16 by linarith] at hv ⊢
    nlinarith only [hv]
  calc
    _ = (s^2*‖f''‖/2)*((z-coarseLo j)*(coarseHi j-z)) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left hm (by positivity)).trans_eq (by ring)

end KernelCert
end AquilaSpline

end
end
