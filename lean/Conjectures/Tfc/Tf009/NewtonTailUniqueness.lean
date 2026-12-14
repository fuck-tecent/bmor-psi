import Conjectures.Tfc.Tf009.NewtonInteriorIdentity
import Conjectures.Tfc.Tf009.NewtonSubcriticalTailInputs
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

-- Port of the original TFC 4.32.1 source released in the Goldbach Proofs
-- Apache-2.0 repository at 243c7a8980cd5688cb28803d8a461ec88d290945.
-- Changes adapt module paths and proofs to the 4.36.0 checker.

/-!
# Original subcritical profiles with a prescribed Newton tail coefficient

F027 / G4a. The actual Newton Volterra identity, actual reaction MVT bound
and actual first tails give a weighted-supremum contraction. All analytic
inputs are paid from original ground states. Equality on the actual tail
is returned to original AE equality through interior inverse Cauchy data.
-/

noncomputable section

open Set Filter MeasureTheory
open scoped Topology

namespace TfcTf000.NewtonTailUniqueness

open TfcTf000.NewtonRadial TfcTf000.NewtonRepresentation TfcTf000.NewtonDifferentiation
open TfcTf000.NewtonMonotonicity TfcTf000.NewtonReaction TfcTf000.NewtonPrimitive
open TfcTf000.NewtonInverseRadius TfcTf000.NewtonInverseEquation TfcTf000.NewtonInverseEndpoint
open TfcTf000.NewtonInteriorIdentity TfcTf000.NewtonSourceAsymptotics TfcTf000.NewtonTail
open TfcTf000.NewtonSubcriticalTailInputs

private theorem tail_kernel_nonneg {n r s : ℝ} (hn : 2 < n)
    (hr : 0 < r) (hrs : r ≤ s) :
    0 ≤ r ^ (2 - n) * s ^ (n - 1) - s := by
  have hs : 0 < s := hr.trans_le hrs
  have hpow := Real.rpow_le_rpow hr.le hrs (sub_pos.mpr hn).le
  have hpi : r ^ (2 - n) * r ^ (n - 2) = 1 := by
    rw [← Real.rpow_add hr, show 2 - n + (n - 2) = 0 by ring, Real.rpow_zero]
  have hrat : 1 ≤ r ^ (2 - n) * s ^ (n - 2) := by
    rw [← hpi]
    exact mul_le_mul_of_nonneg_left hpow (Real.rpow_nonneg hr.le _)
  have hsrow : s ^ (n - 1) = s ^ (n - 2) * s := by
    calc
      _ = s ^ ((n - 2) + 1) := by congr 1; ring
      _ = s ^ (n - 2) * s ^ (1 : ℝ) := Real.rpow_add hs _ _
      _ = _ := by rw [Real.rpow_one]
  rw [hsrow]
  nlinarith

/-- Exact integration of the same nonnegative power kernel as G4.1.
This is proved from the two ordinary convergent improper power integrals. -/
private theorem tail_kernel_power {n a r : ℝ} (hn : 2 < n)
    (ha : n < a) (hr : 0 < r) :
    IntegrableOn (fun s : ℝ => (r ^ (2 - n) * s ^ (n - 1) - s) * s ^ (-a)) (Ioi r) ∧
      r ^ (n - 2) / (n - 2) *
        (∫ s in Ioi r, (r ^ (2 - n) * s ^ (n - 1) - s) * s ^ (-a)) =
          r ^ (n - a) / ((a - n) * (a - 2)) := by
  have hna : n - 1 - a < -1 := by linarith
  have h2a : 1 - a < -1 := by linarith
  have hI1 := integrableOn_Ioi_rpow_of_lt hna hr
  have hI2 := integrableOn_Ioi_rpow_of_lt h2a hr
  have heq : EqOn (fun s : ℝ => (r ^ (2 - n) * s ^ (n - 1) - s) * s ^ (-a))
      (fun s : ℝ => r ^ (2 - n) * s ^ (n - 1 - a) - s ^ (1 - a)) (Ioi r) := by
    intro s hs
    have hs0 := hr.trans (mem_Ioi.mp hs)
    calc
      _ = r ^ (2 - n) * (s ^ (n - 1) * s ^ (-a)) - s ^ (1 : ℝ) * s ^ (-a) := by
        rw [Real.rpow_one]
        ring
      _ = _ := by
        rw [← Real.rpow_add hs0, ← Real.rpow_add hs0,
          show n - 1 + -a = n - 1 - a by ring, show (1 : ℝ) + -a = 1 - a by ring]
  have hI : IntegrableOn (fun s : ℝ => (r ^ (2 - n) * s ^ (n - 1) - s) * s ^ (-a)) (Ioi r) :=
    IntegrableOn.congr_fun ((hI1.const_mul (r ^ (2 - n))).sub hI2) heq.symm measurableSet_Ioi
  refine ⟨hI, ?_⟩
  have hInt : (∫ s in Ioi r, (r ^ (2 - n) * s ^ (n - 1) - s) * s ^ (-a)) =
      r ^ (2 - n) * (-r ^ (n - a) / (n - a)) - (-r ^ (2 - a) / (2 - a)) := by
    rw [setIntegral_congr_fun measurableSet_Ioi (fun s hs => heq hs),
      integral_sub (hI1.const_mul _) hI2, integral_const_mul,
      integral_Ioi_rpow_of_lt hna hr, integral_Ioi_rpow_of_lt h2a hr,
      show n - 1 - a + 1 = n - a by ring, show (1 : ℝ) - a + 1 = 2 - a by ring]
  have hpi : r ^ (n - 2) * r ^ (2 - n) = 1 := by
    rw [← Real.rpow_add hr, show n - 2 + (2 - n) = 0 by ring, Real.rpow_zero]
  have hpa : r ^ (n - 2) * r ^ (2 - a) = r ^ (n - a) := by
    rw [← Real.rpow_add hr]
    congr 1
    ring
  rw [hInt]
  calc
    _ = (-(r ^ (n - 2) * r ^ (2 - n)) * r ^ (n - a) / (n - a) +
        (r ^ (n - 2) * r ^ (2 - a)) / (2 - a)) / (n - 2) := by ring
    _ = (-r ^ (n - a) / (n - a) + r ^ (n - a) / (2 - a)) / (n - 2) := by
      rw [hpi, hpa]
      ring
    _ = _ := by
      field_simp [(sub_pos.mpr hn).ne', (sub_pos.mpr ha).ne',
        (sub_neg.mpr ha).ne, (sub_neg.mpr (hn.trans ha)).ne,
        (sub_pos.mpr (hn.trans ha)).ne'] <;> ring

private theorem ground_pair_tail_bound {params : Parameters} {u1 u2 : Profile params.N}
    (hu1 : IsGroundState params u1) (hu2 : IsGroundState params u2)
    (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w1 : TfcTf000.RadialBoundary.WeakRadialWitness u1) (w2 : TfcTf000.RadialBoundary.WeakRadialWitness u2)
    (theta1 theta2 : UnitSphere params.N) :
    ∃ C0 R0 : ℝ, 0 < C0 ∧ 0 < R0 ∧ ∀ r ≥ R0,
      0 < rayPotential params u1 theta1 r ∧ 0 < rayPotential params u2 theta2 r ∧
      rayPotential params u1 theta1 r ≤ C0 * r ^ (2 - (params.N : ℝ)) ∧
      rayPotential params u2 theta2 r ≤ C0 * r ^ (2 - (params.N : ℝ)) := by
  let C0 : ℝ := max (tailCoefficient params u1) (tailCoefficient params u2) + 1
  have hC0 : 0 < C0 := by
    dsimp only [C0]
    linarith [solution_tailCoefficient_pos hu1.isSolution hu1.isAdmissible hN,
      le_max_left (tailCoefficient params u1) (tailCoefficient params u2)]
  have hC1 : tailCoefficient params u1 < C0 := by
    dsimp only [C0]
    linarith [le_max_left (tailCoefficient params u1) (tailCoefficient params u2)]
  have hC2 : tailCoefficient params u2 < C0 := by
    dsimp only [C0]
    linarith [le_max_right (tailCoefficient params u1) (tailCoefficient params u2)]
  have he1 := (solution_potential_scaled_tendsto hu1.isSolution hu1.isAdmissible hN ha w1 theta1).eventually
    (eventually_lt_nhds hC1)
  have he2 := (solution_potential_scaled_tendsto hu2.isSolution hu2.isAdmissible hN ha w2 theta2).eventually
    (eventually_lt_nhds hC2)
  have he : ∀ᶠ r : ℝ in atTop, 0 < r ∧
      r ^ ((params.N : ℝ) - 2) * rayPotential params u1 theta1 r < C0 ∧
      r ^ ((params.N : ℝ) - 2) * rayPotential params u2 theta2 r < C0 := by
    filter_upwards [eventually_gt_atTop (0 : ℝ), he1, he2] with r hr h1 h2
    exact ⟨hr, h1, h2⟩
  obtain ⟨R0, hR0⟩ := eventually_atTop.mp he
  refine ⟨C0, R0, hC0, (hR0 R0 le_rfl).1, ?_⟩
  intro r hr
  have h := hR0 r hr
  have hpi : r ^ (2 - (params.N : ℝ)) * r ^ ((params.N : ℝ) - 2) = 1 := by
    rw [← Real.rpow_add h.1, show 2 - (params.N : ℝ) + ((params.N : ℝ) - 2) = 0 by ring,
      Real.rpow_zero]
  have hB1 := mul_le_mul_of_nonneg_left h.2.1.le (Real.rpow_nonneg h.1.le (2 - (params.N : ℝ)))
  have hB2 := mul_le_mul_of_nonneg_left h.2.2.le (Real.rpow_nonneg h.1.le (2 - (params.N : ℝ)))
  rw [← mul_assoc, hpi, one_mul] at hB1 hB2
  exact ⟨hu1.isSolution.potential_pos hu1.isAdmissible _, hu2.isSolution.potential_pos hu2.isAdmissible _,
    by simpa only [mul_comm] using hB1, by simpa only [mul_comm] using hB2⟩

/-- Same actual positive tail coefficient gives equality of the actual
potential rays on a genuine complete tail. There is no assumed Volterra,
reaction Lipschitz or bounded-scaled-tail condition in this consumer. -/
theorem ground_ray_eqOn_tail_of_tailCoefficient_eq {params : Parameters}
    {u1 u2 : Profile params.N} (hu1 : IsGroundState params u1) (hu2 : IsGroundState params u2)
    (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w1 : TfcTf000.RadialBoundary.WeakRadialWitness u1) (w2 : TfcTf000.RadialBoundary.WeakRadialWitness u2)
    (hp2 : params.p < 2) (theta1 theta2 : UnitSphere params.N)
    (hell : tailCoefficient params u1 = tailCoefficient params u2) :
    ∃ R : ℝ, 0 < R ∧ EqOn (rayPotential params u1 theta1) (rayPotential params u2 theta2) (Ici R) := by
  let n : ℝ := params.N
  let k : ℝ := sourceDensityExponent params
  let a : ℝ := (n - 2) * k
  have hn : 2 < n := by dsimp only [n]; exact_mod_cast (by omega : 2 < params.N)
  have hk : 1 < k := (sourceDensityExponent_subcritical_bounds hu1.isAdmissible hN ha hp2).1
  have hna : n < a := by
    have h := (sourceDensityExponent_subcritical_bounds hu1.isAdmissible hN ha hp2).2
    change n + 2 < a at h
    linarith
  have hden : 0 < (a - n) * (a - 2) := mul_pos (sub_pos.mpr hna) (sub_pos.mpr (hn.trans hna))
  obtain ⟨C0, R0, hC0, hR0, hB⟩ := ground_pair_tail_bound hu1 hu2 hN ha w1 w2 theta1 theta2
  let L : ℝ := k * C0 ^ (k - 1)
  have hL : 0 < L := mul_pos (zero_lt_one.trans hk) (Real.rpow_pos_of_pos hC0 _)
  have ht : Tendsto (fun r : ℝ => L * r ^ (n - a) / ((a - n) * (a - 2))) atTop (𝓝 0) := by
    have h := (tendsto_rpow_neg_atTop (sub_pos.mpr hna)).const_mul L |>.div_const ((a - n) * (a - 2))
    simpa only [neg_sub, mul_zero, zero_div] using h
  have he : ∀ᶠ r : ℝ in atTop, R0 ≤ r ∧ L * r ^ (n - a) / ((a - n) * (a - 2)) < 1 := by
    filter_upwards [eventually_ge_atTop R0, ht.eventually (eventually_lt_nhds zero_lt_one)] with r hR hcon
    exact ⟨hR, hcon⟩
  obtain ⟨R, hRR, hcon⟩ := he.exists
  have hR : 0 < R := hR0.trans_le hRR
  let S : Set ℝ := (fun r : ℝ => r ^ (n - 2) * ‖rayPotential params u1 theta1 r - rayPotential params u2 theta2 r‖) '' Ici R
  have hS : S.Nonempty := ⟨_, ⟨R, mem_Ici.mpr le_rfl, rfl⟩⟩
  have hSb : BddAbove S := by
    refine ⟨2 * C0, ?_⟩
    rintro b ⟨r, hr, rfl⟩
    have hr0 := hR.trans_le hr
    have hBr := hB r (hRR.trans hr)
    have hpi : r ^ (n - 2) * r ^ (2 - n) = 1 := by
      rw [← Real.rpow_add hr0, show n - 2 + (2 - n) = 0 by ring, Real.rpow_zero]
    have hsum := norm_sub_le (rayPotential params u1 theta1 r) (rayPotential params u2 theta2 r)
    rw [Real.norm_of_nonneg hBr.1.le, Real.norm_of_nonneg hBr.2.1.le] at hsum
    calc
      _ ≤ r ^ (n - 2) * (rayPotential params u1 theta1 r + rayPotential params u2 theta2 r) :=
        mul_le_mul_of_nonneg_left hsum (Real.rpow_nonneg hr0.le _)
      _ ≤ r ^ (n - 2) * (C0 * r ^ (2 - n) + C0 * r ^ (2 - n)) :=
        mul_le_mul_of_nonneg_left (add_le_add hBr.2.2.1 hBr.2.2.2) (Real.rpow_nonneg hr0.le _)
      _ = 2 * C0 := by
        calc
          _ = 2 * C0 * (r ^ (n - 2) * r ^ (2 - n)) := by ring
          _ = _ := by rw [hpi]; ring
  let M : ℝ := sSup S
  have hMb : ∀ r ≥ R, r ^ (n - 2) * ‖rayPotential params u1 theta1 r - rayPotential params u2 theta2 r‖ ≤ M :=
    fun r hr => le_csSup hSb ⟨r, hr, rfl⟩
  have hM : 0 ≤ M := (mul_nonneg (Real.rpow_nonneg hR.le _) (norm_nonneg _)).trans (hMb R le_rfl)
  have hF : ∀ s ≥ R,
      ‖sourceReaction params (rayPotential params u1 theta1 s) - sourceReaction params (rayPotential params u2 theta2 s)‖ ≤
        L * M * s ^ (-a) := by
    intro s hs
    have hs0 := hR.trans_le hs
    have hBs := hB s (hRR.trans hs)
    have hpi : s ^ (2 - n) * s ^ (n - 2) = 1 := by
      rw [← Real.rpow_add hs0, show 2 - n + (n - 2) = 0 by ring, Real.rpow_zero]
    have hD := mul_le_mul_of_nonneg_left (hMb s hs) (Real.rpow_nonneg hs0.le (2 - n))
    rw [← mul_assoc, hpi, one_mul] at hD
    have hD' : ‖rayPotential params u1 theta1 s - rayPotential params u2 theta2 s‖ ≤ M * s ^ (2 - n) := by
      simpa only [mul_comm] using hD
    have hpow : (s ^ (2 - n)) ^ (k - 1) * s ^ (2 - n) = s ^ (-a) := by
      rw [← Real.rpow_mul hs0.le, ← Real.rpow_add hs0]
      congr 1
      dsimp only [a]
      ring
    have hLF := sourceReaction_norm_sub_le_power hu1.isAdmissible hp2 hBs.1 hBs.2.1 hBs.2.2.1 hBs.2.2.2
    calc
      _ ≤ (k * (C0 * s ^ (2 - n)) ^ (k - 1)) * ‖rayPotential params u1 theta1 s - rayPotential params u2 theta2 s‖ := hLF
      _ ≤ (k * (C0 * s ^ (2 - n)) ^ (k - 1)) * (M * s ^ (2 - n)) :=
        mul_le_mul_of_nonneg_left hD' (mul_nonneg (zero_lt_one.trans hk).le
          (Real.rpow_nonneg (mul_nonneg hC0.le (Real.rpow_nonneg hs0.le _)) _))
      _ = L * M * s ^ (-a) := by
        rw [Real.mul_rpow hC0.le (Real.rpow_nonneg hs0.le _)]
        dsimp only [L]
        calc
          _ = k * C0 ^ (k - 1) * M * ((s ^ (2 - n)) ^ (k - 1) * s ^ (2 - n)) := by ring
          _ = _ := by rw [hpow]
  have hcontract : ∀ r ≥ R,
      r ^ (n - 2) * ‖rayPotential params u1 theta1 r - rayPotential params u2 theta2 r‖ ≤
        (L * R ^ (n - a) / ((a - n) * (a - 2))) * M := by
    intro r hr
    have hr0 := hR.trans_le hr
    have hi1 := ground_subcritical_volterra hu1 hN ha w1 hp2 theta1 hr0
    have hi2 := ground_subcritical_volterra hu2 hN ha w2 hp2 theta2 hr0
    have hpower := tail_kernel_power hn hna hr0
    have hdiff : (∫ s in Ioi r, (r ^ (2 - n) * s ^ (n - 1) - s) *
        (sourceReaction params (rayPotential params u1 theta1 s) - sourceReaction params (rayPotential params u2 theta2 s))) =
        (∫ s in Ioi r, (r ^ (2 - n) * s ^ (n - 1) - s) * sourceReaction params (rayPotential params u1 theta1 s)) -
          (∫ s in Ioi r, (r ^ (2 - n) * s ^ (n - 1) - s) * sourceReaction params (rayPotential params u2 theta2 s)) := by
      simp only [mul_sub]
      exact integral_sub hi1.1 hi2.1
    have hV : rayPotential params u1 theta1 r - rayPotential params u2 theta2 r =
        -(∫ s in Ioi r, (r ^ (2 - n) * s ^ (n - 1) - s) *
          (sourceReaction params (rayPotential params u1 theta1 s) - sourceReaction params (rayPotential params u2 theta2 s))) / (n - 2) := by
      rw [hi1.2, hi2.2, hell, hdiff]
      ring
    have hmajor : IntegrableOn (fun s : ℝ => L * M * ((r ^ (2 - n) * s ^ (n - 1) - s) * s ^ (-a))) (Ioi r) :=
      hpower.1.const_mul (L * M)
    have hJ : ‖(∫ s in Ioi r, (r ^ (2 - n) * s ^ (n - 1) - s) *
          (sourceReaction params (rayPotential params u1 theta1 s) - sourceReaction params (rayPotential params u2 theta2 s)))‖ ≤
        ∫ s in Ioi r, L * M * ((r ^ (2 - n) * s ^ (n - 1) - s) * s ^ (-a)) := by
      apply norm_integral_le_of_norm_le hmajor
      apply (ae_restrict_iff' measurableSet_Ioi).mpr
      apply Eventually.of_forall
      intro s hs
      have hsr := mem_Ioi.mp hs
      have hker := tail_kernel_nonneg hn hr0 hsr.le
      calc
        _ = (r ^ (2 - n) * s ^ (n - 1) - s) *
          ‖sourceReaction params (rayPotential params u1 theta1 s) - sourceReaction params (rayPotential params u2 theta2 s)‖ := by
          rw [norm_mul, Real.norm_of_nonneg hker]
        _ ≤ (r ^ (2 - n) * s ^ (n - 1) - s) * (L * M * s ^ (-a)) :=
          mul_le_mul_of_nonneg_left (hF s (hr.trans hsr.le)) hker
        _ = _ := by ring
    have hpowR : r ^ (n - a) ≤ R ^ (n - a) :=
      Real.rpow_le_rpow_of_nonpos hR hr (sub_neg.mpr hna).le
    calc
      _ = (r ^ (n - 2) / (n - 2)) * ‖(∫ s in Ioi r, (r ^ (2 - n) * s ^ (n - 1) - s) *
          (sourceReaction params (rayPotential params u1 theta1 s) - sourceReaction params (rayPotential params u2 theta2 s)))‖ := by
        rw [hV, norm_div, norm_neg, Real.norm_of_nonneg (sub_pos.mpr hn).le]
        ring
      _ ≤ (r ^ (n - 2) / (n - 2)) *
          (∫ s in Ioi r, L * M * ((r ^ (2 - n) * s ^ (n - 1) - s) * s ^ (-a))) :=
        mul_le_mul_of_nonneg_left hJ (div_nonneg (Real.rpow_nonneg hr0.le _) (sub_pos.mpr hn).le)
      _ = L * M * ((r ^ (n - 2) / (n - 2)) *
          (∫ s in Ioi r, (r ^ (2 - n) * s ^ (n - 1) - s) * s ^ (-a))) := by
        rw [integral_const_mul]
        ring
      _ = L * M * (r ^ (n - a) / ((a - n) * (a - 2))) := by rw [hpower.2]
      _ ≤ L * M * (R ^ (n - a) / ((a - n) * (a - 2))) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hpowR hden.le) (mul_nonneg hL.le hM)
      _ = _ := by ring
  have hMc : M ≤ (L * R ^ (n - a) / ((a - n) * (a - 2))) * M := by
    apply csSup_le hS
    rintro b ⟨r, hr, rfl⟩
    exact hcontract r hr
  have hMz : M = 0 := by nlinarith
  refine ⟨R, hR, ?_⟩
  intro r hr
  have hw := Real.rpow_pos_of_pos (hR.trans_le hr) (n - 2)
  have hnorm : ‖rayPotential params u1 theta1 r - rayPotential params u2 theta2 r‖ = 0 := by
    have h := hMb r hr
    rw [hMz] at h
    nlinarith [norm_nonneg (rayPotential params u1 theta1 r - rayPotential params u2 theta2 r)]
  exact sub_eq_zero.mp (norm_eq_zero.mp hnorm)

/-- Exact original prescribed-tail uniqueness in the subcritical sector.
No shooting uniqueness, arbitrary successful-center uniqueness or all-ground
symmetry/existence is concluded. -/
theorem ground_eq_ae_subcritical_of_tailCoefficient_eq {params : Parameters}
    {u1 u2 : Profile params.N} (hu1 : IsGroundState params u1) (hu2 : IsGroundState params u2)
    (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w1 : TfcTf000.RadialBoundary.WeakRadialWitness u1) (w2 : TfcTf000.RadialBoundary.WeakRadialWitness u2)
    (hp2 : params.p < 2) (theta1 theta2 : UnitSphere params.N)
    (hell : tailCoefficient params u1 = tailCoefficient params u2) :
    u1 =ᵐ[lebesgue params.N] u2 := by
  obtain ⟨R, hR, hsame⟩ := ground_ray_eqOn_tail_of_tailCoefficient_eq hu1 hu2 hN ha w1 w2 hp2 theta1 theta2 hell
  let r : ℝ := R + 1
  have hr : 0 < r := by dsimp only [r]; linarith
  have hrR : R < r := by dsimp only [r]; linarith
  have hval : rayPotential params u1 theta1 r = rayPotential params u2 theta2 r := hsame hrR.le
  have hevent : rayPotential params u1 theta1 =ᶠ[𝓝 r] rayPotential params u2 theta2 := by
    filter_upwards [Ioi_mem_nhds hrR] with s hs
    exact hsame (mem_Ioi.mp hs).le
  have hd : deriv (rayPotential params u1 theta1) r = deriv (rayPotential params u2 theta2) r := hevent.deriv_eq
  have ht0 : 0 < rayPotential params u1 theta1 r := hu1.isSolution.potential_pos hu1.isAdmissible _
  have ht : sourceLevel params < rayPotential params u1 theta1 r := by
    simpa only [sourceLevel, if_pos hp2] using ht0
  have ht1 : rayPotential params u1 theta1 r < potential params u1 0 := ground_potential_center_gt hu1 hN ha w1 theta1 hr
  have ht2 : rayPotential params u1 theta1 r < potential params u2 0 := by
    rw [hval]
    exact ground_potential_center_gt hu2 hN ha w2 theta2 hr
  have hleft1 := ground_inverseRadius_left hu1 hN ha w1 theta1 hr.le
  have hleft2 : inverseRadius params u2 theta2 (rayPotential params u1 theta1 r) = r := by
    rw [hval]
    exact ground_inverseRadius_left hu2 hN ha w2 theta2 hr.le
  have hspeed : inverseSpeed params u1 theta1 (rayPotential params u1 theta1 r) =
      inverseSpeed params u2 theta2 (rayPotential params u1 theta1 r) := by
    change -deriv (rayPotential params u1 theta1) (inverseRadius params u1 theta1 (rayPotential params u1 theta1 r)) =
      -deriv (rayPotential params u2 theta2) (inverseRadius params u2 theta2 (rayPotential params u1 theta1 r))
    rw [hleft1, hleft2, hd]
  have hstate : inverseState params u1 theta1 (rayPotential params u1 theta1 r) =
      inverseState params u2 theta2 (rayPotential params u1 theta1 r) := by
    apply Prod.ext
    · change inverseRadius params u1 theta1 (rayPotential params u1 theta1 r) =
        inverseRadius params u2 theta2 (rayPotential params u1 theta1 r)
      rw [hleft1, hleft2]
    · change deriv (inverseRadius params u1 theta1) (rayPotential params u1 theta1 r) =
        deriv (inverseRadius params u2 theta2) (rayPotential params u1 theta1 r)
      rw [(ground_inverseRadius_hasDerivAt hu1 hN ha w1 theta1 ht0 ht1).deriv,
        (ground_inverseRadius_hasDerivAt hu2 hN ha w2 theta2 ht0 ht2).deriv, hspeed]
  exact ground_eq_ae_of_interior_data hu1 hu2 hN ha w1 w2 theta1 theta2 ht ht1 ht2 hstate

end TfcTf000.NewtonTailUniqueness
