import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.LinearAlgebra.Trace
import Conjectures.Goldbach.RedTeamAHeckeProgressionMoments.M06

-- Adapted from AxiomMath/RamanujanPetersson 370925d38490a88e5e8c302ea3a9086279eb8f2b.
-- Upstream material released under Apache-2.0, https://www.apache.org/licenses/LICENSE-2.0.
-- Modified for the pinned Mathlib, with selected proofs revised and source modules combined.

-- RamanujanPetersson.Modular.ES.ES.DeltaAxis
section
noncomputable section
namespace RamanujanPetersson
open ModularForm UpperHalfPlane Complex
open scoped MatrixGroups
def axisPt (s : ℝ) (hs : 0 < s) : ℍ := ⟨Complex.I * s, by simpa using hs⟩
theorem disc_S (z : ℍ) : discriminant (ModularGroup.S • z) = (z : ℂ) ^ 12 * discriminant z := by
  have e : discriminant (ModularGroup.S • z) * (z : ℂ) ^ (-12 : ℤ) = discriminant z := by
    have := congrFun discriminant_S_invariant z
    rw [ModularForm.SL_slash_def] at this
    simpa using this
  have hz : (z : ℂ) ≠ 0 := z.ne_zero
  have h : (z : ℂ) ^ (-12 : ℤ) * (z : ℂ) ^ 12 = 1 := by
    rw [← zpow_natCast, ← zpow_add₀ hz]; simp
  calc discriminant (ModularGroup.S • z)
      = discriminant (ModularGroup.S • z) * ((z : ℂ) ^ (-12 : ℤ) * (z : ℂ) ^ 12) := by
        rw [h, mul_one]
    _ = (discriminant (ModularGroup.S • z) * (z : ℂ) ^ (-12 : ℤ)) * (z : ℂ) ^ 12 := by ring
    _ = _ := by rw [e]; ring
def Dr (s : ℝ) : ℝ :=
  Real.exp (-(2 * Real.pi * s)) * ∏' n : ℕ, (1 - Real.exp (-(2 * Real.pi * s)) ^ (n + 1)) ^ 24
theorem qParam_axis (s : ℝ) (hs : 0 < s) :
    Function.Periodic.qParam 1 ((axisPt s hs : ℍ) : ℂ) = (Real.exp (-(2 * Real.pi * s)) : ℂ) := by
  simp only [Function.Periodic.qParam, axisPt]
  rw [Complex.ofReal_exp]
  congr 1
  push_cast
  simp only [div_one]
  ring_nf
  simp [Complex.I_sq]
theorem disc_axis (s : ℝ) (hs : 0 < s) : discriminant (axisPt s hs) = (Dr s : ℂ) := by
  rw [discriminant_eq_q_prod, qParam_axis]
  unfold Dr
  push_cast
  congr 1
  have hemb : Topology.IsClosedEmbedding (⇑Complex.ofRealHom) :=
    Complex.isometry_ofReal.isClosedEmbedding
  have := Topology.IsClosedEmbedding.map_tprod (L := .unconditional ℕ) (g := Complex.ofRealHom)
    (fun n : ℕ => (1 - Real.exp (-(2 * Real.pi * s)) ^ (n + 1)) ^ 24) hemb
  simp only [Complex.ofRealHom_eq_coe] at this
  rw [this]
  refine tprod_congr fun n => ?_
  simp only [eta_q, qParam_axis]
  push_cast
  rfl
theorem Dr_pos (s : ℝ) (hs : 0 < s) : 0 < Dr s := by
  have hne : Dr s ≠ 0 := by
    intro h
    have := discriminant_ne_zero (axisPt s hs)
    rw [disc_axis, h] at this
    simp at this
  have hnn : 0 ≤ Dr s := by
    unfold Dr
    refine mul_nonneg (Real.exp_pos _).le (tprod_nonneg fun n => ?_)
    exact Even.pow_nonneg (by decide) _
  exact lt_of_le_of_ne hnn (Ne.symm hne)
theorem Dr_inv (s : ℝ) (hs : 0 < s) : Dr (1 / s) = s ^ 12 * Dr s := by
  have h := disc_S (axisPt s hs)
  have e : ModularGroup.S • axisPt s hs = axisPt (1 / s) (by positivity) := by
    apply UpperHalfPlane.ext
    rw [UpperHalfPlane.modular_S_smul]
    simp only [axisPt, UpperHalfPlane.coe_mk]
    have : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
    push_cast
    field_simp
    simp [Complex.I_sq]
  rw [e, disc_axis, disc_axis] at h
  have h2 : ((axisPt s hs : ℍ) : ℂ) ^ 12 = (s : ℂ) ^ 12 := by
    simp only [axisPt, UpperHalfPlane.coe_mk]
    rw [mul_pow]
    have : Complex.I ^ 12 = 1 := by
      rw [show (12 : ℕ) = 2 * 6 by rfl, pow_mul, Complex.I_sq]; norm_num
    rw [this, one_mul]
  rw [h2] at h
  exact_mod_cast h
end RamanujanPetersson
end
end

-- RamanujanPetersson.Modular.ES.ES.AxisIntegral
section
noncomputable section
namespace RamanujanPetersson
open MeasureTheory Set
theorem integrableOn_exp_pow (r : ℝ) (hr : 0 < r) (k : ℕ) :
    IntegrableOn (fun u : ℝ => u ^ k * Real.exp (-(r * u))) (Ioi 0) := by
  have := integrableOn_rpow_mul_exp_neg_mul_rpow (s := (k : ℝ)) (p := 1) (b := r)
    (by have : (0 : ℝ) ≤ k := by positivity
        linarith) one_pos hr
  refine this.congr_fun (fun u _ => ?_) measurableSet_Ioi
  simp [Real.rpow_natCast]
theorem integral_exp_pow (r : ℝ) (hr : 0 < r) (k : ℕ) :
    ∫ u in Ioi (0 : ℝ), u ^ k * Real.exp (-(r * u)) = (k.factorial : ℝ) / r ^ (k + 1) := by
  have := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := (k : ℝ) + 1) (r := r) (by positivity) hr
  simp only [add_sub_cancel_right, Real.rpow_natCast] at this
  have hg : Real.Gamma ((k : ℝ) + 1) = k.factorial := by
    exact_mod_cast Real.Gamma_nat_eq_factorial k
  rw [this, hg, show ((k : ℝ) + 1) = ((k + 1 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast,
    one_div, inv_pow]
  ring
theorem shift_image (t : ℝ) : (fun u : ℝ => u + t) '' Ioi 0 = Ioi t := by
  ext x; constructor
  · rintro ⟨u, hu, rfl⟩; simpa using hu
  · intro hx; exact ⟨x - t, by simpa using hx, by ring⟩
theorem hasDerivWithin_shift (t : ℝ) :
    ∀ x ∈ Ioi (0 : ℝ), HasDerivWithinAt (fun u : ℝ => u + t) 1 (Ioi 0) x :=
  fun x _ => ((hasDerivAt_id' x).add_const t).hasDerivWithinAt
theorem integrableOn_shift_exp_pow (r : ℝ) (hr : 0 < r) (k : ℕ) (t : ℝ) :
    IntegrableOn (fun s : ℝ => (s - t) ^ k * Real.exp (-(r * s))) (Ioi t) := by
  rw [← shift_image t,
    integrableOn_image_iff_integrableOn_abs_deriv_smul (f := fun u : ℝ => u + t)
      (f' := fun _ => 1) measurableSet_Ioi (hasDerivWithin_shift t)
      (fun x _ y _ h => by simpa using h)]
  have := (integrableOn_exp_pow r hr k).mul_const (Real.exp (-(r * t)))
  refine IntegrableOn.congr_fun this (fun u _ => ?_) measurableSet_Ioi
  simp only [abs_one, smul_eq_mul, add_sub_cancel_right]
  rw [mul_assoc, ← Real.exp_add, show -(r * u) + -(r * t) = -(r * (u + t)) by ring, one_mul]
theorem integral_shift_exp_pow (r : ℝ) (hr : 0 < r) (k : ℕ) (t : ℝ) :
    ∫ s in Ioi t, (s - t) ^ k * Real.exp (-(r * s)) =
      Real.exp (-(r * t)) * ((k.factorial : ℝ) / r ^ (k + 1)) := by
  rw [← shift_image t,
    integral_image_eq_integral_abs_deriv_smul (f := fun u : ℝ => u + t) (f' := fun _ => 1)
      measurableSet_Ioi (hasDerivWithin_shift t)
      (fun x _ y _ h => by simpa using h)]
  simp only [abs_one, smul_eq_mul, add_sub_cancel_right]
  rw [← integral_exp_pow r hr k, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi (fun u _ => ?_)
  rw [show -(r * (u + t)) = -(r * u) + -(r * t) by ring, Real.exp_add]
  ring
end RamanujanPetersson
end
end

-- RamanujanPetersson.Modular.ES.ES.AxisSeries
section
noncomputable section
namespace RamanujanPetersson
open ModularForm UpperHalfPlane Complex MeasureTheory Set
def tr (m : ℕ) : ℝ := (tau m).re
theorem tau_eq_tr (m : ℕ) : tau m = (tr m : ℂ) := by
  apply Complex.ext
  · simp [tr]
  · simp [tau_im_eq_zero]
theorem hasSum_Dr (s : ℝ) (hs : 0 < s) :
    HasSum (fun m : ℕ => tr m * Real.exp (-(2 * Real.pi * m * s))) (Dr s) := by
  have h := ModularForm.hasSum_qExpansion (f := CuspForm.discriminant) one_pos
    one_mem_strictPeriods_SL (axisPt s hs)
  rw [CuspForm.coe_discriminant, disc_axis, qParam_axis] at h
  have h2 := Complex.hasSum_re h
  have e : (fun m : ℕ => tr m * Real.exp (-(2 * Real.pi * m * s))) = fun m : ℕ =>
      ((PowerSeries.coeff m (qExpansion 1 discriminant)) *
        (Real.exp (-(2 * Real.pi * s)) : ℂ) ^ m).re := by
    funext m
    have : (tau m * (Real.exp (-(2 * Real.pi * s)) : ℂ) ^ m).re =
        tr m * Real.exp (-(2 * Real.pi * s)) ^ m := by
      rw [tau_eq_tr, ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
    rw [← Real.exp_nat_mul] at this
    rw [show -(2 * Real.pi * m * s) = m * -(2 * Real.pi * s) by ring, ← this]
    rfl
  rw [e, ← Complex.ofReal_re (Dr s)]
  exact h2
theorem summable_pow_exp (k : ℕ) {c : ℝ} (hc : 0 < c) :
    Summable (fun m : ℕ => (m : ℝ) ^ k * Real.exp (-(c * m))) := by
  have := summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) k (r := Real.exp (-c)) (by
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    simpa using Real.exp_lt_exp.mpr (show -c < 0 by linarith))
  refine this.congr fun m => ?_
  rw [← Real.exp_nat_mul]
  congr 2
  ring
theorem continuousOn_Dr : ContinuousOn Dr (Ioi 0) := by
  obtain ⟨C, hCpos', hC⟩ := tau_bound
  intro s hs
  have hs' : 0 < s := hs
  have hopen : Ioi (s / 2) ∈ nhds s := Ioi_mem_nhds (by linarith)
  have hcont : ContinuousOn (fun x : ℝ => ∑' m : ℕ, tr m * Real.exp (-(2 * Real.pi * m * x)))
      (Ioi (s / 2)) := by
    refine continuousOn_tsum (u := fun m : ℕ => C * ((m : ℝ) ^ 12 * Real.exp (-(Real.pi * s * m))))
      (fun m => by fun_prop) ?_ ?_
    · exact (summable_pow_exp 12 (by positivity)).mul_left C
    · intro m x hx
      have hx' : s / 2 < x := hx
      rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
      have h1 : ‖tr m‖ ≤ C * (m : ℝ) ^ 12 := by
        have := hC m
        rwa [tau_eq_tr, Complex.norm_real] at this
      calc ‖tr m‖ * Real.exp (-(2 * Real.pi * m * x))
          ≤ (C * (m : ℝ) ^ 12) * Real.exp (-(Real.pi * s * m)) := by
            refine mul_le_mul h1 (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le
              (mul_nonneg hCpos'.le (by positivity))
            nlinarith [Real.pi_pos,
              mul_nonneg (Nat.cast_nonneg m : (0 : ℝ) ≤ m) (sub_nonneg.mpr hx'.le),
              mul_nonneg Real.pi_pos.le
                (mul_nonneg (Nat.cast_nonneg m : (0 : ℝ) ≤ m) (sub_nonneg.mpr hx'.le))]
        _ = _ := by ring
  have heq : ∀ x ∈ Ioi (s / 2), Dr x = ∑' m : ℕ, tr m * Real.exp (-(2 * Real.pi * m * x)) := by
    intro x hx
    exact (hasSum_Dr x (by have : s / 2 < x := hx; linarith)).tsum_eq.symm
  exact (hcont.congr heq).continuousAt hopen |>.continuousWithinAt
theorem Dr_le : ∃ B : ℝ, 0 < B ∧ ∀ s : ℝ, 1 ≤ s → Dr s ≤ B * Real.exp (-(2 * Real.pi * s)) := by
  obtain ⟨C, hCpos, hC⟩ := tau_bound
  have hsum : Summable (fun m : ℕ => C * ((m : ℝ) ^ 12 * Real.exp (-(2 * Real.pi * (m - 1))))) := by
    have := (summable_pow_exp 12 (c := 2 * Real.pi) (by positivity)).mul_left
      (C * Real.exp (2 * Real.pi))
    refine this.congr fun m => ?_
    rw [show -(2 * Real.pi * ((m : ℝ) - 1)) = -(2 * Real.pi * m) + 2 * Real.pi by ring,
      Real.exp_add]
    ring
  refine ⟨∑' m : ℕ, C * ((m : ℝ) ^ 12 * Real.exp (-(2 * Real.pi * (m - 1)))) + 1, ?_,
    fun s hs => ?_⟩
  · have : 0 ≤ ∑' m : ℕ, C * ((m : ℝ) ^ 12 * Real.exp (-(2 * Real.pi * (m - 1)))) :=
      tsum_nonneg fun m => by positivity
    linarith
  have hs0 : 0 < s := by linarith
  have hg : HasSum (fun m : ℕ => Real.exp (-(2 * Real.pi * s)) *
      (C * ((m : ℝ) ^ 12 * Real.exp (-(2 * Real.pi * (m - 1)))))) (Real.exp (-(2 * Real.pi * s)) *
      ∑' m : ℕ, C * ((m : ℝ) ^ 12 * Real.exp (-(2 * Real.pi * (m - 1))))) := hsum.hasSum.mul_left _
  have key := HasSum.norm_le_of_bounded (hasSum_Dr s hs0) hg (fun m => by
    rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
    have h1 : ‖tr m‖ ≤ C * (m : ℝ) ^ 12 := by
      have := hC m
      rwa [tau_eq_tr, Complex.norm_real] at this
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp [tr, tau_zero]
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
    calc ‖tr m‖ * Real.exp (-(2 * Real.pi * m * s))
        ≤ (C * (m : ℝ) ^ 12) *
            (Real.exp (-(2 * Real.pi * s)) * Real.exp (-(2 * Real.pi * (m - 1)))) := by
          gcongr
          rw [← Real.exp_add]
          apply Real.exp_le_exp.mpr
          nlinarith [mul_nonneg (mul_nonneg Real.pi_pos.le (sub_nonneg.mpr hm1))
            (sub_nonneg.mpr hs)]
      _ = _ := by ring)
  rw [Real.norm_of_nonneg (Dr_pos s hs0).le] at key
  have hB : 0 ≤ ∑' m : ℕ, C * ((m : ℝ) ^ 12 * Real.exp (-(2 * Real.pi * (m - 1)))) :=
    tsum_nonneg fun m => by positivity
  nlinarith [Real.exp_pos (-(2 * Real.pi * s))]
end RamanujanPetersson
end
end

-- RamanujanPetersson.Modular.ES.ES.AxisInt
section
noncomputable section
namespace RamanujanPetersson
open MeasureTheory Set
theorem aesm_Dr_mul_pow (j : ℕ) (S : Set ℝ) (hS : S ⊆ Ioi 0) (hm : MeasurableSet S) :
    AEStronglyMeasurable (fun s : ℝ => s ^ j * Dr s) (volume.restrict S) := by
  have : ContinuousOn (fun s : ℝ => s ^ j * Dr s) S :=
    (continuousOn_id.pow j).mul (continuousOn_Dr.mono hS)
  exact this.aestronglyMeasurable hm
theorem integrableOn_Ioi_one (j : ℕ) : IntegrableOn (fun s : ℝ => s ^ j * Dr s) (Ioi 1) := by
  obtain ⟨B, hB, hle⟩ := Dr_le
  have hg : IntegrableOn (fun s : ℝ => B * (s ^ j * Real.exp (-(2 * Real.pi * s)))) (Ioi 1) :=
    ((integrableOn_exp_pow (2 * Real.pi) (by positivity) j).mono_set
      (Ioi_subset_Ioi zero_le_one)).const_mul B
  refine Integrable.mono' hg
    (aesm_Dr_mul_pow j (Ioi 1) (Ioi_subset_Ioi zero_le_one) measurableSet_Ioi) ?_
  refine (ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall fun s hs => ?_)
  have hs1 : (1 : ℝ) ≤ s := le_of_lt hs
  have hs0 : 0 < s := by linarith
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (pow_nonneg hs0.le _) (Dr_pos s hs0).le)]
  calc s ^ j * Dr s ≤ s ^ j * (B * Real.exp (-(2 * Real.pi * s))) :=
        mul_le_mul_of_nonneg_left (hle s hs1) (pow_nonneg hs0.le _)
    _ = _ := by ring
theorem integrableOn_Dr_shift (t : ℝ) (ht : 0 < t) (k : ℕ) :
    IntegrableOn (fun s : ℝ => Dr s * (s - t) ^ k) (Ioi t) := by
  set T := max t 1 with hT
  have hT1 : (1 : ℝ) ≤ T := le_max_right _ _
  have hA : IntegrableOn (fun s : ℝ => Dr s * (s - t) ^ k) (Ioc t T) := by
    have hsub : Icc t T ⊆ Ioi (0 : ℝ) := fun _ hs => ht.trans_le (mem_Icc.mp hs).1
    have hc : ContinuousOn (fun s : ℝ => Dr s * (s - t) ^ k) (Icc t T) :=
      (continuousOn_Dr.mono hsub).mul
        ((continuousOn_id.sub continuousOn_const).pow k)
    exact (hc.integrableOn_Icc).mono_set Ioc_subset_Icc_self
  have hB : IntegrableOn (fun s : ℝ => Dr s * (s - t) ^ k) (Ioi T) := by
    obtain ⟨B, hB, hle⟩ := Dr_le
    have hg : IntegrableOn (fun s : ℝ => B * (s ^ k * Real.exp (-(2 * Real.pi * s)))) (Ioi T) :=
      ((integrableOn_exp_pow (2 * Real.pi) (by positivity) k).mono_set
        (Ioi_subset_Ioi (by linarith))).const_mul B
    have hm : AEStronglyMeasurable (fun s : ℝ => Dr s * (s - t) ^ k) (volume.restrict (Ioi T)) := by
      have : ContinuousOn (fun s : ℝ => Dr s * (s - t) ^ k) (Ioi T) :=
        (continuousOn_Dr.mono (Ioi_subset_Ioi (by linarith))).mul
          ((continuousOn_id.sub continuousOn_const).pow k)
      exact this.aestronglyMeasurable measurableSet_Ioi
    refine Integrable.mono' hg hm ?_
    refine (ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall fun s hs => ?_)
    have hsT : T < s := hs
    have hs0 : 0 < s := by linarith
    have hts : t < s := lt_of_le_of_lt (le_max_left _ _) hsT
    have hs1 : (1 : ℝ) ≤ s := by linarith
    rw [norm_mul, Real.norm_of_nonneg (Dr_pos s hs0).le, Real.norm_eq_abs, abs_of_nonneg
      (pow_nonneg (by linarith) _)]
    calc Dr s * (s - t) ^ k ≤ (B * Real.exp (-(2 * Real.pi * s))) * s ^ k :=
          mul_le_mul (hle s hs1) (pow_le_pow_left₀ (by linarith) (by linarith) k)
            (pow_nonneg (by linarith) _) (by positivity)
      _ = _ := by ring
  have := hA.union hB
  rw [Ioc_union_Ioi_eq_Ioi (le_max_left _ _)] at this
  exact this
theorem tr_zero : tr 0 = 0 := by simp [tr, tau_zero]
theorem integral_Dr_shift (t : ℝ) (ht : 0 < t) (k : ℕ) :
    ∫ s in Ioi t, Dr s * (s - t) ^ k =
      ∑' m : ℕ, tr m * (Real.exp (-(2 * Real.pi * m * t)) *
        ((k.factorial : ℝ) / (2 * Real.pi * m) ^ (k + 1))) := by
  obtain ⟨C, hCpos, hC⟩ := tau_bound
  set F : ℕ → ℝ → ℝ := fun m s => tr m * Real.exp (-(2 * Real.pi * m * s)) * (s - t) ^ k with hF
  have hr : ∀ m : ℕ, 0 < m → 0 < 2 * Real.pi * m := fun m hm => by
    have : (0 : ℝ) < m := by exact_mod_cast hm
    positivity
  have hint : ∀ m, Integrable (F m) (volume.restrict (Ioi t)) := by
    intro m
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp [hF, tr_zero]
    have := (integrableOn_shift_exp_pow (2 * Real.pi * m) (hr m hm) k t).const_mul (tr m)
    refine IntegrableOn.congr_fun this (fun s _ => ?_) measurableSet_Ioi
    simp only [hF]; ring
  have hnorm : ∀ m, ∫ s in Ioi t, ‖F m s‖ = |tr m| * (Real.exp (-(2 * Real.pi * m * t)) *
        ((k.factorial : ℝ) / (2 * Real.pi * m) ^ (k + 1))) := by
    intro m
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp [hF, tr_zero]
    rw [← integral_shift_exp_pow (2 * Real.pi * m) (hr m hm) k t, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi (fun s hs => ?_)
    have hs' : t < s := hs
    simp only [hF, norm_mul, Real.norm_eq_abs, abs_of_nonneg (Real.exp_pos _).le,
      abs_of_nonneg (pow_nonneg (sub_nonneg.mpr hs'.le) k)]
    ring
  have hsum : Summable (fun m => ∫ s in Ioi t, ‖F m s‖) := by
    simp only [hnorm]
    refine Summable.of_nonneg_of_le (fun m => ?_) (fun m => ?_)
      ((summable_pow_exp 12 (c := 2 * Real.pi * t) (by positivity)).mul_left (C * k.factorial))
    · positivity
    · rcases Nat.eq_zero_or_pos m with rfl | hm
      · simp [tr_zero]
      have h1 : |tr m| ≤ C * (m : ℝ) ^ 12 := by
        have := hC m
        rwa [tau_eq_tr, Complex.norm_real, Real.norm_eq_abs] at this
      have hm1 : (1 : ℝ) ≤ 2 * Real.pi * m := by
        have : (1 : ℝ) ≤ m := by exact_mod_cast hm
        nlinarith [Real.pi_gt_three]
      have h2 : (k.factorial : ℝ) / (2 * Real.pi * m) ^ (k + 1) ≤ k.factorial := by
        rw [div_le_iff₀ (by positivity)]
        nlinarith [one_le_pow₀ (n := k + 1) hm1, (Nat.cast_nonneg k.factorial : (0 : ℝ) ≤ _)]
      calc |tr m| * (Real.exp (-(2 * Real.pi * m * t)) *
            ((k.factorial : ℝ) / (2 * Real.pi * m) ^ (k + 1)))
          ≤ (C * (m : ℝ) ^ 12) * (Real.exp (-(2 * Real.pi * m * t)) * k.factorial) := by
            gcongr
        _ = C * k.factorial * ((m : ℝ) ^ 12 * Real.exp (-(2 * Real.pi * t * m))) := by
            rw [show -(2 * Real.pi * m * t) = -(2 * Real.pi * t * m) by ring]; ring
  have := integral_tsum_of_summable_integral_norm hint hsum
  have hL : ∫ s in Ioi t, Dr s * (s - t) ^ k = ∫ s in Ioi t, ∑' m, F m s := by
    refine setIntegral_congr_fun measurableSet_Ioi (fun s hs => ?_)
    have hs' : t < s := hs
    have hs0 : 0 < s := lt_trans ht hs'
    simp only [hF]
    rw [tsum_mul_right, (hasSum_Dr s hs0).tsum_eq]
  rw [hL, ← this]
  refine tsum_congr fun m => ?_
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [hF, tr_zero]
  rw [show ∫ s in Ioi t, F m s =
      tr m * ∫ s in Ioi t, (s - t) ^ k * Real.exp (-(2 * Real.pi * m * s)) by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi (fun s _ => ?_)
    simp only [hF]; ring]
  rw [integral_shift_exp_pow (2 * Real.pi * m) (hr m hm) k t]
def Er (t : ℝ) : ℝ := ∑' m : ℕ, tr m * ((m : ℝ) ^ 11)⁻¹ * Real.exp (-(2 * Real.pi * m * t))
theorem etilde_axis (t : ℝ) : etilde (Complex.I * t) = (Er t : ℂ) := by
  unfold etilde Er
  rw [Complex.ofReal_tsum]
  refine tsum_congr fun m => ?_
  unfold eterm
  rw [tau_eq_tr]
  have : Complex.exp (2 * Real.pi * Complex.I * m * (Complex.I * t)) =
      (Real.exp (-(2 * Real.pi * m * t)) : ℂ) := by
    rw [Complex.ofReal_exp]
    congr 1
    push_cast
    ring_nf
    simp [Complex.I_sq]
  rw [this]
  push_cast
  rw [zpow_neg, zpow_ofNat]
theorem integral_Dr_shift_ten (t : ℝ) (ht : 0 < t) :
    ∫ s in Ioi t, Dr s * (s - t) ^ 10 = ((10 : ℕ).factorial / (2 * Real.pi) ^ 11) * Er t := by
  rw [integral_Dr_shift t ht 10, Er, ← tsum_mul_left]
  refine tsum_congr fun m => ?_
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [tr_zero]
  have : (0 : ℝ) < m := by exact_mod_cast hm
  rw [mul_pow]
  field_simp
  ring
end RamanujanPetersson
end
end

-- RamanujanPetersson.Modular.ES.ES.AxisInv
section
noncomputable section
namespace RamanujanPetersson
open MeasureTheory Set
theorem inv_image_Ioi (a : ℝ) (ha : 0 < a) : (fun u : ℝ => u⁻¹) '' Ioi a = Ioo 0 a⁻¹ := by
  ext x; constructor
  · rintro ⟨u, hu, rfl⟩
    have hu' : a < u := hu
    have : 0 < u := lt_trans ha hu'
    exact ⟨inv_pos.mpr this, (inv_lt_inv₀ this ha).mpr hu'⟩
  · rintro ⟨h0, h1⟩
    refine ⟨x⁻¹, ?_, inv_inv x⟩
    change a < x⁻¹
    rw [lt_inv_comm₀ ha h0]; exact h1
theorem hasDerivWithin_inv (a : ℝ) (ha : 0 < a) :
    ∀ u ∈ Ioi a, HasDerivWithinAt (fun u : ℝ => u⁻¹) (-(u ^ 2)⁻¹) (Ioi a) u := by
  intro u hu
  have : u ≠ 0 := (lt_trans ha hu).ne'
  exact (hasDerivAt_inv this).hasDerivWithinAt
theorem injOn_inv (a : ℝ) : InjOn (fun u : ℝ => u⁻¹) (Ioi a) := fun _x _ _y _ h => inv_injective h
theorem integrableOn_inv_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (a : ℝ)
    (ha : 0 < a) (h : ℝ → E) :
    IntegrableOn h (Ioo 0 a⁻¹) ↔ IntegrableOn (fun u : ℝ => (u ^ 2)⁻¹ • h u⁻¹) (Ioi a) := by
  rw [← inv_image_Ioi a ha,
    integrableOn_image_iff_integrableOn_abs_deriv_smul (f := fun u : ℝ => u⁻¹)
      (f' := fun u => -(u ^ 2)⁻¹) measurableSet_Ioi (hasDerivWithin_inv a ha) (injOn_inv a) h]
  refine integrableOn_congr_fun (fun u _ => ?_) measurableSet_Ioi
  simp only [abs_neg, abs_of_nonneg (inv_nonneg.mpr (sq_nonneg u))]
theorem integral_inv_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (a : ℝ) (ha : 0 < a)
    (h : ℝ → E) :
    ∫ s in Ioo 0 a⁻¹, h s = ∫ u in Ioi a, (u ^ 2)⁻¹ • h u⁻¹ := by
  rw [← inv_image_Ioi a ha,
    integral_image_eq_integral_abs_deriv_smul (f := fun u : ℝ => u⁻¹)
      (f' := fun u => -(u ^ 2)⁻¹) measurableSet_Ioi (hasDerivWithin_inv a ha) (injOn_inv a) h]
  refine setIntegral_congr_fun measurableSet_Ioi (fun u _ => ?_)
  simp only [abs_neg, abs_of_nonneg (inv_nonneg.mpr (sq_nonneg u))]
end RamanujanPetersson
end
end

-- RamanujanPetersson.Modular.ES.ES.AxisMain
section
noncomputable section
namespace RamanujanPetersson
open MeasureTheory Set
theorem integrand_inv (t u : ℝ) (ht : 0 < t) (hu : 0 < u) :
    (u ^ 2)⁻¹ • (Dr u⁻¹ * (u⁻¹ - t) ^ 10) = t ^ 10 * (Dr u * (u - t⁻¹) ^ 10) := by
  have h := Dr_inv u hu
  rw [one_div] at h
  rw [h, smul_eq_mul]
  have hu0 : u ≠ 0 := hu.ne'
  have ht0 : t ≠ 0 := ht.ne'
  field_simp
  ring
theorem integrableOn_Dr_Ioo (t : ℝ) (ht : 0 < t) :
    IntegrableOn (fun s : ℝ => Dr s * (s - t) ^ 10) (Ioo 0 t) := by
  have ha : 0 < t⁻¹ := inv_pos.mpr ht
  have := (integrableOn_inv_iff t⁻¹ ha (fun s : ℝ => Dr s * (s - t) ^ 10)).mpr ?_
  · rwa [inv_inv] at this
  · have h2 := (integrableOn_Dr_shift t⁻¹ ha 10).const_mul (t ^ 10)
    refine IntegrableOn.congr_fun h2 (fun u hu => ?_) measurableSet_Ioi
    have hu' : 0 < u := lt_trans ha hu
    exact (integrand_inv t u ht hu').symm
theorem integral_Dr_total (t : ℝ) (ht : 0 < t) :
    ∫ s in Ioi 0, Dr s * (s - t) ^ 10 =
      ((10 : ℕ).factorial / (2 * Real.pi) ^ 11) * (Er t + t ^ 10 * Er t⁻¹) := by
  have ha : 0 < t⁻¹ := inv_pos.mpr ht
  have hIoc : IntegrableOn (fun s : ℝ => Dr s * (s - t) ^ 10) (Ioc 0 t) :=
    (integrableOn_Ioc_iff_integrableOn_Ioo eNorm_ne_top).mpr (integrableOn_Dr_Ioo t ht)
  have hsplit : ∫ s in Ioi 0, Dr s * (s - t) ^ 10 =
      (∫ s in Ioc 0 t, Dr s * (s - t) ^ 10) + ∫ s in Ioi t, Dr s * (s - t) ^ 10 := by
    rw [← Ioc_union_Ioi_eq_Ioi ht.le]
    exact setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi hIoc
      (integrableOn_Dr_shift t ht 10)
  have h2 : ∫ s in Ioc 0 t, Dr s * (s - t) ^ 10 =
      t ^ 10 * ∫ u in Ioi t⁻¹, Dr u * (u - t⁻¹) ^ 10 := by
    rw [integral_Ioc_eq_integral_Ioo]
    have := integral_inv_eq t⁻¹ ha (fun s : ℝ => Dr s * (s - t) ^ 10)
    rw [inv_inv] at this
    rw [this, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi (fun u hu => ?_)
    exact integrand_inv t u ht (lt_trans ha hu)
  rw [hsplit, h2, integral_Dr_shift_ten t ht, integral_Dr_shift_ten t⁻¹ ha]
  ring
theorem integrableOn_Ioi_zero (j : ℕ) (hj : j ≤ 10) :
    IntegrableOn (fun s : ℝ => s ^ j * Dr s) (Ioi 0) := by
  have h1 : IntegrableOn (fun s : ℝ => s ^ j * Dr s) (Ioo 0 (1 : ℝ)⁻¹) := by
    rw [integrableOn_inv_iff 1 one_pos]
    refine (integrableOn_Ioi_one (10 - j)).congr_fun (fun u hu => ?_) measurableSet_Ioi
    have hu' : 0 < u := lt_trans one_pos hu
    have h := Dr_inv u hu'
    rw [one_div] at h
    simp only [smul_eq_mul, h]
    have hu0 : u ≠ 0 := hu'.ne'
    have e : (u ^ 2)⁻¹ * (u⁻¹) ^ j * u ^ 12 = u ^ (10 - j) := by
      have h12 : u ^ 12 = u ^ (10 - j) * u ^ j * u ^ 2 := by
        rw [← pow_add, ← pow_add]; congr 1; omega
      rw [h12, inv_pow]; field_simp
    calc u ^ (10 - j) * Dr u = ((u ^ 2)⁻¹ * (u⁻¹) ^ j * u ^ 12) * Dr u := by rw [e]
      _ = _ := by ring
  rw [inv_one] at h1
  have h2 : IntegrableOn (fun s : ℝ => s ^ j * Dr s) (Ioc 0 1) :=
    (integrableOn_Ioc_iff_integrableOn_Ioo eNorm_ne_top).mpr h1
  have := h2.union (integrableOn_Ioi_one j)
  rwa [Ioc_union_Ioi_eq_Ioi zero_le_one] at this
theorem phase_alg (j : ℕ) (hj : j ≤ 10) (t : ℂ) :
    -(-Complex.I) ^ j * (Complex.I * t) ^ (10 - j) = (-t) ^ (10 - j) := by
  obtain ⟨m, hm⟩ : ∃ m, 10 - j = m := ⟨_, rfl⟩
  rw [hm]
  have hjm : j + m = 10 := by omega
  have h1 : ((-1 : ℂ) ^ j) * (-1) ^ m = 1 := by rw [← pow_add, hjm]; norm_num
  have h2 : ((-1 : ℂ) ^ j) * (-1) ^ j = 1 := by rw [← mul_pow]; norm_num
  have h3 : (-1 : ℂ) ^ m = (-1) ^ j := by
    calc (-1 : ℂ) ^ m = (-1) ^ m * ((-1) ^ j * (-1) ^ j) := by rw [h2, mul_one]
      _ = ((-1) ^ j * (-1) ^ m) * (-1) ^ j := by ring
      _ = _ := by rw [h1, one_mul]
  have hI : Complex.I ^ j * Complex.I ^ m = -1 := by
    rw [← pow_add, hjm, show (10 : ℕ) = 2 * 5 by rfl, pow_mul, Complex.I_sq]; norm_num
  rw [neg_pow Complex.I, neg_pow t, mul_pow, h3]
  linear_combination (-(((-1 : ℂ) ^ j) * t ^ m)) * hI
end RamanujanPetersson
end
end

-- RamanujanPetersson.Modular.ES.ES.AxisMoments
section
noncomputable section
namespace RamanujanPetersson
open MeasureTheory Set
def Mom (j : ℕ) : ℝ := ∫ s in Ioi 0, s ^ j * Dr s
theorem Mom_pos (j : ℕ) (hj : j ≤ 10) : 0 < Mom j := by
  unfold Mom
  rw [setIntegral_pos_iff_support_of_nonneg_ae]
  · have : Function.support (fun s : ℝ => s ^ j * Dr s) ∩ Ioi 0 = Ioi 0 := by
      ext s
      constructor
      · exact fun h => h.2
      · intro hs
        refine ⟨?_, hs⟩
        have hs' : 0 < s := hs
        exact (mul_pos (pow_pos hs' j) (Dr_pos s hs')).ne'
    rw [this]
    simp
  · refine (ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall fun s hs => ?_)
    have hs' : 0 < s := hs
    exact (mul_pos (pow_pos hs' j) (Dr_pos s hs')).le
  · exact integrableOn_Ioi_zero j hj
theorem integral_Dr_expand (t : ℝ) :
    ∫ s in Ioi 0, Dr s * (s - t) ^ 10 =
      ∑ j ∈ Finset.range 11, (Nat.choose 10 j : ℝ) * (-t) ^ (10 - j) * Mom j := by
  have hexp : ∀ s : ℝ, Dr s * (s - t) ^ 10 =
      ∑ j ∈ Finset.range 11, (Nat.choose 10 j : ℝ) * (-t) ^ (10 - j) * (s ^ j * Dr s) := by
    intro s
    rw [sub_eq_add_neg, add_pow, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  simp_rw [hexp]
  rw [integral_finsetSum]
  · refine Finset.sum_congr rfl fun j hj => ?_
    rw [integral_const_mul]
    rfl
  · intro j hj
    exact (integrableOn_Ioi_zero j (by have := Finset.mem_range.mp hj; omega)).const_mul _
end RamanujanPetersson
end
end

-- RamanujanPetersson.Modular.ES.ES.EichlerPeriod
section
noncomputable section
namespace RamanujanPetersson
open MeasureTheory Set Filter Topology
def cc (j : ℕ) : ℝ := ((2 * Real.pi) ^ 11 / (10 : ℕ).factorial) * (Nat.choose 10 j : ℝ) * Mom j
theorem cc_pos (j : ℕ) (hj : j ≤ 10) : 0 < cc j := by
  unfold cc
  have := Mom_pos j hj
  have : (0 : ℝ) < Nat.choose 10 j := by exact_mod_cast Nat.choose_pos hj
  positivity
theorem axis_identity (t : ℝ) (ht : 0 < t) :
    etilde (Complex.I * t) - (Complex.I * t) ^ 10 * etilde (-1 / (Complex.I * t)) =
      ∑ j ∈ Finset.range 11, (-(-Complex.I) ^ j * (cc j : ℂ)) * (Complex.I * t) ^ (10 - j) := by
  have ht0 : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  have e1 : -1 / (Complex.I * (t : ℂ)) = Complex.I * ((t⁻¹ : ℝ) : ℂ) := by
    push_cast
    field_simp
    simp [Complex.I_sq]
  rw [e1, etilde_axis, etilde_axis]
  have hreal : Er t + t ^ 10 * Er t⁻¹ = ∑ j ∈ Finset.range 11, cc j * (-t) ^ (10 - j) := by
    have h1 := integral_Dr_total t ht
    rw [integral_Dr_expand] at h1
    have hk : ((10 : ℕ).factorial : ℝ) / (2 * Real.pi) ^ 11 ≠ 0 := by positivity
    have h2 : (2 * Real.pi) ^ 11 / ((10 : ℕ).factorial : ℝ) *
        ∑ j ∈ Finset.range 11, (Nat.choose 10 j : ℝ) * (-t) ^ (10 - j) * Mom j =
          Er t + t ^ 10 * Er t⁻¹ := by
      rw [h1]; field_simp
    rw [← h2, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold cc; ring
  have hI10 : (Complex.I * (t : ℂ)) ^ 10 = -((t : ℂ) ^ 10) := by
    rw [mul_pow, show (10 : ℕ) = 2 * 5 by rfl, pow_mul, Complex.I_sq]; norm_num
  have hL : (Er t : ℂ) - (Complex.I * t) ^ 10 * (Er t⁻¹ : ℂ) =
      ((Er t + t ^ 10 * Er t⁻¹ : ℝ) : ℂ) := by
    rw [hI10]; push_cast; ring
  rw [hL, hreal]
  push_cast
  refine Finset.sum_congr rfl fun j hj => ?_
  have := phase_alg j (by have := Finset.mem_range.mp hj; omega) (t : ℂ)
  calc (cc j : ℂ) * (-(t : ℂ)) ^ (10 - j)
      = (cc j : ℂ) * (-(-Complex.I) ^ j * (Complex.I * t) ^ (10 - j)) := by rw [this]
    _ = _ := by ring
theorem differentiableOn_etilde : DifferentiableOn ℂ etilde {z : ℂ | 0 < z.im} :=
  differentiableOn_etilde_series
theorem differentiableOn_lhs : DifferentiableOn ℂ
    (fun z : ℂ => etilde z - z ^ 10 * etilde (-1 / z)) {z : ℂ | 0 < z.im} := by
  refine differentiableOn_etilde.sub ((differentiableOn_id.pow 10).mul ?_)
  refine differentiableOn_etilde.comp (differentiableOn_const _ |>.div differentiableOn_id
    (fun z hz => ?_)) (fun z hz => ?_)
  · intro h; have : (0 : ℝ) < z.im := hz; rw [h] at this; simp at this
  · have hz' : 0 < z.im := hz
    change 0 < (-1 / z).im
    rw [Complex.div_im]
    simp only [Complex.neg_re, Complex.one_re, Complex.neg_im, Complex.one_im, neg_zero, zero_mul,
      zero_div, zero_sub]
    rw [neg_mul, one_mul, neg_div, neg_neg]
    have hn : 0 < Complex.normSq z :=
      Complex.normSq_pos.mpr (fun h => by rw [h] at hz'; simp at hz')
    positivity
theorem etilde_period : ∃ c : ℕ → ℝ, (∀ j ≤ 10, 0 < c j) ∧ ∀ z : ℂ, 0 < z.im →
    etilde z - z ^ 10 * etilde (-1 / z) =
      ∑ j ∈ Finset.range 11, (-(-Complex.I) ^ j * c j) * z ^ (10 - j) := by
  refine ⟨cc, cc_pos, fun z hz => ?_⟩
  have hU : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const Complex.continuous_im
  have hpoly : DifferentiableOn ℂ
      (fun z : ℂ => ∑ j ∈ Finset.range 11, (-(-Complex.I) ^ j * (cc j : ℂ)) * z ^ (10 - j))
      {z : ℂ | 0 < z.im} := by
    apply Differentiable.differentiableOn
    fun_prop
  have heq := (differentiableOn_lhs.analyticOnNhd hU).eqOn_of_preconnected_of_frequently_eq
    (hpoly.analyticOnNhd hU) (convex_halfSpace_im_gt 0).isPreconnected
    (show Complex.I ∈ {z : ℂ | 0 < z.im} by simp) ?_
  · exact heq hz
  · have htend : Tendsto (fun t : ℝ => Complex.I * (t : ℂ)) (𝓝[>] 1) (𝓝[≠] Complex.I) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · have : Continuous (fun t : ℝ => Complex.I * (t : ℂ)) := by fun_prop
        simpa using this.tendsto 1 |>.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with t ht
        intro h
        have := congrArg Complex.im h
        simp at this
        have ht' : (1 : ℝ) < t := ht
        linarith
    refine htend.frequently ?_
    refine (Filter.Eventually.frequently ?_)
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht' : (1 : ℝ) < t := ht
    exact axis_identity t (by linarith)
end RamanujanPetersson
end
end

-- RamanujanPetersson.Modular.ES.ES.Eichler
section
noncomputable section
namespace RamanujanPetersson
open Polynomial
theorem etilde_add_one (z : ℂ) : etilde (z + 1) = etilde z := by
  unfold etilde
  refine tsum_congr fun m => ?_
  unfold eterm
  have : 2 * Real.pi * Complex.I * m * (z + 1) =
      2 * Real.pi * Complex.I * m * z + m * (2 * Real.pi * Complex.I) := by ring
  rw [this, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, mul_one]
def periodPoly (a : ℕ → ℂ) : ℂ[X] := ∑ j ∈ Finset.range 11, C (a j) * X ^ (10 - j)
theorem periodPoly_mem_V10 (a : ℕ → ℂ) : periodPoly a ∈ V10 := by
  simp only [V10, Polynomial.mem_degreeLT]
  refine lt_of_le_of_lt (Polynomial.degree_sum_le _ _) ?_
  rw [Finset.sup_lt_iff (WithBot.bot_lt_coe _)]
  intro j hj
  refine lt_of_le_of_lt (Polynomial.degree_C_mul_X_pow_le _ _) ?_
  have : 10 - j ≤ 10 := Nat.sub_le _ _
  exact_mod_cast Nat.lt_succ_of_le this
theorem periodPoly_eval (a : ℕ → ℂ) (z : ℂ) :
    (periodPoly a).eval z = ∑ j ∈ Finset.range 11, a j * z ^ (10 - j) := by
  simp [periodPoly, Polynomial.eval_finsetSum]
theorem periodPoly_coeff (a : ℕ → ℂ) {j : ℕ} (hj : j ≤ 10) :
    (periodPoly a).coeff (10 - j) = a j := by
  simp only [periodPoly, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single j]
  · simp
  · intro b hb hbj
    have : 10 - j ≠ 10 - b := by
      have := Finset.mem_range.mp hb
      omega
    simp [this]
  · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
theorem etilde_sub_S :
    ∃ r : ℂ[X], r ∈ V10 ∧ ∀ z : ℂ, 0 < z.im → etilde z - z ^ 10 * etilde (-1 / z) = r.eval z := by
  obtain ⟨c, _, hc⟩ := etilde_period
  refine ⟨periodPoly (fun j => -(-Complex.I) ^ j * c j), periodPoly_mem_V10 _, fun z hz => ?_⟩
  rw [periodPoly_eval, hc z hz]
end RamanujanPetersson
end
end

-- RamanujanPetersson.Modular.ES.ES.FunAct
section
noncomputable section
namespace RamanujanPetersson
open Polynomial
def jj (M : Mat2) (z : ℂ) : ℂ := (M 1 0 : ℂ) * z + M 1 1
def fa (M : Mat2) (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  jj M z ^ 10 * f (((M 0 0 : ℂ) * z + M 0 1) / jj M z)
def faAlg (ξ : HeckeAlg) (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  ∑ M ∈ ξ.coeff.support, (ξ.coeff M : ℂ) * fa M f z
theorem fa_neg (M : Mat2) (f : ℂ → ℂ) (z : ℂ) : fa (-M) f z = fa M f z := by
  simp only [fa, jj, Matrix.neg_apply, Int.cast_neg]
  have h1 : (-(M 0 0 : ℂ)) * z + -(M 0 1 : ℂ) = -((M 0 0 : ℂ) * z + M 0 1) := by ring
  have h2 : (-(M 1 0 : ℂ)) * z + -(M 1 1 : ℂ) = -((M 1 0 : ℂ) * z + M 1 1) := by ring
  rw [h1, h2, neg_div_neg_eq, Even.neg_pow (by decide)]
theorem faAlg_eq_sum_of_subset (ξ : HeckeAlg) (f : ℂ → ℂ) (z : ℂ) (s : Finset Mat2)
    (hs : ξ.coeff.support ⊆ s) :
    faAlg ξ f z = ∑ M ∈ s, (ξ.coeff M : ℂ) * fa M f z := by
  unfold faAlg
  refine Finset.sum_subset hs fun M _ hM => ?_
  rw [Finsupp.notMem_support_iff.mp hM]
  simp
theorem faAlg_add (ξ η : HeckeAlg) (f : ℂ → ℂ) (z : ℂ) :
    faAlg (ξ + η) f z = faAlg ξ f z + faAlg η f z := by
  classical
  have hs : (ξ + η).coeff.support ⊆ ξ.coeff.support ∪ η.coeff.support := by
    rw [MonoidAlgebra.coeff_add]; exact Finsupp.support_add
  rw [faAlg_eq_sum_of_subset _ _ _ _ hs,
    faAlg_eq_sum_of_subset ξ f z (ξ.coeff.support ∪ η.coeff.support) Finset.subset_union_left,
    faAlg_eq_sum_of_subset η f z (ξ.coeff.support ∪ η.coeff.support) Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun M _ => ?_
  rw [MonoidAlgebra.coeff_add]
  simp [add_mul]
theorem faAlg_smul (c : ℚ) (ξ : HeckeAlg) (f : ℂ → ℂ) (z : ℂ) :
    faAlg (c • ξ) f z = (c : ℂ) * faAlg ξ f z := by
  have hs : (c • ξ).coeff.support ⊆ ξ.coeff.support := by
    rw [MonoidAlgebra.coeff_smul]; exact Finsupp.support_smul
  rw [faAlg_eq_sum_of_subset _ _ _ _ hs, faAlg, Finset.mul_sum]
  refine Finset.sum_congr rfl fun M _ => ?_
  rw [MonoidAlgebra.coeff_smul]
  simp [mul_assoc]
theorem faAlg_zero (f : ℂ → ℂ) (z : ℂ) : faAlg 0 f z = 0 := by
  simp [faAlg]
theorem faAlg_neg (ξ : HeckeAlg) (f : ℂ → ℂ) (z : ℂ) : faAlg (-ξ) f z = - faAlg ξ f z := by
  have := faAlg_smul (-1) ξ f z
  simpa using this
theorem faAlg_sub (ξ η : HeckeAlg) (f : ℂ → ℂ) (z : ℂ) :
    faAlg (ξ - η) f z = faAlg ξ f z - faAlg η f z := by
  rw [sub_eq_add_neg, faAlg_add, faAlg_neg, sub_eq_add_neg]
theorem faAlg_sum {ι : Type*} (s : Finset ι) (g : ι → HeckeAlg) (f : ℂ → ℂ) (z : ℂ) :
    faAlg (∑ i ∈ s, g i) f z = ∑ i ∈ s, faAlg (g i) f z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [faAlg_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, faAlg_add, ih]
theorem faAlg_single (M : Mat2) (c : ℚ) (f : ℂ → ℂ) (z : ℂ) :
    faAlg (MonoidAlgebra.single M c) f z = (c : ℂ) * fa M f z := by
  unfold faAlg
  rw [MonoidAlgebra.coeff_single]
  by_cases hc : c = 0
  · simp [hc]
  · rw [Finsupp.support_single _ hc]; simp
theorem faAlg_hk (M : Mat2) (f : ℂ → ℂ) (z : ℂ) : faAlg (hk M) f z = fa M f z := by
  have := faAlg_single M 1 f z
  simpa [hk, MonoidAlgebra.of_apply] using this
theorem faAlg_pmEq {ξ η : HeckeAlg} (h : PMEq ξ η) (f : ℂ → ℂ) (z : ℂ) :
    faAlg ξ f z = faAlg η f z := by
  have key : ∀ x ∈ pmSpan, faAlg x f z = 0 := by
    intro x hx
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨M, rfl⟩
      rw [faAlg_sub, faAlg_hk, faAlg_hk, fa_neg, sub_self]
    · exact faAlg_zero f z
    · intro x y _ _ hx hy
      rw [faAlg_add, hx, hy, add_zero]
    · intro c x _ hx
      rw [faAlg_smul, hx, mul_zero]
  have := key _ h
  rw [faAlg_sub] at this
  exact sub_eq_zero.mp this
theorem jj_mul (M N : Mat2) (z : ℂ) (hN : jj N z ≠ 0) :
    jj (M * N) z = jj M (((N 0 0 : ℂ) * z + N 0 1) / jj N z) * jj N z := by
  simp only [jj, Matrix.mul_apply, Fin.sum_univ_two, Int.cast_add, Int.cast_mul]
  unfold jj at hN
  field_simp
  ring
theorem fa_mul (M N : Mat2) (f : ℂ → ℂ) (z : ℂ) (hN : jj N z ≠ 0) :
    fa (M * N) f z = fa N (fa M f) z := by
  set w := ((N 0 0 : ℂ) * z + N 0 1) / jj N z with hw
  have hj := jj_mul M N z hN
  rw [← hw] at hj
  have e1 : fa N (fa M f) z =
      jj N z ^ 10 * (jj M w ^ 10 * f (((M 0 0 : ℂ) * w + M 0 1) / jj M w)) := rfl
  rw [e1]
  by_cases hM : jj M w = 0
  · have : jj (M * N) z = 0 := by rw [hj, hM, zero_mul]
    simp [fa, this, hM]
  · have hMN : jj (M * N) z ≠ 0 := by rw [hj]; exact mul_ne_zero hM hN
    have : ((M * N) 0 0 : ℂ) * z + ((M * N) 0 1 : ℂ) = ((M 0 0 : ℂ) * w + M 0 1) * jj N z := by
      simp only [Matrix.mul_apply, Fin.sum_univ_two, Int.cast_add, Int.cast_mul, hw]
      unfold jj at hN ⊢
      field_simp
      ring
    have h3 : (((M * N) 0 0 : ℂ) * z + ((M * N) 0 1 : ℂ)) / jj (M * N) z =
        ((M 0 0 : ℂ) * w + M 0 1) / jj M w := by
      rw [this, hj]
      field_simp
    simp only [fa]
    rw [h3, hj]
    ring
theorem fa_faAlg (N : Mat2) (ξ : HeckeAlg) (f : ℂ → ℂ) (z : ℂ) :
    fa N (faAlg ξ f) z = ∑ M ∈ ξ.coeff.support, (ξ.coeff M : ℂ) * fa N (fa M f) z := by
  have e : fa N (faAlg ξ f) z = jj N z ^ 10 * faAlg ξ f (((N 0 0 : ℂ) * z + N 0 1) / jj N z) := rfl
  rw [e, faAlg, Finset.mul_sum]
  refine Finset.sum_congr rfl fun M _ => ?_
  have e2 : fa N (fa M f) z = jj N z ^ 10 * fa M f (((N 0 0 : ℂ) * z + N 0 1) / jj N z) := rfl
  rw [e2]
  ring
theorem faAlg_mul (ξ η : HeckeAlg) (f : ℂ → ℂ) (z : ℂ) (h : ∀ N ∈ η.coeff.support, jj N z ≠ 0) :
    faAlg (ξ * η) f z = faAlg η (faAlg ξ f) z := by
  have hx : ξ * η = ∑ M ∈ ξ.coeff.support, ∑ N ∈ η.coeff.support,
      MonoidAlgebra.single (M * N) (ξ.coeff M * η.coeff N) := by
    conv_lhs => rw [← MonoidAlgebra.sum_coeff_single ξ, ← MonoidAlgebra.sum_coeff_single η]
    simp only [Finsupp.sum, Finset.sum_mul, Finset.mul_sum, MonoidAlgebra.single_mul_single]
    exact Finset.sum_comm
  rw [hx, faAlg_sum]
  simp only [faAlg_sum, faAlg_single]
  rw [show faAlg η (faAlg ξ f) z = ∑ N ∈ η.coeff.support, (η.coeff N : ℂ) * fa N (faAlg ξ f) z
    from rfl]
  simp only [fa_faAlg, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun N hN => Finset.sum_congr rfl fun M _ => ?_
  rw [fa_mul M N f z (h N hN)]
  push_cast
  ring
theorem faAlg_hk_mul (M : Mat2) (η : HeckeAlg) (f : ℂ → ℂ) (z : ℂ) :
    faAlg (hk M * η) f z = ∑ N ∈ η.coeff.support, (η.coeff N : ℂ) * fa (M * N) f z := by
  have hx : hk M * η = ∑ N ∈ η.coeff.support, MonoidAlgebra.single (M * N) (η.coeff N) := by
    conv_lhs => rw [← MonoidAlgebra.sum_coeff_single η]
    simp only [Finsupp.sum, Finset.mul_sum, hk, MonoidAlgebra.of_apply,
      MonoidAlgebra.single_mul_single, one_mul]
  rw [hx, faAlg_sum]
  simp only [faAlg_single]
theorem fa_T_mul (N : Mat2) (f : ℂ → ℂ) (hf : ∀ w, f (w + 1) = f w) (z : ℂ) :
    fa (matT * N) f z = fa N f z := by
  have hj : jj (matT * N) z = jj N z := by
    simp [jj, matT, Matrix.mul_apply, Fin.sum_univ_two]
  by_cases h : jj N z = 0
  · simp [fa, hj, h]
  · have : ((matT * N) 0 0 : ℂ) * z + ((matT * N) 0 1 : ℂ) =
        ((N 0 0 : ℂ) * z + N 0 1) + jj N z := by
      simp [jj, matT, Matrix.mul_apply, Fin.sum_univ_two]
      ring
    unfold fa
    rw [hj, this, add_div, div_self h, hf]
theorem faAlg_one_sub_T_mul (η : HeckeAlg) (f : ℂ → ℂ) (hf : ∀ w, f (w + 1) = f w) (z : ℂ) :
    faAlg ((1 - hk matT) * η) f z = 0 := by
  rw [sub_mul, faAlg_sub, one_mul, faAlg_hk_mul]
  have : ∀ N ∈ η.coeff.support, (η.coeff N : ℂ) * fa (matT * N) f z = (η.coeff N : ℂ) * fa N f z :=
    fun N _ => by rw [fa_T_mul N f hf z]
  rw [Finset.sum_congr rfl this]
  rw [sub_eq_zero]
  rfl
def mob (M : Mat2) (z : ℂ) : ℂ := ((M 0 0 : ℂ) * z + M 0 1) / jj M z
theorem fa_eq (M : Mat2) (f : ℂ → ℂ) (z : ℂ) : fa M f z = jj M z ^ 10 * f (mob M z) := rfl
theorem jj_ne_zero {M : Mat2} (hM : 0 < M.det) {z : ℂ} (hz : 0 < z.im) : jj M z ≠ 0 := by
  intro h
  have hre : (M 1 0 : ℝ) * z.re + M 1 1 = 0 := by
    have := congrArg Complex.re h
    simpa [jj] using this
  have him : (M 1 0 : ℝ) * z.im = 0 := by
    have := congrArg Complex.im h
    simpa [jj] using this
  have hc : M 1 0 = 0 := by
    rcases mul_eq_zero.mp him with h1 | h1
    · exact_mod_cast h1
    · exact absurd h1 hz.ne'
  have hd : M 1 1 = 0 := by
    rw [hc] at hre
    simpa using hre
  rw [Matrix.det_fin_two, hc, hd] at hM
  simp at hM
theorem mob_im {M : Mat2} (hM : 0 < M.det) {z : ℂ} (hz : 0 < z.im) : 0 < (mob M z).im := by
  have hj := jj_ne_zero hM hz
  have hns : 0 < Complex.normSq (jj M z) := Complex.normSq_pos.mpr hj
  have e : (mob M z).im = (M.det : ℝ) * z.im / Complex.normSq (jj M z) := by
    unfold mob
    rw [Complex.div_im]
    simp only [jj, Matrix.det_fin_two, Complex.add_im, Complex.add_re, Complex.mul_im,
      Complex.mul_re, Complex.intCast_re, Complex.intCast_im, zero_mul, add_zero,
      Complex.normSq_apply]
    push_cast
    field_simp
    ring
  rw [e]
  have : (0 : ℝ) < M.det := by exact_mod_cast hM
  positivity
theorem faAlg_congr (ξ : HeckeAlg) (f g : ℂ → ℂ) (z : ℂ)
    (h : ∀ M ∈ ξ.coeff.support, f (mob M z) = g (mob M z)) : faAlg ξ f z = faAlg ξ g z := by
  unfold faAlg
  refine Finset.sum_congr rfl fun M hM => ?_
  rw [fa_eq, fa_eq, h M hM]
theorem faAlg_const_smul (ξ : HeckeAlg) (c : ℂ) (f : ℂ → ℂ) (z : ℂ) :
    faAlg ξ (fun w => c * f w) z = c * faAlg ξ f z := by
  unfold faAlg
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun M _ => ?_
  rw [fa_eq, fa_eq]
  ring
theorem faAlg_one (f : ℂ → ℂ) (z : ℂ) : faAlg 1 f z = f z := by
  have : (1 : HeckeAlg) = MonoidAlgebra.single 1 1 := rfl
  rw [this, faAlg_single]
  simp [fa, jj]
end RamanujanPetersson
end
end

-- RamanujanPetersson.Modular.ES.ES.FunActPoly
section
noncomputable section
namespace RamanujanPetersson
open Polynomial
theorem fa_eval (M : Mat2) (P : ℂ[X]) (hP : P ∈ V10) (z : ℂ) (hz : jj M z ≠ 0) :
    fa M (fun w => P.eval w) z = (polyAct M P).eval z := by
  have e : fa M (fun w => P.eval w) z = jj M z ^ 10 * P.eval (((M 0 0 : ℂ) * z + M 0 1) / jj M z) :=
    rfl
  rw [e]
  conv_lhs => rw [sum_form P hP]
  simp only [polyAct, LinearMap.coe_mk, AddHom.coe_mk, eval_finsetSum, eval_mul, eval_C, eval_pow,
    eval_X, eval_add, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i ≤ 10 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have : jj M z ^ 10 = jj M z ^ i * jj M z ^ (10 - i) := by rw [← pow_add]; congr 1; omega
  unfold jj at *
  rw [this, div_pow]
  field_simp
theorem faAlg_eval (ξ : HeckeAlg) (P : ℂ[X]) (hP : P ∈ V10) (z : ℂ)
    (h : ∀ M ∈ ξ.coeff.support, jj M z ≠ 0) :
    faAlg ξ (fun w => P.eval w) z = (algAct ξ P).eval z := by
  unfold faAlg algAct
  rw [LinearMap.sum_apply, eval_finsetSum]
  refine Finset.sum_congr rfl fun M hM => ?_
  rw [LinearMap.smul_apply, fa_eval M P hP z (h M hM)]
  simp [Polynomial.smul_eq_C_mul]
end RamanujanPetersson
end
end

-- RamanujanPetersson.Modular.ES.ES.PosDet
section
noncomputable section
namespace RamanujanPetersson
open Polynomial
def PosDet (ξ : HeckeAlg) : Prop := ∀ N ∈ ξ.coeff.support, 0 < N.det
theorem PosDet.add {ξ η : HeckeAlg} (hξ : PosDet ξ) (hη : PosDet η) : PosDet (ξ + η) := by
  intro N hN
  rw [MonoidAlgebra.coeff_add] at hN
  rcases Finset.mem_union.mp (Finsupp.support_add hN) with h | h
  · exact hξ N h
  · exact hη N h
theorem PosDet.sub {ξ η : HeckeAlg} (hξ : PosDet ξ) (hη : PosDet η) : PosDet (ξ - η) := by
  intro N hN
  rw [MonoidAlgebra.coeff_sub] at hN
  rcases Finset.mem_union.mp (Finsupp.support_sub hN) with h | h
  · exact hξ N h
  · exact hη N h
theorem PosDet.hk {M : Mat2} (hM : 0 < M.det) : PosDet (hk M) := by
  intro N hN
  have : N = M := by
    simpa [hk, MonoidAlgebra.of_apply, MonoidAlgebra.coeff_single,
      Finsupp.support_single] using hN
  rw [this]; exact hM
theorem PosDet.one : PosDet 1 := by
  have : (1 : HeckeAlg) = RamanujanPetersson.hk 1 := rfl
  rw [this]; exact PosDet.hk (M := 1) (by simp)
theorem PosDet.sum {ι : Type*} (s : Finset ι) {g : ι → HeckeAlg} (h : ∀ i ∈ s, PosDet (g i)) :
    PosDet (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => intro N hN; simp at hN
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
theorem PosDet.of_supportedDet {n : ℕ} (hn : 1 ≤ n) {ξ : HeckeAlg} (h : SupportedDet n ξ) :
    PosDet ξ := by
  intro N hN
  rw [h N hN]; exact_mod_cast hn
theorem PosDet.jj {ξ : HeckeAlg} (h : PosDet ξ) {z : ℂ} (hz : 0 < z.im) :
    ∀ N ∈ ξ.coeff.support, jj N z ≠ 0 := fun N hN => jj_ne_zero (h N hN) hz
theorem PosDet.mob {ξ : HeckeAlg} (h : PosDet ξ) {z : ℂ} (hz : 0 < z.im) :
    ∀ N ∈ ξ.coeff.support, 0 < (mob N z).im := fun N hN => mob_im (h N hN) hz
theorem eq_of_eval_eq_on_upper {P Q : ℂ[X]} (h : ∀ z : ℂ, 0 < z.im → P.eval z = Q.eval z) :
    P = Q := by
  apply Polynomial.eq_of_infinite_eval_eq
  refine Set.infinite_of_injective_forall_mem (f := fun n : ℕ => ((n + 1 : ℕ) : ℂ) * Complex.I)
    (fun a b hab => ?_) (fun n => h _ ?_)
  · have := congrArg Complex.im hab
    simpa using this
  · simp only [Complex.mul_im, Complex.natCast_re, Complex.I_im, Complex.I_re, Complex.natCast_im]
    positivity
theorem heckeInfty_posDet (n : ℕ) (hn : 1 ≤ n) : PosDet (heckeInfty n) := by
  unfold heckeInfty
  refine PosDet.sum _ fun a ha => PosDet.sum _ fun b _ => PosDet.hk ?_
  have ha' : 0 < a := Nat.pos_of_mem_divisors ha
  have hd : 0 < n / a := Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_divisors ha)) ha'
  rw [Matrix.det_fin_two]
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.empty_val', Matrix.cons_val_fin_one]
  simp only [Int.natCast_ediv, mul_zero, sub_zero, gt_iff_lt]
  exact_mod_cast Nat.mul_pos ha' hd
end RamanujanPetersson
end
end

-- RamanujanPetersson.Modular.ES.ES.PeriodAlg
section
section
namespace RamanujanPetersson
open Polynomial
def matTinv : Mat2 := !![1, -1; 0, 1]
theorem hk_mul (A B : Mat2) : hk A * hk B = hk (A * B) :=
  (map_mul (MonoidAlgebra.of ℚ Mat2) A B).symm
theorem hk_one : hk 1 = 1 := map_one (MonoidAlgebra.of ℚ Mat2)
theorem pmEq_S : PMEq ((1 - hk matS) * (1 + hk matS)) 0 := by
  have e : matS * matS = -1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [matS, Matrix.mul_apply, Fin.sum_univ_two]
  have : (1 - hk matS) * (1 + hk matS) - 0 = hk 1 - hk (-1) := by
    simp only [mul_add, sub_mul, mul_one, one_mul, hk_mul, e, hk_one, sub_zero]
    abel
  unfold PMEq pmSpan
  rw [this]
  exact Submodule.subset_span ⟨1, rfl⟩
theorem pmEq_U : PMEq ((1 - hk matS) * (1 + hk matU + hk (matU * matU)))
    ((1 - hk matT) * (-hk matTinv - hk matS - hk (matS * matU))) := by
  have e1 : matT * matS = matU := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [matT, matS, matU, Matrix.mul_apply, Fin.sum_univ_two]
  have e2 : matT * (matS * matU) = matU * matU := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [matT, matS, matU, Matrix.mul_apply, Fin.sum_univ_two]
  have e3 : matT * matTinv = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [matT, matTinv, Matrix.mul_apply, Fin.sum_univ_two]
  have e4 : matS * (matU * matU) = -matTinv := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [matTinv, matS, matU, Matrix.mul_apply, Fin.sum_univ_two]
  have : (1 - hk matS) * (1 + hk matU + hk (matU * matU)) -
      (1 - hk matT) * (-hk matTinv - hk matS - hk (matS * matU)) = hk matTinv - hk (-matTinv) := by
    simp only [mul_add, sub_mul, mul_sub, mul_neg, mul_one, one_mul, hk_mul, e1, e2, e3,
      e4, hk_one]
    abel
  unfold PMEq pmSpan
  rw [this]
  exact Submodule.subset_span ⟨matTinv, rfl⟩
theorem det_matUU : (matU * matU).det = 1 := by rw [Matrix.det_mul, det_matU]; norm_num
theorem faAlg_heckeInfty (n : ℕ) (F : ℂ → ℂ) (w : ℂ) :
    faAlg (heckeInfty n) F w = ∑ a ∈ n.divisors, ∑ b ∈ Finset.range (n / a),
      (((n / a : ℕ) : ℂ)) ^ 10 * F (((a : ℂ) * w + b) / ((n / a : ℕ) : ℂ)) := by
  unfold heckeInfty
  rw [faAlg_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [faAlg_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [faAlg_hk, fa_eq]
  simp only [jj, mob, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.empty_val', Matrix.cons_val_fin_one, Int.cast_natCast, Int.cast_zero,
    zero_mul, zero_add]
theorem faAlg_oneSubS (F : ℂ → ℂ) (w : ℂ) :
    faAlg (1 - hk matS) F w = F w - w ^ 10 * F (-1 / w) := by
  rw [faAlg_sub, faAlg_one, faAlg_hk, fa_eq]
  simp [jj, mob, matS]
theorem period_eigen {r : ℂ[X]} (hrV : r ∈ V10)
    (hr : ∀ z : ℂ, 0 < z.im → etilde z - z ^ 10 * etilde (-1 / z) = r.eval z)
    (n : ℕ) (ξ : HeckeAlg) (hn : 1 ≤ n) (hS : SupportedDet n ξ) (hA : PropA n ξ) :
    algAct ξ r = tau n • r := by
  obtain ⟨η, hη⟩ := hA
  have hPξ : PosDet ξ := PosDet.of_supportedDet hn hS
  have hF : ∀ w, etilde (w + 1) = etilde w := etilde_add_one
  have h1S : PosDet (1 - hk matS) := PosDet.one.sub (PosDet.hk (by rw [det_matS]; norm_num))
  have hG : ∀ w : ℂ, 0 < w.im → faAlg (1 - hk matS) etilde w = r.eval w := by
    intro w hw
    rw [faAlg_oneSubS, hr w hw]
  have hHecke : ∀ w : ℂ, 0 < w.im → faAlg (heckeInfty n) etilde w = tau n * etilde w := by
    intro w hw
    rw [faAlg_heckeInfty]
    exact etilde_hecke n hn w hw
  apply eq_of_eval_eq_on_upper
  intro z hz
  rw [Polynomial.eval_smul, smul_eq_mul, ← faAlg_eval ξ r hrV z (hPξ.jj hz)]
  have step : faAlg ((1 - hk matS) * ξ) etilde z =
      faAlg (heckeInfty n * (1 - hk matS)) etilde z + faAlg ((1 - hk matT) * η) etilde z := by
    have := faAlg_pmEq hη etilde z
    rw [faAlg_sub] at this
    linear_combination this
  calc faAlg ξ (fun w => r.eval w) z
      = faAlg ξ (faAlg (1 - hk matS) etilde) z :=
        faAlg_congr _ _ _ _ (fun M hM => (hG _ (hPξ.mob hz M hM)).symm)
    _ = faAlg ((1 - hk matS) * ξ) etilde z := (faAlg_mul _ _ _ z (hPξ.jj hz)).symm
    _ = faAlg (heckeInfty n * (1 - hk matS)) etilde z := by
        rw [step, faAlg_one_sub_T_mul η etilde hF z, add_zero]
    _ = faAlg (1 - hk matS) (faAlg (heckeInfty n) etilde) z :=
        faAlg_mul _ _ _ z (h1S.jj hz)
    _ = faAlg (1 - hk matS) (fun w => tau n * etilde w) z :=
        faAlg_congr _ _ _ _ (fun M hM => hHecke _ (h1S.mob hz M hM))
    _ = tau n * faAlg (1 - hk matS) etilde z := faAlg_const_smul _ _ _ _
    _ = tau n * r.eval z := by rw [hG z hz]
theorem period_mem_W10 {r : ℂ[X]} (hrV : r ∈ V10)
    (hr : ∀ z : ℂ, 0 < z.im → etilde z - z ^ 10 * etilde (-1 / z) = r.eval z) : r ∈ W10 := by
  have h1S : PosDet (1 - hk matS) := PosDet.one.sub (PosDet.hk (by rw [det_matS]; norm_num))
  have hG : ∀ w : ℂ, 0 < w.im → faAlg (1 - hk matS) etilde w = r.eval w := by
    intro w hw
    rw [faAlg_oneSubS, hr w hw]
  have hF : ∀ w, etilde (w + 1) = etilde w := etilde_add_one
  have key : ∀ ξ : HeckeAlg, PosDet ξ → PMEq ((1 - hk matS) * ξ) 0 ∨
      (∃ η, PMEq ((1 - hk matS) * ξ) ((1 - hk matT) * η)) → algAct ξ r = 0 := by
    intro ξ hξ hp
    have : algAct ξ r = algAct ξ r - 0 := by simp
    apply eq_of_eval_eq_on_upper
    intro z hz
    rw [Polynomial.eval_zero, ← faAlg_eval ξ r hrV z (hξ.jj hz)]
    calc faAlg ξ (fun w => r.eval w) z
        = faAlg ξ (faAlg (1 - hk matS) etilde) z :=
          faAlg_congr _ _ _ _ (fun M hM => (hG _ (hξ.mob hz M hM)).symm)
      _ = faAlg ((1 - hk matS) * ξ) etilde z := (faAlg_mul _ _ _ z (hξ.jj hz)).symm
      _ = 0 := by
        rcases hp with hp | ⟨η, hη⟩
        · rw [faAlg_pmEq hp, faAlg_zero]
        · rw [faAlg_pmEq hη, faAlg_one_sub_T_mul η etilde hF z]
  refine ⟨⟨hrV, ?_⟩, ?_⟩
  · change algAct (1 + hk matS) r = 0
    refine key _ (PosDet.one.add (PosDet.hk (by rw [det_matS]; norm_num))) (Or.inl pmEq_S)
  · change algAct (1 + hk matU + hk (matU * matU)) r = 0
    refine key _ ((PosDet.one.add (PosDet.hk (by rw [det_matU]; norm_num))).add
      (PosDet.hk (by rw [det_matUU]; norm_num))) (Or.inr ⟨_, pmEq_U⟩)
end RamanujanPetersson
end
end

-- RamanujanPetersson.Modular.ES.ES.PeriodPositive
section
section
namespace RamanujanPetersson
open Polynomial
theorem period_coeff_phase {r : ℂ[X]} (_hrV : r ∈ V10)
    (hr : ∀ z : ℂ, 0 < z.im → etilde z - z ^ 10 * etilde (-1 / z) = r.eval z) :
    ∀ j ≤ 10, ∃ c : ℝ, 0 < c ∧ r.coeff (10 - j) = -(-Complex.I) ^ j * c := by
  obtain ⟨c, hc0, hc⟩ := etilde_period
  have : r = periodPoly (fun j => -(-Complex.I) ^ j * c j) := by
    apply eq_of_eval_eq_on_upper
    intro z hz
    rw [periodPoly_eval, ← hr z hz, hc z hz]
  intro j hj
  refine ⟨c j, hc0 j hj, ?_⟩
  rw [this, periodPoly_coeff _ hj]
end RamanujanPetersson
end
end

-- RamanujanPetersson.Modular.ES.ES.PeriodPoly
section
section
namespace RamanujanPetersson
open Polynomial
theorem exists_period_poly :
    ∃ r : ℂ[X], r ∈ W10 ∧
      (∀ (n : ℕ) (ξ : HeckeAlg), 1 ≤ n → SupportedDet n ξ → PropA n ξ →
        algAct ξ r = tau n • r) ∧
      ∀ j ≤ 10, ∃ c : ℝ, 0 < c ∧ r.coeff (10 - j) = -(-Complex.I) ^ j * c := by
  obtain ⟨r, hrV, hr⟩ := etilde_sub_S
  exact ⟨r, period_mem_W10 hrV hr, fun n ξ hn hS hA => period_eigen hrV hr n ξ hn hS hA,
    period_coeff_phase hrV hr⟩
end RamanujanPetersson
end
end

-- RamanujanPetersson.Modular.ES.ES.Conj
section
noncomputable section
namespace RamanujanPetersson
open Polynomial
def conjPoly (P : ℂ[X]) : ℂ[X] := P.map (starRingEnd ℂ)
theorem polyAct_conj (M : Mat2) (P : ℂ[X]) : polyAct M (conjPoly P) = conjPoly (polyAct M P) := by
  unfold conjPoly
  rw [polyAct_eq_hom, polyAct_eq_hom, hom_apply, hom_apply, Polynomial.map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_add, Polynomial.map_C,
    map_intCast, Polynomial.map_X, Polynomial.coeff_map, Polynomial.map_intCast]
theorem algAct_conj (ξ : HeckeAlg) (P : ℂ[X]) : algAct ξ (conjPoly P) = conjPoly (algAct ξ P) := by
  simp only [algAct, LinearMap.sum_apply, LinearMap.smul_apply, conjPoly, Polynomial.map_sum]
  refine Finset.sum_congr rfl fun M _ => ?_
  have := polyAct_conj M P
  simp only [conjPoly] at this
  rw [this]
  simp [Polynomial.smul_eq_C_mul, Polynomial.map_mul]
theorem conjPoly_mem_W10 {P : ℂ[X]} (hP : P ∈ W10) : conjPoly P ∈ W10 := by
  obtain ⟨⟨h1, h2⟩, h3⟩ := hP
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · have h1' : P ∈ V10 := h1
    simp only [V10, Polynomial.mem_degreeLT] at h1'
    change conjPoly P ∈ V10
    simp only [V10, Polynomial.mem_degreeLT, conjPoly, Polynomial.degree_map]
    exact h1'
  · have := LinearMap.mem_ker.mp h2
    change conjPoly P ∈ LinearMap.ker _
    rw [LinearMap.mem_ker, algAct_conj, this]
    simp [conjPoly]
  · have := LinearMap.mem_ker.mp h3
    change conjPoly P ∈ LinearMap.ker _
    rw [LinearMap.mem_ker, algAct_conj, this]
    simp [conjPoly]
end RamanujanPetersson
end
end

-- RamanujanPetersson.Modular.ES.EichlerShimura
section
section
namespace RamanujanPetersson
open Polynomial
theorem trace_W10_eq_sigma_add_tau (n : ℕ) (hn : 1 ≤ n) (ξ : HeckeAlg) (hS : SupportedDet n ξ)
    (hA : PropA n ξ) (hW : ∀ P ∈ W10, algAct ξ P ∈ W10) :
    LinearMap.trace ℂ W10 ((algAct ξ).restrict hW) =
      (ArithmeticFunction.sigma 11 n : ℂ) + 2 * tau n := by
  obtain ⟨r, hrW, hrE, hrc⟩ := exists_period_poly
  have hre : algAct ξ r = tau n • r := hrE n ξ hn hS hA
  have hrb : algAct ξ (conjPoly r) = tau n • conjPoly r := by
    rw [algAct_conj, hre]
    have : conjPoly (tau n • r) = (starRingEnd ℂ) (tau n) • conjPoly r := by
      ext k; simp [conjPoly]
    rw [this]
    have h0 : (starRingEnd ℂ) (tau n) = tau n := Complex.conj_eq_iff_im.mpr (tau_im_eq_zero n)
    rw [h0]
  have hp0 := algAct_p0 n hn ξ hS hA
  let v : Fin 3 → W10 := ![⟨X ^ 10 - 1, p0_mem_W10⟩, ⟨r, hrW⟩, ⟨conjPoly r, conjPoly_mem_W10 hrW⟩]
  let μ : Fin 3 → ℂ := ![(ArithmeticFunction.sigma 11 n : ℂ), tau n, tau n]
  have hv : ∀ i, (algAct ξ).restrict hW (v i) = μ i • v i := by
    intro i
    apply Subtype.ext
    fin_cases i
    · simpa [v, μ] using hp0
    · simpa [v, μ] using hre
    · simpa [v, μ] using hrb
  have hli : LinearIndependent ℂ v := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hg' : g 0 • (X ^ 10 - 1 : ℂ[X]) + g 1 • r + g 2 • conjPoly r = 0 := by
      have := congrArg Subtype.val hg
      simpa [Fin.sum_univ_three, v] using this
    obtain ⟨c1, hc1, e1⟩ := hrc 1 (by norm_num)
    obtain ⟨c2, hc2, e2⟩ := hrc 2 (by norm_num)
    have k9 := congrArg (fun P => P.coeff 9) hg'
    have k8 := congrArg (fun P => P.coeff 8) hg'
    have k10 := congrArg (fun P => P.coeff 10) hg'
    simp only [coeff_add, AddMonoidAlgebra.coeff_smul_apply, coeff_zero, smul_eq_mul,
      coeff_sub, coeff_X_pow, coeff_one,
      conjPoly, coeff_map] at k9 k8 k10
    norm_num at k9 k8 k10 e1 e2
    rw [e1] at k9
    rw [e2] at k8
    obtain ⟨c0, hc0, e0⟩ := hrc 0 (by norm_num)
    rw [Nat.sub_zero] at e0
    rw [e0] at k10
    simp only [Fin.isValue, map_mul, Complex.conj_I, Complex.conj_ofReal, neg_mul, mul_neg,
      pow_zero, one_mul, map_neg] at k9 k8 k10
    have hc1' : (c1 : ℂ) ≠ 0 := by exact_mod_cast hc1.ne'
    have hc2' : (c2 : ℂ) ≠ 0 := by exact_mod_cast hc2.ne'
    have h12 : g 2 = g 1 := by
      have : (g 1 - g 2) * (Complex.I * c1) = 0 := by linear_combination k9
      rcases mul_eq_zero.mp this with h | h
      · linear_combination -h
      · exact absurd h (mul_ne_zero Complex.I_ne_zero hc1')
    have h1 : g 1 = 0 := by
      rw [h12] at k8
      have : g 1 * c2 = 0 := by linear_combination (1/2 : ℂ) * k8
      rcases mul_eq_zero.mp this with h | h
      · exact h
      · exact absurd h hc2'
    have h2 : g 2 = 0 := by rw [h12, h1]
    have h0 : g 0 = 0 := by rw [h1, h2] at k10; simpa using k10
    intro i; fin_cases i <;> simpa
  have hcard : Fintype.card (Fin 3) = Module.finrank ℂ W10 := by simp [finrank_W10]
  let b := basisOfLinearIndependentOfCardEqFinrank hli hcard
  rw [LinearMap.trace_eq_matrix_trace ℂ b, Matrix.trace]
  have : ∀ i, (LinearMap.toMatrix b b ((algAct ξ).restrict hW)) i i = μ i := by
    intro i
    rw [LinearMap.toMatrix_apply]
    have hb : b i = v i := by simp [b, coe_basisOfLinearIndependentOfCardEqFinrank]
    rw [hb, hv, map_smul]
    simp [← hb]
  simp only [Matrix.diag, this, Fin.sum_univ_three, μ]
  simp
  ring
end RamanujanPetersson
end
end

-- RamanujanPetersson.Modular.ES.Hyperbolic
section
section
namespace RamanujanPetersson
open Finset
private theorem hurwitz_of_neg' (N : ℤ) (hN : N < 0) : hurwitz N = 0 := by
  unfold hurwitz
  rw [ite_eq_right hN.ne]
  have : Finset.Icc (1 : ℤ) N = ∅ := by
    ext x; simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
  simp [this]
private theorem symTrace_neg_pow (a q : ℤ) (n : ℕ) :
    symTrace n (-a) q = (-1) ^ n * symTrace n a q := by
  induction n using Nat.twoStepInduction with
  | zero => simp [symTrace]
  | one => simp [symTrace]
  | more n ih1 ih2 =>
    simp only [symTrace, ih1, ih2]; ring
private theorem symTrace_even_neg (a q : ℤ) : symTrace 10 (-a) q = symTrace 10 a q := by
  rw [symTrace_neg_pow]; norm_num
private theorem symTrace_mul_sub (k : ℕ) (a d : ℤ) :
    symTrace k (a + d) (a * d) * (a - d) = a ^ (k + 1) - d ^ (k + 1) := by
  induction k using Nat.twoStepInduction with
  | zero => simp [symTrace]
  | one => simp [symTrace]; ring
  | more n ih1 ih2 =>
    simp only [symTrace]
    have : ((a + d) * symTrace (n + 1) (a + d) (a * d) - a * d * symTrace n (a + d) (a * d)) *
        (a - d) = (a + d) * (symTrace (n + 1) (a + d) (a * d) * (a - d)) -
        a * d * (symTrace n (a + d) (a * d) * (a - d)) := by ring
    rw [this, ih1, ih2]; ring
private theorem term_val (n : ℕ) (a d : ℤ) (_hd : 0 < d) (hda : d < a) (h : a * d = n) :
    (symTrace 10 (a + d) n : ℚ) *
      (hurwitzExt (4 * n - (a + d) ^ 2) - hurwitz (4 * n - (a + d) ^ 2)) =
      -(1 / 2 : ℚ) * ((a : ℚ) ^ 11 - (d : ℚ) ^ 11) := by
  have hD : 4 * (n : ℤ) - (a + d) ^ 2 = -((a - d) * (a - d)) := by rw [← h]; ring
  have hneg : 4 * (n : ℤ) - (a + d) ^ 2 < 0 := by rw [hD]; nlinarith
  rw [hurwitz_of_neg' _ hneg]
  have hext : hurwitzExt (4 * (n : ℤ) - (a + d) ^ 2) = -((a : ℚ) - d) / 2 := by
    unfold hurwitzExt
    rw [ite_eq_right (by omega), hD, neg_neg, ite_eq_left ⟨a - d, rfl⟩, Int.sqrt_eq]
    push_cast
    rw [abs_of_nonneg (by have : (d : ℚ) < a := by exact_mod_cast hda
                          linarith)]
  rw [hext, ← h]
  have := symTrace_mul_sub 10 a d
  have hq : (symTrace 10 (a + d) (a * d) : ℚ) * ((a : ℚ) - d) = (a : ℚ) ^ 11 - (d : ℚ) ^ 11 := by
    exact_mod_cast this
  linear_combination (-(1 / 2 : ℚ)) * hq
private theorem exists_pair (n : ℕ) (hn : 1 ≤ n) (t : ℤ)
    (h : (symTrace 10 t n : ℚ) *
      (hurwitzExt (4 * n - t ^ 2) - hurwitz (4 * n - t ^ 2)) ≠ 0) :
    ∃ a d : ℕ, 0 < d ∧ d < a ∧ a * d = n ∧ (t = a + d ∨ t = -((a : ℤ) + d)) := by
  by_cases h0 : 0 ≤ 4 * (n : ℤ) - t ^ 2
  · exfalso; apply h
    unfold hurwitzExt; rw [ite_eq_left h0]; simp
  rw [hurwitz_of_neg' _ (by omega)] at h
  unfold hurwitzExt at h
  rw [ite_eq_right h0] at h
  by_cases hsq : IsSquare (-(4 * (n : ℤ) - t ^ 2))
  swap
  · exfalso; apply h; rw [ite_eq_right hsq]; simp
  obtain ⟨u, hu⟩ := hsq
  have hs : |t| * |t| - |u| * |u| = 4 * n := by
    rw [abs_mul_abs_self, abs_mul_abs_self]; nlinarith
  have hw : 0 < |u| := by
    rcases (abs_nonneg u).lt_or_eq with h1 | h1
    · exact h1
    · exfalso; rw [← h1] at hs; nlinarith [abs_mul_abs_self t]
  have hst : 0 ≤ |t| := abs_nonneg t
  have hpar : Even (|t| + |u|) := by
    have h2 : Even (|t| * |t| - |u| * |u|) := ⟨2 * n, by rw [hs]; ring⟩
    simp only [Int.even_sub, Int.even_mul] at h2
    rw [Int.even_add]; tauto
  obtain ⟨a', ha'⟩ := hpar
  set d' : ℤ := |t| - a' with hd'
  have hsu : |u| = a' - d' := by omega
  have hprod : a' * d' = n := by nlinarith
  have ha0 : 0 < a' := by omega
  have hd0 : 0 < d' := by
    by_contra hc
    nlinarith
  have hda : d' < a' := by omega
  lift d' to ℕ using hd0.le with d
  lift a' to ℕ using ha0.le with a
  refine ⟨a, d, by exact_mod_cast hd0, by exact_mod_cast hda, by exact_mod_cast hprod, ?_⟩
  have : |t| = (a : ℤ) + d := by omega
  rcases abs_choice t with h1 | h1 <;> [left; right] <;> omega
private theorem F_neg (n : ℕ) (t : ℤ) :
    (symTrace 10 (-t) n : ℚ) *
      (hurwitzExt (4 * n - (-t) ^ 2) - hurwitz (4 * n - (-t) ^ 2)) =
    (symTrace 10 t n : ℚ) * (hurwitzExt (4 * n - t ^ 2) - hurwitz (4 * n - t ^ 2)) := by
  rw [symTrace_even_neg, neg_sq]
private theorem mem_P (n d : ℕ) (hn : 1 ≤ n) (hd : d ∈ n.divisors.filter (fun d => d * d < n)) :
    0 < d ∧ d < n / d ∧ (n / d) * d = n := by
  simp only [Finset.mem_filter, Nat.mem_divisors] at hd
  obtain ⟨⟨hdn, -⟩, hlt⟩ := hd
  have hd0 : 0 < d := Nat.pos_of_dvd_of_pos hdn (by omega)
  have hmul : (n / d) * d = n := Nat.div_mul_cancel hdn
  refine ⟨hd0, ?_, hmul⟩
  by_contra hc
  push Not at hc
  nlinarith
private theorem rhs_eq (n : ℕ) (hn : 1 ≤ n) :
    ((ArithmeticFunction.sigma 11 n : ℚ) - minDivSum 11 n) =
      ∑ d ∈ n.divisors.filter (fun d => d * d < n), (((n / d : ℕ) : ℚ) ^ 11 - (d : ℚ) ^ 11) := by
  have h1 : (ArithmeticFunction.sigma 11 n : ℚ) - minDivSum 11 n =
      ∑ d ∈ n.divisors, ((d : ℚ) ^ 11 - (min d (n / d) : ℕ) ^ 11) := by
    rw [ArithmeticFunction.sigma_apply, minDivSum]; push_cast
    rw [Finset.sum_sub_distrib]
  rw [h1]
  have h2 : ∑ d ∈ n.divisors, ((d : ℚ) ^ 11 - (min d (n / d) : ℕ) ^ 11) =
      ∑ d ∈ n.divisors.filter (fun d => n < d * d), ((d : ℚ) ^ 11 - (min d (n / d) : ℕ) ^ 11) := by
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro d hd hnd
    simp only [Finset.mem_filter, not_and, not_lt] at hnd
    have hdle := hnd hd
    have hdn := (Nat.mem_divisors.1 hd).1
    have : d ≤ n / d := by
      rw [Nat.le_div_iff_mul_le (Nat.pos_of_dvd_of_pos hdn (by omega))]; exact hdle
    rw [min_eq_left this]; simp
  rw [h2]
  refine Finset.sum_nbij' (fun d => n / d) (fun d => n / d) ?_ ?_ ?_ ?_ ?_
  · intro d hd
    simp only [Finset.mem_filter, Nat.mem_divisors] at hd ⊢
    obtain ⟨⟨hdn, -⟩, hlt⟩ := hd
    have hd0 : 0 < d := Nat.pos_of_dvd_of_pos hdn (by omega)
    have hmul : (n / d) * d = n := Nat.div_mul_cancel hdn
    refine ⟨⟨Nat.div_dvd_of_dvd hdn, by omega⟩, ?_⟩
    nlinarith
  · intro d hd
    simp only [Finset.mem_filter, Nat.mem_divisors] at hd ⊢
    obtain ⟨⟨hdn, -⟩, hlt⟩ := hd
    have hd0 : 0 < d := Nat.pos_of_dvd_of_pos hdn (by omega)
    have hmul : (n / d) * d = n := Nat.div_mul_cancel hdn
    refine ⟨⟨Nat.div_dvd_of_dvd hdn, by omega⟩, ?_⟩
    by_contra hc
    push Not at hc
    nlinarith
  · intro d hd
    simp only [Finset.mem_filter, Nat.mem_divisors] at hd
    exact Nat.div_div_self hd.1.1 (by omega)
  · intro d hd
    simp only [Finset.mem_filter, Nat.mem_divisors] at hd
    exact Nat.div_div_self hd.1.1 (by omega)
  · intro d hd
    simp only [Finset.mem_filter, Nat.mem_divisors] at hd
    obtain ⟨⟨hdn, -⟩, hlt⟩ := hd
    have hd0 : 0 < d := Nat.pos_of_dvd_of_pos hdn (by omega)
    have hmul : (n / d) * d = n := Nat.div_mul_cancel hdn
    have hmin : min d (n / d) = n / d := by
      apply min_eq_right
      by_contra hc
      push Not at hc
      nlinarith
    rw [hmin, Nat.div_div_self hdn (by omega)]
theorem sum_symTrace_hurwitzExt_sub (n : ℕ) (hn : 1 ≤ n) :
    ∑ t ∈ Icc (-(2 * n : ℤ)) (2 * n),
        (symTrace 10 t n : ℚ) * (hurwitzExt (4 * n - t ^ 2) - hurwitz (4 * n - t ^ 2)) =
      -((ArithmeticFunction.sigma 11 n : ℚ) - minDivSum 11 n) := by
  set F : ℤ → ℚ := fun t => (symTrace 10 t n : ℚ) *
    (hurwitzExt (4 * n - t ^ 2) - hurwitz (4 * n - t ^ 2)) with hF
  set P := n.divisors.filter (fun d => d * d < n) with hP
  set g : ℕ → ℤ := fun d => ((n / d : ℕ) : ℤ) + d with hg
  have hFg : ∀ d ∈ P, F (g d) = -(1 / 2 : ℚ) * (((n / d : ℕ) : ℚ) ^ 11 - (d : ℚ) ^ 11) := by
    intro d hd
    obtain ⟨h0, h1, h2⟩ := mem_P n d hn hd
    have := term_val n ((n / d : ℕ) : ℤ) d (by exact_mod_cast h0) (by exact_mod_cast h1)
      (by exact_mod_cast h2)
    refine this.trans ?_
    simp only [Int.cast_natCast]
  have hgpos : ∀ d ∈ P, 0 < g d := by
    intro d hd
    obtain ⟨h0, h1, h2⟩ := mem_P n d hn hd
    simp only [hg]; positivity
  have hginj : Set.InjOn g P := by
    intro d₁ h₁ d₂ h₂ he
    obtain ⟨a0, a1, a2⟩ := mem_P n d₁ hn h₁
    obtain ⟨b0, b1, b2⟩ := mem_P n d₂ hn h₂
    simp only [hg] at he
    have e1 : (((n / d₁ : ℕ) : ℤ)) * d₁ = ((n / d₂ : ℕ) : ℤ) * d₂ := by
      exact_mod_cast a2.trans b2.symm
    have l1 : d₁ < n / d₁ := a1
    have l2 : d₂ < n / d₂ := b1
    have : ((d₁ : ℤ) - d₂) * ((d₁ : ℤ) - ((n / d₂ : ℕ) : ℤ)) = 0 := by nlinarith
    rcases mul_eq_zero.1 this with h | h
    · exact_mod_cast sub_eq_zero.1 h
    · exfalso
      have : (d₁ : ℤ) = ((n / d₂ : ℕ) : ℤ) := sub_eq_zero.1 h
      have : (n / d₁ : ℕ) = d₂ := by
        have : ((n / d₁ : ℕ) : ℤ) = d₂ := by omega
        exact_mod_cast this
      omega
  have hsub : ∑ t ∈ Icc (-(2 * n : ℤ)) (2 * n), F t =
      ∑ t ∈ P.image g ∪ P.image (fun d => -g d), F t := by
    symm
    apply Finset.sum_subset
    · intro t ht
      simp only [Finset.mem_union, Finset.mem_image] at ht
      rcases ht with ⟨d, hd, rfl⟩ | ⟨d, hd, rfl⟩
      · obtain ⟨h0, h1, h2⟩ := mem_P n d hn hd
        have : (n / d) * d = n := h2
        simp only [Finset.mem_Icc, hg]
        have : (n / d : ℕ) ≤ n := Nat.div_le_self _ _
        have : (n / d : ℕ) * d = n := h2
        constructor <;> push_cast <;> nlinarith
      · obtain ⟨h0, h1, h2⟩ := mem_P n d hn hd
        simp only [Finset.mem_Icc, hg]
        have : (n / d : ℕ) ≤ n := Nat.div_le_self _ _
        have : (n / d : ℕ) * d = n := h2
        constructor <;> push_cast <;> nlinarith
    · intro t _ ht
      by_contra hne
      obtain ⟨a, d, h0, h1, h2, h3⟩ := exists_pair n hn t hne
      apply ht
      have hdP : d ∈ P := by
        simp only [hP, Finset.mem_filter, Nat.mem_divisors]
        refine ⟨⟨⟨a, by rw [← h2]; ring⟩, by omega⟩, by nlinarith⟩
      have hnd : n / d = a := by
        apply Nat.div_eq_of_eq_mul_left h0; exact h2.symm
      have hnd' : ((n / d : ℕ) : ℤ) = a := by exact_mod_cast hnd
      simp only [Finset.mem_union, Finset.mem_image]
      rcases h3 with h3 | h3
      · left; exact ⟨d, hdP, by simp only [hg]; rw [hnd']; omega⟩
      · right; exact ⟨d, hdP, by simp only [hg]; rw [hnd']; omega⟩
  have hdisj : Disjoint (P.image g) (P.image (fun d => -g d)) := by
    rw [Finset.disjoint_left]
    intro t h1 h2
    simp only [Finset.mem_image] at h1 h2
    obtain ⟨d, hd, rfl⟩ := h1
    obtain ⟨e, he, hee⟩ := h2
    have := hgpos d hd
    have := hgpos e he
    omega
  have hsum : ∑ t ∈ Icc (-(2 * n : ℤ)) (2 * n), F t =
      -∑ d ∈ P, (((n / d : ℕ) : ℚ) ^ 11 - (d : ℚ) ^ 11) := by
    rw [hsub, Finset.sum_union hdisj, Finset.sum_image hginj,
      Finset.sum_image (fun x hx y hy h => hginj hx hy (neg_injective h))]
    rw [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl (fun d hd => ?_)
    have e : F (-g d) = F (g d) := F_neg n (g d)
    change F (g d) + F (-g d) = _
    rw [e, hFg d hd]; ring
  rw [hsum, rhs_eq n hn]
end RamanujanPetersson
end
end

-- RamanujanPetersson.Modular.EichlerSelberg
section
section
namespace RamanujanPetersson
open Finset
theorem tau_eq_eichlerSelberg (m : ℕ) (hm : 1 ≤ m) :
    tau m = -(1 / 2) * ∑ t ∈ Icc (-(2 * m : ℤ)) (2 * m),
        (symTrace 10 t m : ℂ) * (hurwitz (4 * m - t ^ 2) : ℂ) -
      (1 / 2) * (minDivSum 11 m : ℂ) := by
  obtain ⟨ξ, hS, hA, hB, hC⟩ := exists_pzElement m hm
  have h1 := trace_W10_eq_sigma_add_tau m hm ξ hS hA (algAct_mem_W10 ξ hB)
  rw [trace_W10_eq_trace_V10 ξ hB, trace_V10_eq_classSum m hm ξ hS hC] at h1
  have h2 := congrArg (fun x : ℚ => (x : ℂ)) (sum_symTrace_hurwitzExt_sub m hm)
  push_cast at h2
  simp only [mul_sub, Finset.sum_sub_distrib] at h2
  linear_combination (-(1 : ℂ) / 2) * h1 - (1 / 2 : ℂ) * h2
end RamanujanPetersson
end
end

-- RamanujanPetersson.Modular.SymTraceHomog
section
section
namespace RamanujanPetersson
theorem symTrace_mul_sq (k : ℕ) (c a q : ℤ) :
    symTrace k (c * a) (c ^ 2 * q) = c ^ k * symTrace k a q := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    match k, ih with
    | 0, _ => simp [symTrace]
    | 1, _ => simp [symTrace]
    | (k + 2), ih =>
      simp only [symTrace]
      rw [ih (k + 1) (by omega), ih k (by omega)]
      ring
end RamanujanPetersson
end
end

-- RamanujanPetersson.Modular.HurwitzBasic
section
section
namespace RamanujanPetersson
theorem hurwitz_of_neg {N : ℤ} (hN : N < 0) : hurwitz N = 0 := by
  unfold hurwitz
  rw [ite_eq_right hN.ne]
  apply Finset.sum_eq_zero
  intro x hx
  exfalso
  have := (Finset.mem_filter.1 hx).1
  simp only [Finset.mem_product, Finset.mem_Icc] at this
  omega
theorem hurwitz_three : hurwitz 3 = 1 / 3 := by
  unfold hurwitz; decide +kernel
theorem hurwitz_four : hurwitz 4 = 1 / 2 := by
  unfold hurwitz; decide +kernel
theorem hurwitz_seven : hurwitz 7 = 1 := by
  unfold hurwitz; decide +kernel
theorem hurwitz_eight : hurwitz 8 = 1 := by
  unfold hurwitz; decide +kernel
theorem hurwitz_twelve : hurwitz 12 = 4 / 3 := by
  unfold hurwitz; decide +kernel
theorem hurwitz_fifteen : hurwitz 15 = 2 := by
  unfold hurwitz; decide +kernel
theorem hurwitz_twentythree : hurwitz 23 = 3 := by
  unfold hurwitz; decide +kernel
end RamanujanPetersson
end
end
