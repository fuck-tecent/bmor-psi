import Conjectures.Goldbach.KcDeviationSqrtLogExistenceV2.PrimeMinorMoment

open Real Set Filter MeasureTheory

namespace KcSqrtLogComparison

private theorem mem_on {D : Set ℝ} (hD : D ⊆ Icc (0:ℝ) 1)
    {f : ℝ → ℝ} (hf : Continuous f) (p : ENNReal) : MemLp f p (volume.restrict D) := by
  apply MemLp.mono_measure (Measure.restrict_mono hD le_rfl)
  obtain ⟨C,hC⟩ := (isCompact_Icc.image hf.norm).bddAbove
  exact MemLp.of_bound hf.aestronglyMeasurable C
    ((ae_restrict_iff' measurableSet_Icc).mpr (Eventually.of_forall fun x hx => hC ⟨x,hx,rfl⟩))

theorem minor_holder {s : ℕ} (hs : 1 < s) {D B : Set ℝ}
    (hDB : D ⊆ B) (hB : B ⊆ Icc (0:ℝ) 1) {F T : ℝ → ℂ}
    (hF : Continuous F) (hT : Continuous T) {U V : ℝ}
    (hU : (∫ x in Icc (0:ℝ) 1, ‖F x‖^(2*((s:ℝ)/(s-1)))) ≤ U)
    (hV : (∫ x in B, ‖T x‖^s) ≤ V) :
    (∫ x in D, ‖F x‖^2 * ‖T x‖) ≤ U^(1/((s:ℝ)/(s-1))) * V^(1/(s:ℝ)) := by
  let q : ℝ := s/(s-1)
  have hs' : (1:ℝ) < s := by exact_mod_cast hs
  have hc : q.HolderConjugate (s:ℝ) := (Real.HolderConjugate.conjExponent hs').symm
  have hD := hDB.trans hB
  have hh := integral_mul_le_Lp_mul_Lq_of_nonneg hc
    (Eventually.of_forall fun x => sq_nonneg ‖F x‖) (Eventually.of_forall fun x => norm_nonneg (T x))
    (mem_on hD (hF.norm.pow 2) _) (mem_on hD hT.norm _)
  have hpow (x : ℝ) : (‖F x‖^2)^q = ‖F x‖^(2*q) := by
    rw [← Real.rpow_natCast ‖F x‖ 2, ← Real.rpow_mul (norm_nonneg _)]
    norm_num
  simp only [hpow,Real.rpow_natCast] at hh
  have hnon : 0 ≤ 2*q := by have := hc.pos; positivity
  have hfint : IntegrableOn (fun x => ‖F x‖^(2*q)) (Icc (0:ℝ) 1) :=
    (hF.norm.rpow_const (fun _ => Or.inr hnon)).continuousOn.integrableOn_compact isCompact_Icc
  have h1 := (setIntegral_mono_set hfint (Eventually.of_forall fun x => Real.rpow_nonneg (norm_nonneg _) _) (Eventually.of_forall hD)).trans hU
  have htint : IntegrableOn (fun x => ‖T x‖^s) B :=
    ((hT.norm.pow s).continuousOn.integrableOn_compact isCompact_Icc).mono_set hB
  have h2 := (setIntegral_mono_set htint (Eventually.of_forall fun x => pow_nonneg (norm_nonneg _) _) (Eventually.of_forall hDB)).trans hV
  exact hh.trans (mul_le_mul
    (Real.rpow_le_rpow (integral_nonneg fun _ => by positivity) h1 (by have := hc.pos; positivity))
    (Real.rpow_le_rpow (integral_nonneg fun _ => by positivity) h2 (by positivity))
    (Real.rpow_nonneg (integral_nonneg fun _ => by positivity) _)
    (Real.rpow_nonneg ((integral_nonneg fun _ => by positivity).trans h1) _))

end KcSqrtLogComparison
