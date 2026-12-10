import Conjectures.TwinPrimes.GouRatiosFixedShifts.MovingWindow

open scoped Topology ContDiff
open Set Complex MeasureTheory Filter
namespace GouFixed.Window
noncomputable section

private lemma strip_integral {s : ℂ} (hs : 0<s.re) {v κ ρ : ℝ} (hv : 0<v) (hk : 1≤κ) :
    (∫ u in Ioi (0:ℝ), if v^ρ<u ∧ u≤κ*v^ρ then (u:ℂ)^(s-1) else 0) =
      ((κ:ℂ)^s-1)/s * (v:ℂ)^((ρ:ℂ)*s) := by
  let p := v^ρ
  have hp : 0<p := Real.rpow_pos_of_pos hv _
  have hk0 := zero_lt_one.trans_le hk
  have hpK : p≤κ*p := le_mul_of_one_le_left hp.le hk
  have he : (fun u : ℝ => if p<u ∧ u≤κ*p then (u:ℂ)^(s-1) else 0) =
      (Ioc p (κ*p)).indicator (fun u:ℝ => (u:ℂ)^(s-1)) := by
    funext u; simp [indicator_apply]
  change (∫ u in Ioi (0:ℝ), if p<u ∧ u≤κ*p then _ else _) = _
  rw [he, setIntegral_indicator measurableSet_Ioc, inter_eq_right.mpr (show Ioc p (κ*p) ⊆ Ioi 0 from fun u h => hp.trans h.1)]
  rw [← intervalIntegral.integral_of_le hpK, integral_cpow (Or.inl (by rw [Complex.sub_re,Complex.one_re]; linarith)),sub_add_cancel]
  rw [Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg hk0.le hp.le]
  have hpw : (p:ℂ)^s = (v:ℂ)^((ρ:ℂ)*s) := by
    rw [← Complex.cpow_mul_ofReal_nonneg hv.le]
  rw [hpw]
  ring

theorem box_mellin {s : ℂ} (hs : 0<s.re) {κ ρ : ℝ} (hk : 1≤κ) (hr : 0≤ρ) :
    mellin (fun u => (box κ ρ u : ℂ)) s =
      ((κ:ℂ)^s-1)/s * mellin (fun v => (density v : ℂ)) (1+(ρ:ℂ)*s) := by
  let B := κ*2^ρ
  let μ := volume.restrict (Ioi (0:ℝ))
  let V := fun u : ℝ => (u:ℂ)^(s-1)
  let T (v u : ℝ) : ℂ := if v^ρ<u ∧ u≤κ*v^ρ then (density v:ℂ)*V u else 0
  let bounded := (Icc 1 B).indicator V
  have hcont : ContinuousOn V (Icc 1 B) := by
    intro u hu
    exact (Complex.continuousAt_ofReal_cpow_const u (s-1) (.inr (by linarith [hu.1]))).continuousWithinAt
  have hI : Integrable bounded volume :=
    (integrable_indicator_iff measurableSet_Icc).mpr (hcont.integrableOn_compact isCompact_Icc)
  have hd : Integrable (fun v => (density v:ℂ)) volume := (shape.integrable_normed (μ:=volume)).ofReal
  have hprod := hd.mul_prod (hI.integrableOn (s:=Ioi (0:ℝ)))
  have hm : Measurable (fun p:ℝ×ℝ => T p.1 p.2) := by
    dsimp [T,V]
    apply Measurable.ite
    · exact (measurableSet_lt (show Measurable (fun p:ℝ×ℝ => p.1^ρ) by fun_prop) measurable_snd).inter
        (measurableSet_le measurable_snd (show Measurable (fun p:ℝ×ℝ => κ*p.1^ρ) by fun_prop))
    · exact (Complex.continuous_ofReal.measurable.comp (shape.continuous_normed.measurable.comp measurable_fst)).mul (by fun_prop)
    · exact measurable_const
  have hi : Integrable (fun p:ℝ×ℝ => T p.1 p.2) (volume.prod μ) := by
    apply hprod.norm.mono' hm.aestronglyMeasurable
    refine .of_forall fun ⟨v,u⟩ => ?_
    change ‖T v u‖ ≤ ‖(density v:ℂ)*bounded u‖
    by_cases hv : density v=0
    · simp [T,hv]
    obtain ⟨hv1,hv2⟩ := density_supp hv
    dsimp [T]; split_ifs with hu
    · have hmem : u∈Icc 1 B := ⟨(Real.one_le_rpow hv1 hr).trans hu.1.le,
        hu.2.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (zero_le_one.trans hv1) hv2 hr) (zero_le_one.trans hk))⟩
      simp [bounded,hmem]
    · rw [norm_zero]; exact norm_nonneg _
  have heq (u : ℝ) : V u * (box κ ρ u:ℂ) = ∫ v:ℝ, T v u := by
    unfold box
    rw [← integral_complex_ofReal,← integral_const_mul]
    exact integral_congr_ae (.of_forall fun v => by dsimp [T]; split_ifs <;> simp [mul_comm])
  unfold mellin
  simp only [smul_eq_mul,add_sub_cancel_left]
  change (∫ u in Ioi (0:ℝ), V u * (box κ ρ u:ℂ))=_
  simp_rw [heq]
  rw [← integral_integral_swap hi]
  let c := ((κ:ℂ)^s-1)/s
  have hinner (v:ℝ) : (∫ u in Ioi (0:ℝ), T v u) =
      c*((v:ℂ)^((ρ:ℂ)*s) * density v) := by
    by_cases hv : density v=0
    · simp [T,hv]
    have hv0 := zero_lt_one.trans_le (density_supp hv).1
    have H := strip_integral (ρ:=ρ) hs hv0 hk
    have he : ∀ u, T v u = (density v:ℂ) * (if v^ρ<u ∧ u≤κ*v^ρ then V u else 0) := by
      intro u; unfold T; split_ifs <;> simp
    simp_rw [he]
    rw [integral_const_mul,H]
    dsimp [c]; ring
  simp_rw [hinner]
  rw [integral_const_mul]
  congr 1
  apply Eq.symm
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro v hv
  have hz : density v=0 := by by_contra h; exact hv (zero_lt_one.trans_le (density_supp h).1)
  simp [hz]

theorem radial_mellin {s : ℂ} (hs : 0<s.re) {κ ρ : ℝ} (hk : 1≤κ) (hr : 0≤ρ) :
    let z := s + (1/2:ℂ)
    mellin (fun u => (radial κ ρ u:ℂ)) s =
      ((κ:ℂ)^z-1)/z * mellin (fun v => (density v:ℂ)) (1+(ρ:ℂ)*z) := by
  intro z
  rw [← box_mellin (s:=z) (by dsimp [z]; simp; linarith) hk hr]
  rw [← mellin_cpow_smul (fun u => (box κ ρ u:ℂ)) s (1/2:ℂ)]
  unfold mellin
  apply setIntegral_congr_fun measurableSet_Ioi
  intro u hu
  change _ * (↑(Real.sqrt u * box κ ρ u):ℂ) = _ * ((u:ℂ)^(1/2:ℂ) * (box κ ρ u:ℂ))
  rw [Complex.ofReal_mul,Real.sqrt_eq_rpow,Complex.ofReal_cpow hu.le]
  norm_num

end
end GouFixed.Window
