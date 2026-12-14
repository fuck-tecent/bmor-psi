import Conjectures.Goldbach.AlpogeAquilaOddQuadraticSplineCapFourVariation.Primitives

section

noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace AquilaSpline

theorem shifted_energy_measurable {h : ℝ → ℝ} (hh : Measurable h) (R : ℝ) :
    Measurable (fun a ↦ energy (R-a) (stepDiff a h)) := by
  let s := {p : ℝ × ℝ | 0 < p.2 ∧ p.2 < R-p.1}
  have hs : MeasurableSet s :=
    (measurableSet_lt (measurable_const (a := (0:ℝ))) (measurable_snd (α := ℝ))).inter
      (measurableSet_lt measurable_snd ((measurable_const (a := R)).sub measurable_fst))
  let G := s.indicator (fun p : ℝ × ℝ ↦ (h p.2 - h (p.2+p.1))^2)
  have hG : Measurable G :=
    ((hh.comp measurable_snd |>.sub (hh.comp (measurable_snd.add measurable_fst))).pow_const 2).indicator hs
  have he (a : ℝ) : energy (R-a) (stepDiff a h) = ∫ x, G (a,x) := by
    rw [energy, ← integral_indicator measurableSet_Ioo]
    rfl
  simpa only [he] using hG.stronglyMeasurable.integral_prod_right'.measurable

theorem shifted_energy_bound {h : ℝ → ℝ} (hh : boundedField h) {R : ℝ} (hR : 0 < R) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ a ∈ Ioo 0 R, energy (R-a) (stepDiff a h) ≤ B := by
  obtain ⟨C,hC⟩ := hh.2
  refine ⟨(2*C)^2 * R, by positivity, fun a ha ↦ ?_⟩
  have hz : 0 ≤ R-a := (sub_pos.mpr ha.2).le
  have hi := (hh.step a).squared.integrable (volume.restrict (Ioo 0 (R-a)))
  calc
    _ ≤ ∫ x in Ioo 0 (R-a), (2*C)^2 := by
      apply setIntegral_mono_on hi (integrable_const _) measurableSet_Ioo
      intro x _
      rw [← sq_abs (stepDiff a h x)]
      exact pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans (by linarith [hC x,hC (x+a)])) _
    _ = (2*C)^2 * (R-a) := by simp [Measure.real, Real.volume_Ioo, hz, mul_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith [ha.1]) (sq_nonneg _)

private theorem integrable_bounded_on {f : ℝ → ℝ} (hm : Measurable f) {R B : ℝ}
    (hb : ∀ a ∈ Ioo 0 R, |f a| ≤ B) : IntegrableOn f (Ioo 0 R) := by
  apply (integrable_const B).mono' hm.aestronglyMeasurable
  exact ae_restrict_of_forall_mem measurableSet_Ioo (fun x hx ↦ by simpa [Real.norm_eq_abs] using hb x hx)

theorem averaged_roots {h : ℝ → ℝ} (hh : boundedField h) {R : ℝ} (hR : 0 < R) :
    (∫⁻ a in Ioo 0 R, ENNReal.ofReal (Real.sqrt (R-a) * Real.sqrt (energy (R-a) (stepDiff a h)))) ≤
      ENNReal.ofReal (R * ((Real.sqrt 2)⁻¹ * (Real.sqrt R * Real.sqrt (energy R h)))) := by
  let E := fun a ↦ energy (R-a) (stepDiff a h)
  let S := fun a : ℝ ↦ Real.sqrt (R-a)
  let T := fun a : ℝ ↦ Real.sqrt (E a)
  have hmE : Measurable E := shifted_energy_measurable hh.1 R
  have hmS : Measurable S := Real.continuous_sqrt.measurable.comp (measurable_const.sub measurable_id)
  have hmT : Measurable T := Real.continuous_sqrt.measurable.comp hmE
  have hE (a : ℝ) : 0 ≤ E a := energy_nonneg _ _
  obtain ⟨B,hB,hbound⟩ := shifted_energy_bound hh hR
  have hsi : IntegrableOn (fun a ↦ S a ^ 2) (Ioo 0 R) := by
    refine integrable_bounded_on (hmS.pow_const 2) (B := R) (fun a ha ↦ ?_)
    change |(Real.sqrt (R-a))^2| ≤ R
    rw [Real.sq_sqrt (sub_nonneg.mpr ha.2.le), abs_of_nonneg (sub_nonneg.mpr ha.2.le)]
    linarith [ha.1]
  have hti : IntegrableOn (fun a ↦ T a ^ 2) (Ioo 0 R) := by
    refine integrable_bounded_on (hmT.pow_const 2) (B := B) (fun a ha ↦ ?_)
    change |(Real.sqrt (E a))^2| ≤ B
    rw [Real.sq_sqrt (hE a), abs_of_nonneg (hE a)]
    exact hbound a ha
  have hprod : IntegrableOn (fun a ↦ S a * T a) (Ioo 0 R) := by
    refine integrable_bounded_on (hmS.mul hmT) (B := Real.sqrt R * Real.sqrt B) (fun a ha ↦ ?_)
    change |Real.sqrt (R-a) * Real.sqrt (E a)| ≤ _
    rw [abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
    exact mul_le_mul (Real.sqrt_le_sqrt (by linarith [ha.1]))
      (Real.sqrt_le_sqrt (hbound a ha)) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hSval : (∫ a in Ioo 0 R, (S a)^2) = R^2/2 := by
    calc
      _ = ∫ a in Ioo 0 R, R-a := setIntegral_congr_fun measurableSet_Ioo
        (fun a ha ↦ Real.sq_sqrt (sub_nonneg.mpr ha.2.le))
      _ = ∫ a in (0 : ℝ)..R, R-a := by
        rw [intervalIntegral.integral_of_le hR.le, integral_Ioc_eq_integral_Ioo]
      _ = _ := by
        rw [intervalIntegral.integral_sub (f := fun _ : ℝ ↦ R) (g := fun a : ℝ ↦ a)
          intervalIntegrable_const (continuous_id.intervalIntegrable 0 R),
          intervalIntegral.integral_const, integral_id]
        simp only [smul_eq_mul, sub_zero, zero_pow (by decide : 2 ≠ 0)]
        ring
  have hTval : (∫ a in Ioo 0 R, (T a)^2) ≤ R * energy R h := by
    simp only [T, Real.sq_sqrt (hE _), E, shifted_energy_integral hh hR]
    linarith [sq_nonneg (∫ x in Ioo 0 R, h x)]
  have hc := cauchy_sqrt hmS hmT (ae_of_all _ (fun _ ↦ Real.sqrt_nonneg _))
    (ae_of_all _ (fun _ ↦ Real.sqrt_nonneg _)) hsi hti
  rw [hSval] at hc
  change (∫⁻ a in Ioo 0 R, ENNReal.ofReal (S a * T a)) ≤ _
  rw [← ofReal_integral_eq_lintegral_ofReal hprod
    (ae_of_all _ fun _ ↦ mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ Real.sqrt (R^2/2) * Real.sqrt (R*energy R h) :=
      hc.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hTval) (Real.sqrt_nonneg _))
    _ = _ := by
      rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq hR.le, Real.sqrt_mul hR.le]
      ring

theorem absMass_decay (m : ℕ) {f p h : ℝ → ℝ} (hp : primitivePair f p h) {R : ℝ} (hR : 0 < R) :
    absMass (m+1) R f ≤ ENNReal.ofReal (((Real.sqrt 2)⁻¹)^m * (Real.sqrt R * Real.sqrt (energy R h))) := by
  induction m generalizing f p h R with
  | zero => simpa only [pow_zero, one_mul] using hp.rank_two_bound hR
  | succ m ih =>
    apply (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_ne_zero_iff.mpr hR) ENNReal.ofReal_ne_top).mp
    rw [absMass_recurrence (m+1) R hp.continuous.measurable]
    let Q : ℝ := (Real.sqrt 2)⁻¹
    have hQ : 0 ≤ Q := by dsimp [Q]; positivity
    calc
      _ ≤ ∫⁻ a in Ioo 0 R, ENNReal.ofReal (Q^m) *
          ENNReal.ofReal (Real.sqrt (R-a) * Real.sqrt (energy (R-a) (stepDiff a h))) := by
        apply setLIntegral_mono' measurableSet_Ioo
        intro a ha
        rw [← ENNReal.ofReal_mul (pow_nonneg hQ m)]
        exact ih (hp.step a) (sub_pos.mpr ha.2)
      _ ≤ _ := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← ENNReal.ofReal_mul hR.le]
        refine (mul_le_mul_right (averaged_roots hp.fieldBound hR) _).trans_eq ?_
        rw [← ENNReal.ofReal_mul (pow_nonneg hQ m)]
        congr 1
        dsimp [Q]
        ring

theorem summable_variation {f p h : ℝ → ℝ} (hp : primitivePair f p h) {R : ℝ} (hR : 0 < R) :
    Summable (variation R f) := by
  let Q : ℝ := (Real.sqrt 2)⁻¹
  have hQ : 0 ≤ Q := by dsimp [Q]; positivity
  have hlt : Q < 1 := by
    dsimp [Q]
    exact inv_lt_one_of_one_lt₀ (by nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2), Real.sqrt_nonneg 2])
  apply (summable_nat_add_iff 1).mp
  apply ((summable_geometric_of_lt_one hQ hlt).mul_right (Real.sqrt R * Real.sqrt (energy R h))).of_nonneg_of_le
  · intro m
    rw [variation_eq_mass _ _ hp.continuous.measurable]
    exact ENNReal.toReal_nonneg
  · intro m
    have hbound := ENNReal.toReal_mono ENNReal.ofReal_ne_top (absMass_decay m hp hR)
    rw [variation_eq_mass _ _ hp.continuous.measurable]
    simpa only [ENNReal.toReal_ofReal (by positivity : 0 ≤ ((Real.sqrt 2)⁻¹)^m *
      (Real.sqrt R * Real.sqrt (energy R h)))] using hbound

end AquilaSpline

end
end

section

noncomputable section

open Set MeasureTheory Finset

namespace AquilaSpline

def shrink : ℝ := (Real.sqrt 2)⁻¹

theorem shrink_nonneg : 0 ≤ shrink := by unfold shrink; positivity

theorem shrink_lt_one : shrink < 1 := by
  unfold shrink
  exact inv_lt_one_of_one_lt₀ (by nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2), Real.sqrt_nonneg 2])

theorem shrink_sq : shrink ^ 2 = 1 / 2 := by
  rw [shrink, inv_pow, Real.sq_sqrt (by norm_num)]
  ring

theorem variation_decay (m : ℕ) {f p h : ℝ → ℝ} (hp : primitivePair f p h) {R : ℝ} (hR : 0 < R) :
    variation R f (m+1) ≤ shrink^m * (Real.sqrt R * Real.sqrt (energy R h)) := by
  have hbound := ENNReal.toReal_mono ENNReal.ofReal_ne_top (absMass_decay m hp hR)
  rw [variation_eq_mass _ _ hp.continuous.measurable]
  simpa only [shrink, ENNReal.toReal_ofReal (by positivity : 0 ≤ ((Real.sqrt 2)⁻¹)^m *
    (Real.sqrt R * Real.sqrt (energy R h)))] using hbound

theorem variation_tail (N : ℕ) {f p h : ℝ → ℝ} (hp : primitivePair f p h)
    {R : ℝ} (hR : 0 < R) :
    (∑' k, variation R f (k+(N+1))) ≤
      (1-shrink)⁻¹ * (shrink^N * (Real.sqrt R * Real.sqrt (energy R h))) := by
  let A := Real.sqrt R * Real.sqrt (energy R h)
  have hs := summable_geometric_of_lt_one shrink_nonneg shrink_lt_one
  calc
    _ ≤ ∑' k : ℕ, shrink^k * (shrink^N*A) := by
      apply ((summable_nat_add_iff _).mpr (summable_variation hp hR)).tsum_le_tsum
        _ (hs.mul_right (shrink^N*A))
      intro k
      simpa [A, Nat.add_assoc, pow_add, mul_assoc] using variation_decay (k+N) hp hR
    _ = _ := by rw [tsum_mul_right, tsum_geometric_of_lt_one shrink_nonneg shrink_lt_one]

theorem variation_tail_odd (N : ℕ) {f p h : ℝ → ℝ} (hp : primitivePair f p h)
    (hodd : ∀ t, f (1-t) = -f t) :
    (∑' j, variation 1 f (j+(2*N+1))) ≤
      2 * (shrink^(2*N+1) * Real.sqrt (energy 1 h)) := by
  let F := fun j : ℕ ↦ variation 1 f (j+(2*N+1))
  have hs : Summable F := (summable_nat_add_iff _).mpr (summable_variation hp zero_lt_one)
  have heven (j : ℕ) : F (2*j) = 0 :=
    even_variation (show Even (2*j+(2*N+1)+1) from ⟨j+N+1,by omega⟩) hodd
  have ho : Summable (fun j ↦ F (2*j+1)) := hs.comp_injective (by
    intro i j h; change 2*i+1 = 2*j+1 at h; omega)
  have hsum : (∑' j, F j) = ∑' j, F (2*j+1) := by
    have he : Summable (fun j ↦ F (2*j)) := hs.comp_injective (by intro i j hij; omega)
    simpa only [heven, tsum_zero, zero_add] using (tsum_even_add_odd he ho).symm
  have hgeom := summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num : (1:ℝ)/2 < 1)
  change (∑' j, F j) ≤ _
  rw [hsum]
  let C := shrink^(2*N+1) * Real.sqrt (energy 1 h)
  calc
    _ ≤ ∑' j : ℕ, (1/2 : ℝ)^j*C := by
      apply ho.tsum_le_tsum
        _ (hgeom.mul_right C)
      intro j
      have hb := variation_decay (2*j+(2*N+1)) hp (R := 1) zero_lt_one
      simpa only [F, C, show 2*j+1+(2*N+1) = 2*j+(2*N+1)+1 by omega, pow_add shrink (2*j),
        pow_mul, shrink_sq, Real.sqrt_one, one_mul, mul_assoc] using hb
    _ = _ := by rw [tsum_mul_right, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num [C]

theorem variation_finite_control (N : ℕ) {f p h : ℝ → ℝ} (hp : primitivePair f p h)
    (hodd : ∀ t, f (1-t) = -f t) :
    (∑' j, variation 1 f j) ≤ ∑ j ∈ range (2*N+1), variation 1 f j +
      2 * (shrink^(2*N+1) * Real.sqrt (energy 1 h)) := by
  rw [← (summable_variation hp zero_lt_one).sum_add_tsum_nat_add (2*N+1)]
  exact add_le_add_right (variation_tail_odd N hp hodd) _

end AquilaSpline

end
end
