import Conjectures.Goldbach.Ogp07LocalLaw.Part1Base

namespace OgpLaw
open Filter MeasureTheory
open scoped Classical
noncomputable section

variable {k : ℕ}

private theorem box_compact (k : ℕ) (R : ℝ) : IsCompact (cube k R) :=
  isCompact_univ_pi (fun _ => isCompact_Icc)

private theorem box_volume (k : ℕ) (R : ℝ) (h : 0 ≤ R) :
    volume.real (cube k R) = (2*R)^(k+1) := by
  have hv : (volume (Set.Icc (-R) R)).toReal = 2 * R := by
    change volume.real _ = _
    rw [Real.volume_real_Icc, max_eq_left (by linarith)]
    ring
  rw [Measure.real, cube, volume_pi_pi, ENNReal.toReal_prod]
  simp only [hv, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

private theorem box_cost (k : ℕ) (l : ℝ) (hl : 1 ≤ l) :
    volume.real (cube k (window k l)) * (6 * smallErr l) +
      volume.real (cube k (radius l)) * farErr k l ≤
        (2^(k+1) * 6 + (2 * Real.pi)^(k+1)) / l^(1/3 : ℝ) := by
  have hp : 0 < l := by linarith
  rw [box_volume k _ (by unfold window; positivity), box_volume k _ (by unfold radius; positivity)]
  let d := (1 : ℝ) / (48 * ((k : ℝ) + 4))
  have ha : (l ^ d) ^ (k + 1) / l ^ (5 / 12 : ℝ) ≤ 1 / l ^ (1 / 3 : ℝ) := by
    rw [← Real.rpow_mul_natCast hp.le, ← Real.rpow_sub hp, one_div (l ^ (1/3 : ℝ)), ← Real.rpow_neg hp.le]
    apply Real.rpow_le_rpow_of_exponent_le hl
    dsimp [d]
    push_cast
    field_simp
    linarith [Nat.cast_nonneg (α := ℝ) k]
  have hb : (Real.sqrt l) ^ (k + 1) / l ^ (k+2) ≤ 1 / l ^ (1 / 3 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast hp.le, ← Real.rpow_natCast l (k+2),
      ← Real.rpow_sub hp, one_div (l ^ (1/3 : ℝ)), ← Real.rpow_neg hp.le]
    apply Real.rpow_le_rpow_of_exponent_le hl
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) k]
  have h1 := mul_le_mul_of_nonneg_left ha (show (0 : ℝ) ≤ 2^(k+1) * 6 by positivity)
  have h2 := mul_le_mul_of_nonneg_left hb (show (0 : ℝ) ≤ (2 * Real.pi)^(k+1) by positivity)
  unfold window smallErr radius farErr
  rw [mul_pow, ← mul_assoc 2 Real.pi, mul_pow (2 * Real.pi)]
  dsimp [d] at h1
  convert add_le_add h1 h2 using 1 <;> ring

private def bell (t : Fin (k+1) → ℝ) := Real.exp (-(∑ i, (t i)^2)/4)

private theorem bell_integrable (k : ℕ) : Integrable (bell (k := k)) := by
  have hf : bell (k := k) = fun t => ∏ i, Real.exp (-(1/4 : ℝ) * (t i)^2) := by
    funext t
    rw [bell, ← Real.exp_sum, ← Finset.mul_sum]
    ring_nf
  rw [hf, volume_pi]
  exact Integrable.fintype_prod (f := fun (_ : Fin (k+1)) (x : ℝ) => Real.exp (-(1/4 : ℝ) * x^2))
    (fun _ => integrable_exp_neg_mul_sq (by norm_num))

private theorem limits (k : ℕ) :
    ∀ᶠ N : ℕ in atTop, 1 ≤ L N ∧ window k (L N) ≤ radius (L N) ∧
      ∀ t : Fin (k+1) → ℝ, t ∉ cube k (window k (L N)) →
        ‖gaussian t‖ ≤ bell t / (L N)^(1/3 : ℝ) := by
  have he : 0 < 1 / (48 * ((k : ℝ) + 4)) := by positivity
  filter_upwards [L_grows.eventually (eventually_ge_atTop 1),
    L_grows.eventually ((isLittleO_log_rpow_atTop he).def (show (0 : ℝ) < 1/2 by norm_num))]
    with N h hlog
  have hp : 0 < L N := by linarith
  have hw : 1 ≤ window k (L N) := Real.one_le_rpow h he.le
  refine ⟨h, ?_, ?_⟩
  · unfold window radius
    rw [Real.sqrt_eq_rpow]
    apply le_trans _ (le_mul_of_one_le_left (by positivity) (by linarith [Real.pi_gt_three]))
    apply Real.rpow_le_rpow_of_exponent_le h
    exact one_div_le_one_div_of_le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) k])
  intro t ht
  have hsum : (window k (L N))^2 ≤ ∑ i, (t i)^2 := by
    by_contra! hbad
    apply ht
    intro i _
    have hi := (Finset.single_le_sum (f := fun j => (t j)^2)
      (fun j _ => sq_nonneg _) (Finset.mem_univ i)).trans_lt hbad
    exact Set.mem_Icc.mpr ⟨by nlinarith, by nlinarith⟩
  change ‖Real.log (L N)‖ ≤ 1/2 * ‖window k (L N)‖ at hlog
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg h),
    abs_of_nonneg (by linarith : 0 ≤ window k (L N))] at hlog
  rw [gaussian, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), bell,
    Real.rpow_def_of_pos hp, ← Real.exp_sub, Real.exp_le_exp]
  nlinarith [sq_nonneg (window k (L N) - 1)]

private theorem pointwise_est (l : ℝ) (hl : 1 ≤ l) (hw : window k l ≤ radius l)
    (V : Sample) (A : ℕ × ℕ → Fin (k+1) → ℤ) (a : Fin (k+1) → ℤ)
    (hi : ∀ t ∈ cube k (window k l), ‖phi V A l t - gaussian t‖ ≤ 6 * smallErr l)
    (ho : ∀ t ∈ cube k (radius l), t ∉ cube k (window k l) → ‖phi V A l t‖ ≤ farErr k l)
    (hg : ∀ t : Fin (k+1) → ℝ, t ∉ cube k (window k l) → ‖gaussian t‖ ≤ bell t / l^(1/3 : ℝ))
    (t : Fin (k+1) → ℝ) :
    ‖(cube k (radius l)).indicator (fun x => phi V A l x * star (wave l a x)) t -
      gaussian t * star (wave l a t)‖ ≤
    (cube k (window k l)).indicator (fun _ => 6 * smallErr l) t +
      (cube k (radius l)).indicator (fun _ => farErr k l) t + bell t / l^(1/3 : ℝ) := by
  have hp : 0 < l := by linarith
  have hnorm : ‖star (wave l a t)‖ = 1 := by simp [wave,cis,Complex.norm_exp]
  by_cases h : t ∈ cube k (window k l)
  · have ht : t ∈ cube k (radius l) := by
      intro i hi'
      exact Set.Icc_subset_Icc (neg_le_neg hw) hw (h i hi')
    rw [Set.indicator_of_mem ht, Set.indicator_of_mem h, Set.indicator_of_mem ht,
      ← sub_mul, norm_mul, hnorm, mul_one]
    exact (hi t h).trans (le_trans (le_add_of_nonneg_right (by unfold farErr; positivity))
      (le_add_of_nonneg_right (by unfold bell; positivity)))
  rw [Set.indicator_of_notMem h, zero_add]
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · by_cases ht : t ∈ cube k (radius l)
    · rw [Set.indicator_of_mem ht, Set.indicator_of_mem ht, norm_mul, hnorm, mul_one]
      exact ho t ht h
    · rw [Set.indicator_of_notMem ht, Set.indicator_of_notMem ht, norm_zero]
  · rw [norm_mul, hnorm, mul_one]
    exact hg t h

set_option maxHeartbeats 600000 in
theorem integrate_errors (k : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop,
    ∀ (V : Sample) (A : ℕ × ℕ → Fin (k+1) → ℤ),
      (∀ t ∈ cube k (window k (L N)), ‖phi V A (L N) t - gaussian t‖ ≤ 6 * smallErr (L N)) →
      (∀ t ∈ cube k (radius (L N)), t ∉ cube k (window k (L N)) →
        ‖phi V A (L N) t‖ ≤ farErr k (L N)) →
      ∀ a : Fin (k+1) → ℤ,
        |(L N)^(((k : ℝ)+1)/2) * ((V.filter (fun z => ∀ i, A z i = a i)).card : ℝ) / V.card -
        Real.exp (-(∑ i, ((a i : ℝ)-L N)^2)/(2*L N))/(2*Real.pi)^(((k : ℝ)+1)/2)| ≤
          C/(L N)^(1/3 : ℝ) := by
  let B := ∫ t : Fin (k+1) → ℝ, bell t
  have hb : 0 ≤ B := integral_nonneg (fun _ => (Real.exp_pos _).le)
  refine ⟨2^(k+1) * 6 + (2 * Real.pi)^(k+1) + B, by positivity, ?_⟩
  filter_upwards [limits k] with N h
  obtain ⟨hl,hw,hg⟩ := h
  intro V A hi ho a
  have hp : 0 < L N := by linarith
  let D := cube k (radius (L N))
  let E := cube k (window k (L N))
  have hD : MeasurableSet D := (box_compact k _).measurableSet
  have hE : MeasurableSet E := (box_compact k _).measurableSet
  have hu : Integrable (D.indicator (fun t => phi V A (L N) t * star (wave (L N) a t))) := by
    apply (integrable_indicator_iff hD).mpr
    have hc : Continuous (fun t => phi V A (L N) t * star (wave (L N) a t)) := by
      unfold phi wave cis
      fun_prop
    exact hc.continuousOn.integrableOn_compact (box_compact k _)
  have hv : Integrable (fun t => gaussian t * star (wave (L N) a t)) := by
    refine (integrable_gaussian k).mul_bdd (c := 1) ?_ ?_
    · apply Continuous.aestronglyMeasurable
      unfold wave cis
      fun_prop
    · exact Eventually.of_forall (fun t => by simp [wave,cis,Complex.norm_exp])
  have hx : Integrable (E.indicator (fun _ => 6 * smallErr (L N))) :=
    (integrable_indicator_iff hE).mpr (integrableOn_const (box_compact k _).measure_lt_top.ne)
  have hy : Integrable (D.indicator (fun _ => farErr k (L N))) :=
    (integrable_indicator_iff hD).mpr (integrableOn_const (box_compact k _).measure_lt_top.ne)
  have hz := (bell_integrable k).div_const ((L N)^(1/3 : ℝ))
  rw [← Real.norm_eq_abs, ← Complex.norm_real, Complex.ofReal_sub,
    lattice V A (L N) hp a, gaussian_lattice (L N) hp a, ← sub_div, norm_div, norm_pow,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < 2*Real.pi)]
  apply le_trans (div_le_self (norm_nonneg _) (one_le_pow₀ (by linarith [Real.pi_gt_three])))
  rw [show cube k (Real.pi * Real.sqrt (L N)) = D from rfl, ← integral_indicator hD, ← integral_sub hu hv]
  refine (norm_integral_le_of_norm_le ((hx.add hy).add hz)
    (Eventually.of_forall (pointwise_est (L N) hl hw V A a hi ho hg))).trans ?_
  rw [integral_add' (hx.add hy) hz, integral_add' hx hy, integral_indicator_const _ hE,
    integral_indicator_const _ hD, integral_div, smul_eq_mul, smul_eq_mul, add_div]
  exact add_le_add (box_cost k (L N) hl) le_rfl

end
end OgpLaw
