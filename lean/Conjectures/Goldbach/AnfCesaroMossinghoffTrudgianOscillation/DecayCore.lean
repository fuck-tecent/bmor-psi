import Conjectures.Goldbach.AnfCesaroMossinghoffTrudgianOscillation.Generate

/-!
A local monotonicity lemma. Integrability of the deviation at the single
real argument 1 suffices here. A large deviation persists on one of the
two neighbouring intervals of length δt, and consumes a fixed amount of
the remaining integral there.
-/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace CesOsc.Decay

lemma antitone_P : AntitoneOn P (Ioi 0) := by
  intro x hx y hy hxy
  exact (summable_P hy).tsum_le_tsum (fun n =>
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonpos_left hxy (neg_nonpos.mpr (Nat.cast_nonneg n))))
      ArithmeticFunction.vonMangoldt_nonneg) (summable_P hx)

lemma absD_integrable (h : good01 D 1) :
    IntegrableOn (fun t => |D t|) (Ioc (0 : ℝ) 1) := by
  unfold good01 IntegrableOn at h
  simpa [IntegrableOn, Complex.norm_real, Real.norm_eq_abs] using h.norm

lemma small_mass (hg : IntegrableOn (fun t => |D t|) (Ioc (0 : ℝ) 1)) :
    Tendsto (fun t : ℝ => ∫ x in Ioc 0 (2*t), |D x|) (𝓝[>] 0) (𝓝 0) := by
  have hI : IntegrableOn (fun t => |D t|) (Icc (0 : ℝ) 1) :=
    (integrableOn_Icc_iff_integrableOn_Ioc).mpr hg
  have hc := (intervalIntegral.continuousOn_primitive hI) (0 : ℝ)
    (show (0:ℝ) ∈ Icc (0:ℝ) 1 from ⟨le_rfl, zero_le_one⟩)
  have ht : Tendsto (fun t : ℝ => 2 * t) (𝓝[>] 0) (𝓝[Icc 0 1] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa using (tendsto_nhdsWithin_of_tendsto_nhds
        (s := Ioi (0:ℝ)) ((continuous_const.mul continuous_id).tendsto (0 : ℝ))
        (a := 0) (f := fun t : ℝ => 2 * t))
    · filter_upwards [Ioc_mem_nhdsGT (show (0 : ℝ) < 1/2 by norm_num)] with t ht
      exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  simpa [Function.comp_def] using hc.tendsto.comp ht

lemma local_lower (hg : IntegrableOn (fun t => |D t|) (Ioc (0 : ℝ) 1))
    {t δ a b c : ℝ} (ht : 0 < t) (ht' : 2*t ≤ 1) (hd : 0 < δ)
    (ha : 0 ≤ a) (hb : b ≤ 2*t) (hlen : b-a = δ*t)
    (h : ∀ x ∈ Ioc a b, c ≤ t * |D x|) :
    δ * c ≤ ∫ x in Ioc 0 (2*t), |D x| := by
  have hs : Ioc a b ⊆ Ioc (0 : ℝ) (2*t) := Ioc_subset_Ioc ha hb
  have hi := hg.mono_set (Ioc_subset_Ioc le_rfl ht')
  have h' : 0 ≤ b-a := hlen.symm ▸ (mul_pos hd ht).le
  calc
    δ * c = ∫ _x in Ioc a b, c / t := by
      rw [setIntegral_const, Real.volume_real_Ioc, max_eq_left h', hlen, smul_eq_mul]
      field_simp
    _ ≤ ∫ x in Ioc a b, |D x| :=
      setIntegral_mono_on (integrableOn_const measure_Ioc_lt_top.ne) (hi.mono_set hs)
        measurableSet_Ioc (fun x hx => (div_le_iff₀' ht).mpr (h x hx))
    _ ≤ _ := setIntegral_mono_set hi (Eventually.of_forall fun _ => abs_nonneg _)
      (Eventually.of_forall fun _ hx => hs hx)

lemma left_bound (hg : IntegrableOn (fun t => |D t|) (Ioc (0 : ℝ) 1))
    {t δ : ℝ} (ht : 0 < t) (ht' : 2*t ≤ 1) (hd : 0 < δ) (hd' : δ ≤ 1/2) :
    δ * (t * D t - 2*δ) ≤ ∫ x in Ioc 0 (2*t), |D x| := by
  have ha : 0 ≤ (1-δ)*t := mul_nonneg (by linarith) ht.le
  refine local_lower hg ht ht' hd ha (show t ≤ 2*t by linarith) (by ring) ?_
  intro x hx
  have hxp := lt_of_le_of_lt ha hx.1
  have hp := mul_le_mul_of_nonneg_left (antitone_P hxp ht hx.2) ht.le
  have hfrac : t * (1 / x) ≤ 1 + 2*δ := by
    rw [← mul_div_assoc, mul_one, div_le_iff₀ hxp]
    calc
      t ≤ (1 + 2*δ) * ((1-δ)*t) := by
        rw [← mul_assoc]
        exact le_mul_of_one_le_left ht.le (by nlinarith)
      _ ≤ _ := mul_le_mul_of_nonneg_left hx.1.le (by positivity)
  have hD := mul_le_mul_of_nonneg_left (le_abs_self (D x)) ht.le
  have he : t * (1 / t) = 1 := by field_simp
  unfold D at *
  linarith

lemma right_bound (hg : IntegrableOn (fun t => |D t|) (Ioc (0 : ℝ) 1))
    {t δ : ℝ} (ht : 0 < t) (ht' : 2*t ≤ 1) (hd : 0 < δ) (hd' : δ ≤ 1/2) :
    δ * (-(t * D t) - 2*δ) ≤ ∫ x in Ioc 0 (2*t), |D x| := by
  have hb : (1+δ)*t ≤ 2*t := mul_le_mul_of_nonneg_right (by linarith) ht.le
  refine local_lower hg ht ht' hd ht.le hb (by ring) ?_
  intro x hx
  have hxp := lt_trans ht hx.1
  have hp := mul_le_mul_of_nonneg_left (antitone_P ht hxp hx.1.le) ht.le
  have hfrac : 1 - δ ≤ t * (1 / x) := by
    rw [← mul_div_assoc, mul_one, le_div_iff₀ hxp]
    calc
      (1 - δ) * x ≤ (1 - δ) * ((1+δ)*t) :=
        mul_le_mul_of_nonneg_left hx.2 (by linarith)
      _ ≤ _ := by
        rw [← mul_assoc]
        exact mul_le_of_le_one_left ht.le (by nlinarith)
  have hD := mul_le_mul_of_nonneg_left (neg_le_abs (D x)) ht.le
  have he : t * (1 / t) = 1 := by field_simp
  unfold D at *
  linarith

theorem tendsto_of_good (h : good01 D 1) :
    Tendsto (fun t : ℝ => t * D t) (𝓝[>] 0) (𝓝 0) := by
  have hg := absD_integrable h
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  let δ : ℝ := min (ε/4) (1/2)
  have hd : 0 < δ := lt_min (by positivity) (by norm_num)
  have hd' : δ ≤ 1/2 := min_le_right _ _
  have hdε : δ ≤ ε/4 := min_le_left _ _
  filter_upwards [Ioc_mem_nhdsGT (show (0 : ℝ) < 1/2 by norm_num),
    (small_mass hg).eventually_lt_const (mul_pos hd (half_pos hε))] with t ht hmass
  have ht' : 2*t ≤ 1 := by linarith [ht.2]
  have h₁ := lt_of_mul_lt_mul_left ((left_bound hg ht.1 ht' hd hd').trans_lt hmass) hd.le
  have h₂ := lt_of_mul_lt_mul_left ((right_bound hg ht.1 ht' hd hd').trans_lt hmass) hd.le
  rw [Real.dist_eq, sub_zero, abs_lt]
  constructor <;> linarith

end CesOsc.Decay
