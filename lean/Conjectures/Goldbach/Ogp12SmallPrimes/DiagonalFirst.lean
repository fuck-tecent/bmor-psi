import Conjectures.Goldbach.Ogp12SmallPrimes.Volume
import Conjectures.Goldbach.Ogp12SmallPrimes.Excluded

namespace Conjectures.Goldbach.Ogp12SmallPrimes_aux.Ellipse

open Finset Filter
open Conjectures.Goldbach.Ogp12DiagonalWeighted_aux (tau one_le_tau harmonic_majorant ap_divisor_moment smallCut largeCut moduli unitModuli mem_moduli divisorWeight leading constantPart log_large power_saving logarithmic_power)
open Gaussian (typeI_cut_bounds weight_bound)
noncomputable section

variable {β : ℕ} {θ E X : ℝ}

def CoefficientSaving (θ E : ℝ) : Prop := ∀ j : ℕ, ∀ᶠ X : ℝ in atTop,
  ∀ β : ℕ, 1 ≤ β → (β : ℝ) ≤ Real.log X ^ E → ∀ q ∈ moduli X θ,
  |logCoeff β (smallCut X θ) (largeCut X) q| +
    |mainCoeff β (smallCut X θ) (largeCut X) q - normalizer β q| ≤ 1 / Real.log X ^ j

lemma mainCoeff_bound (β U V q : ℕ) (hx : 1 ≤ X) (hl : 1 ≤ Real.log X) (hu : U * V ≤ ⌊X⌋₊) :
    |mainCoeff β U V q| ≤ 24 * Real.log X ^ 3 := by
  have hx0 : 0 < X := by linarith
  have hl0 : 0 < Real.log X := by linarith
  have hn : 1 ≤ ⌊X⌋₊ := Nat.le_floor (by simpa)
  have hs : labels U V q ⊆ Icc 1 ⌊X⌋₊ := Subset.trans (filter_subset _ _) (Icc_subset_Icc_right hu)
  have hm : (∑ d ∈ Icc 1 ⌊X⌋₊, tau d / d) ≤ (1 + Real.log ⌊X⌋₊) ^ 2 := by
    simpa using harmonic_majorant hn 1
  have hlog := Real.log_le_log (Nat.cast_pos.mpr hn) (Nat.floor_le hx0.le)
  have hlog' := Real.log_nonneg (Nat.one_le_cast.mpr hn)
  calc
    _ ≤ ∑ d ∈ labels U V q, 6 * Real.log X * (tau d / d) := by
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun d hd => ?_)
      obtain ⟨hd, hd'⟩ := mem_Icc.mp (hs hd)
      have hc : |constantPart U V d| ≤ 3 * Real.log X := by
        simpa [divisorWeight] using weight_bound (U := U) (V := V) hd
          ((Real.log_le_log (Nat.cast_pos.mpr hd) (Nat.cast_le.mpr hd')).trans hlog) (le_refl 1)
          (show Real.log (1 : ℕ) ≤ Real.log X by simpa using hl0.le)
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ ((roots β d).card : ℝ) / d)]
      exact (mul_le_mul hc (div_le_div_of_nonneg_right (roots_divisor_bound β hd) (by positivity))
        (by positivity) (by positivity)).trans_eq (by ring)
    _ ≤ 6 * Real.log X * (2 * Real.log X) ^ 2 := by
      rw [← mul_sum]
      refine mul_le_mul_of_nonneg_left ((sum_le_sum_of_subset_of_nonneg hs
        (fun _ _ _ => by unfold tau; positivity)).trans (hm.trans ?_)) (by positivity)
      exact pow_le_pow_left₀ (by positivity) (by linarith) 2
    _ = _ := by ring

lemma normalizer_bound (hθ : 0 ≤ θ) (hθ' : θ < 1 / 8) (h : CoefficientSaving θ E) :
    ∀ᶠ X : ℝ in atTop, ∀ β : ℕ, 1 ≤ β → (β : ℝ) ≤ Real.log X ^ E → ∀ q ∈ moduli X θ,
      |normalizer β q| ≤ 25 * Real.log X ^ 3 := by
  filter_upwards [eventually_ge_atTop 1, log_large 1, h 0] with X hx hl h0
  intro β hb hbx q hq
  have he := h0 β hb hbx q hq
  rw [pow_zero, div_one] at he
  have hd := (typeI_cut_bounds hx hθ hθ').2.2
  have hh := mainCoeff_bound β _ _ q hx hl hd
  have hs := abs_sub_le (normalizer β q) (mainCoeff β (smallCut X θ) (largeCut X) q) 0
  rw [sub_zero, sub_zero, abs_sub_comm] at hs
  linarith [one_le_pow₀ hl (n := 3), abs_nonneg (logCoeff β (smallCut X θ) (largeCut X) q)]

lemma small_bound (E : ℝ) :
    ∀ᶠ X : ℝ in atTop, ∀ β : ℕ, (β : ℝ) ≤ Real.log X ^ E → (β : ℝ) ≤ X ^ (3 / 8 : ℝ) := by
  filter_upwards [log_large 1, logarithmic_power (by norm_num : (0 : ℝ) < 3 / 8) 1 ⌈E⌉₊] with X hl hx
  intro β hb
  rw [one_mul] at hx
  refine hb.trans ((Real.rpow_le_rpow_of_exponent_le hl (Nat.le_ceil E)).trans ?_)
  rwa [Real.rpow_natCast]

lemma primitive_card (hb : 1 ≤ β) (hbx : (β : ℝ) ≤ X ^ (3 / 8 : ℝ)) (q c : ℕ) :
    ((primitive β X q c).card : ℝ) ≤ 4 * ∑ n ∈ Icc 1 ⌊X⌋₊ with n % q = c % q, tau n ^ 3 := by
  let S := primitive β X q c
  let T := (Icc 1 ⌊X⌋₊).filter fun n => n % q = c % q
  have hm : ∀ z ∈ S, value β z ∈ T := by
    intro z hz
    have hp := (mem_filter.mp (mem_filter.mp hz).1).1
    exact mem_filter.mpr ⟨box_value (by omega) hp, ((mem_box (by omega : 1 ≤ β)).mp hp).2.2⟩
  calc
    _ = ∑ _z ∈ S, (1 : ℝ) := by simp [S]
    _ ≤ 4 * ∑ n ∈ T, tau n ^ 3 := by
      rw [← sum_fiberwise_of_maps_to hm (fun _ => (1 : ℝ)), mul_sum]
      refine sum_le_sum fun n hn => ?_
      have hn' := (mem_Icc.mp (mem_filter.mp hn).1).1
      rw [sum_const, nsmul_eq_mul, mul_one]
      refine le_trans (b := 4 * tau n) ?_ ?_
      · have hc := fiber_bound (by omega : 1 ≤ β) hn' (S.filter fun z => value β z = n) (by
          intro z hz
          obtain ⟨hz, he⟩ := mem_filter.mp hz
          have hu := (mem_filter.mp (mem_filter.mp hz).1).2.1.pos
          have hp := primitive_coprime (by omega : 1 ≤ β) hbx hz
          exact ⟨hu, he ▸ hp, he⟩)
        unfold tau; exact_mod_cast hc
      · exact mul_le_mul_of_nonneg_left (le_self_pow₀ (one_le_tau hn') (by decide : 3 ≠ 0)) (by norm_num)

lemma count_primitive (hb : 1 ≤ β) (hbx : (β : ℝ) ≤ X ^ (3 / 8 : ℝ)) (hx : 1 ≤ X) (hθ : 0 ≤ θ) (hθ' : θ < 1 / 8) (c : ℕ → ℕ) :
    ∑ q ∈ unitModuli X θ c, ((primitive β X q (c q)).card : ℝ) ≤
      12 * X * (1 + Real.log X) ^ 64 := by
  have hx' : 0 < X := by linarith
  obtain ⟨hr, _⟩ := modulus_range hx hθ (by linarith)
  have hr' : (⌊X ^ θ⌋₊ : ℝ) ^ 2 ≤ X := by
    refine (pow_le_pow_left₀ (by positivity) (Nat.floor_le (by positivity : 0 ≤ X ^ θ)) 2).trans ?_
    rw [← Real.rpow_mul_natCast hx'.le]
    exact (Real.rpow_le_rpow_of_exponent_le hx (by push_cast; linarith : θ * (↑(2 : ℕ) : ℝ) ≤ 1)).trans_eq
      (Real.rpow_one X)
  have hs : unitModuli X θ c ⊆ Icc 1 ⌊X ^ θ⌋₊ := filter_subset _ _
  refine (sum_le_sum (fun q _ => primitive_card hb hbx q (c q))).trans ?_
  rw [← mul_sum]
  exact (mul_le_mul_of_nonneg_left (ap_divisor_moment hr hr' hs c) (by norm_num : (0 : ℝ) ≤ 4)).trans_eq
    (by ring)

lemma axis_bounds (hb : 1 ≤ β) (hx : 1 ≤ X) (hl : 1 ≤ Real.log X) (q c : ℕ) :
    |axisSum β X q c| ≤ ((primitive β X q c).card : ℝ) * Real.log X ^ 2 ∧
    |axisLogSum β X q c| ≤ ((primitive β X q c).card : ℝ) * Real.log X ^ 2 := by
  have hcast (n : ℕ) (hn : n ∈ Icc 1 ⌊X⌋₊) : |Real.log n| ≤ Real.log X := by
    obtain ⟨hn, hm⟩ := mem_Icc.mp hn
    rw [abs_of_nonneg (Real.log_nonneg (Nat.one_le_cast.mpr hn))]
    exact Real.log_le_log (Nat.cast_pos.mpr hn) ((Nat.cast_le.mpr hm).trans (Nat.floor_le (by linarith)))
  have hpair {z : ℕ × ℤ} (hz : z ∈ primitive β X q c) : z ∈ box β X q c :=
    (mem_filter.mp (mem_filter.mp hz).1).1
  rw [← nsmul_eq_mul, ← sum_const]
  constructor
  · refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun _ _ => ?_)
    rw [abs_one]
    exact one_le_pow₀ hl
  · refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun z hz => ?_)
    exact (hcast _ (box_value (by omega) (hpair hz))).trans (le_self_pow₀ hl (by decide : 2 ≠ 0))

def scalarError (β : ℕ) (X θ : ℝ) (q c : ℕ) : ℝ :=
  axisLogSum β X q c * logCoeff β (smallCut X θ) (largeCut X) q +
    axisSum β X q c * (mainCoeff β (smallCut X θ) (largeCut X) q - normalizer β q)

theorem scalar_estimate (hθ : 0 ≤ θ) (hθ' : θ < 1 / 8) (h : CoefficientSaving θ E) :
    UnitSaving θ E (fun β X => scalarError β X θ) := by
  intro j
  filter_upwards [eventually_gt_atTop 1, log_large (12 * 2 ^ 64),
    h (67 + j), small_bound E] with X hx hl he hs
  intro β hb' hbx c
  have hl' : 1 ≤ Real.log X := by linarith
  have hlog := Real.log_pos hx
  have hx' : 0 < X := by linarith
  calc
    _ ≤ ∑ q ∈ unitModuli X θ c, ((primitive β X q (c q)).card : ℝ) *
        Real.log X ^ 2 * (1 / Real.log X ^ (67 + j)) := by
      refine sum_le_sum fun q hq => ?_
      obtain ⟨ha, hb⟩ := axis_bounds hb' hx.le hl' q (c q)
      refine (abs_add_le _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_left
        (he β hb' hbx q (mem_filter.mp hq).1) (by positivity)))
      rw [abs_mul, abs_mul, mul_add]
      exact add_le_add (mul_le_mul_of_nonneg_right hb (abs_nonneg _))
        (mul_le_mul_of_nonneg_right ha (abs_nonneg _))
    _ ≤ 12 * X * (2 * Real.log X) ^ 64 * Real.log X ^ 2 * (1 / Real.log X ^ (67 + j)) := by
      rw [← sum_mul, ← sum_mul]
      have hh := count_primitive hb' (hs β hbx) hx.le hθ hθ' c
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (hh.trans (by gcongr; linarith)) (sq_nonneg _)) (by positivity)
    _ = 12 * 2 ^ 64 * (X / Real.log X ^ (1 + j)) := by
      rw [mul_pow, pow_add, pow_add]; field_simp
    _ ≤ Real.log X * (X / Real.log X ^ (1 + j)) := by gcongr
    _ = _ := by rw [pow_add, pow_one]; field_simp

theorem axis_saving (hθ : 0 ≤ θ) (hθ' : θ < 1 / 8) (h : CoefficientSaving θ E) :
    UnitSaving θ E (fun β X q c => axisSum β X q c * normalizer β q - model β X q c) := by
  obtain ⟨B, hB, hb⟩ := axis_discrepancy
  intro j
  have hlarge := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 3 / 8)).eventually
    (eventually_ge_atTop 2)
  filter_upwards [eventually_ge_atTop 4, log_large 1, hlarge, normalizer_bound hθ hθ' h,
    power_saving (by linarith : 7 / 8 + θ < 1) (B * 25 * 2 ^ 8) 13 j] with X hx hl hx' hnorm he
  intro β hβ hbx c
  let : NeZero β := ⟨by omega⟩
  have hx1 : 1 ≤ X := by linarith
  have hx0 : 0 < X := by linarith
  have hl' : 0 < Real.log X := by linarith
  let N := ⌊X ^ θ⌋₊
  obtain ⟨hN, hNX⟩ := modulus_range hx1 hθ (by linarith)
  have hmass : ∑ q ∈ unitModuli X θ c, tau q ^ 3 ≤ X ^ θ * (2 * Real.log X) ^ 8 := by
    calc
      _ ≤ ∑ q ∈ unitModuli X θ c, X ^ θ * (tau q ^ 3 / q) := by
        refine sum_le_sum fun q hq => ?_
        obtain ⟨hq, hq'⟩ := (mem_moduli hx1).mp (mem_filter.mp hq).1
        have hqr : (0 : ℝ) < q := Nat.cast_pos.mpr hq
        rw [← mul_div_assoc, le_div_iff₀ hqr, mul_comm]
        exact mul_le_mul_of_nonneg_right hq' (by unfold tau; positivity)
      _ ≤ ∑ q ∈ Icc 1 N, X ^ θ * (tau q ^ 3 / q) :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by unfold tau; positivity)
      _ ≤ _ := by
        rw [← mul_sum]
        refine mul_le_mul_of_nonneg_left ((harmonic_majorant hN 3).trans ?_) (by positivity)
        have hn : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hN
        have hlog := Real.log_nonneg hn
        have he' : Real.log N ≤ Real.log X := Real.log_le_log (zero_lt_one.trans_le hn) hNX
        exact pow_le_pow_left₀ (by positivity) (by linarith) 8
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left hmass (by positivity :
    0 ≤ B * 25 * Real.log X ^ 5 * X ^ (7 / 8 : ℝ))).trans ?_)
  · rw [mul_sum]
    refine sum_le_sum fun q hq => ?_
    obtain ⟨hq, hc⟩ := mem_filter.mp hq
    have hn := hnorm β hβ hbx q hq
    obtain ⟨hq, hqX⟩ := (mem_moduli hx1).mp hq
    have hd := hb (β := β) hx hl hx' hq (hqX.trans (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith))) hc
    rw [normalization β hq hc, ← sub_mul, abs_mul]
    refine (mul_le_mul hd hn (abs_nonneg _) ((abs_nonneg _).trans hd)).trans ?_
    refine le_trans (b := B * 25 * Real.log X ^ 5 * X ^ (7 / 8 : ℝ) * tau q) (by exact le_of_eq (by ring)) ?_
    exact mul_le_mul_of_nonneg_left (le_self_pow₀ (one_le_tau hq) (by decide : 3 ≠ 0)) (by positivity)
  · rw [Real.rpow_add hx0] at he
    exact le_trans (le_of_eq (by ring)) he

theorem first_estimate (hθ : 0 ≤ θ) (hθ' : θ < 1 / 8) (h : CoefficientSaving θ E) :
    UnitSaving θ E (FirstError θ) := by
  intro j
  filter_upwards [eventually_ge_atTop 1, log_large 3, small_bound E, high_saving (E := E) hθ hθ' (j + 1),
    scalar_estimate hθ hθ' h (j + 1), axis_saving hθ hθ' h (j + 1)] with X hx hl hβ hh' hs' ha'
  intro β hb hbx c
  have hl' : 0 < Real.log X := by linarith
  have hx' : 0 < X := by linarith
  refine le_trans ?_ ((add_le_add (hh' β hb hbx c) (add_le_add (hs' β hb hbx c) (ha' β hb hbx c))).trans ?_)
  · rw [← sum_add_distrib, ← sum_add_distrib]
    refine sum_le_sum fun q hq => ?_
    rw [FirstError, first_modes hx hθ' (by omega : 1 ≤ β) (hβ β hbx) (mem_filter.mp hq).2]
    refine le_trans ?_ ((abs_add_le (highSum β X θ q (c q))
      (scalarError β X θ q (c q) + (axisSum β X q (c q) * normalizer β q - model β X q (c q)))).trans
      (add_le_add_right (abs_add_le _ _) _))
    unfold scalarError; exact le_of_eq (congrArg abs (by ring))
  · rw [pow_succ]; field_simp; linarith

end
end Conjectures.Goldbach.Ogp12SmallPrimes_aux.Ellipse
