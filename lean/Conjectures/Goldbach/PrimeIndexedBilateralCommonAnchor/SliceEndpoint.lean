import Conjectures.Goldbach.PrimeIndexedBilateralCommonAnchor.MellinCell
import Conjectures.Goldbach.PrimeIndexedBilateralCommonAnchor.SliceTransport

open Finset

namespace BilateralAnchor.Cost

open Mellin

variable {ι : Type*} [Fintype ι] {K w : ℕ} [NeZero K]
  {δ N x : ℝ} {z : ZMod K} {y : ι → ℝ}

theorem slice_bucket_sum (hj : Fintype.card ι ≤ 10) (hd : 0 < δ) (hy : ∀ i, 1 ≤ y i) :
    Real.log (∏ i, y i) ≤ δ * (∑ i, bucket δ (y i) : ℕ) ∧
      δ * (∑ i, bucket δ (y i) : ℕ) ≤ Real.log (∏ i, y i) + 10*δ := by
  have hn : ∀ i ∈ univ, y i ≠ 0 := fun i _ => (zero_lt_one.trans_le (hy i)).ne'
  rw [Real.log_prod hn, Nat.cast_sum, mul_sum]
  constructor
  · exact sum_le_sum fun i _ => sub_nonneg.mp (bucket_gap hd (hy i)).1
  · rw [← sub_le_iff_le_add', ← sum_sub_distrib]
    refine (sum_le_card_nsmul _ _ δ (fun i _ => (bucket_gap hd (hy i)).2)).trans ?_
    rw [card_univ, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hj) hd.le

private theorem val_in_segment {s : ZMod K} (hz : z.val+w ≤ K) :
    (s-z).val < w ↔ z.val ≤ s.val ∧ s.val < z.val + w := by
  constructor
  · intro h
    have he := ZMod.val_add_of_lt (a:=z) (b:=s-z) (by omega)
    rw [add_sub_cancel] at he
    omega
  · rintro ⟨h,h'⟩
    rw [ZMod.val_sub h]
    omega

theorem slice_segment_zero (hz : z.val+w ≤ K) (hk : ∑ i, bucket δ (y i) < K) :
    segment K w 0 ((∑ i, (bucket δ (y i) : ZMod K)) - z) =
      if z.val ≤ ∑ i, bucket δ (y i) ∧ (∑ i, bucket δ (y i)) < z.val+w then 1 else 0 := by
  rw [Mellin.segment, ← Nat.cast_sum]
  simp only [val_in_segment hz, ZMod.val_natCast_of_lt hk,
    zero_mul, Real.exp_zero, Complex.ofReal_one]

private theorem slice_lower_edge {u v : ℝ} (hv : 0 < v) (hu : 0 < u)
    (hsmall : δ * u ≤ 1/50) (h : Real.log u ≤ Real.log v + 10*δ) :
    u - 1 < v := by
  have he := Real.exp_le_exp.mpr (show Real.log u + -(10*δ) ≤ Real.log v by linarith)
  rw [Real.exp_add, Real.exp_log hu, Real.exp_log hv] at he
  have hg := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-(10*δ))) hu.le
  linarith

/-- Moving both endpoints to the logarithmic grid only changes the weight
on two intervals of length three, uniformly in the number of grid points. -/
theorem slice_segment_disagree (hj : Fintype.card ι ≤ 10) (hd : 0 < δ)
    (hdN : δ*N ≤ 1/100) (hx : 0 < x) (hxN : x ≤ N) (hs : Real.exp (δ*w) ≤ 2)
    (hz : z.val+w ≤ K) (hl : Real.log x ≤ δ*z.val) (hu : δ*z.val < Real.log (x+1))
    (hy : ∀ i, 1 ≤ y i) (hk : ∑ i, bucket δ (y i) < K)
    (hne : segment K w 0 ((∑ i, (bucket δ (y i) : ZMod K)) - z) ≠
      if (∏ i, y i) ∈ Set.Ioc x (x*Real.exp (δ*w)) then (1:ℂ) else 0) :
    (∏ i, y i) ∈ Set.Ioc (x-1) (x+2) ∨
      (∏ i, y i) ∈ Set.Ioc (x*Real.exp (δ*w)-1) (x*Real.exp (δ*w)+2) := by
  have hp : 0 < ∏ i, y i := prod_pos fun i _ => zero_lt_one.trans_le (hy i)
  have ht : δ*x ≤ 1/100 := (mul_le_mul_of_nonneg_left hxN hd.le).trans hdN
  have hr : δ*(x*Real.exp (δ*w)) ≤ 1/50 := by
    rw [← mul_assoc]
    linarith [mul_le_mul_of_nonneg_left hs (mul_pos hd hx).le]
  have ⟨h₁,h₂⟩ := slice_bucket_sum hj hd hy
  rw [slice_segment_zero hz hk] at hne
  split_ifs at hne with hg hm hm
  · exact (hne rfl).elim
  · have h₃ := mul_le_mul_of_nonneg_left (Nat.cast_le (α:=ℝ) |>.mpr hg.1) hd.le
    have h₄ := mul_lt_mul_of_pos_left (Nat.cast_lt (α:=ℝ) |>.mpr hg.2) hd
    rw [Nat.cast_add, mul_add] at h₄
    by_cases h : x < ∏ i, y i
    · have hv := lt_of_not_ge (fun h' => hm ⟨h,h'⟩)
      have he := Real.exp_lt_exp.mpr
        (show Real.log (∏ i, y i) < Real.log (x+1) + δ*w by linarith)
      rw [Real.exp_log hp, Real.exp_add, Real.exp_log (by positivity : 0 < x+1)] at he
      exact Or.inr ⟨by linarith, by linarith⟩
    · exact Or.inl ⟨slice_lower_edge (δ:=δ) hp hx (by linarith) (by linarith), by linarith⟩
  · rcases not_and_or.mp hg with h | h
    · have h₃ := mul_lt_mul_of_pos_left (Nat.cast_lt (α:=ℝ) |>.mpr (lt_of_not_ge h)) hd
      have he := Real.exp_lt_exp.mpr (show Real.log (∏ i, y i) < Real.log (x+1) by linarith)
      rw [Real.exp_log hp, Real.exp_log (by positivity : 0 < x+1)] at he
      exact Or.inl ⟨by linarith [hm.1], by linarith⟩
    · have h₄ := mul_le_mul_of_nonneg_left (Nat.cast_le (α:=ℝ) |>.mpr (le_of_not_gt h)) hd.le
      rw [Nat.cast_add, mul_add] at h₄
      refine Or.inr ⟨slice_lower_edge hp (by positivity) hr ?_, by linarith [hm.2]⟩
      rw [Real.log_mul hx.ne' (Real.exp_pos _).ne', Real.log_exp]
      linarith
  · exact (hne rfl).elim

end BilateralAnchor.Cost

open Finset MeasureTheory

namespace BilateralAnchor.Cost

open Mellin

variable {ι : Type*} [Fintype ι] {N : ℝ} {a b c : ℕ}

noncomputable def sliceCap : ℝ := 1000 * (2000:ℝ)^10

theorem sliceNorm_cap (hj : a+b+c ≤ 10) (N n : ℝ) :
    sliceNorm a b c N n ≤ sliceCap := by
  have hf : 1 ≤ (fac a:ℝ) * fac b * fac c :=
    one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (slice_fac_one a) (slice_fac_one b)) (slice_fac_one c)
  have h := sliceBands_wide a b c
  rw [sliceNorm, sliceDensity]
  refine (div_le_self (mul_nonneg (by norm_num) (sliceConv_nonneg h _ _)) hf).trans ?_
  unfold sliceCap
  refine mul_le_mul_of_nonneg_left ((le_abs_self _).trans
    ((sliceConv_bound h _ _).trans ?_)) (by norm_num)
  apply pow_le_pow_right₀ (by norm_num)
  rwa [length_toList,card_univ,slice_slot_card]

noncomputable def sliceForm (t : ℝ) (y : ι → ℝ) : ℂ :=
  ∏ i, phase t (y i) / (Real.log (y i) : ℂ)

theorem sliceForm_integrable {lo hi : ι → ℕ} (hN : 1 < N) (h : sliceBands lo hi) (t : ℝ) :
    Integrable (sliceForm t) (Measure.pi (sliceInterval N lo hi)) := by
  refine Integrable.fintype_prod
    (f := fun (_ : ι) (z : ℝ) => phase t z / (Real.log z : ℂ)) (fun i => ?_)
  have hi' := grid_density_integrable (sliceEnd_gt_one hN (h i).1) 0 t (sliceEnd N (hi i))
  simpa only [sliceInterval, IntegrableOn, weight, neg_zero, Real.rpow_zero,
    Complex.ofReal_one, one_mul] using hi'

theorem sliceForm_zero (t : ℝ) {y : ι → ℝ} (hy : ∀ i, 1 < y i) :
    (‖sliceForm t y‖ : ℂ) = sliceForm 0 y := by
  rw [sliceForm, sliceForm, norm_prod, Complex.ofReal_prod]
  refine prod_congr rfl fun i _ => ?_
  rw [norm_div, wave_norm, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.log_pos (hy i))]
  simp [phase]

noncomputable def sliceEdge (t x : ℝ) (y : ι → ℝ) : ℝ :=
  if (∏ i, y i) ∈ Set.Ioc (x-1) (x+2) then ‖sliceForm t y‖ else 0

theorem sliceEdge_integrable {lo hi : ι → ℕ} (hN : 1 < N) (h : sliceBands lo hi) (t x : ℝ) :
    Integrable (sliceEdge t x) (Measure.pi (sliceInterval N lo hi)) := by
  have hp : Measurable (fun y : ι → ℝ => ∏ i, y i) := by fun_prop
  have hi := (sliceForm_integrable hN h t).norm.indicator
    ((show MeasurableSet (Set.Ioc (x-1) (x+2)) from measurableSet_Ioc).preimage hp)
  refine hi.congr (ae_of_all _ fun y => ?_)
  classical
  simp only [sliceEdge, Set.indicator_apply, Set.mem_preimage]

theorem sliceEdge_bound (hj : 1 ≤ a+b+c) (hj' : a+b+c ≤ 10) (hN : 1 < N)
    (t x : ℝ) (hx : 1 ≤ x) :
    ‖(Real.log N : ℂ) / ((fac a:ℂ) * fac b * fac c)‖ *
      (∫ y : Slots a b c → ℝ, sliceEdge t x y
        ∂Measure.pi (sliceInterval N sliceLo sliceWide)) ≤ sliceCap * 3 := by
  have he := slice_window a b c hj hN 0 (x-1) (x+2) (by linarith)
  have h := sliceBands_wide a b c
  have hi : (∫ y : Slots a b c → ℝ, (sliceEdge t x y : ℂ)
      ∂Measure.pi (sliceInterval N sliceLo sliceWide)) =
      ∫ y : Slots a b c → ℝ,
        (if (∏ i, y i) ∈ Set.Ioc (x-1) (x+2) then (1:ℂ) else 0) * sliceForm 0 y
          ∂Measure.pi (sliceInterval N sliceLo sliceWide) := by
    refine integral_congr_ae ?_
    filter_upwards [sliceInterval_ae hN h] with y hy
    unfold sliceEdge
    split <;> simp [sliceForm_zero t hy]
  rw [integral_complex_ofReal] at hi
  refine (mul_le_mul_of_nonneg_left (le_abs_self _) (norm_nonneg _)).trans ?_
  rw [← Real.norm_eq_abs, ← Complex.norm_real, ← norm_mul, hi]
  unfold sliceInterval sliceForm
  rw [he]
  refine (norm_setIntegral_le_of_norm_le_const (C:=sliceCap) measure_Ioc_lt_top ?_).trans_eq ?_
  · intro n _
    rw [norm_mul, wave_norm, one_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (sliceNorm_nonneg _ _ _ _ _)]
    exact sliceNorm_cap hj' N n
  · rw [Real.volume_real_Ioc_of_le (by linarith : x-1 ≤ x+2)]
    ring

end BilateralAnchor.Cost

open MeasureTheory Finset

namespace BilateralAnchor.Cost

open Mellin

variable {ι : Type*} [Fintype ι] {K w : ℕ} [NeZero K]
  {δ N x : ℝ} {z : ZMod K} {y : ι → ℝ}

noncomputable def sliceGridForm (δ t : ℝ) (w : ℕ) (z : ZMod K) (y : ι → ℝ) : ℂ :=
  Mellin.segment K w 0 ((∑ i, (bucket δ (y i) : ZMod K)) - z) * sliceForm t y

noncomputable def sliceWindowForm (t l u : ℝ) (y : ι → ℝ) : ℂ :=
  (if (∏ i, y i) ∈ Set.Ioc l u then 1 else 0) * sliceForm t y

theorem sliceGridForm_integrable {lo hi : ι → ℕ} (hN : 1 < N)
    (h : sliceBands lo hi) (δ t : ℝ) (w : ℕ) (z : ZMod K) :
    Integrable (sliceGridForm δ t w z) (Measure.pi (sliceInterval N lo hi)) := by
  let B := {n : ℕ | ((n:ZMod K)-z).val < w}
  have hm : Measurable (fun y : ι → ℝ => ∑ i, bucket δ (y i)) := by
    have := bucket_measurable δ
    fun_prop
  have hi := (sliceForm_integrable hN h t).indicator (hm (Set.to_countable B).measurableSet)
  refine hi.congr (ae_of_all _ fun y => ?_)
  classical
  simp only [sliceGridForm, Mellin.segment, ← Nat.cast_sum, zero_mul, Real.exp_zero,
    Complex.ofReal_one, ite_mul, one_mul, Set.indicator_apply, Set.mem_preimage,
    B, Set.mem_ofPred_eq]

theorem sliceWindowForm_integrable {lo hi : ι → ℕ} (hN : 1 < N)
    (h : sliceBands lo hi) (t l u : ℝ) :
    Integrable (sliceWindowForm t l u) (Measure.pi (sliceInterval N lo hi)) := by
  have hp : Measurable (fun y : ι → ℝ => ∏ i, y i) := by fun_prop
  have hi := (sliceForm_integrable hN h t).indicator
    ((show MeasurableSet (Set.Ioc l u) from measurableSet_Ioc).preimage hp)
  refine hi.congr (ae_of_all _ fun y => ?_)
  classical
  simp only [sliceWindowForm, ite_mul, one_mul, zero_mul, Set.indicator_apply, Set.mem_preimage]

theorem slice_round_point (hj : Fintype.card ι ≤ 10) (hd : 0 < δ)
    (hdN : δ*N ≤ 1/100) (hx : 0 < x) (hxN : x ≤ N) (hs : Real.exp (δ*w) ≤ 2)
    (hz : z.val+w ≤ K) (hl : Real.log x ≤ δ*z.val) (hu : δ*z.val < Real.log (x+1))
    (hy : ∀ i, 1 ≤ y i) (hk : ∑ i, bucket δ (y i) < K) (t : ℝ) :
    ‖sliceGridForm δ t w z y - sliceWindowForm t x (x*Real.exp (δ*w)) y‖ ≤
      sliceEdge t x y + sliceEdge t (x*Real.exp (δ*w)) y := by
  have he (v : ℝ) : 0 ≤ sliceEdge t v y := by
    rw [sliceEdge]
    split <;> positivity
  rw [sliceGridForm, sliceWindowForm, ← sub_mul, norm_mul]
  by_cases h : Mellin.segment K w 0 ((∑ i, (bucket δ (y i) : ZMod K)) - z) =
      if (∏ i, y i) ∈ Set.Ioc x (x*Real.exp (δ*w)) then (1:ℂ) else 0
  · rw [h, sub_self, norm_zero, zero_mul]
    exact add_nonneg (he _) (he _)
  refine (mul_le_of_le_one_left (norm_nonneg _) ?_).trans ?_
  · rw [slice_segment_zero hz hk]
    split_ifs <;> simp
  rcases slice_segment_disagree hj hd hdN hx hxN hs hz hl hu hy hk h with h₁ | h₂
  · refine le_add_of_le_of_nonneg ?_ (he _)
    rw [sliceEdge, ite_eq_left h₁]
  · refine le_add_of_nonneg_of_le (he _) ?_
    rw [sliceEdge, ite_eq_left h₂]

omit [NeZero K] in
theorem slice_grid_sum_lt {lo hi : ι → ℕ} (hN : 1 < N) (h : sliceBands lo hi)
    (hd : 0 < δ) (hk : ∑ i, bucket δ (sliceEnd N (hi i)) < K) :
    ∀ᵐ y : ι → ℝ ∂Measure.pi (sliceInterval N lo hi), ∑ i, bucket δ (y i) < K := by
  have hu : ∀ᵐ y : ι → ℝ ∂Measure.pi (sliceInterval N lo hi), ∀ i, y i ≤ sliceEnd N (hi i) := by
    refine Filter.eventually_all.mpr fun i => ?_
    have hh : ∀ᵐ x : ℝ ∂sliceInterval N lo hi i, x ≤ sliceEnd N (hi i) := by
      unfold sliceInterval
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
      exact hx.2
    exact (Measure.tendsto_eval_ae_ae (μ:=sliceInterval N lo hi) (i:=i)).eventually hh
  filter_upwards [hu, sliceInterval_ae hN h] with y hy hy'
  refine lt_of_le_of_lt (sum_le_sum fun i _ => ?_) hk
  exact Nat.ceil_mono (div_le_div_of_nonneg_right
    (Real.log_le_log (zero_lt_one.trans (hy' i)) (hy i)) hd.le)

end BilateralAnchor.Cost

open MeasureTheory Finset

namespace BilateralAnchor.Cost

open Mellin

variable {K w : ℕ} [NeZero K] {δ N x : ℝ} {z : ZMod K}

/-- The error from the rounded grid is bounded independently of the twist,
the location and the width of the window. -/
theorem slice_grid_window (a b c : ℕ) (hj : 1 ≤ a+b+c) (hj' : a+b+c ≤ 10)
    (hN : 1 < N) (hd : 0 < δ) (hdN : δ*N ≤ 1/100) (hx : 1 ≤ x) (hxN : x ≤ N)
    (hs : Real.exp (δ*w) ≤ 2) (hz : z.val+w ≤ K)
    (hl : Real.log x ≤ δ*z.val) (hu : δ*z.val < Real.log (x+1))
    (hk : ∑ i : Slots a b c, bucket δ (sliceEnd N (sliceWide i)) < K) (t : ℝ) :
    ‖((Real.log N : ℂ) / ((fac a : ℂ) * fac b * fac c)) *
        slide (bundle (fun i : Slots a b c => modelGrid K δ t
          (sliceEnd N (sliceLo i)) (sliceEnd N (sliceWide i)))) (Mellin.segment K w 0) z -
      (∫ n in Set.Ioc x (x*Real.exp (δ*w)), phase t n * (sliceNorm a b c N n : ℂ))‖ ≤
        6 * sliceCap := by
  let r := x*Real.exp (δ*w)
  have hr : 1 ≤ r := one_le_mul_of_one_le_of_one_le hx (Real.one_le_exp_iff.mpr (by positivity))
  have h := sliceBands_wide a b c
  have h1 (i : Slots a b c) : 1 < sliceEnd N (sliceLo i) := sliceEnd_gt_one hN (h i).1
  have h₂ : Fintype.card (Slots a b c) ≤ 10 := by rwa [slice_slot_card]
  have h₃ := sliceGridForm_integrable hN h δ t w z
  have h₄ := sliceWindowForm_integrable hN h t x r
  have h₅ := sliceEdge_integrable hN h t x
  have h₆ := sliceEdge_integrable hN h t r
  have hp : 0 < x := zero_lt_one.trans_le hx
  rw [slide_modelGrid _ _ _ _ h1, ← slice_window a b c hj hN t x r hp.le,
    ← mul_sub, norm_mul]
  change ‖(Real.log N : ℂ) / ((fac a:ℂ) * fac b * fac c)‖ *
    ‖(∫ y : Slots a b c → ℝ, sliceGridForm δ t w z y
        ∂Measure.pi (sliceInterval N sliceLo sliceWide)) -
      (∫ y : Slots a b c → ℝ, sliceWindowForm t x r y
        ∂Measure.pi (sliceInterval N sliceLo sliceWide))‖ ≤ _
  rw [← integral_sub h₃ h₄]
  refine (mul_le_mul_of_nonneg_left (norm_integral_le_of_norm_le (h₅.add h₆) ?_)
    (norm_nonneg _)).trans ?_
  · filter_upwards [sliceInterval_ae hN h, slice_grid_sum_lt hN h hd hk] with y hy hy'
    exact slice_round_point h₂ hd hdN hp hxN hs hz hl hu (fun i => (hy i).le) hy' t
  · simp only [Pi.add_apply]
    rw [integral_add h₅ h₆, mul_add]
    exact (add_le_add (sliceEdge_bound hj hj' hN t x hx)
      (sliceEdge_bound hj hj' hN t r hr)).trans_eq (by ring)

end BilateralAnchor.Cost
