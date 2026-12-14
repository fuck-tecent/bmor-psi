import Mathlib
import Conjectures.Goldbach.Ogp05DiskAll.Kernel

namespace GaussTrace
open GaussianChen Finset Filter DyadicChowlaOai007 DyadicChowlaOai007.TwoPointCorrelations AllScalesEPSElliott.DirectedSpectral Real GaussDisk
open scoped Classical
noncomputable section

namespace Waves

open MeasureTheory

def rad := (√π)⁻¹
def patch := Metric.closedBall (0:ℂ) rad
def centers (Y : ℝ) := Metric.closedBall (0:ℂ) (√Y)
def cover (D : ℝ) (n : G) := B3.win patch (√D) (ι n)

lemma rad_pos : 0 < rad := by unfold rad; positivity
lemma rad_le : rad ≤ 1 := inv_le_one_of_one_le₀ (one_le_sqrt.mpr (by linarith [pi_gt_three]))
lemma patch_bounded : Bornology.IsBounded patch := Metric.isBounded_closedBall
lemma patch_meas : MeasurableSet patch := measurableSet_closedBall
lemma centers_meas (Y : ℝ) : MeasurableSet (centers Y) := measurableSet_closedBall
lemma centers_finite (Y : ℝ) : volume (centers Y) ≠ ⊤ :=
  (measure_closedBall_lt_top).ne

lemma area {r : ℝ} (hr : 0 ≤ r) : volume.real (Metric.closedBall (0:ℂ) r) = r^2 * π := by
  simp only [Measure.real,Complex.volume_closedBall,ENNReal.toReal_mul,ENNReal.toReal_pow,
    ENNReal.toReal_ofReal hr,ENNReal.coe_toReal]
  rfl

lemma patch_vol : volume patch = 1 := by
  have he : volume.real patch = 1 := by
    rw [patch,area rad_pos.le,rad,inv_pow,Real.sq_sqrt pi_pos.le,inv_mul_cancel₀ pi_pos.ne']
  rw [← ENNReal.ofReal_toReal (show volume patch ≠ ⊤ from (measure_closedBall_lt_top).ne)]
  exact ENNReal.ofReal_eq_one.mpr he

lemma centers_area {Y : ℝ} (hy : 0 ≤ Y) : volume.real (centers Y) = π*Y := by
  rw [centers,area (sqrt_nonneg _),sq_sqrt hy,mul_comm]

lemma cover_meas (D : ℝ) (n : G) : MeasurableSet (cover D n) :=
  B3.win_meas patch_meas _ _

lemma cover_vol {D : ℝ} (hd : 0 < D) (n : G) :
    volume (cover D n) = ENNReal.ofReal D := by
  rw [cover,B3.win_vol patch (sqrt_pos.mpr hd),patch_vol,mul_one,sq_sqrt hd.le]

lemma exp_chord (x y : ℝ) :
    ‖Complex.exp (x*Complex.I) - Complex.exp (y*Complex.I)‖ ≤ ‖x-y‖ := by
  have he : Complex.exp (x*Complex.I) - Complex.exp (y*Complex.I) =
      (Complex.exp (Complex.I * ((x-y:ℝ):ℂ)) - 1) * Complex.exp (y*Complex.I) := by
    rw [sub_mul,one_mul,← Complex.exp_add,Complex.ofReal_sub]
    congr 2
    ring
  rw [he,norm_mul,Complex.norm_exp_ofReal_mul_I,mul_one]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le

lemma boundary : B3.Boundary patch := by
  let f := fun t : ℝ => circleMap 0 rad (2*π*t-π)
  refine ⟨{f},?_,?_⟩
  · intro g hg
    obtain rfl := mem_singleton.mp hg
    refine ⟨⟨rad * (2*π),mul_nonneg rad_pos.le (by positivity)⟩,
      lipschitzWith_iff_norm_sub_le.mpr ?_⟩
    intro x y
    change ‖f x - f y‖ ≤ rad * (2*π) * ‖x-y‖
    simp only [f,circleMap_zero,← mul_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos rad_pos]
    apply (mul_le_mul_of_nonneg_left (exp_chord _ _) rad_pos.le).trans
    rw [show 2*π*x - π - (2*π*y - π) = 2*π*(x-y) by ring,norm_mul,Real.norm_eq_abs,
      Real.norm_eq_abs,abs_of_pos (by positivity : 0 < 2*π)]
    exact le_of_eq (by ring)
  · intro z hz
    rw [patch,frontier_closedBall _ rad_pos.ne',Metric.mem_sphere,dist_zero_right] at hz
    refine Set.mem_iUnion.mpr ⟨f,Set.mem_iUnion.mpr ⟨mem_singleton_self f,?_⟩⟩
    refine ⟨(z.arg+π)/(2*π),⟨div_nonneg (by linarith [Complex.neg_pi_lt_arg z])
      (by positivity),(div_le_one (by positivity : 0 < 2*π)).mpr (by linarith [Complex.arg_le_pi z])⟩,?_⟩
    dsimp only [f]
    rw [mul_div_cancel₀ _ (by positivity : 2*π ≠ 0),add_sub_cancel_right,← hz,circleMap_zero_norm_arg]

end Waves
end
end GaussTrace

namespace GaussTrace
open GaussianChen Finset Filter DyadicChowlaOai007 DyadicChowlaOai007.TwoPointCorrelations AllScalesEPSElliott.DirectedSpectral Real GaussDisk
open scoped Classical
noncomputable section

namespace Waves

open MeasureTheory

def view (Y D : ℝ) (x : ℂ) : Finset G := (disk (4*Y)).filter fun n => x ∈ cover D n
def chunk (Y D : ℝ) (g : Fn) (x : ℂ) := ∑ n ∈ view Y D x, g n
def vol (Y D : ℝ) (n : G) := volume.real (centers Y ∩ cover D n)

lemma center_iff (Y : ℝ) (x : ℂ) : x ∈ centers Y ↔ ‖x‖ ≤ √Y := by
  simp only [centers, Metric.mem_closedBall,dist_zero_right]

lemma inner {D : ℝ} (hd : 0 < D) {n : G} {x : ℂ} (hx : x ∈ cover D n) :
    ‖ι n - x‖ ≤ √D := by
  have he : (ι n - x) / ((√D : ℝ) : ℂ) ∈ patch := hx
  rw [patch,Metric.mem_closedBall,dist_zero_right,norm_div,Complex.norm_real,
    Real.norm_of_nonneg (sqrt_nonneg _)] at he
  exact (div_le_one (sqrt_pos.mpr hd)).mp (he.trans rad_le)

lemma outer {D Y : ℝ} (hd : 0 < D) (hdy : D ≤ Y)
    {x : ℂ} (hx : x ∈ centers Y) {n : G} (hn : x ∈ cover D n) :
    ‖ι n‖ ≤ √Y + √D := by
  have he := inner hd hn
  exact (norm_le_norm_sub_add _ x).trans (by linarith [(center_iff Y x).mp hx])

lemma view_eq {D Y : ℝ} (hd : 0 < D) (hdy : D ≤ Y)
    {x : ℂ} (hx : x ∈ centers Y) {n : G} :
    n ∈ view Y D x ↔ x ∈ cover D n := by
  refine ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨?_,h⟩⟩
  rw [mem_disk,N_sq]
  have hy := hd.le.trans hdy
  have he : ‖ι n‖ ≤ 2*√Y := by linarith [outer hd hdy hx h,sqrt_le_sqrt hdy]
  nlinarith [sq_sqrt hy, pow_le_pow_left₀ (norm_nonneg _) he 2]

lemma view_local {D Y : ℝ} (hd : 0 < D) (hdy : D ≤ Y) (x : ℂ) :
    Local D Y (view Y D x) := by
  refine ⟨hdy,filter_subset _ _,?_⟩
  intro m hm n hn
  have he : ‖ι m - ι n‖ ≤ 2*√D := by
    apply (norm_sub_le_norm_sub_add_norm_sub _ x _).trans
    rw [norm_sub_rev x (ι n)]
    linarith [inner hd (mem_filter.mp hm).2,inner hd (mem_filter.mp hn).2]
  rw [N_sq,map_sub]
  nlinarith [sq_sqrt hd.le,pow_le_pow_left₀ (norm_nonneg _) he 2]

lemma chunk_eq (Y D : ℝ) (g : Fn) :
    chunk Y D g = fun x => ∑ n ∈ disk (4*Y), (cover D n).indicator (fun _ => g n) x := by
  funext x
  simp only [chunk,view,sum_filter,Set.indicator]

lemma chunk_integrable (Y D : ℝ) (g : Fn) : IntegrableOn (chunk Y D g) (centers Y) := by
  rw [chunk_eq]
  exact integrable_finsetSum _ (fun n _ =>
    (integrableOn_const (centers_finite Y)).indicator (cover_meas D n))

lemma integral_chunk (Y D : ℝ) (g : Fn) :
    (∫ x in centers Y, chunk Y D g x) =
      ∑ n ∈ disk (4*Y), (vol Y D n:ℂ) * g n := by
  have hi : ∀ n ∈ disk (4*Y), Integrable ((cover D n).indicator (fun _ => g n))
      (volume.restrict (centers Y)) := by
    intro n _
    exact (integrableOn_const (centers_finite Y)).indicator (cover_meas D n)
  rw [chunk_eq,integral_finsetSum (f := fun n => (cover D n).indicator (fun _ => g n)) _ hi]
  apply sum_congr rfl
  intro n _
  rw [setIntegral_indicator (cover_meas D n),setIntegral_const,Complex.real_smul]
  rfl

lemma chunk_tsum {D Y : ℝ} (hd : 0 < D) (hdy : D ≤ Y) (g : Fn) {x : ℂ} (hx : x ∈ centers Y) :
    (∑' n : G, if (ι n - x) / ((√D : ℝ) : ℂ) ∈ patch then g n else 0) = chunk Y D g x := by
  have he (n) : n ∈ view Y D x ↔ (ι n - x)/((√D:ℝ):ℂ) ∈ patch := view_eq hd hdy hx
  rw [tsum_eq_sum (s:=view Y D x)]
  · exact sum_congr rfl (fun n hn => ite_eq_left ((he n).mp hn))
  exact fun n hn => ite_eq_right (mt (he n).mpr hn)

end Waves
end
end GaussTrace

namespace GaussTrace
open GaussianChen Finset Filter DyadicChowlaOai007 DyadicChowlaOai007.TwoPointCorrelations AllScalesEPSElliott.DirectedSpectral Real GaussDisk
open scoped Classical
noncomputable section

namespace Waves

open MeasureTheory

def rim (Y D : ℝ) := disk ((√Y + √D)^2) \ disk ((√Y - √D)^2)

lemma rim_card {Y D : ℝ} (hd : 1 ≤ D) (hy : D ≤ Y) :
    ((rim Y D).card:ℝ) ≤ 130 * √D * √Y := by
  have hr := one_le_sqrt.mpr hd
  have hs := sqrt_le_sqrt hy
  have h₁ := mul_le_mul_of_nonneg_right hr (sqrt_nonneg Y)
  have h₂ := mul_le_mul_of_nonneg_left (hr.trans hs) (sqrt_nonneg D)
  apply (disk_diff (sq_nonneg _) (by nlinarith : (√Y - √D)^2 ≤ (√Y + √D)^2)).trans
  rw [Real.sqrt_sq (by positivity : 0 ≤ √Y+√D)]
  linarith

lemma vol_nonneg (Y D : ℝ) (n : G) : 0 ≤ vol Y D n := measureReal_nonneg
lemma vol_le {D : ℝ} (hd : 0 < D) (Y : ℝ) (n : G) : vol Y D n ≤ D := by
  have hf : volume (cover D n) ≠ ⊤ := by rw [cover_vol hd]; finiteness
  apply (measureReal_mono Set.inter_subset_right hf).trans
  rw [Measure.real,cover_vol hd,ENNReal.toReal_ofReal hd.le]

lemma vol_inner {Y D : ℝ} (hd : 0 < D) {n : G} (hn : ‖ι n‖ + √D ≤ √Y) :
    vol Y D n = D := by
  have hs : cover D n ⊆ centers Y := by
    intro x hx
    rw [center_iff]
    apply (norm_le_norm_sub_add x (ι n)).trans
    rw [norm_sub_rev]
    linarith [inner hd hx]
  rw [vol,Set.inter_eq_right.mpr hs,Measure.real,cover_vol hd,ENNReal.toReal_ofReal hd.le]

lemma vol_outer {Y D : ℝ} (hd : 0 < D) (hy : D ≤ Y)
    {n : G} (hn : √Y + √D < ‖ι n‖) : vol Y D n = 0 := by
  have he : centers Y ∩ cover D n = ∅ :=
    Set.eq_empty_of_forall_notMem (fun x h => not_le.mpr hn (outer hd hy h.1 h.2))
  simp [vol,he]

lemma vol_exact {Y D : ℝ} (hd : 0 < D) (hy : D ≤ Y)
    {n : G} (hn : n ∉ rim Y D) : vol Y D n = if n ∈ disk Y then D else 0 := by
  have h1 := sqrt_le_sqrt hy
  change ¬(n ∈ (disk ((√Y + √D)^2) \ disk ((√Y - √D)^2))) at hn
  rw [Finset.mem_sdiff,mem_sqrt (sq_nonneg _),mem_sqrt (sq_nonneg _),
    sqrt_sq (by positivity : 0 ≤ √Y + √D),sqrt_sq (sub_nonneg.mpr h1)] at hn
  split_ifs with hv
  · rw [mem_sqrt (hd.le.trans hy)] at hv
    apply vol_inner hd
    have h := not_not.mp (fun hh => hn ⟨by linarith [sqrt_nonneg D],hh⟩)
    linarith
  · simp only [mem_sqrt (hd.le.trans hy),not_le] at hv
    apply vol_outer hd hy
    exact lt_of_not_ge (fun hf => hn ⟨hf,by linarith [sqrt_nonneg D]⟩)

end Waves
end
end GaussTrace

namespace GaussTrace
open GaussianChen Finset Filter DyadicChowlaOai007 DyadicChowlaOai007.TwoPointCorrelations AllScalesEPSElliott.DirectedSpectral Real GaussDisk
open scoped Classical
noncomputable section

namespace Waves

open MeasureTheory

lemma chunk_error {Y D : ℝ} (hd : 1 ≤ D) (hy : D ≤ Y) (g : Fn)
    {C : ℝ} (hC : 0 ≤ C) (hg : ∀ n, ‖g n‖ ≤ C) :
    ‖(∫ x in centers Y, chunk Y D g x) - (D:ℂ) * ∑ n ∈ disk Y, g n‖ ≤
      130 * √D * √Y * (2*D*C) := by
  have hd0 := zero_lt_one.trans_le hd
  have he : (D:ℂ) * ∑ n ∈ disk Y, g n =
      ∑ n ∈ disk (4*Y), ((if n ∈ disk Y then D else 0 : ℝ):ℂ)*g n := by
    have hh : disk Y ⊆ disk (4*Y) :=
      fun n hn => mem_disk.mpr ((mem_disk.mp hn).trans (by linarith))
    rw [mul_sum,← sum_subset hh (f:=fun n => ((if n ∈ disk Y then D else 0 : ℝ):ℂ)*g n)
      (by intro n _ hn; simp [hn])]
    exact sum_congr rfl (fun n hn => by rw [ite_eq_left hn])
  rw [integral_chunk,he,← sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  have hw (n : G) : ‖(vol Y D n:ℂ) * g n - ((if n ∈ disk Y then D else 0:ℝ):ℂ)*g n‖ ≤
      if n ∈ rim Y D then 2*D*C else 0 := by
    by_cases hr : n ∈ rim Y D
    · rw [ite_eq_left hr]
      apply (norm_sub_le _ _).trans
      rw [norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,
        Real.norm_of_nonneg (vol_nonneg _ _ _)]
      have hu : ‖(if n ∈ disk Y then D else 0 : ℝ)‖ ≤ D := by
        split <;> simp [Real.norm_of_nonneg hd0.le,hd0.le]
      have hb := mul_le_mul hu (hg n) (norm_nonneg _) hd0.le
      have hb' := mul_le_mul (vol_le hd0 Y n) (hg n) (norm_nonneg _) hd0.le
      linarith
    rw [ite_eq_right hr,vol_exact hd0 hy hr,sub_self,norm_zero]
  apply (sum_le_sum (fun n _ => hw n)).trans
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact (Nat.cast_le.mpr (card_le_card (show (disk (4*Y)).filter (fun n => n ∈ rim Y D) ⊆
    rim Y D from fun _ h => (mem_filter.mp h).2))).trans (rim_card hd hy)

def integrand (S : Finset G) (k : G) (a f g : Fn) (v : G) :=
  ∑ z ∈ S, a z * (f v * g (v+k*z))

lemma rearrange (S V : Finset G) (k : G) (a f g : Fn) :
    (∑ v ∈ V, integrand S k a f g v) = localSum S V k a f g := by
  simp only [integrand,localSum,mul_sum]
  rw [sum_comm]

lemma integrand_bound {S : Finset G} {L D : ℝ} {a : Fn} (t : Rough L D S a)
    (k : G) {f g : Fn} (hf : ∀ n, ‖f n‖ ≤ 1) (hg : ∀ n, ‖g n‖ ≤ 1) (v : G) :
    ‖integrand S k a f g v‖ ≤ 141 := by
  apply (norm_sum_le _ _).trans
  refine (sum_le_sum (g:=fun _ => 1/D) ?_).trans ?_
  · intro z hz
    simp only [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (by
      simpa only [mul_one] using mul_le_mul (hf v) (hg (v+k*z)) (norm_nonneg _) zero_le_one)).trans
      (t.ha z hz)
  rw [sum_const,nsmul_eq_mul,one_div,← div_eq_mul_inv,div_le_iff₀ t.pos]
  exact t.card
