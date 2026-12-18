import Conjectures.Erdos.P1057.Part030

universe u uA uE uF uG uJ uK uP uX uY v w z

section
section
open scoped BigOperators ComplexConjugate
open MeasureTheory
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem logarithmic_gram_off_diagonal {m n N : ℕ}
    (hm : 0 < m) (hn : m < n) (hnN : n ≤ N) (a b : ℝ) :
    ‖∫ t in a..b, Complex.exp ((Real.log (m : ℝ) * t : ℝ) * Complex.I) *
      conj (Complex.exp ((Real.log (n : ℝ) * t : ℝ) * Complex.I))‖ ≤
      2 * (N : ℝ) * ((n - m : ℕ) : ℝ)⁻¹ := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hmn : (m : ℝ) < n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := hm0.trans hmn
  have hN0 : (0 : ℝ) < N := hn0.trans_le (by exact_mod_cast hnN)
  have hlog : Real.log (m : ℝ) < Real.log (n : ℝ) := Real.strictMonoOn_log hm0 hn0 hmn
  have hgap := logarithmic_gap_lower hm0 hmn (show (n : ℝ) ≤ N by exact_mod_cast hnN)
  simp_rw [exponential_phase_gram]
  apply (oscillatory_interval_norm_le (sub_ne_zero.mpr hlog.ne)).trans
  rw [abs_of_neg (sub_neg.mpr hlog), neg_sub]
  have hdiff : (0 : ℝ) < n - m := sub_pos.mpr hmn
  calc
    2 / (Real.log (n : ℝ) - Real.log (m : ℝ)) ≤ 2 / (((n : ℝ) - m) / N) :=
      div_le_div_of_nonneg_left (by norm_num) (div_pos hdiff hN0) hgap
    _ = 2 * (N : ℝ) * ((n - m : ℕ) : ℝ)⁻¹ := by
      rw [Nat.cast_sub hn.le]
      field_simp
end Bounty
end
section
open Finset
open scoped ComplexConjugate
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def finiteShiftCorrelation (S : Finset ℤ) (f : ℤ → ℂ) (h : ℤ) : ℂ :=
  ∑ n ∈ S, f (n+h) * conj (f n)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_shift_correlation_gram (S X : Finset ℤ) (f : ℤ → ℂ) (h k : ℤ)
    (hsupport : ∀ n, n ∉ S → f n = 0)
    (hcover : ∀ n ∈ S, n-k ∈ X) :
    (∑ x ∈ X, f (x+h) * conj (f (x+k))) = finiteShiftCorrelation S f (h-k) := by
  let g : ℤ → ℂ := fun n => f (n+(h-k)) * conj (f n)
  have hg : ∀ n, n ∉ S → g n = 0 := by
    intro n hn
    dsimp [g]
    rw [hsupport n hn, map_zero, mul_zero]
  have he := finite_translate_sum_eq S X g k hg hcover
  calc
    _ = ∑ x ∈ X, g (x+k) := by
      apply sum_congr rfl
      intro x hx
      dsimp [g]
      rw [show x+k+(h-k) = x+h by omega]
    _ = _ := he
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_shift_correlation_conj (S : Finset ℤ) (f : ℤ → ℂ) (h : ℤ)
    (hsupport : ∀ n, n ∉ S → f n = 0) :
    conj (finiteShiftCorrelation S f h) = finiteShiftCorrelation S f (-h) := by
  classical
  let X := S ∪ S.image (fun n => n-h)
  let g : ℤ → ℂ := fun n => f (n-h) * conj (f n)
  have hg : ∀ n, n ∉ S → g n = 0 := by
    intro n hn
    dsimp [g]
    rw [hsupport n hn, map_zero, mul_zero]
  have hcover (n : ℤ) (hn : n ∈ S) : n-h ∈ X :=
    mem_union_right S (mem_image.mpr ⟨n, hn, rfl⟩)
  have he := finite_translate_sum_eq S X g h hg hcover
  calc
    _ = ∑ n ∈ S, f n * conj (f (n+h)) := by
      simp only [finiteShiftCorrelation, map_sum, map_mul, starRingEnd_self_apply]
      apply sum_congr rfl
      intro n hn
      ring
    _ = ∑ n ∈ X, f n * conj (f (n+h)) := by
      apply sum_subset (subset_union_left : S ⊆ X)
      intro n hn hnS
      rw [hsupport n hnS, zero_mul]
    _ = ∑ n ∈ X, g (n+h) := by
      apply sum_congr rfl
      intro n hn
      dsimp [g]
      rw [add_sub_cancel_right]
    _ = ∑ n ∈ S, g n := he
    _ = _ := by simp only [g, finiteShiftCorrelation, sub_eq_add_neg]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_shift_correlation_norm_neg (S : Finset ℤ) (f : ℤ → ℂ) (h : ℤ)
    (hsupport : ∀ n, n ∉ S → f n = 0) :
    ‖finiteShiftCorrelation S f (-h)‖ = ‖finiteShiftCorrelation S f h‖ := by
  rw [← finite_shift_correlation_conj S f h hsupport, Complex.norm_conj]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_translate_cauchy_correlation (S H X : Finset ℤ) (f : ℤ → ℂ)
    (hsupport : ∀ n, n ∉ S → f n = 0)
    (hcover : ∀ n ∈ S, ∀ h ∈ H, n-h ∈ X) :
    (H.card : ℝ)^2 * ‖∑ n ∈ S, f n‖^2 ≤
      (X.card : ℝ) * ∑ h ∈ H, ∑ k ∈ H, (finiteShiftCorrelation S f (h-k)).re := by
  apply (finite_translate_cauchy_gram S H X f hsupport hcover).trans_eq
  congr 1
  apply sum_congr rfl
  intro h hh
  apply sum_congr rfl
  intro k hk
  rw [finite_shift_correlation_gram S X f h k hsupport (fun n hn => hcover n hn k hk)]
end Bounty
end
section
open Finset
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem symmetric_integer_interval_sum (G : ℤ → ℝ) (T : ℤ) (hT : 0 ≤ T)
    (hG : ∀ d, G (-d) = G d) :
    (∑ d ∈ Icc (-T) T, G d) = G 0 + 2 * ∑ d ∈ Icc 1 T, G d := by
  classical
  let P := Icc (1:ℤ) T
  have he : Icc (-T) T = insert 0 (P ∪ P.image (fun n => -n)) := by
    ext n
    simp only [mem_Icc, mem_insert, mem_union, mem_image, P]
    constructor
    · intro hn
      by_cases hn0 : n = 0
      · exact Or.inl hn0
      · right
        by_cases hnpos : 0 < n
        · left; omega
        · right; exact ⟨-n, by omega, by omega⟩
    · rintro (rfl | hn | hn)
      · omega
      · omega
      · obtain ⟨d, hd, rfl⟩ := hn
        omega
  have hz : (0:ℤ) ∉ P ∪ P.image (fun n => -n) := by
    simp only [mem_union, mem_image, mem_Icc, P]
    omega
  have hd : Disjoint P (P.image (fun n => -n)) := by
    apply disjoint_left.mpr
    intro n hn hn'
    obtain ⟨d, hd, he⟩ := mem_image.mp hn'
    have hn1 := (mem_Icc.mp hn).1
    have hd1 := (mem_Icc.mp hd).1
    omega
  rw [he, sum_insert hz, sum_union hd, sum_image]
  · simp_rw [hG]
    dsimp [P]
    ring
  · intro a ha b hb hab
    exact neg_injective hab
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem toeplitz_integer_interval_sum_bound (G : ℤ → ℝ) (T : ℤ) (hT : 0 ≤ T)
    (hG0 : ∀ d, 0 ≤ G d) (hGneg : ∀ d, G (-d) = G d) :
    (∑ h ∈ Icc (0:ℤ) T, ∑ k ∈ Icc (0:ℤ) T, G (h-k)) ≤
      ((T+1:ℤ):ℝ) * (G 0 + 2 * ∑ d ∈ Icc (1:ℤ) T, G d) := by
  classical
  have hrow (h : ℤ) (hh : h ∈ Icc (0:ℤ) T) :
      (∑ k ∈ Icc (0:ℤ) T, G (h-k)) ≤ ∑ d ∈ Icc (-T) T, G d := by
    have him : (Icc (0:ℤ) T).image (fun k => h-k) ⊆ Icc (-T) T := by
      intro d hd
      obtain ⟨k, hk, rfl⟩ := mem_image.mp hd
      have hh' := mem_Icc.mp hh
      have hk' := mem_Icc.mp hk
      apply mem_Icc.mpr
      omega
    calc
      _ = ∑ d ∈ (Icc (0:ℤ) T).image (fun k => h-k), G d := by
        rw [sum_image]
        intro a ha b hb hab
        exact sub_right_inj.mp hab
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg him (fun d hd hdnot => hG0 d)
  calc
    _ ≤ ∑ _h ∈ Icc (0:ℤ) T, ∑ d ∈ Icc (-T) T, G d := sum_le_sum hrow
    _ = ((T+1:ℤ):ℝ) * ∑ d ∈ Icc (-T) T, G d := by
      rw [sum_const, nsmul_eq_mul]
      congr 1
      have hc := Int.card_Icc_of_le (a := 0) (b := T) (by omega)
      simp only [sub_zero] at hc
      exact_mod_cast hc
    _ = _ := by rw [symmetric_integer_interval_sum G T hT hGneg]
end Bounty
end
section
open Finset
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem norm_complex_sub_of_re_eq {z w : ℂ} (h : z.re = w.re) :
    ‖z-w‖ = |z.im-w.im| := by
  have he : z-w = ((z.im-w.im : ℝ) : ℂ)*Complex.I := by
    apply Complex.ext <;> simp [h]
  rw [he, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem monotone_phase_weight_variation (w : ℕ → ℂ) (N : ℕ)
    (hre : ∀ n ≤ N, (w n).re = (w 0).re)
    (him : ∀ n < N, (w n).im ≤ (w (n+1)).im) :
    (∑ n ∈ range N, ‖w (n+1)-w n‖) = (w N).im-(w 0).im := by
  calc
    _ = ∑ n ∈ range N, ((w (n+1)).im-(w n).im) := by
      apply sum_congr rfl
      intro n hn
      have hn' := mem_range.mp hn
      rw [norm_complex_sub_of_re_eq ((hre (n+1) (by omega)).trans (hre n (by omega)).symm),
        abs_of_nonneg (sub_nonneg.mpr (him n hn'))]
    _ = _ := sum_range_sub (fun n => (w n).im) N
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem antitone_phase_weight_variation (w : ℕ → ℂ) (N : ℕ)
    (hre : ∀ n ≤ N, (w n).re = (w 0).re)
    (him : ∀ n < N, (w (n+1)).im ≤ (w n).im) :
    (∑ n ∈ range N, ‖w (n+1)-w n‖) = (w 0).im-(w N).im := by
  have hh := monotone_phase_weight_variation (fun n => -w n) N
    (fun n hn => by simpa only [Complex.neg_re] using congrArg Neg.neg (hre n hn))
    (fun n hn => by simpa only [Complex.neg_im, neg_le_neg_iff] using him n hn)
  simpa only [neg_sub_neg, norm_sub_rev, Complex.neg_im, neg_sub_neg] using hh
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem monotone_reciprocal_sum_bound (u w : ℕ → ℂ) (N : ℕ)
    (hw : ∀ n < N, w n*(u n-u (n+1)) = u n)
    (hu : ∀ n ≤ N, ‖u n‖ ≤ 1)
    (hre : ∀ n ≤ N, (w n).re = (w 0).re)
    (him : (∀ n < N, (w n).im ≤ (w (n+1)).im) ∨
      (∀ n < N, (w (n+1)).im ≤ (w n).im)) :
    ‖∑ n ∈ range N, u n‖ ≤ 2*(‖w 0‖+‖w N‖) := by
  have hh := sum_phase_reciprocal_norm_le u w N hw hu
  rcases him with hi | hi
  · rw [monotone_phase_weight_variation w N hre hi] at hh
    have hN := Complex.im_le_norm (w N)
    have h0 : -(w 0).im ≤ ‖w 0‖ := (neg_le_abs _).trans (Complex.abs_im_le_norm _)
    linarith
  · rw [antitone_phase_weight_variation w N hre hi] at hh
    have hN : -(w N).im ≤ ‖w N‖ := (neg_le_abs _).trans (Complex.abs_im_le_norm _)
    have h0 := Complex.im_le_norm (w 0)
    linarith
end Bounty
end
section
open Real Set
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem norm_phase_reciprocal_unit_band {δ x : ℝ} (hδ : 0 < δ)
    (hδhalf : δ ≤ 1/2) (hx : δ ≤ x ∧ x ≤ 1-δ) :
    ‖phaseReciprocalKernel (2*Real.pi*x)‖ ≤ 1/(2*δ) := by
  have hs := sine_pi_lower_on_unit_band hδ hδhalf hx
  have hsp : 0 < sin (Real.pi*x) := by linarith
  have hhalf : (2*Real.pi*x)/2 = Real.pi*x := by ring
  have hr : |cos (Real.pi*x)/(2*sin (Real.pi*x))| ≤ 1/(4*δ) := by
    rw [abs_div, abs_of_pos (by positivity : 0 < 2*sin (Real.pi*x))]
    calc
      _ ≤ 1/(2*sin (Real.pi*x)) := div_le_div_of_nonneg_right (abs_cos_le_one _)
        (by positivity)
      _ ≤ 1/(4*δ) := one_div_le_one_div_of_le (by positivity) (by linarith)
  have hc : (1/2 : ℝ) ≤ 1/(4*δ) := (le_div_iff₀ (by positivity)).mpr (by linarith)
  calc
    _ ≤ |(phaseReciprocalKernel (2*Real.pi*x)).re| +
        |(phaseReciprocalKernel (2*Real.pi*x)).im| := Complex.norm_le_abs_re_add_abs_im _
    _ = 1/2 + |cos (Real.pi*x)/(2*sin (Real.pi*x))| := by
      rw [phase_reciprocal_kernel_re, phase_reciprocal_kernel_im, hhalf]
      norm_num
    _ ≤ 1/(4*δ)+1/(4*δ) := add_le_add hc hr
    _ = 1/(2*δ) := by field_simp; ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem antitoneOn_unit_phase_reciprocal_im :
    AntitoneOn (fun x : ℝ => (phaseReciprocalKernel (2*Real.pi*x)).im) (Ioo 0 1) := by
  intro x hx y hy hxy
  dsimp only
  have hh := strictAntiOn_unit_cotangent.antitoneOn hx hy hxy
  rw [phase_reciprocal_kernel_im, phase_reciprocal_kernel_im,
    show (2*Real.pi*y)/2 = Real.pi*y by ring,
    show (2*Real.pi*x)/2 = Real.pi*x by ring]
  have he (t : ℝ) : cos (Real.pi*t)/(2*sin (Real.pi*t)) =
      (cos (Real.pi*t)/sin (Real.pi*t))/2 := by ring
  rw [he,he]
  exact div_le_div_of_nonneg_right hh (by norm_num)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem phase_reciprocal_unit_mul {x : ℝ} (hx : x ∈ Ioo 0 1) :
    phaseReciprocalKernel (2*Real.pi*x) *
      (1-Complex.exp (((2*Real.pi*x : ℝ) : ℂ)*Complex.I)) = 1 := by
  apply phase_reciprocal_kernel_mul
  rw [show (2*Real.pi*x)/2 = Real.pi*x by ring]
  exact (sin_pos_of_pos_of_lt_pi (mul_pos pi_pos hx.1) (by nlinarith [mul_lt_mul_of_pos_left hx.2 pi_pos])).ne'
end Bounty
end
section
open Finset
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem norm_sum_exp_phase_neg {ι : Type*} (S : Finset ι) (f : ι → ℝ) :
    ‖∑ n ∈ S, Complex.exp (((-f n : ℝ) : ℂ)*Complex.I)‖ =
      ‖∑ n ∈ S, Complex.exp (((f n : ℝ) : ℂ)*Complex.I)‖ := by
  have he (n : ι) : Complex.exp (((-f n : ℝ) : ℂ)*Complex.I) =
      (starRingEnd ℂ) (Complex.exp (((f n : ℝ) : ℂ)*Complex.I)) := by
    rw [← Complex.exp_conj]
    congr 1
    simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
    push_cast
    ring
  simp_rw [he]
  rw [← map_sum]
  exact Complex.norm_conj _
end Bounty
end
section
open Finset
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem discrete_slope_band_sum_bound {a b : ℕ} {d : ℕ → ℝ} {z : ℕ → ℂ}
    {δ C : ℝ} (hδ : 0 < δ) (hC : 0 ≤ C)
    (hmono : MonotoneOn d (Set.Icc a b))
    (hfirst : ∀ l r : ℕ, ∀ k : ℤ, a ≤ l → r ≤ b → l ≤ r →
      (∀ n ∈ Icc l r, (k : ℝ)+δ ≤ d n ∧ d n ≤ k+1-δ) →
      ‖∑ n ∈ Icc l r, z n‖ ≤ C/δ) (k : ℤ) :
    ‖∑ n ∈ discreteSlopeBand a b d (k+δ) (k+1-δ), z n‖ ≤ C/δ := by
  classical
  let S := discreteSlopeBand a b d (k+δ) (k+1-δ)
  by_cases hne : S.Nonempty
  · have heq := discrete_slope_band_interval hmono hne
    have hlo := mem_filter.mp (S.min'_mem hne)
    have hhi := mem_filter.mp (S.max'_mem hne)
    rw [heq]
    apply hfirst _ _ k (mem_Icc.mp hlo.1).1 (mem_Icc.mp hhi.1).2 (S.min'_le_max' hne)
    intro n hn
    have hnS : n ∈ discreteSlopeBand a b d (k+δ) (k+1-δ) := heq.symm ▸ hn
    exact (mem_filter.mp hnS).2
  · have he : S = ∅ := not_nonempty_iff_eq_empty.mp hne
    change ‖∑ n ∈ S, z n‖ ≤ C/δ
    rw [he,sum_empty,norm_zero]
    positivity
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem discrete_slope_fiber_sum_bound {a b : ℕ} {d : ℕ → ℝ} {z : ℕ → ℂ}
    {lam δ C : ℝ} (hlam : 0 < lam) (hδ : 0 < δ) (hC : 0 ≤ C)
    (hmono : MonotoneOn d (Set.Icc a b))
    (hsep : ∀ i ∈ Icc a b, ∀ j ∈ Icc a b, i ≤ j → lam*((j : ℝ)-i) ≤ d j-d i)
    (hz : ∀ n ∈ Icc a b, ‖z n‖ ≤ 1)
    (hfirst : ∀ l r : ℕ, ∀ k : ℤ, a ≤ l → r ≤ b → l ≤ r →
      (∀ n ∈ Icc l r, (k : ℝ)+δ ≤ d n ∧ d n ≤ k+1-δ) →
      ‖∑ n ∈ Icc l r, z n‖ ≤ C/δ) (k : ℤ) :
    ‖∑ n ∈ (Icc a b).filter (fun n => ⌊d n⌋ = k), z n‖ ≤ C/δ+2*(δ/lam+1) := by
  classical
  let S := (Icc a b).filter (fun n => ⌊d n⌋ = k)
  let G := fun n => (k : ℝ)+δ ≤ d n ∧ d n ≤ k+1-δ
  have hg : S.filter G = discreteSlopeBand a b d (k+δ) (k+1-δ) := by
    ext n
    simp only [S,G,discreteSlopeBand,mem_filter]
    constructor
    · rintro ⟨⟨hn,hfloor⟩,hg⟩
      exact ⟨hn,hg⟩
    · rintro ⟨hn,hg⟩
      exact ⟨⟨hn,Int.floor_eq_iff.mpr ⟨by linarith [hg.1],by linarith [hg.2]⟩⟩,hg⟩
  have hbad : S.filter (fun n => ¬G n) ⊆
      discreteSlopeBand a b d k (k+δ) ∪ discreteSlopeBand a b d (k+1-δ) (k+1) := by
    intro n hn
    obtain ⟨hn,hnot⟩ := mem_filter.mp hn
    obtain ⟨hn,hfloor⟩ := mem_filter.mp hn
    have hf := Int.floor_eq_iff.mp hfloor
    apply mem_union.mpr
    by_cases hlo : (k : ℝ)+δ ≤ d n
    · right
      exact mem_filter.mpr ⟨hn,⟨by simp only [G,not_and] at hnot; exact le_of_lt (lt_of_not_ge (hnot hlo)),hf.2.le⟩⟩
    · left
      exact mem_filter.mpr ⟨hn,⟨hf.1,le_of_lt (lt_of_not_ge hlo)⟩⟩
  have hbcard : ((S.filter (fun n => ¬G n)).card : ℝ) ≤ 2*(δ/lam+1) := by
    have hc := (card_le_card hbad).trans (card_union_le _ _)
    have hcR : ((S.filter (fun n => ¬G n)).card : ℝ) ≤
        ((discreteSlopeBand a b d k (k+δ)).card : ℝ)+
        ((discreteSlopeBand a b d (k+1-δ) (k+1)).card : ℝ) := by exact_mod_cast hc
    have hl := discrete_slope_band_card_bound hlam (show (k : ℝ) ≤ k+δ by linarith) hsep
    have hr := discrete_slope_band_card_bound hlam (show (k : ℝ)+1-δ ≤ k+1 by linarith) hsep
    have hl' : ((discreteSlopeBand a b d k (k+δ)).card : ℝ) ≤ δ/lam+1 := by
      simpa only [add_sub_cancel_left] using hl
    have hr' : ((discreteSlopeBand a b d (k+1-δ) (k+1)).card : ℝ) ≤ δ/lam+1 := by
      convert hr using 1 <;> ring
    linarith
  have hbnorm : ‖∑ n ∈ S.filter (fun n => ¬G n), z n‖ ≤ 2*(δ/lam+1) := by
    calc
      _ ≤ ∑ n ∈ S.filter (fun n => ¬G n), ‖z n‖ := norm_sum_le _ _
      _ ≤ ∑ n ∈ S.filter (fun n => ¬G n), (1 : ℝ) :=
        sum_le_sum (fun n hn => hz n (mem_filter.mp (mem_filter.mp hn).1).1)
      _ = ((S.filter (fun n => ¬G n)).card : ℝ) := by simp
      _ ≤ _ := hbcard
  change ‖∑ n ∈ S, z n‖ ≤ _
  rw [← sum_filter_add_sum_filter_not S G z]
  exact (norm_add_le _ _).trans (add_le_add
    (by rw [hg]; exact discrete_slope_band_sum_bound hδ hC hmono hfirst k) hbnorm)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem discrete_slope_partition_bound {a b : ℕ} {d : ℕ → ℝ} {z : ℕ → ℂ}
    {lam δ C : ℝ} (hab : a ≤ b) (hlam : 0 < lam) (hδ : 0 < δ) (hC : 0 ≤ C)
    (hmono : MonotoneOn d (Set.Icc a b))
    (hsep : ∀ i ∈ Icc a b, ∀ j ∈ Icc a b, i ≤ j → lam*((j : ℝ)-i) ≤ d j-d i)
    (hz : ∀ n ∈ Icc a b, ‖z n‖ ≤ 1)
    (hfirst : ∀ l r : ℕ, ∀ k : ℤ, a ≤ l → r ≤ b → l ≤ r →
      (∀ n ∈ Icc l r, (k : ℝ)+δ ≤ d n ∧ d n ≤ k+1-δ) →
      ‖∑ n ∈ Icc l r, z n‖ ≤ C/δ) :
    ‖∑ n ∈ Icc a b, z n‖ ≤ (d b-d a+2)*(C/δ+2*(δ/lam+1)) := by
  classical
  have hmap : ∀ n ∈ Icc a b, ⌊d n⌋ ∈ Icc ⌊d a⌋ ⌊d b⌋ := by
    intro n hn
    obtain ⟨han,hnb⟩ := mem_Icc.mp hn
    exact mem_Icc.mpr ⟨Int.floor_mono (hmono ⟨le_rfl,hab⟩ ⟨han,hnb⟩ han),
      Int.floor_mono (hmono ⟨han,hnb⟩ ⟨hab,le_rfl⟩ hnb)⟩
  rw [← sum_fiberwise_of_maps_to hmap z]
  calc
    _ ≤ ∑ k ∈ Icc ⌊d a⌋ ⌊d b⌋, ‖∑ n ∈ (Icc a b).filter (fun n => ⌊d n⌋=k), z n‖ := norm_sum_le _ _
    _ ≤ ∑ k ∈ Icc ⌊d a⌋ ⌊d b⌋, (C/δ+2*(δ/lam+1)) :=
      sum_le_sum (fun k _ => discrete_slope_fiber_sum_bound hlam hδ hC hmono hsep hz hfirst k)
    _ = ((Icc ⌊d a⌋ ⌊d b⌋).card : ℝ)*(C/δ+2*(δ/lam+1)) := by
      simp only [sum_const,nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (floor_slope_range_card hab hmono) (by positivity)
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def primePolynomialSupport (P : Finset ℕ) (j : ℕ) : Finset ℕ :=
  univ.image (primeTupleProduct P j)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def primePolynomialCoefficient (P : Finset ℕ) (w : P → ℂ) (j n : ℕ) : ℂ :=
  ∑ a ∈ univ.filter (fun a : Fin j → P => primeTupleProduct P j a = n), ∏ r, w (a r)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem prime_polynomial_support_pos (P : Finset ℕ)
    (hP : ∀ p ∈ P, Nat.Prime p) (j n : ℕ) (hn : n ∈ primePolynomialSupport P j) :
    0 < n := by
  obtain ⟨a, _, rfl⟩ := mem_image.mp hn
  exact prod_pos fun r _ => (hP (a r).val (a r).property).pos
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem prime_polynomial_coefficients_sum_mul (P : Finset ℕ) (w : P → ℂ)
    (j : ℕ) (χ : ℕ → ℂ) :
    (∑ n ∈ primePolynomialSupport P j, primePolynomialCoefficient P w j n * χ n) =
      ∑ a : Fin j → P, (∏ r, w (a r)) * χ (primeTupleProduct P j a) :=
  finite_fiber_sum_mul (primeTupleProduct P j) (fun a => ∏ r, w (a r)) χ
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem prime_tuple_weight_sq_sum (P : Finset ℕ) (w : P → ℂ) (j : ℕ) :
    (∑ a : Fin j → P, ‖∏ r, w (a r)‖ ^ 2) = (∑ p : P, ‖w p‖ ^ 2) ^ j := by
  simp only [norm_prod, ← prod_pow]
  exact (Fintype.sum_pow (fun p : P => ‖w p‖ ^ 2) j).symm
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem prime_polynomial_coefficients_sq_le_factorial (P : Finset ℕ)
    (hP : ∀ p ∈ P, Nat.Prime p) (w : P → ℂ) (j : ℕ) :
    (∑ n ∈ primePolynomialSupport P j, ‖primePolynomialCoefficient P w j n‖ ^ 2) ≤
      (j.factorial : ℝ) * (∑ p : P, ‖w p‖ ^ 2) ^ j := by
  have hh := finite_fiber_sum_norm_sq_le (primeTupleProduct P j)
    (fun a => ∏ r, w (a r)) j.factorial
    (fun n _ => prime_tuple_product_fiber_card_le_factorial P hP j n)
  exact hh.trans_eq (congrArg (fun x : ℝ => (j.factorial : ℝ) * x)
    (prime_tuple_weight_sq_sum P w j))
end Bounty
end
section
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def primeMomentExceptionalExponent (c C d : ℝ) : ℝ :=
  1 + Real.log (2 * C) + d + c * (Real.log (2 * C * (c + 1)) + d + 1)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem prime_moment_exceptional_exponent_one_le {c C d : ℝ}
    (hc : 0 ≤ c) (hC : 1 ≤ C) (hd : 0 ≤ d) :
    1 ≤ primeMomentExceptionalExponent c C d := by
  have hlog : 0 ≤ Real.log (2 * C) := Real.log_nonneg (by linarith)
  have hbase : 1 ≤ 2 * C * (c + 1) := by nlinarith
  have hlog' : 0 ≤ Real.log (2 * C * (c + 1)) := Real.log_nonneg hbase
  have hh := mul_nonneg hc (add_nonneg (add_nonneg hlog' hd) zero_le_one)
  unfold primeMomentExceptionalExponent
  linarith only [hlog, hd, hh]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem prime_moment_exceptional_budget_le_exp {N L Y P a b c C d : ℝ}
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hc : 0 ≤ c) (hC : 1 ≤ C) (hd : 0 ≤ d)
    (hL : Real.exp 1 ≤ L) (hY : 1 ≤ Y) (hlogY : Real.log Y ≤ c * L)
    (hPlo : Real.exp (L ^ a) / 2 ≤ P) (hPhi : P ≤ Real.exp (L ^ b))
    (hN : N ≤ (C * L ^ d) * Y * (primeMomentDegree Y P).factorial *
      ((C * L ^ d) / P) ^ primeMomentDegree Y P) :
    N ≤ Real.exp (primeMomentExceptionalExponent c C d *
      (L ^ b + L ^ (1 - a) * Real.log L)) := by
  have hL0 : 0 < L := (Real.exp_pos 1).trans_le hL
  have hL1 : 1 ≤ L := (Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 1)).trans hL
  have hlogL : 1 ≤ Real.log L := (Real.le_log_iff_exp_le hL0).mpr hL
  have hC0 : 0 < C := zero_lt_one.trans_le hC
  have hP0 : 0 < P := (div_pos (Real.exp_pos _) (by norm_num : (0 : ℝ) < 2)).trans_le hPlo
  have hP1 : 1 < 2 * P := by
    have he := Real.one_lt_exp_iff.mpr (Real.rpow_pos_of_pos hL0 a)
    linarith
  let j := primeMomentDegree Y P
  let R := L ^ (1 - a)
  have hR1 : 1 ≤ R := Real.one_le_rpow hL1 (by linarith)
  have hRL : R ≤ L := by
    simpa only [Real.rpow_one] using
      (Real.rpow_le_rpow_of_exponent_le hL1 (show 1 - a ≤ 1 by linarith))
  have hj : (j : ℝ) ≤ c * R := prime_moment_degree_le hL0 hY hlogY hPlo
  have hjmax : max 1 (j : ℝ) ≤ (c + 1) * L := by
    apply max_le
    · nlinarith only [hL1, mul_nonneg hc hL0.le]
    · have hh := mul_le_mul_of_nonneg_left hRL hc
      linarith only [hj, hh, hL0]
  have hLd : 0 < L ^ d := Real.rpow_pos_of_pos hL0 d
  have hB : 0 < C * L ^ d := mul_pos hC0 hLd
  have hmax : 0 < max 1 (j : ℝ) := zero_lt_one.trans_le (le_max_left _ _)
  have hbase : 0 < 2 * (C * L ^ d) * max 1 (j : ℝ) := by positivity
  have hbudget : N ≤ (C * L ^ d) * (2 * P) *
      (2 * (C * L ^ d) * max 1 (j : ℝ)) ^ j :=
    hN.trans (prime_moment_scalar_budget hY hP1 hB.le hB.le)
  have htotal : 0 < (C * L ^ d) * (2 * P) *
      (2 * (C * L ^ d) * max 1 (j : ℝ)) ^ j := by positivity
  apply hbudget.trans
  apply (Real.log_le_iff_le_exp htotal).mp
  have hlogP : Real.log P ≤ L ^ b := (Real.log_le_iff_le_exp hP0).mpr hPhi
  have htwoC : 0 < 2 * C := by positivity
  have hcc : 0 < 2 * C * (c + 1) := by positivity
  have hpref : Real.log ((C * L ^ d) * (2 * P)) ≤
      Real.log (2 * C) + d * Real.log L + L ^ b := by
    rw [show (C * L ^ d) * (2 * P) = ((2 * C) * L ^ d) * P by ring,
      Real.log_mul (mul_pos htwoC hLd).ne' hP0.ne', Real.log_mul htwoC.ne' hLd.ne',
      Real.log_rpow hL0]
    linarith
  have hbnd : 2 * (C * L ^ d) * max 1 (j : ℝ) ≤
      (2 * C * (c + 1)) * L ^ (d + 1) := by
    calc
      _ ≤ 2 * (C * L ^ d) * ((c + 1) * L) :=
        mul_le_mul_of_nonneg_left hjmax (by positivity)
      _ = _ := by rw [Real.rpow_add hL0, Real.rpow_one]; ring
  have hlogBase : Real.log (2 * (C * L ^ d) * max 1 (j : ℝ)) ≤
      Real.log (2 * C * (c + 1)) + (d + 1) * Real.log L := by
    have hh := Real.log_le_log hbase hbnd
    rwa [Real.log_mul hcc.ne' (Real.rpow_pos_of_pos hL0 _).ne', Real.log_rpow hL0] at hh
  have hlog2C : 0 ≤ Real.log (2 * C) := Real.log_nonneg (by linarith)
  have hlogCC : 0 ≤ Real.log (2 * C * (c + 1)) := Real.log_nonneg (by nlinarith)
  have hlogBound0 : 0 ≤ Real.log (2 * C * (c + 1)) + (d + 1) * Real.log L := by positivity
  have hpowered : (j : ℝ) * Real.log (2 * (C * L ^ d) * max 1 (j : ℝ)) ≤
      c * R * (Real.log (2 * C * (c + 1)) + (d + 1) * Real.log L) :=
    (mul_le_mul_of_nonneg_left hlogBase (Nat.cast_nonneg j)).trans
      (mul_le_mul_of_nonneg_right hj hlogBound0)
  rw [Real.log_mul (mul_pos hB (by positivity)).ne' (pow_pos hbase j).ne', Real.log_pow]
  have hfirst : Real.log (2 * C) + d * Real.log L ≤
      (Real.log (2 * C) + d) * (R * Real.log L) := by
    have hRlog : 1 ≤ R * Real.log L := one_le_mul_of_one_le_of_one_le hR1 hlogL
    have h1 := mul_le_mul_of_nonneg_left hRlog hlog2C
    have h2 := mul_le_mul_of_nonneg_right hR1 (mul_nonneg hd (by linarith : 0 ≤ Real.log L))
    nlinarith only [h1, h2]
  have hsecond : c * R * (Real.log (2 * C * (c + 1)) + (d + 1) * Real.log L) ≤
      (c * (Real.log (2 * C * (c + 1)) + d + 1)) * (R * Real.log L) := by
    have hh := mul_le_mul_of_nonneg_left hlogL hlogCC
    have hh' := mul_le_mul_of_nonneg_left hh (mul_nonneg hc (by linarith : 0 ≤ R))
    nlinarith only [hh']
  have hsum : Real.log ((C * L ^ d) * (2 * P)) +
      (j : ℝ) * Real.log (2 * (C * L ^ d) * max 1 (j : ℝ)) ≤
      (Real.log (2 * C) + d + c * (Real.log (2 * C * (c + 1)) + d + 1)) *
        (R * Real.log L) + L ^ b := by
    linarith only [add_le_add hpref hpowered, add_le_add hfirst hsecond]
  refine hsum.trans ?_
  have hcoeff : 0 ≤ Real.log (2 * C) + d + c * (Real.log (2 * C * (c + 1)) + d + 1) := by positivity
  have hpos := mul_nonneg hcoeff (Real.rpow_nonneg hL0.le b)
  have hRlog0 : 0 ≤ R * Real.log L := by positivity
  dsimp only [primeMomentExceptionalExponent]
  change _ ≤ (1 + Real.log (2 * C) + d + c * (Real.log (2 * C * (c + 1)) + d + 1)) *
    (L ^ b + R * Real.log L)
  nlinarith only [hpos, hRlog0]
end Bounty
end
section
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem prime_moment_remove_threshold {X B D η : ℝ} (j : ℕ) (hη : 0 < η)
    (h : X * (η ^ j) ^ 2 ≤ B * D ^ j) :
    X ≤ B * (D / η ^ 2) ^ j := by
  have he : (η ^ j) ^ 2 = (η ^ 2) ^ j := by
    rw [← pow_mul, ← pow_mul, Nat.mul_comm j 2]
  rw [he] at h
  calc
    X ≤ (B * D ^ j) / (η ^ 2) ^ j := (le_div_iff₀ (pow_pos (sq_pos_of_pos hη) j)).mpr h
    _ = B * (D / η ^ 2) ^ j := by rw [div_pow]; ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem prime_moment_rpow_threshold_ratio (P A : ℝ) {L : ℝ} (hL : 0 < L) :
    (2 / P) / (L ^ (-A)) ^ 2 = 2 * L ^ (2 * A) / P := by
  rw [Real.rpow_neg hL.le, inv_pow, div_inv_eq_mul]
  have he : (L ^ A) ^ (2 : ℕ) = L ^ (2 * A) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hL.le]
    congr 1
    ring
  rw [he]
  ring
end Bounty
end
section
open scoped BigOperators
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem separated_reciprocal_row_bound {ι : Type*} (s : Finset ι) (x : ι → ℝ)
    (N : ℕ) (i : ι) (hi : i ∈ s)
    (hsep : ∀ j ∈ s, ∀ k ∈ s, j ≠ k → 1 ≤ |x j - x k|)
    (hspan : ∀ j ∈ s, |x i - x j| ≤ N) :
    (∑ j ∈ s, (1 + |x i - x j|)⁻¹) ≤ 1 + 2 * (1 + Real.log N) := by
  classical
  have hl := separated_positive_reciprocal_sum (s.filter (fun j => x j < x i))
    (fun j => x i - x j) N
    (fun j hj => by
      have hj' := Finset.mem_filter.mp hj
      have hji : i ≠ j := by intro h; subst j; exact (lt_irrefl _ hj'.2)
      simpa only [abs_of_nonneg (sub_nonneg.mpr hj'.2.le)] using hsep i hi j hj'.1 hji)
    (fun j hj => by
      have hj' := Finset.mem_filter.mp hj
      simpa only [abs_of_nonneg (sub_nonneg.mpr hj'.2.le)] using hspan j hj'.1)
    (fun j hj k hk hjk => by
      have h := hsep k (Finset.mem_filter.mp hk).1 j (Finset.mem_filter.mp hj).1 hjk.symm
      convert h using 1
      congr 1
      ring)
  have hr := separated_positive_reciprocal_sum (s.filter (fun j => x i < x j))
    (fun j => x j - x i) N
    (fun j hj => by
      have hj' := Finset.mem_filter.mp hj
      have hji : j ≠ i := by intro h; subst j; exact (lt_irrefl _ hj'.2)
      simpa only [abs_of_nonneg (sub_nonneg.mpr hj'.2.le)] using hsep j hj'.1 i hi hji)
    (fun j hj => by
      have hj' := Finset.mem_filter.mp hj
      simpa only [abs_of_nonpos (sub_nonpos.mpr hj'.2.le), neg_sub] using hspan j hj'.1)
    (fun j hj k hk hjk => by
      simpa only [sub_sub_sub_cancel_right] using
        hsep j (Finset.mem_filter.mp hj).1 k (Finset.mem_filter.mp hk).1 hjk)
  have he : (∑ j ∈ s, (1 + |x i - x j|)⁻¹) = 1 +
      (∑ j ∈ s.filter (fun j => x j < x i), (1 + (x i - x j))⁻¹) +
      (∑ j ∈ s.filter (fun j => x i < x j), (1 + (x j - x i))⁻¹) := by
    have hp (j : ι) (hj : j ∈ s) : (1 + |x i - x j|)⁻¹ =
        (if j = i then 1 else 0) +
        (if x j < x i then (1 + (x i - x j))⁻¹ else 0) +
        (if x i < x j then (1 + (x j - x i))⁻¹ else 0) := by
      by_cases hji : j = i
      · subst j
        simp
      · have hne : x j ≠ x i := by
          intro h
          have h := hsep j hj i hi hji
          norm_num [‹x j = x i›] at h
        rcases lt_or_gt_of_ne hne with h | h
        · simp [hji, h, not_lt.mpr h.le, abs_of_nonneg (sub_nonneg.mpr h.le)]
        · simp [hji, h, not_lt.mpr h.le, abs_of_nonpos (sub_nonpos.mpr h.le), neg_sub]
    rw [Finset.sum_congr rfl hp]
    simp only [Finset.sum_add_distrib, Finset.sum_filter]
    simp [hi]
  rw [he]
  linarith
end Bounty
end
section
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def logarithmicDerivativeChain (u c : ℝ) : ℕ → ℝ → ℝ
  | 0, x => u * Real.log (x+c)
  | k+1, x => u * (-1:ℝ)^k * (k.factorial:ℝ) / (x+c)^(k+1)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem logarithmic_derivative_chain_hasDerivAt
    (u c : ℝ) (k : ℕ) (x : ℝ) (hx : 0 < x+c) :
    HasDerivAt (logarithmicDerivativeChain u c k)
      (logarithmicDerivativeChain u c (k+1) x) x := by
  cases k with
  | zero =>
    have hf : logarithmicDerivativeChain u c 0 = (fun y => u * Real.log (y+c)) := by
      funext y; rfl
    rw [hf]
    have h := (((hasDerivAt_id x).add_const c).log (ne_of_gt hx)).const_mul u
    simpa only [logarithmicDerivativeChain, id_eq, one_div, div_eq_mul_inv,
      pow_zero, pow_one, Nat.factorial_zero, Nat.cast_one, mul_one, one_mul, Nat.zero_add] using h
  | succ k =>
    change HasDerivAt (fun y => u * (-1:ℝ)^k * (k.factorial:ℝ) / (y+c)^(k+1))
      (u * (-1:ℝ)^(k+1) * ((k+1).factorial:ℝ) / (x+c)^(k+1+1)) x
    have h := (hasDerivAt_const x (u * (-1:ℝ)^k * (k.factorial:ℝ))).div
      (((hasDerivAt_id x).add_const c).pow (k+1)) (pow_ne_zero _ (ne_of_gt hx))
    simp only [Pi.pow_apply, id_eq] at h
    convert h using 1 <;> try rfl
    all_goals
      try simp only [Nat.factorial_succ, Nat.cast_mul,
        Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel, mul_one, zero_mul, zero_sub,
        pow_succ]
    all_goals field_simp
section
variable
  (hs : List ℝ)
  (u c : ℝ)
  (k : ℕ)
  (x : ℝ)
  (hhs : ∀ h ∈ hs, 0 ≤ h)
  (hx : 0 < x+c)
include hs u c k x hhs hx
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem mixed_logarithmic_difference_mean_value
     :
    ∃ y ∈ Set.Icc x (x+hs.sum),
      mixedForwardDifference hs (logarithmicDerivativeChain u c k) x =
        hs.prod * logarithmicDerivativeChain u c (k+hs.length) y := by
  apply mixed_forward_difference_mean_value hs (logarithmicDerivativeChain u c)
    (-c) hhs
  · intro k y hy
    exact logarithmic_derivative_chain_hasDerivAt u c k y (by linarith)
  · linarith
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem mixed_logarithmic_difference_hasDerivAt
     :
    HasDerivAt (mixedForwardDifference hs (logarithmicDerivativeChain u c k))
      (mixedForwardDifference hs (logarithmicDerivativeChain u c (k+1)) x) x := by
  apply mixed_forward_difference_hasDerivAt hs _ _ (-c) hhs
  · intro y hy
    exact logarithmic_derivative_chain_hasDerivAt u c k y (by linarith)
  · linarith
end
end Bounty
end
section
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem mixed_forward_difference_append (hs ts : List ℝ) (f : ℝ → ℝ) (x : ℝ) :
    mixedForwardDifference (hs++ts) f x =
      mixedForwardDifference hs (mixedForwardDifference ts f) x := by
  induction hs generalizing x with
  | nil => rfl
  | cons h hs ih => simp only [List.cons_append, mixedForwardDifference, ih]
end Bounty
end
section
namespace Bounty
section
variable
  (H B C η : ℝ)
  (m : ℕ)
  (hη : 0 ≤ η)
  (hη1 : η ≤ 1)
  (hC : 1 ≤ C)
  (hH : 2/H ≤ C*η)
  (hB : B ≤ C*η)
include H B C η m hη hη1 hC hH hB
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem van_der_corput_scalar_le_roots  :
    vanDerCorputScalarBound H B m ≤ 5^m*C*repeatedSquareRoot m η := by
  induction m with
  | zero => simpa only [vanDerCorputScalarBound,repeatedSquareRoot,pow_zero,one_mul] using hB
  | succ m ih =>
    have hr := repeated_square_root_nonneg m hη
    have hηr := le_repeated_square_root m hη1
    have hp : (1 : ℝ) ≤ 5^m := one_le_pow₀ (by norm_num)
    have hc : 1 ≤ 5^m*C := by nlinarith
    have hCm : C ≤ 5^m*C := by nlinarith
    have hCη : C*η ≤ C*repeatedSquareRoot m η := mul_le_mul_of_nonneg_left hηr (by linarith)
    have hCr := mul_le_mul_of_nonneg_right hCm hr
    have hsum : 2/H+4*vanDerCorputScalarBound H B m ≤
        (5*(5^m*C))*repeatedSquareRoot m η := by nlinarith
    have hcoef : 5*(5^m*C) ≤ (5*(5^m*C))^2 := by nlinarith
    have hmul := mul_le_mul_of_nonneg_right hcoef hr
    have hsqrt := Real.sq_sqrt hr
    change Real.sqrt (2/H+4*vanDerCorputScalarBound H B m) ≤ _
    apply Real.sqrt_le_iff.mpr
    constructor
    · change 0 ≤ 5^(m+1)*C*Real.sqrt (repeatedSquareRoot m η)
      positivity
    · change 2/H+4*vanDerCorputScalarBound H B m ≤
        (5^(m+1)*C*Real.sqrt (repeatedSquareRoot m η))^2
      calc
        _ ≤ (5*(5^m*C))^2*repeatedSquareRoot m η := hsum.trans hmul
        _ = _ := by
          have hpow : 5^(m+1)*C = 5*(5^m*C) := by rw [pow_succ]; ring
          rw [hpow]
          symm
          rw [mul_pow,hsqrt]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem van_der_corput_scalar_le_rpow  :
    vanDerCorputScalarBound H B m ≤ 5^m*C*η^((2:ℝ)^m)⁻¹ := by
  simpa only [repeated_square_root_eq_rpow m hη] using
    van_der_corput_scalar_le_roots H B C η m hη hη1 hC hH hB
end
end Bounty
end
section
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem long_frequency_upper_power (K : ℕ) (x N τ ε : ℝ)
    (hx : 1 ≤ x) (hτ : 0 < τ) (hε : ε ≤ 1)
    (hscale : x^(τ/2) ≤ N) (hK : 4/τ+1 ≤ (K : ℝ)) :
    x^2 ≤ N^((K : ℝ)-ε) := by
  have hxp : 0 < x := lt_of_lt_of_le (by norm_num) hx
  have hquot : 0 < 4/τ := div_pos (by norm_num) hτ
  have hexp : 0 ≤ (K : ℝ)-ε := by linarith
  have hmul : 4 ≤ ((K : ℝ)-1)*τ := (div_le_iff₀ hτ).mp (by linarith)
  have he : 2 ≤ (τ/2)*((K : ℝ)-ε) := by nlinarith
  calc
    x^2 = x^(2 : ℝ) := by norm_num
    _ ≤ x^((τ/2)*((K : ℝ)-ε)) := Real.rpow_le_rpow_of_exponent_le hx he
    _ = (x^(τ/2))^((K : ℝ)-ε) := Real.rpow_mul hxp.le _ _
    _ ≤ N^((K : ℝ)-ε) := Real.rpow_le_rpow (Real.rpow_nonneg hxp.le _) hscale hexp
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def cleanAuxiliaryBadWeight {A P : Type*} [Fintype A] [DecidableEq A]
    (μ : P → ℝ) (T : Finset P) (s : A → P) : ℝ :=
  cleanAuxiliaryWeight μ s *
    (if (∃ a, s a ∈ T) ∨ ¬Function.Injective s then 1 else 0)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem clean_auxiliary_bad_weight_le {A P : Type*}
    [Fintype A] [DecidableEq A] [Fintype P]
    (μ : P → ℝ) (hμ0 : ∀ p, 0 ≤ μ p) (hμ : ∑ p, μ p = 1)
    (T : Finset P) (a₀ : ℝ) (ha₀ : 0 ≤ a₀) (hatom : ∀ p, μ p ≤ a₀) :
    (∑ s : A → P, cleanAuxiliaryBadWeight μ T s) ≤
      (Fintype.card A : ℝ) * (T.card + Fintype.card A) * a₀ := by
  exact clean_auxiliary_forbidden_or_repeated_mass_le μ hμ0 hμ T a₀ ha₀ hatom
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalSharedForbidden {G : Type*} {P : G → Finset ℕ} {J : ℕ}
    (C : G → Finset (Fin J)) (aux : PhysicalAuxLabels P C) (g : G) (w z : ℕ) : Finset (P g) :=
  univ.filter (fun p => p.val ∈ w.primeFactors ∪ z.primeFactors ∨ ∃ j, aux g j = p)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_shared_forbidden_card {G : Type*} {P : G → Finset ℕ} {J : ℕ}
    (C : G → Finset (Fin J)) (aux : PhysicalAuxLabels P C) (g : G) (w z : ℕ) :
    (physicalSharedForbidden C aux g w z).card ≤
      w.primeFactors.card + z.primeFactors.card + (C g).card := by
  have he : (physicalSharedForbidden C aux g w z).image Subtype.val ⊆
      (w.primeFactors ∪ z.primeFactors) ∪ univ.image (fun j : C g => (aux g j).val) := by
    intro p hp
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hp
    rcases (mem_filter.mp ha).2 with h | ⟨j, hj⟩
    · exact mem_union_left _ h
    · exact mem_union_right _ (mem_image.mpr ⟨j, mem_univ _, congrArg Subtype.val hj⟩)
  calc
    _ = ((physicalSharedForbidden C aux g w z).image Subtype.val).card :=
      (card_image_of_injective _ Subtype.val_injective).symm
    _ ≤ ((w.primeFactors ∪ z.primeFactors) ∪ univ.image (fun j : C g => (aux g j).val)).card :=
      card_le_card he
    _ ≤ (w.primeFactors ∪ z.primeFactors).card +
        (univ.image (fun j : C g => (aux g j).val)).card := card_union_le _ _
    _ ≤ _ := add_le_add (card_union_le _ _) ((card_image_le).trans_eq (by simp))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_shared_forbidden_log_card {G : Type*} {P : G → Finset ℕ} {J : ℕ}
    (C : G → Finset (Fin J)) (aux : PhysicalAuxLabels P C) (g : G)
    {w z : ℕ} (hw : 0 < w) (hz : 0 < z) :
    ((physicalSharedForbidden C aux g w z).card : ℝ) ≤
      Real.log w / Real.log 2 + Real.log z / Real.log 2 + (C g).card := by
  calc
    _ ≤ (w.primeFactors.card : ℝ) + z.primeFactors.card + (C g).card := by
      exact_mod_cast physical_shared_forbidden_card C aux g w z
    _ ≤ _ := add_le_add (add_le_add (primeFactors_card_le_log_div_log_two hw)
      (primeFactors_card_le_log_div_log_two hz)) le_rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_mem_shared_forbidden_iff {G : Type*} {P : G → Finset ℕ} {J : ℕ}
    (C : G → Finset (Fin J)) (aux : PhysicalAuxLabels P C) (g : G)
    (hprime : ∀ p ∈ P g, p.Prime) {w z : ℕ} (hw : 0 < w) (hz : 0 < z) (p : P g) :
    p ∈ physicalSharedForbidden C aux g w z ↔
      p.val ∣ w ∨ p.val ∣ z ∨ ∃ j, aux g j = p := by
  simp only [physicalSharedForbidden, mem_filter, mem_univ, true_and, mem_union]
  constructor
  · rintro ((h | h) | h)
    · exact Or.inl (Nat.dvd_of_mem_primeFactors h)
    · exact Or.inr (Or.inl (Nat.dvd_of_mem_primeFactors h))
    · exact Or.inr (Or.inr h)
  · rintro (h | h | h)
    · exact Or.inl (Or.inl ((hprime _ p.property).mem_primeFactors h (by omega)))
    · exact Or.inl (Or.inr ((hprime _ p.property).mem_primeFactors h (by omega)))
    · exact Or.inr h
end Bounty
end
section
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem terminal_shift_product_bounds (hs : List ℝ) {N eps : ℝ} {k : ℕ}
    (hN : 1 ≤ N) (heps : 0 ≤ eps) (hk : 2 ≤ k) (hlen : hs.length = k-2)
    (hhs : ∀ h ∈ hs, 1 ≤ h ∧ h ≤ (⌊N^(eps/(2*(k : ℝ)))⌋₊ : ℝ)) :
    1 ≤ hs.prod ∧ hs.prod ≤ N^(eps/2) := by
  have hN0 : 0 < N := by linarith
  have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  have he : 0 ≤ eps/(2*(k : ℝ)) := by positivity
  have hbase : 1 ≤ N^(eps/(2*(k : ℝ))) := Real.one_le_rpow hN he
  have hfloor : (⌊N^(eps/(2*(k : ℝ)))⌋₊ : ℝ) ≤ N^(eps/(2*(k : ℝ))) :=
    Nat.floor_le (by positivity)
  refine ⟨List.one_le_prod (fun h hh => (hhs h hh).1),?_⟩
  have hp : hs.prod ≤ (N^(eps/(2*(k : ℝ))))^hs.length := by
    have h := List.prod_map_le_prod_map₀ (s := hs)
      (fun x : ℝ => x) (fun _ : ℝ => N^(eps/(2*(k : ℝ))))
      (fun h hh => (show 0 ≤ h by linarith [(hhs h hh).1]))
      (fun h hh => ((hhs h hh).2).trans hfloor)
    simpa only [List.map_id',List.map_const',List.prod_replicate] using h
  calc
    hs.prod ≤ (N^(eps/(2*(k : ℝ))))^hs.length := hp
    _ ≤ (N^(eps/(2*(k : ℝ))))^k := pow_le_pow_right₀ hbase (by omega)
    _ = N^(eps/2) := by
      rw [← Real.rpow_mul_natCast hN0.le]
      congr 1
      field_simp
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem scaled_curvature_power_bounds {N eps K P T : ℝ} {k : ℕ}
    (hN : 1 ≤ N) (hK : 0 ≤ K) (hPlo : 1 ≤ P) (hPhi : P ≤ N^(eps/2))
    (hTlo : N^((k : ℝ)-2+eps) ≤ T) (hThi : T ≤ N^((k : ℝ)-eps)) :
    K*N^(-2+eps) ≤ K*P*T/N^k ∧ K*P*T/N^k ≤ K*N^(-eps/2) := by
  have hN0 : 0 < N := by linarith
  have hT0 : 0 ≤ T := (Real.rpow_pos_of_pos hN0 _).le.trans hTlo
  have hp : N^((k : ℝ)-2+eps) ≤ P*T := by
    have h := mul_le_mul_of_nonneg_right hPlo hT0
    simp only [one_mul] at h
    exact hTlo.trans h
  have hq : P*T ≤ N^((k : ℝ)-eps/2) := by
    have h := mul_le_mul hPhi hThi hT0 (Real.rpow_nonneg hN0.le _)
    rw [← Real.rpow_add hN0] at h
    have he : eps/2+((k : ℝ)-eps) = (k : ℝ)-eps/2 := by ring
    rwa [he] at h
  have hquot (x : ℝ) : N^x/N^k = N^(x-(k : ℝ)) := by
    rw [Real.rpow_sub hN0,Real.rpow_natCast]
  constructor
  · calc
      K*N^(-2+eps) = K*N^((k : ℝ)-2+eps)/N^k := by
        rw [mul_div_assoc,hquot]
        congr 1
        congr 1
        ring
      _ ≤ K*(P*T)/N^k := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hp hK) (by positivity)
      _ = _ := by ring
  · calc
      K*P*T/N^k ≤ K*N^((k : ℝ)-eps/2)/N^k := div_le_div_of_nonneg_right
        (by simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hq hK) (by positivity)
      _ = K*N^(-eps/2) := by
        rw [mul_div_assoc,hquot]
        congr 1
        congr 1
        ring
end Bounty
end
section
open Finset
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem rough_interval_oscillation_of_divisor_sums
    (a b : ℕ) (lam : ℕ → ℝ) (F : ℕ → ℂ) {z Y Q M E : ℝ}
    (hY : 0 ≤ Y) (hQ : 0 ≤ Q)
    (hpoint : ∀ n : ℕ, n ≠ 0 →
      (if ∀ p ∈ n.primeFactors, z < (p : ℝ) then (1 : ℝ) else 0) ≤
        ∑ d ∈ n.divisors, lam d)
    (hF : ∀ n ∈ Ioc a b, ‖F n‖ ≤ 1)
    (hover : (∑ n ∈ Ioc a b, ∑ d ∈ n.divisors, lam d)-
      (((Ioc a b).filter (fun n : ℕ => ∀ p ∈ n.primeFactors, z < (p : ℝ))).card : ℝ) ≤ E)
    (hmass : (∑ d ∈ Icc 1 b, |lam d|/(d : ℝ)) ≤ M)
    (hdiv : ∀ d ∈ Icc 1 b, lam d ≠ 0 →
      ‖∑ n ∈ (Ioc a b).filter (fun n => d ∣ n), F n‖ ≤ Y*Q/(d : ℝ)) :
    ‖∑ n ∈ (Ioc a b).filter (fun n : ℕ => ∀ p ∈ n.primeFactors, z < (p : ℝ)), F n‖ ≤
      E+Y*Q*M := by
  have hd := rough_divisor_majorant_complex_error lam a b F (by norm_num : (0 : ℝ) ≤ 1)
    hpoint hF hover
  rw [one_mul] at hd
  have hm := interval_divisor_sum_norm_bound a b (fun d => (lam d : ℂ)) F
    (fun d => Y*Q/(d : ℝ)) (by
      intro d hd hne
      apply hdiv d hd
      intro hz
      exact hne (by simp [hz]))
  have hcoeff : (∑ d ∈ Icc 1 b, ‖(lam d : ℂ)‖*(Y*Q/(d : ℝ))) ≤ Y*Q*M := by
    calc
      _ = Y*Q*(∑ d ∈ Icc 1 b, |lam d|/(d : ℝ)) := by
        rw [mul_sum]
        apply sum_congr rfl
        intro d hd
        rw [Complex.norm_real,Real.norm_eq_abs]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hmass (mul_nonneg hY hQ)
  have hm' : ‖∑ n ∈ Ioc a b, ((∑ d ∈ n.divisors, lam d : ℝ) : ℂ)*F n‖ ≤ Y*Q*M := by
    push_cast
    exact hm.trans hcoeff
  have ht := norm_sub_norm_le
    (∑ n ∈ (Ioc a b).filter (fun n : ℕ => ∀ p ∈ n.primeFactors, z < (p : ℝ)), F n)
    (∑ n ∈ Ioc a b, ((∑ d ∈ n.divisors, lam d : ℝ) : ℂ)*F n)
  linarith
end Bounty
end
section
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem primePoolFreePart_div_of_free (P : Finset ℕ) {d n : ℕ}
    (hn : n ≠ 0) (hd : d ∣ n) (hfree : Disjoint d.primeFactors P) :
    primePoolFreePart P (n / d) = primePoolFreePart P n / d := by
  have he : d * (n / d) = n := Nat.mul_div_cancel' hd
  have hd0 : d ≠ 0 := by intro h; apply hn; rw [← he, h, zero_mul]
  have hq0 : n / d ≠ 0 := by intro h; apply hn; rw [← he, h, mul_zero]
  have hf := congrArg (primePoolFreePart P) he
  rw [primePoolFreePart_mul P hd0 hq0,
    primePoolFreePart_eq_self_of_disjoint P hd0 hfree] at hf
  rw [← hf]
  exact (Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hd0)).symm
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem invariant_pool_free_divisor_weight (P : Finset ℕ) (W : ℕ → ℂ)
    (hW : ∀ a b : ℕ, b ≠ 0 → Disjoint b.primeFactors P → W (a * b) = W a)
    {d n : ℕ} (hn : n ≠ 0) (hd : d ∣ n) (hfree : Disjoint d.primeFactors P) :
    W n = W (n / d) := by
  have hd0 : d ≠ 0 := by
    intro h
    rw [h] at hd
    simp only [zero_dvd_iff] at hd
    exact hn hd
  simpa only [Nat.div_mul_cancel hd] using hW (n / d) d hd0 hfree
end Bounty
end
section
open MeasureTheory Set
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem three_regime_integral_decay (R : ℝ) (S Q M T : ℝ → ℂ)
    (hS : Continuous S) (hQ : Continuous Q) (hM : Continuous M) (hT : Continuous T)
    {L A Cmean Csparse s q t As H B B0 : ℝ} (hL : 4 ≤ L)
    (hAs : A + Cmean + 1 ≤ 2 * As)
    (hH : A + 2 * s + Csparse + 1 ≤ 2 * H)
    (hB : A + B0 + 2 * s + 2 * q + 2 * t + 1 ≤ 2 * B)
    (hSbound : ∀ u ∈ Icc (-R) R, ‖S u‖ ≤ L ^ s)
    (hQbound : ∀ u ∈ Icc (-R) R, ‖Q u‖ ≤ L ^ q)
    (hTbound : ∀ u ∈ Icc (-R) R, ‖T u‖ ≤ L ^ t)
    (hhigh : ∀ u ∈ Icc (-R) R, L ^ (-As) < ‖S u‖ →
      L ^ B0 < |u| → ‖Q u‖ ≤ L ^ (-H))
    (hlow : ∀ u ∈ Icc (-R) R, |u| ≤ L ^ B0 → ‖M u‖ ≤ L ^ (-B))
    (hmean : (∫ u in Icc (-R) R, ‖Q u * M u * T u‖ ^ 2) ≤ L ^ Cmean)
    (hsparse : (∫ u in {u ∈ Icc (-R) R | L ^ (-As) < ‖S u‖},
      ‖M u * T u‖ ^ 2) ≤ L ^ Csparse) :
    (∫ u in Icc (-R) R, ‖S u * Q u * M u * T u‖ ^ 2) ≤ L ^ (-A) := by
  have hL0 : 0 < L := by linarith
  have hn (z : ℝ) : 0 ≤ L ^ z := Real.rpow_nonneg hL0.le z
  calc
    _ ≤ (L ^ (-As)) ^ (2 : ℕ) * (∫ u in Icc (-R) R, ‖Q u * M u * T u‖ ^ 2) +
        (L ^ s) ^ (2 : ℕ) * (L ^ (-H)) ^ (2 : ℕ) *
          (∫ u in {u ∈ Icc (-R) R | L ^ (-As) < ‖S u‖}, ‖M u * T u‖ ^ 2) +
        2 * L ^ B0 * (L ^ s) ^ (2 : ℕ) * (L ^ q) ^ (2 : ℕ) *
          (L ^ (-B)) ^ (2 : ℕ) * (L ^ t) ^ (2 : ℕ) :=
      three_regime_integral_bound R (L ^ B0) (L ^ (-As)) (L ^ s) (L ^ q)
        (L ^ (-H)) (L ^ (-B)) (L ^ t) S Q M T hS hQ hM hT
        (hn _) (hn _) (hn _) (hn _) (hn _) (hn _) (hn _)
        hSbound hQbound hTbound hhigh hlow
    _ ≤ (L ^ (-As)) ^ (2 : ℕ) * L ^ Cmean +
        (L ^ s) ^ (2 : ℕ) * (L ^ (-H)) ^ (2 : ℕ) * L ^ Csparse +
        2 * L ^ B0 * (L ^ s) ^ (2 : ℕ) * (L ^ q) ^ (2 : ℕ) *
          (L ^ (-B)) ^ (2 : ℕ) * (L ^ t) ^ (2 : ℕ) := by
      gcongr
    _ ≤ _ := three_regime_power_budget hL hAs hH hB
end Bounty
end
section
open Finset Set MeasureTheory
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem unit_interval_energy_le_sup (F : ℝ → ℂ) (hF : Continuous F)
    (j : ℤ) {t : ℝ} (ht : t ∈ Icc (j : ℝ) ((j : ℝ) + 1)) :
    ‖F t‖ ^ 2 ≤ unitIntervalEnergySup F j := by
  apply le_csSup ((isCompact_Icc.image (hF.norm.pow 2)).bddAbove)
  exact mem_image_of_mem _ ht
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem unit_interval_cover_energy (indices : Finset ℤ) (E : Set ℝ)
    (hE : MeasurableSet E) (F : ℝ → ℂ) (hF : Continuous F)
    (hcover : ∀ t ∈ E, ∃ j ∈ indices, t ∈ Icc (j : ℝ) ((j : ℝ) + 1)) :
    IntegrableOn (fun t => ‖F t‖ ^ 2) E ∧
      (∫ t in E, ‖F t‖ ^ 2) ≤ ∑ j ∈ indices, unitIntervalEnergySup F j := by
  let g (j : ℤ) : ℝ → ℝ :=
    (Icc (j : ℝ) ((j : ℝ) + 1)).indicator (fun _ => unitIntervalEnergySup F j)
  have hg0 (j : ℤ) (t : ℝ) : 0 ≤ g j t := by
    exact indicator_nonneg (fun _ _ => unit_interval_energy_sup_nonneg F hF j) t
  have hgi (j : ℤ) : Integrable (g j) := by
    apply (integrable_indicator_iff measurableSet_Icc).mpr
    exact integrableOn_const isCompact_Icc.measure_ne_top
  have hsum : Integrable (fun t => ∑ j ∈ indices, g j t) := by
    exact integrable_finsetSum indices (fun j _ => hgi j)
  have hdom (t : ℝ) : E.indicator (fun t => ‖F t‖ ^ 2) t ≤
      ∑ j ∈ indices, g j t := by
    by_cases ht : t ∈ E
    · rw [indicator_of_mem ht]
      obtain ⟨j, hj, htj⟩ := hcover t ht
      calc
        ‖F t‖ ^ 2 ≤ unitIntervalEnergySup F j := unit_interval_energy_le_sup F hF j htj
        _ = g j t := by simp only [g, indicator_of_mem htj]
        _ ≤ ∑ j ∈ indices, g j t := Finset.single_le_sum (fun k _ => hg0 k t) hj
    · rw [indicator_of_notMem ht]
      exact Finset.sum_nonneg (fun j _ => hg0 j t)
  have hfi : Integrable (E.indicator (fun t => ‖F t‖ ^ 2)) := by
    apply hsum.mono' ((hF.norm.pow 2).aestronglyMeasurable.indicator hE)
    apply Filter.Eventually.of_forall
    intro t
    change |E.indicator (fun t => ‖F t‖ ^ 2) t| ≤ _
    rw [abs_of_nonneg (indicator_nonneg (fun t _ => sq_nonneg ‖F t‖) t)]
    exact hdom t
  refine ⟨(integrable_indicator_iff hE).mp hfi, ?_⟩
  calc
    (∫ t in E, ‖F t‖ ^ 2) = ∫ t, E.indicator (fun t => ‖F t‖ ^ 2) t :=
      (integral_indicator hE).symm
    _ ≤ ∫ t, ∑ j ∈ indices, g j t := integral_mono hfi hsum hdom
    _ = ∑ j ∈ indices, ∫ t, g j t := integral_finsetSum indices (fun j _ => hgi j)
    _ = ∑ j ∈ indices, unitIntervalEnergySup F j := by
      apply Finset.sum_congr rfl
      intro j _
      simp only [g, integral_indicator_const _ measurableSet_Icc, Real.volume_real_Icc,
        (add_sub_cancel_left), smul_eq_mul]
      norm_num
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exceptional_integral_le_unit_suprema (indices : Finset ℤ) (E : Set ℝ)
    (hE : MeasurableSet E) (F : ℝ → ℂ) (hF : Continuous F)
    (hcover : ∀ t ∈ E, ∃ j ∈ indices, t ∈ Icc (j : ℝ) ((j : ℝ) + 1)) :
    (∫ t in E, ‖F t‖ ^ 2) ≤ ∑ j ∈ indices, unitIntervalEnergySup F j :=
  (unit_interval_cover_energy indices E hE F hF hcover).2
end Bounty
end
section
open Finset Set MeasureTheory
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_sum_integral_norm_sq_le_card {ι : Type*} (s : Finset ι)
    (F : ι → ℝ → ℂ) (hF : ∀ j, Continuous (F j)) {E : Set ℝ} {R : ℝ}
    (hE : MeasurableSet E) (hER : E ⊆ Icc (-R) R) :
    (∫ t in E, ‖∑ j ∈ s, F j t‖ ^ 2) ≤
      (s.card : ℝ) * ∑ j ∈ s, ∫ t in E, ‖F j t‖ ^ 2 := by
  have hi (j : ι) : IntegrableOn (fun t => ‖F j t‖ ^ 2) E :=
    (((hF j).norm.pow 2).continuousOn.integrableOn_Icc).mono_set hER
  have hscont : Continuous (fun t => ‖∑ j ∈ s, F j t‖ ^ 2) := by fun_prop
  have hsi : IntegrableOn (fun t => ‖∑ j ∈ s, F j t‖ ^ 2) E :=
    hscont.continuousOn.integrableOn_Icc.mono_set hER
  have hr : IntegrableOn (fun t => (s.card : ℝ) * ∑ j ∈ s, ‖F j t‖ ^ 2) E :=
    (integrable_finsetSum s (fun j _ => hi j)).const_mul _
  calc
    _ ≤ ∫ t in E, (s.card : ℝ) * ∑ j ∈ s, ‖F j t‖ ^ 2 :=
      setIntegral_mono_on hsi hr hE (fun t _ => finite_complex_sum_norm_sq_le_card s (fun j => F j t))
    _ = _ := by rw [integral_const_mul, integral_finsetSum s (fun j _ => hi j)]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_sum_integral_energy_power {ι : Type*} (s : Finset ι)
    (F : ι → ℝ → ℂ) (hF : ∀ j, Continuous (F j)) {E : Set ℝ} {R L C k : ℝ}
    (hE : MeasurableSet E) (hER : E ⊆ Icc (-R) R) (hL : 0 < L)
    (hcard : (s.card : ℝ) ≤ L ^ k)
    (henergy : ∀ j ∈ s, (∫ t in E, ‖F j t‖ ^ 2) ≤ L ^ C) :
    (∫ t in E, ‖∑ j ∈ s, F j t‖ ^ 2) ≤ L ^ (C + 2 * k) := by
  calc
    _ ≤ (s.card : ℝ) * ∑ j ∈ s, ∫ t in E, ‖F j t‖ ^ 2 :=
      finite_sum_integral_norm_sq_le_card s F hF hE hER
    _ ≤ (s.card : ℝ) * ∑ _j ∈ s, L ^ C :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum henergy) (Nat.cast_nonneg _)
    _ = (s.card : ℝ) * ((s.card : ℝ) * L ^ C) := by simp
    _ ≤ L ^ k * (L ^ k * L ^ C) := by gcongr
    _ = L ^ (C + 2 * k) := by rw [← Real.rpow_add hL, ← Real.rpow_add hL]; congr 1; ring
end Bounty
end
section
open Finset
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem natural_residue_interval_cast (a b : ℕ) {q : ℕ} [NeZero q]
    (r : ZMod q) (F : ℤ → ℂ) :
    ∑ n ∈ (Ioc a b).filter (fun n : ℕ => (n : ZMod q) = r), F (n : ℤ) =
      ∑ z ∈ (Ioc (a : ℤ) (b : ℤ)).filter (fun z : ℤ => (z : ZMod q) = r), F z := by
  classical
  apply sum_bij (fun (n : ℕ) _ => (n : ℤ))
  · intro n hn
    obtain ⟨hn,hr⟩ := mem_filter.mp hn
    obtain ⟨hl,hu⟩ := mem_Ioc.mp hn
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨by exact_mod_cast hl,by exact_mod_cast hu⟩,
      by simpa only [Int.cast_natCast] using hr⟩
  · intro n hn m hm he
    exact_mod_cast he
  · intro z hz
    obtain ⟨hz,hr⟩ := mem_filter.mp hz
    obtain ⟨hl,hu⟩ := mem_Ioc.mp hz
    have hz0 : 0 ≤ z := by omega
    have he : (z.toNat : ℤ) = z := Int.toNat_of_nonneg hz0
    refine ⟨z.toNat,mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega,by omega⟩,?_⟩,he⟩
    have hc := congrArg (fun t : ℤ => (t : ZMod q)) he
    simpa only [Int.cast_natCast] using hc.trans hr
  · intro n hn
    rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem natural_residue_interval_sum (a b : ℕ) {q : ℕ} [NeZero q]
    (r : ZMod q) (F : ℤ → ℂ) :
    ∑ n ∈ (Ioc a b).filter (fun n : ℕ => (n : ZMod q) = r), F (n : ℤ) =
      ∑ y ∈ Icc (((a : ℤ)-(r.val : ℤ))/(q : ℤ)+1) (((b : ℤ)-(r.val : ℤ))/(q : ℤ)),
        F (y*(q : ℤ)+r.val) := by
  rw [natural_residue_interval_cast,integer_residue_interval_sum]
end Bounty
end
section
open Filter
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_long_rough_sieve_scales {a : ℝ} (ha : 0 < a) (T N0 : ℝ) :
    ∀ᶠ L : ℝ in atTop, ∀ Y q : ℝ, Real.exp (a*L) ≤ Y → 0 < q → q ≤ L^T →
      let Z := (Real.exp (Real.sqrt L))^(4*(roughCellSieveOrder L : ℝ)+2)
      N0 ≤ Y/(Z*q) ∧
      (Real.exp L)^(a/2) ≤ Y/(Z*q) ∧
      Z/Y ≤ Real.exp (-(a/2)*L) ∧
      Real.log (2*Real.exp (Real.sqrt L)) ≤ 2*L := by
  have hmod := eventually_exp_neg_rpow_mul_rpow_le
    (by norm_num : (0 : ℝ) < 1) (show 0 < a/4 by positivity) T 0
  have hthreshold := (Real.tendsto_exp_atTop.comp
    (tendsto_id.const_mul_atTop (half_pos ha))).eventually_ge_atTop N0
  filter_upwards [eventually_rough_cell_sieve_level_le (show 0 < a/2 by positivity),
    hmod,hthreshold,eventually_ge_atTop (1 : ℝ)] with L hlevel hmodL hthresholdL hL
  intro Y q hY hq hqT
  dsimp only
  have hL0 : 0 < L := zero_lt_one.trans_le hL
  have hY0 : 0 < Y := (Real.exp_pos _).trans_le hY
  let Z := (Real.exp (Real.sqrt L))^(4*(roughCellSieveOrder L : ℝ)+2)
  have hZ0 : 0 < Z := by dsimp [Z]; positivity
  have hZ : Z ≤ Real.exp ((a/4)*L) := by
    have he : a/2/2 = a/4 := by ring
    simpa only [he] using hlevel
  have hmod' : L^T ≤ Real.exp ((a/4)*L) := by
    simp only [Real.rpow_one,neg_zero,Real.rpow_zero] at hmodL
    have hm := mul_le_mul_of_nonneg_left hmodL (Real.exp_pos ((a/4)*L)).le
    have he : Real.exp ((a/4)*L)*Real.exp (-(a/4)*L) = 1 := by
      rw [← Real.exp_add]
      have he' : (a/4)*L + -(a/4)*L = 0 := by ring
      rw [he',Real.exp_zero]
    simpa only [← mul_assoc,he,one_mul,mul_one] using hm
  have hprod : Z*q ≤ Real.exp ((a/2)*L) := by
    calc
      _ ≤ Real.exp ((a/4)*L)*Real.exp ((a/4)*L) :=
        mul_le_mul hZ (hqT.trans hmod') hq.le (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  have hN : Real.exp ((a/2)*L) ≤ Y/(Z*q) := by
    apply (le_div_iff₀ (mul_pos hZ0 hq)).mpr
    calc
      _ ≤ Real.exp ((a/2)*L)*Real.exp ((a/2)*L) :=
        mul_le_mul_of_nonneg_left hprod (Real.exp_pos _).le
      _ = Real.exp (a*L) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ Y := hY
  refine ⟨hthresholdL.trans hN,?_,?_,?_⟩
  · change (Real.exp L)^(a/2) ≤ Y/(Z*q)
    simpa only [← Real.exp_mul,mul_comm L] using hN
  · apply (div_le_iff₀ hY0).mpr
    calc
      Z ≤ Real.exp ((a/4)*L) := hZ
      _ ≤ Real.exp ((a/2)*L) := Real.exp_le_exp.mpr (by nlinarith)
      _ = Real.exp (-(a/2)*L)*Real.exp (a*L) := by
        rw [← Real.exp_add]; congr 1; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hY (Real.exp_pos _).le
  · rw [Real.log_mul (by norm_num) (Real.exp_ne_zero _),Real.log_exp]
    have hs : Real.sqrt L ≤ L := by
      apply (Real.sqrt_le_iff).mpr
      exact ⟨hL0.le,by nlinarith⟩
    have ht := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
end Bounty
end
section
open scoped BigOperators Classical
namespace Bounty
end Bounty
end
section
open Finset
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_natural_product_pos (A B : Finset ℕ)
    (hA : ∀ a ∈ A, 0 < a) (hB : ∀ b ∈ B, 0 < b) :
    ∀ n ∈ (A ×ˢ B).image (fun ab => ab.1*ab.2), 0 < n := by
  intro n hn
  obtain ⟨ab,hab,rfl⟩ := mem_image.mp hn
  exact Nat.mul_pos (hA _ (mem_product.mp hab).1) (hB _ (mem_product.mp hab).2)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem endpoint_triple_finite_support (A B C : Finset ℕ) (α β γ : ℕ → ℂ)
    (hA : ∀ a ∈ A, 0 < a) (hB : ∀ b ∈ B, 0 < b) (hC : ∀ c ∈ C, 0 < c)
    (hα : ∀ a, a ∉ A → α a = 0) (hβ : ∀ b, b ∉ B → β b = 0)
    (hγ : ∀ c, c ∉ C → γ c = 0) (n : ℕ)
    (hn : n ∉ (A ×ˢ ((B ×ˢ C).image (fun bc => bc.1*bc.2))).image
      (fun ar => ar.1*ar.2)) : endpointTripleConvolution α β γ n = 0 := by
  have hh := finite_divisor_convolution_support A ((B ×ˢ C).image (fun bc => bc.1*bc.2))
    α (fun r => ∑ b ∈ r.divisors, β b*γ (r/b)) hA
    (finite_natural_product_pos B C hB hC) hα
    (finite_divisor_convolution_support B C β γ hB hC hβ hγ) n hn
  simpa only [endpointTripleConvolution,mul_sum,mul_assoc] using hh
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem endpoint_triple_finite_transform (S A B C : Finset ℕ) (α β γ F : ℕ → ℂ)
    (hA : ∀ a ∈ A, 0 < a) (hB : ∀ b ∈ B, 0 < b) (hC : ∀ c ∈ C, 0 < c)
    (hα : ∀ a, a ∉ A → α a = 0) (hβ : ∀ b, b ∉ B → β b = 0)
    (hγ : ∀ c, c ∉ C → γ c = 0)
    (hS : ∀ a ∈ A, ∀ b ∈ B, ∀ c ∈ C, a*b*c ∈ S) :
    (∑ n ∈ S, endpointTripleConvolution α β γ n*F n) =
      ∑ a ∈ A, ∑ b ∈ B, ∑ c ∈ C, α a*β b*γ c*F (a*b*c) := by
  classical
  let U := (B ×ˢ C).image (fun bc => bc.1*bc.2)
  let f : ℕ → ℂ := fun r => ∑ b ∈ r.divisors, β b*γ (r/b)
  have hU : ∀ r ∈ U, 0 < r := finite_natural_product_pos B C hB hC
  have hf : ∀ r, r ∉ U → f r = 0 :=
    finite_divisor_convolution_support B C β γ hB hC hβ hγ
  have hout := finite_divisor_convolution_transform S A U α f F hA hU hα hf (by
    intro a ha r hr
    obtain ⟨bc,hbc,rfl⟩ := mem_image.mp hr
    simpa only [Nat.mul_assoc] using hS a ha bc.1 (mem_product.mp hbc).1
      bc.2 (mem_product.mp hbc).2)
  calc
    _ = ∑ a ∈ A, ∑ r ∈ U, α a*f r*F (a*r) := by
      simpa only [endpointTripleConvolution,f,mul_sum,mul_assoc] using hout
    _ = _ := by
      apply sum_congr rfl
      intro a ha
      have hi := finite_divisor_convolution_transform U B C β γ (fun r => F (a*r))
        hB hC hβ hγ (fun b hb c hc => mem_image.mpr ⟨(b,c),mem_product.mpr ⟨hb,hc⟩,rfl⟩)
      calc
        _ = α a*(∑ r ∈ U, f r*F (a*r)) := by
          rw [mul_sum]
          apply sum_congr rfl
          intro r hr
          ring
        _ = α a*(∑ b ∈ B, ∑ c ∈ C, β b*γ c*F (a*(b*c))) := congrArg (fun z => α a*z) hi
        _ = _ := by simp only [mul_sum,mul_assoc]
end Bounty
end
section
open Finset
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_polynomial_dyadic_representation (S : Finset ℕ) (w : ℕ → ℂ)
    (U : ℝ) (hU : 0 ≤ U) (K : ℕ)
    (hsupport : ∀ n ∈ S, w n ≠ 0 → U < (n : ℝ) ∧ (n : ℝ) ≤ (2 : ℝ)^K*U)
    (t : ℝ) :
    (∑ n ∈ S, w n*Complex.exp (((Real.log (n : ℝ)*t : ℝ) : ℂ)*Complex.I)) =
      ∑ j : Fin K, ∑ n ∈ Icc (⌊(2 : ℝ)^j.val*U⌋₊+1) ⌊(2 : ℝ)^(j.val+1)*U⌋₊,
        (if n ∈ S then w n else 0)*Complex.exp (((Real.log (n : ℝ)*t : ℝ) : ℂ)*Complex.I) := by
  classical
  rw [sum_finite_dyadic_closed_intervals U hU K]
  apply sum_bij_ne_zero (fun n _ _ => n)
  · intro n hn hne
    have hw : w n ≠ 0 := by intro hz; exact hne (by rw [hz,zero_mul])
    have hh := hsupport n hn hw
    exact mem_Ioc.mpr ⟨(Nat.floor_lt hU).mpr hh.1,Nat.le_floor hh.2⟩
  · intro n hn hne m hm hme he
    exact he
  · intro n hn hne
    have hs : n ∈ S := by
      by_contra hh
      exact hne (by rw [if_neg hh,zero_mul])
    refine ⟨n,hs,?_,rfl⟩
    simpa only [if_pos hs] using hne
  · intro n hn hne
    rw [if_pos hn]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem harmonic_mellin_coefficient_phase (c : ℂ) (t : ℝ) (n : ℕ) :
    c*harmonicMellinWeight t n =
      (c/(n : ℂ))*Complex.exp (((Real.log (n : ℝ)*t : ℝ) : ℂ)*Complex.I) := by
  unfold harmonicMellinWeight
  have he : Complex.I*((t*Real.log (n : ℝ) : ℝ) : ℂ) =
      ((Real.log (n : ℝ)*t : ℝ) : ℂ)*Complex.I := by push_cast; ring
  rw [he]
  push_cast
  ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_mellin_dyadic_representation (S : Finset ℕ) (w : ℕ → ℂ)
    (U : ℝ) (hU : 0 ≤ U) (K : ℕ)
    (hsupport : ∀ n ∈ S, w n ≠ 0 → U < (n : ℝ) ∧ (n : ℝ) ≤ (2 : ℝ)^K*U)
    (t : ℝ) :
    (∑ n ∈ S, w n*harmonicMellinWeight t n) =
      ∑ j : Fin K, ∑ n ∈ Icc (⌊(2 : ℝ)^j.val*U⌋₊+1) ⌊(2 : ℝ)^(j.val+1)*U⌋₊,
        (if n ∈ S then w n/(n : ℂ) else 0)*
          Complex.exp (((Real.log (n : ℝ)*t : ℝ) : ℂ)*Complex.I) := by
  simp_rw [harmonic_mellin_coefficient_phase]
  apply finite_polynomial_dyadic_representation S (fun n => w n/(n : ℂ)) U hU K
  intro n hn hne
  apply hsupport n hn
  intro hz
  exact hne (by rw [hz,zero_div])
end Bounty
end
section
open Filter
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem product_level_characters_int_apply {q r : ℕ}
    (χ : DirichletCharacter ℂ q) (ψ : DirichletCharacter ℂ r) (a : ℤ) :
    (χ.changeLevel (Nat.dvd_mul_right q r)*ψ.changeLevel (Nat.dvd_mul_left r q))
        (a : ZMod (q*r)) = χ (a : ZMod q)*ψ (a : ZMod r) := by
  rw [MulChar.mul_apply]
  by_cases ha : IsCoprime a ((q*r : ℕ) : ℤ)
  · rw [DirichletCharacter.changeLevel_eq_cast_of_dvd' χ _ ha,
      DirichletCharacter.changeLevel_eq_cast_of_dvd' ψ _ ha]
  · rw [(χ.changeLevel (Nat.dvd_mul_right q r)).apply_eq_zero_iff a |>.mpr ha, zero_mul]
    have hh : ¬ (IsCoprime a (q : ℤ) ∧ IsCoprime a (r : ℤ)) := by
      simpa only [Nat.cast_mul, IsCoprime.mul_right_iff] using ha
    rcases not_and_or.mp hh with hqa | hra
    · rw [(χ.apply_eq_zero_iff a).mpr hqa, zero_mul]
    · rw [(ψ.apply_eq_zero_iff a).mpr hra, mul_zero]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem product_level_characters_nat_apply {q r : ℕ}
    (χ : DirichletCharacter ℂ q) (ψ : DirichletCharacter ℂ r) (n : ℕ) :
    (χ.changeLevel (Nat.dvd_mul_right q r)*ψ.changeLevel (Nat.dvd_mul_left r q))
        (n : ZMod (q*r)) = χ (n : ZMod q)*ψ (n : ZMod r) := by
  simpa only [Int.cast_natCast] using product_level_characters_int_apply χ ψ (n : ℤ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem product_modulus_power_bound {L A B : ℝ} (hL : 0 < L) {q r : ℕ}
    (hq : (q : ℝ) ≤ L^A) (hr : (r : ℝ) ≤ L^B) :
    ((q*r : ℕ) : ℝ) ≤ L^(A+B) := by
  rw [Nat.cast_mul, Real.rpow_add hL]
  exact mul_le_mul hq hr (Nat.cast_nonneg _) (Real.rpow_nonneg hL.le A)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem harmonic_mellin_weight_cpow_shift (u σ : ℝ) {x : ℝ} (hx : 0 < x) :
    harmonicMellinWeight u x*(x : ℂ)^((σ : ℂ)*Complex.I) = harmonicMellinWeight (u+σ) x := by
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hx.ne'),
    ← Complex.ofReal_log hx.le]
  unfold harmonicMellinWeight
  rw [div_mul_eq_mul_div, ← Complex.exp_add]
  congr 2
  push_cast
  ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_add_frequency_power_bound (A B : ℝ) :
    ∀ᶠ L : ℝ in atTop, ∀ σ τ : ℝ, |σ| ≤ L^A → |τ| ≤ L^B →
      |σ+τ| ≤ L^(max A B+1) := by
  filter_upwards [eventually_ge_atTop (2 : ℝ)] with L hL
  have hL1 : 1 ≤ L := by linarith
  have hLpos : 0 < L := by linarith
  intro σ τ hσ hτ
  have ha := Real.rpow_le_rpow_of_exponent_le hL1 (le_max_left A B)
  have hb := Real.rpow_le_rpow_of_exponent_le hL1 (le_max_right A B)
  calc
    |σ+τ| ≤ |σ|+|τ| := abs_add_le _ _
    _ ≤ 2*L^(max A B) := by linarith
    _ ≤ L*L^(max A B) := mul_le_mul_of_nonneg_right hL (Real.rpow_nonneg hLpos.le _)
    _ = _ := by rw [Real.rpow_add hLpos, Real.rpow_one]; ring
end Bounty
end
section
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem five_dyad_scale_bounds {V : ℝ} (hV : 0 ≤ V) (j : Fin 5) :
    V/2 ≤ (2 : ℝ)^j.val*(V/2) ∧ (2 : ℝ)^j.val*(V/2) ≤ 8*V := by
  constructor
  · exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num))
  · have hp : (2 : ℝ)^j.val ≤ 2^(4 : ℕ) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    calc
      _ ≤ (2 : ℝ)^(4 : ℕ)*(V/2) := mul_le_mul_of_nonneg_right hp (by positivity)
      _ = _ := by norm_num; ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem five_dyad_full_geometry {V c L : ℝ} (hV : 1 ≤ V/2)
    (hlog : Real.log (8*V) ≤ c*L) (j : Fin 5) :
    V/2 ≤ (2 : ℝ)^j.val*(V/2) ∧ 1 ≤ (2 : ℝ)^j.val*(V/2) ∧
      Real.log ((2 : ℝ)^j.val*(V/2)) ≤ c*L ∧
      (2 : ℝ)^j.val*(V/2) ≤ (⌊(2 : ℝ)^j.val*(V/2)⌋₊+1 : ℕ) ∧
      (⌊(2 : ℝ)^(j.val+1)*(V/2)⌋₊ : ℝ) ≤ 2*((2 : ℝ)^j.val*(V/2)) := by
  have hV0 : 0 ≤ V := by linarith
  obtain ⟨hlo,hhi⟩ := five_dyad_scale_bounds hV0 j
  have hpos : 0 < (2 : ℝ)^j.val*(V/2) := zero_lt_one.trans_le (hV.trans hlo)
  exact ⟨hlo,hV.trans hlo,(Real.log_le_log hpos hhi).trans hlog,
    finite_dyadic_interval_geometry (by positivity : 0 ≤ V/2) j.val⟩
end Bounty
end
section
open Filter
namespace Bounty
end Bounty
end
section
open Finset Filter
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_candidate_rough_scale_parameters {c eta : ℝ} (hc : 0 < c) (heta : 0 < eta) :
    ∃ J : ℕ, ∀ j : ℕ, J < j → ∃ aLong : ℝ, 0 < aLong ∧
      aLong < c/2^j ∧ (6/5 : ℝ)*(c/2^j) ≤ eta := by
  obtain ⟨J,hJ⟩ := exists_nat_gt ((6/5 : ℝ)*c/eta)
  refine ⟨J,?_⟩
  intro j hj
  have hJj : (J : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj.le
  have hjpow : (j : ℝ) ≤ (2 : ℝ)^j := by exact_mod_cast j.lt_two_pow_self.le
  have hscale := (div_le_iff₀ heta).mp (hJ.le.trans (hJj.trans hjpow))
  have hcj : 0 < c/(2 : ℝ)^j := by positivity
  refine ⟨(c/2^j)/2,by positivity,by linarith,?_⟩
  rw [← mul_div_assoc]
  apply (div_le_iff₀ (by positivity : (0 : ℝ) < 2^j)).mpr
  nlinarith only [hscale]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_candidate_long_rough_dyadic_window {c eta : ℝ}
    (hc : 0 < c) (heta : 0 < eta) :
    ∃ J : ℕ, ∀ j : ℕ, J < j → ∃ aLong : ℝ, 0 < aLong ∧
      ∀ᶠ L : ℝ in atTop, ∀ U : ℝ, 0 < U →
      ((candidateRoughBand c L j).filter (fun n : ℕ => U < (n : ℝ) ∧ (n : ℝ) ≤ 2*U)).Nonempty →
      Real.exp (aLong*L) ≤ U ∧ U ≤ Real.exp (eta*L) ∧
      U ≤ max (Real.exp (c*L/2^j)) U ∧
      max (Real.exp (c*L/2^j)) U ≤ min (Real.exp ((6/5 : ℝ)*c*L/2^j)) (2*U) ∧
      min (Real.exp ((6/5 : ℝ)*c*L/2^j)) (2*U) ≤ 2*U ∧
      (candidateRoughBand c L j).filter (fun n : ℕ => U < (n : ℝ) ∧ (n : ℝ) ≤ 2*U) =
        roughBand (max (Real.exp (c*L/2^j)) U)
          (min (Real.exp ((6/5 : ℝ)*c*L/2^j)) (2*U)) (Real.exp (Real.sqrt L)) := by
  obtain ⟨J,hJ⟩ := exists_candidate_rough_scale_parameters hc heta
  refine ⟨J,?_⟩
  intro j hj
  obtain ⟨aLong,ha,hlo,hhi⟩ := hJ j hj
  refine ⟨aLong,ha,?_⟩
  filter_upwards [eventually_candidate_rough_dyadic_scales hc j j hlo hhi] with L hL
  exact hL j le_rfl le_rfl
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_marked_vertex_as_indicator {T : Type*} [Fintype T]
    (marked : Finset T) (hit : T → Prop) (q : ℝ) :
    finiteMarkedVertex marked hit q =
      if ∀ p ∈ marked, hit p then q ^ ((univ.filter hit).card - marked.card) else 0 := by
  rw [finite_marked_vertex_factor, finite_divisibility_indicator_product]
  by_cases h : ∀ p ∈ marked, hit p
  · simp only [if_pos h, one_mul]
    have he : ((univ \ marked).filter hit) = (univ.filter hit) \ marked := by
      ext p
      simp only [mem_filter, mem_sdiff, mem_univ, true_and]
      tauto
    have hsub : marked ⊆ univ.filter hit := fun p hp => mem_filter.mpr ⟨mem_univ _,h p hp⟩
    rw [he, card_sdiff_of_subset hsub]
  · simp only [if_neg h, zero_mul]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_marked_embedding_indicator {I T : Type*} [Fintype I] [Fintype T] [DecidableEq T]
    (e : I ↪ T) (hit : T → Prop) (q : ℝ) :
    finiteMarkedVertex (univ.image e) hit q =
      if ∀ i, hit (e i) then q ^ ((univ.filter hit).card - Fintype.card I) else 0 := by
  rw [finite_marked_vertex_as_indicator, card_image_of_injective _ e.injective, card_univ]
  simp only [forall_mem_image, mem_univ, forall_const]
end Bounty
end
section
open Finset
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def originalDyadicBase (k : ℕ) : ℝ := (2 : ℝ)^k-1/2
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem originalDyadicBase_pos (k : ℕ) : 0 < originalDyadicBase k := by
  have h : (1 : ℝ) ≤ 2^k := one_le_pow₀ (by norm_num)
  unfold originalDyadicBase
  linarith
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem dyadicNatBucket_eq_Ioc_filter (S : Finset ℕ) (hS : ∀ n ∈ S, 0 < n) (k : ℕ) :
    dyadicNatBucket S k = S.filter (fun n => n ∈ Ioc ((2 : ℕ)^k-1) ((2 : ℕ)^(k+1)-1)) := by
  rw [dyadicNatBucket_eq_filter_interval S hS]
  ext n
  simp only [mem_filter,mem_Ioc]
  have hpow : 1 ≤ (2 : ℕ)^k := Nat.one_le_pow k 2 (by norm_num)
  have hpow' : 1 ≤ (2 : ℕ)^(k+1) := Nat.one_le_pow (k+1) 2 (by norm_num)
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨hlo,hhi⟩
    exact ⟨(Nat.sub_lt (by positivity : 0 < (2 : ℕ)^k) (by norm_num : 0 < 1)).trans_le hlo,
      Nat.le_sub_one_of_lt hhi⟩
  · rintro ⟨hlo,hhi⟩
    constructor
    · have h := Nat.succ_le_of_lt hlo
      simpa only [Nat.succ_eq_add_one,Nat.sub_add_cancel hpow] using h
    · exact hhi.trans_lt (Nat.sub_lt (by positivity : 0 < (2 : ℕ)^(k+1)) (by norm_num : 0 < 1))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem dyadicNatBucket_eq_real_interval (S : Finset ℕ) (hS : ∀ n ∈ S, 0 < n) (k : ℕ) :
    dyadicNatBucket S k = S.filter (fun n : ℕ => originalDyadicBase k < (n : ℝ) ∧
      (n : ℝ) ≤ 2*originalDyadicBase k) := by
  rw [dyadicNatBucket_eq_filter_interval S hS]
  ext n
  simp only [mem_filter]
  apply and_congr_right
  intro _
  have hpow : 1 ≤ (2 : ℕ)^k := Nat.one_le_pow k 2 (by norm_num)
  have hpow' : 1 ≤ (2 : ℕ)^(k+1) := Nat.one_le_pow (k+1) 2 (by norm_num)
  have he : (2 : ℝ)^(k+1) = 2*(2 : ℝ)^k := by rw [pow_succ]; ring
  unfold originalDyadicBase
  constructor
  · rintro ⟨hlo,hhi⟩
    have hlo' : (2 : ℝ)^k ≤ (n : ℝ) := by exact_mod_cast hlo
    have hhiNat : n+1 ≤ (2 : ℕ)^(k+1) := hhi
    have hhi' : (n : ℝ)+1 ≤ (2 : ℝ)^(k+1) := by exact_mod_cast hhiNat
    constructor <;> linarith
  · rintro ⟨hlo,hhi⟩
    constructor
    · by_contra hnot
      have hn : n+1 ≤ (2 : ℕ)^k := by omega
      have hn' : (n : ℝ)+1 ≤ (2 : ℝ)^k := by exact_mod_cast hn
      linarith
    · have hn' : (n : ℝ) < (2 : ℝ)^(k+1) := by linarith
      exact_mod_cast hn'
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem dyadicNatBucket_Icc_eq_Ioc (N k : ℕ) :
    dyadicNatBucket (Icc 1 N) k = Ioc ((2 : ℕ)^k-1) (min N ((2 : ℕ)^(k+1)-1)) := by
  rw [dyadicNatBucket_eq_Ioc_filter (Icc 1 N) (fun n hn => (mem_Icc.mp hn).1)]
  ext n
  simp only [mem_filter,mem_Icc,mem_Ioc,le_min_iff]
  have hpow : 1 ≤ (2 : ℕ)^k := Nat.one_le_pow k 2 (by norm_num)
  omega
end Bounty
end
section
open Finset
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_harmonic_pairing_cauchy (S : Finset ℤ) (θ f g : ℤ → ℂ)
    {Y K : ℝ} (hY : 0 < Y) (hK : 0 ≤ K)
    (hYlow : ∀ n ∈ S, Y ≤ (n : ℝ)) (hθ : ∀ n ∈ S, ‖θ n‖ ≤ K) :
    ‖∑ n ∈ S, (θ n / (n : ℂ)) * (starRingEnd ℂ) (f n) * g n‖ ≤
      (K/Y) * Real.sqrt (∑ n ∈ S, ‖f n‖^2) * Real.sqrt (∑ n ∈ S, ‖g n‖^2) := by
  have hw (n : ℤ) (hn : n ∈ S) : ‖θ n / (n : ℂ)‖ ≤ K/Y := by
    have hn0 : (0 : ℝ) < n := hY.trans_le (hYlow n hn)
    have hnC : ‖(n : ℂ)‖ = (n : ℝ) := by
      rw [← Complex.ofReal_intCast, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hn0]
    rw [norm_div, hnC]
    exact div_le_div₀ hK (hθ n hn) hY (hYlow n hn)
  have h := finite_weighted_pair_error S (fun _ => 1) (fun _ => 1) (fun _ => 1)
    f g (fun n => θ n / (n : ℂ)) (fun _ _ => by norm_num) (div_nonneg hK hY.le)
    (fun n hn => by simpa only [one_mul] using hw n hn)
  simpa only [Complex.ofReal_one, one_mul, mul_one, mul_comm, mul_left_comm, mul_assoc] using h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_harmonic_endpoint_replacement (S : Finset ℤ) (θ f g f' g' : ℤ → ℂ)
    {Y K : ℝ} (hY : 0 < Y) (hK : 0 ≤ K)
    (hYlow : ∀ n ∈ S, Y ≤ (n : ℝ)) (hθ : ∀ n ∈ S, ‖θ n‖ ≤ K) :
    ‖(∑ n ∈ S, (θ n / (n : ℂ)) * (starRingEnd ℂ) (f n) * g n) -
      (∑ n ∈ S, (θ n / (n : ℂ)) * (starRingEnd ℂ) (f' n) * g' n)‖ ≤
      (K/Y) *
        (Real.sqrt (∑ n ∈ S, ‖f n-f' n‖^2) * Real.sqrt (∑ n ∈ S, ‖g n‖^2) +
        Real.sqrt (∑ n ∈ S, ‖f' n‖^2) * Real.sqrt (∑ n ∈ S, ‖g n-g' n‖^2)) := by
  have heq :
      (∑ n ∈ S, (θ n / (n : ℂ)) * (starRingEnd ℂ) (f n) * g n) -
      (∑ n ∈ S, (θ n / (n : ℂ)) * (starRingEnd ℂ) (f' n) * g' n) =
      (∑ n ∈ S, (θ n / (n : ℂ)) * (starRingEnd ℂ) (f n-f' n) * g n) +
      (∑ n ∈ S, (θ n / (n : ℂ)) * (starRingEnd ℂ) (f' n) * (g n-g' n)) := by
    rw [← sum_sub_distrib, ← sum_add_distrib]
    apply sum_congr rfl
    intro n _
    rw [map_sub]
    ring
  rw [heq]
  apply (norm_add_le _ _).trans
  have h1 := finite_harmonic_pairing_cauchy S θ (fun n => f n-f' n) g hY hK hYlow hθ
  have h2 := finite_harmonic_pairing_cauchy S θ f' (fun n => g n-g' n) hY hK hYlow hθ
  exact (add_le_add h1 h2).trans_eq (by ring)
end Bounty
end
section
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem deterministic_ledger_phase_cast
    {K L X : Type*} (E : K → X → Type*) (target : ∀ k x, E k x → X)
    (update : ∀ k, L → (x : X) → E k x → L)
    (phase : ∀ k, L → (x : X) → E k x → ℂ)
    (ks : List K) (l : L) {x y : X} (h : x = y) (p : FiniteEventPath E target ks x) :
    deterministicLedgerPhase E target update phase ks l y
      (cast (congrArg (FiniteEventPath E target ks) h) p) =
      deterministicLedgerPhase E target update phase ks l x p := by
  cases h
  rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem deterministic_ledger_phase_equiv
    {K L X Y : Type*} (E : K → X → Type*) (F : K → Y → Type*)
    (t : ∀ k x, E k x → X) (u : ∀ k y, F k y → Y)
    (e : X → Y) (δ : ∀ k x, E k x ≃ F k (e x))
    (ht : ∀ k x a, e (t k x a) = u k (e x) (δ k x a))
    (v : ∀ k, L → (x : X) → E k x → L)
    (w : ∀ k, L → (y : Y) → F k y → L)
    (hv : ∀ k l x a, w k l (e x) (δ k x a) = v k l x a)
    (phase : ∀ k, L → (x : X) → E k x → ℂ)
    (phase' : ∀ k, L → (y : Y) → F k y → ℂ)
    (hp : ∀ k l x a, phase' k l (e x) (δ k x a) = phase k l x a)
    (ks : List K) (l : L) (x : X) (p : FiniteEventPath E t ks x) :
    deterministicLedgerPhase F u w phase' ks l (e x)
        (finiteEventPathEquiv E F t u e δ ht ks x p) =
      deterministicLedgerPhase E t v phase ks l x p := by
  induction ks generalizing l x with
  | nil => rfl
  | cons k ks ih =>
    rcases p with ⟨a, p⟩
    change phase' k l (e x) (δ k x a) *
      deterministicLedgerPhase F u w phase' ks (w k l (e x) (δ k x a)) _
        (cast (congrArg (FiniteEventPath F u ks) (ht k x a))
          (finiteEventPathEquiv E F t u e δ ht ks (t k x a) p)) = _
    rw [hp, hv, deterministic_ledger_phase_cast F u w phase' ks _ (ht k x a), ih]
    rfl
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def primeProductCellCharacter {I : Type*} [Fintype I]
    (P : I → Finset ℕ) (h : ℝ) (d : ℤ) {Q : ℕ} (χ : BoundedPrimitiveCharacter Q)
    (x : ∀ i, P i) : ℂ :=
  if upperLogCell h (Real.log (∏ i, (x i).val : ℕ)) = d then
    boundedPrimitiveValue χ ((∏ i, (x i).val : ℕ) : ZMod (boundedPrimitiveModulus χ))
  else 0
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem prime_product_cell_character_norm {I : Type*} [Fintype I]
    (P : I → Finset ℕ) (h : ℝ) (d : ℤ) {Q : ℕ} (χ : BoundedPrimitiveCharacter Q)
    (x : ∀ i, P i) : ‖primeProductCellCharacter P h d χ x‖ ≤ 1 := by
  unfold primeProductCellCharacter
  split_ifs
  · exact (boundedPrimitiveValue χ).norm_le_one _
  · simp only [norm_zero, zero_le_one]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem prime_ideal_kernel_cell_expansion {I : Type*} [Fintype I] [DecidableEq I]
    (P : I → Finset ℕ) (V : I → ℝ) (Q : ℕ) (h : ℝ) (kept : Finset ℤ)
    (x y : ∀ i, P i) :
    primeProductIdealKernel P V Q h kept x y =
      ∑ d ∈ kept, ∑ χ : BoundedPrimitiveCharacter Q,
        ((1 / finiteCellMass (finiteProductWeight (physicalLabelLaw (P := P) V))
          (fun z => upperLogCell h (Real.log (∏ i, (z i).val : ℕ))) d : ℝ) : ℂ) *
        (starRingEnd ℂ) (primeProductCellCharacter P h d χ x) *
        primeProductCellCharacter P h d χ y := by
  unfold primeProductIdealKernel
  rw [finite_cell_kernel_expansion]
  apply sum_congr rfl
  intro d _
  apply sum_congr rfl
  intro χ _
  unfold primeProductCellCharacter
  split_ifs <;> simp_all
end Bounty
end
section
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem deterministic_ledger_phase_forget
    {K H L X : Type*} (E : K → X → Type*) (target : ∀ k x, E k x → X)
    (history : ∀ k, H → (x : X) → E k x → H)
    (update : ∀ k, L → (x : X) → E k x → L)
    (phase : ∀ k, L → (x : X) → E k x → ℂ)
    (ks : List K) (h : H) (l : L) (x : X)
    (p : FiniteEventPath (fun k (s : H × X) => E k s.2)
      (finiteLedgerEventTarget E target history) ks (h, x)) :
    deterministicLedgerPhase (fun k (s : H × X) => E k s.2)
        (finiteLedgerEventTarget E target history)
        (fun k l s e => update k l s.2 e) (fun k l s e => phase k l s.2 e) ks l (h, x) p =
      deterministicLedgerPhase E target update phase ks l x
        (finiteLedgerEventPathEquiv E target history ks h x p) := by
  induction ks generalizing h l x with
  | nil => rfl
  | cons k ks ih =>
    rcases p with ⟨e, p⟩
    exact congrArg (phase k l x e * ·)
      (ih (history k h x e) (update k l x e) (target k x e) p)
end Bounty
end
section
open Finset MeasureTheory
open scoped ComplexConjugate
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_averaged_shift_fourier {I : Type*} (A : Finset I)
    (c : I → ℂ) (δ : I → ℤ) (S T : Finset ℤ) (f g : ℤ → ℂ) :
    (∑ a ∈ A, c a * ∑ n ∈ S, if n+δ a ∈ T then conj (f n)*g (n+δ a) else 0) =
      ∫ x in (0 : ℝ)..1, conj (finiteFourierSum S f x) * finiteFourierSum T g x *
        (∑ a ∈ A, c a * fourier (-δ a) (x : AddCircle (1 : ℝ))) := by
  have hcont (a : I) : Continuous (fun x : ℝ =>
      conj (finiteFourierSum S f x) * finiteFourierSum T g x *
        fourier (-δ a) (x : AddCircle (1 : ℝ))) :=
    ((continuous_finiteFourierSum S f).star.mul (continuous_finiteFourierSum T g)).mul
      (continuous_fourier_real (-δ a))
  simp_rw [← finite_fourier_shift_correlation S T f g]
  simp_rw [← intervalIntegral.integral_const_mul]
  have hint (a : I) : IntervalIntegrable (fun x : ℝ => c a *
      (conj (finiteFourierSum S f x) * finiteFourierSum T g x *
        fourier (-δ a) (x : AddCircle (1 : ℝ)))) volume 0 1 :=
    (continuous_const.mul (hcont a)).intervalIntegrable _ _
  rw [← intervalIntegral.integral_finsetSum (fun a _ => hint a)]
  apply intervalIntegral.integral_congr
  intro x _
  dsimp only
  rw [mul_sum]
  apply sum_congr rfl
  intro a _
  ring
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem fourier_product_phase (k : ℤ) (m n : ℕ) (x : ℝ) :
    fourier (-(k * (m*n : ℕ))) (x : AddCircle (1 : ℝ)) =
      (Complex.exp (Complex.I * (2 * Real.pi * (((-k : ℝ)*x)*n) : ℝ))) ^ m := by
  rw [fourier_coe_apply, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem supported_product_fourier_dyadic_bound
    {X Y : Type*} [Fintype X] [Fintype Y]
    (π : X → ℕ) (τ : Y → ℕ) (U V : ℕ) (hU : 0 < U) (hV : 0 < V)
    (μ : X → ℝ) (ν : Y → ℝ) (hμ : ∀ x, 0 ≤ μ x) (hν : ∀ y, 0 ≤ ν y)
    (f : X → ℂ) (g : Y → ℂ)
    (hπrange : ∀ x, f x ≠ 0 → U ≤ π x ∧ π x < 2 * U)
    (hτrange : ∀ y, g y ≠ 0 → V ≤ τ y ∧ τ y < 2 * V)
    {C D : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hμatom : ∀ m : ℕ,
      (∑ x ∈ univ.filter (fun x => π x = m), μ x) ≤ C / (m : ℝ))
    (hνatom : ∀ m : ℕ,
      (∑ y ∈ univ.filter (fun y => τ y = m), ν y) ≤ D / (m : ℝ))
    (k : ℤ) (θ : ℝ) {u : ℤ} {r : ℕ} (hr : 0 < r) (hcop : (r : ℤ).gcd u = 1)
    {β : ℝ} (hβ : |β| ≤ 1 / (r : ℝ) ^ 2) (hθ : (-k : ℝ)*θ = u/r+β) :
    ‖∑ x, ∑ y, ((μ x : ℂ)*f x)*((ν y : ℂ)*g y)*
      fourier (-(k * (π x * τ y : ℕ))) (θ : AddCircle (1 : ℝ))‖ ^ 2 ≤
      6*C*D*(1+Real.log r)*
        (1/(r : ℝ)+1/(U : ℝ)+1/(V : ℝ)+(r : ℝ)/((U : ℝ)*V))*
        (∑ x, μ x*‖f x‖^2)*∑ y, ν y*‖g y‖^2 := by
  simp_rw [fourier_product_phase, hθ]
  exact supported_weighted_product_dyadic_clean_bound π τ U V hU hV μ ν hμ hν f g
    hπrange hτrange hC hD hμatom hνatom hr hcop hβ
end Bounty
end
section
open MeasureTheory
open scoped ComplexConjugate
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem multiplier_square_energy_bound {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (f m : X → ℂ) (B : Set X) (hB : MeasurableSet B)
    {ε : ℝ} (hε : 0 ≤ ε) (hm : ∀ x, ‖m x‖ ≤ 1)
    (hminor : ∀ x, x ∉ B → ‖m x‖ ≤ ε)
    (hf : Integrable (fun x => ‖f x‖^2) μ)
    (hfm : Integrable (fun x => ‖f x‖^2 * ‖m x‖^2) μ) :
    (∫ x, ‖f x‖^2 * ‖m x‖^2 ∂μ) ≤
      ε^2*(∫ x, ‖f x‖^2 ∂μ) + ∫ x in B, ‖f x‖^2 ∂μ := by
  classical
  have hb : Integrable (B.indicator (fun x => ‖f x‖^2)) μ := hf.indicator hB
  calc
    _ ≤ ∫ x, ε^2*‖f x‖^2 + B.indicator (fun x => ‖f x‖^2) x ∂μ := by
      apply integral_mono hfm ((hf.const_mul _).add hb)
      intro x
      dsimp only [Pi.add_apply]
      by_cases hx : x ∈ B
      · rw [Set.indicator_of_mem hx]
        have hn : ‖m x‖^2 ≤ 1 := by nlinarith [norm_nonneg (m x), hm x]
        have hp := mul_le_mul_of_nonneg_left hn (sq_nonneg ‖f x‖)
        nlinarith [sq_nonneg ε, sq_nonneg ‖f x‖]
      · rw [Set.indicator_of_notMem hx, add_zero]
        have hn : ‖m x‖^2 ≤ ε^2 := by nlinarith [norm_nonneg (m x), hminor x hx]
        simpa only [mul_comm] using mul_le_mul_of_nonneg_left hn (sq_nonneg ‖f x‖)
    _ = _ := by rw [integral_add (hf.const_mul _) hb, integral_const_mul, integral_indicator hB]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem multiplier_pairing_major_energy {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (f g m : X → ℂ) (B : Set X) (hB : MeasurableSet B)
    {ε : ℝ} (hε : 0 ≤ ε) (hm : ∀ x, ‖m x‖ ≤ 1)
    (hminor : ∀ x, x ∉ B → ‖m x‖ ≤ ε)
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ)
    (hfm : MemLp (fun x => conj (m x)*f x) 2 μ) :
    ‖∫ x, conj (f x)*g x*m x ∂μ‖ ≤
      Real.sqrt (ε^2*(∫ x, ‖f x‖^2 ∂μ) + ∫ x in B, ‖f x‖^2 ∂μ) *
        Real.sqrt (∫ x, ‖g x‖^2 ∂μ) := by
  have hfe := (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf
  have hfme := (memLp_two_iff_integrable_sq_norm hfm.aestronglyMeasurable).mp hfm
  have hnorm (x : X) : ‖conj (m x)*f x‖^2 = ‖f x‖^2*‖m x‖^2 := by
    simp only [norm_mul, RCLike.norm_conj, mul_pow]
    ring
  simp_rw [hnorm] at hfme
  have he := multiplier_square_energy_bound μ f m B hB hε hm hminor hfe hfme
  have hp := integral_pairing_energy μ (fun x => conj (m x)*f x) g hfm hg
  have heq (x : X) : conj (conj (m x)*f x)*g x = conj (f x)*g x*m x := by
    simp only [map_mul, starRingEnd_apply, star_star]
    ring
  simp_rw [heq, hnorm] at hp
  exact hp.trans (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt he) (Real.sqrt_nonneg _))
end Bounty
end
section
open Filter Real
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_harmonic_common_energy_polynomial :
    ∀ᶠ L : ℝ in atTop, ∀ Y : ℝ, 1 ≤ Y → log Y ≤ 6*L →
      let N := ⌈4*exp 2*Y⌉₊
      2*((N : ℝ)/(Y/8))*(1+log (N : ℝ))^15 ≤ L^(31 : ℝ) := by
  filter_upwards [eventually_ge_atTop
    (max (1 : ℝ) (max (log 5+3) (80*exp 2*7^15)))] with L hthreshold
  intro Y hY hlogY
  dsimp only
  have hL : 1 ≤ L := (le_max_left _ _).trans hthreshold
  have hL0 : 0 < L := zero_lt_one.trans_le hL
  have hlogL : log 5+3 ≤ L :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans hthreshold
  have hcost : 80*exp 2*7^15 ≤ L :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans hthreshold
  obtain ⟨_,hratio,hlog⟩ := harmonic_common_window_ceiling_bounds hY
  have hE : 1 ≤ exp (2 : ℝ) := one_le_exp (by norm_num)
  have hEY : 1 ≤ exp 2*Y := by
    simpa only [one_mul] using
      mul_le_mul hE hY (by norm_num : (0 : ℝ) ≤ 1) (exp_pos _).le
  have hN : 1 ≤ (⌈4*exp 2*Y⌉₊ : ℝ) :=
    (show (1 : ℝ) ≤ 4*exp 2*Y by nlinarith).trans (Nat.le_ceil _)
  have hnonneg : 0 ≤ 1+log (⌈4*exp 2*Y⌉₊ : ℝ) :=
    (add_nonneg) zero_le_one (log_nonneg hN)
  have hsum : 1+log (⌈4*exp 2*Y⌉₊ : ℝ) ≤ 7*L := by linarith
  calc
    _ ≤ (80*exp 2)*(1+log (⌈4*exp 2*Y⌉₊ : ℝ))^15 :=
      mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hnonneg _)
    _ ≤ (80*exp 2)*(7*L)^15 := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hnonneg hsum 15) (by positivity)
    _ = (80*exp 2*7^15)*L^15 := by rw [mul_pow]; ring
    _ ≤ L*L^15 := mul_le_mul_of_nonneg_right hcost (pow_nonneg hL0.le _)
    _ = L^(16 : ℝ) := by norm_num [rpow_ofNat]; ring
    _ ≤ L^(31 : ℝ) := rpow_le_rpow_of_exponent_le hL (by norm_num)
end Bounty
end
section
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem deterministic_ledger_phase_schedule_cast
    {K L X : Type*} (E : K → X → Type*) (target : ∀ k x, E k x → X)
    (update : ∀ k, L → (x : X) → E k x → L)
    (phase : ∀ k, L → (x : X) → E k x → ℂ)
    {ks ks' : List K} (h : ks = ks') (l : L) (x : X)
    (p : FiniteEventPath E target ks x) :
    deterministicLedgerPhase E target update phase ks' l x
      (cast (congrArg (fun steps => FiniteEventPath E target steps x) h) p) =
      deterministicLedgerPhase E target update phase ks l x p := by
  cases h
  rfl
end Bounty
end
section
open Finset
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem sum_four_dyadicNatBuckets {E : Type*} [AddCommMonoid E]
    (D A B C : Finset ℕ) (F : ℕ → ℕ → ℕ → ℕ → E) :
    (∑ i ∈ dyadicNatIndices D, ∑ j ∈ dyadicNatIndices A,
      ∑ k ∈ dyadicNatIndices B, ∑ l ∈ dyadicNatIndices C,
      ∑ d ∈ dyadicNatBucket D i, ∑ a ∈ dyadicNatBucket A j,
      ∑ b ∈ dyadicNatBucket B k, ∑ c ∈ dyadicNatBucket C l, F d a b c) =
      ∑ d ∈ D, ∑ a ∈ A, ∑ b ∈ B, ∑ c ∈ C, F d a b c := by
  rw [← sum_dyadicNatBuckets_bilinear D A (fun d a => ∑ b ∈ B, ∑ c ∈ C, F d a b c)]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  simp_rw [sum_comm (s := dyadicNatIndices C) (t := dyadicNatBucket D i),
    sum_comm (s := dyadicNatIndices C) (t := dyadicNatBucket A j)]
  rw [sum_comm]
  apply sum_congr rfl
  intro d _
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  exact sum_dyadicNatBuckets_bilinear B C (F d a)
end Bounty
end
section
open MeasureTheory
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def productMajorArcSet (k : ℤ) (L q U V : ℝ) : Set ℝ :=
  {θ | ∃ (u : ℤ) (r : ℕ), 0 < r ∧ r ≤ ⌊L^q⌋₊ ∧
    |(-k : ℝ)*θ-(u : ℝ)/r| * (U*V) ≤ L^q}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem product_major_arc_set_measurable (k : ℤ) (L q U V : ℝ) :
    MeasurableSet (productMajorArcSet k L q U V) := by
  have hsingle (u : ℤ) (r : ℕ) : MeasurableSet
      {θ : ℝ | 0 < r ∧ r ≤ ⌊L^q⌋₊ ∧ |(-k : ℝ)*θ-(u : ℝ)/r| * (U*V) ≤ L^q} := by
    by_cases hr : 0 < r
    · by_cases hb : r ≤ ⌊L^q⌋₊
      · simp only [hr, hb, true_and]
        exact measurableSet_le (by fun_prop) measurable_const
      · simp only [hb, and_false, false_and, Set.ofPred_false, MeasurableSet.empty]
    · simp only [hr, false_and, Set.ofPred_false, MeasurableSet.empty]
  simpa only [productMajorArcSet, Set.ofPred_exists] using
    MeasurableSet.iUnion (fun u => MeasurableSet.iUnion (fun r => hsingle u r))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem product_minor_arc_norm_bound
    {L C D U V κ t q B : ℝ} (hL : 512 ≤ L)
    (hC : 0 ≤ C) (hD : 0 ≤ D) (ht : 0 ≤ t) (hq : 0 ≤ q)
    (hparam : 2*κ+t+2*B+3 ≤ q) (hCb : C ≤ L^κ) (hDb : D ≤ L^κ)
    (hU : L^q ≤ U) (hV : L^q ≤ V) (hlog : Real.log (U*V) ≤ L^t)
    (k : ℤ) (θ : ℝ) (z : ℂ)
    (hbound : ∀ (u : ℤ) (r : ℕ) (β : ℝ), 0 < r → (r : ℤ).gcd u = 1 →
      |β| ≤ 1/(r : ℝ)^2 → (-k : ℝ)*θ = u/r+β →
      ‖z‖^2 ≤ 6*C*D*(1+Real.log r)*
        (1/(r : ℝ)+1/U+1/V+(r : ℝ)/(U*V)))
    (hminor : θ ∉ productMajorArcSet k L q U V) : ‖z‖ ≤ L^(-B) := by
  obtain ⟨u, r, β, hr, hcop, heq, hβ, hscale, hratio, hcase⟩ :=
    polynomial_dirichlet_dichotomy ((-k : ℝ)*θ) L q U V (by linarith) hq hU hV
  have hrlarge : L^q < (r : ℝ) := by
    rcases hcase with hs | hs
    · exact False.elim (hminor ⟨u, r, hr, hs, by simpa only [heq, add_sub_cancel_left] using hscale⟩)
    · exact hs
  have hs := minor_arc_uniform_factor_le hL hC hD ht hq hparam hCb hDb
    hU hV hrlarge.le hratio hlog
  have hb := hbound u r β hr hcop hβ heq
  have hz : ‖z‖ ≤ Real.sqrt (6*C*D*(1+Real.log r)*
      (1/(r : ℝ)+1/U+1/V+(r : ℝ)/(U*V))) := by
    exact Real.le_sqrt_of_sq_le hb
  nlinarith [Real.sqrt_nonneg (6*C*D*(1+Real.log r)*
    (1/(r : ℝ)+1/U+1/V+(r : ℝ)/(U*V)))]
end Bounty
end
section
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem dyadic_decay_weight_le {L h t : ℝ} (hL : 1 ≤ L) (hh : 0 < h)
    (n M : ℕ) (ht : t ∈ dyadicAbsShell (L/h) n) :
    (1+|h*t|)^(-((M+2:ℕ):ℝ)) ≤ L^(-(M:ℝ)) * (1/4:ℝ)^n := by
  have hLp : 0 < L := lt_of_lt_of_le zero_lt_one hL
  have hb : 0 < 1+|h*t| := by positivity
  have hn : 1 ≤ (2:ℝ)^n := one_le_pow₀ (by norm_num)
  have hht : (2:ℝ)^n*L ≤ |h*t| := by
    rw [abs_mul, abs_of_pos hh]
    have ht' := mul_le_mul_of_nonneg_left ht.1 hh.le
    calc
      (2:ℝ)^n*L = h*((2:ℝ)^n*(L/h)) := by field_simp
      _ ≤ h*|t| := ht'
  have hbaseL : L ≤ 1+|h*t| := by nlinarith
  have hbase2 : (2:ℝ)^n ≤ 1+|h*t| := by nlinarith
  rw [Real.rpow_neg hb.le, Real.rpow_natCast, Real.rpow_neg hLp.le,
    Real.rpow_natCast, pow_add, mul_inv_rev, mul_comm]
  have hp := inv_le_inv₀ (pow_pos hb M) (pow_pos hLp M) |>.2
    (pow_le_pow_left₀ hLp.le hbaseL M)
  have hq := inv_le_inv₀ (pow_pos hb 2) (pow_pos (pow_pos (by norm_num : (0:ℝ)<2) n) 2) |>.2
    (pow_le_pow_left₀ (by positivity) hbase2 2)
  have heq : (((2:ℝ)^n)^2)⁻¹ = (1/4:ℝ)^n := by
    rw [← pow_mul, Nat.mul_comm n 2, pow_mul, ← inv_pow]
    norm_num
  rw [heq] at hq
  exact mul_le_mul hp hq (by positivity) (by positivity)
end Bounty
end
section
open Finset Real
namespace Bounty
end Bounty
end
section
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem deterministic_ledger_local_phase
    {K L X : Type*} (E : K → X → Type*) (target : ∀ k x, E k x → X)
    (update : ∀ k, L → (x : X) → E k x → L) (phase : ∀ k x, E k x → ℂ)
    (ks : List K) (l : L) (x : X) (p : FiniteEventPath E target ks x) :
    deterministicLedgerPhase E target update (fun k _ x e => phase k x e) ks l x p =
      finiteEventLocalPhase E target phase ks x p := by
  induction ks generalizing l x with
  | nil => rfl
  | cons k ks ih =>
    rcases p with ⟨e, p⟩
    exact congrArg (phase k x e * ·) (ih (update k l x e) (target k x e) p)
end Bounty
end
section
open Filter
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem harmonic_common_ceiling_le_sixtyfour {Y : ℝ} (hY : 1 ≤ Y) :
    (⌈4*Real.exp 2*Y⌉₊ : ℝ) ≤ 64*Y := by
  have he : Real.exp (2:ℝ) = Real.exp 1*Real.exp 1 := by
    rw [← Real.exp_add]
    norm_num
  have he9 : Real.exp (2:ℝ) ≤ 9 := by
    rw [he]
    nlinarith [Real.exp_one_lt_three,Real.exp_pos 1]
  have hb := (harmonic_common_window_ceiling_bounds hY).1
  have hY0 : 0 ≤ Y := by linarith
  have hc := mul_le_mul_of_nonneg_right he9 hY0
  nlinarith
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_harmonic_common_cutoff_geometry :
    ∀ᶠ L : ℝ in atTop, ∀ Y : ℝ, 1 ≤ Y → Real.log Y ≤ 6*L →
      (⌈4*Real.exp 2*Y⌉₊ : ℝ) ≤ 64*Y ∧
      Real.log (⌈4*Real.exp 2*Y⌉₊ : ℝ) ≤ 64*L := by
  filter_upwards [eventually_ge_atTop (1:ℝ),
    eventually_ge_atTop (Real.log 5+2)] with L hL hLc
  intro Y hY hlog
  refine ⟨harmonic_common_ceiling_le_sixtyfour hY,?_⟩
  have hb := (harmonic_common_window_ceiling_bounds hY).2.2
  linarith
end Bounty
end
section
open MeasureTheory
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem integrated_translate_average_square
    (μ ν : Measure ℝ) [IsFiniteMeasure μ] [SFinite ν]
    {κ P : ℝ → ℂ} {M B : ℝ} (c : ℝ)
    (hκc : Continuous κ) (hκi : Integrable κ ν)
    (hP : Continuous P) (hM : 0 ≤ M) (hPM : ∀ s, ‖P s‖ ≤ M)
    (hB : ∀ u, (∫ s, ‖P (s+c*u)‖^2 ∂μ) ≤ B) :
    Integrable (fun s => ‖∫ u, κ u * P (s+c*u) ∂ν‖^2) μ ∧
    (∫ s, ‖∫ u, κ u * P (s+c*u) ∂ν‖^2 ∂μ) ≤
      (∫ u, ‖κ u‖ ∂ν)^2 * B := by
  let A := ∫ u, ‖κ u‖ ∂ν
  have hA : 0 ≤ A := integral_nonneg (fun u => norm_nonneg _)
  have hc : Continuous (fun p : ℝ × ℝ => κ p.2 * P (p.1+c*p.2)) := by fun_prop
  have hm : StronglyMeasurable (fun s => ∫ u, κ u * P (s+c*u) ∂ν) :=
    hc.stronglyMeasurable.integral_prod_right'
  have hEb (s : ℝ) : ‖∫ u, κ u * P (s+c*u) ∂ν‖ ≤ A*M := by
    change _ ≤ (∫ u, ‖κ u‖ ∂ν)*M
    rw [← integral_mul_const]
    apply norm_integral_le_of_norm_le (hκi.norm.mul_const M)
    filter_upwards [] with u
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hPM _) (norm_nonneg _)
  have hEi : Integrable (fun s => ‖∫ u, κ u * P (s+c*u) ∂ν‖^2) μ := by
    apply (integrable_const ((A*M)^2)).mono' (hm.norm.pow 2).aestronglyMeasurable
    filter_upwards [] with s
    change ‖‖∫ u, κ u * P (s+c*u) ∂ν‖^2‖ ≤ (A*M)^2
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (hEb s) 2
  have hQc : Continuous (fun p : ℝ × ℝ => ‖κ p.2‖ * ‖P (p.1+c*p.2)‖^2) := by fun_prop
  have hQi : Integrable (fun p : ℝ × ℝ => ‖κ p.2‖ * ‖P (p.1+c*p.2)‖^2)
      (μ.prod ν) := by
    apply ((hκi.norm.mul_const (M^2)).comp_snd μ).mono' hQc.aestronglyMeasurable
    filter_upwards [] with p
    rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (sq_nonneg _))]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hPM _) 2) (norm_nonneg _)
  have hpoint (s : ℝ) : ‖∫ u, κ u * P (s+c*u) ∂ν‖^2 ≤
      A * ∫ u, ‖κ u‖ * ‖P (s+c*u)‖^2 ∂ν :=
    (bounded_weighted_integral_square hκi (by fun_prop) hM (fun u => hPM _)).2
  refine ⟨hEi, ?_⟩
  calc
    _ ≤ ∫ s, A * (∫ u, ‖κ u‖ * ‖P (s+c*u)‖^2 ∂ν) ∂μ :=
      integral_mono hEi (hQi.integral_prod_left.const_mul A) hpoint
    _ = A * ∫ u, (∫ s, ‖κ u‖ * ‖P (s+c*u)‖^2 ∂μ) ∂ν := by
      rw [integral_const_mul, integral_integral_swap hQi]
    _ ≤ A * ∫ u, ‖κ u‖ * B ∂ν := by
      apply mul_le_mul_of_nonneg_left _ hA
      apply integral_mono hQi.integral_prod_right (hκi.norm.mul_const B)
      intro u
      change (∫ s, ‖κ u‖ * ‖P (s+c*u)‖^2 ∂μ) ≤ ‖κ u‖ * B
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (hB u) (norm_nonneg _)
    _ = _ := by rw [integral_mul_const]; dsimp [A]; ring
end Bounty
end
section
open Filter Real
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_harmonic_box_mean_square_scalar {c E : ℝ} (hc : 0 ≤ c) :
    ∀ᶠ L : ℝ in atTop, ∀ Y T W : ℝ,
      1 ≤ Y → log Y ≤ c*L → 0 ≤ T → T ≤ L*Y → 0 ≤ W → W ≤ L^E →
      let N := ⌈64*exp 2*Y⌉₊
      (2*T + 4*(N : ℝ)*(1 + log N)) *
        (W^2 * ((N : ℝ)*(1 + log N)^15) / (Y/128)^2) ≤ L^(2*E+17) := by
  let K : ℝ := 80*exp 2
  let B : ℝ := c+1
  let C : ℝ := (2+4*K*B)*K*B^15*128^2
  filter_upwards [eventually_ge_atTop (max (1 : ℝ) (max (log 5+log 16+3) C))]
    with L hthreshold
  intro Y T W hY hlogY hT hTY hW hWL
  dsimp only
  let N := ⌈64*exp 2*Y⌉₊
  have hL : 1 ≤ L := (le_max_left _ _).trans hthreshold
  have hL0 : 0 < L := zero_lt_one.trans_le hL
  have hY0 : 0 < Y := zero_lt_one.trans_le hY
  have hK : 0 < K := by dsimp only [K]; positivity
  have hB : 0 < B := by dsimp only [B]; linarith
  have hClog : log 5+log 16+3 ≤ L :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans hthreshold
  have hC : C ≤ L := ((le_max_right _ _).trans (le_max_right _ _)).trans hthreshold
  have hscaled := harmonic_common_window_ceiling_bounds (show 1 ≤ 16*Y by linarith)
  rw [show 4*exp 2*(16*Y) = 64*exp 2*Y by ring] at hscaled
  have hN : (N : ℝ) ≤ K*Y := by
    dsimp only [N, K]
    linarith [hscaled.1]
  have hlogN : 1 + log (N : ℝ) ≤ B*L := by
    have hlog := hscaled.2.2
    rw [log_mul (by norm_num : (16 : ℝ) ≠ 0) hY0.ne'] at hlog
    dsimp only [N, B]
    linarith
  have hlog0 : 0 ≤ 1 + log (N : ℝ) := by
    have hn := log_natCast_nonneg N
    linarith
  have hmean : 2*T + 4*(N : ℝ)*(1 + log N) ≤ (2+4*K*B)*L*Y := by
    calc
      _ ≤ 2*(L*Y) + 4*(K*Y)*(B*L) := by gcongr
      _ = _ := by ring
  have henergy : W^2 * ((N : ℝ)*(1 + log N)^15) / (Y/128)^2 ≤
      (L^E)^2 * ((K*Y)*(B*L)^15) / (Y/128)^2 := by
    gcongr
  have hpower : (L^E)^2 * L^16 = L^(2*E+16) := by
    rw [← rpow_mul_natCast hL0.le, ← rpow_natCast, ← rpow_add hL0]
    congr 1
    norm_num
    ring
  change (2*T + 4*(N : ℝ)*(1 + log N)) *
      (W^2 * ((N : ℝ)*(1 + log N)^15) / (Y/128)^2) ≤ _
  calc
    _ ≤ ((2+4*K*B)*L*Y) *
        ((L^E)^2 * ((K*Y)*(B*L)^15) / (Y/128)^2) := by
      apply mul_le_mul hmean henergy
      · positivity
      · positivity
    _ = C * ((L^E)^2 * L^16) := by
      dsimp only [C]
      field_simp
    _ = C * L^(2*E+16) := by rw [hpower]
    _ ≤ L * L^(2*E+16) := mul_le_mul_of_nonneg_right hC (rpow_nonneg hL0.le _)
    _ = L^(2*E+17) := by
      rw [show 2*E+17 = (2*E+16)+1 by ring, rpow_add_one hL0.ne' (2*E+16)]
      ring
end Bounty
end
section
open Finset MeasureTheory
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_integrated_energy_le_card_sq {Ω ι : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (S : Finset ι) (f : ι → Ω → ℂ) (E : ℝ)
    (hf : ∀ i ∈ S, Integrable (fun s => ‖f i s‖ ^ 2) μ)
    (hE : ∀ i ∈ S, (∫ s, ‖f i s‖ ^ 2 ∂μ) ≤ E) :
    (∫ s, ‖∑ i ∈ S, f i s‖ ^ 2 ∂μ) ≤ (S.card : ℝ) ^ 2 * E := by
  have hi : Integrable (fun s => (S.card : ℝ) * ∑ i ∈ S, ‖f i s‖ ^ 2) μ :=
    (integrable_finsetSum S hf).const_mul _
  calc
    _ ≤ ∫ s, (S.card : ℝ) * ∑ i ∈ S, ‖f i s‖ ^ 2 ∂μ :=
      integral_mono_of_nonneg (Filter.Eventually.of_forall (fun s => sq_nonneg _)) hi
        (Filter.Eventually.of_forall (fun s => finite_sum_norm_square_le_card S (fun i => f i s)))
    _ = (S.card : ℝ) * ∑ i ∈ S, ∫ s, ‖f i s‖ ^ 2 ∂μ := by
      rw [integral_const_mul, integral_finsetSum S hf]
    _ ≤ (S.card : ℝ) * ∑ _i ∈ S, E :=
      mul_le_mul_of_nonneg_left (sum_le_sum hE) (Nat.cast_nonneg _)
    _ = _ := by simp only [sum_const, nsmul_eq_mul]; ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem four_integrated_energy_le_card_eight {Ω ι : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (S : Finset ι) (f : ι → ι → ι → ι → Ω → ℂ) (E : ℝ)
    (hf : ∀ i ∈ S, ∀ j ∈ S, ∀ k ∈ S, ∀ l ∈ S,
      Integrable (fun s => ‖f i j k l s‖ ^ 2) μ)
    (hE : ∀ i ∈ S, ∀ j ∈ S, ∀ k ∈ S, ∀ l ∈ S,
      (∫ s, ‖f i j k l s‖ ^ 2 ∂μ) ≤ E) :
    (∫ s, ‖∑ i ∈ S, ∑ j ∈ S, ∑ k ∈ S, ∑ l ∈ S, f i j k l s‖ ^ 2 ∂μ)
      ≤ (S.card : ℝ) ^ 8 * E := by
  have h := finite_integrated_energy_le_card_sq μ ((S ×ˢ S) ×ˢ (S ×ˢ S))
    (fun p s => f p.1.1 p.1.2 p.2.1 p.2.2 s) E
    (fun p hp => hf _ (mem_product.mp (mem_product.mp hp).1).1
      _ (mem_product.mp (mem_product.mp hp).1).2
      _ (mem_product.mp (mem_product.mp hp).2).1
      _ (mem_product.mp (mem_product.mp hp).2).2)
    (fun p hp => hE _ (mem_product.mp (mem_product.mp hp).1).1
      _ (mem_product.mp (mem_product.mp hp).1).2
      _ (mem_product.mp (mem_product.mp hp).2).1
      _ (mem_product.mp (mem_product.mp hp).2).2)
  simp only [sum_product, card_product, Nat.cast_mul] at h
  convert h using 1
  ring
end Bounty
end
section
open Finset Filter
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_dyadic_eighth_card_le (C : ℝ) :
    ∀ᶠ L : ℝ in atTop, ∀ N : ℕ, Real.log N ≤ C * L →
      ((dyadicNatIndices (Icc 1 N)).card : ℝ) ^ 8 ≤ L ^ 9 := by
  let K : ℝ := C / Real.log 2 + 1
  filter_upwards [eventually_ge_atTop (1 : ℝ), eventually_ge_atTop (K ^ 8)] with L hL hK
  intro N hlog
  have htwo : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hc : ((dyadicNatIndices (Icc 1 N)).card : ℝ) ≤ K * L := by
    calc
      _ ≤ Real.log N / Real.log 2 + 1 :=
        dyadicNatIndices_card_le_log (Icc 1 N) N (fun n hn => (mem_Icc.mp hn).2)
      _ ≤ C * L / Real.log 2 + L :=
        Erdos1057Adapter.rootAddLeAdd (div_le_div_of_nonneg_right hlog htwo.le) hL
      _ = K * L := by dsimp [K]; ring
  calc
    _ ≤ (K * L) ^ 8 := pow_le_pow_left₀ (Nat.cast_nonneg _) hc 8
    _ = K ^ 8 * L ^ 8 := mul_pow _ _ _
    _ ≤ L * L ^ 8 := mul_le_mul_of_nonneg_right hK (by positivity)
    _ = L ^ 9 := by ring
end Bounty
end
section
open scoped BigOperators
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem primitive_character_weighted_cauchy (Q : Finset ℕ) (w : ℕ → ℝ)
    (hw : ∀ q ∈ Q, 0 ≤ w q)
    (A B : (q : ℕ) → DirichletCharacter ℂ q → ℝ) :
    (∑ q ∈ Q, w q * ∑ χ ∈ primitiveCharacters q, A q χ * B q χ) ^ 2 ≤
      (∑ q ∈ Q, w q * ∑ χ ∈ primitiveCharacters q, A q χ ^ 2) *
        ∑ q ∈ Q, w q * ∑ χ ∈ primitiveCharacters q, B q χ ^ 2 := by
  classical
  have h := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul (Q.sigma primitiveCharacters)
    (r := fun v => w v.1 * (A v.1 v.2 * B v.1 v.2))
    (f := fun v => w v.1 * A v.1 v.2 ^ 2)
    (g := fun v => w v.1 * B v.1 v.2 ^ 2)
    (fun v hv => mul_nonneg (hw v.1 (Finset.mem_sigma.mp hv).1) (sq_nonneg _))
    (fun v hv => mul_nonneg (hw v.1 (Finset.mem_sigma.mp hv).1) (sq_nonneg _))
    (fun v _ => le_of_eq (by ring))
  simpa only [Finset.sum_sigma, ← Finset.mul_sum] using h
section
variable
  (Q : Finset ℕ)
  {R N M : ℝ}
  (hR : 1 ≤ R)
  (hQ0 : ∀ q ∈ Q, 0 < q)
  (hQR : ∀ q ∈ Q, (q : ℝ) ≤ R)
  (S T : Finset ℤ)
  (a b : ℤ → ℂ)
  (hN : 0 ≤ N)
  (hM : 0 ≤ M)
  (hS : ∀ n ∈ S, |(n : ℝ)| ≤ N)
  (hT : ∀ n ∈ T, |(n : ℝ)| ≤ M)
include Q R N M hR hQ0 hQR S T a b hN hM hS hT
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem multiplicative_large_sieve_bilinear_sq  :
    (∑ q ∈ Q, (q : ℝ) / q.totient * ∑ χ ∈ primitiveCharacters q,
      ‖∑ n ∈ S, a n * χ (n : ZMod q)‖ * ‖∑ n ∈ T, b n * χ (n : ZMod q)‖) ^ 2 ≤
      (6 + 8 * Real.pi) ^ 2 * (N + R ^ 2) * (M + R ^ 2) *
        (∑ n ∈ S, ‖a n‖ ^ 2) * ∑ n ∈ T, ‖b n‖ ^ 2 := by
  have hA := multiplicative_large_sieve Q hR hQ0 hQR S a hN hS
  have hB := multiplicative_large_sieve Q hR hQ0 hQR T b hM hT
  have hcs := primitive_character_weighted_cauchy Q (fun q => (q : ℝ) / q.totient)
    (fun q _ => by positivity)
    (fun q χ => ‖∑ n ∈ S, a n * χ (n : ZMod q)‖)
    (fun q χ => ‖∑ n ∈ T, b n * χ (n : ZMod q)‖)
  apply hcs.trans
  calc
    _ ≤ ((6 + 8 * Real.pi) * (N + R ^ 2) * ∑ n ∈ S, ‖a n‖ ^ 2) *
        ((6 + 8 * Real.pi) * (M + R ^ 2) * ∑ n ∈ T, ‖b n‖ ^ 2) :=
      mul_le_mul hA hB (by positivity) (by positivity)
    _ = _ := by ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem multiplicative_large_sieve_bilinear  :
    (∑ q ∈ Q, (q : ℝ) / q.totient * ∑ χ ∈ primitiveCharacters q,
      ‖∑ n ∈ S, a n * χ (n : ZMod q)‖ * ‖∑ n ∈ T, b n * χ (n : ZMod q)‖) ≤
      (6 + 8 * Real.pi) * Real.sqrt ((N + R ^ 2) * (M + R ^ 2) *
        (∑ n ∈ S, ‖a n‖ ^ 2) * ∑ n ∈ T, ‖b n‖ ^ 2) := by
  have h := Real.le_sqrt_of_sq_le
    (multiplicative_large_sieve_bilinear_sq Q hR hQ0 hQR S T a b hN hM hS hT)
  have heq : (6 + 8 * Real.pi) ^ 2 * (N + R ^ 2) * (M + R ^ 2) *
      (∑ n ∈ S, ‖a n‖ ^ 2) * (∑ n ∈ T, ‖b n‖ ^ 2) =
      (6 + 8 * Real.pi) ^ 2 * ((N + R ^ 2) * (M + R ^ 2) *
        (∑ n ∈ S, ‖a n‖ ^ 2) * ∑ n ∈ T, ‖b n‖ ^ 2) := by ring
  rw [heq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity : 0 ≤ 6 + 8 * Real.pi)] at h
  exact h
end
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem multiplicative_large_sieve_bilinear_conductors (Q : Finset ℕ) {D R N M : ℝ}
    (hD : 0 < D) (hR : 1 ≤ R)
    (hQD : ∀ q ∈ Q, D ≤ (q : ℝ)) (hQR : ∀ q ∈ Q, (q : ℝ) ≤ R)
    (S T : Finset ℤ) (a b : ℤ → ℂ) (hN : 0 ≤ N) (hM : 0 ≤ M)
    (hS : ∀ n ∈ S, |(n : ℝ)| ≤ N) (hT : ∀ n ∈ T, |(n : ℝ)| ≤ M) :
    (∑ q ∈ Q, 1 / (q.totient : ℝ) * ∑ χ ∈ primitiveCharacters q,
      ‖∑ n ∈ S, a n * χ (n : ZMod q)‖ * ‖∑ n ∈ T, b n * χ (n : ZMod q)‖) ≤
      ((6 + 8 * Real.pi) / D) * Real.sqrt ((N + R ^ 2) * (M + R ^ 2) *
        (∑ n ∈ S, ‖a n‖ ^ 2) * ∑ n ∈ T, ‖b n‖ ^ 2) := by
  have hQ0 (q : ℕ) (hq : q ∈ Q) : 0 < q := by
    exact_mod_cast hD.trans_le (hQD q hq)
  have hweight (q : ℕ) (hq : q ∈ Q) :
      1 / (q.totient : ℝ) ≤ ((q : ℝ) / q.totient) / D := by
    apply (le_div_iff₀ hD).mpr
    simpa only [div_eq_mul_inv, one_mul, mul_one, mul_comm] using
      mul_le_mul_of_nonneg_right (hQD q hq) (inv_nonneg.mpr (Nat.cast_nonneg q.totient))
  calc
    _ ≤ ∑ q ∈ Q, D⁻¹ * ((q : ℝ) / q.totient * ∑ χ ∈ primitiveCharacters q,
        ‖∑ n ∈ S, a n * χ (n : ZMod q)‖ * ‖∑ n ∈ T, b n * χ (n : ZMod q)‖) := by
      apply Finset.sum_le_sum
      intro q hq
      have h := mul_le_mul_of_nonneg_right (hweight q hq)
        (show 0 ≤ ∑ χ ∈ primitiveCharacters q,
          ‖∑ n ∈ S, a n * χ (n : ZMod q)‖ * ‖∑ n ∈ T, b n * χ (n : ZMod q)‖ by positivity)
      convert h using 1; ring
    _ = D⁻¹ * (∑ q ∈ Q, (q : ℝ) / q.totient * ∑ χ ∈ primitiveCharacters q,
        ‖∑ n ∈ S, a n * χ (n : ZMod q)‖ * ‖∑ n ∈ T, b n * χ (n : ZMod q)‖) :=
      (Finset.mul_sum ..).symm
    _ ≤ D⁻¹ * ((6 + 8 * Real.pi) * Real.sqrt ((N + R ^ 2) * (M + R ^ 2) *
        (∑ n ∈ S, ‖a n‖ ^ 2) * ∑ n ∈ T, ‖b n‖ ^ 2)) :=
      mul_le_mul_of_nonneg_left
        (multiplicative_large_sieve_bilinear Q hR hQ0 hQR S T a b hN hM hS hT)
        (inv_nonneg.mpr hD.le)
    _ = _ := by ring
end Bounty
end
section
open Finset Filter
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem complex_character_coprime_convolution (S : Finset ℕ) (V : ℕ → Finset ℕ)
    (a b : ℕ → ℝ) (G : ℕ → ℂ) {d : ℕ} (χ : DirichletCharacter ℂ d) (h : ℕ) :
    (∑ p ∈ S, (a p : ℂ) * ∑ n ∈ V p, (b n : ℂ) *
      (if (p*n).Coprime h then χ (p*n : ZMod d) * G (p*n) else 0)) =
      ∑ p ∈ S.filter (fun p => p.Coprime h), (a p : ℂ) * χ (p : ZMod d) *
        ∑ n ∈ (V p).filter (fun n => n.Coprime h),
          (b n : ℂ) * χ (n : ZMod d) * G (p*n) := by
  classical
  rw [sum_filter]
  apply sum_congr rfl
  intro p _
  by_cases hp : p.Coprime h
  · rw [if_pos hp]
    rw [sum_filter, mul_sum, mul_sum]
    apply sum_congr rfl
    intro n _
    by_cases hn : n.Coprime h
    · have hpn : (p*n).Coprime h := Nat.coprime_mul_iff_left.mpr ⟨hp, hn⟩
      rw [if_pos hpn, if_pos hn, map_mul]
      ring
    · have hpn : ¬(p*n).Coprime h := fun hpn => hn (Nat.coprime_mul_iff_left.mp hpn).2
      simp only [if_neg hpn, if_neg hn, mul_zero]
  · simp only [Nat.coprime_mul_iff_left, hp, false_and, if_false, mul_zero, sum_const_zero]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_candidate_character_coprime_convolution {c : ℝ} (hc : 0 < c) :
    ∀ᶠ L : ℝ in atTop, ∀ (q : ℝ) (r jStar d h : ℕ)
      (χ : DirichletCharacter ℂ d) (G : ℕ → ℂ),
      (∑ u ∈ (arithmeticProductWindow 1 (Real.exp L)).filter (fun u => u.Coprime h),
        (candidateCoefficient c L q r jStar u : ℂ) * χ (u : ZMod d) * G u) =
      ∑ p ∈ (candidateSmallPSet c L (16 * Real.exp L + 1)).filter (fun p => p.Coprime h),
        (candidatePWeight c L q p : ℂ) * χ (p : ZMod d) *
          ∑ n ∈ (arithmeticProductWindow p (Real.exp L)).filter (fun n => n.Coprime h),
            (candidateQWeight c L r jStar n : ℂ) * χ (n : ZMod d) * G (p*n) := by
  filter_upwards [eventually_candidate_coefficient_complex_test hc] with L hL
  intro q r jStar d h χ G
  calc
    _ = ∑ u ∈ arithmeticProductWindow 1 (Real.exp L),
        (candidateCoefficient c L q r jStar u : ℂ) *
          (if u.Coprime h then χ (u : ZMod d) * G u else 0) := by
      rw [sum_filter]
      apply sum_congr rfl
      intro u _
      split_ifs <;> simp [mul_assoc]
    _ = ∑ p ∈ candidateSmallPSet c L (16 * Real.exp L + 1),
        (candidatePWeight c L q p : ℂ) * ∑ n ∈ arithmeticProductWindow p (Real.exp L),
          (candidateQWeight c L r jStar n : ℂ) *
            (if (p*n).Coprime h then χ (p*n : ZMod d) * G (p*n) else 0) :=
      by simpa only [Nat.cast_mul] using
        hL q r jStar (fun u => if u.Coprime h then χ (u : ZMod d) * G u else 0)
    _ = _ := complex_character_coprime_convolution _ _ _ _ G χ h
end Bounty
end
section
open Finset Filter
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem candidate_Q_zero_complex_window_split (c L : ℝ) (r jStar : ℕ)
    (hr : 0 < r) (hj : 0 < jStar) (S : Finset ℕ) (F : ℕ → ℂ) :
    (∑ n ∈ S, (candidateQWeight c L r jStar n : ℂ) * F n) =
      ∑ p ∈ candidateQBand (c*L) 0,
        ∑ y : ∀ slot, candidateQRestChoices c L r jStar hr slot,
          if p * orderedSlotProduct (candidateQRestChoices c L r jStar hr) y ∈ S then
            (1 / (((r.factorial : ℝ)^(candidateQIndices c L).card) : ℂ)) *
              F (p * orderedSlotProduct (candidateQRestChoices c L r jStar hr) y) else 0 := by
  classical
  unfold candidateQWeight
  rw [ordered_slot_complex_window_split_finset _ (candidateFreeSlot c L r hr),
    candidate_Q_free_choice c L r jStar hr hj]
  apply sum_congr rfl
  intro p _
  apply sum_congr
  · rfl
  · intro y _
    have hp : orderedSlotProduct
        (fun j : {slot : (candidateQIndices c L) × Fin r // slot ≠ candidateFreeSlot c L r hr} =>
          candidateQSlotChoices c L r jStar j.val) y =
        orderedSlotProduct (candidateQRestChoices c L r jStar hr) y := rfl
    rw [hp]
    simp only [Complex.ofReal_pow]
end Bounty
end
section
namespace Bounty
open Finset
open scoped Classical
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_asymmetric_signed_block_envelope {I : Type*} [Fintype I] [DecidableEq I]
    {X : I → Type*} [∀ i, Fintype (X i)] (μ : ∀ i, X i → ℝ)
    (hμ : ∀ i x, 0 ≤ μ i x) (hmass : ∀ i, ∑ y, μ i y = 1)
    (active U V : Finset I) (hUV : Disjoint U V) (hμnz : ∀ i v, μ i v ≠ 0) (k : (∀ i, X i) → ℂ) (hk : ∀ x, ‖k x‖ ≤ 1)
    (F : ∀ A B : Finset I, (∀ i : ↥(active \ (A ∪ B)), X i.val) →
      (∀ i : A, X i.val) → (∀ i : B, X i.val) → ℂ)
    (f g : (∀ i, X i) → ℂ) (a b θA θB : ℝ)
    (hf : Real.sqrt (finiteWeightedEnergy (finiteProductWeight μ) f) ≤ a)
    (hg : Real.sqrt (finiteWeightedEnergy (finiteProductWeight μ) g) ≤ b)
    (hA : Real.sqrt (finiteWeightedEnergy (finiteProductWeight μ) (finiteCoordinateComponent μ U U.toList f)) ≤
      θA * a)
    (hB : Real.sqrt (finiteWeightedEnergy (finiteProductWeight μ) (finiteCoordinateComponent μ V V.toList g)) ≤
      θB * b)
    (ε : ℝ) (hε : 0 ≤ ε)
    (herr : ∀ S ∈ U.powerset, ∀ T ∈ V.powerset,
      ∀ A ∈ cleanNonemptySubsets (U \ S), ∀ B ∈ cleanNonemptySubsets (V \ T),
        ‖cleanKernelPairing (finiteProductWeight μ) (finiteAsymmetricComparisonKernel μ active F A B)
            (finiteCoordinateComponent μ S U.toList f)
            (finiteCoordinateComponent μ T V.toList g) -
          cleanRawPairing (finiteProductWeight μ) k
            (finiteCoordinateComponent μ S U.toList f)
            (finiteCoordinateComponent μ T V.toList g)‖ ≤
        ε * Real.sqrt (finiteWeightedEnergy (finiteProductWeight μ)
          (finiteCoordinateComponent μ S U.toList f)) *
          Real.sqrt (finiteWeightedEnergy (finiteProductWeight μ)
            (finiteCoordinateComponent μ T V.toList g))) :
    ‖cleanRawPairing (finiteProductWeight μ) k f g -
      ∑ A ∈ cleanNonemptySubsets U, ∑ B ∈ cleanNonemptySubsets V,
        (-1 : ℂ) ^ (A.card + B.card) * cleanKernelPairing (finiteProductWeight μ) (finiteAsymmetricComparisonKernel μ active F A B) f g‖ ≤
      (θA + θB + (3 : ℝ) ^ (U.card + V.card) * ε) * a * b := by
  apply finite_signed_ideal_block_envelope μ hμ hmass U V k hk
    (finiteAsymmetricComparisonKernel μ active F) f g a b θA θB hf hg hA hB
  · intro S hS T hT A hA B hB hnot
    exact finite_asymmetric_comparison_components_zero μ hmass hμnz active U V S T A B hUV
      (mem_powerset.mp hS) (mem_powerset.mp hT)
      ((clean_mem_nonempty_subsets U A).mp hA).2 ((clean_mem_nonempty_subsets V B).mp hB).2
      F f g hnot
  · exact hε
  · exact herr
end Bounty
end
section
open scoped BigOperators Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def primeAsymmetricComparisonKernel {I : Type*} [Fintype I] [DecidableEq I]
    (P : I → Finset ℕ) (V : I → ℝ) (active : Finset I)
    (Q : ℕ) (h : ℝ) (keptA keptB : Finset I → Finset ℤ) (ζ Θ : ℝ)
    (A B : Finset I) : (∀ i, P i) → (∀ i, P i) → ℂ :=
  finiteAsymmetricComparisonKernel (physicalLabelLaw V) active
    (fun A B => primeAsymmetricValue P V (active \ (A ∪ B)) A B Q h
      (keptA A) (keptB B) ζ Θ) A B
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
section Physical
variable {N J ell B : ℕ} {P : Fin N → Finset ℕ}
  (C : Fin N → Finset (Fin J)) (k : ℤ) (L : PhysicalMarkLists P J ell)
  (H : (g : Fin N) → Finset ↥(P g))
  (q : (g : Fin N) → BoundedOrderedTuple
    (UnrestrictedResidueParticle (fun p : ↥(P g) => p.val)) B)
  (hP : ∀ g p, p ∈ P g → Nat.Prime p)
  (hdis : Pairwise (fun g h => Disjoint (P g) (P h)))
  (β : (g : Fin N) → ↥(P g) → ℝ) (ρ : ℝ) (V : Fin N → ℝ)
  (ω : ∀ _c : SharedActiveLabels (fun g => ↥(P g))
    (fun g => physicalFullSharedIndices (ell := ell) (C g)), PhysicalAuxLabels P C → ℝ)
  (F : FullMixedLedgerState (fun g (p : ↥(P g)) => p.val) (M := fun _ => J + ell) B → ℂ)
include hP hdis
end Physical
end Bounty
end
section
open Finset Classical
namespace Bounty
section
variable {G : Type*} {P Z : G → Type*} {t : G → ℕ} {b B : ℕ} (h : b ≤ B)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def coupledGhostEventCapEmbed (s : ProductBoundedOrderedState P Z t b)
    (e : CoupledGhostEvent t b s) : CoupledGhostEvent t B (productStateCapEmbed h s) :=
  fun g => boundedGhostEventCapEmbed h (s g) (e g)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem coupledGhostEventCapEmbed_injective (s : ProductBoundedOrderedState P Z t b) :
    Function.Injective (coupledGhostEventCapEmbed h s) := by
  intro e f hef
  funext g
  exact boundedGhostEventCapEmbed_injective h (s g) (congrFun hef g)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem coupledGhostJointEventWeight_support [Fintype G]
    (A D C ν : ∀ g, Z g → ℝ) (s : ProductBoundedOrderedState P Z t b)
    (e : CoupledGhostEvent t b s)
    (hw : coupledGhostJointEventWeight A D C ν t b s e ≠ 0) :
    (productTotalMemory s ≤ b ∧ productTotalMemory (coupledGhostJointEventTarget t b s e) ≤ b) ∧
      ∀ g, boundedGhostEventWeight (A g) (D g) (C g) (ν g) (t g) b (s g) (e g) ≠ 0 := by
  unfold coupledGhostJointEventWeight at hw
  split_ifs at hw with hc
  · exact ⟨hc, fun g => (prod_ne_zero_iff.mp hw) g (mem_univ g)⟩
  · exact False.elim (hw rfl)
end
end Bounty
end
end
