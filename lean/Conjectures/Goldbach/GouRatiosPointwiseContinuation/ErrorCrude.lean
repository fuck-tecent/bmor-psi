import Mathlib
import Conjectures.Goldbach.GouRatiosPointwiseContinuation.MainBound
open scoped Topology Classical
open Complex Set
open GouMainAnalytic GouKernelBounds GouAffineContinuation GouMainBound
namespace GouErrorCrude
noncomputable section

theorem complex_height_bound (a:ℂ) (ha:1/4≤a.re) (ha1:a.re≤3/4) :
    ‖a‖≤1+|a.im| := by
  apply (Complex.norm_le_abs_re_add_abs_im a).trans
  rw [abs_of_nonneg (by linarith : 0≤a.re)]
  linarith

theorem error_bound (hGRH:GouRatioBounds.GRH) (η:ℝ) (hη:0<η) (hη4:η≤1/4) :
    ∃ K:ℝ, 0<K ∧ ∀ (q:ℕ) [NeZero q], 3≤q → ∀ A B c d:ℝ,
      |c|≤1 → |d|≤1 → 1≤|c+d| → ∀ s t:ℂ, s.re=1/2+η → t.re=1/2+η →
      ∀ z:ℂ, z∈strip →
      ‖errorPath q A B c d s t z‖≤K*(q:ℝ)^10*
        (height (GouAffineContinuation.arg A c z) (GouAffineContinuation.arg B d z) s t)^10 := by
  obtain ⟨KR,hKR,hR⟩ := GouRatioBounds.normalized_ratio_bound hGRH hη hη4 (by norm_num : (0:ℝ)<1)
  obtain ⟨KM,hKM,hM⟩ := GouMainBound.main_bound hGRH η hη
  refine ⟨1024*KR^2+KM,by positivity,?_⟩
  intro q _ hq A B c d hc hd hcd s t hs ht z hz
  let a := GouAffineContinuation.arg A c z
  let b := GouAffineContinuation.arg B d z
  let W := height a b s t
  have hW : 1≤W := height_pos _ _ _ _
  have hq0 : (0:ℝ)<q := by exact_mod_cast (show 0<q by omega)
  have hq1 : (1:ℝ)≤q := by exact_mod_cast (show 1≤q by omega)
  have ha := arg_range A c hc hz
  have hb := arg_range B d hd hz
  have han : ‖a‖≤W := (complex_height_bound a ha.1.le ha.2.le).trans (by
    dsimp [W,height]; linarith [abs_nonneg b.im,abs_nonneg s.im,abs_nonneg t.im])
  have hbn : ‖b‖≤W := (complex_height_bound b hb.1.le hb.2.le).trans (by
    dsimp [W,height]; linarith [abs_nonneg a.im,abs_nonneg s.im,abs_nonneg t.im])
  have hsn : 2+|s.im|≤2*W := by
    dsimp [W,height]; linarith [abs_nonneg a.im,abs_nonneg b.im,abs_nonneg s.im,abs_nonneg t.im]
  have htn : 2+|t.im|≤2*W := by
    dsimp [W,height]; linarith [abs_nonneg a.im,abs_nonneg b.im,abs_nonneg s.im,abs_nonneg t.im]
  have hr : ‖GouParityRecovery.ratio q a b s t‖/(q:ℝ)≤1024*KR^2*(q:ℝ)^10*W^10 := by
    have hh:=hR q hq a b s t (by linarith) (by linarith) hs ht
    simp only [Real.rpow_one] at hh
    change ‖GouParityRecovery.ratio q a b s t‖/(q:ℝ)≤_ at hh
    apply hh.trans
    calc
      _ ≤ 256*KR^2*(q:ℝ)^2*W*W*((q:ℝ)*(2*W))*((q:ℝ)*(2*W)) := by gcongr
      _ = 1024*KR^2*(q:ℝ)^4*W^4 := by ring
      _ ≤ _ := by gcongr <;> norm_num
  have hm : ‖mainAlong q (GouAffineContinuation.arg A c) (GouAffineContinuation.arg B d) s t
      (pole A B c d) ((c+d:ℝ):ℂ) z‖/(q:ℝ) ≤ KM*(q:ℝ)^10*W^10 := by
    apply (div_le_iff₀ hq0).mpr
    apply (hM q A B c d hc hd hcd s t hs ht z hz).trans
    calc
      _ ≤ KM*(q:ℝ)^11*W^10 := by gcongr <;> norm_num
      _ = _ := by ring
  unfold errorPath
  rw [norm_div,Complex.norm_natCast]
  calc
    _ ≤ (‖GouParityRecovery.ratio q a b s t‖+‖mainAlong q (GouAffineContinuation.arg A c) (GouAffineContinuation.arg B d) s t
      (pole A B c d) ((c+d:ℝ):ℂ) z‖)/(q:ℝ) := div_le_div_of_nonneg_right (norm_sub_le _ _) hq0.le
    _ = ‖GouParityRecovery.ratio q a b s t‖/(q:ℝ)+‖mainAlong q (GouAffineContinuation.arg A c) (GouAffineContinuation.arg B d) s t
      (pole A B c d) ((c+d:ℝ):ℂ) z‖/(q:ℝ) := add_div _ _ _
    _ ≤ 1024*KR^2*(q:ℝ)^10*W^10+KM*(q:ℝ)^10*W^10 := add_le_add hr hm
    _ = _ := by ring

theorem affine_height_bound (A B c d:ℝ) (hc:|c|≤1) (hd:|d|≤1) (s t z:ℂ) :
    height (GouAffineContinuation.arg A c z) (GouAffineContinuation.arg B d z) s t ≤
      2*(1+|A|+|B|+|s.im|+|t.im|)*(1+|z.im|) := by
  have ha : |A+c*z.im|≤|A|+|z.im| := by
    apply (abs_add_le _ _).trans
    rw [abs_mul]
    have hh:=mul_le_mul_of_nonneg_right hc (abs_nonneg z.im)
    linarith
  have hb : |B+d*z.im|≤|B|+|z.im| := by
    apply (abs_add_le _ _).trans
    rw [abs_mul]
    have hh:=mul_le_mul_of_nonneg_right hd (abs_nonneg z.im)
    linarith
  simp only [height,GouMainBound.arg_im]
  have hh : 0≤(|A|+|B|+|s.im|+|t.im|)*|z.im| := by positivity
  nlinarith [abs_nonneg A,abs_nonneg B,abs_nonneg s.im,abs_nonneg t.im,abs_nonneg z.im]

end
end GouErrorCrude
