import Conjectures.Goldbach.PostgrhKloostermanWeilAndBilinearFkm.LargeIntervals
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Conjectures.Goldbach.PostgrhKloostermanWeilAndBilinearFkm.ShiftIdentity
import Conjectures.Goldbach.PostgrhKloostermanWeilAndBilinearFkm.WindowEstimates
import Mathlib.Algebra.Order.Chebyshev

section

open Finset KloostermanProof

namespace KloostermanMoment
variable {p : ℕ} [NeZero p]

def sliceBin (k R : ℕ) (s : ZMod p) := s.val / (k*R)

def sliceSlope (k R : ℕ) (s : ZMod p) := (s.val % (k*R)) / k

def sliceRem (k R : ℕ) (s : ZMod p) := (s.val % (k*R)) % k

theorem slice_bin_mem (k R : ℕ) (s : ZMod p) :
    sliceBin k R s ∈ range (p/(k*R)+1) :=
  mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right s.val_lt.le))

omit [NeZero p] in
theorem slice_slope_le (k R : ℕ) (hk : 0<k) (hR : 0<R) (s : ZMod p) :
    sliceSlope k R s ≤ R := by
  apply le_of_lt
  rw [sliceSlope, Nat.div_lt_iff_lt_mul hk, mul_comm R]
  exact Nat.mod_lt _ (Nat.mul_pos hk hR)

omit [NeZero p] in
theorem slice_rem_le (k R : ℕ) (hk : 0<k) (s : ZMod p) :
    sliceRem k R s ≤ k := (Nat.mod_lt _ hk).le

def sliceX (p : ℕ) (z : ℕ × ℕ) : ZMod p := ((z.1*z.2:ℕ):ZMod p)

def sliceY (p : ℕ) (z : ℕ × ℕ) : ZMod p := ((z.1+z.2:ℕ):ZMod p)

def sliceU (p k : ℕ) (z : ℕ × ℕ) : ZMod p := (((k-z.1)*(k-z.2):ℕ):ZMod p)

theorem slice_exact (k R q : ℕ) (s : ZMod p) (h : sliceBin k R s = q) (z : ℕ × ℕ)
    (hi : z.1 ≤ k) (hj : z.2 ≤ k) :
    s * sliceY p z = (k:ZMod p)*(R:ZMod p)*(q:ZMod p) * sliceY p z +
      ((sliceRem k R s:ZMod p)*sliceY p z +
       ((sliceSlope k R s:ZMod p)*(-sliceU p k z) +
        ((sliceSlope k R s:ZMod p)*k^2 + (sliceSlope k R s:ZMod p)*sliceX p z))) := by
  have hh : k*R*q + (k*sliceSlope k R s + sliceRem k R s) = s.val := by
    rw [← h, sliceBin, sliceSlope, sliceRem, Nat.div_add_mod, Nat.div_add_mod]
  have hs : (k:ZMod p)*(R:ZMod p)*(q:ZMod p) + (k*(sliceSlope k R s:ZMod p)+sliceRem k R s) = s := by
    simpa using congrArg (fun t : ℕ => (t:ZMod p)) hh
  conv_lhs => rw [← hs]
  simp only [sliceY, sliceX, sliceU, Nat.cast_mul, Nat.cast_add, Nat.cast_sub hi, Nat.cast_sub hj]
  ring

noncomputable def sliceEntry (z : ℕ × ℕ) (s : ZMod p) : ℂ :=
  ZMod.stdAddChar (s * sliceY p z) * twoFrequency (sliceX p z) (s^2)

noncomputable def sliceBias (k R : ℕ) (b : ZMod p → ℂ) (s : ZMod p) : ℂ :=
  b s * ZMod.stdAddChar ((sliceSlope k R s:ZMod p) * (k:ZMod p)^2)

noncomputable def sliceLinear (k R : ℕ) (b : ZMod p → ℂ) (x s : ZMod p) : ℂ :=
  sliceBias k R b s * (ZMod.stdAddChar ((sliceSlope k R s:ZMod p)*x) * twoFrequency x (s^2))

theorem slice_factor (k R q : ℕ) (s : ZMod p) (h : sliceBin k R s = q) (z : ℕ × ℕ)
    (hi : z.1 ≤ k) (hj : z.2 ≤ k) (b : ZMod p → ℂ) :
    b s * sliceEntry z s =
      ZMod.stdAddChar ((k:ZMod p)*(R:ZMod p)*(q:ZMod p) * sliceY p z) *
      (ZMod.stdAddChar ((sliceRem k R s:ZMod p)*sliceY p z) *
      (ZMod.stdAddChar ((sliceSlope k R s:ZMod p)*(-sliceU p k z)) *
      sliceLinear k R b (sliceX p z) s)) := by
  unfold sliceEntry sliceLinear sliceBias
  rw [slice_exact k R q s h z hi hj]
  simp only [AddChar.map_add_eq_mul]
  ring

end KloostermanMoment

open Finset

namespace KloostermanMoment

theorem slice_abel {p : ℕ} [NeZero p] [Fact p.Prime] {ι : Type}
    (P : Finset ι) (S : Finset (ZMod p)) (r : ZMod p → ℕ) (R : ℕ)
    (hr : ∀ s ∈ S, r s ≤ R) (z : ι → ZMod p) (E B : ℝ)
    (he : 0 ≤ E) (hb : 0 ≤ B)
    (hz : ∀ i ∈ P, ‖ZMod.stdAddChar (z i) - 1‖ ≤ E)
    (F : ι → ZMod p → ℂ)
    (h : ∀ T ⊆ S, ∑ i ∈ P, ‖∑ s ∈ T, F i s‖ ≤ B) :
    ∑ i ∈ P, ‖∑ s ∈ S, ZMod.stdAddChar ((r s : ZMod p) * z i) * F i s‖ ≤
      (1 + R * E) * B := by
  let w (i : ι) : ℂ := ZMod.stdAddChar (z i)
  let D (i : ι) (k : ℕ) : ℂ := w i ^ k * (w i - 1)
  let T (k : ℕ) := S.filter (fun s => k < r s)
  have hphase (i : ι) (s : ZMod p) :
      ZMod.stdAddChar ((r s : ZMod p) * z i) = w i ^ r s := by
    rw [← nsmul_eq_mul, AddChar.map_nsmul_eq_pow]
  have hgeom (i : ι) (s : ZMod p) (hs : s ∈ S) :
      w i ^ r s = 1 + ∑ k ∈ range R, if k < r s then D i k else 0 := by
    have hf : (range R).filter (fun k => k < r s) = range (r s) := by
      ext k
      simp only [mem_filter, mem_range]
      exact ⟨And.right, fun hk => ⟨hk.trans_le (hr s hs), hk⟩⟩
    rw [← sum_filter, hf]
    simp only [D, ← sum_mul, geom_sum_mul]
    ring
  have hexpand (i : ι) :
      (∑ s ∈ S, ZMod.stdAddChar ((r s : ZMod p) * z i) * F i s) =
        (∑ s ∈ S, F i s) + ∑ k ∈ range R, D i k * ∑ s ∈ T k, F i s := by
    calc
      _ = (∑ s ∈ S, F i s) +
          ∑ s ∈ S, ∑ k ∈ range R, if k < r s then D i k * F i s else 0 := by
        rw [← sum_add_distrib]
        refine sum_congr rfl fun s hs => ?_
        rw [hphase, hgeom i s hs, add_mul, one_mul, sum_mul]
        refine congrArg (F i s + ·) (sum_congr rfl fun k _ => ?_)
        by_cases hk : k < r s <;> simp [hk]
      _ = _ := by
        rw [sum_comm]
        refine congrArg ((∑ s ∈ S, F i s) + ·) (sum_congr rfl fun k _ => ?_)
        dsimp only [T]
        rw [mul_sum, sum_filter]
  have hD (i : ι) (hi : i ∈ P) (k : ℕ) : ‖D i k‖ ≤ E := by
    have hw : ‖w i‖ = 1 := Circle.norm_coe _
    dsimp only [D]
    rw [norm_mul, norm_pow, hw, one_pow, one_mul]
    exact hz i hi
  have hpoint (i : ι) (hi : i ∈ P) :
      ‖∑ s ∈ S, ZMod.stdAddChar ((r s : ZMod p) * z i) * F i s‖ ≤
        ‖∑ s ∈ S, F i s‖ + ∑ k ∈ range R, E * ‖∑ s ∈ T k, F i s‖ := by
    rw [hexpand]
    refine (norm_add_le _ _).trans (add_le_add le_rfl ((norm_sum_le _ _).trans ?_))
    refine sum_le_sum fun k _ => ?_
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hD i hi k) (norm_nonneg _)
  calc
    _ ≤ ∑ i ∈ P, (‖∑ s ∈ S, F i s‖ + ∑ k ∈ range R, E * ‖∑ s ∈ T k, F i s‖) :=
      sum_le_sum hpoint
    _ = (∑ i ∈ P, ‖∑ s ∈ S, F i s‖) +
        ∑ k ∈ range R, E * (∑ i ∈ P, ‖∑ s ∈ T k, F i s‖) := by
      rw [sum_add_distrib, sum_comm]
      simp only [mul_sum]
    _ ≤ B + ∑ _k ∈ range R, E * B := by
      refine add_le_add (h S Subset.rfl) (sum_le_sum fun k _ => ?_)
      rw [mul_comm E, mul_comm E B]
      exact mul_le_mul (h (T k) (filter_subset _ _)) le_rfl he hb
    _ = _ := by
      rw [sum_const, card_range, nsmul_eq_mul]
      ring

theorem slice_phase {p : ℕ} [NeZero p] [Fact p.Prime] (t : ℕ) :
    ‖ZMod.stdAddChar (t : ZMod p) - 1‖ ≤ 8 * (t : ℝ) / (p : ℝ) := by
  let r : ℝ := (t : ℝ) / (p : ℝ)
  let θ : ℝ := 2 * Real.pi * r
  have hr : 0 ≤ r := by dsimp [r]; positivity
  have hθ : 0 ≤ θ := by dsimp [θ]; positivity
  have hc : ((t : ℤ) : ZMod p) = (t : ZMod p) := by simp
  have hexp : ZMod.stdAddChar (t : ZMod p) = Complex.exp ((θ : ℂ) * Complex.I) := by
    rw [← hc, ZMod.stdAddChar_coe]
    congr 1
    dsimp [θ, r]
    push_cast
    ring
  have hre : (ZMod.stdAddChar (t : ZMod p)).re = Real.cos θ := by
    rw [hexp, Complex.exp_ofReal_mul_I_re]
  have hn : ‖ZMod.stdAddChar (t : ZMod p)‖ = 1 := Circle.norm_coe _
  have hhalf : 0 ≤ θ / 2 := by positivity
  have hs : |Real.sin (θ / 2)| ≤ θ / 2 := by
    simpa only [abs_of_nonneg hhalf] using (Real.abs_sin_le_abs (x := θ / 2))
  have hs2 := pow_le_pow_left₀ (abs_nonneg (Real.sin (θ / 2))) hs 2
  rw [sq_abs] at hs2
  have hcos : Real.cos θ = 1 - 2 * (Real.sin (θ / 2))^2 := by
    calc
      _ = Real.cos (θ / 2 + θ / 2) := congrArg Real.cos (by ring)
      _ = _ := by rw [Real.cos_add]; nlinarith only [Real.sin_sq_add_cos_sq (θ / 2)]
  calc
    _ ≤ θ := by
      apply (pow_le_pow_iff_left₀ (norm_nonneg _) hθ (by decide : (2 : ℕ) ≠ 0)).mp
      rw [Complex.norm_sub_one_sq_eq_of_norm_eq_one hn, hre, hcos]
      nlinarith only [hs2]
    _ ≤ 8 * r := mul_le_mul_of_nonneg_right (by linarith only [Real.pi_lt_four]) hr
    _ = _ := by dsimp [r]; ring

end KloostermanMoment

open scoped ComplexConjugate Pointwise
open Finset KloostermanProof KloostermanWindow

namespace KloostermanMoment

variable {p : ℕ} [NeZero p] [Fact p.Prime]

private theorem slice_spectrum_lower (S : Finset (ZMod p)) (L K : ℕ) (r : ZMod p)
    (hL : 0 < L) (hK : 0 < K) (hcard : S.card = L)
    (hlen : (p : ℝ)/(8*K) ≤ L) (hprofile : (L : ℝ)/2 ≤ ‖windowProfile S r‖) :
    (1 : ℝ)/K ≤ 32*affineDifferenceSpectrum S r := by
  have hp : 0 < (p : ℝ) := Nat.cast_pos.mpr (NeZero.pos p)
  have hL₀ : 0 < (L : ℝ) := Nat.cast_pos.mpr hL
  have hK₀ : 0 < (K : ℝ) := Nat.cast_pos.mpr hK
  have hchar (x : ZMod p) : ZMod.stdAddChar (-x) = star (ZMod.stdAddChar x) := by
    change ZMod.stdAddChar (-x) = conj (ZMod.stdAddChar x)
    exact AddChar.map_neg_eq_conj _ _
  have hneg : windowPositiveCharacterSum S (-r) = star (windowProfile S r) := by
    simp only [windowPositiveCharacterSum, windowProfile, neg_mul, hchar, star_sum]
  have hspec : (L : ℝ)/(4*p) ≤ affineDifferenceSpectrum S r := by
    rw [affineDifferenceSpectrum, hneg, norm_star, hcard]
    calc
      _ = (((L : ℝ)/2)^2/(L : ℝ))/(p : ℝ) := by
        field_simp [hL₀.ne', hp.ne']
        norm_num
      _ ≤ _ := div_le_div_of_nonneg_right
        (div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) hprofile 2) hL₀.le) hp.le
  calc
    _ = (8/(p : ℝ))*((p : ℝ)/(8*K)) := by field_simp [hp.ne', hK₀.ne']
    _ ≤ (8/(p : ℝ))*L := mul_le_mul_of_nonneg_left hlen (by positivity)
    _ = 32*((L : ℝ)/(4*p)) := by
      field_simp [hp.ne']
      norm_num
    _ ≤ _ := mul_le_mul_of_nonneg_left hspec (by norm_num)


private theorem slice_synthesis (S : Finset (ZMod p)) (r : ZMod p) :
    (affineDifferenceSpectrum S r : ℂ)*(p : ℂ) =
      ∑ d ∈ S-S, normalizedDifferenceWeight S d*ZMod.stdAddChar (r*d) := by
  have hp : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  have hchar (t : ZMod p) : ZMod.stdAddChar (-t) = star (ZMod.stdAddChar t) := by
    change ZMod.stdAddChar (-t) = conj (ZMod.stdAddChar t)
    exact AddChar.map_neg_eq_conj _ _
  have hwindow : windowPositiveCharacterSum S (-r) = star (windowPositiveCharacterSum S r) := by
    simp only [windowPositiveCharacterSum, neg_mul, hchar, star_sum]
  calc
    _ = ((‖windowPositiveCharacterSum S (-r)‖^2 : ℝ) : ℂ)/(S.card : ℂ) := by
      simp only [affineDifferenceSpectrum, Complex.ofReal_div, Complex.ofReal_natCast, div_mul_cancel₀ _ hp]
    _ = threeStepPositiveFourier (normalizedDifferenceWeight S) r := by
      rw [hwindow, norm_star, normalizedDifferenceWeight_fourier]
    _ = ∑ d : ZMod p, normalizedDifferenceWeight S d * ZMod.stdAddChar (r*d) := rfl
    _ = _ := by
      rw [← sum_subset (subset_univ (S-S)) (fun d _ hd ↦ by
        rw [normalizedDifferenceWeight_eq_zero_of_not_mem S hd, zero_mul])]



private theorem slice_window_diff_card (p L : ℕ) :
    (fourStepWindow p L - fourStepWindow p L).card ≤ 2*L := by
  let V := (range (2*L)).image (fun j : ℕ => (j : ZMod p)-(L : ZMod p))
  have hsub : fourStepWindow p L - fourStepWindow p L ⊆ V := by
    intro d hd
    obtain ⟨x, hx, y, hy, rfl⟩ := mem_sub.mp hd
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hy
    have hiL := mem_range.mp hi
    have hjL := mem_range.mp hj
    refine mem_image.mpr ⟨i+L-j, mem_range.mpr (by omega), ?_⟩
    rw [Nat.cast_sub (by omega : j ≤ i+L), Nat.cast_add]
    ring
  exact (card_le_card hsub).trans (card_image_le.trans_eq (card_range _))

private noncomputable def sliceCorr (s t h : ZMod p) : ℂ :=
  (∑ x : ZMod p, ZMod.stdAddChar (h*x) *
    (twoFrequency x (s^2) * star (twoFrequency x (t^2)))) / (p : ℂ)

private noncomputable def sliceCoeff (U : Finset (ZMod p)) (c d : ZMod p) : ℂ :=
  normalizedDifferenceWeight U d * ZMod.stdAddChar (c*d)

private theorem slice_pair (U : Finset (ZMod p)) (c h s t : ZMod p) :
    (∑ x : ZMod p, (affineDifferenceSpectrum U (c-x) : ℂ) *
      (ZMod.stdAddChar (h*x) * (twoFrequency x (s^2) * star (twoFrequency x (t^2))))) =
      ∑ d ∈ U-U, sliceCoeff U c d * sliceCorr s t (h-d) := by
  have hp : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  let T (x d : ZMod p) := sliceCoeff U c d *
    (ZMod.stdAddChar ((h-d)*x) * (twoFrequency x (s^2) * star (twoFrequency x (t^2))))
  apply (mul_left_injective₀ hp)
  change _ * (p : ℂ) = _ * (p : ℂ)
  calc
    _ = ∑ x : ZMod p, ((affineDifferenceSpectrum U (c-x) : ℂ)*(p : ℂ)) *
          (ZMod.stdAddChar (h*x) * (twoFrequency x (s^2) * star (twoFrequency x (t^2)))) := by
      rw [sum_mul]
      exact sum_congr rfl fun _ _ => mul_right_comm _ _ _
    _ = ∑ x : ZMod p, ∑ d ∈ U-U, T x d := by
      refine sum_congr rfl fun x _ => ?_
      rw [slice_synthesis, sum_mul]
      refine sum_congr rfl fun d _ => ?_
      dsimp only [T, sliceCoeff]
      rw [show (c-x)*d = c*d + -(d*x) by ring, show (h-d)*x = h*x + -(d*x) by ring]
      simp only [AddChar.map_add_eq_mul]
      ring
    _ = ∑ d ∈ U-U, ∑ x : ZMod p, T x d := sum_comm
    _ = _ := by
      rw [sum_mul]
      refine sum_congr rfl fun d _ => ?_
      simp only [T, ← mul_sum, sliceCorr, ← mul_div_assoc, div_mul_cancel₀ _ hp]

private theorem slice_char_star (u : ZMod p) :
    star (ZMod.stdAddChar u) = ZMod.stdAddChar (-u) := by
  rw [AddChar.map_neg_eq_conj]
  rfl

private theorem slice_norm_sq (z : ℂ) : ((‖z‖^2 : ℝ) : ℂ) = z * star z := by
  rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, Complex.star_def]

set_option maxHeartbeats 800000 in
private theorem slice_energy (U S : Finset (ZMod p)) (hU : U.Nonempty) (c : ZMod p)
    (b : ZMod p → ℂ) (hb : ∀ s ∈ S, ‖b s‖ ≤ 1) (r : ZMod p → ZMod p) :
    (∑ x : ZMod p, affineDifferenceSpectrum U (c-x) *
      ‖∑ s ∈ S, b s * (ZMod.stdAddChar (r s*x) * twoFrequency x (s^2))‖^2) ≤
      ∑ s ∈ S, ∑ t ∈ S, ∑ d ∈ U-U, ‖sliceCorr s t (r s-r t-d)‖ := by
  let A (s x : ZMod p) := b s * (ZMod.stdAddChar (r s*x) * twoFrequency x (s^2))
  let F (x : ZMod p) := ∑ s ∈ S, A s x
  let E (s t x : ZMod p) := b s * star (b t) * ((affineDifferenceSpectrum U (c-x) : ℂ) *
    (ZMod.stdAddChar ((r s-r t)*x) * (twoFrequency x (s^2) * star (twoFrequency x (t^2)))))
  have hsum :
      ((∑ x : ZMod p, affineDifferenceSpectrum U (c-x) * ‖F x‖^2 : ℝ) : ℂ) =
        ∑ s ∈ S, ∑ t ∈ S, (b s * star (b t)) *
          (∑ d ∈ U-U, sliceCoeff U c d * sliceCorr s t (r s-r t-d)) := by
    calc
      _ = ∑ x : ZMod p, ∑ s ∈ S, ∑ t ∈ S, E s t x := by
        simp only [Complex.ofReal_sum, Complex.ofReal_mul, slice_norm_sq, F, star_sum]
        refine sum_congr rfl fun x _ => ?_
        rw [sum_mul_sum, mul_sum]
        refine sum_congr rfl fun s _ => ?_
        rw [mul_sum]
        refine sum_congr rfl fun t _ => ?_
        dsimp only [A, E]
        simp only [star_mul, slice_char_star]
        rw [show (r s-r t)*x = r s*x + -(r t*x) by ring, AddChar.map_add_eq_mul]
        ring
      _ = ∑ s ∈ S, ∑ x : ZMod p, ∑ t ∈ S, E s t x := sum_comm
      _ = ∑ s ∈ S, ∑ t ∈ S, ∑ x : ZMod p, E s t x := sum_congr rfl fun _ _ => sum_comm
      _ = _ := by
        refine sum_congr rfl fun s _ => sum_congr rfl fun t _ => ?_
        simp only [E, ← mul_sum, slice_pair]
  change (∑ x : ZMod p, affineDifferenceSpectrum U (c-x) * ‖F x‖^2) ≤ _
  calc
    _ ≤ ‖((∑ x : ZMod p, affineDifferenceSpectrum U (c-x) * ‖F x‖^2 : ℝ) : ℂ)‖ := by
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact le_abs_self _
    _ ≤ _ := by
      rw [hsum]
      refine (norm_sum_le _ _).trans (sum_le_sum fun s hs => ?_)
      refine (norm_sum_le _ _).trans (sum_le_sum fun t ht => ?_)
      rw [mul_sum]
      refine (norm_sum_le _ _).trans (sum_le_sum fun d _ => ?_)
      have hA : ‖b s * star (b t)‖ ≤ 1 := by
        rw [norm_mul, norm_star]
        exact (mul_le_mul (hb s hs) (hb t ht) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
      have hD : ‖sliceCoeff U c d‖ ≤ 1 := by
        rw [sliceCoeff, norm_mul,
          show ‖ZMod.stdAddChar (c*d)‖ = 1 from Circle.norm_coe _, mul_one]
        exact normalizedDifferenceWeight_norm_le_one U hU d
      rw [norm_mul, norm_mul (sliceCoeff U c d), ← mul_assoc]
      apply mul_le_of_le_one_left (norm_nonneg _)
      exact (mul_le_mul hA hD (norm_nonneg _) zero_le_one).trans_eq (one_mul _)

private theorem slice_corr_le (s t h : ZMod p) (hs : s ≠ 0) (ht : t ≠ 0) :
    ‖sliceCorr s t h‖ ≤ 3*Real.sqrt (p : ℝ) +
      (if h=0 ∧ s^2=t^2 then (p : ℝ) else 0) := by
  have hp : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_le
  have hroot : 1 ≤ Real.sqrt (p : ℝ) := Real.one_le_sqrt.mpr hp1
  by_cases hh : h=0
  · subst h
    rw [sliceCorr, wedge_zero, mul_comm (p : ℂ), mul_div_cancel_right₀ _ hp]
    by_cases he : s^2=t^2
    · simp only [he, and_self, ite_true]
      calc
        ‖(p : ℂ)-1‖ ≤ ‖(p : ℂ)‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
        _ ≤ _ := by rw [Complex.norm_natCast, norm_one]; linarith only [hroot]
    · simpa only [he, and_false, ite_false, zero_sub, norm_neg, norm_one, add_zero] using
        (show (1 : ℝ) ≤ 3*Real.sqrt (p : ℝ) by linarith only [hroot])
  · rw [sliceCorr, wedge_nonzero h (s^2) (t^2) hh (pow_ne_zero 2 hs) (pow_ne_zero 2 ht),
      mul_comm (p : ℂ), mul_div_cancel_right₀ _ hp]
    simp only [hh, false_and, ite_false, add_zero]
    have hk : ‖linearKernel (s^2/h^2) (t^2)‖ ≤ 2*Real.sqrt (p : ℝ) :=
      twoFrequency_weil _ _ (Or.inr one_ne_zero)
    calc
      _ ≤ ‖ZMod.stdAddChar (-(s^2+t^2)/h) * linearKernel (s^2/h^2) (t^2)‖ + ‖(1 : ℂ)‖ :=
        norm_sub_le _ _
      _ ≤ _ := by
        rw [norm_mul, show ‖ZMod.stdAddChar (-(s^2+t^2)/h)‖ = 1 from Circle.norm_coe _,
          one_mul, norm_one]
        linarith only [hroot, hk]

omit [NeZero p] in
private theorem slice_exception (D S : Finset (ZMod p)) (r : ZMod p → ZMod p) :
    (∑ s ∈ S, ∑ t ∈ S, ∑ d ∈ D,
      if r s-r t-d=0 ∧ s^2=t^2 then (p : ℝ) else 0) ≤ 2*(p : ℝ)*S.card := by
  have hd (s t : ZMod p) : (∑ d ∈ D, if r s-r t-d=0 ∧ s^2=t^2 then (p : ℝ) else 0) ≤
      if t ∈ ({s, -s} : Finset (ZMod p)) then (p : ℝ) else 0 := by
    by_cases he : s^2=t^2
    · have ht : t ∈ ({s, -s} : Finset (ZMod p)) := by
        simpa only [mem_insert, mem_singleton] using sq_eq_sq_iff_eq_or_eq_neg.mp he.symm
      simp only [he, and_true, sub_eq_zero, sum_ite_eq, ite_eq_left ht]
      split <;> first | exact le_rfl | positivity
    · simp only [he, and_false, ite_false, sum_const_zero]
      split <;> first | exact le_rfl | positivity
  have hcount (s : ZMod p) :
      (∑ t ∈ S, if t ∈ ({s, -s} : Finset (ZMod p)) then (p : ℝ) else 0) ≤ 2*(p : ℝ) := by
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    have hcard : (S.filter (fun t => t ∈ ({s, -s} : Finset (ZMod p)))).card ≤ 2 :=
      (card_le_card (fun _ ht => (mem_filter.mp ht).2)).trans
        ((card_insert_le _ _).trans (by simp))
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (Nat.cast_nonneg _)
  calc
    _ ≤ ∑ s ∈ S, ∑ t ∈ S, if t ∈ ({s, -s} : Finset (ZMod p)) then (p : ℝ) else 0 :=
      sum_le_sum fun s _ => sum_le_sum fun t _ => hd s t
    _ ≤ ∑ _s ∈ S, 2*(p : ℝ) := sum_le_sum fun s _ => hcount s
    _ = _ := by rw [sum_const, nsmul_eq_mul, mul_comm]

set_option maxHeartbeats 800000 in
theorem slice_orth (X S : Finset (ZMod p)) (c : ZMod p) (W : ℕ)
    (hW : 0 < W) (hWp : W < p) (hx : ∀ x ∈ X, c-x ∈ windowE p W)
    (hs : ∀ s ∈ S, s ≠ 0) (b : ZMod p → ℂ) (hb : ∀ s ∈ S, ‖b s‖ ≤ 1)
    (r : ZMod p → ZMod p) :
    (∑ x ∈ X, ‖∑ s ∈ S, b s * (ZMod.stdAddChar (r s*x) * twoFrequency x (s^2))‖^2) ≤
      1024 * ((p : ℝ)*W*S.card + p*Real.sqrt p*(S.card : ℝ)^2) := by
  let L := smoothingLength p W
  let U := fourStepWindow p L
  let D := U-U
  let F (x : ZMod p) := ∑ s ∈ S, b s * (ZMod.stdAddChar (r s*x) * twoFrequency x (s^2))
  have hWR : 0 < (W : ℝ) := Nat.cast_pos.mpr hW
  have hL : U.card = L :=
    fourStepWindow_card (smoothingLength_le_modulus p W (Fact.out : p.Prime).two_le hW)
  have hU : U.Nonempty := card_pos.mp (hL.symm ▸ smoothingLength_pos p W : 0 < U.card)
  have hrow (x : ZMod p) (hx' : x ∈ X) :
      (1 : ℝ) ≤ (32*(W : ℝ))*affineDifferenceSpectrum U (c-x) := by
    have hr := slice_spectrum_lower U L W (c-x) (smoothingLength_pos p W) hW hL
      (smoothingLength_lower p W hW) (rawRowProfile_lower hW (hx x hx'))
    rw [mul_right_comm]
    exact (div_le_iff₀ hWR).mp hr
  have hsize : (D.card : ℝ) ≤ 4*((p : ℝ)/W) := by
    have hnat : D.card ≤ 2*L := slice_window_diff_card p L
    calc
      _ ≤ 2*(L : ℝ) := by exact_mod_cast hnat
      _ ≤ 2*(2*((p : ℝ)/W)) :=
        mul_le_mul_of_nonneg_left (smoothingLength_le_two_div p W hW hWp.le) (by norm_num)
      _ = _ := by ring
  have hsum :
      (∑ s ∈ S, ∑ t ∈ S, ∑ d ∈ D, ‖sliceCorr s t (r s-r t-d)‖) ≤
        3*Real.sqrt p*(D.card : ℝ)*(S.card : ℝ)^2 + 2*(p : ℝ)*S.card := by
    calc
      _ ≤ ∑ s ∈ S, ∑ t ∈ S, ∑ d ∈ D,
          (3*Real.sqrt (p : ℝ) + (if r s-r t-d=0 ∧ s^2=t^2 then (p : ℝ) else 0)) :=
        sum_le_sum fun s hS => sum_le_sum fun t hT => sum_le_sum fun d _ =>
          slice_corr_le s t (r s-r t-d) (hs s hS) (hs t hT)
      _ ≤ _ := by
        simp only [sum_add_distrib]
        have hconst :
            (∑ _s ∈ S, ∑ _t ∈ S, ∑ _d ∈ D, 3*Real.sqrt (p : ℝ)) =
              3*Real.sqrt p*(D.card : ℝ)*(S.card : ℝ)^2 := by
          simp only [sum_const, nsmul_eq_mul]
          ring
        rw [hconst]
        exact add_le_add le_rfl (slice_exception D S r)
  have hcore : (∑ x : ZMod p, affineDifferenceSpectrum U (c-x) * ‖F x‖^2) ≤
      3*Real.sqrt p*(4*((p : ℝ)/W))*(S.card : ℝ)^2 + 2*(p : ℝ)*S.card := by
    refine ((slice_energy U S hU c b hb r).trans hsum).trans ?_
    have hk : 0 ≤ 3*Real.sqrt (p : ℝ) := by positivity
    exact add_le_add
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsize hk) (sq_nonneg _)) le_rfl
  change (∑ x ∈ X, ‖F x‖^2) ≤ _
  calc
    _ ≤ ∑ x ∈ X, (32*(W : ℝ))*(affineDifferenceSpectrum U (c-x) * ‖F x‖^2) := by
      refine sum_le_sum fun x hx' => ?_
      rw [← mul_assoc]
      exact le_mul_of_one_le_left (sq_nonneg _) (hrow x hx')
    _ ≤ ∑ x : ZMod p, (32*(W : ℝ))*(affineDifferenceSpectrum U (c-x) * ‖F x‖^2) :=
      sum_le_sum_of_subset_of_nonneg (subset_univ X) (fun x _ _ =>
        mul_nonneg (by positivity)
          (mul_nonneg (affineDifferenceSpectrum_nonneg U (c-x)) (sq_nonneg _)))
    _ ≤ (32*(W : ℝ))*(3*Real.sqrt p*(4*((p : ℝ)/W))*(S.card : ℝ)^2 + 2*(p : ℝ)*S.card) := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left hcore (by positivity)
    _ = 64*((p : ℝ)*W*S.card) + 384*(p*Real.sqrt p*(S.card : ℝ)^2) := by
      field_simp [hWR.ne']
      ring
    _ ≤ 1024*((p : ℝ)*W*S.card) + 1024*(p*Real.sqrt p*(S.card : ℝ)^2) := by
      apply add_le_add <;> exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    _ = _ := by ring

end KloostermanMoment

open Finset KloostermanProof

namespace KloostermanMoment

private theorem slice_product_loss (k L i j : ℕ) (hi : i ≤ k) (hj : j ≤ k)
    (hki : k ≤ i + L) (hkj : k ≤ j + L) : k ^ 2 ≤ i * j + 2 * k * L := by
  have hd1 : k - i ≤ L := by omega
  have hd2 : k - j ≤ L := by omega
  have h1 : (k - i) * k ≤ k * L := by
    simpa only [Nat.mul_comm] using Nat.mul_le_mul_right k hd1
  have h2 : i * (k - j) ≤ k * L := Nat.mul_le_mul hi hd2
  have he : k ^ 2 = (k - i) * k + i * (k - j) + i * j := by
    calc
      k ^ 2 = ((k - i) + i) * k := by rw [Nat.sub_add_cancel hi, pow_two]
      _ = (k - i) * k + i * ((k - j) + j) := by
        rw [Nat.add_mul, Nat.sub_add_cancel hj]
      _ = _ := by ring
  rw [show 2 * k * L = k * L + k * L by ring]
  omega

theorem slice_product {p : ℕ} [NeZero p] [Fact p.Prime]
    (P : Finset (ℕ × ℕ)) (k L : ℕ) (hL : 0 < L) (hk : 0 < k) (hk2 : k ^ 2 < p)
    (hP : ∀ z ∈ P, z.1 ∈ Icc 1 k ∧ z.2 ∈ Icc 1 k ∧ k ≤ z.1 + L ∧ k ≤ z.2 + L)
    (hc : P.card ≤ L ^ 2) (F : ZMod p → ℂ) :
    let X := P.image (fun z => ((z.1 * z.2 : ℕ) : ZMod p))
    (∀ x ∈ X, (((k ^ 2 + 1 : ℕ) : ZMod p) - x) ∈ windowE p (2 * k * L + 1)) ∧
      (∑ z ∈ P, ‖F ((z.1 * z.2 : ℕ) : ZMod p)‖) ^ 2 ≤
        (L : ℝ) ^ 2 * intervalDivisorCap (p ^ 2) * (∑ x ∈ X, ‖F x‖ ^ 2) := by
  intro X
  let f (z : ℕ × ℕ) := ((z.1 * z.2 : ℕ) : ZMod p)
  refine ⟨?_, ?_⟩
  · intro x hx
    obtain ⟨z, hz, rfl⟩ := mem_image.mp hx
    obtain ⟨h1, h2, hl1, hl2⟩ := hP z hz
    have hprod : z.1 * z.2 ≤ k ^ 2 := by
      simpa only [pow_two] using Nat.mul_le_mul (mem_Icc.mp h1).2 (mem_Icc.mp h2).2
    have hloss := slice_product_loss k L z.1 z.2 (mem_Icc.mp h1).2 (mem_Icc.mp h2).2 hl1 hl2
    refine mem_image.mpr ⟨k ^ 2 + 1 - z.1 * z.2, mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
    exact Nat.cast_sub (by omega)
  · let D := intervalDivisorCap (p ^ 2)
    have hkp : k ≤ p := by
      calc
        k = k * 1 := (Nat.mul_one k).symm
        _ ≤ k * k := Nat.mul_le_mul_left k hk
        _ ≤ p := by simpa only [pow_two] using hk2.le
    have hpp : k * k ≤ p ^ 2 := by
      simpa only [pow_two] using Nat.mul_le_mul hkp hkp
    have hmul : k * k < p := by simpa only [pow_two] using hk2
    have hcap (n : ℕ) (hn : n ∈ Icc 1 (k * k)) : n.divisors.card ≤ D :=
      le_sup (f := fun n : ℕ => n.divisors.card) (Icc_subset_Icc_right hpp hn)
    have hfiber (x : ZMod p) : (P.filter fun z => f z = x).card ≤ D := by
      have h := natIntervalProductFiber_card_le_of_cap p k k x D hcap
      rw [Nat.div_eq_of_lt hmul, zero_add, one_mul] at h
      refine (card_le_card ?_).trans h
      intro z hz
      obtain ⟨hzP, hzX⟩ := mem_filter.mp hz
      have hbox := hP z hzP
      exact mem_filter.mpr ⟨mem_product.mpr ⟨hbox.1, hbox.2.1⟩, hzX⟩
    have hmap (z : ℕ × ℕ) (hz : z ∈ P) : f z ∈ X := mem_image_of_mem _ hz
    have hsum : (∑ z ∈ P, ‖F (f z)‖ ^ 2) ≤ (D : ℝ) * ∑ x ∈ X, ‖F x‖ ^ 2 := by
      rw [← sum_fiberwise_of_maps_to' hmap (fun x => ‖F x‖ ^ 2), mul_sum]
      refine sum_le_sum fun x _ => ?_
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hfiber x) (sq_nonneg _)
    have hcR : (P.card : ℝ) ≤ (L : ℝ) ^ 2 := by exact_mod_cast hc
    change (∑ z ∈ P, ‖F (f z)‖) ^ 2 ≤ (L : ℝ) ^ 2 * (D : ℝ) * ∑ x ∈ X, ‖F x‖ ^ 2
    calc
      _ ≤ (P.card : ℝ) * ∑ z ∈ P, ‖F (f z)‖ ^ 2 := sq_sum_le_card_mul_sum_sq
      _ ≤ (L : ℝ) ^ 2 * ∑ z ∈ P, ‖F (f z)‖ ^ 2 :=
        mul_le_mul_of_nonneg_right hcR (sum_nonneg fun _ _ => sq_nonneg _)
      _ ≤ (L : ℝ) ^ 2 * ((D : ℝ) * ∑ x ∈ X, ‖F x‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hsum (pow_nonneg (Nat.cast_pos.mpr hL).le _)
      _ = _ := by rw [mul_assoc]

theorem slice_blocks (N L : ℕ) (hL : 0 < L) (g : ℕ → ℂ) :
    ‖∑ i ∈ Icc 1 N, g i‖ ≤
      ∑ j ∈ range (N / L + 1), ‖∑ i ∈ Icc (j * L + 1) (min ((j + 1) * L) N), g i‖ := by
  let f (i : ℕ) := (i - 1) / L
  have hmap (i : ℕ) (hi : i ∈ Icc 1 N) : f i ∈ range (N / L + 1) := by
    have hiN := (mem_Icc.mp hi).2
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (by omega)))
  have hblock (j : ℕ) : ((Icc 1 N).filter fun i => f i = j) =
      Icc (j * L + 1) (min ((j + 1) * L) N) := by
    ext i
    simp only [f, mem_filter, mem_Icc, le_min_iff]
    constructor
    · rintro ⟨⟨hi1, hiN⟩, he⟩
      have hlo : j * L ≤ i - 1 := (Nat.le_div_iff_mul_le hL).mp (by omega)
      have hhi : i - 1 < (j + 1) * L := (Nat.div_lt_iff_lt_mul hL).mp (by omega)
      exact ⟨by omega, by omega, hiN⟩
    · rintro ⟨hlo, hhi, hiN⟩
      have hqlo : j ≤ (i - 1) / L := (Nat.le_div_iff_mul_le hL).mpr (by omega)
      have hqhi : (i - 1) / L < j + 1 := (Nat.div_lt_iff_lt_mul hL).mpr (by omega)
      exact ⟨⟨by omega, hiN⟩, by omega⟩
  rw [← sum_fiberwise_of_maps_to hmap g]
  simp_rw [hblock]
  exact norm_sum_le _ _

end KloostermanMoment

namespace KloostermanMoment

theorem slice_sizes (p M N : ℕ) (X : ℝ)
    (hp : 1 ≤ (p : ℝ)) (hx : 1 ≤ X) (hxx : 16 ≤ X ^ 8) (hn : X ^ 16 ≤ N)
    (hnm : N ≤ M) (hnp : N ^ 2 < p)
    (hprod : (p : ℝ) ^ ((3 : ℝ) / 4) * X ^ 16 ≤ (M : ℝ) * N) :
    ∃ L : ℕ, 0 < L ∧ L ≤ N ∧ N ≤ L ^ 2 ∧ 2 * N * L + 1 < p ∧
      X ^ 8 ≤ L ∧ (L : ℝ) * X ^ 8 ≤ 2 * N ∧
      (p : ℝ) ^ ((3 : ℝ) / 4) * X ^ 8 ≤ (M : ℝ) * L ∧
      (N / L + 1) * L ≤ 2 * N := by
  let T := X ^ 8
  let B := (N : ℝ) / T
  let L := ⌈B⌉₊
  have ht16 : T ^ 2 = X ^ 16 := by dsimp only [T]; ring
  have hTpos : 0 < T := pow_pos (zero_lt_one.trans_le hx) _
  have hM0 : 0 ≤ (M : ℝ) := (Nat.cast_nonneg N).trans (by exact_mod_cast hnm)
  have hNpos : 0 < (N : ℝ) := by
    have hpow := Real.rpow_pos_of_pos (zero_lt_one.trans_le hp) ((3 : ℝ) / 4)
    have hMN := (mul_pos hpow (pow_pos (zero_lt_one.trans_le hx) 16)).trans_le hprod
    by_contra! hn0
    exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos hM0 hn0)) hMN
  have hBpos : 0 < B := div_pos hNpos hTpos
  have hBT : T ≤ B := (le_div_iff₀ hTpos).mpr (by simpa only [← pow_two, ht16] using hn)
  have hLo : B ≤ (L : ℝ) := Nat.le_ceil _
  have hHi : (L : ℝ) < B + 1 := Nat.ceil_lt_add_one hBpos.le
  have hLT : T ≤ (L : ℝ) := hBT.trans hLo
  have hLpos : 0 < L := Nat.ceil_pos.mpr hBpos
  have hLmul : (L : ℝ) * T ≤ 2 * (N : ℝ) := by
    have hB16 : 16 ≤ B := hxx.trans hBT
    calc
      _ ≤ (2 * B) * T := mul_le_mul_of_nonneg_right (by linarith only [hHi, hB16]) hTpos.le
      _ = _ := by dsimp only [B]; rw [mul_assoc, div_mul_cancel₀ _ hTpos.ne']
  have h8L : 8 * L ≤ N := by
    have h16 : (L : ℝ) * 16 ≤ (L : ℝ) * T :=
      mul_le_mul_of_nonneg_left hxx (Nat.cast_nonneg L)
    have h8 : 8 * (L : ℝ) ≤ (N : ℝ) := by linarith only [h16, hLmul]
    exact_mod_cast h8
  have hLN : L ≤ N := by omega
  have hNlow : (N : ℝ) ≤ (L : ℝ) * T := (div_le_iff₀ hTpos).mp hLo
  have hNL : N ≤ L ^ 2 := by
    have he : (N : ℝ) ≤ (L : ℝ) ^ 2 := by
      rw [pow_two]
      exact hNlow.trans (mul_le_mul_of_nonneg_left hLT (Nat.cast_nonneg L))
    exact_mod_cast he
  have hWindow : 2 * N * L + 1 < p := by
    have hmul : 2 * N * L + N ≤ N ^ 2 := by
      calc
        _ = N * (2 * L + 1) := by ring
        _ ≤ N * N := Nat.mul_le_mul_left N (by omega)
        _ = _ := (pow_two N).symm
    exact (show 2 * N * L + 1 ≤ N ^ 2 by omega).trans_lt hnp
  have hLarge : (p : ℝ) ^ ((3 : ℝ) / 4) * T ≤ (M : ℝ) * L := by
    apply le_of_mul_le_mul_right _ hTpos
    calc
      _ = (p : ℝ) ^ ((3 : ℝ) / 4) * X ^ 16 := by rw [mul_assoc, ← pow_two, ht16]
      _ ≤ (M : ℝ) * N := hprod
      _ ≤ (M : ℝ) * ((L : ℝ) * T) := mul_le_mul_of_nonneg_left hNlow hM0
      _ = _ := (mul_assoc _ _ _).symm
  have hDiv : (N / L + 1) * L ≤ 2 * N := by
    rw [Nat.add_mul, one_mul]
    have h := Nat.div_mul_le_self N L
    omega
  exact ⟨L, hLpos, hLN, hNL, hWindow, hLT, hLmul, hLarge, hDiv⟩

theorem slice_bin_count (p k L : ℕ) (hk : 0 < k) (hl : 0 < L)
    (hkL : k ≤ L ^ 2) (hlp : L ^ 2 ≤ p) :
    let R := p / L ^ 2 + 1
    (p / (k * R) + 1) * (2 * k * L + 1) ≤ 6 * L ^ 3 ∧ R * L ^ 2 ≤ 2 * p := by
  intro R
  let q := p / (k * R)
  have hRpos : 0 < R := Nat.succ_pos _
  have hRlt : p < R * L ^ 2 :=
    (Nat.div_lt_iff_lt_mul (pow_pos hl 2)).mp (Nat.lt_succ_self _)
  have hq : q * k ≤ L ^ 2 := by
    have h := calc
      (q * k) * R = q * (k * R) := Nat.mul_assoc _ _ _
      _ ≤ p := Nat.div_mul_le_self _ _
      _ ≤ R * L ^ 2 := hRlt.le
      _ = L ^ 2 * R := Nat.mul_comm _ _
    exact Nat.le_of_mul_le_mul_right h hRpos
  have hq' : (q + 1) * k ≤ 2 * L ^ 2 := by
    rw [Nat.add_mul, one_mul]
    omega
  have hB : 2 * k * L + 1 ≤ 3 * k * L := by
    have hkl : 1 ≤ k * L := Nat.mul_pos hk hl
    rw [show 2 * k * L = 2 * (k * L) by ring, show 3 * k * L = 3 * (k * L) by ring]
    omega
  constructor
  · change (q + 1) * (2 * k * L + 1) ≤ 6 * L ^ 3
    calc
      _ ≤ (q + 1) * (3 * k * L) := Nat.mul_le_mul_left _ hB
      _ = (3 * L) * ((q + 1) * k) := by ring
      _ ≤ (3 * L) * (2 * L ^ 2) := Nat.mul_le_mul_left _ hq'
      _ = _ := by ring
  · change (p / L ^ 2 + 1) * L ^ 2 ≤ 2 * p
    rw [Nat.add_mul, one_mul]
    have h := Nat.div_mul_le_self p (L ^ 2)
    omega

end KloostermanMoment

open Finset
namespace KloostermanMoment

theorem slice_root (P W t L D V : ℝ) (hp : 0≤P) (hw : 0≤W) (ht : 0≤t)
    (hl : 0≤L) (hd : 1≤D) (hv : 0≤V)
    (h : V^2 ≤ L^2 * D * (1024 * (P*W*t + P*Real.sqrt P*t^2))) :
    V ≤ 32*L*D*(Real.sqrt (P*W)*Real.sqrt t + Real.sqrt (P*Real.sqrt P)*t) := by
  have hd0 : 0≤D := zero_le_one.trans hd
  apply (pow_le_pow_iff_left₀ hv (by positivity) (by decide : (2:ℕ)≠0)).mp
  refine h.trans ?_
  have h1 : P*W*t + P*Real.sqrt P*t^2 ≤
      (Real.sqrt (P*W)*Real.sqrt t + Real.sqrt (P*Real.sqrt P)*t)^2 := by
    rw [add_sq, mul_pow, mul_pow (Real.sqrt (P*Real.sqrt P)), Real.sq_sqrt (by positivity),
      Real.sq_sqrt ht, Real.sq_sqrt (by positivity)]
    exact add_le_add_left (le_add_of_nonneg_right (by positivity)) _
  calc
    _ ≤ L^2 * D^2 * (1024 * (Real.sqrt (P*W)*Real.sqrt t + Real.sqrt (P*Real.sqrt P)*t)^2) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (le_self_pow₀ hd (by decide)) (sq_nonneg _))
        (mul_le_mul_of_nonneg_left h1 (by norm_num)) (by positivity) (by positivity)
    _ = _ := by ring

theorem slice_combine (B : ℕ) (P W J L D : ℝ)
    (hp : 0≤P) (hw : 0≤W) (hj : 0≤J) (hl : 0≤L) (hd : 0≤D)
    (hW : B*W ≤ 6*L^3)
    (t f : ℕ → ℝ) (ht : ∀ q∈range B, 0 ≤ t q)
    (hs : ∑ q∈range B, t q = J)
    (hf : ∀ q∈range B, f q ≤
      289*(32*L*D*(Real.sqrt (P*W)*Real.sqrt (t q) + Real.sqrt (P*Real.sqrt P)*t q))) :
    ∑ q∈range B, f q ≤
      10000*L*D*(Real.sqrt (6*P*L^3*J) + Real.sqrt (P*Real.sqrt P)*J) := by
  have hdiag : Real.sqrt (P*W) * (∑ q∈range B, Real.sqrt (t q)) ≤ Real.sqrt (6*P*L^3*J) := by
    have hcs : (∑ q∈range B, Real.sqrt (t q))^2 ≤ B*J := by
      refine (sq_sum_le_card_mul_sum_sq (s:=range B) (f:=fun q => Real.sqrt (t q))).trans_eq ?_
      rw [card_range, sum_congr rfl (fun q hq => Real.sq_sqrt (ht q hq)), hs]
    apply (Real.le_sqrt (by positivity) (by positivity)).mpr
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    calc
      _ ≤ P*W*(B*J) := mul_le_mul_of_nonneg_left hcs (by positivity)
      _ = P*(B*W)*J := by ring
      _ ≤ P*(6*L^3)*J := by gcongr
      _ = _ := by ring
  refine (sum_le_sum hf).trans ?_
  rw [← mul_sum, ← mul_sum, sum_add_distrib, ← mul_sum, ← mul_sum, hs, ← mul_assoc]
  apply mul_le_mul _ (add_le_add hdiag (le_refl _)) (by positivity) (by positivity)
  calc
    _ = 9248*L*D := by ring
    _ ≤ _ := by gcongr; norm_num

end KloostermanMoment

open Finset KloostermanProof
open scoped ComplexConjugate
namespace KloostermanMoment
variable {p : ℕ} [NeZero p] [Fact p.Prime]

private theorem slice_y_small (k : ℕ) (z : ℕ × ℕ) (hi : z.1 ≤ k) (hj : z.2 ≤ k) :
    ‖ZMod.stdAddChar (sliceY p z)-1‖ ≤ 8*(2*(k:ℝ))/p := by
  refine (slice_phase (p:=p) (z.1+z.2)).trans ?_
  have ht : ((z.1+z.2:ℕ):ℝ) ≤ 2*k := by exact_mod_cast (show z.1+z.2 ≤ 2*k by omega)
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ht (by positivity)) (by positivity)

private theorem slice_u_small (k L : ℕ) (z : ℕ × ℕ)
    (hi : k ≤ z.1+L) (hj : k ≤ z.2+L) :
    ‖ZMod.stdAddChar (-sliceU p k z)-1‖ ≤ 8*(L:ℝ)^2/p := by
  have he : ZMod.stdAddChar (-sliceU p k z)-1 = star (ZMod.stdAddChar (sliceU p k z)-1) := by
    rw [star_sub, star_one, AddChar.map_neg_eq_conj]
    rfl
  rw [he, norm_star]
  refine (slice_phase (p:=p) ((k-z.1)*(k-z.2))).trans ?_
  have ht : (((k-z.1)*(k-z.2):ℕ):ℝ) ≤ (L:ℝ)^2 := by
    exact_mod_cast (show (k-z.1)*(k-z.2) ≤ L^2 by
      rw [pow_two]; exact Nat.mul_le_mul (by omega) (by omega))
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ht (by positivity)) (by positivity)

private theorem slice_cost (P A C : ℝ) (hp : 0<P) (h : A*C ≤ 2*P) :
    1+A*(8*C/P) ≤ 17 := by
  rw [← mul_div_assoc]
  have h' : A*(8*C)/P ≤ 16 := (div_le_iff₀ hp).mpr (by linarith)
  linarith

set_option maxHeartbeats 850000 in
theorem slice_strip (P : Finset (ℕ × ℕ)) (S : Finset (ZMod p)) (k L R q : ℕ)
    (hk : 0<k) (hkk : k^2<p) (hr : 0<R) (hrl : R*L^2 ≤ 2*p)
    (hP : ∀ z ∈ P, z.1 ∈ Icc 1 k ∧ z.2 ∈ Icc 1 k ∧ k ≤ z.1 + L ∧ k ≤ z.2 + L)
    (hS : ∀ s∈S, sliceBin k R s = q) (b : ZMod p → ℂ)
    (B : ℝ) (hB : 0 ≤ B)
    (h : ∀ T ⊆ S, ∑ z∈P, ‖∑ s∈T, sliceLinear k R b (sliceX p z) s‖ ≤ B) :
    ∑ z∈P, ‖∑ s∈S, b s * sliceEntry z s‖ ≤ 289*B := by
  have hp : (0:ℝ) < p := Nat.cast_pos.mpr (NeZero.pos p)
  let F (z : ℕ × ℕ) (s : ZMod p) :=
    ZMod.stdAddChar ((sliceSlope k R s:ZMod p)*(-sliceU p k z)) * sliceLinear k R b (sliceX p z) s
  have hF (T : Finset (ZMod p)) (ht : T⊆S) : ∑ z∈P, ‖∑ s∈T, F z s‖ ≤ 17*B := by
    refine (slice_abel P T (sliceSlope k R) R (fun s _ => slice_slope_le _ _ hk hr s)
      (fun z => -sliceU p k z) (8*(L:ℝ)^2/p) B (by positivity) hB (fun z hz =>
        slice_u_small k L z (hP z hz).2.2.1 (hP z hz).2.2.2)
      (fun z s => sliceLinear k R b (sliceX p z) s)
      (fun U hu => h U (hu.trans ht))).trans ?_
    exact mul_le_mul_of_nonneg_right (slice_cost _ _ _ hp (by exact_mod_cast hrl)) hB
  have hk' : (k:ℝ)*(2*k) ≤ 2*p := by
    have h0 : (k:ℝ)^2 < p := by exact_mod_cast hkk
    nlinarith only [h0]
  calc
    _ = ∑ z∈P, ‖∑ s∈S, ZMod.stdAddChar ((sliceRem k R s:ZMod p)*sliceY p z) * F z s‖ := by
      refine sum_congr rfl fun z hz => ?_
      have hu := fun s hs => slice_factor k R q s (hS s hs) z (mem_Icc.mp (hP z hz).1).2
        (mem_Icc.mp (hP z hz).2.1).2 b
      rw [sum_congr rfl hu, ← mul_sum, norm_mul,
        show ‖ZMod.stdAddChar ((k:ZMod p)*(R:ZMod p)*(q:ZMod p)*sliceY p z)‖ = 1 by simp [ZMod.stdAddChar_apply],
        one_mul]
    _ ≤ (1+(k:ℝ)*(8*(2*k)/p))*(17*B) :=
      slice_abel P S (sliceRem k R) k (fun s _ => slice_rem_le _ _ hk s) (sliceY p) _
        _ (by positivity) (by positivity) (fun z hz =>
          slice_y_small k z (mem_Icc.mp (hP z hz).1).2 (mem_Icc.mp (hP z hz).2.1).2) F hF
    _ ≤ 17*(17*B) := mul_le_mul_of_nonneg_right (slice_cost _ _ _ hp hk') (by positivity)
    _ = _ := by ring

end KloostermanMoment

open Finset KloostermanProof
namespace KloostermanMoment
variable {p : ℕ} [NeZero p] [Fact p.Prime]

private theorem slice_linear_bound (P : Finset (ℕ × ℕ)) (S : Finset (ZMod p))
    (k L R : ℕ) (hk : 0<k) (hl : 0<L) (hkk : k^2<p) (hw : 2*k*L+1<p)
    (hP : ∀ z ∈ P, z.1 ∈ Icc 1 k ∧ z.2 ∈ Icc 1 k ∧ k ≤ z.1 + L ∧ k ≤ z.2 + L)
    (hc : P.card ≤ L^2) (hS : ∀ s∈S, s≠0)
    (b : ZMod p → ℂ) (hb : ∀ s∈S, ‖b s‖≤1) (D : ℝ)
    (hd : 1≤D) (hd' : (intervalDivisorCap (p^2):ℝ) ≤ D) :
    ∀ T ⊆ S, ∑ z∈P, ‖∑ s∈T, sliceLinear k R b (sliceX p z) s‖ ≤
      32*L*D*(Real.sqrt ((p:ℝ)*(↑(2*k*L+1:ℕ):ℝ))*Real.sqrt S.card +
        Real.sqrt ((p:ℝ)*Real.sqrt p)*S.card) := by
  intro T ht
  let W := 2*k*L+1
  let F (x : ZMod p) := ∑ s∈T, sliceLinear k R b x s
  let X := P.image (sliceX p)
  obtain ⟨hx, he⟩ := slice_product P k L hl hk hkk hP hc F
  have hb' (s : ZMod p) (hs : s∈T) : ‖sliceBias k R b s‖ ≤ 1 := by
    simpa [sliceBias, norm_mul, ZMod.stdAddChar_apply] using hb s (ht hs)
  have ho : ∑ x∈X, ‖F x‖^2 ≤
      1024 * ((p:ℝ)*W*T.card + p*Real.sqrt p*(T.card:ℝ)^2) :=
    slice_orth X T ((k^2+1:ℕ):ZMod p) W (Nat.succ_pos _) hw hx (fun s hs => hS s (ht hs))
      _ hb' (fun s => (sliceSlope k R s:ZMod p))
  refine slice_root p W S.card L D _ (by positivity) (by positivity) (by positivity)
    (by positivity) hd (sum_nonneg fun _ _ => norm_nonneg _) ?_
  refine he.trans (mul_le_mul (mul_le_mul_of_nonneg_left hd' (by positivity)) ?_
    (sum_nonneg fun _ _ => sq_nonneg _) (mul_nonneg (sq_nonneg _) (zero_le_one.trans hd)))
  have hcard := card_le_card ht
  exact ho.trans (by gcongr)

set_option maxHeartbeats 850000 in
theorem slice_sample (P : Finset (ℕ × ℕ)) (S : Finset (ZMod p))
    (k L : ℕ) (hk : 0<k) (hl : 0<L) (hkk : k^2<p) (hw : 2*k*L+1<p)
    (hkL : k≤L^2) (hlp : L^2≤p)
    (hP : ∀ z ∈ P, z.1 ∈ Icc 1 k ∧ z.2 ∈ Icc 1 k ∧ k ≤ z.1 + L ∧ k ≤ z.2 + L)
    (hc : P.card ≤ L^2) (hS : ∀ s∈S, s≠0)
    (b : ZMod p → ℂ) (hb : ∀ s∈S, ‖b s‖≤1) (D : ℝ)
    (hd : 1≤D) (hd' : (intervalDivisorCap (p^2):ℝ) ≤ D) :
    ∑ z∈P, ‖∑ s∈S, b s * sliceEntry z s‖ ≤
      10000*L*D*(Real.sqrt (6*(p:ℝ)*L^3*S.card) + Real.sqrt ((p:ℝ)*Real.sqrt p)*S.card) := by
  let W := 2*k*L+1
  let R := p/L^2+1
  let B := p/(k*R)+1
  let A (q : ℕ) := S.filter fun s => sliceBin k R s = q
  let f (q : ℕ) := ∑ z∈P, ‖∑ s∈A q, b s * sliceEntry z s‖
  let t (q : ℕ) : ℝ := (A q).card
  have hm (s : ZMod p) (_ : s∈S) : sliceBin k R s ∈ range B := slice_bin_mem k R s
  have hg : ∑ q∈range B, t q = (S.card:ℝ) := by
    have hh := sum_fiberwise_of_maps_to hm (fun _ => (1:ℝ))
    simpa [t, A] using hh
  have hc' := slice_bin_count p k L hk hl hkL hlp
  have hw' : (B:ℝ)*W ≤ 6*(L:ℝ)^3 := by
    exact_mod_cast (show B*W ≤ 6*L^3 from hc'.1)
  have hd0 : 0≤D := zero_le_one.trans hd
  calc
    _ ≤ ∑ q∈range B, f q := by
      unfold f
      rw [sum_comm]
      refine sum_le_sum fun z _ => ?_
      rw [← sum_fiberwise_of_maps_to hm (fun s => b s * sliceEntry z s)]
      exact norm_sum_le _ _
    _ ≤ _ := by
      refine slice_combine B p W S.card L D (by positivity) (by positivity) (by positivity)
        (by positivity) hd0 hw' t f (fun _ _ => Nat.cast_nonneg _) hg ?_
      intro q _
      have hq : A q ⊆ S := filter_subset _ _
      exact slice_strip P (A q) k L R q hk hkk (Nat.succ_pos _) hc'.2 hP
        (fun s hs => (mem_filter.mp hs).2) b _ (by unfold t; positivity)
        (slice_linear_bound P (A q) k L R hk hl hkk hw hP hc (fun s hs => hS s (hq hs))
          b (fun s hs => hb s (hq hs)) D hd hd')

end KloostermanMoment

end
