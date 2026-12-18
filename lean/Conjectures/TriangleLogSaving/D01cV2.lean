import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FunProp

open MeasureTheory Set
open scoped Interval


namespace D01cEstimate

theorem ends {ψ : ℝ → ℝ} (hψ : Continuous ψ)
    (h : ∀ x : ℝ, x < 1 ∨ 2 < x → ψ x = 0) : ψ 1 = 0 ∧ ψ 2 = 0 := by
  have h1 : Set.EqOn ψ (fun _ => 0) (Set.Iio (1:ℝ)) := fun x hx => h x (.inl hx)
  have h2 : Set.EqOn ψ (fun _ => 0) (Set.Ioi (2:ℝ)) := fun x hx => h x (.inr hx)
  exact ⟨h1.closure hψ continuous_const (by simp), h2.closure hψ continuous_const (by simp)⟩

theorem endsDeriv {ψ : ℝ → ℝ} (hψ : Continuous (deriv ψ))
    (h : ∀ x : ℝ, x < 1 ∨ 2 < x → ψ x = 0) : deriv ψ 1 = 0 ∧ deriv ψ 2 = 0 := by
  apply ends hψ
  intro x hx
  have he : ψ =ᶠ[nhds x] (0 : ℝ → ℝ) := by
    rcases hx with hx | hx
    · filter_upwards [gt_mem_nhds hx] with y hy using h y (.inl hy)
    · filter_upwards [lt_mem_nhds hx] with y hy using h y (.inr hy)
  rw [he.deriv_eq, deriv_zero]
  rfl

noncomputable def wave (ψ : ℝ → ℝ) (Y c d u : ℝ) : ℝ :=
  ψ (Real.log u / Real.log Y) * Real.cos (d * Real.log (c * u)) / u

theorem waveInt {ψ : ℝ → ℝ} (hψ : Continuous ψ)
    {Y c : ℝ} (hY : 2 ≤ Y) (hc : 0 < c) (d : ℝ) :
    IntervalIntegrable (wave ψ Y c d) volume Y (Y^2) := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le (show Y ≤ Y^2 by nlinarith)]
  intro u hu
  have hu0 : 0 < u := by linarith [hu.1]
  have hc0 := mul_pos hc hu0
  have hlog := Real.continuousAt_log hu0.ne'
  have hcLog := (Real.continuousAt_log hc0.ne').comp
    (show ContinuousAt (fun x => c * x) u from continuousAt_const.mul continuousAt_id)
  exact (((hψ.continuousAt.comp (hlog.div_const (Real.log Y))).mul
    (Real.continuous_cos.continuousAt.comp (continuousAt_const.mul hcLog))).div
    continuousAt_id hu0.ne').continuousWithinAt

theorem waveBound {ψ : ℝ → ℝ} (hψ : Continuous ψ) {B : ℝ}
    (hB : ∀ x ∈ Set.Icc (1 : ℝ) 2, |ψ x| ≤ B)
    {Y c : ℝ} (hY : 2 ≤ Y) (hc : 0 < c) (d : ℝ) :
    |∫ u in Y..Y^2, wave ψ Y c d u| ≤ B * Real.log Y := by
  have hy : 0 < Y := by linarith
  have hyy : Y ≤ Y^2 := by nlinarith
  have hL := Real.log_pos (show 1 < Y by linarith)
  have hi : IntervalIntegrable (fun u : ℝ => u⁻¹) volume Y (Y^2) := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hyy]
    intro u hu
    exact (continuousAt_id.inv₀ (hy.trans_le hu.1).ne').continuousWithinAt
  apply (intervalIntegral.abs_integral_le_integral_abs hyy).trans
  refine (intervalIntegral.integral_mono_on hyy (waveInt hψ hY hc d).abs
    (hi.const_mul B) ?_).trans ?_
  · intro u hu
    have h0 : 0 < u := hy.trans_le hu.1
    have hhi := Real.log_le_log h0 hu.2
    rw [Real.log_pow, Nat.cast_ofNat] at hhi
    have hmem : Real.log u / Real.log Y ∈ Set.Icc (1:ℝ) 2 :=
      ⟨(le_div_iff₀ hL).2 (by simpa using Real.log_le_log hy hu.1), (div_le_iff₀ hL).2 hhi⟩
    unfold wave
    rw [abs_div, abs_of_pos h0, abs_mul, ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_right ((mul_le_of_le_one_right (abs_nonneg _)
      (Real.abs_cos_le_one _)).trans (hB _ hmem)) h0.le
  · rw [intervalIntegral.integral_const_mul, integral_inv_of_pos hy (sq_pos_of_pos hy),
        sq, mul_div_cancel_right₀ _ hy.ne']


theorem waveEq {φ : ℝ → ℝ} (hf : Differentiable ℝ φ)
    (hg : Differentiable ℝ (deriv φ)) (hh : Continuous (deriv (deriv φ)))
    (hz : ∀ x : ℝ, x < 1 ∨ 2 < x → φ x = 0)
    {Y c : ℝ} (hY : 2 ≤ Y) (hc : 0 < c) (d : ℝ) :
    (d * Real.log Y)^2 * (∫ u in Y..Y^2, wave φ Y c d u) =
      -(∫ u in Y..Y^2, wave (deriv (deriv φ)) Y c d u) := by
  let L := Real.log Y
  let t (u : ℝ) := Real.log u / L
  let θ (u : ℝ) := d * Real.log (c * u)
  let H (u : ℝ) := L * (deriv φ (t u) * Real.cos (θ u) +
    d * L * φ (t u) * Real.sin (θ u))
  have hL : 0 < L := Real.log_pos (by linarith)
  have hYY : Y ≤ Y^2 := by nlinarith
  have hder : ∀ x ∈ Set.uIcc Y (Y^2), HasDerivAt H
      ((d * L)^2 * wave φ Y c d x + wave (deriv (deriv φ)) Y c d x) x := by
    rw [uIcc_of_le hYY]
    intro x hx
    have hx0 : 0 < x := by linarith [hx.1]
    have ht : HasDerivAt t (x⁻¹ / L) x := (Real.hasDerivAt_log hx0.ne').div_const L
    have hθ : HasDerivAt θ (d * ((c * 1) / (c * x))) x :=
      (((hasDerivAt_id' x).const_mul c).log (mul_pos hc hx0).ne').const_mul d
    have h1 := (hg (t x)).hasDerivAt.comp x ht
    have h2 := (hf (t x)).hasDerivAt.comp x ht
    have he := ((h1.mul hθ.cos).add ((h2.const_mul (d * L)).mul hθ.sin)).const_mul L
    convert he using 1
    all_goals first | rfl | (simp only [wave, θ, t, L, Function.comp_apply]; field_simp [show Real.log Y ≠ 0 from hL.ne']; ring)
  have hInt := intervalIntegral.integral_eq_sub_of_hasDerivAt hder
    (((waveInt hf.continuous hY hc d).const_mul ((d * L)^2)).add (waveInt hh hY hc d))
  have h1 := ends hf.continuous hz
  have h2 := endsDeriv hg.continuous hz
  have tY : t Y = 1 := div_self hL.ne'
  have tYY : t (Y^2) = 2 := by
    dsimp [t, L]
    rw [Real.log_pow, Nat.cast_ofNat, mul_div_cancel_right₀ _ hL.ne']
  have h0 : H (Y^2) - H Y = 0 := by
    simp [H, tY, tYY, h1.1, h1.2, h2.1, h2.2]
  rw [h0, intervalIntegral.integral_add
    ((waveInt hf.continuous hY hc d).const_mul ((d * L)^2)) (waveInt hh hY hc d),
    intervalIntegral.integral_const_mul] at hInt
  exact eq_neg_of_add_eq_zero_left hInt

theorem waveControl (φ : ℝ → ℝ) (hf : ∀ order : ℕ, ContDiff ℝ order φ)
    (hz : ∀ x : ℝ, x < 1 ∨ 2 < x → φ x = 0)
    (hb : ∀ x : ℝ, 0 ≤ φ x ∧ φ x ≤ 1) :
    ∃ B : ℝ, 0 < B ∧ ∀ Y c d : ℝ, 2 ≤ Y → 0 < c →
    let I := |∫ u in Y..Y^2, wave φ Y c d u|
    I ≤ B * Real.log Y ∧ (|d| * Real.log Y)^2 * I ≤ B * Real.log Y := by
  have h2 := hf (1 + 1)
  rw [Nat.cast_add, Nat.cast_one] at h2
  obtain ⟨hfd, _, hg⟩ := contDiff_succ_iff_deriv.mp h2
  have hgd := hg.differentiable one_ne_zero
  have hh := hg.continuous_deriv le_rfl
  obtain ⟨b, hbound⟩ := (isCompact_Icc (a := (1:ℝ)) (b := 2)).exists_bound_of_continuousOn hh.continuousOn
  refine ⟨max 1 b, lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
  intro Y c d hY hc
  constructor
  · apply waveBound hfd.continuous _ hY hc
    intro x _
    rw [abs_of_nonneg (hb x).1]
    exact (hb x).2.trans (le_max_left _ _)
  · have he := congrArg (fun r : ℝ => |r|) (waveEq hfd hgd hh hz hY hc d)
    rw [abs_mul, abs_of_nonneg (sq_nonneg _), abs_neg] at he
    rw [mul_pow, sq_abs, ← mul_pow, he]
    apply waveBound hh _ hY hc
    intro x hx
    rw [← Real.norm_eq_abs]
    exact (hbound x hx).trans (le_max_right _ _)

end D01cEstimate

namespace D01cEstimate

theorem wave_sum {ι : Type} (s : Finset ι) (q w : ι → ℝ) (A C : ℝ)
    (hA : 0 ≤ A) (hC : 0 ≤ C)
    (hcount : ∀ D : ℝ, 0 < D → ((s.filter (fun i => q i ≤ D)).card : ℝ) ≤ A * (1 + 8 * D))
    (hb : ∀ i ∈ s, w i ≤ C) (hd : ∀ i ∈ s, (q i)^2 * w i ≤ C) :
    ∑ i ∈ s, w i ≤ 45 * A * C := by
  classical
  have aux : ∀ m : ℕ, ∀ u : Finset ι, u ⊆ s → (∀ i ∈ u, q i ≤ (2:ℝ)^m) →
      ∑ i ∈ u, w i ≤ 45*A*C - (36*A*C)/(2:ℝ)^m := by
    intro m
    induction m with
    | zero =>
      intro u hu hq
      have hsub : u ⊆ s.filter (fun i => q i ≤ 1) := by
        intro i hi
        exact Finset.mem_filter.mpr ⟨hu hi, by simpa using hq i hi⟩
      have hcnt : (u.card:ℝ) ≤ A*(1+8*1) :=
        (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans (hcount 1 one_pos)
      calc
        ∑ i ∈ u, w i ≤ ∑ _i ∈ u, C := Finset.sum_le_sum fun i hi => hb i (hu hi)
        _ = (u.card:ℝ)*C := by simp
        _ ≤ A*(1+8*1)*C := mul_le_mul_of_nonneg_right hcnt hC
        _ = _ := by ring
    | succ m ih =>
      intro u hu hq
      let R : ℝ := 2^m
      have hR : 1 ≤ R := one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)
      have hRp : 0 < R := zero_lt_one.trans_le hR
      let v := u.filter (fun i => ¬ q i ≤ R)
      have hsub : v ⊆ s.filter (fun i => q i ≤ 2^(m+1)) := by
        intro i hi
        have hiu := (Finset.mem_filter.mp hi).1
        exact Finset.mem_filter.mpr ⟨hu hiu, hq i hiu⟩
      have hcnt : (v.card:ℝ) ≤ A*(18*R) := by
        refine (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans
          ((hcount _ (by positivity)).trans (mul_le_mul_of_nonneg_left ?_ hA))
        rw [pow_succ]
        change 1 + 8 * (R * 2) ≤ 18 * R
        linarith
      have hw : ∀ i ∈ v, w i ≤ C/R^2 := by
        intro i hi
        obtain ⟨hiu, hqi⟩ := Finset.mem_filter.mp hi
        by_cases hn : 0 ≤ w i
        · apply (le_div_iff₀ (by positivity : 0 < R^2)).mpr
          rw [mul_comm]
          exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hRp.le
            (le_of_not_ge hqi) 2) hn).trans (hd i (hu hiu))
        · exact (le_of_not_ge hn).trans (by positivity)
      have hv : ∑ i ∈ v, w i ≤ 18*A*C/R := by
        calc
          ∑ i ∈ v, w i ≤ ∑ _i ∈ v, C/R^2 := Finset.sum_le_sum hw
          _ = (v.card:ℝ)*(C/R^2) := by simp
          _ ≤ A*(18*R)*(C/R^2) := mul_le_mul_of_nonneg_right hcnt (by positivity)
          _ = _ := by field_simp
      have ht := ih (u.filter (fun i => q i ≤ R))
        (fun _ hi => hu (Finset.mem_filter.mp hi).1) (fun _ hi => (Finset.mem_filter.mp hi).2)
      rw [← Finset.sum_filter_add_sum_filter_not u (fun i => q i ≤ R)]
      refine (add_le_add ht hv).trans_eq ?_
      rw [pow_succ]
      change 45*A*C - 36*A*C/R + 18*A*C/R = 45*A*C - 36*A*C/(R*2)
      field_simp
      ring
  by_cases hs : s.Nonempty
  · obtain ⟨i, hi, hmax⟩ := s.exists_max_image q hs
    obtain ⟨m, hpow⟩ := pow_unbounded_of_one_lt (q i) (by norm_num : (1:ℝ) < 2)
    exact (aux m s (Finset.Subset.refl _) (fun j hj => (hmax j hj).trans hpow.le)).trans
      (sub_le_self _ (by positivity))
  · rw [Finset.not_nonempty_iff_eq_empty.mp hs, Finset.sum_empty]
    positivity


theorem wave_count {ι : Type} (s : Finset ι) (d : ι → ℝ) (Y t A : ℝ)
    (hY : 2 ≤ Y) (ht : 2 ≤ t) (htY : t ≤ 16 * Y^4) (hA : 0 ≤ A)
    (hcount : ∀ D : ℝ, 0 < D →
      ((s.filter (fun i => |d i| ≤ D)).card : ℝ) ≤ A * (1 + D * Real.log t)) :
    ∀ D : ℝ, 0 < D →
      ((s.filter (fun i => |d i| * Real.log Y ≤ D)).card : ℝ) ≤ A * (1 + 8 * D) := by
  intro D hD
  have hy : 0 < Y := by linarith
  have hylog : 0 < Real.log Y := Real.log_pos (by linarith)
  have hle : Real.log t ≤ 8 * Real.log Y := by
    calc
      Real.log t ≤ Real.log (Y^8) := by
        apply Real.log_le_log (by linarith : 0 < t)
        refine htY.trans ?_
        have h4 : 16 ≤ Y^4 := by
          simpa only [show (2:ℝ)^4 = 16 by norm_num] using pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) hY 4
        rw [show (8:ℕ) = 4+4 from rfl, pow_add]
        exact mul_le_mul_of_nonneg_right h4 (by positivity)
      _ = _ := by rw [Real.log_pow]; norm_num
  have hs : s.filter (fun i => |d i| * Real.log Y ≤ D) ⊆
      s.filter (fun i => |d i| ≤ D / Real.log Y) := by
    intro i hi
    obtain ⟨hi, h⟩ := Finset.mem_filter.mp hi
    exact Finset.mem_filter.mpr ⟨hi, (le_div_iff₀ hylog).mpr h⟩
  refine (Nat.cast_le.mpr (Finset.card_le_card hs)).trans
    ((hcount _ (by positivity)).trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) hA))
  calc
    D / Real.log Y * Real.log t ≤ D / Real.log Y * (8*Real.log Y) :=
      mul_le_mul_of_nonneg_left hle (by positivity)
    _ = 8*D := by field_simp


end D01cEstimate
open D01cEstimate

theorem Conjectures.TriangleLogSaving.D01cV2 :
∀ (φ : ℝ → ℝ),
  (∀ order : ℕ, ContDiff ℝ order φ) →
  (∀ x : ℝ, x < 1 ∨ 2 < x → φ x = 0) →
  (∀ x : ℝ, 0 ≤ φ x ∧ φ x ≤ 1) →
  ∃ C : ℝ, 0 < C ∧
    ∀ (Y t c A : ℝ) (n : ℕ) (γ : Fin n → ℝ),
      2 ≤ Y → 2 ≤ t → t ≤ 16 * Y ^ 4 → 0 < c → 0 ≤ A →
      (∀ D : ℝ, 0 < D →
        (((Finset.univ ×ˢ Finset.univ).filter
          (fun p : Fin n × Fin n => |γ p.1 - γ p.2| ≤ D)).card : ℝ)
          ≤ A * (1 + D * Real.log t)) →
      let w : ℝ → ℝ := fun d => 4 / (4 + d ^ 2)
      let F : ℝ → ℝ := fun u =>
        ∑ j : Fin n, ∑ k : Fin n,
          (w (γ j - γ k) : ℂ).re *
            (Complex.exp (Complex.I * ((γ j - γ k : ℝ) : ℂ) * (Real.log (c * u) : ℂ))).re
      |∫ u in Y..(Y ^ 2), φ (Real.log u / Real.log Y) * F u / u|
        ≤ C * A * Real.log Y := by
  intro φ hf hz hb
  obtain ⟨B, hB, hctrl⟩ := waveControl φ hf hz hb
  refine ⟨45 * B, by positivity, ?_⟩
  intro Y t c A n γ hY ht htY hc hA hcount w F
  let s : Finset (Fin n × Fin n) := Finset.univ ×ˢ Finset.univ
  let d : Fin n × Fin n → ℝ := fun p => γ p.1 - γ p.2
  let I : Fin n × Fin n → ℝ := fun p => ∫ u in Y..Y^2, wave φ Y c (d p) u
  have hlog : 0 < Real.log Y := Real.log_pos (by linarith)
  have hsum : ∑ p ∈ s, |I p| ≤ 45 * A * (B * Real.log Y) :=
    wave_sum s (fun p => |d p| * Real.log Y) (fun p => |I p|) A (B * Real.log Y)
      hA (by positivity) (wave_count s d Y t A hY ht htY hA hcount)
      (fun p _ => (hctrl Y c (d p) hY hc).1)
      (fun p _ => (hctrl Y c (d p) hY hc).2)
  have he : ∀ a b : ℝ,
      (Complex.exp (Complex.I * (a:ℂ) * (b:ℂ))).re = Real.cos (a*b) := by
    intro a b
    rw [show Complex.I * (a:ℂ) * (b:ℂ) = ((a*b:ℝ):ℂ) * Complex.I by push_cast; ring,
      Complex.exp_ofReal_mul_I_re]
  have hsplit : (∫ u in Y..Y^2, φ (Real.log u / Real.log Y) * F u / u) =
      ∑ p ∈ s, w (d p) * I p := by
    calc
      _ = ∫ u in Y..Y^2, ∑ p ∈ s, w (d p) * wave φ Y c (d p) u := by
        apply intervalIntegral.integral_congr
        intro u _
        dsimp only [F, s]
        rw [Finset.sum_product, Finset.mul_sum, Finset.sum_div]
        apply Finset.sum_congr rfl
        intro j _
        rw [Finset.mul_sum, Finset.sum_div]
        apply Finset.sum_congr rfl
        intro k _
        dsimp only [d, wave]
        rw [he, Complex.ofReal_re]
        ring
      _ = _ := by
        rw [intervalIntegral.integral_finsetSum (f := fun p u => w (d p) * wave φ Y c (d p) u)
          (fun p _ => (waveInt (hf 0).continuous hY hc (d p)).const_mul _)]
        apply Finset.sum_congr rfl
        intro p _
        exact intervalIntegral.integral_const_mul _ _
  rw [hsplit]
  calc
    _ ≤ ∑ p ∈ s, |w (d p) * I p| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ p ∈ s, |I p| := by
      apply Finset.sum_le_sum
      intro p _
      have hw0 : 0 ≤ w (d p) := by dsimp only [w]; positivity
      have hw1 : w (d p) ≤ 1 := by
        dsimp only [w]
        apply (div_le_iff₀ (by positivity : 0 < 4 + d p ^ 2)).mpr
        linarith [sq_nonneg (d p)]
      rw [abs_mul, abs_of_nonneg hw0]
      exact mul_le_of_le_one_left (abs_nonneg _) hw1
    _ ≤ 45 * A * (B * Real.log Y) := hsum
    _ = _ := by ring
