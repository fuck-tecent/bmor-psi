import Conjectures.Cuts.Refute20a9f61063251284452456cd.Project
import Conjectures.Cuts.Refute20a9f61063251284452456cd.Frequency
import Conjectures.Cuts.Refute4a5278a7b958e007b210328e.TargetScale

open Filter Set Real
open scoped Topology

noncomputable section
namespace Shift20
open Shift18

private theorem tune_V {G : ℂ → ℂ} {C δ : ℝ}
    (hD : ∀ z : ℂ, 10 ≤ z.re → |z.im| ≤ 1/4 →
      ‖deriv (SM23.th G) z - ((Real.log (z.re/(2*π))/2:ℝ):ℂ)‖ ≤ C/z.re)
    (hδ : 0 < δ) {K : ℕ} (hk : 10 ≤ (K:ℝ)) (hk' : (C+1)/δ ≤ (K:ℝ))
    (hC : 0 < C) {c : ℝ} (hc : base K ≤ c) (hc' : c ≤ base K + a*K) :
    |V G c - Real.log K| ≤ δ := by
  have hkp : 0 < (K:ℝ) := by linarith
  have hcK : (K:ℝ) ≤ c := by unfold base at hc; nlinarith [Real.pi_gt_three]
  have hc0 : 0 < c := by linarith
  have h := hD (c:ℂ) (by simp; linarith) (by norm_num)
  have h₁ := (Complex.abs_re_le_norm _).trans h
  simp only [Complex.sub_re, Complex.ofReal_re] at h₁
  have hr : C / c ≤ C / K := div_le_div_of_nonneg_left hC.le hkp hcK
  have hp : 0 < 2*π := by positivity
  have hB : 0 < base K := by unfold base; positivity
  have he : Real.log (c/(2*π)) - 2*Real.log K = Real.log (c/base K) := by
    unfold base
    rw [show c/(2*π*(K:ℝ)^2) = (c/(2*π))/(K:ℝ)^2 by ring,
      Real.log_div (div_pos hc0 hp).ne' (pow_pos hkp 2).ne',Real.log_pow]
    norm_num
  have h₂ : 0 ≤ Real.log (c/base K) := Real.log_nonneg ((one_le_div hB).mpr hc)
  have h₃ : Real.log (c/base K) ≤ 1/(K:ℝ) := by
    refine (Real.log_le_sub_one_of_pos (div_pos hc0 hB)).trans ?_
    rw [div_sub_one hB.ne']
    apply (div_le_div_iff₀ hB hkp).mpr
    have ha : a ≤ 2*π := by linarith [a_bounds.2, Real.pi_gt_three]
    have h₄ : c - base K ≤ 2*π*K :=
      (sub_le_iff_le_add'.mpr hc').trans (mul_le_mul_of_nonneg_right ha hkp.le)
    unfold base at *
    linarith only [mul_le_mul_of_nonneg_right h₄ hkp.le]
  have h₄ : C/(K:ℝ) + 1/(K:ℝ) ≤ δ := by
    rw [← add_div,div_le_iff₀ hkp]
    linarith [(div_le_iff₀ hδ).mp hk']
  unfold V
  rw [abs_le] at h₁ ⊢
  constructor <;> linarith [one_div_pos.mpr hkp]


theorem projection_window (G : ℂ → ℂ) (hG : SM23.IsLogGamma G) :
    ∃ d A B : ℝ, 0 < d ∧ 615/100 ≤ A ∧ A < B ∧ B ≤ 624/100 ∧
      ∀ᶠ K : ℕ in atTop, ∀ c y : ℝ,
        base K+(49/10)*(K:ℝ) ≤ c → c ≤ base K+(494/100)*(K:ℝ) →
        -B*(K:ℝ) ≤ y → y ≤ -A*(K:ℝ) →
        stripe G K y ≤ (Real.log K)^4 → Projected G K c y d := by
  let k₀ : ℝ := 31/5
  let u : ℝ := Real.log ((2*π)/k₀)-11/10
  obtain ⟨d,hd,hproj⟩ := projection G hG u (by simpa only [u,k₀] using chosen_frequency)
  let δ := min (1/100) (d/10)
  have hδ : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ₁ : δ ≤ 1/100 := min_le_left _ _
  have hδ₂ : δ ≤ d/10 := min_le_right _ _
  refine ⟨d, k₀-δ, k₀+δ, hd, by dsimp [k₀]; linarith,
    by linarith, by dsimp [k₀]; linarith, ?_⟩
  obtain ⟨C,hC,hD⟩ := theta_deriv hG
  have hCast := tendsto_natCast_atTop_atTop (R := ℝ)
  have hLog := Real.tendsto_log_atTop.comp hCast
  filter_upwards [hproj, Shift18.large_scale G hG,
    hCast.eventually_ge_atTop (10:ℝ),
    hCast.eventually_ge_atTop ((C+1)/δ),
    hLog.eventually_ge_atTop (1:ℝ)] with K H hscale hK hKδ hlog
  intro c y hc hc' hy hy' hstripe
  change 1 ≤ Real.log (K:ℝ) at hlog
  have hK0 : 0 < (K:ℝ) := by linarith
  have hyl : -(624/100:ℝ)*(K:ℝ) ≤ y := by
    have h₁ : k₀+δ ≤ (624/100:ℝ) := by dsimp [k₀]; linarith
    exact (mul_le_mul_of_nonneg_right (neg_le_neg h₁) hK0.le).trans hy
  have hyr : y ≤ -(615/100:ℝ)*(K:ℝ) := by
    have h₁ : (615/100:ℝ) ≤ k₀-δ := by dsimp [k₀]; linarith
    exact hy'.trans (mul_le_mul_of_nonneg_right (neg_le_neg h₁) hK0.le)
  have hB : Real.log K/3 ≤ Real.log K - b y := by
    rw [← b_neg y]
    have h₁ : 0 < -y/(2*π) := div_pos (by linarith) (by positivity)
    have h₂ : -y/(2*π) ≤ K := by
      apply (div_le_iff₀ (by positivity)).2
      have hv := mul_le_mul_of_nonneg_right Real.pi_gt_d2.le hK0.le
      nlinarith only [hyl,hv,hK0.le]
    unfold b
    linarith [Real.log_le_log h₁ h₂]
  have hv := tune_V hD hδ hK hKδ hC
    (c := base K+a*K/2) (by linarith [mul_pos a_pos hK0])
    (by linarith [mul_pos a_pos hK0])
  have hL : |l G K - (2*Real.log K + 11/5)| ≤ 2*δ := by
    have he : l G K - (2*Real.log K + 11/5) = 2*(V G (base K+a*K/2)-Real.log K) := by
      unfold l V base
      ring
    rw [he, abs_mul, abs_of_nonneg (by norm_num : (0:ℝ)≤2)]
    gcongr
  let w := -y/(K:ℝ)
  have hw₁ : k₀-δ ≤ w := (le_div_iff₀ hK0).2 (by linarith only [hy'])
  have hw₂ : w ≤ k₀+δ := (div_le_iff₀ hK0).2 (by linarith only [hy])
  have hw0 : 0 < w := by dsimp [k₀] at *; linarith
  have hwlog : |Real.log w - Real.log k₀| ≤ δ := by
    have hk₀ : 1 ≤ k₀ := by norm_num [k₀]
    have hw' : 1 ≤ w := by dsimp [k₀] at hw₁; linarith
    have h₁ := Real.log_le_sub_one_of_pos (div_pos hw0 (by linarith : 0 < k₀))
    have h₂ := Real.log_le_sub_one_of_pos (div_pos (by linarith : 0 < k₀) hw0)
    rw [Real.log_div hw0.ne' (by linarith : k₀ ≠ 0), div_sub_one (by linarith : k₀ ≠ 0)] at h₁
    rw [Real.log_div (by linarith : k₀ ≠ 0) hw0.ne', div_sub_one hw0.ne'] at h₂
    rw [abs_le]
    constructor
    · have ht : (k₀-w)/w ≤ δ := (div_le_iff₀ hw0).2 (by
        nlinarith only [hw₁, mul_le_mul_of_nonneg_left hw' hδ.le])
      linarith
    · refine h₁.trans ((div_le_iff₀ (by linarith : 0 < k₀)).2 ?_)
      nlinarith only [hw₂, mul_le_mul_of_nonneg_left hk₀ hδ.le]
  have he : l G K - 4*(Real.log K-b y)+2*u =
      (l G K - (2*Real.log K+11/5)) + 2*(Real.log w - Real.log k₀) := by
    rw [← b_neg y]
    unfold b u w
    have hy0 : 0 < -y := by linarith
    have hp : 0 < 2*π := by positivity
    rw [Real.log_div hy0.ne' hp.ne', Real.log_div hy0.ne' hK0.ne',
      Real.log_div hp.ne' (by norm_num [k₀])]
    ring
  have hcond : |l G K - 4*(Real.log K-b y)+2*u| ≤ d := by
    rw [he]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    linarith
  exact H c y hc (by simpa only [show (494/100:ℝ)=247/50 by norm_num] using hc') hyl hyr hB
    hscale.2.2.2.2.1 hscale.2.2.2.2.2.1 hcond hstripe

end Shift20
