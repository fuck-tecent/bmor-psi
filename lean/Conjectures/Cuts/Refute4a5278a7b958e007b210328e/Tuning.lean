import Conjectures.Cuts.Refute4a5278a7b958e007b210328e.Orbit
import Conjectures.Cuts.Refute4a5278a7b958e007b210328e.Phase

open Real Set Filter

noncomputable section
namespace Shift18

private theorem tune_exp {u : ℝ} (hu : 10 ≤ u) :
    101 ≤ Real.exp (u+11/10)/(2*π) := by
  have h₁ : 2 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
  have ht := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) h₁ 10
  rw [←Real.exp_nat_mul] at ht
  norm_num at ht
  have h := Real.exp_le_exp.mpr (show (10:ℝ) ≤ u+11/10 by linarith)
  apply (le_div_iff₀ (by positivity)).mpr
  linarith [Real.pi_lt_four]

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

private theorem tune_y {N K B y u δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1/10)
    (hN : 1/δ ≤ N) (hNK : N ≤ K)
    (hB : B = Real.exp (u+11/10)/(2*π)) (hB' : 0 < B)
    (hk : K ≤ B*N) (hk' : B*N ≤ K+1) (hy : |y-N| ≤ δ*N) :
    |2*b y - (Real.log K-u-11/10)| ≤ 3*δ := by
  have hn : 0 < N := lt_of_lt_of_le (by positivity) hN
  have hk0 : 0 < K := hn.trans_le hNK
  have hkn : 1 ≤ δ*K := by linarith [(div_le_iff₀ hδ).mp (hN.trans hNK)]
  obtain ⟨hy₁,hy₂⟩ := abs_le.mp hy
  have hy' : N/2 ≤ y := by nlinarith
  have hy0 : 0 < y := by linarith
  have hy₃ := Real.log_le_sub_one_of_pos (div_pos hy0 hn)
  have hy₄ := Real.log_le_sub_one_of_pos (div_pos hn hy0)
  rw [Real.log_div hy0.ne' hn.ne', div_sub_one hn.ne'] at hy₃
  rw [Real.log_div hn.ne' hy0.ne', div_sub_one hy0.ne'] at hy₄
  have hl : Real.log y - Real.log N ≤ δ := hy₃.trans ((div_le_iff₀ hn).mpr hy₂)
  have hg : Real.log N - Real.log y ≤ 2*δ :=
    hy₄.trans ((div_le_iff₀ hy0).mpr (by nlinarith))
  have hb : 0 < B*N := by positivity
  have hs := Real.log_le_sub_one_of_pos (div_pos hb hk0)
  rw [Real.log_div hb.ne' hk0.ne', div_sub_one hk0.ne'] at hs
  have h₀ : Real.log (B*N) - Real.log K ≤ δ :=
    hs.trans ((div_le_iff₀ hk0).mpr (by linarith))
  have h₁ := Real.log_le_log hk0 hk
  have he : Real.log (B*N) = u+11/10-Real.log (2*π)+Real.log N := by
    rw [Real.log_mul hB'.ne' hn.ne', hB, Real.log_div (by positivity) (by positivity), Real.log_exp]
  unfold b
  rw [Real.log_div hy0.ne' (by positivity),abs_le]
  constructor <;> linarith

theorem tuning (G : ℂ → ℂ) (hG : SM23.IsLogGamma G) (u : ℝ) (hu : 10 ≤ u)
    (ε : ℝ) (he : 0 < ε) :
    ∃ d B δ : ℝ, 0 < d ∧ 1 ≤ B ∧ 0 < δ ∧ δ ≤ 1 ∧ ∀ᶠ N : ℕ in atTop,
      let K := scale N u
      100*N ≤ K ∧ (K:ℝ) ≤ B*N ∧ Real.log K ≤ l G K ∧ l G K ≤ 3*Real.log K ∧
        ∀ y c : ℝ, |y-N| ≤ δ*N → base K ≤ c → c ≤ base K + (K:ℝ)/10 →
        d*K ≤ y ∧ y ≤ K ∧ Real.log K/3 ≤ Real.log K - b y ∧
        |l G K - 4*(Real.log K - b y) + 2*u| ≤ ε ∧
        ∀ m ∈ Finset.Icc (2:ℕ) 4, |code G K c y m - scaleFreq K u m| ≤ ε := by
  obtain ⟨C,hC,hD⟩ := theta_deriv hG
  let B := Real.exp (u+11/10)/(2*π)
  have hB : 101 ≤ B := tune_exp hu
  have hB' : 0 < B := by linarith
  let δ := min (1/10) (ε/10)
  have hd : 0 < δ := by unfold δ; positivity
  have hd' : δ ≤ 1/10 := min_le_left _ _
  have hdε : δ ≤ ε/10 := min_le_right _ _
  refine ⟨1/(2*B),B,δ, by positivity, by linarith, hd, by linarith, ?_⟩
  have hN (x : ℝ) : ∀ᶠ N : ℕ in atTop, x ≤ (N:ℝ) :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop x)
  have hlog : ∀ᶠ N : ℕ in atTop, 10 ≤ Real.log (N:ℝ) :=
    (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually
      (eventually_ge_atTop _)
  filter_upwards [hN 10, hN ((C+1)/δ), hN (1/δ), hlog] with N h₁ h₂ h₃ h₄
  let K := scale N u
  have hn : 0 < (N:ℝ) := by linarith
  have heq : K = ⌊B*(N:ℝ)⌋₊ := by unfold K scale B; congr 1; ring
  have hk : (K:ℝ) ≤ B*N := by rw [heq]; exact Nat.floor_le (by positivity)
  have hk' : B*N ≤ (K:ℝ)+1 := by rw [heq]; exact (Nat.lt_floor_add_one _).le
  have hnK : 100*(N:ℝ) ≤ K := by linarith [mul_le_mul_of_nonneg_right hB hn.le]
  have hnK' : (N:ℝ) ≤ K := by linarith
  have hkp : 0 < (K:ℝ) := hn.trans_le hnK'
  have hl : 10 ≤ Real.log (K:ℝ) := h₄.trans (Real.log_le_log hn hnK')
  have hv := tune_V hD hd (h₁.trans hnK') (h₂.trans hnK') hC
    (c := base K+a*K/2) (by linarith [mul_pos a_pos hkp]) (by linarith [mul_pos a_pos hkp])
  have hL : |l G K - 2*(Real.log K+11/10)| ≤ 2*δ := by
    unfold l
    unfold V base at hv
    rw [abs_le] at hv ⊢
    constructor <;> linarith
  obtain ⟨hL₁,hL₂⟩ := abs_le.mp hL
  refine ⟨by exact_mod_cast hnK, hk, by change _ ≤ l G K; linarith,
    by change l G K ≤ 3*Real.log K; linarith, ?_⟩
  intro y c hy hc hc'
  have hby := tune_y hd hd' h₃ hnK' rfl hB' hk hk' hy
  have hvc := tune_V hD hd (h₁.trans hnK') (h₂.trans hnK') hC (c := c) hc
    (hc'.trans (by change base K + (K:ℝ)/10 ≤ _; linarith [mul_le_mul_of_nonneg_right a_bounds.1 hkp.le]))
  obtain ⟨hby₁,hby₂⟩ := abs_le.mp hby
  obtain ⟨hvc₁,hvc₂⟩ := abs_le.mp hvc
  obtain ⟨hy₁,hy₂⟩ := abs_le.mp hy
  change 1/(2*B)*K ≤ y ∧ y ≤ K ∧ Real.log K/3 ≤ Real.log K - b y ∧
        |l G K - 4*(Real.log K - b y) + 2*u| ≤ ε ∧ _
  refine ⟨?_,?_,by linarith,abs_le.mpr ⟨by linarith,by linarith⟩,?_⟩
  · rw [one_div,inv_mul_eq_div]
    apply (div_le_iff₀ (by positivity)).mpr
    have hNy : (N:ℝ) ≤ 2*y := by nlinarith
    linarith [mul_le_mul_of_nonneg_left hNy hB'.le]
  · nlinarith
  intro m hm
  have hm' : (2:ℝ) ≤ m := by exact_mod_cast (Finset.mem_Icc.mp hm).1
  have hm0 : 0 < (m:ℝ) := by linarith
  have hs : |(l G K - 2*(Real.log K+11/10))/(m:ℝ)| ≤ δ := by
    rw [abs_div,abs_of_pos hm0]
    exact (div_le_iff₀ hm0).mpr (hL.trans (by nlinarith))
  obtain ⟨hs₁,hs₂⟩ := abs_le.mp hs
  change |code G K c y m - scaleFreq K u m| ≤ ε
  rw [code, scaleFreq, abs_le]
  simp only [div_eq_mul_inv] at hs₁ hs₂ ⊢
  constructor <;> linarith

end Shift18
