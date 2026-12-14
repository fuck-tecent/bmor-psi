import Conjectures.Goldbach.GranvilleUniformLogarithmicallyShortenedSmoothIntervalCount.MatchDefs

/-! Uniform growth of the moving matching parameters. -/

open Filter

namespace Slim

/-- Two inverse powers of the moving width can be absorbed by a fixed log power. -/
private theorem absorb_width {δ r : ℝ} (hδ : 0 < δ) (hr : 4 * δ < r) (B : ℝ) :
    ∀ᶠ N : ℝ in atTop, ∀ c : ℝ, (Real.log (N^2)) ^ (-δ) ≤ c →
      B ≤ c^2 * (Real.log N)^r := by
  have ht := (tendsto_rpow_atTop (sub_pos.mpr hr)).comp Real.tendsto_log_atTop
  filter_upwards [Real.tendsto_log_atTop.eventually_ge_atTop 2, ht.eventually_ge_atTop B]
      with N hN hB c hc
  change B ≤ (Real.log N) ^ (r - 4 * δ) at hB
  have hlog : 0 < Real.log N := by linarith
  have he : Real.log (N^2) = 2 * Real.log N := by rw [Real.log_pow]; norm_num
  have hlow : (Real.log N ^ 2) ^ (-δ) ≤ c :=
    (Real.rpow_le_rpow_of_nonpos (by rw [he]; positivity)
      (by rw [he]; nlinarith) (neg_nonpos.mpr hδ.le)).trans hc
  calc
    _ ≤ (Real.log N) ^ (r - 4 * δ) := hB
    _ = ((Real.log N ^ 2) ^ (-δ)) ^ 2 * (Real.log N) ^ r := by
      rw [← Real.rpow_mul_natCast (by positivity : 0 ≤ Real.log N ^ 2),
        ← Real.rpow_natCast_mul hlog.le, ← Real.rpow_add hlog]
      congr 1
      push_cast
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) hlow 2) (by positivity)

private theorem growth_budget {N c L ζ d C : ℝ} {H : ℕ}
    (hN : 0 < N) (hc : 0 < c) (hL : 0 < L) (hd : 0 < d)
    (h₁ : 1600 * C * H / d^3 ≤ c^2 * L^ζ)
    (h₂ : 3200 * H / d^3 ≤ c * N) :
    C * matchY N c H / L^ζ + 4 * H ≤ d^3 * (c*N) / 400 := by
  have h₃ := (div_le_iff₀ (by positivity : 0 < d^3)).mp h₁
  have h₄ := (div_le_iff₀ (by positivity : 0 < d^3)).mp h₂
  have hu : C * matchY N c H / L^ζ ≤ d^3 * (c*N) / 800 := by
    unfold matchY
    field_simp
    linarith only [h₃, mul_le_mul_of_nonneg_right h₃ hN.le]
  linarith only [hu, h₄]

private theorem growth_window {N c L : ℝ} {H : ℕ} (hN : 3 ≤ N) (hc : 0 < c)
    (hc1 : c ≤ 1) (hH : 5 ≤ H) (hcN : 2 * H ≤ c * N)
    (hL : 5 * H + 1 ≤ c * L) :
    N ≤ matchY N c H ∧ matchY N c H ≤ N^2 ∧
    2 * matchY N c H + H + 1 ≤ N * L := by
  have hN0 : 0 < N := by linarith
  have hh : 5 ≤ (H:ℝ) := by exact_mod_cast hH
  unfold matchY
  refine ⟨(le_div_iff₀ hc).mpr ?_, (div_le_iff₀ hc).mpr ?_, ?_⟩
  · nlinarith only [mul_le_mul_of_nonneg_left hc1 hN0.le, mul_le_mul_of_nonneg_right hh hN0.le, hN0]
  · linarith only [mul_le_mul_of_nonneg_right hcN hN0.le]
  · apply le_of_mul_le_mul_left _ hc
    have h₁ := mul_le_mul_of_nonneg_left (show c ≤ N by linarith)
      (by positivity : 0 ≤ (H : ℝ) + 1)
    have h₂ := mul_le_mul_of_nonneg_left hL hN0.le
    rw [mul_add, mul_add, ← mul_assoc c 2, mul_comm c 2, mul_assoc,
      mul_div_cancel₀ _ hc.ne']
    linarith only [h₁, h₂]

theorem match_growth (A ζ : ℝ) (hA : 2 ≤ A) (hζ : 0 < ζ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (H : ℕ), 5 ≤ H → ∀ C d₀ Z : ℝ,
      0 < C → 0 < d₀ → 1 ≤ Z → ∀ᶠ N : ℝ in atTop, ∀ c : ℝ,
      (Real.log (N^2)) ^ (-δ) ≤ c → c ≤ 1 →
      3 ≤ N ∧ 0 < c ∧ Z ≤ N ∧ Z ≤ c*N ∧ Z ≤ matchY N c H ∧ matchY N c H ≤ N^2 ∧
      2*matchY N c H + H + 1 ≤ N * matchL A N ∧ 2*Real.pi * (H:ℝ) / c^2 ≤ N ∧
      C * matchY N c H / (matchL A N)^ζ + 4 * H ≤ d₀^3 * (c*N) / 400 := by
  have ha : 0 < A := by linarith
  let δ := min (min 1 (1/A)) (1/A * ζ) / 8
  have hδ : 0 < δ := by unfold δ; positivity
  have hd : 4 * δ < min (min 1 (1/A)) (1/A * ζ) := by
    rw [show min (min 1 (1/A)) (1/A * ζ) = 8 * δ by unfold δ; ring]
    linarith
  obtain ⟨⟨hr,hl⟩, hz⟩ := (lt_min_iff.mp hd).imp_left lt_min_iff.mp
  refine ⟨δ, hδ, ?_⟩
  intro H hH C d₀ Z _ hd₀ _
  have grow (B : ℝ) : ∀ᶠ N : ℝ in atTop, ∀ c : ℝ, (Real.log (N^2)) ^ (-δ) ≤ c →
      B ≤ c^2 * N := by
    filter_upwards [absorb_width hδ hr B, eventually_ge_atTop 0] with N h hN c hc
    have hu := h c hc
    rw [Real.rpow_one] at hu
    exact hu.trans (mul_le_mul_of_nonneg_left (Real.log_le_self hN) (sq_nonneg _))
  filter_upwards [eventually_ge_atTop 3, eventually_ge_atTop Z, grow Z, grow (2 * H),
    grow (2 * Real.pi * H), grow (3200 * H / d₀^3), absorb_width hδ hl (5 * H + 1),
    absorb_width hδ hz (1600 * C * H / d₀^3)] with N hN hZ hz' hh hπ hb hL hT c hlow hc1
  have hN0 : 0 < N := by linarith
  have hc : 0 < c :=
    (Real.rpow_pos_of_pos (Real.log_pos (by nlinarith : 1 < N^2)) _).trans_le hlow
  have hc2 : c^2 ≤ c := by nlinarith
  have hcN := mul_le_mul_of_nonneg_right hc2 hN0.le
  have hlog : 0 < Real.log N := Real.log_pos (by linarith)
  have hL0 : 0 < matchL A N := by unfold matchL; positivity
  have hL' : 5 * H + 1 ≤ c * matchL A N :=
    (hL c hlow).trans (mul_le_mul_of_nonneg_right hc2 hL0.le)
  obtain ⟨hy,hy',hwin⟩ := growth_window hN hc hc1 hH ((hh c hlow).trans hcN) hL'
  refine ⟨hN, hc, hZ, (hz' c hlow).trans hcN, hZ.trans hy, hy', hwin,
    (div_le_iff₀ (by positivity)).mpr (by rw [mul_comm N]; exact hπ c hlow),
    growth_budget hN0 hc hL0 hd₀ ?_ ((hb c hlow).trans hcN)⟩
  rw [matchL, ← Real.rpow_mul hlog.le]
  exact hT c hlow

end Slim
