import Mathlib

/-! Exponent comparison for the energy of the selected Fourier arcs. -/
noncomputable section
namespace TFI
open Filter
open scoped Topology

private lemma log_budget : ∀ᶠ K : ℕ in atTop,
    10000 * (8000000 * (Real.log K)^2)^2 < (K:ℝ) := by
  have ht : Tendsto (fun K : ℕ => (Real.log K)^4 / (K:ℝ)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (Real.tendsto_pow_log_div_mul_add_atTop 1 0 4 one_ne_zero).comp
      tendsto_natCast_atTop_atTop
  filter_upwards [eventually_gt_atTop 0, ht.eventually
    (gt_mem_nhds (by norm_num : (0:ℝ) < 1/(10000 * 8000000^2)))] with K hK h
  have hp : 0 < (K:ℝ) := by positivity
  have hx := (div_lt_div_iff₀ hp (by norm_num : (0:ℝ) < 10000 * 8000000^2)).mp h
  linarith only [hx]

private lemma arc_error_gain {x q S U E : ℝ} (hx : 1 ≤ x)
    (hl : x^20 ≤ q) (hu : q ≤ 2*x^20)
    (hs : 0 ≤ S) (hS : S ≤ x^80) (_hu₀ : 0 ≤ U) (hU : U ≤ 100*x^20)
    (he : E ≤ x^150) :
    3 * (q * S + U * S + q * Real.sqrt U * (3 * Real.sqrt E + 100 * S / Real.sqrt q)) ≤
      10000 * x^105 := by
  have hx' : 0 < x := zero_lt_one.trans_le hx
  have hq : 0 < q := (pow_pos hx' 20).trans_le hl
  have sq : x^10 ≤ Real.sqrt q := by
    rw [Real.le_sqrt (by positivity) hq.le, ← pow_mul]
    exact hl
  have su : Real.sqrt U ≤ 10*x^10 := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    rw [mul_pow, ← pow_mul]
    norm_num
    exact hU
  have se : Real.sqrt E ≤ x^75 := by
    rw [Real.sqrt_le_iff, ← pow_mul]
    exact ⟨by positivity, he⟩
  have ss : 100 * S / Real.sqrt q ≤ 100*x^75 := by
    rw [div_le_iff₀ (by positivity)]
    calc
      _ ≤ 100 * x^85 := by gcongr; exact hS.trans (pow_le_pow_right₀ hx (by decide))
      _ = 100*x^75*x^10 := by ring
      _ ≤ 100*x^75*Real.sqrt q := by gcongr
  calc
    _ ≤ 3 * (2*x^20*x^80 + 100*x^20*x^80 +
        (2*x^20)*(10*x^10)*(3*x^75 + 100*x^75)) := by gcongr
    _ = 306 * x^100 + 6180 * x^105 := by ring
    _ ≤ _ := by
      linarith only [pow_le_pow_right₀ hx (by decide : 100 ≤ 105),
        show 0 ≤ x^105 by positivity]

private lemma reduce_budget {a b c : ℝ} (ha : a < b) (hc : 1 ≤ c) (hab : b*c ≤ a*c) :
    False := (not_le_of_gt (mul_lt_mul_of_pos_right ha (zero_lt_one.trans_le hc))) hab

theorem lower_budget : ∀ᶠ K : ℕ in atTop, ∀ (q D S U E : ℝ),
    (K:ℝ)^20 ≤ q → q ≤ 2*(K:ℝ)^20 →
    (K:ℝ)^33 / (8000000 * (Real.log K)^2) ≤ D →
    0 ≤ S → S ≤ (K:ℝ)^80 →
    0 ≤ U → U ≤ 100*(K:ℝ)^20 →
    0 ≤ E →
    (q * D)^2 ≤ 3 * (q * S + U * S +
      q * Real.sqrt U * (3 * Real.sqrt E + 100 * S / Real.sqrt q)) →
    (K:ℝ)^150 ≤ E := by
  filter_upwards [log_budget, eventually_gt_atTop 1] with K hlog hK
  intro q D S U E hl hu hd hs hS hu₀ hU _ h
  have hx : 1 < (K:ℝ) := by exact_mod_cast hK
  have hlogpos := Real.log_pos hx
  have hx0 : (0:ℝ) < K := zero_lt_one.trans hx
  have hb : 0 < 8000000 * (Real.log K)^2 := by positivity
  let x : ℝ := K
  let B := 8000000 * (Real.log K)^2
  by_contra he
  have he' := h.trans (arc_error_gain hx.le hl hu hs hS hu₀ hU (le_of_not_ge he))
  have hq0 : 0 < q := (pow_pos hx0 20).trans_le hl
  have hdiv : 0 < x^33 / B := div_pos (pow_pos hx0 33) hb
  have hprod : (x^20 * (x^33 / B))^2 ≤ 10000*x^105 := by
    refine le_trans ?_ he'
    exact pow_le_pow_left₀ (mul_nonneg (pow_nonneg hx0.le _) hdiv.le)
      (mul_le_mul hl hd hdiv.le hq0.le) _
  rw [← mul_div_assoc, div_pow, div_le_iff₀ (pow_pos hb 2)] at hprod
  have hx' : 1 ≤ x^105 := one_le_pow₀ hx.le
  change (x^20 * x^33)^2 ≤ 10000 * x^105 * B^2 at hprod
  change 10000 * B^2 < x at hlog
  have hlower : x * x^105 ≤ 10000 * B^2 * x^105 := by linarith only [hprod]
  exact @reduce_budget (10000 * B^2) x (x^105) hlog hx' hlower

end TFI
