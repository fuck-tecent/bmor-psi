import Conjectures.Tfc.Tf052.Prior45Radial
import Conjectures.Tfc.Tf039.AlphaZeroCorrelation
noncomputable section
open MeasureTheory Filter Topology Set TfcTf000
namespace TF45
variable {N : ℕ} {m γ c C : ℝ}

-- The choice of exponent is the same as in Tf014.NormWeight.
private lemma powerLp (hN : 1 ≤ N) (hg : 0 < γ) :
    ∃ t : ℝ, 1 < t ∧ MemLp (fun x : Space N => (1+‖x‖)^(-γ)) (ENNReal.ofReal t) volume := by
  let t := (N:ℝ)/γ+2
  have hn : (0:ℝ)<N := by exact_mod_cast hN
  have ht : 1 < t := by unfold t; linarith [div_pos hn hg]
  have htp := zero_lt_one.trans ht
  refine ⟨t,ht,?_⟩
  have hm : Continuous (fun x : Space N => (1+‖x‖)^(-γ)) :=
    (continuous_const.add continuous_norm).rpow_const (fun x => Or.inl (add_pos_of_pos_of_nonneg one_pos (norm_nonneg x)).ne')
  rw [← integrable_norm_rpow_iff hm.aestronglyMeasurable
    (ENNReal.ofReal_pos.mpr htp).ne' ENNReal.ofReal_ne_top,ENNReal.toReal_ofReal htp.le]
  have hh : (Module.finrank ℝ (Space N) : ℝ) < γ * t := by
    rw [finrank_euclideanSpace_fin,mul_comm]
    exact (div_lt_iff₀ hg).mp (by unfold t; linarith)
  refine (integrable_one_add_norm hh).congr ?_
  filter_upwards with x
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _),← Real.rpow_mul (by positivity),
    neg_mul]

theorem wtEventually (hN : 1 ≤ N) (hg : 0 < γ) (hc : 0 < c)
    {V : ℕ → ℝ → ℝ}
    (hv : ∀ j, Continuous (V j) ∧ StrictMono (V j) ∧ ∀ r : ℝ, 0 ≤ r → c*(1+r)^γ-C ≤ V j r)
    (α : ℕ → ℝ) (ha : ∀ j, 0 < α j) (ht : Tendsto α atTop (𝓝 0)) :
    ∀ᶠ j in atTop, N11.Wt N (α j) (fun r => 1/(1+α j*V j r)) := by
  obtain ⟨t,ht1,hi⟩ := powerLp hN hg
  have hn : (0:ℝ)<N := by exact_mod_cast hN
  have ht' : Tendsto (fun j => α j*C) atTop (𝓝 0) := by simpa using ht.mul_const C
  have ht'' : Tendsto (fun j => t*α j) atTop (𝓝 0) := by simpa using ht.const_mul t
  filter_upwards [ht'.eventually_lt_const one_pos,ht''.eventually_lt_const hn,
    ht.eventually_lt_const (lt_min two_pos hn)] with j hC hN' ha'
  obtain ⟨hcv,hsv,hl⟩ := hv j
  have le (r : ℝ) (hr : 0 ≤ r) : α j*c*(1+r)^γ ≤ 1+α j*V j r := by
    nlinarith [mul_le_mul_of_nonneg_left (hl r hr) (ha j).le]
  have pos (r : ℝ) (hr : 0 ≤ r) : 0 < 1+α j*V j r :=
    lt_of_lt_of_le (mul_pos (mul_pos (ha j) hc) (Real.rpow_pos_of_pos (by linarith) _)) (le r hr)
  have co : Continuous (fun r => 1+α j*V j r) := continuous_const.add (continuous_const.mul hcv)
  refine ⟨hN,ha j,ha',fun r hr => one_div_pos.mpr (pos r hr),?_,?_,
    t,ht1,(lt_div_iff₀ (ha j)).mpr hN',?_⟩
  · intro x hx y _ hxy
    exact one_div_lt_one_div_of_lt (pos _ hx) (by gcongr; exact ha j; exact hsv hxy)
  · exact continuousOn_const.div co.continuousOn fun x hx => (pos x hx).ne'
  · apply hi.of_le_mul (c := 1/(α j*c))
    · exact (continuous_const.div (co.comp continuous_norm) fun x => (pos _ (norm_nonneg x)).ne').aestronglyMeasurable
    · filter_upwards with x
      rw [Real.norm_of_nonneg (one_div_pos.mpr (pos _ (norm_nonneg x))).le,
        Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _),Real.rpow_neg (by positivity),
        one_div,one_div,← mul_inv]
      exact inv_anti₀ (mul_pos (mul_pos (ha j) hc)
        (Real.rpow_pos_of_pos (by positivity) _)) (le _ (norm_nonneg x))
end TF45
