import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.NormNum

open scoped BigOperators

theorem Conjectures.Goldbach.PortOrdinaryMarkedLogThresholdBandEnclosure : (by
  classical
  exact
    ∀ {left right length : ℝ} {first last mark : ℕ},
      0 < left → left ≤ length → length ≤ right → 0 < first → first ≤ mark → mark ≤ last →
      let level := (19 / 40 : ℝ) * length - Real.log (mark : ℝ)
      (19 / 40 : ℝ) - Real.log (last : ℝ) / left ≤ level / length ∧
        level / length ≤ (19 / 40 : ℝ) - Real.log (first : ℝ) / right) := by
  intro left right length first last mark hl hll hlr hf hfm hml level
  have hlen : 0 < length := hl.trans_le hll
  have hright : 0 < right := hlen.trans_le hlr
  have hf' : (0 : ℝ) < first := by exact_mod_cast hf
  have hfm' : (first : ℝ) ≤ mark := by exact_mod_cast hfm
  have hml' : (mark : ℝ) ≤ last := by exact_mod_cast hml
  have hmark : (0 : ℝ) < mark := hf'.trans_le hfm'
  have hlog₁ : Real.log (first : ℝ) ≤ Real.log (mark : ℝ) := Real.log_le_log hf' hfm'
  have hlog₂ : Real.log (mark : ℝ) ≤ Real.log (last : ℝ) := Real.log_le_log hmark hml'
  have hn₁ : 0 ≤ Real.log (first : ℝ) := Real.log_nonneg (by exact_mod_cast hf)
  have hn₂ : 0 ≤ Real.log (last : ℝ) := hn₁.trans (hlog₁.trans hlog₂)
  have ha : Real.log (mark : ℝ) / length ≤ Real.log (last : ℝ) / left :=
    (div_le_div_of_nonneg_right hlog₂ hlen.le).trans (div_le_div_of_nonneg_left hn₂ hl hll)
  have hb : Real.log (first : ℝ) / right ≤ Real.log (mark : ℝ) / length :=
    (div_le_div_of_nonneg_left hn₁ hlen hlr).trans (div_le_div_of_nonneg_right hlog₁ hlen.le)
  have he : level / length = (19 / 40 : ℝ) - Real.log (mark : ℝ) / length := by
    dsimp only [level]
    rw [sub_div, mul_div_cancel_right₀ _ hlen.ne']
  rw [he]
  exact ⟨sub_le_sub_left ha _, sub_le_sub_left hb _⟩

