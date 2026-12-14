import Conjectures.Tfc.Tf047.RootsBase
import Mathlib

open Set Filter Topology Real
namespace TF47

theorem unclip (F : ℕ → ℝ → ℝ) (R α : ℕ → ℝ) {r : ℝ}
    (ha : ∀ j, 0 < α j) (ta : Tendsto α atTop (𝓝 0))
    (hr : 0 < r) (tr : Tendsto R atTop (𝓝 r))
    (K : Set ℝ) (hc : IsCompact K) (hK : K ⊆ Ioi 0)
    (h : TendstoUniformlyOn (fun j t => F j (max (R j - Real.exp (-t/α j)) 0)) pin atTop K ∧
      TendstoUniformlyOn (fun j t => F j (max (R j + Real.exp (-t/α j)) 0)) pout atTop K) :
    (∀ᶠ j in atTop, ∀ t ∈ K, 0 < R j-Real.exp (-t/α j)) ∧
    TendstoUniformlyOn (fun j t => F j (R j-Real.exp (-t/α j))) pin atTop K ∧
    TendstoUniformlyOn (fun j t => F j (R j+Real.exp (-t/α j))) pout atTop K := by
  have pos : ∀ᶠ j in atTop, ∀ t ∈ K, 0 < R j-Real.exp (-t/α j) := by
    rcases K.eq_empty_or_nonempty with h0|h0
    · simp [h0]
    obtain ⟨b,hb,hmin⟩ := hc.exists_isMinOn h0 continuousOn_id
    have hb' : 0 < b := hK hb
    have tt := ta.const_mul (Real.log (r/2))
    rw [mul_zero] at tt
    filter_upwards [tt.eventually (lt_mem_nhds (neg_lt_zero.mpr hb')),
      tr.eventually (lt_mem_nhds (half_lt_self hr))] with j hj hj' t ht
    refine sub_pos.mpr (lt_trans ?_ hj')
    rw [← Real.lt_log_iff_exp_lt (half_pos hr),div_lt_iff₀ (ha j)]
    exact lt_of_le_of_lt (neg_le_neg (show b ≤ t from hmin ht)) hj
  refine ⟨pos,Metric.tendstoUniformlyOn_iff.mpr ?_,Metric.tendstoUniformlyOn_iff.mpr ?_⟩
  · intro ε he
    filter_upwards [pos,Metric.tendstoUniformlyOn_iff.mp h.1 ε he] with j hp hj t ht
    simpa only [max_eq_left (hp t ht).le] using hj t ht
  · intro ε he
    filter_upwards [pos,Metric.tendstoUniformlyOn_iff.mp h.2 ε he] with j hp hj t ht
    have hx : 0 ≤ R j + Real.exp (-t/α j) := by linarith [hp t ht,Real.exp_pos (-t/α j)]
    simpa only [max_eq_left hx] using hj t ht

end TF47
