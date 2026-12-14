import Mathlib

namespace TF47
open Filter Topology

theorem scales {α t : ℕ → ℝ} {s : ℝ} (ha : ∀ j,0<α j) (ta : Tendsto α atTop (𝓝 0))
    (hs : 0<s) (tt : Tendsto t atTop (𝓝 s)) :
    let b := fun j => Real.exp (-t j/α j)
    Tendsto b atTop (𝓝 0) ∧
    Tendsto (fun j => b j ^ α j) atTop (𝓝 (Real.exp (-s))) ∧
    Tendsto (fun j => (b j/4)^α j) atTop (𝓝 (Real.exp (-s))) := by
  intro b
  have hlim : Tendsto (fun j => -t j/α j) atTop atBot := by
    refine tendsto_atBot.mpr fun c => ?_
    have h := tt.neg.eventually_lt (ta.const_mul c) (by simpa using hs)
    exact h.mono fun j hj => (div_le_iff₀ (ha j)).mpr hj.le
  have he : Tendsto (fun j => b j ^ α j) atTop (𝓝 (Real.exp (-s))) := by
    refine tt.neg.rexp.congr fun j => ?_
    unfold b
    rw [← Real.exp_mul,div_mul_cancel₀ _ (ha j).ne']
  refine ⟨Real.tendsto_exp_atBot.comp hlim,he,?_⟩
  have h4 := (tendsto_const_nhds (x:=(4:ℝ))).rpow ta (Or.inl (by norm_num))
  rw [Real.rpow_zero] at h4
  have h := he.div h4 one_ne_zero
  rw [div_one] at h
  exact h.congr fun j => (Real.div_rpow (Real.exp_pos _).le (by norm_num : (0:ℝ) ≤ 4) _).symm

theorem left_shift {a : ℝ} (ha : 0<a) (t : ℝ) :
    Real.exp (-(t-a*Real.log 2)/a) = 2*Real.exp (-t/a) := by
  rw [show -(t-a*Real.log 2)/a=Real.log 2+(-t/a) by field_simp; ring,
    Real.exp_add, Real.exp_log (by norm_num)]

theorem right_shift {a : ℝ} (ha : 0<a) (t : ℝ) :
    Real.exp (-(t+a*Real.log 2)/a) = Real.exp (-t/a)/2 := by
  rw [show -(t+a*Real.log 2)/a=-t/a-Real.log 2 by field_simp; ring,
    Real.exp_sub,Real.exp_log (by norm_num)]

end TF47
