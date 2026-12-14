import Conjectures.Goldbach.Chen1973SwitchedP3IntegralUpperBound.ChenOuterPrimeMass
import Conjectures.Goldbach.Chen1973SwitchedP3IntegralUpperBound.ChenPrimeMeshBudget

open Filter Finset Topology ChenP3

namespace ChenP3Mass

theorem normalized_outer_eventually {η : ℝ} (hη : 0 < η) :
    ∀ᶠ X : ℕ in atTop, (Real.log X/X) * rawOuter X (1/10) (1/3) ≤ I3 + η := by
  have hsmall : 0 < η/3 := by positivity
  obtain ⟨M,hM,hmass⟩ := ((eventually_ge_atTop (1:ℕ)).and (meshMass_eventually hsmall)).exists
  have hm : (0:ℝ)<M := by exact_mod_cast (by omega : 0<M)
  have step : 0 < meshStep M := div_pos (by norm_num) hm
  have nodes : StrictMono (meshNode M) := by
    intro i j hij
    exact add_lt_add_right (mul_lt_mul_of_pos_right (by exact_mod_cast hij) step) _
  have first : meshNode M 0 = 1/10 := by simp [meshNode]
  have last : meshNode M M = 1/3 := by unfold meshNode meshStep; field_simp;ring
  have hp : (0:ℝ) < meshNode M 0 := by rw [first];norm_num
  have hlow (j : ℕ) (hj : j<M) : meshNode M j < 1/3 := last ▸ nodes hj
  have hhigh : meshNode M M < 1 := by rw [last];norm_num
  have hlim : Tendsto (fun d:ℝ => ((1+d)^3*(1+d)) * meshMass M) (𝓝[>] 0) (𝓝 (meshMass M)) := by
    have h0 : Tendsto (fun d : ℝ => 1+d) (𝓝[>] 0) (𝓝 (1:ℝ)) := by
      have hi : Tendsto (fun d:ℝ => d) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
      simpa using (hi.const_add (1:ℝ))
    simpa using (((h0.pow 3).mul h0).mul_const (meshMass M))
  have hev := hlim.eventually_lt_const (by linarith : meshMass M < I3+2*(η/3))
  have hdpos : ∀ᶠ d:ℝ in 𝓝[>] 0, 0<d := self_mem_nhdsWithin
  have hdsmall : ∀ᶠ d:ℝ in 𝓝[>] 0, d < 1 :=
    (tendsto_id.mono_left nhdsWithin_le_nhds).eventually_lt_const (by norm_num : (0:ℝ)<1)
  obtain ⟨d,hd,hd1,hcoef⟩ := (hdpos.and (hdsmall.and hev)).exists
  have he := strict_mesh_eventually M (meshNode M) nodes.monotone hp hlow hhigh
    (by linarith : 1 < 1+d) (by linarith : 1+d≤2) hd hsmall
  rw [first,last] at he
  filter_upwards [he] with X hX
  change (Real.log X/X) * rawOuter X (1/10) (1/3) ≤ ((1+d)^3*(1+d))*meshMass M+η/3 at hX
  linarith

theorem outer_mass_eventually {η : ℝ} (hη : 0 < η) :
    ∀ᶠ X : ℕ in atTop, rawOuter X (1/10) (1/3) ≤ (I3+η) * (X:ℝ) / Real.log X := by
  filter_upwards [normalized_outer_eventually hη,eventually_ge_atTop (2:ℕ)] with X h hX
  have hx : (1:ℝ)<X := by exact_mod_cast hX
  have hxp : (0:ℝ)<X := by linarith
  have hlog := Real.log_pos hx
  apply (le_div_iff₀ hlog).mpr
  calc _ = ((Real.log X/X)*rawOuter X (1/10) (1/3)) * X := by field_simp
       _ ≤ _ := mul_le_mul_of_nonneg_right h hxp.le

end ChenP3Mass
