import Conjectures.Goldbach.AlpogeWangTwoSmoothSideSpectrum.CoreCost
import Conjectures.Goldbach.AlpogeWangTwoSmoothSideSpectrum.AuditLong

/- CoreAssembly -/
section SourceCoreAssembly

namespace WangBoxBudget

open WangDS WangSieve WangDS.DoubleSieve5TypeI2Shell WangDS.DS5Plan WangWide Filter Finset
open scoped Classical

set_option maxHeartbeats 2400000 in
theorem proof_of_estimates (hEn : UniformEnergyBound) (hs : RationalSieve) : Target := by
  apply target_iff_remaining.mpr
  intro a b ρ y ha ha' _ _ hρ hρ' _ hy
  have hy' : y ≤ 1/4+9*a/50 := hy.le.trans (add_le_add_right (min_le_right _ _) _)
  have ha0 : 0 < a := by linarith
  have hρa : ρ ≤ a := by linarith [(lt_min_iff.mp hρ').1]
  let r := min (a/20000) (ρ/4)
  have hr : 0 < r := lt_min (by positivity) (by positivity)
  have hr' : 100*r ≤ a/200 := by linarith only [show r ≤ a/20000 from min_le_left _ _]
  have hrρ : 4*r ≤ ρ := by linarith only [show r ≤ ρ/4 from min_le_right _ _]
  unfold core
  intro T indices phase twistBound
  refine ⟨r/2,half_pos hr,?_⟩
  intro Kspan _ D hD
  have ht := twistFamily_masks D hD
  obtain ⟨C,hC,X₀,_,hEnX⟩ := hEn (by norm_num : (1:ℝ) ≤ 64) hr (by linarith) (half_pos hr) ht
  obtain ⟨B,hB,hTop⟩ := assigned_top_bound hs ha0 ha'.le hy' hr hr' ht
  refine ⟨34*C+8*B,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop X₀,eventually_ge_atTop (4:ℕ),hTop,eventually_logs hr,
    eventually_divisors hr,eventually_pow_ge hr 2] with X hX₀ hx htop hlog hdiv h2
  have hxN : 1 ≤ X := by omega
  have hx1 : 1 ≤ (X:ℝ) := by exact_mod_cast hxN
  have hx0 := zero_lt_one.trans_le hx1
  have hdivX : ∀ m ∈ Icc 1 X, (m.divisors.card:ℝ) ≤ (X:ℝ)^r := by
    intro m hm
    obtain ⟨hm1,hmx⟩ := mem_Icc.mp hm
    exact hdiv _ hm1 ((Nat.cast_le.mpr hmx).trans
      (le_mul_of_one_le_left hx0.le (by linarith only [hx1])))
  intro A η Y D₁ D₂ k q β c L U L₁ U₁ L₂ U₂ Lout Uout b₁ b₂ hA hA' _ hη hη' hk hq hβ hw hc
    hY hd₁ hd₂ hProd hProd' hY' hl _ hu hl₁ _ hu₁ hl₂ _ hu₂ hlo _ huo hord
    _ _ _ _ _ _ _ _ hD₂ hY20 hD₁ _ _
  let b' := asDroll c Y D₁ D₂ L U L₁ U₁ L₂ U₂ Lout Uout b₁ b₂
  have hm : b' ∈ twistFamily D X := hc
  have hfixed := asDroll_fixed c L U L₁ U₁ L₂ U₂ Lout Uout b₁ b₂ hY hd₁ hd₂ hProd hProd' hlo huo
  obtain ⟨E,he,_,hehi⟩ := fixedBox_endpoints hfixed
  have hret := asDroll_retained c Y L U L₁ U₁ L₂ U₂ Lout Uout b₁ b₂ hx1 h2 hd₂
    (by linarith : r ≤ a/200) ha0 hord
    ((Real.rpow_le_rpow_of_exponent_le hx1 (by linarith : 20*r ≤ 20*(a/200))).trans hD₁) hD₂
  have hlow : (X:ℝ)^r ≤ b'.short :=
    ((Real.rpow_le_rpow_of_exponent_le hx1 (by linarith : r ≤ 20*(a/200))).trans hY20).trans
      (shift_gt Y).le
  have hupp : b'.short ≤ (X:ℝ)^y*(X:ℝ)^r := by
    refine (shift_le hY).trans ?_
    rw [mul_comm]
    exact mul_le_mul hY' h2 (by norm_num) (by positivity)
  obtain ⟨V,hV⟩ := exists_assigned hx A η ((X:ℝ)^ρ) hq hβ hw
  have hhigh := htop A η b' E hA hA' hη hη' hm hfixed hret hlow hupp hV
  have hcard : 0 < (A.card:ℝ) := (Real.rpow_pos_of_pos hx0 a).trans_le hA'
  have hwgt := hV.height hxN hk hq hβ hw hA hcard hη (by positivity) hdivX
  have hE := hEnX X hX₀ b' E V _ _ _ _ hm hfixed hret he hehi
    hV.measurable hV.disjoint hV.cover (fun _ h => h.1) hV.cells (by positivity) hwgt hhigh
  have heq := spectrumLift_integral (spectrumT_measurable X A η ((X:ℝ)^ρ) hq hβ)
    (fun z => ‖box c L U L₁ U₁ L₂ U₂ Lout Uout b₁ b₂ z‖^2)
  simp only [asDroll_box_eq c b₁ b₂ hY hd₁ hd₂ hl hu hl₁ hu₁ hl₂ hu₂ huo] at heq
  exact heq.le.trans (hE.trans (combined_cost hx1 ha'.le hy' hr hr' hη hη' hupp hC hB
    (height_cost hx1 hρa hr hrρ hη hA' (by positivity) hlog.2)))

theorem frozen_of_estimates (hEn : UniformEnergyBound) (hs : RationalSieve) : A113Frozen :=
  proof_of_estimates hEn hs

end WangBoxBudget

end SourceCoreAssembly
