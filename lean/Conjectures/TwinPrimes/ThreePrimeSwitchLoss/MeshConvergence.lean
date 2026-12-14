import Conjectures.TwinPrimes.ThreePrimeSwitchLoss.LayerConvergence
import Conjectures.TwinPrimes.ThreePrimeSwitchLoss.TriangleBudget

section PartSieveMeshDominance

open MeasureTheory Filter
open scoped Classical

namespace Tri.LayerPolicy

noncomputable section

theorem meshRound_lower_fixedCut {n : ℕ} (hn : 0 < n) {x : ℝ} (hx : 1/1000 ≤ x) :
    1/2000 ≤ meshRound (3000*n) x := by
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hN : (3000:ℝ) ≤ (3000*n:ℕ) := by push_cast; linarith
  have he := (meshRound_bounds (by omega : 0 < 3000*n) ((by norm_num : (0:ℝ) ≤ 1/1000).trans hx)).2
  have hi := div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 1) (by norm_num) hN
  linarith only [he,hi,hx]

theorem meshThirdSample_norm_le (N : ℕ) (a b c : ℝ) (e : MeshCube₃) {h : ℝ} (hh : 0 < h)
    (hx : h ≤ meshRound N e.1) (hy : h ≤ meshRound N e.2.1) (hz : h ≤ meshRound N e.2.2.1) :
    ‖meshThirdSample N a b c e‖ ≤ 2/h^5 := by
  let x := meshRound N e.1
  let y := meshRound N e.2.1
  let z := meshRound N e.2.2.1
  let L := e.2.2.2
  change ‖if z < y ∧ y < x then meshThirdDensity a b c L x y z else 0‖ ≤ _
  split_ifs with ho
  · have he : meshThirdDensity a b c L x y z = continuousThirdDensity a b c L x y z := by
      simp only [meshThirdDensity,continuousThirdDensity,ho.1.le,ho.2.le,true_and]
    rw [he]
    obtain ⟨hn,hb⟩ := continuousThirdDensity_bounds (a := a) (b := b) (c := c) (L := L)
      (x := x) (y := y) (z := z) hh hx hy hz
    rwa [Real.norm_eq_abs,abs_of_nonneg hn]
  · simpa only [norm_zero] using (show 0 ≤ 2/h^5 by positivity)

theorem meshFourthSample_norm_le (N : ℕ) (a b c : ℝ) (e : MeshCube₄) {h : ℝ} (hh : 0 < h)
    (hL : 4/7 < e.2.2.2.2) (hD : e.2.2.2.2 ≤ 5/8)
    (hx : h ≤ meshRound N e.1) (hy : h ≤ meshRound N e.2.1)
    (hz : h ≤ meshRound N e.2.2.1) (hw : h ≤ meshRound N e.2.2.2.1) :
    ‖meshFourthSample N a b c e‖ ≤ 2/h^6 := by
  let x := meshRound N e.1
  let y := meshRound N e.2.1
  let z := meshRound N e.2.2.1
  let w := meshRound N e.2.2.2.1
  let L := e.2.2.2.2
  change ‖if w < z ∧ z < y ∧ y < x then meshFourthDensity N a b c L x y z w else 0‖ ≤ _
  split_ifs with ho
  · unfold meshFourthDensity
    split_ifs with hg
    · obtain ⟨hGuard,hFail,hTest⟩ := hg
      obtain ⟨hLevel,hSafe⟩ := (meshFourth_guard_iff (N := N) hL hD hFail).mp hGuard
      have hMargin : x+y+3*z ≤ x+y+3*z+5/(N:ℝ) := le_add_of_nonneg_right (by positivity)
      have hSafe' : x+y+3*z ≤ 4/7 ∨ LayerRect (x+y+3*z) x y z a b c :=
        hSafe.imp (hMargin.trans ·) (fun hR => hR.lower hMargin)
      have hc : continuousFourthDensity a b c L x y z w = fourthLevelKernel (x+y+z) w L/(x*y*z) := by
        unfold continuousFourthDensity
        exact ite_eq_left ⟨ho.1.le,ho.2.1.le,ho.2.2.le,hLevel,hSafe',hFail,hTest⟩
      rw [← hc]
      obtain ⟨hn,hb⟩ := continuousFourthDensity_bounds (a := a) (b := b) (c := c) (L := L)
        (x := x) (y := y) (z := z) (w := w) hh hx hy hz hw
      rwa [Real.norm_eq_abs,abs_of_nonneg hn]
    · simpa only [norm_zero] using (show 0 ≤ 2/h^6 by positivity)
  · simpa only [norm_zero] using (show 0 ≤ 2/h^6 by positivity)

end
end Tri.LayerPolicy

end PartSieveMeshDominance

section PartSieveMeshIntegralBridge

open MeasureTheory Filter intervalIntegral
open scoped Topology Classical

namespace Tri.LayerPolicy

noncomputable section

private theorem meshThirdSample_integral {n : ℕ} (hn : 0 < n) (a b c : ℝ)
    (hI : Integrable (meshThirdSample (3000*n) a b c) (meshMeasure₃ (1/1000))) :
    (∫ e, meshThirdSample (3000*n) a b c e ∂meshMeasure₃ (1/1000)) =
      meshThirdIntegral (3000*n) (3*n) (625*n) a b c := by
  have hm := fixedCutMesh n hn
  have hleft : point (3000*n) (3*n) = 1/1000 := hm.left
  have hright : point (3000*n) (625*n) = 5/24 := hm.right
  rw [meshMeasure₃_integral (by norm_num : (1:ℝ)/1000 ≤ 5/24) _ hI,meshThirdIntegral,hleft,hright]
  apply intervalIntegral.integral_congr
  intro x _
  apply intervalIntegral.integral_congr
  intro y _
  apply intervalIntegral.integral_congr
  intro z _
  let x' := meshRound (3000*n) x
  let y' := meshRound (3000*n) y
  let z' := meshRound (3000*n) z
  change (∫ L in (4/7:ℝ)..5/8, if z' < y' ∧ y' < x' then meshThirdDensity a b c L x' y' z' else 0) =
    if z' < y' ∧ y' < x' then ∫ L in (4/7:ℝ)..5/8, meshThirdDensity a b c L x' y' z' else 0
  by_cases h : z' < y' ∧ y' < x' <;> simp [h]

private theorem meshFourthSample_integral {n : ℕ} (hn : 0 < n) (a b c : ℝ)
    (hI : Integrable (meshFourthSample (3000*n) a b c) (meshMeasure₄ (1/1000))) :
    (∫ e, meshFourthSample (3000*n) a b c e ∂meshMeasure₄ (1/1000)) =
      meshFourthIntegral (3000*n) (3*n) (625*n) a b c := by
  have hm := fixedCutMesh n hn
  have hleft : point (3000*n) (3*n) = 1/1000 := hm.left
  have hright : point (3000*n) (625*n) = 5/24 := hm.right
  rw [meshMeasure₄_integral (by norm_num : (1:ℝ)/1000 ≤ 5/24) _ hI,meshFourthIntegral,hleft,hright]
  apply intervalIntegral.integral_congr
  intro x _
  apply intervalIntegral.integral_congr
  intro y _
  apply intervalIntegral.integral_congr
  intro z _
  apply intervalIntegral.integral_congr
  intro w _
  let x' := meshRound (3000*n) x
  let y' := meshRound (3000*n) y
  let z' := meshRound (3000*n) z
  let w' := meshRound (3000*n) w
  change (∫ L in (4/7:ℝ)..5/8, if w' < z' ∧ z' < y' ∧ y' < x' then
    meshFourthDensity (3000*n) a b c L x' y' z' w' else 0) =
    if w' < z' ∧ z' < y' ∧ y' < x' then
      ∫ L in (4/7:ℝ)..5/8, meshFourthDensity (3000*n) a b c L x' y' z' w' else 0
  by_cases h : w' < z' ∧ z' < y' ∧ y' < x' <;> simp [h]

private theorem continuousThird_integrable (a b c : ℝ) :
    Integrable (fun e : MeshCube₃ => continuousThirdDensity a b c e.2.2.2 e.1 e.2.1 e.2.2.1)
      (meshMeasure₃ (1/1000)) := by
  have hM : Measurable (fun e : MeshCube₃ => continuousThirdDensity a b c e.2.2.2 e.1 e.2.1 e.2.2.1) :=
    continuousThirdDensity_measurable a b c measurable_snd.snd.snd measurable_fst
      measurable_snd.fst measurable_snd.snd.fst
  refine (integrable_const (2/((1:ℝ)/1000)^5)).mono' hM.aestronglyMeasurable ?_
  filter_upwards [meshMeasure₃_ae ((1:ℝ)/1000)] with e he
  obtain ⟨hn,hb⟩ := continuousThirdDensity_bounds (a := a) (b := b) (c := c) (L := e.2.2.2)
    (by norm_num : (0:ℝ) < 1/1000) he.1.1 he.2.1.1 he.2.2.1.1
  rwa [Real.norm_eq_abs,abs_of_nonneg hn]

private theorem continuousFourth_integrable (a b c : ℝ) :
    Integrable (fun e : MeshCube₄ => continuousFourthDensity a b c e.2.2.2.2 e.1 e.2.1 e.2.2.1 e.2.2.2.1)
      (meshMeasure₄ (1/1000)) := by
  have hM : Measurable (fun e : MeshCube₄ => continuousFourthDensity a b c e.2.2.2.2 e.1 e.2.1 e.2.2.1 e.2.2.2.1) :=
    continuousFourthDensity_measurable a b c measurable_snd.snd.snd.snd measurable_fst
      measurable_snd.fst measurable_snd.snd.fst measurable_snd.snd.snd.fst
  refine (integrable_const (2/((1:ℝ)/1000)^6)).mono' hM.aestronglyMeasurable ?_
  filter_upwards [meshMeasure₄_ae ((1:ℝ)/1000)] with e he
  obtain ⟨hn,hb⟩ := continuousFourthDensity_bounds (a := a) (b := b) (c := c) (L := e.2.2.2.2)
    (by norm_num : (0:ℝ) < 1/1000) he.1.1 he.2.1.1 he.2.2.1.1 he.2.2.2.1.1
  rwa [Real.norm_eq_abs,abs_of_nonneg hn]

set_option maxHeartbeats 1000000 in
theorem meshLevel_limit_of_pointwise (a b c : ℝ)
    (hL : ∀ᵐ e ∂meshMeasure₄ (1/1000), 4/7 < e.2.2.2.2 ∧ e.2.2.2.2 ≤ 5/8)
    (h₃ : ∀ᵐ e ∂meshMeasure₃ (1/1000), Tendsto (fun n : ℕ => meshThirdSample (3000*n) a b c e) atTop
      (𝓝 (continuousThirdDensity a b c e.2.2.2 e.1 e.2.1 e.2.2.1)))
    (h₄ : ∀ᵐ e ∂meshMeasure₄ (1/1000), Tendsto (fun n : ℕ => meshFourthSample (3000*n) a b c e) atTop
      (𝓝 (continuousFourthDensity a b c e.2.2.2.2 e.1 e.2.1 e.2.2.1 e.2.2.2.1))) :
    Tendsto (fun n : ℕ => (rectPolicy a b c).gridSurcharge (3000*n) (3*n) (625*n)) atTop
      (𝓝 (continuousSurcharge (1/1000) a b c)) := by
  let H₃ : ℝ := 2/((1:ℝ)/2000)^5
  let H₄ : ℝ := 2/((1:ℝ)/2000)^6
  have hBound₃ (n : ℕ) (hn : 0 < n) : ∀ᵐ e ∂meshMeasure₃ (1/1000), ‖meshThirdSample (3000*n) a b c e‖ ≤ H₃ := by
    filter_upwards [meshMeasure₃_ae ((1:ℝ)/1000)] with e he
    exact meshThirdSample_norm_le _ _ _ _ _ (by norm_num : (0:ℝ) < 1/2000)
      (meshRound_lower_fixedCut hn he.1.1) (meshRound_lower_fixedCut hn he.2.1.1)
      (meshRound_lower_fixedCut hn he.2.2.1.1)
  have hBound₄ (n : ℕ) (hn : 0 < n) : ∀ᵐ e ∂meshMeasure₄ (1/1000), ‖meshFourthSample (3000*n) a b c e‖ ≤ H₄ := by
    filter_upwards [meshMeasure₄_ae ((1:ℝ)/1000),hL] with e he hlevel
    exact meshFourthSample_norm_le _ _ _ _ _ (by norm_num : (0:ℝ) < 1/2000) hlevel.1 hlevel.2
      (meshRound_lower_fixedCut hn he.1.1) (meshRound_lower_fixedCut hn he.2.1.1)
      (meshRound_lower_fixedCut hn he.2.2.1.1) (meshRound_lower_fixedCut hn he.2.2.2.1.1)
  have hm₃ (n : ℕ) := (meshThirdSample_measurable (3000*n) a b c).aestronglyMeasurable
    (μ := meshMeasure₃ (1/1000))
  have hm₄ (n : ℕ) := (meshFourthSample_measurable (3000*n) a b c).aestronglyMeasurable
    (μ := meshMeasure₄ (1/1000))
  have hi₃ (n : ℕ) (hn : 0 < n) := (integrable_const H₃).mono' (hm₃ n) (hBound₃ n hn)
  have hi₄ (n : ℕ) (hn : 0 < n) := (integrable_const H₄).mono' (hm₄ n) (hBound₄ n hn)
  have hdom₃ := tendsto_integral_filter_of_dominated_convergence (fun _ => H₃) (Eventually.of_forall hm₃)
    ((eventually_gt_atTop (0:ℕ)).mono fun n hn => hBound₃ n hn) (integrable_const H₃) h₃
  have hdom₄ := tendsto_integral_filter_of_dominated_convergence (fun _ => H₄) (Eventually.of_forall hm₄)
    ((eventually_gt_atTop (0:ℕ)).mono fun n hn => hBound₄ n hn) (integrable_const H₄) h₄
  have hc₃ := meshMeasure₃_integral (by norm_num : (1:ℝ)/1000 ≤ 5/24) _ (continuousThird_integrable a b c)
  have hc₄ := meshMeasure₄_integral (by norm_num : (1:ℝ)/1000 ≤ 5/24) _ (continuousFourth_integrable a b c)
  rw [hc₃] at hdom₃
  rw [hc₄] at hdom₄
  refine (hdom₃.sub hdom₄).congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  rw [meshThirdSample_integral hn a b c (hi₃ n hn),meshFourthSample_integral hn a b c (hi₄ n hn)]
  exact (rectGrid_eq_meshIntegrals (by omega : 0 < 3000*n) (by omega : 0 < 3*n)
    (by omega : 3*n ≤ 625*n) a b c).symm

end
end Tri.LayerPolicy

end PartSieveMeshIntegralBridge

section PartSieveMeshIntegralLimit

open Filter TripleSwitch
open scoped Topology

namespace Tri.LayerPolicy

theorem meshLevel_limit (a b c : ℝ) :
    Tendsto (fun n : ℕ => (rectPolicy a b c).gridSurcharge (3000*n) (3*n) (625*n)) atTop
      (𝓝 (continuousSurcharge (1/1000) a b c)) :=
  meshLevel_limit_of_pointwise a b c (cube4_level_ae (1/1000))
    (meshThirdSample_pointwise (by norm_num) a b c) (meshFourthSample_pointwise (by norm_num) a b c)

theorem meshLevelLimit_all (A : ℕ) (j : PrimeTriple) : MeshLevelLimit A j :=
  meshLevel_limit (nodeExponent A j.1) (nodeExponent A j.2.1) (nodeExponent A j.2.2)

end Tri.LayerPolicy

end PartSieveMeshIntegralLimit
