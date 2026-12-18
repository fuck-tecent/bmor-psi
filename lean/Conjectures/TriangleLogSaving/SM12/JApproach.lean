import Conjectures.TriangleLogSaving.SM12.JDefs
import Conjectures.TriangleLogSaving.SM12.JMass

open Filter Metric MeasureTheory Set
open scoped Topology

noncomputable section
namespace Mesh12.Jensen

theorem approach {D : Set ℂ} (hD : IsCompact D) {w f : ℂ → ℂ} (hw : Test D w)
    (hf : ∀ z ∈ D, AnalyticAt ℂ f z ∧ analyticOrderAt f z ≠ ⊤) :
    let g := D.indicator (fun z => Real.log ‖f z‖)
    Tendsto (fun r : ℝ =>
      (∫ z : ℂ, ((Real.circleAverage g z r - g z : ℝ):ℂ) * w z) / (mass r:ℂ))
      (𝓝[>] 0) (𝓝 (trace D w f)) := by
  classical
  dsimp
  let g := D.indicator (fun z => Real.log ‖f z‖)
  obtain ⟨s, hs⟩ := roots hD hf
  obtain ⟨hwc, _, ⟨ρ,hρ,hball⟩, _⟩ := hw
  let n := fun a : ℂ => (analyticOrderNatAt f a : ℂ)
  have htrace : trace D w f = ∑ a ∈ s, n a * w a := by
    unfold trace
    rw [finsum_eq_sum_of_support_subset _ (s := s)]
    · exact Finset.sum_congr rfl (fun a ha => ite_eq_left ((hs a).mp ha).1)
    · intro z hz
      simp only [Function.mem_support] at hz
      by_cases hzD : z ∈ D
      · refine (hs z).mpr ⟨hzD, apply_eq_zero_of_analyticOrderNatAt_ne_zero ?_⟩
        intro he
        apply hz
        simp [hzD,he]
      · exact False.elim (hz (by simp [hzD]))
  let F : ℝ → ℂ → ℂ := fun r a => (∫ z : ℂ, (kern r (z-a):ℂ) * w z) / (mass r:ℂ)
  have hlim : Tendsto (fun r => ∑ a ∈ s, n a * F r a)
      (𝓝[>] (0:ℝ)) (𝓝 (∑ a ∈ s, n a * w a)) := by
    apply tendsto_finsetSum
    intro a _
    exact tendsto_const_nhds.mul (approx w hwc a)
  rw [htrace]
  apply hlim.congr'
  have hrho : Ioo (0:ℝ) (min ρ 1) ∈ 𝓝[>] 0 := Ioo_mem_nhdsGT (lt_min hρ zero_lt_one)
  filter_upwards [hrho] with r hr
  have hr₀ := hr.1
  have hr₁ : r ≤ 1 := hr.2.le.trans (min_le_right _ _)
  have hrρ : r ≤ ρ := hr.2.le.trans (min_le_left _ _)
  have hae : ∀ᵐ z : ℂ, z ∉ (s : Set ℂ) := s.finite_toSet.countable.ae_notMem volume
  have hInt : (∫ z : ℂ, ((Real.circleAverage g z r - g z : ℝ):ℂ)*w z) =
      ∫ z : ℂ, ∑ a ∈ s, n a * ((kern r (z-a):ℂ) * w z) := by
    apply integral_congr_ae
    filter_upwards [hae] with z hz
    by_cases hwz : w z = 0
    · simp [hwz]
    · have hsub : closedBall z r ⊆ D :=
        (closedBall_subset_closedBall hrρ).trans (hball z hwz)
      have hzD : z ∈ D := hsub (mem_closedBall_self hr₀.le)
      have hzF : f z ≠ 0 := fun he => hz ((hs z).mpr ⟨hzD,he⟩)
      have hav : Real.circleAverage g z r =
          Real.circleAverage (fun a => Real.log ‖f a‖) z r := by
        apply Real.circleAverage_congr_sphere
        intro a ha
        rw [abs_of_pos hr₀] at ha
        exact indicator_of_mem (hsub (sphere_subset_closedBall ha)) _
      have hz1 : g z = Real.log ‖f z‖ := indicator_of_mem hzD _
      rw [hav, hz1, identity hf hs hr₀ hsub hzF]
      push_cast
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro a _
      simp only [n,mul_assoc]
  have hsum : (∫ z : ℂ, ∑ a ∈ s, n a * ((kern r (z-a):ℂ) * w z)) =
      ∑ a ∈ s, n a * ∫ z : ℂ, (kern r (z-a):ℂ) * w z := by
    rw [integral_finsetSum]
    · simp_rw [integral_const_mul]
    · intro a _
      exact (approx_integrable w hwc a hr₀ hr₁).const_mul _
  change (∑ a ∈ s, n a * F r a) =
      (∫ z : ℂ, ((Real.circleAverage g z r - g z : ℝ):ℂ)*w z) / (mass r:ℂ)
  rw [hInt,hsum,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro a _
  simp [F,mul_div_assoc]

end Mesh12.Jensen
