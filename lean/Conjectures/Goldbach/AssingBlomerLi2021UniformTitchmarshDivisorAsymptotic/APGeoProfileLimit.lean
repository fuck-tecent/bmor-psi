import Conjectures.Goldbach.AssingBlomerLi2021UniformTitchmarshDivisorAsymptotic.APGeoProfileLift

/-! Passage from the rectangular grid to the smooth family. The absolute
majorant comes from a single unweighted orbital profile. -/

noncomputable section
open Finset Filter MeasureTheory Dwork.Tau.Mean.Geom
open scoped Topology Classical
namespace TDAP.Geo.Grid

variable {cs : Finset ℤ} {S : Finset ℕ} {w : ℤ → ℕ → ℂ} {z : ℤ → ℝ}
    {T Y : ℝ} {l σ : ℤ} {κ A M : ℝ} {f : Family}

theorem smooth_eval (hb : BasicBound cs S w z T Y l σ κ A)
    (β₁ β₂ : Beta) (hg : inside κ β₁ β₂)
    (hs : ∀ u : ℝ, ∀ t : Domain, β₁ (t.1.1,t.2) ≠ 0 →
      β₂ (t.1.2,t.2-u/(t.1.1*t.1.2)) ≠ 0 → chart u t ∈ region)
    (hM : 0 ≤ M) (hf : ∀ n ∈ S, Smooth univ (f n) M) :
    ‖integralSum cs S w z (line T Y l σ f β₁ β₂)‖ ≤ A * (M * 21^4) := by
  let F : ℕ → Family := fun N n x => f n (roundAt (N+1) univ x)
  have hstep (N : ℕ) : Steps S (F N) (M * 21^4) := by
    simpa only [card_univ,Fintype.card_fin] using
      steps S (Nat.succ_pos N) univ f M hM hf
  have htest (N : ℕ) := (hstep N).evaluate hb β₁ β₂ hg
  have hl (n : ℕ) (hn : n ∈ S) (u : ℝ) :
      Tendsto (fun N => ∫ t, line T Y l σ (F N) β₁ β₂ n u t)
        atTop (𝓝 (∫ t, line T Y l σ f β₁ β₂ n u t)) := by
    let g := weight β₁ β₂ T Y l (σ*n) u
    have hgi : Integrable g := profile_integrable hg.1 hg.2.1 T Y l (σ*n) u
    apply tendsto_integral_of_dominated_convergence (fun t => M * 21^4 * ‖g t‖)
      (fun N => ((htest N).1 n hn u).aestronglyMeasurable) (hgi.norm.const_mul _)
    · intro N
      filter_upwards with t
      unfold line
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right ((hstep N).norm_le n hn _).2 (norm_nonneg _)
    · filter_upwards with t
      by_cases h₁ : β₁ (t.1.1,t.2) = 0
      · simp [line,weight,h₁]
      by_cases h₂ : β₂ (t.1.2,t.2-u/(t.1.1*t.1.2)) = 0
      · simp [line,weight,h₂]
      have hr := hs u t h₁ h₂
      have hx : chart u t ∈ face univ :=
        fun i => by simpa [Set.mem_Icc] using abs_le.mp (hr i)
      exact (((hf n hn _ hx).1.continuousAt.tendsto.comp
        ((round_tendsto hr).comp (tendsto_add_atTop_nat 1))).mul_const (g t))
  have hlim : Tendsto (fun N => integralSum cs S w z (line T Y l σ (F N) β₁ β₂))
      atTop (𝓝 (integralSum cs S w z (line T Y l σ f β₁ β₂))) :=
    tendsto_finsetSum cs (fun c _ => tendsto_finsetSum S
      (fun n hn => (hl n hn (z c)).const_mul (w c n)))
  exact le_of_tendsto hlim.norm (Eventually.of_forall fun N => (htest N).2)

end TDAP.Geo.Grid
end
