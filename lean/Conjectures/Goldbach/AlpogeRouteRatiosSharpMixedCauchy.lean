import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Filter Metric Set
open scoped Topology

/-- A smaller disk whose center can differ from the center of the given disk. -/
private theorem closedBall_subset_openDisk {z : ℂ} {s r : ℝ} (h : ‖z‖ + s < r) :
    closedBall z s ⊆ ball (0 : ℂ) r := by
  intro w hw
  rw [mem_ball_zero_iff]
  calc
    ‖w‖ = ‖z + (w - z)‖ := by rw [add_comm z, sub_add_cancel]
    _ ≤ ‖z‖ + ‖w - z‖ := norm_add_le _ _
    _ ≤ ‖z‖ + s := add_le_add (le_refl _) (mem_closedBall_iff_norm.mp hw)
    _ < r := h

/-- Pass from the Cauchy estimates on smaller circles to the open disk bound. -/
private theorem cauchy_open_disk {g : ℂ → ℂ} {r C : ℝ} (hr : 0 < r)
    (hg : DifferentiableOn ℂ g (ball 0 r)) (hC : ∀ z ∈ ball 0 r, ‖g z‖ ≤ C) :
    ‖deriv g 0‖ ≤ C / r := by
  have hlim : Tendsto (fun s : ℝ => C / s) (𝓝[<] r) (𝓝 (C / r)) :=
    (continuousAt_const.div continuousAt_id hr.ne').tendsto.mono_left nhdsWithin_le_nhds
  apply ge_of_tendsto hlim
  have hpos : ∀ᶠ s in 𝓝[<] r, 0 < s :=
    nhdsWithin_le_nhds (Ioi_mem_nhds hr)
  filter_upwards [hpos, self_mem_nhdsWithin] with s hs hslt
  have hsub : closedBall (0 : ℂ) s ⊆ ball 0 r :=
    closedBall_subset_openDisk (by simpa using (show s < r from hslt))
  exact Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hs (hg.diffContOnCl_ball hsub)
    (fun z hz => hC z (hsub (sphere_subset_closedBall hz)))

/-- The first difference quotients have an error proportional to the step size, with a constant
depending only on the disk and the bound. Apply Cauchy to the second derivative, then apply the
mean value estimate to the first derivative and to the first-order Taylor remainder. -/
private theorem cauchy_diff_quotient_error {g : ℂ → ℂ} {r C : ℝ} {u : ℂ} (hr : 0 < r)
    (hg : DifferentiableOn ℂ g (ball 0 r)) (hC : ∀ z ∈ ball 0 r, ‖g z‖ ≤ C)
    (hu : ‖u‖ < r / 4) (hu0 : u ≠ 0) :
    ‖(g u - g 0) / u - deriv g 0‖ ≤ (2 * C / (r / 2) ^ 2) * ‖u‖ := by
  let M := 2 * C / (r / 2) ^ 2
  let D := deriv g
  have hD : DifferentiableOn ℂ D (ball 0 r) :=
    (hg.analyticOnNhd isOpen_ball).deriv.differentiableOn
  have small (z : ℂ) (hz : z ∈ closedBall (0 : ℂ) ‖u‖) : ‖z‖ ≤ ‖u‖ := by
    simpa using mem_closedBall_iff_norm.mp hz
  have hzBall (z : ℂ) (hz : z ∈ closedBall (0 : ℂ) ‖u‖) : z ∈ ball (0 : ℂ) r :=
    mem_ball_zero_iff.mpr ((small z hz).trans_lt (by linarith))
  have second_bound (z : ℂ) (hz : z ∈ closedBall (0 : ℂ) ‖u‖) : ‖deriv D z‖ ≤ M := by
    have hsub : closedBall z (r / 2) ⊆ ball (0 : ℂ) r :=
      closedBall_subset_openDisk (by linarith [small z hz])
    have h := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le 2
      (show 0 < r / 2 by positivity) (hg.diffContOnCl_ball hsub)
      (fun w hw => hC w (hsub (sphere_subset_closedBall hw)))
    simpa [M, D, show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, Nat.factorial] using h
  have hzero : (0 : ℂ) ∈ closedBall (0 : ℂ) ‖u‖ := mem_closedBall_self (norm_nonneg _)
  have hstep : u ∈ closedBall (0 : ℂ) ‖u‖ := by simp
  have convexDisk : Convex ℝ (closedBall (0 : ℂ) ‖u‖) := convex_closedBall _ _
  have first_bound (z : ℂ) (hz : z ∈ closedBall (0 : ℂ) ‖u‖) :
      ‖D z - D 0‖ ≤ M * ‖u‖ := by
    have h := convexDisk.norm_image_sub_le_of_norm_deriv_le
      (fun w hw => hD.differentiableAt (isOpen_ball.mem_nhds (hzBall w hw)))
      second_bound hzero hz
    rw [sub_zero] at h
    have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0 (mem_ball_self hr))
    exact h.trans (mul_le_mul_of_nonneg_left (small z hz) (by dsimp [M]; positivity))
  have hrem (z : ℂ) (hz : z ∈ closedBall (0 : ℂ) ‖u‖) :
      HasDerivWithinAt (fun w : ℂ => g w - w * D 0) (D z - D 0)
        (closedBall (0 : ℂ) ‖u‖) z :=
    (((hg.differentiableAt (isOpen_ball.mem_nhds (hzBall z hz))).hasDerivAt).sub
      (by simpa using (hasDerivAt_id z).mul_const (D 0))).hasDerivWithinAt
  have h := convexDisk.norm_image_sub_le_of_norm_hasDerivWithin_le
    hrem first_bound hzero hstep
  simp only [zero_mul, sub_zero] at h
  have heq : (g u - g 0) / u - D 0 = (g u - u * D 0 - g 0) / u := by
    field_simp [hu0]
    ring
  change ‖(g u - g 0) / u - D 0‖ ≤ M * ‖u‖
  rw [heq, norm_div, div_le_iff₀ (norm_pos_iff.mpr hu0)]
  exact h

theorem Conjectures.Goldbach.AlpogeRouteRatiosSharpMixedCauchy : (∀ (f : ℂ → ℂ → ℂ) (r C : ℝ), 0 < r → 0 ≤ C →
  (∀ v : ℂ, ‖v‖ < r →
    DifferentiableOn ℂ (fun u : ℂ => f u v) (Metric.ball 0 r)) →
  (∀ u : ℂ, ‖u‖ < r →
    DifferentiableOn ℂ (fun v : ℂ => f u v) (Metric.ball 0 r)) →
  (∀ (u v : ℂ), ‖u‖ < r → ‖v‖ < r → ‖f u v‖ ≤ C) →
  ‖deriv (fun v : ℂ => deriv (fun u : ℂ => f u v) 0) 0‖ ≤ C/r^2) := by
  intro f r C hr _ hu hv hC
  let D := fun v : ℂ => deriv (fun u : ℂ => f u v) 0
  let Q := fun u v : ℂ => (f u v - f 0 v) / u
  let M := 2 * C / (r / 2) ^ 2
  have hsmall : ∀ᶠ u in 𝓝[≠] (0 : ℂ), ‖u‖ < r / 4 := by
    have hball : ∀ᶠ u in 𝓝 (0 : ℂ), u ∈ ball (0 : ℂ) (r / 4) :=
      ball_mem_nhds (0 : ℂ) (show 0 < r / 4 by linarith)
    exact hball.filter_mono nhdsWithin_le_nhds |>.mono fun _ hu => mem_ball_zero_iff.mp hu
  have hnonzero : ∀ᶠ u in 𝓝[≠] (0 : ℂ), u ≠ 0 := self_mem_nhdsWithin
  have hlimit : TendstoUniformlyOn Q D (𝓝[≠] (0 : ℂ)) (ball (0 : ℂ) r) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have hcont : ContinuousAt (fun u : ℂ => M * ‖u‖) 0 :=
      continuousAt_const.mul continuous_norm.continuousAt
    have hε' : ∀ᶠ u in 𝓝[≠] (0 : ℂ), M * ‖u‖ < ε :=
      nhdsWithin_le_nhds (hcont.eventually_lt continuousAt_const (by simpa using hε))
    filter_upwards [hsmall, hnonzero, hε'] with u hur hu0 huε v hvb
    have hvnorm := mem_ball_zero_iff.mp hvb
    rw [dist_comm, dist_eq_norm]
    exact (cauchy_diff_quotient_error hr (hu v hvnorm)
      (fun z hz => hC z v (mem_ball_zero_iff.mp hz) hvnorm) hur hu0).trans_lt huε
  have hQ : ∀ᶠ u in 𝓝[≠] (0 : ℂ), DifferentiableOn ℂ (Q u) (ball (0 : ℂ) r) := by
    filter_upwards [hsmall] with u hur
    exact ((hv u (by linarith)).sub (hv 0 (by simpa using hr))).div_const u
  have hD : DifferentiableOn ℂ D (ball (0 : ℂ) r) :=
    hlimit.tendstoLocallyUniformlyOn.differentiableOn hQ isOpen_ball
  have hDbound (v : ℂ) (hvb : v ∈ ball (0 : ℂ) r) : ‖D v‖ ≤ C / r :=
    cauchy_open_disk hr (hu v (mem_ball_zero_iff.mp hvb))
      (fun z hz => hC z v (mem_ball_zero_iff.mp hz) (mem_ball_zero_iff.mp hvb))
  calc
    ‖deriv D 0‖ ≤ (C / r) / r := cauchy_open_disk hr hD hDbound
    _ = C / r ^ 2 := by rw [div_div, pow_two]
