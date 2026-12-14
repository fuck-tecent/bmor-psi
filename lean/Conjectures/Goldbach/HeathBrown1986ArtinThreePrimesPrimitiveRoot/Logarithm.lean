import Conjectures.Goldbach.HeathBrown1986ArtinThreePrimesPrimitiveRoot.Growth
import Conjectures.Goldbach.AlpogeErhArtinCubicNormTwist229.BorelCaratheodoryPerron

section
/-! Scaled Cauchy bounds on a disc in the right half-plane. -/
noncomputable section
namespace HBFixed
namespace RegDisc
open Metric

theorem center_gt_two {η : ℝ} (hη : 0 < η) (ht : η ≤ 1/1000) :
    2 < center η := by
  rw [center, lt_div_iff₀ hη]
  linarith

theorem scale_pos {η : ℝ} (hη : 0 < η) (ht : η ≤ 1/1000) :
    0 < scale η :=
  mul_pos (by linarith [center_gt_two hη ht]) (by linarith)

theorem radius_pos {η : ℝ} (hη : 0 < η) (ht : η ≤ 1/1000) :
    0 < radius η := by
  rw [radius]
  linarith [center_gt_two hη ht]

theorem inner_re {B R : ℝ} (hR : R < B - 1/2) {s : ℂ}
    (hs : s ∈ closedBall (B:ℂ) R) : 1/2 < s.re := by
  rw [mem_closedBall, dist_eq_norm] at hs
  have h := (Complex.abs_re_le_norm (s - (B:ℂ))).trans hs
  rw [Complex.sub_re, Complex.ofReal_re, abs_le] at h
  linarith [h.1]

theorem shift_mem {η : ℝ} (hs : 0 < scale η) {z : ℂ}
    (hz : z ∈ closedBall (0:ℂ) (radius η / scale η)) :
    shift η z ∈ closedBall (center η : ℂ) (radius η) := by
  rw [mem_closedBall, dist_zero_right, le_div_iff₀ hs] at hz
  rw [mem_closedBall, dist_eq_norm, shift, sub_right_comm, sub_self, zero_sub, norm_neg,
    norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs, mul_comm]
  exact hz

theorem scaled_cauchy {η C : ℝ} (hs : 0 < scale η) (hr : 0 < radius η)
    (m : ℕ) (f : ℂ → ℂ)
    (hf : ∀ s ∈ closedBall (center η:ℂ) (radius η), DifferentiableAt ℂ f s)
    (hb : ∀ s ∈ closedBall (center η:ℂ) (radius η), ‖f s‖ ≤ C) :
    |tcoeff m (fun z => f (shift η z))| ≤ C * (scale η / radius η)^m := by
  have hd : Differentiable ℂ (shift η) := by unfold shift; fun_prop
  have hcomp : DifferentiableOn ℂ (fun z => f (shift η z))
      (closedBall 0 (radius η / scale η)) := by
    intro z hz
    exact ((hf _ (shift_mem hs hz)).comp z (hd z)).differentiableWithinAt
  have hc := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le m (div_pos hr hs)
    (hcomp.diffContOnCl_ball Set.Subset.rfl)
    (fun _ hz => hb _ (shift_mem hs (sphere_subset_closedBall hz)))
  have hfac : 0 < (m.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos m
  rw [tcoeff, abs_div, abs_of_pos hfac, div_le_iff₀ hfac]
  exact ((Complex.abs_re_le_norm _).trans hc).trans_eq (by
    rw [div_pow, div_pow, div_div_eq_mul_div]
    ring)

private theorem euler_point {x : ℝ} (hx : 2 ≤ x) {s : ℂ} (hs : 1/2 < s.re) :
    let A := Real.exp (-(1/2) * Real.log 2)
    DifferentiableAt ℂ (localEuler x) s ∧
      ‖localEuler x s‖ ≤ A / (1 - A) * Real.log x := by
  intro A
  let E : ℂ → ℂ := fun w => Complex.exp (-w * Real.log x)
  have he : Differentiable ℂ E := by unfold E; fun_prop
  have h₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog : Real.log 2 ≤ Real.log x := Real.log_le_log (by norm_num) hx
  have ha : A < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hsE : ‖E s‖ ≤ A := by
    unfold E A
    rw [Complex.norm_exp, Real.exp_le_exp, Complex.mul_re, Complex.neg_re,
      Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    have hprod := mul_le_mul hs.le hlog h₂.le (by linarith)
    linarith
  have hden : 1 - A ≤ ‖1 - E s‖ := by
    calc
      1 - A ≤ ‖(1:ℂ)‖ - ‖E s‖ := by rw [norm_one]; linarith
      _ ≤ _ := norm_sub_norm_le _ _
  have hne : (1 : ℂ) - E s ≠ 0 := norm_pos_iff.mp (by linarith)
  constructor
  · exact ((differentiableAt_const (Real.log x:ℂ)).mul (he s)).div
      ((differentiableAt_const (1:ℂ)).sub (he s)) hne
  · change ‖(Real.log x : ℂ) * E s / (1 - E s)‖ ≤ _
    rw [norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (h₂.trans_le hlog)]
    calc
      _ ≤ Real.log x * A / (1 - A) := by
        have h1 : 0 < 1 - A := by linarith
        have hl : 0 < Real.log x := h₂.trans_le hlog
        have hA : 0 < A := Real.exp_pos _
        gcongr
      _ = A / (1 - A) * Real.log x := by ring

end RegDisc

/-- Uniform geometric bound for the two local compensating terms. -/
theorem abs_atom_radius (η : ℝ) (hη : 0 < η) (ht : η ≤ 1/1000) :
    ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ, ∀ x : ℝ, 2 ≤ x →
      |atom η m x| ≤ C * Real.log x * (scale η / radius η)^m := by
  let A := Real.exp (-(1/2) * Real.log 2)
  have ha : A < 1 := Real.exp_lt_one_iff.mpr (by linarith [Real.log_pos (show (1:ℝ)<2 by norm_num)])
  refine ⟨A / (1-A), div_pos (Real.exp_pos _) (by linarith), ?_⟩
  intro m x hx
  have hr : radius η < center η - 1/2 := by rw [radius]; linarith
  exact RegDisc.scaled_cauchy (RegDisc.scale_pos hη ht) (RegDisc.radius_pos hη ht) m
    (localEuler x) (fun _ hz => (RegDisc.euler_point hx (RegDisc.inner_re hr hz)).1)
    (fun _ hz => (RegDisc.euler_point hx (RegDisc.inner_re hr hz)).2)

end HBFixed
end
end

section
noncomputable section
namespace HBFixed
open NumberField
open scoped Classical

/-- The trace over the rational field is the identity. -/
theorem clears_rat : Clears ℚ 2 := by
  have hB : (1 : Submodule (𝓞 ℚ) ℚ).restrictScalars ℤ =
      Submodule.span ℤ (Set.range (integralBasis ℚ)) := by
    ext x
    change x ∈ (1 : Submodule (𝓞 ℚ) ℚ) ↔ _
    rw [Submodule.mem_one, mem_span_integralBasis]
    rfl
  intro i
  have hx : (integralBasis ℚ).traceDual i ∈
      Submodule.traceDual ℤ ℚ (1 : Submodule (𝓞 ℚ) ℚ) := by
    change _ ∈ (Submodule.traceDual ℤ ℚ (1 : Submodule (𝓞 ℚ) ℚ)).restrictScalars ℤ
    rw [Submodule.traceDual_span_of_basis ℤ _ (integralBasis ℚ) hB]
    exact Submodule.subset_span ⟨i, rfl⟩
  have hi := (Submodule.mem_traceDual_iff_isIntegral.mp hx) 1
    (Submodule.mem_one.mpr ⟨1, map_one _⟩)
  rw [Algebra.traceForm_apply, mul_one, Algebra.trace_self_apply] at hi
  exact (isIntegral_natCast 2).mul hi

end HBFixed
end
end

section
/-!
A uniform bound for logarithmic derivatives on a compact disc.

Adapted from the method of alexivy in BorelCaratheodoryPerron, Apache-2.0.
https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/74f874a9df17a7f0a7f4c67391967b03e6c8456f
The logarithm here is translated by its value at the center before applying
Borel–Carathéodory. This removes the need for an argument bound.
-/
noncomputable section
namespace HBFixed
namespace RegDisc
open Metric

private theorem log_slope {c s : ℂ} {R δ M : ℝ} (hR : 0 < R) (hδ : 0 < δ)
    (hM : 0 < M) (hs : dist s c ≤ R - 2*δ) {f : ℂ → ℂ}
    (hf : Differentiable ℂ f) (hn : ∀ z ∈ ball c R, f z ≠ 0)
    (hfc : 1 ≤ ‖f c‖) (hbd : ∀ z ∈ closedBall c R, ‖f z‖ ≤ Real.exp M) :
    ‖regDer f s‖ ≤ 2 * M * R / δ / δ := by
  obtain ⟨g, hg, _, hge⟩ := AlpogeCubic229.exists_holomorphic_log_on_ball hR
    hf.differentiableOn hn
  let L : ℂ → ℂ := fun z => g z - g c
  have hL (z : ℂ) (hz : z ∈ ball c R) :
      HasDerivAt L (deriv f z / f z) z := (hg z hz).sub_const _
  have hd : DifferentiableOn ℂ L (ball c R) :=
    fun z hz => (hL z hz).differentiableAt.differentiableWithinAt
  have hcre : 0 ≤ (g c).re := by
    rw [← Real.one_le_exp_iff, ← Complex.norm_exp, hge c (mem_ball_self hR)]
    exact hfc
  let G : ℂ → ℂ := fun w => L (c + w)
  have hplus {w : ℂ} (hw : w ∈ ball 0 R) : c + w ∈ ball c R := by
    simpa [mem_ball, dist_eq_norm] using hw
  have hdG : DifferentiableOn ℂ G (ball 0 R) := by
    intro w hw
    have hw' : HasDerivAt (fun u : ℂ => c + u) 1 w := (hasDerivAt_id w).const_add c
    exact ((hL _ (hplus hw)).comp w hw').differentiableAt.differentiableWithinAt
  have hbG : Set.MapsTo G (ball 0 R) {z : ℂ | z.re ≤ M} := by
    intro w hw
    have hcw := hplus hw
    have hu := hbd _ (ball_subset_closedBall hcw)
    rw [← hge _ hcw, Complex.norm_exp, Real.exp_le_exp] at hu
    change (g (c+w) - g c).re ≤ M
    rw [Complex.sub_re]
    linarith
  have hnear (z : ℂ) (hz : z ∈ closedBall s δ) : dist z c ≤ R - δ := by
    rw [mem_closedBall] at hz
    linarith [dist_triangle z s c]
  have hsub : closedBall s δ ⊆ ball c R := by
    intro z hz
    rw [mem_ball]
    linarith [hnear z hz]
  have hh : ∀ z ∈ sphere s δ, ‖L z‖ ≤ 2 * M * R / δ := by
    intro z hz
    have hzc := hnear z (sphere_subset_closedBall hz)
    rw [dist_eq_norm] at hzc
    have hw : z - c ∈ ball (0:ℂ) R := by
      rw [mem_ball, dist_zero_right]
      linarith
    have hb := Complex.borelCaratheodory_zero hM hdG hbG hR hw (by simp [G,L])
    have heq : G (z - c) = L z := by simp [G]
    rw [heq] at hb
    refine hb.trans ?_
    gcongr <;> linarith
  have hh' := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hδ
    (hd.diffContOnCl_ball hsub) hh
  rw [(hL s (hsub (mem_closedBall_self hδ.le))).deriv] at hh'
  rwa [regDer, norm_neg]

private theorem center_norm {K : Type} [Field K] [NumberField K] {f : ℂ → ℂ}
    (hf : IsReg K f) {B : ℝ} (hB : 2 < B) : 1 ≤ ‖f (B:ℂ)‖ := by
  have hb : 1 < B := by linarith
  rw [hf.2.1 _ (by simpa using hb), norm_mul]
  apply one_le_mul_of_one_le_of_one_le _ (zeta_ge_one K B hb)
  refine le_trans ?_ (Complex.re_le_norm _)
  rw [Complex.sub_re, Complex.ofReal_re, Complex.one_re]
  linarith

end RegDisc
open RegDisc

/-- The coefficient constant is independent of the field and its trace denominator. -/
theorem reg_coeff_bound (hgrowth : CompactGrowth) (η : ℝ) (hη : 0 < η) (ht : η ≤ 1/1000) :
    ∃ C : ℝ, 0 < C ∧ ∀ (K : Type) [Field K] [NumberField K] (D : ℕ), 2 ≤ D →
      Clears K D → ∀ g : ℂ → ℂ, IsReg K g → ∀ m : ℕ,
      |singleBound η m g| ≤ C * (Module.finrank ℚ K:ℝ) * Real.log (D:ℝ) *
        (scale η / radius η)^m := by
  let R := radius η + η
  let δ := η/2
  have hδ : 0 < δ := half_pos hη
  have hr := radius_pos hη ht
  have hR : 0 < R := add_pos hr hη
  have hR' : R < center η - 1/2 := by unfold R radius; linarith
  have hB := center_gt_two hη ht
  obtain ⟨C,hC,hup⟩ := hgrowth (center η) R (by linarith) hR hR'
  refine ⟨2 * C * R / δ / δ, by positivity, ?_⟩
  intro K _ _ D hD hclear g hg m
  have hn : 0 < (Module.finrank ℚ K:ℝ) :=
    by exact_mod_cast (Module.finrank_pos (R := ℚ) (M := K))
  have hl : 0 < Real.log (D:ℝ) := Real.log_pos (by exact_mod_cast (show 1 < D by omega))
  refine scaled_cauchy (scale_pos hη ht) hr m (regDer g) ?_ ?_
  · intro s hs
    have hs' : 1/2 < s.re := inner_re ((le_add_of_nonneg_right hη.le).trans_lt hR') hs
    exact ((hg.1.deriv s).div (hg.1 s) (hg.2.2 s hs')).neg
  · intro s hs
    rw [Metric.mem_closedBall] at hs
    have hdist : dist s (center η:ℂ) ≤ R - 2 * δ := by unfold R δ; linarith
    have hne : ∀ z ∈ Metric.ball (center η:ℂ) R, g z ≠ 0 :=
      fun z hz => hg.2.2 z (inner_re hR' (Metric.ball_subset_closedBall hz))
    have hd := log_slope hR hδ (mul_pos (mul_pos hC hn) hl) hdist hg.1 hne
      (center_norm hg hB) (hup K D hD hclear g hg.1 hg.2.1)
    exact hd.trans_eq (by ring)

end HBFixed
end
end

section
/-! The identical pole contributes the same coefficient for both fields. -/
noncomputable section
namespace HBFixed

private theorem total_decompose {K : Type} [Field K] [NumberField K]
    {g : ℂ → ℂ} (hg : IsReg K g) {η : ℝ} (hη : 0 < η) (ht : η ≤ 1/1000) (m : ℕ) :
    total η m g = singleBound η m g + tcoeff m (fun z => 1 / (shift η z - 1)) := by
  have hs : 1 < (shift η 0).re := by
    simp only [shift, mul_zero, sub_zero, Complex.ofReal_re]
    linarith [RegDisc.center_gt_two hη ht]
  have hn : g (shift η 0) ≠ 0 := hg.2.2 _ (by linarith)
  have hp : shift η 0 - 1 ≠ 0 := by
    intro he
    rw [sub_eq_zero.mp he, Complex.one_re] at hs
    exact lt_irrefl _ hs
  have hshift : Differentiable ℂ (shift η) := by unfold shift; fun_prop
  have ha := hshift.analyticAt 0
  have hreg : AnalyticAt ℂ (fun z => regDer g (shift η z)) 0 :=
    (((hg.1.deriv.analyticAt _).div (hg.1.analyticAt _) hn).neg).comp ha
  have hpole : AnalyticAt ℂ (fun z => 1 / (shift η z - 1)) 0 :=
    (analyticAt_const (v := (1:ℂ))).div (ha.sub (analyticAt_const (v := (1:ℂ)))) hp
  unfold total singleBound tcoeff
  rw [iteratedDeriv_fun_add hreg.contDiffAt hpole.contDiffAt, Complex.add_re, add_div]

/-- Cancellation takes place before any absolute values are introduced. -/
theorem total_sub_eq {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
    {g h : ℂ → ℂ} (hg : IsReg K g) (hh : IsReg L h)
    {η : ℝ} (hη : 0 < η) (ht : η ≤ 1/1000) (m : ℕ) :
    total η m g - total η m h = singleBound η m g - singleBound η m h := by
  rw [total_decompose hg hη ht, total_decompose hh hη ht, add_sub_add_right_eq_sub]

private theorem window_price {A B x T u v w y : ℝ}
    (hA : 0 < A) (hB : 0 < B) (hx : 2 < x) (hT : 0 ≤ T)
    (hu : |u| ≤ A * x * Real.log (2*x) * T)
    (hv : |v| ≤ A * Real.log 2 * T)
    (hw : |w| ≤ B * Real.log 2 * T)
    (hy : |y| ≤ B * Real.log x * T) :
    u - v + w + y ≤ (3*A + 2*B) * (x * Real.log x * T) := by
  have hx1 : 1 ≤ x := by linarith
  have hx0 : 0 < x := by linarith
  have hl : Real.log 2 ≤ Real.log x := Real.log_le_log (by norm_num) hx.le
  have hxl : Real.log x ≤ x * Real.log x :=
    le_mul_of_one_le_left (Real.log_nonneg hx1) hx1
  have hu' : u ≤ 2 * A * (x * Real.log x * T) := by
    rw [Real.log_mul (by norm_num) hx0.ne'] at hu
    calc
      u ≤ |u| := le_abs_self _
      _ ≤ _ := hu
      _ ≤ A * x * (2 * Real.log x) * T := by gcongr; linarith
      _ = _ := by ring
  have hv' : -v ≤ A * (x * Real.log x * T) := by
    rw [← mul_assoc]
    exact ((neg_le_abs v).trans hv).trans (by gcongr; exact hl.trans hxl)
  have hw' : w ≤ B * (x * Real.log x * T) := by
    rw [← mul_assoc]
    exact ((le_abs_self w).trans hw).trans (by gcongr; exact hl.trans hxl)
  have hy' : y ≤ B * (x * Real.log x * T) := by
    rw [← mul_assoc]
    exact ((le_abs_self y).trans hy).trans (by gcongr)
  rw [sub_eq_add_neg]
  exact (add_le_add (add_le_add (add_le_add hu' hv') hw') hy').trans_eq (by ring)

/-- Uniform bound for the regularized difference with two local corrections. -/
theorem window_bound (hgrowth : CompactGrowth) (η : ℝ) (hη : 0 < η) (ht : η ≤ 1/1000) :
    ∃ C : ℝ, 0 < C ∧ ∀ (K : Type) [Field K] [NumberField K] (q : ℕ), 2 < q →
      Module.finrank ℚ K = q → Clears K (2*q) → ∀ g h : ℂ → ℂ,
      IsReg K g → IsReg ℚ h → ∀ m : ℕ,
      total η m g - total η m h + atom η m 2 + atom η m (q:ℝ) ≤
        C * ((q:ℝ) * Real.log (q:ℝ) * (scale η / radius η)^m) := by
  obtain ⟨A,hA,hreg⟩ := reg_coeff_bound hgrowth η hη ht
  obtain ⟨B,hB,hatom⟩ := abs_atom_radius η hη ht
  refine ⟨3*A + 2*B, by positivity, ?_⟩
  intro K _ _ q hq hdeg hclear g h hg hh m
  have hq' : 2 < (q:ℝ) := by exact_mod_cast hq
  have hu := hreg K (2*q) (by omega) hclear g hg m
  rw [hdeg, Nat.cast_mul, Nat.cast_ofNat] at hu
  have hv := hreg ℚ 2 le_rfl clears_rat h hh m
  rw [Module.finrank_self, Nat.cast_one, mul_one, Nat.cast_ofNat] at hv
  rw [total_sub_eq hg hh hη ht]
  exact window_price hA hB hq'
    (pow_nonneg (div_nonneg (RegDisc.scale_pos hη ht).le (RegDisc.radius_pos hη ht).le) _)
    hu hv (hatom m 2 le_rfl) (hatom m _ hq'.le)

end HBFixed
end
end
