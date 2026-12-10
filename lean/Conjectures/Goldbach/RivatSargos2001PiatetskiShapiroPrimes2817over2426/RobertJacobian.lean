import Conjectures.Goldbach.RivatSargos2001PiatetskiShapiroPrimes2817over2426.RobertCrossRectangle

/-! Control of the two successive changes of variables in Part I, §6.
The Jacobian has size Δ⁶, before summing over the dual rectangles. -/
namespace RivatSargos2001
open MeasureTheory
noncomputable section

private theorem rs_dualX_derivative {a : ℝ} (ha : a ≠ 0) :
    HasDerivAt rsDualX (-(1/(4*a^2))) a := by
  have hh := (hasDerivAt_inv ha).const_mul (1/4:ℝ)
  convert! hh using 1
  · funext t
    unfold rsDualX
    ring
  · ring

/-- The reciprocal quadratic coefficient contributes a scale factor Δ². -/
theorem rs_reciprocal_substitution {Δ : ℝ} (hΔ : 0 < Δ) {F : ℝ → ℝ}
    (hf : Continuous F) (hp : ∀ x, 0 ≤ F x) :
    (∫ a : ℝ in Δ..2*Δ, F (rsDualX a)) ≤ 16*Δ^2 *
      (∫ x : ℝ in 1/(8*Δ)..1/(4*Δ), F x) := by
  have hab : Δ ≤ 2*Δ := by linarith
  have hne {a : ℝ} (ha : a ∈ Set.uIcc Δ (2*Δ)) : a ≠ 0 := by
    rw [Set.uIcc_of_le hab] at ha
    exact (hΔ.trans_le ha.1).ne'
  have hX : ContinuousOn rsDualX (Set.uIcc Δ (2*Δ)) := by
    intro a ha
    exact (rs_dualX_derivative (hne ha)).continuousAt.continuousWithinAt
  have hD : ContinuousOn (fun a : ℝ => 1/(4*a^2)) (Set.uIcc Δ (2*Δ)) :=
    continuousOn_const.div (continuousOn_const.mul (continuousOn_id.pow 2)) (fun a ha => by
      change (4:ℝ)*a^2 ≠ 0
      exact mul_ne_zero (by norm_num) (pow_ne_zero 2 (hne ha)))
  have hcomp := intervalIntegral.integral_comp_mul_deriv (fun a ha => rs_dualX_derivative (hne ha))
    hD.neg hf
  have he : (∫ a : ℝ in Δ..2*Δ, F (rsDualX a) * (1/(4*a^2))) =
      ∫ x : ℝ in 1/(8*Δ)..1/(4*Δ), F x := by
    change (∫ a : ℝ in Δ..2*Δ, F (rsDualX a) * -(1/(4*a^2))) = _ at hcomp
    simp_rw [mul_neg,intervalIntegral.integral_neg] at hcomp
    have ha : rsDualX (2*Δ) = 1/(8*Δ) := by unfold rsDualX; ring
    change _ = ∫ x : ℝ in rsDualX Δ..rsDualX (2*Δ), F x at hcomp
    rw [intervalIntegral.integral_symm (rsDualX (2*Δ)) (rsDualX Δ),neg_inj,ha] at hcomp
    exact hcomp
  rw [← he,← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_mono_on hab (hf.comp_continuousOn hX |>.intervalIntegrable)
    ((continuousOn_const.mul ((hf.comp_continuousOn hX).mul hD)).intervalIntegrable)
  intro a ha
  have ha0 := hΔ.trans_le ha.1
  have hh := pow_le_pow_left₀ ha0.le ha.2 2
  have hratio : 1 ≤ 16*Δ^2*(1/(4*a^2)) := by
    field_simp
    nlinarith only [hh]
  have hn := mul_le_mul_of_nonneg_left hratio (hp (rsDualX a))
  change F (rsDualX a) ≤ 16*Δ^2*(F (rsDualX a)*(1/(4*a^2)))
  linarith only [hn]

/-- The rescaling of the quartic coefficient and widening its small interval
contributes at most 256 Δ⁴, uniformly for Δ ≤ a ≤ 2Δ. -/
theorem rs_quartic_window_substitution {Δ a G T : ℝ} (hΔ : 0 < Δ)
    (ha : a ∈ Set.Icc Δ (2*Δ)) (hG : 0 ≤ G) (hT : 0 ≤ T) (hsize : G ≤ 16*Δ^4*T)
    {F : ℝ → ℝ} (hf : Continuous F) (hp : ∀ x, 0 ≤ F x) :
    (∫ g : ℝ in -G..G, F (rsDualY a g)) ≤ 256*Δ^4*(∫ y : ℝ in -T..T, F y) := by
  have ha0 := hΔ.trans_le ha.1
  let C := 16*a^4
  have hC : 0 < C := by dsimp [C]; positivity
  have he : (∫ g : ℝ in -G..G, F (rsDualY a g)) = C*(∫ y : ℝ in -(G/C)..G/C, F y) := by
    have hh (g : ℝ) : rsDualY a g = (-1/C)*g := by unfold rsDualY; dsimp [C]; ring
    simp_rw [hh]
    rw [intervalIntegral.integral_comp_mul_left F (by positivity : -1/C ≠ 0),smul_eq_mul]
    rw [show -1/C*(-G)=G/C by ring,show -1/C*G= -(G/C) by ring,intervalIntegral.integral_symm]
    field_simp
  have hbound : G/C ≤ T := by
    apply (div_le_iff₀ hC).mpr
    have hpow := pow_le_pow_left₀ hΔ.le ha.1 4
    have hh := mul_le_mul_of_nonneg_right hpow hT
    dsimp [C]; linarith only [hsize,hh]
  have hpow := pow_le_pow_left₀ ha0.le ha.2 4
  rw [he]
  apply mul_le_mul
  · dsimp [C]; linarith only [hpow]
  · exact intervalIntegral.integral_mono_interval (by linarith) (neg_le_self (div_nonneg hG hC.le))
      hbound (Filter.Eventually.of_forall hp) (hf.intervalIntegrable _ _)
  · exact intervalIntegral.integral_nonneg (neg_le_self (div_nonneg hG hC.le)) (fun y _ => hp y)
  · positivity

/-- The precise Δ⁶ density gain on the critical parameter rectangle. The
outer variable in the right hand integral is the reciprocal quadratic
frequency, matching the iterated substitution. -/
theorem rs_cross_pullback (H : ℝ → ℝ → ℝ) (hH : Continuous H.uncurry) (hp : ∀ x y, 0 ≤ H x y)
    {Δ N : ℝ} (hΔ : 0 < Δ) (hN : 0 < N) :
    (∫ a : ℝ in Δ..2*Δ, ∫ g : ℝ in -(1/N^3)..1/N^3, H (rsDualX a) (rsDualY a g)) ≤
      4096*Δ^6*(∫ x : ℝ in 1/(8*Δ)..1/(4*Δ), ∫ y : ℝ in -(1/(2*Δ*(2*Δ*N)^3))..1/(2*Δ*(2*Δ*N)^3), H x y) := by
  let G := 1/N^3
  let T := 1/(2*Δ*(2*Δ*N)^3)
  have hG : 0 ≤ G := by dsimp [G]; positivity
  have hT : 0 ≤ T := by dsimp [T]; positivity
  have hsize : G = 16*Δ^4*T := by dsimp [G,T]; field_simp; ring
  let F := fun x => ∫ y : ℝ in -T..T, H x y
  have hF : Continuous F := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hH _ _
  have hFp (x : ℝ) : 0 ≤ F x := intervalIntegral.integral_nonneg (neg_le_self hT) (fun y _ => hp x y)
  let w := fun a => max Δ a
  have hw : Continuous w := continuous_const.max continuous_id
  have hw0 (a : ℝ) : 0 < w a := hΔ.trans_le (le_max_left _ _)
  have hx : Continuous (fun a => rsDualX (w a)) := continuous_const.div (continuous_const.mul hw)
    (fun a => by change (4:ℝ)*w a ≠ 0; exact mul_ne_zero (by norm_num) (hw0 a).ne')
  have hcl : Continuous (fun p : ℝ × ℝ => H (rsDualX (w p.1)) (rsDualY (w p.1) p.2)) := by
    change Continuous (H.uncurry ∘ (fun p : ℝ × ℝ => (rsDualX (w p.1), rsDualY (w p.1) p.2)))
    apply hH.comp
    apply (hx.comp continuous_fst).prodMk
    exact continuous_snd.neg.div (continuous_const.mul ((hw.comp continuous_fst).pow 4))
      (fun p => by change (16:ℝ)*(w p.1)^4 ≠ 0; exact mul_ne_zero (by norm_num) (pow_ne_zero 4 (hw0 p.1).ne'))
  have hLI : Continuous (fun a => ∫ g : ℝ in -G..G, H (rsDualX (w a)) (rsDualY (w a) g)) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun a g => H (rsDualX (w a)) (rsDualY (w a) g)) hcl _ _
  have hab : Δ ≤ 2*Δ := by linarith
  have hclip (a : ℝ) (ha : a ∈ Set.uIcc Δ (2*Δ)) : w a = a :=
    max_eq_right ((Set.uIcc_of_le hab ▸ ha).1)
  have hchange : (∫ a : ℝ in Δ..2*Δ, ∫ g : ℝ in -G..G, H (rsDualX (w a)) (rsDualY (w a) g)) =
      (∫ a : ℝ in Δ..2*Δ, ∫ g : ℝ in -G..G, H (rsDualX a) (rsDualY a g)) :=
    intervalIntegral.integral_congr fun a ha => by rw [hclip a ha]
  change (∫ a : ℝ in Δ..2*Δ, ∫ g : ℝ in -G..G, H (rsDualX a) (rsDualY a g)) ≤
    4096*Δ^6*(∫ x : ℝ in 1/(8*Δ)..1/(4*Δ), F x)
  rw [← hchange]
  calc
    _ ≤ ∫ a : ℝ in Δ..2*Δ, 256*Δ^4*F (rsDualX (w a)) := by
      apply intervalIntegral.integral_mono_on hab (hLI.intervalIntegrable _ _)
        ((continuous_const.mul (hF.comp hx)).intervalIntegrable _ _)
      intro a ha
      change (∫ g : ℝ in -G..G, H (rsDualX (w a)) (rsDualY (w a) g)) ≤ 256*Δ^4*F (rsDualX (w a))
      rw [show w a = a from max_eq_right ha.1]
      exact rs_quartic_window_substitution hΔ ha hG hT hsize.le (hH.uncurry_left _) (hp _)
    _ = 256*Δ^4*(∫ a : ℝ in Δ..2*Δ, F (rsDualX a)) := by
      rw [intervalIntegral.integral_const_mul]
      congr 1
      exact intervalIntegral.integral_congr fun a ha => by rw [hclip a ha]
    _ ≤ 256*Δ^4*(16*Δ^2*(∫ x : ℝ in 1/(8*Δ)..1/(4*Δ), F x)) :=
      mul_le_mul_of_nonneg_left (rs_reciprocal_substitution hΔ hF hFp) (by positivity)
    _ = _ := by ring

set_option maxHeartbeats 600000 in
/-- Pullback of the exact maximal dual-phase integrand, including its rational
sextic coefficient. The reciprocal is continuous throughout the integration
domain. -/
theorem rs_cross_max_pullback (S : Finset ℕ) (K : ℕ) {Δ N : ℝ} (hΔ : 0 < Δ) (hN : 0 < N) :
    (∫ a : ℝ in Δ..2*Δ, ∫ g : ℝ in -(1/N^3)..1/N^3, rsCrossMax S K (rsDualX a) (rsDualY a g)) ≤
      4096*Δ^6*(∫ x : ℝ in 1/(8*Δ)..1/(4*Δ), ∫ y : ℝ in -(1/(2*Δ*(2*Δ*N)^3))..1/(2*Δ*(2*Δ*N)^3), rsCrossMax S K x y) := by
  let X := 1/(8*Δ)
  have hX : 0 < X := by dsimp [X]; positivity
  let H := fun x y => rsCrossMax S K (max X x) y
  have hH : Continuous H.uncurry := by
    change Continuous (fun p : ℝ × ℝ => rsCrossMax S K (max X p.1) p.2)
    unfold rsCrossMax
    apply Continuous.finset_sup'_apply
    intro q _
    unfold rsPrefix LeanLab.BakerHarmanPintz1997.PortedVanDerCorput.eK
    have hne (p : ℝ × ℝ) : max X p.1 ≠ 0 := (hX.trans_le (le_max_left _ _)).ne'
    fun_prop (disch := (solve | apply hne))
  have hp (x y : ℝ) : 0 ≤ H x y := by
    let f := fun n : ℕ => LeanLab.BakerHarmanPintz1997.PortedVanDerCorput.eK
      (max X x*(n:ℝ)^2+y*(n:ℝ)^4+4*y^2/(max X x)*(n:ℝ)^6)
    change 0 ≤ (Finset.range (2^K)).sup' _ (fun q => ‖rsPrefix S f q‖^6)
    have hz : 0 ∈ Finset.range (2^K) := Finset.mem_range.mpr (by positivity)
    exact (by positivity : 0 ≤ ‖rsPrefix S f 0‖^6).trans (Finset.le_sup' (fun q => ‖rsPrefix S f q‖^6) hz)
  have hh := rs_cross_pullback H hH hp hΔ hN
  let G := 1/N^3
  let T := 1/(2*Δ*(2*Δ*N)^3)
  have ha : Δ ≤ 2*Δ := by linarith
  have hx : X ≤ 1/(4*Δ) := by
    dsimp [X]
    apply one_div_le_one_div_of_le (by positivity)
    linarith
  calc
    _ = ∫ a : ℝ in Δ..2*Δ, ∫ g : ℝ in -G..G, H (rsDualX a) (rsDualY a g) := by
      apply intervalIntegral.integral_congr
      intro a hat
      rw [Set.uIcc_of_le ha] at hat
      have hxa := (rs_dual_image_bounds hN hΔ hat (g := 0) (by simp)).1
      dsimp only [H]
      rw [max_eq_right hxa]
    _ ≤ _ := hh
    _ = _ := by
      apply congrArg (fun v : ℝ => 4096*Δ^6*v)
      apply intervalIntegral.integral_congr
      intro x hxt
      change x ∈ Set.uIcc X (1/(4*Δ)) at hxt
      rw [Set.uIcc_of_le hx] at hxt
      dsimp only [H]
      rw [max_eq_right hxt.1]

end
end RivatSargos2001
