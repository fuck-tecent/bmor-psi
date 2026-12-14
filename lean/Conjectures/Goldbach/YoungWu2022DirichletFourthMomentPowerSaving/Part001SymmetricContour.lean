import Mathlib
import Conjectures.Goldbach.RhShortIntervalLarge
import Conjectures.Goldbach.GmDirichletZeroCount
import Conjectures.Cuts.Taskaff37cc2582121318628cf4b
import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
import Mathlib.Tactic

-- SymmetricContour
section
open Complex MeasureTheory Set Filter
open scoped Topology

namespace YoungWu

set_option maxHeartbeats 800000 in

theorem symmetric_contour {A : ℂ → ℂ} (hd : Differentiable ℂ A)
    (heven : ∀ z, A (-z) = A z) {B : ℝ} (hB : 0 ≤ B)
    (hb : ∀ z : ℂ, |z.re| ≤ 1 → ‖A z‖ ≤ B) :
    (∫ t : ℝ, Complex.exp ((1 + (t : ℂ)*I)^2) * A (1 + (t : ℂ)*I) / (1 + (t : ℂ)*I)) =
      (Real.pi : ℂ) * A 0 := by
  let F (z : ℂ) := Complex.exp (z^2) * A z
  let J (z : ℂ) := F z / z
  have hF : Differentiable ℂ F := ((differentiable_id.pow 2).cexp).mul hd
  have hodd (z : ℂ) : J (-z) = -J z := by simp [J,F,heven,div_neg]
  let V (T : ℝ) := ∫ t in -T..T, J (1 + (t : ℂ)*I)
  let H (T : ℝ) := ∫ x in (-1:ℝ)..1, J ((x : ℂ) + T*I)
  have hrect {T : ℝ} (hT : 0 < T) :
      H (-T) - H T + I * V T - I * (-V T) = (2*(Real.pi : ℂ)*I)*A 0 := by
    have hr := GoldbachShortInterval.rectangle_residues_of_regular_part (-1) 1 (-T) T
      (by norm_num) (by linarith) J (dslope F 0) {0} (fun _ => F 0)
      (by intro ρ hρ; simp only [Finset.mem_singleton] at hρ; subst ρ; simp [hT])
      (fun z _ => ((hF.analyticAt z).dslope 0).differentiableAt.differentiableWithinAt)
      (by intro z _ hz; have hz' : z ≠ 0 := by simpa using hz
          simp only [Finset.sum_singleton, sub_zero, dslope_of_ne _ hz', slope_def_field, J]
          field_simp; ring)
    have href : (∫ t in -T..T, J ((-1 : ℂ) + (t : ℂ)*I)) = -V T := by
      calc
        _ = ∫ t in -T..T, -(J (1 + ((-t : ℝ) : ℂ)*I)) := by
          apply intervalIntegral.integral_congr
          intro x _
          change J ((-1:ℂ)+x*I) = -J (1+((-x:ℝ):ℂ)*I)
          rw [← hodd]; push_cast; congr 1; ring
        _ = -V T := by
          rw [intervalIntegral.integral_neg]
          apply congrArg Neg.neg
          simpa only [neg_neg,V] using intervalIntegral.integral_comp_neg
            (f := fun t : ℝ => J (1+(t:ℂ)*I)) (a := -T) (b := T)
    simpa only [GoldbachShortInterval.rectangleBoundary, Complex.ofReal_neg, Complex.ofReal_one,
      Finset.sum_singleton, href, H, V, F, ne_eq, zero_pow (by decide : 2 ≠ 0),
      Complex.exp_zero, one_mul] using hr
  let C := Real.exp 1 * B
  have hC : 0 ≤ C := mul_nonneg (Real.exp_pos _).le hB
  have hpoint (x t : ℝ) (hx : |x| ≤ 1) (hz : 1 ≤ ‖(x : ℂ) + t*I‖) :
      ‖J ((x : ℂ) + t*I)‖ ≤ C * Real.exp (-t^2) := by
    let z := (x : ℂ) + t*I
    have hre : z.re = x := by simp [z]
    have hre2 : (z^2).re = x^2-t^2 := by simp [z,pow_two]
    rw [show J ((x : ℂ)+t*I) = Complex.exp (z^2)*A z / z from rfl, norm_div, norm_mul,
      Complex.norm_exp, hre2]
    apply (div_le_self (by positivity) hz).trans
    have hx₂ : x^2 ≤ 1 := by obtain ⟨h₁,h₂⟩ := abs_le.mp hx; nlinarith [mul_nonneg (sub_nonneg.mpr h₂) (show 0 ≤ 1+x by linarith)]
    calc
      _ ≤ Real.exp (1-t^2)*B := mul_le_mul (Real.exp_le_exp.mpr (by linarith))
        (hb z (hre ▸ hx)) (norm_nonneg _) (Real.exp_pos _).le
      _ = _ := by rw [sub_eq_add_neg, Real.exp_add]; dsimp [C]; ring
  have hline : Integrable (fun t : ℝ => J (1+(t:ℂ)*I)) := by
    have hne (t : ℝ) : 1+(t:ℂ)*I ≠ 0 := by intro h; simpa using congrArg Complex.re h
    have hc : Continuous (fun t : ℝ => J (1+(t:ℂ)*I)) :=
      (hF.continuous.comp (by fun_prop : Continuous (fun t : ℝ => 1+(t:ℂ)*I))).div
        (by fun_prop) hne
    have hi : Integrable (fun t : ℝ => C * Real.exp (-t^2)) := by
      simpa using (integrable_exp_neg_mul_sq (b := 1) zero_lt_one).const_mul C
    apply hi.mono' hc.aestronglyMeasurable (.of_forall fun t => ?_)
    simpa using hpoint 1 t (by norm_num) (by simpa using abs_re_le_norm (1+(t:ℂ)*I))
  have hv : Tendsto V atTop (𝓝 (∫ t : ℝ, J (1+(t:ℂ)*I))) :=
    intervalIntegral_tendsto_integral hline tendsto_neg_atTop_atBot tendsto_id
  have hH {T : ℝ} (hT : 1 ≤ |T|) : ‖H T‖ ≤ 2*C*Real.exp (-T^2) := by
    apply le_trans (intervalIntegral.norm_integral_le_of_norm_le_const (C := C*Real.exp (-T^2)) ?_) ?_
    · intro x hx
      rw [Set.uIoc_of_le (by norm_num)] at hx
      exact hpoint x T (abs_le.mpr ⟨hx.1.le,hx.2⟩) (hT.trans (by simpa using abs_im_le_norm ((x:ℂ)+T*I)))
    · norm_num; ring_nf; exact le_rfl
  have hdec : Tendsto (fun T : ℝ => 2*C*Real.exp (-T^2)) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_pow_atTop (by decide : 2 ≠ 0))).const_mul (2*C)
  have hbnd (sgn : ℝ → ℝ) (hs : ∀ t, |sgn t|=|t|) (hsq : ∀ t, (sgn t)^2=t^2) :
      Tendsto (fun T => H (sgn T)) atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ hdec
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with T hT
    simpa only [hsq] using hH (T := sgn T) (by rw [hs,abs_of_nonneg (by linarith)]; exact hT)
  have hneg := hbnd Neg.neg (fun t => abs_neg t) (by intro t; ring)
  have hpos := hbnd id (fun _ => rfl) (fun _ => rfl)
  have hlim := (((hneg.sub hpos).add (hv.const_mul I)).sub (hv.neg.const_mul I))
  have ht : ∀ᶠ T : ℝ in atTop, H (-T) - H T + I*V T - I*(-V T) = (2*(Real.pi:ℂ)*I)*A 0 :=
    (eventually_gt_atTop 0).mono (fun _ ht => hrect ht)
  have he := tendsto_nhds_unique hlim (tendsto_const_nhds.congr' (ht.mono fun _ h => h.symm))
  change (∫ t : ℝ, J (1+(t:ℂ)*I)) = _
  let v := ∫ t : ℝ, J (1+(t:ℂ)*I)
  change (0:ℂ)-0+I*v-I*(-v) = (2*(Real.pi:ℂ)*I)*A 0 at he
  change v = (Real.pi:ℂ)*A 0
  apply mul_left_cancel₀ (a := 2*I) (mul_ne_zero (by norm_num) I_ne_zero)
  calc
    _ = (0:ℂ)-0+I*v-I*(-v) := by ring
    _ = _ := he
    _ = _ := by ring

end YoungWu
end

-- FourthProduct
section
open Complex Set
open scoped ComplexConjugate

namespace YoungWu
open Conjectures.Goldbach.GmDirichletZeroCountAux

noncomputable def fourthProduct {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (z : ℂ) : ℂ :=
  ((q : ℂ)^z * (χ.completedLFunction (1/2+z) * χ⁻¹.completedLFunction (1/2+z)))^2

theorem fourthProduct_even {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ.IsPrimitive) (z : ℂ) : fourthProduct χ (-z) = fourthProduct χ z := by
  let s : ℂ := 1/2+z
  have hs : 1/2 + (-z) = 1-s := by dsimp [s]; ring
  have hz : s-1/2=z := by dsimp [s]; ring
  simp only [fourthProduct,hs,hχ.completedLFunction_one_sub s,hχ.inv.completedLFunction_one_sub s,
    inv_inv,hz, cpow_neg]
  have hq : (q : ℂ)^z ≠ 0 := cpow_ne_zero_iff.mpr (.inl (Nat.cast_ne_zero.mpr (NeZero.ne q)))
  congr 1
  calc
    _ = (χ.rootNumber * χ⁻¹.rootNumber) *
        ((q:ℂ)^z * (χ.completedLFunction s * χ⁻¹.completedLFunction s)) := by field_simp
    _ = _ := by rw [DirichletCharacter.rootNumber_mul_rootNumber_inv hχ, one_mul]

theorem fourthProduct_entire {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} (hn : χ ≠ 1) :
    Differentiable ℂ (fourthProduct χ) := by
  have hi : χ⁻¹ ≠ 1 := inv_ne_one.mpr hn
  have ha : Differentiable ℂ (fun z : ℂ => 1/2+z) := by fun_prop
  have hq : Differentiable ℂ (fun z : ℂ => (q:ℂ)^z) :=
    differentiable_id.const_cpow (.inl (Nat.cast_ne_zero.mpr (NeZero.ne q)))
  exact (hq.mul (((DirichletCharacter.differentiable_completedLFunction hn).comp ha).mul
    ((DirichletCharacter.differentiable_completedLFunction hi).comp ha))).pow 2

theorem fourthProduct_bounded {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hn : χ ≠ 1) : ∃ B : ℝ, 0 ≤ B ∧ ∀ z : ℂ, |z.re| ≤ 1 → ‖fourthProduct χ z‖ ≤ B := by
  obtain ⟨C,hC⟩ := GammaRatioAllT.norm_completedLFunction_strip_bounded χ
    (by norm_num : -(1/2 : ℝ) ≤ 3/2)
  obtain ⟨D,hD⟩ := GammaRatioAllT.norm_completedLFunction_strip_bounded χ⁻¹
    (by norm_num : -(1/2 : ℝ) ≤ 3/2)
  have compact := (isCompact_Icc (α := ℝ) (a := -1) (b := 1)).reProdIm
    (isCompact_Icc (α := ℝ) (a := -1) (b := 1))
  obtain ⟨E,hE⟩ := compact.exists_bound_of_continuousOn (fourthProduct_entire hn).continuous.continuousOn
  refine ⟨max E (((q:ℝ)*(|C| * |D|))^2),(sq_nonneg _).trans (le_max_right _ _),?_⟩
  intro z hz
  obtain ⟨hz₁,hz₂⟩ := abs_le.mp hz
  by_cases h : |z.im| ≤ 1
  · exact (hE z ⟨⟨hz₁,hz₂⟩,abs_le.mp h⟩).trans (le_max_left _ _)
  apply le_trans _ (le_max_right _ _)
  simp only [fourthProduct,norm_pow,norm_mul]
  apply pow_le_pow_left₀ (by positivity) _ _
  have hq : ‖(q : ℂ)^z‖ ≤ (q : ℝ) := by
    rw [norm_natCast_cpow_of_pos (NeZero.pos q)]
    simpa using Real.rpow_le_rpow_of_exponent_le
      (show 1 ≤ (q : ℝ) by exact_mod_cast (NeZero.pos q)) hz₂
  have hlow : -(1/2 : ℝ) ≤ (1/2+z).re := by simp; linarith
  have hhigh : (1/2+z).re ≤ 3/2 := by simp; linarith
  have him : 1 ≤ |(1/2+z).im| := by simpa using (le_of_not_ge h)
  exact mul_le_mul hq (mul_le_mul ((hC _ hlow hhigh him).trans (le_abs_self _))
    ((hD _ hlow hhigh him).trans (le_abs_self _)) (norm_nonneg _) (abs_nonneg _))
    (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (Nat.cast_nonneg _)

theorem gamma_nonzero {q : ℕ} (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : 0 < s.re) :
    χ.gammaFactor s ≠ 0 := by
  rcases χ.even_or_odd with h | h
  · rw [h.gammaFactor_def]; exact Gammaℝ_ne_zero_of_re_pos hs
  · rw [h.gammaFactor_def]; exact Gammaℝ_ne_zero_of_re_pos (by simp; linarith)

theorem completed_eq_gamma_mul {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {s : ℂ} (hs : 0 < s.re) : χ.completedLFunction s = χ.gammaFactor s * χ.LFunction s := by
  have hn : s ≠ 0 := by intro h; simp [h] at hs
  rw [χ.LFunction_eq_completed_div_gammaFactor s (.inl hn)]
  field_simp [gamma_nonzero χ hs]

theorem fourthProduct_zero {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} (hn : χ ≠ 1) :
    fourthProduct χ 0 = (χ.gammaFactor (1/2)*χ⁻¹.gammaFactor (1/2))^2 *
      (‖χ.LFunction (1/2)‖^4 : ℝ) := by
  have h₀ : 0 < (1/2 : ℂ).re := by norm_num
  have hc : χ⁻¹.LFunction (1/2) = conj (χ.LFunction (1/2)) := by
    simpa only [map_div₀, map_one, map_ofNat, inv_inv] using DirichletBasics.LFunction_conj χ⁻¹ (inv_ne_one.mpr hn) (1/2)
  simp only [fourthProduct, cpow_zero, one_mul, add_zero, completed_eq_gamma_mul χ h₀,
    completed_eq_gamma_mul χ⁻¹ h₀, hc, Complex.ofReal_pow]
  rw [show (‖χ.LFunction (1/2)‖ : ℂ)^4 = ((‖χ.LFunction (1/2)‖ : ℂ)^2)^2 by ring,
    ← Complex.mul_conj']
  ring

end YoungWu
end

-- DivisorSeries
section
open Complex MeasureTheory Finset

namespace YoungWu

noncomputable def divisorCoeff {q : ℕ} (χ : DirichletCharacter ℂ q) (n : ℕ) : ℂ :=
  (n.divisors.card : ℂ) * χ (n : ZMod q)

private lemma self_convolution {q : ℕ} (χ : DirichletCharacter ℂ q) :
    LSeries.convolution (fun n : ℕ => χ (n : ZMod q)) (fun n : ℕ => χ (n : ZMod q)) = divisorCoeff χ := by
  funext n
  rw [LSeries.convolution_def]
  change (∑ v ∈ n.divisorsAntidiagonal, χ (v.1 : ZMod q) * χ (v.2 : ZMod q)) = _
  calc
    _ = ∑ _ ∈ n.divisorsAntidiagonal, χ (n : ZMod q) := by
      apply sum_congr rfl
      intro v hv
      rw [← map_mul, ← Nat.cast_mul, (Nat.mem_divisorsAntidiagonal.mp hv).1]
    _ = _ := by rw [← Nat.map_div_right_divisors]; simp [divisorCoeff]

theorem divisor_square_series {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {s : ℂ}
    (hs : 1 < s.re) : HasSum (LSeries.term (divisorCoeff χ) s) (χ.LFunction s ^ 2) := by
  have h := (DirichletCharacter.LSeriesSummable_of_one_lt_re χ hs).LSeriesHasSum
  simpa only [LSeriesHasSum, ← self_convolution, χ.LFunction_eq_LSeries hs, pow_two] using h.convolution h

noncomputable def line (t : ℝ) : ℂ := 1 + (t : ℂ)*I
noncomputable def argLine (t : ℝ) : ℂ := 1/2 + line t

@[simp] lemma re_argLine (t : ℝ) : (argLine t).re = 3/2 := by simp [argLine,line]; ring
@[simp] lemma re_line (t : ℝ) : (line t).re = 1 := by simp [line]
lemma line_ne_zero (t : ℝ) : line t ≠ 0 := by intro h; have := re_line t; simp [h] at this

theorem integrated_divisor_series {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (K : ℝ → ℂ) (hK : Integrable K) :
    HasSum (fun v : ℕ × ℕ => ∫ t : ℝ, K t *
      (LSeries.term (divisorCoeff χ) (argLine t) v.1 *
       LSeries.term (divisorCoeff χ⁻¹) (argLine t) v.2))
      (∫ t : ℝ, K t * (χ.LFunction (argLine t)^2 * χ⁻¹.LFunction (argLine t)^2)) := by
  let f (ψ : DirichletCharacter ℂ q) (t : ℝ) := LSeries.term (divisorCoeff ψ) (argLine t)
  let b (ψ : DirichletCharacter ℂ q) (n : ℕ) := ‖f ψ 0 n‖
  let d (v : ℕ × ℕ) := b χ v.1 * b χ⁻¹ v.2
  have hψ (ψ : DirichletCharacter ℂ q) (t : ℝ) := divisor_square_series ψ
    (s := argLine t) (by rw [re_argLine]; norm_num)
  have hnorm (ψ : DirichletCharacter ℂ q) (n : ℕ) (t : ℝ) : ‖f ψ t n‖ = b ψ n := by
    simp only [f,b,LSeries.norm_term_eq,re_argLine]
  have hd : Summable d := by
    simpa only [d,b,f,norm_mul] using (hψ χ 0).summable.norm.mul_norm (hψ χ⁻¹ 0).summable.norm
  have hc (ψ : DirichletCharacter ℂ q) (n : ℕ) : Continuous (fun t => f ψ t n) := by
    by_cases hn : n=0
    · subst n; simp [f,continuous_const]
    simp only [f,LSeries.term_of_ne_zero hn,div_eq_mul_inv,← Complex.cpow_neg]
    have hA : Continuous (fun t : ℝ => -(argLine t)) := by unfold argLine line; fun_prop
    exact continuous_const.mul (continuous_const.cpow hA (fun _ => .inl (by simp; exact_mod_cast Nat.pos_of_ne_zero hn)))
  apply hasSum_integral_of_dominated_convergence (fun v t => ‖K t‖ * d v)
  · intro v
    exact hK.aestronglyMeasurable.mul ((hc χ v.1).mul (hc χ⁻¹ v.2)).aestronglyMeasurable
  · intro v
    apply Filter.Eventually.of_forall
    intro t
    change ‖K t*(f χ t v.1 * f χ⁻¹ t v.2)‖ ≤ _
    simp only [norm_mul,hnorm,d,le_refl]
  · exact .of_forall fun t => hd.mul_left _
  · simpa only [tsum_mul_left] using hK.norm.mul_const (∑' v, d v)
  · apply Filter.Eventually.of_forall
    intro t
    exact ((hψ χ t).mul (hψ χ⁻¹ t)
      (summable_mul_of_summable_norm (hψ χ t).summable.norm (hψ χ⁻¹ t).summable.norm)).mul_left _

end YoungWu
end

-- GaussianWeight
section
open Complex MeasureTheory Set

namespace YoungWu

open scoped Classical in
noncomputable def parity {q : ℕ} (χ : DirichletCharacter ℂ q) : ℕ := if χ.Even then 0 else 1

theorem gamma_eq_parity {q : ℕ} (χ : DirichletCharacter ℂ q) (s : ℂ) :
    χ.gammaFactor s = Gammaℝ (s+(parity χ : ℂ)) := by
  rcases χ.even_or_odd with h | h
  · simp [parity,h,h.gammaFactor_def]
  · simp [parity,h.not_even,h.gammaFactor_def]

theorem parity_inv {q : ℕ} (χ : DirichletCharacter ℂ q) : parity χ⁻¹ = parity χ := by
  classical
  have hi : χ⁻¹.Even ↔ χ.Even := by
    simp [DirichletCharacter.Even,MulChar.inv_apply_eq_inv']
  simp only [parity,hi]

private lemma gammaR_majorant (w : ℂ) (ha : 0 < w.re) :
    ‖Gammaℝ w‖ ≤ Real.pi ^ (-w.re/2) * Real.Gamma (w.re/2) := by
  have hp : 0 < (w/2).re := by simp; linarith
  have hΓ : ‖Gamma (w/2)‖ ≤ Real.Gamma ((w/2).re) := by
    rw [Complex.Gamma_eq_integral hp,Real.Gamma_eq_integral hp]
    apply (norm_integral_le_integral_norm _).trans_eq
    apply setIntegral_congr_fun measurableSet_Ioi
    intro x hx
    dsimp only
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),
      Complex.norm_cpow_eq_rpow_re_of_pos hx,Complex.sub_re,Complex.one_re]
  rw [Gammaℝ_def,norm_mul,Complex.norm_cpow_eq_rpow_re_of_pos Real.pi_pos]
  simpa using mul_le_mul_of_nonneg_left hΓ (Real.rpow_nonneg Real.pi_pos.le (-w.re/2))

theorem gammaR_strip_bound {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∃ G : ℝ, 0 ≤ G ∧ ∀ w : ℂ, a ≤ w.re → w.re ≤ b → ‖Gammaℝ w‖ ≤ G := by
  let f (x : ℝ) := Real.pi ^ (-x/2) * Real.Gamma (x/2)
  have hf : ContinuousOn f (Icc a b) := by
    intro x hx
    have h₁ : ContinuousAt (fun x : ℝ => Real.pi ^ (-x/2)) x := by fun_prop (disch := positivity)
    have h₂ : ContinuousAt (fun x : ℝ => Real.Gamma (x/2)) x :=
      (Real.differentiableAt_Gamma (fun n => by
        have hpos : 0 < x/2 := by linarith [hx.1]
        have : (0:ℝ) ≤ n := Nat.cast_nonneg n
        linarith)).continuousAt.comp (by fun_prop)
    exact (h₁.mul h₂).continuousWithinAt
  obtain ⟨x,hx,hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hab) hf
  refine ⟨max 0 (f x),le_max_left ..,fun w hwa hwb => ?_⟩
  exact (gammaR_majorant w (ha.trans_le hwa)).trans ((hmax ⟨hwa,hwb⟩).trans (le_max_right ..))

private lemma gammaR_cont_pos {s : ℂ} (hs : 0 < s.re) : ContinuousAt Gammaℝ s := by
  have h := (Complex.differentiable_Gammaℝ_inv.continuous.continuousAt (x := s)).inv₀
    (inv_ne_zero (Gammaℝ_ne_zero_of_re_pos hs))
  change ContinuousAt (fun z : ℂ => ((Gammaℝ z)⁻¹)⁻¹) s at h
  simpa only [inv_inv] using h

noncomputable def gammaKernel (κ : ℕ) (t : ℝ) : ℂ :=
  Complex.exp ((line t)^2) *
    (Gammaℝ (argLine t + κ) / Gammaℝ (1/2 + (κ:ℂ)))^4 / line t

noncomputable def mellinWeight (κ : ℕ) (x : ℝ) : ℂ :=
  (2*(Real.pi:ℂ))⁻¹ * ∫ t : ℝ, gammaKernel κ t * (x:ℂ)^(-line t)

theorem gammaKernel_integrable (κ : ℕ) : Integrable (gammaKernel κ) := by
  have ha : 0 < (3/2 : ℝ)+κ := by positivity
  obtain ⟨G,hG,hbound⟩ := gammaR_strip_bound ha le_rfl
  let D := ‖Gammaℝ (1/2+(κ:ℂ))‖
  let C := Real.exp 1*(G/D)^4
  have hK : Continuous (gammaKernel κ) := by
    have hz : Continuous line := by unfold line; fun_prop
    have hf : Continuous (fun t : ℝ => argLine t + (κ:ℂ)) := by unfold argLine line; fun_prop
    have hΓ : Continuous (fun t : ℝ => Gammaℝ (argLine t + κ)) := by
      apply continuous_iff_continuousAt.mpr
      intro t
      exact (gammaR_cont_pos (by simpa only [add_re,re_argLine,natCast_re] using ha)).comp
        hf.continuousAt
    exact ((hz.pow 2).cexp.mul ((hΓ.div_const _).pow 4)).div hz line_ne_zero
  have hi : Integrable (fun t : ℝ => C * Real.exp (-t^2)) := by
    simpa using (integrable_exp_neg_mul_sq (b := 1) zero_lt_one).const_mul C
  apply hi.mono' hK.aestronglyMeasurable (.of_forall fun t => ?_)
  have hz : 1 ≤ ‖line t‖ := by simpa using re_le_norm (line t)
  have hg := hbound (argLine t+κ) (by simp) (by simp)
  have hpow : ((line t)^2).re = 1-t^2 := by simp [line,pow_two]
  unfold gammaKernel
  rw [norm_div,norm_mul,norm_pow,norm_div,Complex.norm_exp,hpow]
  apply (div_le_self (by positivity) hz).trans
  calc
    _ ≤ Real.exp (1-t^2)*(G/D)^4 := by dsimp only [D]; gcongr
    _ = _ := by rw [sub_eq_add_neg, Real.exp_add]; dsimp [C]; ring

theorem weighted_conductor_integrable (κ : ℕ) (q : ℕ) [NeZero q] :
    Integrable (fun t : ℝ => gammaKernel κ t * ((q:ℂ)^(line t))^2) := by
  have hc : Continuous (fun t : ℝ => ((q:ℂ)^(line t))^2) := by
    have hq : 0 < (q:ℂ).re := by simpa using (show (0:ℝ)<q by exact_mod_cast NeZero.pos q)
    exact (continuous_const.cpow (by unfold line; fun_prop) (fun _ => .inl hq)).pow 2
  have hb (t : ℝ) : ‖gammaKernel κ t * ((q:ℂ)^(line t))^2‖ ≤ ‖gammaKernel κ t‖ * (q:ℝ)^2 := by
    simp only [norm_mul,norm_pow,norm_natCast_cpow_of_pos (NeZero.pos q),re_line,Real.rpow_one,le_refl]
  exact ((gammaKernel_integrable κ).norm.mul_const ((q:ℝ)^2)).mono'
    ((gammaKernel_integrable κ).aestronglyMeasurable.mul hc.aestronglyMeasurable) (.of_forall hb)

end YoungWu
end

-- ApproximateEquation
section
open Complex MeasureTheory
namespace YoungWu

private lemma contour_fourth {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ.IsPrimitive) (hn : χ ≠ 1) :
    (∫ t : ℝ, (gammaKernel (parity χ) t * ((q:ℂ)^line t)^2) *
      (χ.LFunction (argLine t)^2 * χ⁻¹.LFunction (argLine t)^2)) =
      (Real.pi:ℂ) * (‖χ.LFunction (1/2)‖^4 : ℝ) := by
  obtain ⟨B,hB,hb⟩ := fourthProduct_bounded hn
  have he := symmetric_contour (fourthProduct_entire hn) (fourthProduct_even hχ) hB hb
  let G := Gammaℝ (1/2+(parity χ:ℂ))
  have hG : G ≠ 0 := Gammaℝ_ne_zero_of_re_pos (by simp; positivity)
  have hor (t : ℝ) :
      Complex.exp ((line t)^2) * fourthProduct χ (line t) / line t =
        G^4 * ((gammaKernel (parity χ) t*((q:ℂ)^line t)^2) *
          (χ.LFunction (argLine t)^2 * χ⁻¹.LFunction (argLine t)^2)) := by
    have hs : 0 < (argLine t).re := by rw [re_argLine]; norm_num
    unfold fourthProduct gammaKernel
    change _ * (_ * (χ.completedLFunction (argLine t) * χ⁻¹.completedLFunction (argLine t)))^2 / _ = _
    rw [completed_eq_gamma_mul χ hs,completed_eq_gamma_mul χ⁻¹ hs,gamma_eq_parity,gamma_eq_parity,parity_inv]
    change _ = G^4 * ((Complex.exp ((line t)^2) * (_ / G)^4 / line t * _) * _)
    field_simp [hG,line_ne_zero]
  change (∫ t : ℝ, Complex.exp ((line t)^2) * fourthProduct χ (line t) / line t) = _ at he
  simp_rw [hor] at he
  rw [integral_const_mul,fourthProduct_zero hn,gamma_eq_parity,gamma_eq_parity,parity_inv] at he
  apply mul_left_cancel₀ (a := G^4) (pow_ne_zero _ hG)
  exact he.trans (by dsimp [G]; ring)

lemma conductor_scale (m n q : ℕ) (hm : m ≠ 0) (hn : n ≠ 0) [NeZero q] (z : ℂ) :
    ((q:ℂ)^z)^2 / ((m:ℂ)^(1/2+z) * (n:ℂ)^(1/2+z)) =
      ((m:ℂ)*(n:ℂ))^(-(1/2:ℂ)) * (((((m*n:ℕ):ℝ)/(q:ℝ)^2):ℝ):ℂ)^(-z) := by
  have hmc : (m:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm
  have hnc : (n:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have hqc : (q:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne _)
  rw [Complex.ofReal_div,div_cpow_ofReal_nonneg (Nat.cast_nonneg _) (sq_nonneg _)]
  simp only [Nat.cast_mul,pow_two,
    Complex.natCast_mul_natCast_cpow,Complex.cpow_neg,Complex.cpow_add _ _ hmc,
    Complex.cpow_add _ _ hnc]
  field_simp [Complex.cpow_ne_zero_iff.mpr (.inl hmc),Complex.cpow_ne_zero_iff.mpr (.inl hnc),
    Complex.cpow_ne_zero_iff.mpr (.inl hqc)]
  push_cast
  simp only [pow_two,Complex.natCast_mul_natCast_cpow]
  ring

noncomputable def weightedDivisor (q κ m n : ℕ) : ℂ :=
  2 * ((m : ℂ) * n)^(-(1/2:ℂ)) * mellinWeight κ (((m*n:ℕ):ℝ)/(q:ℝ)^2)

theorem weighted_divisor_series {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (κ : ℕ) :
    HasSum (fun v : ℕ × ℕ => divisorCoeff χ v.1 * divisorCoeff χ⁻¹ v.2 *
      weightedDivisor q κ v.1 v.2)
      ((Real.pi:ℂ)⁻¹ * ∫ t : ℝ, (gammaKernel κ t * ((q:ℂ)^line t)^2) *
        (χ.LFunction (argLine t)^2 * χ⁻¹.LFunction (argLine t)^2)) := by
  let K (t : ℝ) := gammaKernel κ t * ((q:ℂ)^line t)^2
  have hs := (integrated_divisor_series χ K (weighted_conductor_integrable κ q)).mul_left (Real.pi:ℂ)⁻¹
  apply hs.congr_fun
  rintro ⟨m,n⟩
  symm
  change (Real.pi:ℂ)⁻¹ * (∫ t : ℝ, K t *
    (LSeries.term (divisorCoeff χ) (argLine t) m * LSeries.term (divisorCoeff χ⁻¹) (argLine t) n)) =
    divisorCoeff χ m * divisorCoeff χ⁻¹ n * weightedDivisor q κ m n
  by_cases hm : m=0
  · subst m; simp [divisorCoeff]
  by_cases hn' : n=0
  · subst n; simp [divisorCoeff]
  let N := ((m:ℂ)*n)^(-(1/2:ℂ))
  let y := ((m*n:ℕ):ℝ)/(q:ℝ)^2
  let D := divisorCoeff χ m * divisorCoeff χ⁻¹ n
  have factor (t : ℝ) : K t *
      (LSeries.term (divisorCoeff χ) (argLine t) m * LSeries.term (divisorCoeff χ⁻¹) (argLine t) n) =
      (D*N) * (gammaKernel κ t * (y:ℂ)^(-line t)) := by
    rw [LSeries.term_of_ne_zero hm,LSeries.term_of_ne_zero hn']
    dsimp only [K,D]
    calc
      _ = (divisorCoeff χ m * divisorCoeff χ⁻¹ n * gammaKernel κ t) *
        (((q:ℂ)^line t)^2 / ((m:ℂ)^argLine t * (n:ℂ)^argLine t)) := by ring
      _ = _ := by rw [show argLine t = 1/2+line t from rfl,conductor_scale m n q hm hn']; ring
  simp_rw [factor]
  rw [integral_const_mul]
  dsimp only [D,N,y,weightedDivisor,mellinWeight]
  ring

theorem fourth_moment_afe {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ.IsPrimitive) (hn : χ ≠ 1) :
    HasSum (fun v : ℕ × ℕ => divisorCoeff χ v.1 * divisorCoeff χ⁻¹ v.2 *
      weightedDivisor q (parity χ) v.1 v.2) ((‖χ.LFunction (1/2)‖^4 : ℝ) : ℂ) := by
  let κ := parity χ
  simpa only [κ,contour_fourth hχ hn,inv_mul_cancel_left₀ (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)]
    using weighted_divisor_series χ κ

end YoungWu
end

-- SecondAFE
section
open Complex MeasureTheory Set
open scoped ComplexConjugate


namespace YoungWu
open Conjectures.Goldbach.GmDirichletZeroCountAux

noncomputable def hurwitzSecondProduct {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (z : ℂ) : ℂ :=
  (q : ℂ)^z * (χ.completedLFunction (1/2+z) * χ⁻¹.completedLFunction (1/2+z))

theorem hurwitzSecondProduct_even {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ.IsPrimitive) (z : ℂ) : hurwitzSecondProduct χ (-z) = hurwitzSecondProduct χ z := by
  let s : ℂ := 1/2+z
  have hs : 1/2 + (-z) = 1-s := by dsimp [s]; ring
  have hz : s-1/2=z := by dsimp [s]; ring
  simp only [hurwitzSecondProduct,hs,hχ.completedLFunction_one_sub s,hχ.inv.completedLFunction_one_sub s,
    inv_inv,hz, cpow_neg]
  have hq : (q : ℂ)^z ≠ 0 := cpow_ne_zero_iff.mpr (.inl (Nat.cast_ne_zero.mpr (NeZero.ne q)))
  calc
    _ = (χ.rootNumber * χ⁻¹.rootNumber) *
        ((q:ℂ)^z * (χ.completedLFunction s * χ⁻¹.completedLFunction s)) := by field_simp
    _ = _ := by rw [DirichletCharacter.rootNumber_mul_rootNumber_inv hχ, one_mul]

theorem hurwitzSecondProduct_entire {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} (hn : χ ≠ 1) :
    Differentiable ℂ (hurwitzSecondProduct χ) := by
  have hi : χ⁻¹ ≠ 1 := inv_ne_one.mpr hn
  have ha : Differentiable ℂ (fun z : ℂ => 1/2+z) := by fun_prop
  have hq : Differentiable ℂ (fun z : ℂ => (q:ℂ)^z) :=
    differentiable_id.const_cpow (.inl (Nat.cast_ne_zero.mpr (NeZero.ne q)))
  exact hq.mul (((DirichletCharacter.differentiable_completedLFunction hn).comp ha).mul
    ((DirichletCharacter.differentiable_completedLFunction hi).comp ha))

theorem hurwitzSecondProduct_bounded {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} (hn : χ≠1) :
    ∃ B : ℝ,0≤B ∧ ∀ z : ℂ,|z.re|≤1 → ‖hurwitzSecondProduct χ z‖≤B := by
  obtain ⟨B,bp,H⟩ := fourthProduct_bounded hn
  refine ⟨B+1,by positivity,fun z hz => ?_⟩
  have h := H z hz
  change ‖(hurwitzSecondProduct χ z)^2‖≤B at h
  rw [norm_pow] at h
  nlinarith [sq_nonneg (‖hurwitzSecondProduct χ z‖-1)]

theorem hurwitzSecondProduct_zero {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} (hn : χ ≠ 1) :
    hurwitzSecondProduct χ 0 = (χ.gammaFactor (1/2)*χ⁻¹.gammaFactor (1/2)) *
      (‖χ.LFunction (1/2)‖^2 : ℝ) := by
  have h₀ : 0 < (1/2 : ℂ).re := by norm_num
  have hc : χ⁻¹.LFunction (1/2) = conj (χ.LFunction (1/2)) := by
    simpa only [map_div₀, map_one, map_ofNat, inv_inv] using DirichletBasics.LFunction_conj χ⁻¹ (inv_ne_one.mpr hn) (1/2)
  simp only [hurwitzSecondProduct, cpow_zero, one_mul, add_zero, completed_eq_gamma_mul χ h₀,
    completed_eq_gamma_mul χ⁻¹ h₀, hc, Complex.ofReal_pow]
  rw [← Complex.mul_conj']; ring

noncomputable def hurwitzSecondGammaKernel (κ : ℕ) (t : ℝ) : ℂ :=
  Complex.exp ((line t)^2) *
    (Gammaℝ (argLine t + κ) / Gammaℝ (1/2 + (κ:ℂ)))^2 / line t

noncomputable def hurwitzSecondWeight (κ : ℕ) (x : ℝ) : ℂ :=
  (2*(Real.pi:ℂ))⁻¹ * ∫ t : ℝ, hurwitzSecondGammaKernel κ t * (x:ℂ)^(-line t)

theorem hurwitzSecondGammaKernel_integrable (κ : ℕ) : Integrable (hurwitzSecondGammaKernel κ) := by
  have ha : 0 < (3/2 : ℝ)+κ := by positivity
  obtain ⟨G,hG,hbound⟩ := gammaR_strip_bound ha le_rfl
  let D := ‖Gammaℝ (1/2+(κ:ℂ))‖
  let C := Real.exp 1*(G/D)^2
  have hK : Continuous (hurwitzSecondGammaKernel κ) := by
    have hz : Continuous line := by unfold line; fun_prop
    have hf : Continuous (fun t : ℝ => argLine t + (κ:ℂ)) := by unfold argLine line; fun_prop
    have hΓ : Continuous (fun t : ℝ => Gammaℝ (argLine t + κ)) := by
      apply continuous_iff_continuousAt.mpr
      intro t
      exact (YoungWu.gammaR_cont_pos (by simpa only [add_re,re_argLine,natCast_re] using ha)).comp
        hf.continuousAt
    exact ((hz.pow 2).cexp.mul ((hΓ.div_const _).pow 2)).div hz line_ne_zero
  have hi : Integrable (fun t : ℝ => C * Real.exp (-t^2)) := by
    simpa using (integrable_exp_neg_mul_sq (b := 1) zero_lt_one).const_mul C
  apply hi.mono' hK.aestronglyMeasurable (.of_forall fun t => ?_)
  have hz : 1 ≤ ‖line t‖ := by simpa using re_le_norm (line t)
  have hg := hbound (argLine t+κ) (by simp) (by simp)
  have hpow : ((line t)^2).re = 1-t^2 := by simp [line,pow_two]
  unfold hurwitzSecondGammaKernel
  rw [norm_div,norm_mul,norm_pow,norm_div,Complex.norm_exp,hpow]
  apply (div_le_self (by positivity) hz).trans
  calc
    _ ≤ Real.exp (1-t^2)*(G/D)^2 := by dsimp only [D]; gcongr
    _ = _ := by rw [sub_eq_add_neg, Real.exp_add]; dsimp [C]; ring

theorem hurwitz_second_conductor_integrable (κ : ℕ) (q : ℕ) [NeZero q] :
    Integrable (fun t : ℝ => hurwitzSecondGammaKernel κ t * ((q:ℂ)^(line t))) := by
  have hc : Continuous (fun t : ℝ => ((q:ℂ)^(line t))) := by
    have hq : 0 < (q:ℂ).re := by simpa using (show (0:ℝ)<q by exact_mod_cast NeZero.pos q)
    exact continuous_const.cpow (by unfold line; fun_prop) (fun _ => .inl hq)
  have hb (t : ℝ) : ‖hurwitzSecondGammaKernel κ t * ((q:ℂ)^(line t))‖ ≤ ‖hurwitzSecondGammaKernel κ t‖ * (q:ℝ) := by
    simp only [norm_mul,norm_natCast_cpow_of_pos (NeZero.pos q),re_line,Real.rpow_one,le_refl]
  exact ((hurwitzSecondGammaKernel_integrable κ).norm.mul_const ((q:ℝ))).mono'
    ((hurwitzSecondGammaKernel_integrable κ).aestronglyMeasurable.mul hc.aestronglyMeasurable) (.of_forall hb)

private lemma hurwitz_contour_second {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ.IsPrimitive) (hn : χ ≠ 1) :
    (∫ t : ℝ, (hurwitzSecondGammaKernel (parity χ) t * ((q:ℂ)^line t)) *
      (χ.LFunction (argLine t) * χ⁻¹.LFunction (argLine t))) =
      (Real.pi:ℂ) * (‖χ.LFunction (1/2)‖^2 : ℝ) := by
  obtain ⟨B,hB,hb⟩ := hurwitzSecondProduct_bounded hn
  have he := symmetric_contour (hurwitzSecondProduct_entire hn) (hurwitzSecondProduct_even hχ) hB hb
  let G := Gammaℝ (1/2+(parity χ:ℂ))
  have hG : G ≠ 0 := Gammaℝ_ne_zero_of_re_pos (by simp; positivity)
  have hor (t : ℝ) :
      Complex.exp ((line t)^2) * hurwitzSecondProduct χ (line t) / line t =
        G^2 * ((hurwitzSecondGammaKernel (parity χ) t*((q:ℂ)^line t)) *
          (χ.LFunction (argLine t) * χ⁻¹.LFunction (argLine t))) := by
    have hs : 0 < (argLine t).re := by rw [re_argLine]; norm_num
    unfold hurwitzSecondProduct hurwitzSecondGammaKernel
    change _ * (_ * (χ.completedLFunction (argLine t) * χ⁻¹.completedLFunction (argLine t))) / _ = _
    rw [completed_eq_gamma_mul χ hs,completed_eq_gamma_mul χ⁻¹ hs,gamma_eq_parity,gamma_eq_parity,parity_inv]
    change _ = G^2 * ((Complex.exp ((line t)^2) * (_ / G)^2 / line t * _) * _)
    field_simp [hG,line_ne_zero]
  change (∫ t : ℝ, Complex.exp ((line t)^2) * hurwitzSecondProduct χ (line t) / line t) = _ at he
  simp_rw [hor] at he
  rw [integral_const_mul,hurwitzSecondProduct_zero hn,gamma_eq_parity,gamma_eq_parity,parity_inv] at he
  apply mul_left_cancel₀ (a := G^2) (pow_ne_zero _ hG)
  exact he.trans (by dsimp [G]; ring)

theorem hurwitz_integrated_character_series {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (K : ℝ → ℂ) (hK : Integrable K) :
    HasSum (fun v : ℕ × ℕ => ∫ t : ℝ, K t *
      (LSeries.term ((fun n : ℕ => χ (n:ZMod q))) (argLine t) v.1 *
       LSeries.term ((fun n : ℕ => χ⁻¹ (n:ZMod q))) (argLine t) v.2))
      (∫ t : ℝ, K t * (χ.LFunction (argLine t) * χ⁻¹.LFunction (argLine t))) := by
  let f (ψ : DirichletCharacter ℂ q) (t : ℝ) := LSeries.term ((fun n : ℕ => ψ (n:ZMod q))) (argLine t)
  let b (ψ : DirichletCharacter ℂ q) (n : ℕ) := ‖f ψ 0 n‖
  let d (v : ℕ × ℕ) := b χ v.1 * b χ⁻¹ v.2
  have hψ (ψ : DirichletCharacter ℂ q) (t : ℝ) : HasSum (f ψ t) (ψ.LFunction (argLine t)) := by
    have hs : 1<(argLine t).re := by rw [re_argLine];norm_num
    simpa only [LSeriesHasSum,ψ.LFunction_eq_LSeries hs,f] using (DirichletCharacter.LSeriesSummable_of_one_lt_re ψ hs).LSeriesHasSum
  have hnorm (ψ : DirichletCharacter ℂ q) (n : ℕ) (t : ℝ) : ‖f ψ t n‖ = b ψ n := by
    simp only [f,b,LSeries.norm_term_eq,re_argLine]
  have hd : Summable d := by
    simpa only [d,b,f,norm_mul] using (hψ χ 0).summable.norm.mul_norm (hψ χ⁻¹ 0).summable.norm
  have hc (ψ : DirichletCharacter ℂ q) (n : ℕ) : Continuous (fun t => f ψ t n) := by
    by_cases hn : n=0
    · subst n; simp [f,continuous_const]
    simp only [f,LSeries.term_of_ne_zero hn,div_eq_mul_inv,← Complex.cpow_neg]
    have hA : Continuous (fun t : ℝ => -(argLine t)) := by unfold argLine line; fun_prop
    exact continuous_const.mul (continuous_const.cpow hA (fun _ => .inl (by simp; exact_mod_cast Nat.pos_of_ne_zero hn)))
  apply hasSum_integral_of_dominated_convergence (fun v t => ‖K t‖ * d v)
  · intro v
    exact hK.aestronglyMeasurable.mul ((hc χ v.1).mul (hc χ⁻¹ v.2)).aestronglyMeasurable
  · intro v
    apply Filter.Eventually.of_forall
    intro t
    change ‖K t*(f χ t v.1 * f χ⁻¹ t v.2)‖ ≤ _
    simp only [norm_mul,hnorm,d,le_refl]
  · exact .of_forall fun t => hd.mul_left _
  · simpa only [tsum_mul_left] using hK.norm.mul_const (∑' v, d v)
  · apply Filter.Eventually.of_forall
    intro t
    exact ((hψ χ t).mul (hψ χ⁻¹ t)
      (summable_mul_of_summable_norm (hψ χ t).summable.norm (hψ χ⁻¹ t).summable.norm)).mul_left _

lemma hurwitz_second_scale (m n q : ℕ) (hm : m ≠ 0) (hn : n ≠ 0) [NeZero q] (z : ℂ) :
    ((q:ℂ)^z) / ((m:ℂ)^(1/2+z) * (n:ℂ)^(1/2+z)) =
      ((m:ℂ)*(n:ℂ))^(-(1/2:ℂ)) * (((((m*n:ℕ):ℝ)/(q:ℝ)):ℝ):ℂ)^(-z) := by
  have hmc : (m:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm
  have hnc : (n:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have hqc : (q:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne _)
  rw [Complex.ofReal_div,div_cpow_ofReal_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
  simp only [Nat.cast_mul,
    Complex.natCast_mul_natCast_cpow,Complex.cpow_neg,Complex.cpow_add _ _ hmc,
    Complex.cpow_add _ _ hnc]
  field_simp [Complex.cpow_ne_zero_iff.mpr (.inl hmc),Complex.cpow_ne_zero_iff.mpr (.inl hnc),
    Complex.cpow_ne_zero_iff.mpr (.inl hqc)]
  push_cast
  simp only [Complex.natCast_mul_natCast_cpow]
  ring

noncomputable def hurwitzSecondCoefficient (q κ m n : ℕ) : ℂ :=
  2 * ((m : ℂ) * n)^(-(1/2:ℂ)) * hurwitzSecondWeight κ (((m*n:ℕ):ℝ)/(q:ℝ))

theorem hurwitz_second_series {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (κ : ℕ) :
    HasSum (fun v : ℕ × ℕ => (fun n : ℕ => χ (n : ZMod q)) v.1 * (fun n : ℕ => χ⁻¹ (n : ZMod q)) v.2 *
      hurwitzSecondCoefficient q κ v.1 v.2)
      ((Real.pi:ℂ)⁻¹ * ∫ t : ℝ, (hurwitzSecondGammaKernel κ t * ((q:ℂ)^line t)) *
        (χ.LFunction (argLine t) * χ⁻¹.LFunction (argLine t))) := by
  let K (t : ℝ) := hurwitzSecondGammaKernel κ t * ((q:ℂ)^line t)
  have hs := (hurwitz_integrated_character_series χ K (hurwitz_second_conductor_integrable κ q)).mul_left (Real.pi:ℂ)⁻¹
  apply hs.congr_fun
  rintro ⟨m,n⟩
  symm
  change (Real.pi:ℂ)⁻¹ * (∫ t : ℝ, K t *
    (LSeries.term ((fun n : ℕ => χ (n : ZMod q))) (argLine t) m * LSeries.term ((fun n : ℕ => χ⁻¹ (n : ZMod q))) (argLine t) n)) =
    (fun n : ℕ => χ (n : ZMod q)) m * (fun n : ℕ => χ⁻¹ (n : ZMod q)) n * hurwitzSecondCoefficient q κ m n
  by_cases hm : m=0
  · subst m; simp [hurwitzSecondCoefficient]
  by_cases hn' : n=0
  · subst n; simp [hurwitzSecondCoefficient]
  let N := ((m:ℂ)*n)^(-(1/2:ℂ))
  let y := ((m*n:ℕ):ℝ)/(q:ℝ)
  let D := (fun n : ℕ => χ (n : ZMod q)) m * (fun n : ℕ => χ⁻¹ (n : ZMod q)) n
  have factor (t : ℝ) : K t *
      (LSeries.term ((fun n : ℕ => χ (n : ZMod q))) (argLine t) m * LSeries.term ((fun n : ℕ => χ⁻¹ (n : ZMod q))) (argLine t) n) =
      (D*N) * (hurwitzSecondGammaKernel κ t * (y:ℂ)^(-line t)) := by
    rw [LSeries.term_of_ne_zero hm,LSeries.term_of_ne_zero hn']
    dsimp only [K,D]
    calc
      _ = ((fun n : ℕ => χ (n : ZMod q)) m * (fun n : ℕ => χ⁻¹ (n : ZMod q)) n * hurwitzSecondGammaKernel κ t) *
        (((q:ℂ)^line t) / ((m:ℂ)^argLine t * (n:ℂ)^argLine t)) := by ring
      _ = _ := by rw [show argLine t = 1/2+line t from rfl,hurwitz_second_scale m n q hm hn']; ring
  simp_rw [factor]
  rw [integral_const_mul]
  dsimp only [D,N,y,hurwitzSecondCoefficient,hurwitzSecondWeight]
  ring

theorem hurwitz_second_moment_afe {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ.IsPrimitive) (hn : χ ≠ 1) :
    HasSum (fun v : ℕ × ℕ => (fun n : ℕ => χ (n : ZMod q)) v.1 * (fun n : ℕ => χ⁻¹ (n : ZMod q)) v.2 *
      hurwitzSecondCoefficient q (parity χ) v.1 v.2) ((‖χ.LFunction (1/2)‖^2 : ℝ) : ℂ) := by
  let κ := parity χ
  simpa only [κ,hurwitz_contour_second hχ hn,inv_mul_cancel_left₀ (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)]
    using hurwitz_second_series χ κ

end YoungWu
end

-- DiagonalEuler
section
open Complex
namespace YoungWu

private lemma square_geometric {r : ℂ} (hr : ‖r‖ < 1) :
    HasSum (fun k : ℕ => ((k:ℂ)+1)^2 * r^k) ((1+r)/(1-r)^3) := by
  have h₀ := hasSum_geometric_of_norm_lt_one hr
  have h₁ := hasSum_descFactorial_mul_geometric_of_norm_lt_one 1 hr
  have h₂ := hasSum_descFactorial_mul_geometric_of_norm_lt_one 2 hr
  have h := (h₂.add (h₁.mul_left 3)).add h₀
  have hd : 1-r ≠ 0 := sub_ne_zero.mpr fun e => by simp [← e] at hr
  convert h using 1
  · funext k
    rcases k with _ | k
    · simp
    · simp [Nat.descFactorial_succ]; ring
  · norm_num [Nat.factorial] at *
    field_simp
    ring

private lemma square_summable {N : ℕ} (χ : DirichletCharacter ℂ N) {s : ℂ} (hs : 1<s.re) :
    Summable (fun n : ℕ => ‖(n.divisors.card:ℂ)^2 * dirichletSummandHom χ
      (ne_zero_of_one_lt_re hs) n‖) := by
  let δ := (s.re-1)/4
  have hδ : 0 < δ := by dsimp [δ]; linarith
  obtain ⟨C,hC,hcard⟩ := QuarticEqualGapDivisors.card_divisors_le_rpow hδ
  have hσ : 1 < s.re-2*δ := by dsimp [δ]; linarith
  apply ((Real.summable_nat_rpow.mpr (show -(s.re-2*δ) < -1 by linarith)).mul_left (C^2)).of_nonneg_of_le
    (fun n => norm_nonneg _) (fun n => ?_)
  rcases eq_or_ne n 0 with rfl | hn
  · simp; positivity
  have hx : 0 < (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  change ‖_ * (χ _ * (n:ℂ)^(-s))‖ ≤ _
  simp only [norm_mul,norm_pow,Complex.norm_natCast,Complex.norm_natCast_cpow_of_pos
    (Nat.pos_of_ne_zero hn),neg_re]
  calc
    _ ≤ (C*(n:ℝ)^δ)^2 * (1*(n:ℝ)^(-s.re)) := by
      gcongr
      · exact hcard n hn
      · exact χ.norm_le_one _
    _ = _ := by
      rw [mul_pow,← Real.rpow_mul_natCast hx.le]
      simp only [Nat.cast_ofNat,one_mul,mul_assoc,← Real.rpow_add hx]
      congr 2
      ring

theorem divisorSquare_dirichlet {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    {s : ℂ} (hs : 1<s.re) :
    HasSum (fun n : ℕ => (n.divisors.card:ℂ)^2 * (χ (n:ZMod N) * (n:ℂ)^(-s)))
      (χ.LFunction s^4 / (χ^2).LFunction (2*s)) := by
  let H := dirichletSummandHom χ (ne_zero_of_one_lt_re hs)
  let f (n : ℕ) := (n.divisors.card:ℂ)^2 * H n
  have habs : Summable (fun n => ‖f n‖) := square_summable χ hs
  have hep := EulerProduct.eulerProduct_hasProd (f := f) (by simp [f])
    (fun {m n} h => by simp [f,h.card_divisors_mul]; ring) habs (by simp [f])
  have hs' : 1 < (2*s).re := by simpa using (show 1 < 2*s.re by linarith)
  have hz := (χ.LSeries_eulerProduct_hasProd hs).pow 4
  have hz₂ := (χ^2).LSeries_eulerProduct_hasProd hs'
  rw [← χ.LFunction_eq_LSeries hs] at hz
  rw [← (χ^2).LFunction_eq_LSeries hs'] at hz₂
  have hnz := DirichletCharacter.LFunction_ne_zero_of_one_le_re (χ := χ^2)
    (Or.inr (by intro h; simp [h] at hs')) hs'.le
  have hprod := hep.mul hz₂
  have hi : (∑' n, f n) * (χ^2).LFunction (2*s) = χ.LFunction s ^ 4 := by
    apply hprod.unique
    apply hz.congr_fun
    intro p
    let r := H p
    have hr : ‖r‖ < 1 := by
      change ‖χ _ * ((p:ℕ):ℂ)^(-s)‖ < 1
      rw [norm_mul,Complex.norm_natCast_cpow_of_pos p.property.pos,neg_re]
      exact (mul_le_of_le_one_left (by positivity) (χ.norm_le_one _)).trans_lt
        (Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast p.property.one_lt) (by linarith))
    have he (k : ℕ) : f ((p:ℕ)^k) = ((k:ℂ)+1)^2 * r^k := by
      simp [f,Nat.divisors_prime_pow p.property,map_pow,r]
    have he₂ : (χ^2) (p:ZMod N) * ((p:ℕ):ℂ)^(-(2*s)) = r^2 := by
      change _ = (χ _ * ((p:ℕ):ℂ)^(-s))^2
      rw [MulChar.pow_apply' _ (by decide : (2:ℕ)≠0),mul_pow,
        show -(2*s) = -s + -s by ring,Complex.cpow_add _ _ (Nat.cast_ne_zero.mpr p.property.ne_zero),pow_two]
      ring
    change (∑' k, f ((p:ℕ)^k)) * (1 - _ )⁻¹ = (1-r)⁻¹^4
    simp_rw [he]
    rw [(square_geometric hr).tsum_eq,he₂]
    have h₁ : 1-r ≠ 0 := sub_ne_zero.mpr fun e => by simp [← e] at hr
    have h₂ : 1+r ≠ 0 := by
      intro e
      have er : r = -1 := by linear_combination e
      simp [er] at hr
    rw [show 1-r^2=(1-r)*(1+r) by ring]
    field_simp
  exact ((eq_div_iff hnz).mpr hi) ▸ habs.of_norm.hasSum

end YoungWu
end

-- DiagonalPole
section
open Complex Filter DirichletCharacter
open scoped Topology
namespace YoungWu

noncomputable def primeDiagonalSeries (p : ℕ) [NeZero p] (s : ℂ) : ℂ :=
  LFunctionTrivChar p s ^ 4 / LFunctionTrivChar p (2*s)

noncomputable def primeDiagonalSummand (p n : ℕ) (s : ℂ) : ℂ :=
  if p ∣ n then 0 else (n.divisors.card:ℂ)^2 * (n:ℂ)^(-s)

theorem prime_diagonal_series {p : ℕ} [Fact p.Prime] {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun n => primeDiagonalSummand p n s) (primeDiagonalSeries p s) := by
  have h := divisorSquare_dirichlet (1 : DirichletCharacter ℂ p) hs
  rw [one_pow] at h
  apply h.congr_fun
  intro n
  by_cases hd : p ∣ n
  · have hz := (CharP.cast_eq_zero_iff (ZMod p) p n).mpr hd
    simp [primeDiagonalSummand,hd,hz,MulChar.map_zero]
  · have hz : (n : ZMod p) ≠ 0 := fun e => hd ((CharP.cast_eq_zero_iff _ p n).mp e)
    simp [primeDiagonalSummand,hd,MulChar.one_apply (isUnit_iff_ne_zero.mpr hz)]

theorem diagonal_leading_pole (p : ℕ) [Fact p.Prime] :
    Tendsto (fun s : ℂ => (s-1)^4 * primeDiagonalSeries p s) (𝓝[≠] 1)
      (𝓝 ((6/(Real.pi:ℂ)^2) * (1-(p:ℂ)⁻¹)^3/(1+(p:ℂ)⁻¹))) := by
  have hp : p.Prime := Fact.out
  have h₁ := LFunctionTrivChar_residue_one (N := p)
  simp only [hp.primeFactors,Finset.prod_singleton] at h₁
  have hcont : ContinuousAt (fun s : ℂ => LFunctionTrivChar p (2*s)) 1 := by
    apply ContinuousAt.comp (g := LFunctionTrivChar p)
    · exact (differentiableAt_LFunction (1 : DirichletCharacter ℂ p) _ (.inl (by norm_num))).continuousAt
    · fun_prop
  have hnon : LFunctionTrivChar p (2*1) ≠ 0 :=
    LFunction_ne_zero_of_one_le_re (χ := (1 : DirichletCharacter ℂ p))
      (.inr (by norm_num)) (by norm_num)
  have h := (h₁.pow 4).div (hcont.tendsto.mono_left nhdsWithin_le_nhds) hnon
  have h2 : LFunctionTrivChar p 2 = (1-((p:ℂ)⁻¹)^2)*((Real.pi:ℂ)^2/6) := by
    rw [LFunctionTrivChar_eq_mul_riemannZeta (by norm_num),hp.primeFactors,
      Finset.prod_singleton,riemannZeta_two]
    norm_num [Complex.cpow_neg,inv_pow]
  have hsub : 1-(p:ℂ)⁻¹ ≠ 0 := by
    intro he
    have e : (p:ℂ) = 1 := by simpa using (congrArg Inv.inv (sub_eq_zero.mp he).symm)
    exact hp.ne_one (by exact_mod_cast e)
  convert h using 2
  · dsimp [primeDiagonalSeries]
    ring
  · rw [mul_one,h2,show 1-((p:ℂ)⁻¹)^2=(1-(p:ℂ)⁻¹)*(1+(p:ℂ)⁻¹) by ring]
    field_simp

end YoungWu
end

-- FamilyKernel
section
open Finset
namespace YoungWu

noncomputable def primeParityKernel {p : ℕ} [Fact p.Prime] (a b : ZMod p) (W : ℕ → ℂ) : ℂ :=
  if a = 0 ∨ b = 0 then 0 else
    (if b = a then ((p-1 : ℕ):ℂ) else 0) * ((W 0+W 1)/2) +
    (if b = -a then ((p-1 : ℕ):ℂ) else 0) * ((W 0-W 1)/2) - W 0

private theorem two_parities {p : ℕ} (χ : DirichletCharacter ℂ p) (W : ℕ → ℂ) :
    W (parity χ) = (W 0+W 1)/2 + χ (-1)*((W 0-W 1)/2) := by
  rcases χ.even_or_odd with h | h
  · rw [show parity χ=0 by simp [parity,h],show χ (-1)=1 from h]; ring
  · rw [show parity χ=1 by simp [parity,h.not_even],show χ (-1)= -1 from h]; ring

theorem sum_prime_parity {p : ℕ} [Fact p.Prime] (a b : ZMod p) (W : ℕ → ℂ) :
    (∑ χ ∈ (univ : Finset (DirichletCharacter ℂ p)).erase 1, χ a * χ⁻¹ b * W (parity χ)) =
      primeParityKernel a b W := by
  classical
  by_cases hz : a=0 ∨ b=0
  · rcases hz with h | h <;> subst_vars <;> simp [primeParityKernel,MulChar.map_zero]
  have ha : IsUnit a := isUnit_iff_ne_zero.mpr fun h => hz (.inl h)
  have hb : IsUnit b := isUnit_iff_ne_zero.mpr fun h => hz (.inr h)
  let F (χ : DirichletCharacter ℂ p) := χ a * χ⁻¹ b * W (parity χ)
  have he (χ : DirichletCharacter ℂ p) :
      F χ = χ b⁻¹ * χ a * ((W 0+W 1)/2) + χ b⁻¹ * χ (-a) * ((W 0-W 1)/2) := by
    dsimp [F]
    rw [two_parities χ W,MulChar.inv_apply',show -a = (-1)*a by ring,map_mul]
    ring
  have htot := sum_erase_add (s := (univ : Finset (DirichletCharacter ℂ p))) F (mem_univ 1)
  have hone : F 1 = W 0 := by
    have hi : (1 : DirichletCharacter ℂ p).Even := by
      exact MulChar.one_apply isUnit_neg_one
    simp [F,parity,hi,MulChar.one_apply ha,MulChar.one_apply hb]
  change (∑ χ ∈ (univ : Finset (DirichletCharacter ℂ p)).erase 1, F χ) = _
  rw [primeParityKernel,ite_eq_right hz,eq_sub_of_add_eq htot,hone]
  simp_rw [he]
  rw [sum_add_distrib,← sum_mul,← sum_mul,DirichletCharacter.sum_char_inv_mul_char_eq ℂ hb,
    DirichletCharacter.sum_char_inv_mul_char_eq ℂ hb,Nat.totient_prime (Fact.out : p.Prime)]

end YoungWu
end

-- CentralMellin
section
open Complex Filter MeasureTheory Set Asymptotics Finset
open scoped Topology

namespace YoungWu

private noncomputable def countStep (f : ℕ → ℂ) (t : ℝ) : ℂ :=
  (Ioi (1 : ℝ)).indicator (fun u => ∑ k ∈ Finset.Icc 1 ⌊u⌋₊, f k) t

private theorem mellin_prefix (f : ℕ → ℂ) (s : ℂ) :
    mellin (countStep f) (-s) =
      ∫ t in Ioi (1 : ℝ), (∑ k ∈ Finset.Icc 1 ⌊t⌋₊, f k) * (t : ℂ)^(-(s+1)) := by
  rw [mellin, ← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi]
  congr 1
  funext t
  by_cases ht : 1 < t
  · have ht₀ : 0 < t := zero_lt_one.trans ht
    simp [countStep, Set.indicator, ht, ht₀, smul_eq_mul, show -(s+1)=-s-1 by ring,
      mul_comm]
  · simp [countStep, Set.indicator, ht, smul_eq_mul]

private theorem diff_mellin_prefix {f : ℕ → ℂ} {B : ℝ}
    (hb : ∀ n, ‖∑ k ∈ Finset.Icc 1 n, f k‖ ≤ B) {s : ℂ} (hs : 0 < s.re) :
    DifferentiableAt ℂ (mellin (countStep f)) (-s) := by
  have hbound (t : ℝ) : ‖countStep f t‖ ≤ B := by
    by_cases h : 1 < t
    · simpa [countStep, Set.indicator, h] using hb ⌊t⌋₊
    · simpa [countStep, Set.indicator, h] using (norm_nonneg _).trans (hb 0)
  have hm : Measurable (countStep f) := by
    exact ((measurable_of_countable (fun n : ℕ => ∑ k ∈ Finset.Icc 1 n, f k)).comp
      Nat.measurable_floor).indicator measurableSet_Ioi
  apply mellin_differentiableAt_of_isBigO_rpow (a := 0) (b := -s.re-1)
  · exact ((locallyIntegrable_const B).mono hm.aestronglyMeasurable
      (.of_forall fun t => (hbound t).trans (le_abs_self _))).locallyIntegrableOn _
  · exact isBigO_iff.mpr ⟨B, .of_forall fun t => by simpa using hbound t⟩
  · simpa using hs
  · refine isBigO_iff.mpr ⟨0, ?_⟩
    filter_upwards [nhdsWithin_le_nhds (gt_mem_nhds (zero_lt_one : (0:ℝ)<1))] with t ht
    simp [countStep, Set.indicator, not_lt.mpr ht.le]
  · simp

private theorem bounded_prefix {p : ℕ} [NeZero p] (Φ : ZMod p → ℂ)
    (h₀ : Φ 0 = 0) (hmean : ∑ z, Φ z = 0) :
    ∃ B : ℝ, ∀ n : ℕ, ‖∑ k ∈ Finset.Icc 1 n, Φ (k : ZMod p)‖ ≤ B := by
  let F (n : ℕ) := ∑ i ∈ range n, Φ (i : ZMod p)
  have hfull : F p = 0 := by
    cases p with
    | zero => exact (NeZero.ne 0 rfl).elim
    | succ p =>
      dsimp [F]
      rw [← Fin.sum_univ_eq_sum_range]
      change (∑ i : ZMod (p+1), Φ (i.val : ZMod (p+1))) = 0
      simpa only [ZMod.natCast_zmod_val] using hmean
  have hper : Function.Periodic F p := by
    intro n
    dsimp [F]
    rw [Nat.add_comm n p, sum_range_add, show (∑ i ∈ range p, Φ (i : ZMod p))=0 from hfull]
    simp
  refine ⟨∑ j ∈ range p, ‖F j‖, fun n => ?_⟩
  have heq : (∑ k ∈ Finset.Icc 1 n, Φ (k : ZMod p)) = F (n+1) := by
    dsimp [F]
    rw [Nat.range_succ_eq_Icc_zero, ← Finset.insert_Icc_add_one_left_eq_Icc n.zero_le,
      sum_insert (by simp)]
    simp [h₀]
  rw [heq, ← hper.map_mod_nat (n+1)]
  exact single_le_sum (fun j _ => norm_nonneg (F j))
    (mem_range.mpr (Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne p))))

theorem residue_partial_LFunction {p : ℕ} [NeZero p] (Φ : ZMod p → ℂ)
    (h₀ : Φ 0 = 0) (hmean : ∑ z, Φ z = 0)
    {s : ℂ} (hs : 0 < s.re) :
    Tendsto (fun n : ℕ => ∑ k ∈ Finset.Icc 0 n, (k : ℂ)^(-s) * Φ (k : ZMod p))
      atTop (𝓝 (ZMod.LFunction Φ s)) := by
  obtain ⟨B,hb⟩ := bounded_prefix Φ h₀ hmean
  let f (k : ℕ) := Φ (k : ZMod p)
  have hf₀ : f 0 = 0 := by simpa [f] using h₀
  have hO : (fun n => ∑ k ∈ Finset.Icc 1 n, f k) =O[atTop] fun n => (n:ℝ)^(0:ℝ) :=
    isBigO_iff.mpr ⟨B, .of_forall fun n => by simpa only [Real.rpow_zero, norm_one, mul_one] using hb n⟩
  let G (z : ℂ) := z * mellin (countStep f) (-z)
  have hop : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const continuous_re
  have hG : AnalyticOnNhd ℂ G {z : ℂ | 0 < z.re} := by
    apply DifferentiableOn.analyticOnNhd _ hop
    intro z hz
    exact (differentiableAt_id.mul ((diff_mellin_prefix hb hz).comp z
      (hasDerivAt_neg z).differentiableAt)).differentiableWithinAt
  have hF := ((ZMod.differentiable_LFunction_of_sum_zero hmean).differentiableOn).analyticOnNhd hop
  have he : ZMod.LFunction Φ =ᶠ[𝓝 (2 : ℂ)] G := by
    filter_upwards [(continuous_re.tendsto (2 : ℂ)).eventually
      (lt_mem_nhds (by norm_num : (1 : ℝ) < (2 : ℂ).re))] with z hz
    rw [ZMod.LFunction_eq_LSeries Φ hz]
    exact (LSeries_eq_mul_integral f le_rfl (zero_lt_one.trans hz)
      (ZMod.LSeriesSummable_of_one_lt_re Φ hz) hO).trans (by dsimp [G]; rw [mellin_prefix])
  rw [hF.eqOn_of_preconnected_of_eventuallyEq hG (convex_halfSpace_re_gt 0).isPreconnected
    (show (2 : ℂ) ∈ {z : ℂ | 0 < z.re} by norm_num) he hs]
  dsimp only [G]
  rw [mellin_prefix, ← integral_const_mul]
  have h₃ (t : ℝ) (ht : t ∈ Set.Ici 1) : DifferentiableAt ℝ (fun x : ℝ => (x:ℂ)^(-s)) t :=
    differentiableAt_id.ofReal_cpow_const (-s) (zero_lt_one.trans_le ht).ne'
  have h₄ (n : ℕ) : ∑ k ∈ Finset.Icc 0 n, f k = ∑ k ∈ Finset.Icc 1 n, f k := by
    rw [← Finset.insert_Icc_add_one_left_eq_Icc n.zero_le, sum_insert (by simp), hf₀, zero_add, zero_add]
  simp_rw [← h₄] at hO
  convert tendsto_sum_mul_atTop_nhds_one_sub_integral₀ (f := fun x => (x : ℂ)^(-s))
    (l := 0) f hf₀ h₃ ?_ ?_ ?_ (integrableAtFilter_rpow_atTop_iff.mpr
      (show (-s-1).re + 0 < -1 by simp; linarith))
  · rw [zero_sub, ← integral_neg]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    rw [deriv_ofReal_cpow_const (-s) (zero_lt_one.trans ht).ne', h₄]
    ring_nf
  · exact (Iff.mpr integrableOn_Ici_iff_integrableOn_Ioi <|
      integrableOn_Ioi_deriv_ofReal_cpow zero_lt_one (by simp; linarith)).locallyIntegrableOn
  · have hlim := (tendsto_rpow_neg_atTop hs).comp tendsto_natCast_atTop_atTop
    apply IsBigO.trans_tendsto _ hlim
    exact IsBigO.mul_atTop_rpow_natCast_of_isBigO_rpow (-s.re) _ _
      (isBigO_norm_left.mp (norm_ofReal_cpow_eventually_eq_atTop _).isBigO.natCast_atTop)
      hO (by simp)
  · refine .mul_atTop_rpow_of_isBigO_rpow (-(s+1).re) 0 _ ?_ ?_ (by rw [← neg_re, neg_add'])
    · simpa [-neg_add_rev, neg_add'] using! isBigO_deriv_ofReal_cpow_const_atTop _
    · refine isBigO_iff.mpr ⟨B, .of_forall fun t => ?_⟩
      rw [h₄]
      simpa using hb ⌊t⌋₊

end YoungWu
end

-- Characters
section
open Finset Filter
open scoped Topology

namespace YoungWu

def LogTable (p g : ℕ) (dlog : ℕ → ℕ) : Prop :=
  ∀ n : ℕ, ¬p ∣ n → dlog n < p - 1 ∧ g ^ dlog n % p = n % p

theorem rep_nonzero {p : ℕ} (i : Fin (p - 1)) : ¬p ∣ (i.val + 1) :=
  Nat.not_dvd_of_pos_of_lt (by omega) (by omega)

def logIndex {p g : ℕ} {dlog : ℕ → ℕ} (hl : LogTable p g dlog)
    (i : Fin (p - 1)) : Fin (p - 1) :=
  ⟨dlog (i.val + 1), (hl _ (rep_nonzero i)).1⟩

theorem logIndex_injective {p g : ℕ} {dlog : ℕ → ℕ} (hl : LogTable p g dlog) :
    Function.Injective (logIndex hl) := by
  intro i j h
  have h' : dlog (i.val + 1) = dlog (j.val + 1) := congrArg Fin.val h
  have hi := (hl _ (rep_nonzero i)).2
  have hj := (hl _ (rep_nonzero j)).2
  rw [Nat.mod_eq_of_lt (by omega : i.val + 1 < p), h'] at hi
  rw [Nat.mod_eq_of_lt (by omega : j.val + 1 < p)] at hj
  exact Fin.ext (by omega)

theorem period_sum {p g r : ℕ} {dlog : ℕ → ℕ} (_hp : 3 ≤ p)
    (hl : LogTable p g dlog) (hr : 1 ≤ r ∧ r < p - 1) :
    ∑ i : Fin (p - 1), Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
      (((r * dlog (i.val + 1) : ℕ) : ℂ) / (((p - 1 : ℕ) : ℂ)))) = 0 := by
  let z := Complex.exp (2 * (Real.pi : ℂ) * Complex.I / (((p - 1 : ℕ) : ℂ)))
  have hz : IsPrimitiveRoot z (p - 1) := Complex.isPrimitiveRoot_exp _ (by omega)
  have hne := hz.pow_ne_one_of_pos_of_lt (by omega : r ≠ 0) hr.2
  have hone : (z ^ r) ^ (p - 1) = 1 := by
    rw [← pow_mul, Nat.mul_comm, pow_mul, hz.pow_eq_one, one_pow]
  have hs := geom_sum_mul (z ^ r) (p - 1)
  rw [hone, sub_self] at hs
  have hsum := (mul_eq_zero.mp hs).resolve_right (sub_ne_zero.mpr hne)
  let e := Equiv.ofBijective (logIndex hl)
    ⟨logIndex_injective hl, Finite.injective_iff_surjective.mp (logIndex_injective hl)⟩
  calc
    _ = ∑ i : Fin (p - 1), (z ^ r) ^ (e i).val := by
      apply sum_congr rfl
      intro i _
      change _ = (z ^ r) ^ dlog (i.val + 1)
      rw [← pow_mul, ← Complex.exp_nat_mul]
      congr 1
      push_cast
      ring
    _ = ∑ i : Fin (p - 1), (z ^ r) ^ i.val := e.sum_comp (fun i : Fin (p - 1) => (z ^ r) ^ i.val)
    _ = 0 := by simpa only [Fin.sum_univ_eq_sum_range] using hsum

theorem log_congr {p g n m : ℕ} {dlog : ℕ → ℕ} (hl : LogTable p g dlog)
    (hn : ¬p ∣ n) (hm : ¬p ∣ m) (hnm : n % p = m % p) : dlog n = dlog m := by
  have surj := Finite.surjective_of_injective (logIndex_injective hl)
  obtain ⟨i, hi⟩ := surj ⟨dlog n, (hl n hn).1⟩
  obtain ⟨j, hj⟩ := surj ⟨dlog m, (hl m hm).1⟩
  have hei : dlog (i.val + 1) = dlog n := congrArg Fin.val hi
  have hej : dlog (j.val + 1) = dlog m := congrArg Fin.val hj
  have hr₁ := (hl _ (rep_nonzero i)).2
  have hr₂ := (hl _ (rep_nonzero j)).2
  rw [hei, (hl n hn).2, Nat.mod_eq_of_lt (by omega : i.val + 1 < p)] at hr₁
  rw [hej, (hl m hm).2, Nat.mod_eq_of_lt (by omega : j.val + 1 < p)] at hr₂
  have hij : i = j := Fin.ext (by omega)
  exact hei.symm.trans ((congrArg (fun t : Fin (p - 1) => dlog (t.val + 1)) hij).trans hej)

noncomputable def coeff (p r : ℕ) (dlog : ℕ → ℕ) (n : ℕ) : ℂ :=
  if p ∣ n then 0 else Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
    (((r * dlog n : ℕ) : ℂ) / (((p - 1 : ℕ) : ℂ))))

theorem coeff_period {p g r : ℕ} {dlog : ℕ → ℕ} (hl : LogTable p g dlog) :
    Function.Periodic (coeff p r dlog) p := by
  intro n
  by_cases hn : p ∣ n
  · simp [coeff, hn]
  · have hn' : ¬p ∣ n + p := by simpa using hn
    simp [coeff, hn', hn, log_congr hl hn' hn (Nat.add_mod_right n p)]

theorem weighted_limit {p g r : ℕ} {dlog : ℕ → ℕ} (hp : 3 ≤ p)
    (hl : LogTable p g dlog) (hr : 1 ≤ r ∧ r < p - 1) :
    ∃ v : ℂ, Tendsto (fun N : ℕ => ∑ j ∈ range N,
      (((j + 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ))) • coeff p r dlog (j + 1)) atTop (𝓝 v) := by
  let a := fun j => coeff p r dlog (j + 1)
  let f := fun j : ℕ => ((j + 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ))
  let F := fun n => ∑ j ∈ range n, a j
  have hshort : F (p - 1) = 0 := by
    dsimp only [F, a]
    rw [← Fin.sum_univ_eq_sum_range]
    simpa only [coeff, ite_eq_right (rep_nonzero _)] using period_sum hp hl hr
  have hzero : F p = 0 := by
    have hpe : p - 1 + 1 = p := by omega
    change ∑ j ∈ range p, a j = 0
    conv_lhs => arg 1; rw [← hpe]
    rw [sum_range_succ, show (∑ j ∈ range (p - 1), a j) = 0 from hshort]
    simp [a, hpe, coeff]
  have hper : Function.Periodic F p := by
    intro n
    change ∑ j ∈ range (n + p), a j = ∑ j ∈ range n, a j
    rw [Nat.add_comm n p, sum_range_add, show (∑ j ∈ range p, a j) = 0 from hzero, zero_add]
    apply sum_congr rfl
    intro i _
    change coeff p r dlog (p + i + 1) = coeff p r dlog (i + 1)
    rw [show p + i + 1 = i + 1 + p by omega]
    exact coeff_period hl _
  have hbounded (n : ℕ) : ‖F n‖ ≤ ∑ j ∈ range p, ‖F j‖ := by
    rw [← hper.map_mod_nat n]
    exact single_le_sum (fun j _ => norm_nonneg (F j)) (mem_range.mpr (Nat.mod_lt _ (by omega)))
  have hmono : Antitone f := by
    intro m n h
    apply Real.rpow_le_rpow_of_nonpos (by positivity) _ (by norm_num)
    exact_mod_cast Nat.succ_le_succ h
  have h0 : Tendsto f atTop (𝓝 0) := by
    exact (tendsto_rpow_neg_atTop (by norm_num : 0 < (1/2 : ℝ))).comp
      (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
  exact cauchySeq_tendsto_of_complete
    (hmono.cauchySeq_series_mul_of_tendsto_zero_of_bounded h0 hbounded)

end YoungWu
end

-- Orthogonality
section
open Finset

namespace YoungWu

theorem generator_order {p g : ℕ} (hp : 3 ≤ p) (hprime : p.Prime)
    (hg : g ∈ Icc 1 (p - 1)) (hgen : ∀ d ∈ Icc 1 (p - 2), g ^ d % p ≠ 1) :
    IsPrimitiveRoot (g : ZMod p) (p - 1) := by
  let _ : Fact p.Prime := ⟨hprime⟩
  have hgb := mem_Icc.mp hg
  have hnd : ¬p ∣ g := Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
  have hnz : (g : ZMod p) ≠ 0 := by simpa [ZMod.natCast_eq_zero_iff] using hnd
  refine IsPrimitiveRoot.mk_of_lt _ (by omega) (ZMod.pow_card_sub_one_eq_one hnz) ?_
  intro l hl hlp heq
  have hm : g ^ l % p = 1 % p :=
    (ZMod.natCast_eq_natCast_iff' _ _ _).mp (by simpa only [Nat.cast_pow, Nat.cast_one] using heq)
  exact hgen l (mem_Icc.mpr (by omega)) (hm.trans (Nat.mod_eq_of_lt (by omega)))

theorem exponent_congruence {M : Type*} [CommMonoid M] {z : M} {q A B : ℕ}
    (hz : IsPrimitiveRoot z q) (hq : 0 < q) :
    z ^ A = z ^ B ↔ A % q = B % q := by
  have hi : IsOfFinOrder z := isOfFinOrder_iff_pow_eq_one.mpr ⟨q, hq, hz.pow_eq_one⟩
  rw [hz.eq_orderOf]
  exact (hi.pow_inj_mod (n := A) (m := B))

end YoungWu
end

-- LogCharacters
section
open Finset
namespace YoungWu

noncomputable def logRoot (p : ℕ) : ℂ :=
  Complex.exp (2 * (Real.pi : ℂ) * Complex.I / (((p-1 : ℕ) : ℂ)))

private lemma logRoot_primitive {p : ℕ} (hp : 3 ≤ p) : IsPrimitiveRoot (logRoot p) (p-1) :=
  Complex.isPrimitiveRoot_exp _ (by omega)

section
variable {p g : ℕ} [Fact p.Prime] {L : ℕ → ℕ}

private theorem log_pow_rep (hl : LogTable p g L) (x : ZMod p) (hx : x ≠ 0) : (g : ZMod p) ^ L x.val = x := by
  have hn : ¬p ∣ x.val := by simpa only [← ZMod.natCast_eq_zero_iff, ZMod.natCast_zmod_val] using hx
  simpa only [Nat.cast_pow, ZMod.natCast_zmod_val] using
    (ZMod.natCast_eq_natCast_iff' _ _ _).mpr (hl x.val hn).2

private theorem one_log (hg : IsPrimitiveRoot (g : ZMod p) (p-1)) (hl : LogTable p g L) (h : 3 ≤ p) : L (1 : ZMod p).val = 0 := by
  have hn : ¬p ∣ (1 : ZMod p).val := by simp only [← ZMod.natCast_eq_zero_iff, ZMod.natCast_zmod_val, one_ne_zero, not_false_eq_true]
  have he := (exponent_congruence hg (by omega) (A := L (1 : ZMod p).val) (B := 0)).mp
    ((log_pow_rep hl 1 one_ne_zero).trans (pow_zero _).symm)
  simpa [Nat.mod_eq_of_lt (hl _ hn).1] using he

noncomputable def logCharacter (hp : 3 ≤ p) (hg : IsPrimitiveRoot (g : ZMod p) (p-1))
    (hl : LogTable p g L) (r : ℕ) : DirichletCharacter ℂ p where
  toFun x := if x = 0 then 0 else (logRoot p ^ L x.val)^r
  map_nonunit' x h := by simp [show x = 0 by simpa using h]
  map_one' := by simp [one_log hg hl hp]
  map_mul' x y := by
    by_cases hx : x = 0
    · simp [hx]
    by_cases hy : y = 0
    · simp [hy]
    have hxy := mul_ne_zero hx hy
    have hcongr : L (x*y).val % (p-1) = (L x.val + L y.val) % (p-1) :=
      (exponent_congruence hg (by omega)).mp (by rw [log_pow_rep hl _ hxy, pow_add,
        log_pow_rep hl _ hx, log_pow_rep hl _ hy])
    have he := (exponent_congruence (logRoot_primitive hp) (by omega)).mpr hcongr
    simp only [ite_eq_right hx, ite_eq_right hy, ite_eq_right hxy, he, pow_add, mul_pow]

variable (hp : 3 ≤ p) (hg : IsPrimitiveRoot (g : ZMod p) (p-1)) (hl : LogTable p g L)

theorem logCharacter_coeff (r n : ℕ) : logCharacter hp hg hl r (n : ZMod p) = coeff p r L n := by
  by_cases hn : p ∣ n
  · simp [logCharacter, coeff, hn, (ZMod.natCast_eq_zero_iff _ _).mpr hn]
  have hx : (n : ZMod p) ≠ 0 := by simpa [ZMod.natCast_eq_zero_iff] using hn
  have hn' : ¬p ∣ (n : ZMod p).val := by simpa only [← ZMod.natCast_eq_zero_iff, ZMod.natCast_zmod_val] using hx
  have he := log_congr hl hn' hn (show (n : ZMod p).val % p = n % p by rw [ZMod.val_natCast, Nat.mod_mod])
  simp only [logCharacter, MonoidHom.coe_mk, OneHom.coe_mk, MulChar.coe_mk, hx, ite_false, he, coeff, hn]
  change (logRoot p ^ L n)^r = _
  rw [← pow_mul, logRoot, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

theorem logCharacter_generator (r : ℕ) :
    logCharacter hp hg hl r (g : ZMod p) = logRoot p ^ r := by
  have hx : (g : ZMod p) ≠ 0 := hg.ne_zero (by omega)
  have hn : ¬p ∣ (g : ZMod p).val := by simpa only [← ZMod.natCast_eq_zero_iff, ZMod.natCast_zmod_val] using hx
  have he := (exponent_congruence hg (by omega) (A := L (g : ZMod p).val) (B := 1)).mp
    ((log_pow_rep hl _ hx).trans (pow_one _).symm)
  have hlog : L (g : ZMod p).val = 1 := by
    simpa only [Nat.mod_eq_of_lt (hl _ hn).1, Nat.mod_eq_of_lt (show 1 < p-1 by omega)] using he
  change (if (g : ZMod p) = 0 then 0 else (logRoot p ^ L (g : ZMod p).val)^r) = _
  simp only [ite_eq_right hx, hlog, pow_one]

theorem logCharacter_nonprincipal {r : ℕ} (hr : r ∈ Icc 1 (p-2)) :
    logCharacter hp hg hl r ≠ 1 := by
  intro he
  have h₁ := logCharacter_generator hp hg hl r
  rw [he, MulChar.one_apply (isUnit_iff_ne_zero.mpr (hg.ne_zero (by omega)))] at h₁
  have := mem_Icc.mp hr
  exact (logRoot_primitive hp).pow_ne_one_of_pos_of_lt (by omega) (by omega) h₁.symm

theorem logCharacter_zero : logCharacter hp hg hl 0 = 1 := by
  apply MulChar.ext
  intro u
  change (if (u : ZMod p) = 0 then 0 else (logRoot p ^ L (u : ZMod p).val)^0) = _
  simp only [ite_eq_right u.ne_zero, pow_zero, MulChar.one_apply_coe]

theorem logCharacter_bijective :
    Function.Bijective (fun r : Fin (p-1) => logCharacter hp hg hl r.val) := by
  classical
  let _ := Fintype.ofFinite (DirichletCharacter ℂ p)
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  constructor
  · intro i j h
    apply Fin.ext
    have he := congrArg (fun χ : DirichletCharacter ℂ p => χ (g : ZMod p)) h
    change logCharacter hp hg hl i.val (g : ZMod p) =
      logCharacter hp hg hl j.val (g : ZMod p) at he
    rw [logCharacter_generator, logCharacter_generator] at he
    simpa only [Nat.mod_eq_of_lt i.isLt, Nat.mod_eq_of_lt j.isLt] using
      (exponent_congruence (logRoot_primitive hp) (by omega)).mp he
  · rw [Fintype.card_fin, ← Nat.card_eq_fintype_card,
      DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity, Nat.totient_prime Fact.out]

end
end YoungWu
end

-- Limits
section
open Filter Finset
open scoped Topology

namespace YoungWu

noncomputable def partialSum (p : ℕ) (dlog : ℕ → ℕ) (r N : ℕ) : ℂ :=
  ∑ n ∈ (Finset.Icc 1 N).filter (fun n : ℕ => ¬(p ∣ n)),
    Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
      (((r * dlog n : ℕ) : ℂ) / (((p - 1 : ℕ) : ℂ)))) *
      (((n : ℝ) ^ (-((1 : ℝ) / 2)) : ℝ) : ℂ)

noncomputable def moment (p : ℕ) (v : ℕ → ℂ) : ℝ :=
  (1 / (((p - 2 : ℕ) : ℝ))) * ∑ r ∈ Finset.Icc 1 (p - 2), ‖v r‖ ^ 4

theorem moment_tendsto {p : ℕ} {dlog : ℕ → ℕ} {v : ℕ → ℂ}
    (h : ∀ r ∈ Finset.Icc 1 (p - 2),
      Tendsto (partialSum p dlog r) atTop (𝓝 (v r))) :
    Tendsto (fun N => moment p (fun r => partialSum p dlog r N)) atTop (𝓝 (moment p v)) := by
  unfold moment
  exact tendsto_const_nhds.mul (tendsto_finsetSum _ (fun r hr => ((h r hr).norm.pow 4)))

theorem transfer {p : ℕ} {dlog : ℕ → ℕ} {v : ℕ → ℂ} {main error scale : ℝ}
    (h : ∀ r ∈ Finset.Icc 1 (p - 2),
      Tendsto (partialSum p dlog r) atTop (𝓝 (v r)))
    (hs : 0 < scale) (hb : |moment p v - main| ≤ error * scale) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, |moment p (fun r => partialSum p dlog r N) - main| ≤
      (error + 1) * scale := by
  have ht := ((moment_tendsto h).sub_const main).abs
  have hlt : |moment p v - main| < (error + 1) * scale := by linarith
  exact eventually_atTop.1 ((ht.eventually_lt_const hlt).mono (fun _ ht' => ht'.le))

theorem necessary {p : ℕ} {dlog : ℕ → ℕ} {v : ℕ → ℂ} {main budget : ℝ}
    (h : ∀ r ∈ Finset.Icc 1 (p - 2),
      Tendsto (partialSum p dlog r) atTop (𝓝 (v r)))
    (hb : ∃ N₀ : ℕ, ∀ N ≥ N₀,
      |moment p (fun r => partialSum p dlog r N) - main| ≤ budget) :
    |moment p v - main| ≤ budget := by
  exact le_of_tendsto (((moment_tendsto h).sub_const main).abs) (eventually_atTop.2 hb)

end YoungWu
end

-- Reduction
section
open Filter Finset
open scoped Topology

namespace YoungWu

noncomputable def frozen : Prop :=
letI := Classical.propDecidable;
∃ (a₃ a₂ a₁ a₀ : ℝ),
  ∀ ε : ℝ, 0 < ε →
    ∃ C_fm : ℝ, 0 < C_fm ∧
      ∀ (p g : ℕ) (dlog : ℕ → ℕ),
        3 ≤ p → p.Prime →
        g ∈ Finset.Icc 1 (p - 1) →
        (∀ d ∈ Finset.Icc 1 (p - 2), (g ^ d) % p ≠ 1) →
        (∀ n : ℕ, ¬(p ∣ n) →
          dlog n < p - 1 ∧ ((g ^ (dlog n)) % p = n % p)) →
        ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
          |((1 / (((p - 2 : ℕ) : ℝ))) *
              (∑ r ∈ Finset.Icc 1 (p - 2),
                (‖∑ n ∈ (Finset.Icc 1 N).filter (fun n : ℕ => ¬(p ∣ n)),
                    Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
                      ((((r * dlog n : ℕ) : ℂ)) / (((p - 1 : ℕ) : ℂ)))) *
                    ((((n : ℝ) ^ (-((1 : ℝ) / 2))) : ℝ) : ℂ)‖ ^ 4))) -
           ((1 / (2 * (Real.pi ^ 2))) * ((Real.log (p : ℝ)) ^ 4) +
            a₃ * ((Real.log (p : ℝ)) ^ 3) +
            a₂ * ((Real.log (p : ℝ)) ^ 2) +
            a₁ * Real.log (p : ℝ) + a₀)| ≤
            C_fm * ((p : ℝ) ^ (-((1 : ℝ) / 14) + ε))

theorem exact_partial_limit {p g r : ℕ} {dlog : ℕ → ℕ} (hp : 3 ≤ p)
    (hl : LogTable p g dlog) (hr : r ∈ Icc 1 (p - 2)) :
    Tendsto (partialSum p dlog r) atTop (𝓝 (limUnder atTop (partialSum p dlog r))) := by
  apply tendsto_nhds_limUnder
  have hbounds := mem_Icc.mp hr
  obtain ⟨v, hv⟩ := weighted_limit hp hl (show 1 ≤ r ∧ r < p - 1 by omega)
  refine ⟨v, hv.congr ?_⟩
  intro N
  unfold partialSum
  rw [Finset.sum_filter, ← Finset.Ico_add_one_right_eq_Icc, sum_Ico_eq_sum_range]
  simp only [Nat.add_sub_cancel, Nat.add_comm 1]
  apply sum_congr rfl
  intro n _
  by_cases hn : p ∣ n + 1
  · simp [coeff, hn]
  · simp [coeff, hn, Complex.real_smul, mul_comm]

noncomputable def mainTerm (a₃ a₂ a₁ a₀ : ℝ) (p : ℕ) : ℝ :=
  (1 / (2 * Real.pi ^ 2)) * Real.log (p : ℝ) ^ 4 +
    a₃ * Real.log (p : ℝ) ^ 3 + a₂ * Real.log (p : ℝ) ^ 2 + a₁ * Real.log (p : ℝ) + a₀

noncomputable def limitEstimate : Prop :=
  ∃ a₃ a₂ a₁ a₀ : ℝ, ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
    ∀ (p g : ℕ) (dlog : ℕ → ℕ),
      3 ≤ p → p.Prime → g ∈ Icc 1 (p - 1) →
      (∀ d ∈ Icc 1 (p - 2), (g ^ d) % p ≠ 1) → LogTable p g dlog →
      |moment p (fun r => limUnder atTop (partialSum p dlog r)) - mainTerm a₃ a₂ a₁ a₀ p|
        ≤ C * (p : ℝ) ^ (-((1 : ℝ) / 14) + ε)

private theorem frozen_filter (n p : ℕ) :
    @Finset.filter ℕ (fun m => ¬p ∣ m) (fun m => Classical.propDecidable (¬p ∣ m)) (Icc 1 n) =
      (Icc 1 n).filter (fun m => ¬p ∣ m) :=
  Finset.filter_congr_decidable _ _ _

set_option maxHeartbeats 800000 in
theorem frozen_iff_limitEstimate : frozen ↔ limitEstimate := by
  constructor
  · rintro ⟨a₃, a₂, a₁, a₀, h⟩
    refine ⟨a₃, a₂, a₁, a₀, ?_⟩
    intro ε hε
    obtain ⟨C, hC, hb⟩ := h ε hε
    refine ⟨C, hC, ?_⟩
    intro p g dlog hp hprime hg hgen hl
    apply necessary (fun _ hr => exact_partial_limit hp hl hr)
    simpa only [moment, partialSum, mainTerm, frozen_filter] using hb p g dlog hp hprime hg hgen hl
  · rintro ⟨a₃, a₂, a₁, a₀, h⟩
    refine ⟨a₃, a₂, a₁, a₀, ?_⟩
    intro ε hε
    obtain ⟨C, hC, hb⟩ := h ε hε
    refine ⟨C + 1, by positivity, ?_⟩
    intro p g dlog hp hprime hg hgen hl
    have hpos : 0 < (p : ℝ) := by exact_mod_cast (show 0 < p by omega)
    simpa only [moment, partialSum, mainTerm, frozen_filter] using
      transfer (fun _ hr => exact_partial_limit hp hl hr) (Real.rpow_pos_of_pos hpos _)
        (hb p g dlog hp hprime hg hgen hl)

end YoungWu
end

-- CentralMoment
section
open Filter Finset
open scoped Topology

namespace YoungWu

section
variable {p g : ℕ} [Fact p.Prime] {L : ℕ → ℕ} (hp : 3 ≤ p)
  (hg : IsPrimitiveRoot (g : ZMod p) (p-1)) (hl : LogTable p g L)

theorem central_value {r : ℕ} (hr : r ∈ Icc 1 (p-2)) :
    Tendsto (partialSum p L r) atTop (𝓝 ((logCharacter hp hg hl r).LFunction (1/2))) := by
  let χ := logCharacter hp hg hl r
  have hm := χ.sum_eq_zero_of_ne_one (logCharacter_nonprincipal hp hg hl hr)
  have h := residue_partial_LFunction (χ : ZMod p → ℂ) χ.map_zero hm
    (show 0 < (1/2 : ℂ).re by norm_num)
  apply h.congr
  intro n
  unfold partialSum
  rw [← Finset.insert_Icc_add_one_left_eq_Icc n.zero_le, sum_insert (by simp)]
  simp only [Nat.cast_zero, χ.map_zero, mul_zero, zero_add, Finset.sum_filter]
  apply sum_congr rfl
  intro k hk
  change (k : ℂ)^(-(1/2 : ℂ)) * logCharacter hp hg hl r (k : ZMod p) = _
  rw [logCharacter_coeff]
  have hw : (k : ℂ)^(-(1/2 : ℂ)) = (((k : ℝ)^(-(1/2 : ℝ)) : ℝ) : ℂ) := by
    rw [Complex.ofReal_cpow (Nat.cast_nonneg k)]
    push_cast
    rfl
  rw [hw]
  by_cases hk' : p ∣ k <;> simp [coeff, hk', mul_comm]

noncomputable def centralMoment (p : ℕ) [NeZero p] : ℝ := by
  classical
  exact (1 / (((p-2 : ℕ) : ℝ))) *
    ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ p)).erase 1, ‖χ.LFunction (1/2)‖^4

include hp hg hl in
theorem limit_moment_eq_central :
    moment p (fun r => limUnder atTop (partialSum p L r)) = centralMoment p := by
  classical
  unfold centralMoment moment
  congr 1
  let f (r : ℕ) := logCharacter hp hg hl r
  have hbij := logCharacter_bijective hp hg hl
  apply sum_bij (fun r _ => f r)
  · intro r hr
    exact mem_erase.mpr ⟨logCharacter_nonprincipal hp hg hl hr, mem_univ _⟩
  · intro i hi j hj he
    have h₁ := mem_Icc.mp hi
    have h₂ := mem_Icc.mp hj
    exact congrArg Fin.val (hbij.1 (a₁ := ⟨i,by omega⟩) (a₂ := ⟨j,by omega⟩) he)
  · intro χ hχ
    obtain ⟨i,hi⟩ := hbij.2 χ
    have hn : i.val ≠ 0 := by
      intro hz
      change f i.val = χ at hi
      rw [hz, show f 0 = 1 from logCharacter_zero hp hg hl] at hi
      exact (mem_erase.mp hχ).1 hi.symm
    exact ⟨i.val,mem_Icc.mpr (by have := i.isLt; omega),hi⟩
  · intro r hr
    exact congrArg (fun v : ℂ => ‖v‖^4)
      (tendsto_nhds_unique (exact_partial_limit hp hl hr) (central_value hp hg hl hr))
end

private theorem prime_log_data {p : ℕ} [Fact p.Prime] (hp : 3 ≤ p) :
    ∃ g ∈ Icc 1 (p-1), (∀ e ∈ Icc 1 (p-2), g ^ e % p ≠ 1) ∧
      ∃ L, LogTable p g L := by
  classical
  obtain ⟨u,hu⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  have hord : orderOf u = p-1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hu, Nat.card_eq_fintype_card,
      ZMod.card_units_eq_totient, Nat.totient_prime Fact.out]
  let g := (u : ZMod p).val
  have hg : (g : ZMod p) = (u : ZMod p) := ZMod.natCast_zmod_val _
  have hprim : IsPrimitiveRoot (g : ZMod p) (p-1) := by
    rw [IsPrimitiveRoot.iff_orderOf, hg, orderOf_units, hord]
  have hgp : g < p := ZMod.val_lt _
  have hg₀ : 0 < g := Nat.pos_of_ne_zero fun h => u.ne_zero (by rw [← hg, h, Nat.cast_zero])
  refine ⟨g,mem_Icc.mpr (by omega),?_,?_⟩
  · intro e he h
    have := mem_Icc.mp he
    apply hprim.pow_ne_one_of_pos_of_lt (show e ≠ 0 by omega) (by omega)
    simpa only [Nat.cast_pow, Nat.cast_one] using (ZMod.natCast_eq_natCast_iff' _ _ _).mpr
      (h.trans (Nat.mod_eq_of_lt (by omega : 1 < p)).symm)
  · have hlog (n : ℕ) (hn : ¬p ∣ n) : ∃ k < p-1, g ^ k % p = n % p := by
      let v := Units.mk0 (n : ZMod p) (by simpa [ZMod.natCast_eq_zero_iff] using hn)
      have hmem := (isOfFinOrder_of_finite u).mem_zpowers_iff_mem_range_orderOf.mp (hu v)
      obtain ⟨k,hk,he⟩ := mem_image.mp hmem
      refine ⟨k,hord ▸ mem_range.mp hk,?_⟩
      apply (ZMod.natCast_eq_natCast_iff' _ _ _).mp
      simpa only [Nat.cast_pow, hg, Units.val_pow_eq_pow_val, v, Units.val_mk0] using
        congrArg (fun z : (ZMod p)ˣ => (z : ZMod p)) he
    let L (n : ℕ) := if hn : ¬p ∣ n then (hlog n hn).choose else 0
    refine ⟨L,fun n hn => ?_⟩
    simpa only [L, dite_eq_left hn] using (hlog n hn).choose_spec

noncomputable def centralEstimate : Prop :=
  ∃ a₃ a₂ a₁ a₀ : ℝ, ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
    ∀ (p : ℕ) [Fact p.Prime], 3 ≤ p →
      |centralMoment p - mainTerm a₃ a₂ a₁ a₀ p| ≤ C*(p : ℝ)^(-(1/14 : ℝ)+ε)

theorem frozen_of_central_estimate
    (h : centralEstimate) :
    frozen := by
  apply frozen_iff_limitEstimate.mpr
  obtain ⟨a₃,a₂,a₁,a₀,hm⟩ := h
  refine ⟨a₃,a₂,a₁,a₀,fun ε hε => ?_⟩
  obtain ⟨C,hC,hb⟩ := hm ε hε
  refine ⟨C,hC,fun p g L hp hprime hg hgen hl => ?_⟩
  let _ : Fact p.Prime := ⟨hprime⟩
  rw [limit_moment_eq_central hp (generator_order hp hprime hg hgen) hl]
  exact hb p hp

theorem frozen_iff_central_estimate : frozen ↔ centralEstimate := by
  refine ⟨fun h => ?_, frozen_of_central_estimate⟩
  obtain ⟨a₃,a₂,a₁,a₀,hm⟩ := frozen_iff_limitEstimate.mp h
  refine ⟨a₃,a₂,a₁,a₀,fun ε hε => ?_⟩
  obtain ⟨C,hC,hb⟩ := hm ε hε
  refine ⟨C,hC,fun p _ hp => ?_⟩
  obtain ⟨g,hg,hgen,L,hl⟩ := prime_log_data hp
  have hprime : p.Prime := Fact.out
  rw [← limit_moment_eq_central hp (generator_order hp hprime hg hgen) hl]
  exact hb p g L hp hprime hg hgen hl

end YoungWu
end

-- SmoothedMoment
section
open Finset
namespace YoungWu

noncomputable def smoothedTerm (p : ℕ) [Fact p.Prime] (v : ℕ × ℕ) : ℂ :=
  (1/(((p-2 : ℕ):ℂ))) * (v.1.divisors.card:ℂ) * (v.2.divisors.card:ℂ) *
    primeParityKernel (v.1 : ZMod p) (v.2 : ZMod p) (fun κ => weightedDivisor p κ v.1 v.2)

theorem smoothed_moment_sum {p : ℕ} [Fact p.Prime] (_hp : 3 ≤ p) :
    HasSum (smoothedTerm p) ((centralMoment p : ℝ) : ℂ) := by
  classical
  let S := (univ : Finset (DirichletCharacter ℂ p)).erase 1
  have hχ (χ : DirichletCharacter ℂ p) (h : χ ∈ S) : χ.IsPrimitive := by
    apply ((Nat.dvd_prime (Fact.out : p.Prime)).mp χ.conductor_dvd_level).resolve_left
    exact fun he => (mem_erase.mp h).1 (χ.eq_one_iff_conductor_eq_one.mpr he)
  let D (χ : DirichletCharacter ℂ p) (v : ℕ × ℕ) :=
    divisorCoeff χ v.1 * divisorCoeff χ⁻¹ v.2 * weightedDivisor p (parity χ) v.1 v.2
  have row (χ : DirichletCharacter ℂ p) (h : χ ∈ S) :
      HasSum (D χ) ((‖χ.LFunction (1/2)‖ ^ 4 : ℝ) : ℂ) :=
    fourth_moment_afe (hχ χ h) (mem_erase.mp h).1
  have hsum := (hasSum_sum row).mul_left (1/(((p-2:ℕ):ℂ)))
  have target : ((centralMoment p : ℝ):ℂ) =
      (1/(((p-2:ℕ):ℂ))) * ∑ χ ∈ S, ((‖χ.LFunction (1/2)‖ ^ 4 : ℝ) : ℂ) := by
    simp only [centralMoment,Complex.ofReal_mul,Complex.ofReal_div,Complex.ofReal_one,
      Complex.ofReal_natCast,Complex.ofReal_sum,S]
  rw [target]
  apply hsum.congr_fun
  intro v
  symm
  let W := fun κ => weightedDivisor p κ v.1 v.2
  have he (χ : DirichletCharacter ℂ p) : D χ v =
      ((v.1.divisors.card:ℂ)*(v.2.divisors.card:ℂ)) *
        (χ (v.1:ZMod p)*χ⁻¹ (v.2:ZMod p)*W (parity χ)) := by
    dsimp only [D,divisorCoeff,W]; ring
  change _ * (∑ χ ∈ S, D χ v) = smoothedTerm p v
  simp_rw [he]
  rw [← mul_sum,show S=(univ : Finset (DirichletCharacter ℂ p)).erase 1 from rfl,sum_prime_parity]
  dsimp only [smoothedTerm,W]; ring

end YoungWu
end

-- Diagonal
section
namespace YoungWu

noncomputable def diagonalTerm (p n : ℕ) : ℂ :=
  if p ∣ n then 0 else
    (n.divisors.card : ℂ)^2 / ((p-2:ℕ) * (n:ℂ)) *
      (((p-3:ℕ):ℂ) * mellinWeight 0 (((n*n:ℕ):ℝ)/(p:ℝ)^2) +
       ((p-1:ℕ):ℂ) * mellinWeight 1 (((n*n:ℕ):ℝ)/(p:ℝ)^2))

theorem diagonalTerm_eq {p : ℕ} [Fact p.Prime] (hp : 3 ≤ p) (n : ℕ) :
    smoothedTerm p (n,n) = diagonalTerm p n := by
  by_cases hd : p ∣ n
  · have hzero := (CharP.cast_eq_zero_iff (ZMod p) p n).2 hd
    simp [diagonalTerm,smoothedTerm,primeParityKernel,hzero,hd]
  have hn : (n : ZMod p) ≠ 0 := fun h => hd ((CharP.cast_eq_zero_iff _ p n).1 h)
  have htwo : (2:ZMod p) ≠ 0 := by
    change ((2:ℕ):ZMod p) ≠ 0
    exact fun h => (not_le.mpr hp : ¬ p ≤ 2) (Nat.le_of_dvd (by decide)
      ((CharP.cast_eq_zero_iff _ p 2).1 h))
  have hs : (n:ZMod p) ≠ -(n:ZMod p) := by
    intro h
    exact mul_ne_zero htwo hn ((two_mul _).trans (eq_neg_iff_add_eq_zero.mp h))
  have hnc : (n:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr fun h => hd (h ▸ dvd_zero p)
  have hscale : ((n:ℂ)*n)^(-(1/2:ℂ)) = (n:ℂ)⁻¹ := by
    rw [Complex.natCast_mul_natCast_cpow,← Complex.cpow_add _ _ hnc,
      show -(1/2:ℂ) + -(1/2:ℂ) = -1 by norm_num,Complex.cpow_neg_one]
  simp only [diagonalTerm,ite_eq_right hd,smoothedTerm,primeParityKernel,hn,or_self,ite_false,
    ite_true,hs,zero_mul,add_zero,weightedDivisor,hscale]
  rw [Nat.cast_sub (by omega : 3 ≤ p), Nat.cast_sub (by omega : 1 ≤ p)]
  push_cast
  ring

theorem central_diagonal_offDiagonal {p : ℕ} [Fact p.Prime] (hp : 3 ≤ p) :
    ((centralMoment p:ℝ):ℂ) = (∑' n, diagonalTerm p n) +
      ∑' v : {x : ℕ × ℕ // x.1 ≠ x.2}, smoothedTerm p v := by
  let s : Set (ℕ × ℕ) := {v | v.1 = v.2}
  let e : ℕ ≃ s :=
    { toFun := fun n => ⟨(n,n),rfl⟩
      invFun := fun v => v.1.1
      left_inv := fun _ => rfl
      right_inv := fun ⟨⟨m,n⟩,h⟩ => by change m=n at h; subst n; rfl }
  have h := smoothed_moment_sum hp
  rw [← h.tsum_eq,← h.summable.tsum_subtype_add_tsum_subtype_compl s]
  congr 1
  rw [← e.tsum_eq (fun v : s => smoothedTerm p v)]
  exact tsum_congr fun n => diagonalTerm_eq hp n

end YoungWu
end

-- DiagonalIntegral
section
open Complex MeasureTheory
namespace YoungWu

private lemma integrated_diagonal {p : ℕ} [Fact p.Prime] (K : ℝ → ℂ) (hK : Integrable K) :
    HasSum (fun n => ∫ t : ℝ, K t * primeDiagonalSummand p n (1+2*line t))
      (∫ t : ℝ, K t * primeDiagonalSeries p (1+2*line t)) := by
  let D (n : ℕ) (t : ℝ) := primeDiagonalSummand p n (1+2*line t)
  let b (n : ℕ) := ‖D n 0‖
  have h (t : ℝ) := prime_diagonal_series (p := p) (s := 1+2*line t) (by simp)
  have hb : Summable b := (h 0).summable.norm
  have hc (n : ℕ) : Continuous (D n) := by
    by_cases hd : p ∣ n
    · simp [D,primeDiagonalSummand,hd,continuous_const]
    have hn : n ≠ 0 := fun h => hd (h ▸ dvd_zero p)
    simp only [D,primeDiagonalSummand,ite_eq_right hd]
    apply continuous_const.mul
    apply continuous_const.cpow (by unfold line; fun_prop)
    exact fun _ => .inl (by simp; exact_mod_cast Nat.pos_of_ne_zero hn)
  have hnorm (n : ℕ) (t : ℝ) : ‖D n t‖ = b n := by
    by_cases hd : p ∣ n
    · simp [D,b,primeDiagonalSummand,hd]
    have hn : n ≠ 0 := fun h => hd (h ▸ dvd_zero p)
    simp [D,b,primeDiagonalSummand,hd,Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn)]
  apply hasSum_integral_of_dominated_convergence (fun n t => ‖K t‖ * b n)
  · exact fun n => hK.aestronglyMeasurable.mul (hc n).aestronglyMeasurable
  · intro n
    exact .of_forall fun t => (norm_mul _ _).trans_le (le_of_eq (congrArg (‖K t‖ * ·) (hnorm n t)))
  · exact .of_forall fun t => hb.mul_left _
  · simpa only [tsum_mul_left] using hK.norm.mul_const (∑' n, b n)
  · exact .of_forall fun t => (h t).mul_left _

noncomputable def diagonalIntegral (p κ : ℕ) [NeZero p] : ℂ :=
  (2*(Real.pi:ℂ))⁻¹ * ∫ t : ℝ, (gammaKernel κ t * ((p:ℂ)^line t)^2) *
    primeDiagonalSeries p (1+2*line t)

theorem diagonal_weight_series {p : ℕ} [Fact p.Prime] (κ : ℕ) :
    HasSum (fun n : ℕ => if p ∣ n then 0 else (n.divisors.card:ℂ)^2/(n:ℂ) *
      mellinWeight κ (((n*n:ℕ):ℝ)/(p:ℝ)^2)) (diagonalIntegral p κ) := by
  let K (t : ℝ) := gammaKernel κ t * ((p:ℂ)^line t)^2
  have h := (integrated_diagonal (p := p) K (weighted_conductor_integrable κ p)).mul_left (2*(Real.pi:ℂ))⁻¹
  apply h.congr_fun
  intro n
  by_cases hd : p ∣ n
  · simp [hd,primeDiagonalSummand]
  have hn : n ≠ 0 := fun h => hd (h ▸ dvd_zero p)
  have hnc : (n:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have hor (t : ℝ) : K t * primeDiagonalSummand p n (1+2*line t) =
      ((n.divisors.card:ℂ)^2/(n:ℂ)) *
      (gammaKernel κ t * ((((n*n:ℕ):ℝ)/(p:ℝ)^2 : ℝ):ℂ)^(-line t)) := by
    let z := line t
    have hc := conductor_scale n n p hn hn z
    rw [← Complex.cpow_add _ _ hnc,show 1/2+z+(1/2+z)=1+2*z by ring,
      Complex.natCast_mul_natCast_cpow,← Complex.cpow_add _ _ hnc,
      show -(1/2:ℂ) + -(1/2:ℂ) = -1 by norm_num,Complex.cpow_neg_one] at hc
    simp only [K,primeDiagonalSummand,ite_eq_right hd]
    rw [Complex.cpow_neg]
    calc
      _ = (gammaKernel κ t*(n.divisors.card:ℂ)^2) * (((p:ℂ)^z)^2/(n:ℂ)^(1+2*z)) := by ring
      _ = _ := by rw [hc]; ring
  simp only [ite_eq_right hd,mellinWeight]
  simp_rw [hor]
  rw [integral_const_mul]
  ring

theorem diagonal_mellin (p : ℕ) [Fact p.Prime] :
    HasSum (diagonalTerm p)
      (((p-3:ℕ):ℂ) / ((p-2:ℕ):ℂ) * diagonalIntegral p 0 +
       ((p-1:ℕ):ℂ) / ((p-2:ℕ):ℂ) * diagonalIntegral p 1) := by
  apply (((diagonal_weight_series (p := p) 0).mul_left _).add ((diagonal_weight_series (p := p) 1).mul_left _)).congr_fun
  intro n
  by_cases hd : p ∣ n
  · simp [diagonalTerm,hd]
  · simp [diagonalTerm,hd]; ring

end YoungWu
end

-- DiagonalTaylor
section
open Complex Filter Set DirichletCharacter
open scoped Topology
namespace YoungWu

noncomputable def poleFactor (p : ℕ) : ℂ := (1-(p:ℂ)⁻¹)^3/(1+(p:ℂ)⁻¹)

open scoped Classical in
noncomputable def regularDiagonal (p : ℕ) [NeZero p] : ℂ → ℂ :=
  Function.update (fun s => (s-1)^4 * primeDiagonalSeries p s) 1
    ((6/(Real.pi:ℂ)^2) * poleFactor p)

set_option maxHeartbeats 600000 in
private theorem regularDiagonal_analytic (p : ℕ) [Fact p.Prime] :
    AnalyticAt ℂ (regularDiagonal p) 1 := by
  apply Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt
  · have hU' : ∀ᶠ s : ℂ in 𝓝 1, 1/2 < s.re :=
      (isOpen_lt (f := fun _ : ℂ => (1/2:ℝ)) continuous_const continuous_re).mem_nhds
        (x := 1) (by change (1/2:ℝ)<(1:ℂ).re; norm_num)
    have hU := hU'.filter_mono (nhdsWithin_le_nhds (s := ({1}ᶜ : Set ℂ)))
    filter_upwards [hU,eventually_mem_nhdsWithin] with s hs hne
    change s ≠ 1 at hne
    have he : regularDiagonal p =ᶠ[𝓝 s] (fun v => (v-1)^4 * primeDiagonalSeries p v) := by
      filter_upwards [isOpen_compl_singleton.mem_nhds hne] with v hv
      exact Function.update_of_ne hv _ _
    apply DifferentiableAt.congr_of_eventuallyEq _ he
    have hs' : 1 < (2*s).re := by simp; linarith
    have hn : 2*s ≠ 1 := fun e => by simp [e] at hs'
    have h₁ := differentiableAt_LFunction (1 : DirichletCharacter ℂ p) s (.inl hne)
    have h₂ : DifferentiableAt ℂ (fun z : ℂ => LFunctionTrivChar p (2*z)) s :=
      (differentiableAt_LFunction (1 : DirichletCharacter ℂ p) (2*s) (.inl hn)).comp s (by fun_prop)
    unfold primeDiagonalSeries
    exact ((differentiableAt_id.sub_const (1:ℂ)).pow 4).mul ((h₁.pow 4).div h₂
      (LFunction_ne_zero_of_one_le_re (χ := (1 : DirichletCharacter ℂ p)) (.inr hn) hs'.le))
  · apply continuousAt_update_same.mpr
    simpa [poleFactor,mul_div_assoc] using diagonal_leading_pole p

noncomputable def diagonalNumerator (p κ : ℕ) [NeZero p] (z : ℂ) : ℂ :=
  Complex.exp (z^2)*(Gammaℝ (1/2+z+κ)/Gammaℝ (1/2+(κ:ℂ)))^4 *
    regularDiagonal p (1+2*z)/16

private lemma gamma_nonzero_parity (κ : ℕ) : Gammaℝ (1/2+(κ:ℂ)) ≠ 0 :=
  Gammaℝ_ne_zero_of_re_pos (by simp; positivity)

theorem diagonalNumerator_analytic (p κ : ℕ) [Fact p.Prime] :
    AnalyticAt ℂ (diagonalNumerator p κ) 0 := by
  have hG : AnalyticAt ℂ Gammaℝ (1/2+(κ:ℂ)) := by
    simpa only [Pi.inv_def,inv_inv] using (differentiable_Gammaℝ_inv.analyticAt (1/2+(κ:ℂ))).inv
      (inv_ne_zero (gamma_nonzero_parity κ))
  let u (z : ℂ) := 1/2+z+κ
  let v (z : ℂ) := 1+2*z
  have hu : AnalyticAt ℂ u 0 := by dsimp [u]; fun_prop
  have hv : AnalyticAt ℂ v 0 := by dsimp [v]; fun_prop
  have hGu : AnalyticAt ℂ Gammaℝ (u 0) := by simpa only [u,add_zero] using hG
  have hRv : AnalyticAt ℂ (regularDiagonal p) (v 0) := by simpa only [v,mul_zero,add_zero] using regularDiagonal_analytic p
  have hE : AnalyticAt ℂ (fun z : ℂ => Complex.exp (z^2)) 0 := by fun_prop
  have hG4 := ((hGu.comp hu).div (analyticAt_const (v := Gammaℝ (1/2+(κ:ℂ))))
    (gamma_nonzero_parity κ)).pow 4
  exact (((hE.mul hG4).mul (hRv.comp hv)).div (analyticAt_const (v := (16:ℂ))) (by norm_num))

theorem numerator_on_line (p κ : ℕ) [Fact p.Prime] (t : ℝ) :
    (gammaKernel κ t * ((p:ℂ)^line t)^2) * primeDiagonalSeries p (1+2*line t) =
      Complex.exp ((2*(Real.log p:ℂ))*line t) * diagonalNumerator p κ (line t) / (line t)^5 := by
  have hz := line_ne_zero t
  have hs : 1+2*line t ≠ 1 := by
    intro e
    have e' : 2*line t=0 := by linear_combination e
    simp [hz] at e'
  have hp : (p:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  have hexp : ((p:ℂ)^line t)^2 = Complex.exp ((2*(Real.log p:ℂ))*line t) := by
    rw [Complex.cpow_def_of_ne_zero hp,pow_two,← Complex.exp_add,← Complex.ofReal_natCast p,
        ← Complex.ofReal_log (Nat.cast_nonneg p)]
    congr 1
    ring
  simp only [diagonalNumerator,regularDiagonal,Function.update_of_ne hs,gammaKernel,hexp,
    argLine]
  field_simp [hz]
  ring

noncomputable def diagonalTaylor (p κ : ℕ) [NeZero p] (X : ℂ) : ℂ :=
  iteratedDeriv 4 ((fun z => Complex.exp ((2*X)*z)) * diagonalNumerator p κ) 0 / 24

end YoungWu
end

-- DiagonalStrip
section
open Complex DirichletCharacter ArithmeticFunction Conjectures.Goldbach.GmDirichletZeroCountAux

namespace YoungWu

theorem inverse_character_bound {σ : ℝ} (hσ : 1 < σ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
      σ ≤ s.re → ‖(χ.LFunction s)⁻¹‖ ≤ B := by
  let M (n : ℕ) := ‖LSeries.term (fun _ => (1:ℂ)) (σ:ℂ) n‖
  have hM : Summable M := (LSeriesSummable_of_bounded_of_one_lt_re (f := fun _ => (1:ℂ))
    (m := 1) (fun _ _ => by simp) (s := (σ:ℂ)) hσ).norm
  refine ⟨∑' n, M n,tsum_nonneg (fun _ => norm_nonneg _),fun N _ χ s hs => ?_⟩
  let F (n : ℕ) : ℂ := χ (n : ZMod N) * ((ArithmeticFunction.moebius n : ℤ):ℂ)
  have hF (n : ℕ) : ‖F n‖ ≤ 1 := by
    have hmu : ‖((ArithmeticFunction.moebius n:ℤ):ℂ)‖ ≤ 1 := by
      rw [Complex.norm_intCast]
      exact_mod_cast ArithmeticFunction.abs_moebius_le_one
    exact (norm_mul ..).trans_le ((mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)).trans hmu)
  have hf : LSeriesSummable F s := LSeriesSummable_of_bounded_of_one_lt_re
    (m := 1) (fun n _ => hF n) (hσ.trans_le hs)
  have he : χ.LFunction s * LSeries F s = 1 := by
    rw [χ.LFunction_eq_LSeries (hσ.trans_le hs)]
    exact DirichletCharacter.LSeries.mul_mu_eq_one χ (hσ.trans_le hs)
  rw [inv_eq_of_mul_eq_one_right he]
  apply (norm_tsum_le_tsum_norm hf.norm).trans
  apply hf.norm.tsum_le_tsum _ hM
  intro n
  exact (LSeries.norm_term_le s (g := fun _ => (1:ℂ)) (by simpa using hF n)).trans
    (LSeries.norm_term_le_of_re_le_re _ (s := (σ:ℂ)) hs n)

theorem zeta_away_from_pole {s : ℂ} (hlo : 3/4 ≤ s.re) (hhi : s.re ≤ 3)
    (haway : 1/4 ≤ ‖s-1‖) : ‖riemannZeta s‖ ≤ 18*(1+|s.im|) := by
  have hs : 0 < s.re := by linarith
  have hn : s ≠ 1 := by intro h; simp [h] at haway; linarith
  have hden : 0 < ‖s-1‖ := by linarith
  have h := TernaryGoldbach.Explicit.norm_zetaF_le hs
  rw [TernaryGoldbach.Explicit.zetaF_of_ne hn,norm_mul] at h
  have hz : ‖riemannZeta s‖ ≤ ‖s‖/‖s-1‖ + ‖s‖/s.re := by
    calc
      _ ≤ (‖s‖+‖s‖*‖s-1‖/s.re)/‖s-1‖ := (le_div_iff₀ hden).mpr (by rwa [mul_comm])
      _ = _ := by field_simp
  have h1 : ‖s‖/‖s-1‖ ≤ 4*‖s‖ := (div_le_iff₀ hden).mpr (by nlinarith [mul_nonneg (norm_nonneg s) (sub_nonneg.mpr haway)])
  have h2 : ‖s‖/s.re ≤ 2*‖s‖ := (div_le_iff₀ hs).mpr (by nlinarith [mul_nonneg (norm_nonneg s) (sub_nonneg.mpr hlo),norm_nonneg s])
  have hN := Complex.norm_le_abs_re_add_abs_im s
  rw [abs_of_pos hs] at hN
  linarith [abs_nonneg s.im]

theorem diagonal_series_strip_bound :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (p : ℕ) [Fact p.Prime] (s : ℂ),
      3/4 ≤ s.re → s.re ≤ 3 → 1/4 ≤ ‖s-1‖ →
      ‖primeDiagonalSeries p s‖ ≤ B*(1+|s.im|)^4 := by
  obtain ⟨C,hC,hInv⟩ := inverse_character_bound (σ := 3/2) (by norm_num)
  refine ⟨36^4*C,by positivity,fun p _ s hlo hhi haway => ?_⟩
  have hp : p.Prime := Fact.out
  have hn : s ≠ 1 := by intro h; simp [h] at haway; linarith
  have hpow : ‖(p:ℂ)^(-s)‖ ≤ 1 := by
    rw [norm_natCast_cpow_of_pos hp.pos,neg_re]
    exact Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hp.one_le) (by linarith)
  have hl : ‖LFunctionTrivChar p s‖ ≤ 36*(1+|s.im|) := by
    rw [LFunctionTrivChar_eq_mul_riemannZeta hn,hp.primeFactors,Finset.prod_singleton,norm_mul]
    calc
      _ ≤ (1+1)*(18*(1+|s.im|)) := by
        gcongr
        · exact (norm_sub_le ..).trans (by simpa using add_le_add_left hpow 1)
        · exact zeta_away_from_pole hlo hhi haway
      _ = _ := by ring
  rw [primeDiagonalSeries,div_eq_mul_inv,norm_mul,norm_pow]
  calc
    _ ≤ (36*(1+|s.im|))^4*C := mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hl 4)
      (hInv p 1 (2*s) (by simp; linarith)) (norm_nonneg _) (by positivity)
    _ = _ := by ring

end YoungWu
end

-- DiagonalContour
section
open Complex DirichletCharacter Filter Set
open scoped Topology
namespace YoungWu

noncomputable def contourNumerator (p κ : ℕ) [NeZero p] (z : ℂ) : ℂ :=
  Complex.exp ((2*(Real.log p:ℂ))*z)*diagonalNumerator p κ z

noncomputable def diagonalContour (p κ : ℕ) [NeZero p] (z : ℂ) : ℂ :=
  contourNumerator p κ z/z^5

private lemma analytic_triv (p : ℕ) [NeZero p] {s : ℂ} (hs : s ≠ 1) :
    AnalyticAt ℂ (LFunctionTrivChar p) s :=
  DifferentiableOn.analyticAt (s := ({1}ᶜ : Set ℂ))
    (fun w hw => (differentiableAt_LFunction (1 : DirichletCharacter ℂ p) w (.inl hw)).differentiableWithinAt)
    (isOpen_compl_singleton.mem_nhds hs)

theorem contourNumerator_analytic (p κ : ℕ) [Fact p.Prime] {z : ℂ} (hlo : -(1/8) ≤ z.re) :
    AnalyticAt ℂ (contourNumerator p κ) z := by
  have hE : AnalyticAt ℂ (fun w : ℂ => Complex.exp ((2*(Real.log p:ℂ))*w)) z := by fun_prop
  apply hE.mul
  rcases eq_or_ne z 0 with rfl | hn
  · exact diagonalNumerator_analytic p κ
  let u (w : ℂ) := 1/2+w+κ
  let v (w : ℂ) := 1+2*w
  have huv : 0 < (u z).re := by simp [u]; have : (0:ℝ)≤κ := Nat.cast_nonneg κ; linarith
  have hvn : v z ≠ 1 := by
    intro e
    have e' : 2*z=0 := by dsimp [v] at e; linear_combination e
    simp [hn] at e'
  have hden : 1 < (2*(v z)).re := by simp [v]; linarith
  have hdne : 2*v z ≠ 1 := fun e => by simp [e] at hden
  have hu : AnalyticAt ℂ u z := by dsimp [u]; fun_prop
  have hv : AnalyticAt ℂ v z := by dsimp [v]; fun_prop
  have hG : AnalyticAt ℂ Gammaℝ (u z) := by
    simpa only [Pi.inv_def,inv_inv] using (differentiable_Gammaℝ_inv.analyticAt (u z)).inv
      (inv_ne_zero (Gammaℝ_ne_zero_of_re_pos huv))
  have hdg : Gammaℝ (1/2+(κ:ℂ)) ≠ 0 := Gammaℝ_ne_zero_of_re_pos (by simp; positivity)
  have hR : AnalyticAt ℂ (regularDiagonal p) (v z) := by
    have he : (fun w : ℂ => (w-1)^4*primeDiagonalSeries p w) =ᶠ[𝓝 (v z)] regularDiagonal p := by
      filter_upwards [isOpen_compl_singleton.mem_nhds hvn] with w hw
      simp only [regularDiagonal,Function.update_of_ne (show w ≠ 1 from hw)]
    apply AnalyticAt.congr _ he
    have h2 : AnalyticAt ℂ (fun w : ℂ => 2*w) (v z) := by fun_prop
    have hD := ((analytic_triv p hvn).pow 4).div ((analytic_triv p hdne).comp h2)
      (LFunction_ne_zero_of_one_le_re (χ := (1 : DirichletCharacter ℂ p)) (.inr hdne) hden.le)
    exact (show AnalyticAt ℂ (fun w : ℂ => (w-1)^4) (v z) by fun_prop).mul hD
  have hG4 := ((hG.comp hu).div (analyticAt_const (v := Gammaℝ (1/2+(κ:ℂ)))) hdg).pow 4
  have hGau : AnalyticAt ℂ (fun w : ℂ => Complex.exp (w^2)) z := by fun_prop
  exact (((hGau.mul hG4).mul (hR.comp hv)).div (analyticAt_const (v := (16:ℂ))) (by norm_num))

theorem diagonalContour_off_zero (p κ : ℕ) [NeZero p] {z : ℂ} (hz : z ≠ 0) :
    diagonalContour p κ z = Complex.exp ((2*(Real.log p:ℂ))*z) *
      (Complex.exp (z^2)*(Gammaℝ (1/2+z+κ)/Gammaℝ (1/2+(κ:ℂ)))^4 / z) *
      primeDiagonalSeries p (1+2*z) := by
  have hn : 1+2*z ≠ 1 := by
    intro he
    have e : 2*z=0 := by linear_combination he
    simp [hz] at e
  simp only [diagonalContour,contourNumerator,diagonalNumerator,regularDiagonal,
    Function.update_of_ne hn]
  field_simp [hz]
  ring

end YoungWu
end

-- DiagonalDecay
section
open Complex MeasureTheory Filter
namespace YoungWu

noncomputable def vertical (x t : ℝ) : ℂ := (x:ℂ)+(t:ℂ)*I

@[simp] lemma vertical_re (x t : ℝ) : (vertical x t).re = x := by simp [vertical]
@[simp] lemma vertical_im (x t : ℝ) : (vertical x t).im = t := by simp [vertical]

lemma gaussian_quartic (t : ℝ) :
    Real.exp (-t^2) * (1+|2*t|)^4 ≤ 729 * Real.exp (-(1/2)*t^2) := by
  have ht : (1+|2*t|)^4 ≤ 81*(1+t^4) := by
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    by_cases h : |t| ≤ 1
    · have hh : (1+2*|t|)^4 ≤ 3^4 := by gcongr; linarith
      nlinarith [sq_nonneg (t^2)]
    · have hh : (1+2*|t|)^4 ≤ (3*|t|)^4 := by gcongr; linarith
      rw [mul_pow,show |t|^4=t^4 by rw [show 4=2*2 by decide,pow_mul,sq_abs,← pow_mul]] at hh
      linarith
  have h1 : 1 ≤ Real.exp (t^2/2) := Real.one_le_exp (by positivity)
  have h4 := Real.pow_div_factorial_le_exp (t^2/2) (show 0 ≤ t^2/2 by positivity) 2
  norm_num [Nat.factorial] at h4
  have hb : (1+|2*t|)^4 ≤ 729*Real.exp (t^2/2) := by nlinarith
  calc
    _ ≤ Real.exp (-t^2)*(729*Real.exp (t^2/2)) := by gcongr
    _ = _ := by rw [mul_left_comm,← Real.exp_add]; congr 2; ring

theorem diagonal_contour_bound (κ : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (p : ℕ) [Fact p.Prime] (x t : ℝ),
      -(1/8) ≤ x → x ≤ 1 → 1/8 ≤ ‖vertical x t‖ →
      ‖diagonalContour p κ (vertical x t)‖ ≤
        C*(p:ℝ)^(2*x)*Real.exp (-(1/2)*t^2) := by
  obtain ⟨B,hB,hD⟩ := diagonal_series_strip_bound
  obtain ⟨G,hG,hΓ⟩ := gammaR_strip_bound (a := 3/8+(κ:ℝ)) (b := 3/2+(κ:ℝ))
    (by positivity) (by linarith)
  let H := (G/‖Gammaℝ (1/2+(κ:ℂ))‖)^4
  have hH : 0 ≤ H := by dsimp [H]; positivity
  refine ⟨Real.exp 1*H*8*B*729,by positivity,fun p _ x t hx₁ hx₂ hz => ?_⟩
  let z := vertical x t
  have hzn : z ≠ 0 := fun e => by change 1/8 ≤ ‖z‖ at hz; simp [e] at hz; linarith
  have hznorm : 0 < ‖z‖ := norm_pos_iff.mpr hzn
  have h₁ : ‖Complex.exp ((2*(Real.log p:ℂ))*z)‖ = (p:ℝ)^(2*x) := by
    rw [Complex.norm_exp,Real.rpow_def_of_pos (by exact_mod_cast (Fact.out : p.Prime).pos)]
    congr 1
    simp only [z,mul_re,mul_im,show (2:ℂ).re=2 by norm_num,show (2:ℂ).im=0 by norm_num,ofReal_re,ofReal_im,vertical_re,vertical_im]; ring
  have h₂ : ‖Complex.exp (z^2)‖ ≤ Real.exp 1 * Real.exp (-t^2) := by
    rw [Complex.norm_exp,← Real.exp_add,show (z^2).re=x^2-t^2 by simp [z,pow_two]]
    apply Real.exp_le_exp.mpr
    nlinarith [mul_nonneg (by linarith : 0 ≤ 1+x) (by linarith : 0 ≤ 1-x)]
  have h₃ : (‖Gammaℝ (1/2+z+κ)‖/‖Gammaℝ (1/2+(κ:ℂ))‖)^4 ≤ H := by
    dsimp [H]; gcongr
    exact hΓ _ (by simp [z]; linarith) (by simp [z]; linarith)
  have h₄ : ‖primeDiagonalSeries p (1+2*z)‖ ≤ B*(1+|2*t|)^4 := by
    convert hD p (1+2*z) (by simp [z]; linarith) (by simp [z]; linarith) ?_ using 1
    · simp [z]
    · rw [add_sub_cancel_left,norm_mul]; norm_num; change 1/4 ≤ 2*‖vertical x t‖; linarith
  change ‖diagonalContour p κ z‖ ≤ _
  rw [diagonalContour_off_zero p κ hzn]
  simp only [norm_mul,norm_pow,norm_div,h₁]
  calc
    _ ≤ (p:ℝ)^(2*x) * ((Real.exp 1*Real.exp (-t^2))*H*8) * (B*(1+|2*t|)^4) := by
      gcongr
      calc
        _ ≤ (Real.exp 1*Real.exp (-t^2)*H)/‖z‖ := by gcongr
        _ ≤ _ := (div_le_iff₀ hznorm).mpr (by
          have h8 : 1 ≤ 8*‖z‖ := by change 1/8 ≤ ‖z‖ at hz; linarith
          nlinarith only [mul_le_mul_of_nonneg_left h8 (show 0 ≤ Real.exp 1*Real.exp (-t^2)*H by positivity)])
    _ = (Real.exp 1*H*8*B*(p:ℝ)^(2*x)) * (Real.exp (-t^2)*(1+|2*t|)^4) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left (gaussian_quartic t) (by positivity)).trans_eq (by ring)

end YoungWu
end

-- RectangleDerivatives
section
open Complex MeasureTheory Set GoldbachShortInterval
open scoped Interval
namespace YoungWu

private lemma edge_by_parts (n : ℕ) (A : ℂ → ℂ) (γ : ℝ → ℂ) (v : ℂ) (a b : ℝ)
    (hγ : ∀ x, HasDerivAt γ v x) (ha : ∀ x ∈ uIcc a b, AnalyticAt ℂ A (γ x))
    (hz : ∀ x ∈ uIcc a b, γ x ≠ 0) :
    v*((∫ x in a..b, deriv A (γ x)/(γ x)^(n+1)) -
      ((n+1:ℕ):ℂ)*(∫ x in a..b, A (γ x)/(γ x)^(n+2))) =
      A (γ b)/(γ b)^(n+1) - A (γ a)/(γ a)^(n+1) := by
  let f (x : ℝ) := deriv A (γ x)/(γ x)^(n+1)
  let g (x : ℝ) := A (γ x)/(γ x)^(n+2)
  have hf : ContinuousOn f (uIcc a b) := fun x hx =>
    (((ha x hx).deriv.continuousAt.comp (hγ x).continuousAt).div
      ((hγ x).continuousAt.pow _) (pow_ne_zero _ (hz x hx))).continuousWithinAt
  have hg : ContinuousOn g (uIcc a b) := fun x hx =>
    (((ha x hx).continuousAt.comp (hγ x).continuousAt).div
      ((hγ x).continuousAt.pow _) (pow_ne_zero _ (hz x hx))).continuousWithinAt
  change v*((∫ x in a..b, f x) - _*(∫ x in a..b, g x)) = _
  rw [← intervalIntegral.integral_const_mul,← intervalIntegral.integral_sub hf.intervalIntegrable
    (hg.const_mul _).intervalIntegrable,← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
  · intro x hx
    have hQ := (ha x hx).differentiableAt.hasDerivAt.div
      ((hasDerivAt_id (γ x)).pow (n+1)) (pow_ne_zero _ (hz x hx))
    apply (hQ.scomp x (hγ x)).congr_deriv
    simp only [smul_eq_mul,Pi.pow_apply,id_eq,Nat.add_sub_cancel,mul_one,f,g]
    field_simp [hz x hx]
    ring
  · exact ((hf.sub (hg.const_mul _)).const_mul _).intervalIntegrable

private theorem rectangle_by_parts {a b u v : ℝ} (ha : a<0) (hb : 0<b) (hu : u<0) (hv : 0<v)
    (n : ℕ) (A : ℂ → ℂ) (hA : ∀ z : ℂ, a ≤ z.re → z.re ≤ b → AnalyticAt ℂ A z) :
    rectangleBoundary a b u v (fun z => deriv A z/z^(n+1)) =
      ((n+1:ℕ):ℂ)*rectangleBoundary a b u v (fun z => A z/z^(n+2)) := by
  let H (y x : ℝ) := (x:ℂ)+(y:ℂ)*I
  let V (x y : ℝ) := (x:ℂ)+(y:ℂ)*I
  have hH (y : ℝ) (hy : y ≠ 0) := edge_by_parts n A (H y) 1 a b
    (fun x => by simpa [H] using ((hasDerivAt_id x).ofReal_comp.add_const ((y:ℂ)*I)))
    (fun x hx => hA _ (by simpa [H] using (uIcc_of_le (ha.le.trans hb.le) ▸ hx).1)
      (by simpa [H] using (uIcc_of_le (ha.le.trans hb.le) ▸ hx).2))
    (fun x _ he => hy (by simpa [H] using congrArg Complex.im he))
  have hV (x : ℝ) (hx : x ≠ 0) (hx₁ : a≤x) (hx₂ : x≤b) := edge_by_parts n A (V x) I u v
    (fun y => by simpa [V] using (((hasDerivAt_id y).ofReal_comp.mul_const I).const_add (x:ℂ)))
    (fun _ _ => hA _ (by simpa [V] using hx₁) (by simpa [V] using hx₂))
    (fun _ _ he => hx (by simpa [V] using congrArg Complex.re he))
  have hu' := hH u hu.ne
  have hv' := hH v hv.ne'
  have ha' := hV a ha.ne le_rfl (ha.le.trans hb.le)
  have hb' := hV b hb.ne' (ha.le.trans hb.le) le_rfl
  dsimp only [H,V] at hu' hv' ha' hb'
  unfold rectangleBoundary
  linear_combination hu' - hv' + hb' - ha'

theorem rectangle_cauchy_derivative {a b u v : ℝ} (ha : a<0) (hb : 0<b) (hu : u<0) (hv : 0<v)
    (n : ℕ) (A : ℂ → ℂ) (hA : ∀ z : ℂ, a ≤ z.re → z.re ≤ b → AnalyticAt ℂ A z) :
    rectangleBoundary a b u v (fun z => A z/z^(n+1)) =
      (2*(Real.pi:ℂ)*I/(n.factorial:ℂ))*iteratedDeriv n A 0 := by
  induction n generalizing A with
  | zero =>
    have h := rectangle_residues_of_regular_part a b u v (ha.le.trans hb.le) (hu.le.trans hv.le)
      (fun z => A z/z) (dslope A 0) {0} (fun _ => A 0)
      (by intro ρ hρ; simp only [Finset.mem_singleton] at hρ; subst ρ; simpa using And.intro ha ⟨hb,hu,hv⟩)
      (fun z hz => ((hA z hz.1.1 hz.1.2).dslope 0).differentiableAt.differentiableWithinAt)
      (by intro z _ hz; have hn : z ≠ 0 := by simpa using hz
          simp only [Finset.sum_singleton,sub_zero,dslope_of_ne _ hn,slope_def_field]
          field_simp; ring)
    simpa using h
  | succ n ih =>
    have h := rectangle_by_parts ha hb hu hv n A hA
    rw [ih (deriv A) (fun z h₁ h₂ => (hA z h₁ h₂).deriv)] at h
    rw [iteratedDeriv_succ',Nat.factorial_succ,Nat.cast_mul]
    have hn : ((n+1:ℕ):ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
    apply mul_left_cancel₀ (a := ((n+1:ℕ):ℂ)) hn
    rw [← h]
    field_simp

end YoungWu
end

-- MellinShift
section
open Complex MeasureTheory Filter Set
open scoped Topology Interval
namespace YoungWu

private theorem limit_rectangle {a b : ℝ} (hab : a ≤ b) (J : ℂ → ℂ) (R : ℂ)
    (hrect : ∀ T : ℝ, 0 < T → GoldbachShortInterval.rectangleBoundary a b (-T) T J = I*R)
    (hleft : Integrable (fun t => J (vertical a t))) (hright : Integrable (fun t => J (vertical b t)))
    (η : ℝ) (hη : 0 < η) (B : ℝ) (hB : ∀ x t : ℝ, a ≤ x → x ≤ b → 1 ≤ |t| → ‖J (vertical x t)‖ ≤ B*Real.exp (-η*t^2)) :
    (∫ t : ℝ, J (vertical b t)) = R + ∫ t : ℝ, J (vertical a t) := by
  let V (x T : ℝ) := ∫ t in -T..T, J (vertical x t)
  let H (t : ℝ) := ∫ x in a..b, J (vertical x t)
  have rect {T : ℝ} (hT : 0<T) : H (-T) - H T + I*V b T - I*V a T = I*R := hrect T hT
  let K := (b-a)*B
  have hH {t : ℝ} (ht : 1≤|t|) : ‖H t‖ ≤ K*Real.exp (-η*t^2) := by
    apply le_trans (intervalIntegral.norm_integral_le_of_norm_le_const (C := B*Real.exp (-η*t^2)) ?_) ?_
    · intro x hx
      rw [uIoc_of_le hab] at hx
      exact hB x t hx.1.le hx.2 ht
    · dsimp only [K]; rw [abs_of_nonneg (sub_nonneg.mpr hab)]; exact le_of_eq (by ring)
  have hdec : Tendsto (fun t : ℝ => K*Real.exp (-η*t^2)) atTop (𝓝 0) := by
    have he := Real.tendsto_exp_neg_atTop_nhds_zero.comp
      ((tendsto_pow_atTop (by decide : 2 ≠ 0)).const_mul_atTop hη)
    simpa [Function.comp_def] using he.const_mul K
  have hpos : Tendsto H atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ hdec
    filter_upwards [eventually_ge_atTop (1:ℝ)] with t ht
    exact hH (ht.trans (le_abs_self _))
  have hneg : Tendsto (fun t => H (-t)) atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ hdec
    filter_upwards [eventually_ge_atTop (1:ℝ)] with t ht
    simpa only [neg_sq] using hH (t := -t) (by rw [abs_neg]; exact ht.trans (le_abs_self _))
  have hv₁ : Tendsto (V b) atTop (𝓝 (∫ t : ℝ, J (vertical b t))) :=
    intervalIntegral_tendsto_integral hright tendsto_neg_atTop_atBot tendsto_id
  have hv₂ : Tendsto (V a) atTop (𝓝 (∫ t : ℝ, J (vertical a t))) :=
    intervalIntegral_tendsto_integral hleft tendsto_neg_atTop_atBot tendsto_id
  have lim := (((hneg.sub hpos).add (hv₁.const_mul I)).sub (hv₂.const_mul I))
  have eqn := tendsto_nhds_unique lim (tendsto_const_nhds.congr'
    ((eventually_gt_atTop (0:ℝ)).mono fun _ ht => (rect ht).symm))
  simp only [sub_self,zero_add] at eqn
  apply mul_left_cancel₀ (a := I) I_ne_zero
  change I*(∫ t : ℝ, J (vertical b t)) = I*(_ + ∫ t : ℝ, J (vertical a t))
  linear_combination eqn

theorem mellin_strip_shift_decay {a b : ℝ} (ha : a < 0) (hb : 0 < b) (n : ℕ) (A : ℂ → ℂ)
    (hA : ∀ z : ℂ, a ≤ z.re → z.re ≤ b → AnalyticAt ℂ A z)
    (hleft : Integrable (fun t => A (vertical a t)/(vertical a t)^(n+1)))
    (hright : Integrable (fun t => A (vertical b t)/(vertical b t)^(n+1)))
    (η : ℝ) (hη : 0 < η) (B : ℝ) (hB : ∀ x t : ℝ, a ≤ x → x ≤ b → 1 ≤ |t| →
      ‖A (vertical x t)/(vertical x t)^(n+1)‖ ≤ B*Real.exp (-η*t^2)) :
    (∫ t : ℝ, A (vertical b t)/(vertical b t)^(n+1)) =
      (2*(Real.pi:ℂ)/(n.factorial:ℂ))*iteratedDeriv n A 0 +
      ∫ t : ℝ, A (vertical a t)/(vertical a t)^(n+1) := by
  apply limit_rectangle (ha.le.trans hb.le) (fun z => A z/z^(n+1)) _ _ hleft hright η hη B hB
  intro T hT
  rw [rectangle_cauchy_derivative ha hb (by linarith) hT n A hA]
  ring

theorem mellin_strip_shift {a b : ℝ} (ha : a < 0) (hb : 0 < b) (n : ℕ) (A : ℂ → ℂ)
    (hA : ∀ z : ℂ, a ≤ z.re → z.re ≤ b → AnalyticAt ℂ A z)
    (hleft : Integrable (fun t => A (vertical a t)/(vertical a t)^(n+1)))
    (hright : Integrable (fun t => A (vertical b t)/(vertical b t)^(n+1)))
    (B : ℝ) (hB : ∀ x t : ℝ, a ≤ x → x ≤ b → 1 ≤ |t| →
      ‖A (vertical x t)/(vertical x t)^(n+1)‖ ≤ B*Real.exp (-(1/2)*t^2)) :
    (∫ t : ℝ, A (vertical b t)/(vertical b t)^(n+1)) =
      (2*(Real.pi:ℂ)/(n.factorial:ℂ))*iteratedDeriv n A 0 +
      ∫ t : ℝ, A (vertical a t)/(vertical a t)^(n+1) :=
  mellin_strip_shift_decay ha hb n A hA hleft hright (1/2) (by norm_num) B hB

theorem mellin_regular_shift {a b : ℝ} (hab : a ≤ b) (J : ℂ → ℂ)
    (hJ : ∀ z : ℂ, a ≤ z.re → z.re ≤ b → AnalyticAt ℂ J z)
    (hleft : Integrable (fun t => J (vertical a t))) (hright : Integrable (fun t => J (vertical b t)))
    (B : ℝ) (hB : ∀ x t : ℝ, a ≤ x → x ≤ b → 1 ≤ |t| → ‖J (vertical x t)‖ ≤ B*Real.exp (-(1/2)*t^2)) :
    (∫ t : ℝ, J (vertical b t)) = ∫ t : ℝ, J (vertical a t) := by
  have h := limit_rectangle hab J 0 (fun T hT => by
    have he := GoldbachShortInterval.rectangle_residues_of_regular_part a b (-T) T hab (by linarith)
      J J ∅ (fun _ => 0) (by simp) (fun z hz => (hJ z hz.1.1 hz.1.2).differentiableAt.differentiableWithinAt)
      (by simp)
    simpa using he) hleft hright (1/2) (by norm_num) B hB
  simpa using h

end YoungWu
end

-- EulerFactor
section
namespace YoungWu

theorem log_power_bound {x : ℝ} (hx : 1 ≤ x) (k : ℕ) (hk : k ≤ 4) :
    |Real.log x ^ k| ≤ 4096 * x ^ (1/2 : ℝ) := by
  have hx₀ : 0 ≤ x := by linarith
  have hy : 1 ≤ x ^ (1/8 : ℝ) := Real.one_le_rpow hx (by norm_num)
  have hl := Real.log_le_rpow_div hx₀ (by norm_num : 0 < (1/8 : ℝ))
  calc
    _ = Real.log x ^ k := abs_of_nonneg (pow_nonneg (Real.log_nonneg hx) _)
    _ ≤ (8 * x ^ (1/8 : ℝ)) ^ k := pow_le_pow_left₀ (Real.log_nonneg hx) (by linarith) _
    _ ≤ (8 * x ^ (1/8 : ℝ)) ^ 4 := pow_le_pow_right₀ (by linarith) hk
    _ = _ := by rw [mul_pow, ← Real.rpow_mul_natCast hx₀]; norm_num

end YoungWu
end

-- MoebiusDensity
section
open Complex Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius

namespace YoungWu

theorem hurwitz_moebius_density :
    HasSum (fun n : ℕ => (ArithmeticFunction.moebius n:ℝ)/(n:ℝ)^2) (6/Real.pi^2) := by
  have hp : 1<(2:ℂ).re := by norm_num
  have μsum := (ArithmeticFunction.LSeriesSummable_moebius_iff.mpr hp).LSeriesHasSum
  have eq := LSeries_zeta_mul_Lseries_moebius hp
  rw [LSeries_zeta_eq_riemannZeta hp,riemannZeta_two] at eq
  have val : LSeries (fun n : ℕ => (ArithmeticFunction.moebius n:ℂ)) 2=((6/Real.pi^2:ℝ):ℂ) := by
    push_cast
    apply (eq_div_iff (pow_ne_zero 2 (by exact_mod_cast Real.pi_ne_zero : (Real.pi:ℂ)≠0))).mpr
    linear_combination 6*eq
  rw [val] at μsum
  have h := RCLike.hasSum_re ℂ μsum
  convert h using 1
  · ext n
    by_cases hn : n=0
    · simp [hn]
    · simp [LSeries.term_of_ne_zero hn]
      norm_cast

end YoungWu
end
