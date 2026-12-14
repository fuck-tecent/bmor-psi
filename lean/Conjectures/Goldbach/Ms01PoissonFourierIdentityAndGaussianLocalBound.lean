import Mathlib

noncomputable section
namespace MS319

private def tpChar (k : ℤ) (t : ℝ) : ℂ :=
  Complex.exp ((k:ℂ) * (2 * (Real.pi:ℂ) * Complex.I) * (t:ℂ))

private def tpCoeff (v : ℝ) (n : ℕ) : ℂ :=
  Complex.exp (-(v:ℂ)) * ((v:ℂ)^n / n.factorial)

private theorem tpOrth (k : ℤ) :
    (∫ t : ℝ in -(1/2:ℝ)..(1/2:ℝ), tpChar k t) = if k = 0 then 1 else 0 := by
  by_cases h : k = 0
  · subst k
    norm_num [tpChar, intervalIntegral.integral_const]
  let c := (k:ℂ) * (2 * (Real.pi:ℂ) * Complex.I)
  have hc : c ≠ 0 :=
    mul_ne_zero (Int.cast_ne_zero.mpr h)
      (mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
        Complex.I_ne_zero)
  have ha : Complex.exp (c * ((1/2:ℝ):ℂ)) = Complex.exp (c * ((-(1/2:ℝ)):ℂ)) := by
    have hh : c * ((1/2:ℝ):ℂ) = c * ((-(1/2:ℝ)):ℂ) + c := by push_cast; ring
    rw [hh, Complex.exp_add, show Complex.exp c = 1 from Complex.exp_int_mul_two_pi_mul_I k,
      mul_one]
  unfold tpChar
  rw [integral_exp_mul_complex hc, ha, Complex.ofReal_neg, sub_self, zero_div]
  simp [h]

private theorem tpSeries (v t : ℝ) (k : ℤ) :
    HasSum (fun n : ℕ => tpCoeff v n * tpChar (n-k) t)
      (Complex.exp ((v:ℂ)*(Complex.exp (2*(Real.pi:ℂ)*Complex.I*(t:ℂ))-1)) *
        Complex.exp (-2*(Real.pi:ℂ)*Complex.I*(k:ℂ)*(t:ℂ))) := by
  let r := 2*(Real.pi:ℂ)*Complex.I*(t:ℂ)
  let s := -2*(Real.pi:ℂ)*Complex.I*(k:ℂ)*(t:ℂ)
  have hh := NormedSpace.expSeries_div_hasSum_exp ((v:ℂ) * Complex.exp r)
  rw [← Complex.exp_eq_exp_ℂ] at hh
  have hh' := (hh.mul_left (Complex.exp (-(v:ℂ)))).mul_right (Complex.exp s)
  rw [← Complex.exp_add, show -(v:ℂ) + (v:ℂ) * Complex.exp r =
      (v:ℂ) * (Complex.exp r - 1) by ring] at hh'
  refine hh'.congr_fun fun n => ?_
  have hb : tpChar ((n:ℤ)-k) t = Complex.exp r ^ n * Complex.exp s := by
    rw [tpChar, ← Complex.exp_nat_mul, ← Complex.exp_add]
    unfold r s
    push_cast
    congr 1
    ring
  rw [hb, tpCoeff, mul_pow]
  ring

theorem poisson (v : ℝ) (k : ℤ) :
    (∫ t : ℝ in -(1/2:ℝ)..(1/2:ℝ),
      Complex.exp ((v:ℂ)*(Complex.exp (2*(Real.pi:ℂ)*Complex.I*(t:ℂ))-1)) *
      Complex.exp (-2*(Real.pi:ℂ)*Complex.I*(k:ℂ)*(t:ℂ))) =
    if 0 ≤ k then (((Real.exp (-v) * v ^ k.toNat / (Nat.factorial k.toNat : ℝ)) : ℝ) : ℂ)
    else 0 := by
  have hs : Summable (fun n => ‖tpCoeff v n‖) := by
    simp only [tpCoeff, norm_mul]
    exact (NormedSpace.norm_expSeries_div_summable (v:ℂ)).mul_left _
  have he : HasSum (fun n : ℕ => ∫ t : ℝ in -(1/2:ℝ)..(1/2:ℝ),
      tpCoeff v n * tpChar (n-k) t)
      (∫ t : ℝ in -(1/2:ℝ)..(1/2:ℝ),
        Complex.exp ((v:ℂ)*(Complex.exp (2*(Real.pi:ℂ)*Complex.I*(t:ℂ))-1)) *
        Complex.exp (-2*(Real.pi:ℂ)*Complex.I*(k:ℂ)*(t:ℂ))) := by
    refine intervalIntegral.hasSum_integral_of_dominated_convergence
      (F := fun n t => tpCoeff v n * tpChar (n-k) t) (fun n _ => ‖tpCoeff v n‖)
      ?_ ?_ (Filter.Eventually.of_forall fun _ _ => hs) intervalIntegrable_const
      (Filter.Eventually.of_forall fun t _ => tpSeries v t k)
    · intro n
      exact Continuous.aestronglyMeasurable (by unfold tpChar; fun_prop)
    · intro n
      refine Filter.Eventually.of_forall fun t _ => ?_
      simp [tpChar, Complex.norm_exp]
  rw [← he.tsum_eq]
  simp_rw [intervalIntegral.integral_const_mul, tpOrth]
  rw [tsum_eq_single k.toNat]
  · by_cases h : 0 ≤ k
    · simp only [h, ↓reduceIte, Int.toNat_of_nonneg, sub_self, mul_one, tpCoeff]
      push_cast
      ring
    · have hne : ((k.toNat:ℕ):ℤ) - k ≠ 0 := by omega
      simp only [hne, h, ↓reduceIte, mul_zero]
  · intro n hn
    have hne : (n:ℤ) - k ≠ 0 := by omega
    simp [hne]

end MS319
end


namespace MS319

noncomputable def E (v t : ℝ) : ℂ :=
  Complex.exp ((v : ℂ) * (Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (t : ℂ)) - 1))

noncomputable def gauss (v t : ℝ) : ℂ :=
  Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (v : ℂ) * (t : ℂ) -
    (2 * (Real.pi : ℂ)^2 * (v : ℂ)) * (t : ℂ)^2)

private theorem pe_lip {z w : ℂ} {r : ℝ} (hz : z.re ≤ r) (hw : w.re ≤ r) :
    ‖Complex.exp z - Complex.exp w‖ ≤ Real.exp r * ‖z - w‖ := by
  have hs : Convex ℝ {u : ℂ | u.re ≤ r} :=
    convex_halfSpace_le Complex.reLm.isLinear r
  exact hs.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := Complex.exp) (f' := Complex.exp)
    (fun u _ => (Complex.hasDerivAt_exp u).hasDerivWithinAt)
    (fun u hu => (Complex.norm_exp u).trans_le (Real.exp_le_exp.mpr hu)) hw hz

private theorem pe_taylor (z : ℂ) :
    ‖Complex.exp z - (1 + z + z^2/2)‖ ≤ ‖z‖^3 * Real.exp ‖z‖ := by
  simpa [Finset.sum_range_succ, Nat.factorial] using
    Complex.norm_exp_sub_sum_le_norm_mul_exp z 3

private theorem pe_cos {t : ℝ} (ht : |t| ≤ 1/2) :
    Real.cos (2 * Real.pi * t) - 1 ≤ -8 * t^2 := by
  have h : |2 * Real.pi * t| ≤ Real.pi := by
    rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
    exact (mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ 2 * Real.pi)).trans_eq (by ring)
  have he : 2 / Real.pi^2 * (2 * Real.pi * t)^2 = 8 * t^2 := by
    field_simp
    ring
  have hb := Real.cos_le_one_sub_mul_cos_sq h
  rw [he] at hb
  linarith

theorem point_error : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ v t : ℝ, 1 ≤ v → |t| ≤ 1/2 →
    ‖E v t - gauss v t‖ ≤ C * (v * |t|^3 * Real.exp (-c*v*t^2)) := by
  refine ⟨8, (2*Real.pi)^3 * Real.exp Real.pi, by norm_num, by positivity, ?_⟩
  intro v t hv ht
  have hv₀ : 0 ≤ v := by linarith
  let y := 2 * Real.pi * t
  let z : ℂ := (y : ℂ) * Complex.I
  let p : ℂ := (v : ℂ) * (Complex.exp z - 1)
  let q : ℂ := (v : ℂ) * (z + z^2/2)
  have hz : z^2 = -(y : ℂ)^2 := by
    rw [show z = (y : ℂ) * Complex.I from rfl, mul_pow, Complex.I_sq]
    ring
  have hp : p.re ≤ -8*v*t^2 := by
    have ha : p.re = v * (Real.cos y - 1) := by
      simp [p, z, Complex.mul_re, Complex.exp_ofReal_mul_I_re]
    rw [ha]
    exact (mul_le_mul_of_nonneg_left (pe_cos ht) hv₀).trans_eq (by ring)
  have hq : q.re ≤ -8*v*t^2 := by
    have ha : q.re = v * (-(y^2)/2) := by
      unfold q
      rw [hz]
      simp [z, Complex.mul_re, Complex.div_ofNat_re, sq]
    rw [ha]
    have hb : -(y^2)/2 ≤ Real.cos y - 1 := by
      linarith [Real.one_sub_sq_div_two_le_cos (x := y)]
    exact (mul_le_mul_of_nonneg_left (hb.trans (pe_cos ht)) hv₀).trans_eq (by ring)
  have hE : E v t = Complex.exp p := by
    unfold E p z y
    push_cast
    ring_nf
  have hG : gauss v t = Complex.exp q := by
    unfold gauss q
    rw [hz]
    unfold z y
    push_cast
    ring_nf
  have hn : ‖z‖ = 2 * Real.pi * |t| := by
    simp [z, y, abs_of_pos Real.pi_pos]
  have hnπ : ‖z‖ ≤ Real.pi := by
    rw [hn]
    exact (mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ 2 * Real.pi)).trans_eq (by ring)
  have hsub : ‖p - q‖ ≤ v * (‖z‖^3 * Real.exp Real.pi) := by
    rw [show p - q = (v : ℂ) * (Complex.exp z - (1 + z + z^2/2)) by unfold p q; ring,
      norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hv₀]
    exact mul_le_mul_of_nonneg_left ((pe_taylor z).trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hnπ) (by positivity))) hv₀
  rw [hE, hG]
  refine (pe_lip hp hq).trans ((mul_le_mul_of_nonneg_left hsub (Real.exp_pos _).le).trans_eq ?_)
  rw [hn]
  ring

end MS319


namespace MS319
open MeasureTheory

theorem ta_integrable {c v : ℝ} (hc : 0 < c) (hv : 0 < v) :
    Integrable (fun t : ℝ => v * |t| ^ 3 * Real.exp (-c * v * t ^ 2)) := by
  have hi : Integrable (fun t : ℝ => t ^ 3 * Real.exp (-(c * v) * t ^ 2)) := by
    simpa only [Real.rpow_natCast] using
      (integrable_rpow_mul_exp_neg_mul_sq (mul_pos hc hv) (s := ((3 : ℕ) : ℝ)) (by norm_num))
  simpa only [abs_mul, abs_pow, abs_of_pos (Real.exp_pos _), mul_assoc, neg_mul] using
    hi.abs.const_mul v

theorem ta_set_cubic (c : ℝ) (hc : 0 < c) :
    ∃ C : ℝ, 0 < C ∧ ∀ v : ℝ, 1 ≤ v → ∀ s : Set ℝ,
      (∫ t : ℝ in s, v * |t| ^ 3 * Real.exp (-c * v * t ^ 2)) ≤ C / v := by
  let f : ℝ → ℝ := fun t => |t| ^ 3 * Real.exp (-c * t ^ 2)
  refine ⟨|∫ t : ℝ, f t| + 1, by positivity, ?_⟩
  intro v hv s
  have hv' : 0 < v := lt_of_lt_of_le zero_lt_one hv
  have hs : 0 < Real.sqrt v := Real.sqrt_pos.mpr hv'
  have heq : (fun t : ℝ => v * |t| ^ 3 * Real.exp (-c * v * t ^ 2)) =
      fun t : ℝ => (Real.sqrt v)⁻¹ * f (Real.sqrt v * t) := by
    funext t
    dsimp only [f]
    rw [abs_mul, abs_of_pos hs, mul_pow, mul_pow, Real.sq_sqrt hv'.le,
      show -c * (v * t ^ 2) = -c * v * t ^ 2 by ring,
      show Real.sqrt v ^ 3 = Real.sqrt v * v by
        rw [pow_succ, Real.sq_sqrt hv'.le, mul_comm]]
    field_simp
  refine (setIntegral_le_integral (s := s) (ta_integrable hc hv')
    (ae_of_all _ (fun t => by change 0 ≤ v * |t| ^ 3 * Real.exp _; positivity))).trans ?_
  rw [heq, integral_const_mul, Measure.integral_comp_mul_left, smul_eq_mul,
    abs_of_pos (inv_pos.mpr hs), ← mul_assoc, ← mul_inv, ← sq, Real.sq_sqrt hv'.le,
    inv_mul_eq_div]
  exact div_le_div_of_nonneg_right
    ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one)) hv'.le

theorem cubic_bound (c : ℝ) (hc : 0 < c) :
    ∃ C : ℝ, 0 < C ∧ ∀ v : ℝ, 1 ≤ v →
      (∫ t : ℝ in Set.Ioc (-(1 / 2 : ℝ)) (1 / 2 : ℝ),
        v * |t| ^ 3 * Real.exp (-c * v * t ^ 2)) ≤ C / v := by
  obtain ⟨C, hC, h⟩ := ta_set_cubic c hc
  exact ⟨C, hC, fun v hv => h v hv _⟩

theorem tail_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ v : ℝ, 1 ≤ v →
      (∫ t : ℝ in (Set.Ioc (-(1 / 2 : ℝ)) (1 / 2 : ℝ))ᶜ,
        Real.exp (-(2 * Real.pi ^ 2 * v) * t ^ 2)) ≤ C / v := by
  have hc : 0 < 2 * Real.pi ^ 2 := by positivity
  obtain ⟨C, hC, h⟩ := ta_set_cubic _ hc
  refine ⟨8 * C, by positivity, ?_⟩
  intro v hv
  have hv' : 0 < v := lt_of_lt_of_le zero_lt_one hv
  let s := (Set.Ioc (-(1 / 2 : ℝ)) (1 / 2 : ℝ))ᶜ
  calc
    _ ≤ ∫ t : ℝ in s, 8 * (v * |t| ^ 3 * Real.exp (-(2 * Real.pi ^ 2) * v * t ^ 2)) := by
      refine setIntegral_mono_on (integrable_exp_neg_mul_sq (mul_pos hc hv')).integrableOn
        ((ta_integrable hc hv').const_mul 8).integrableOn measurableSet_Ioc.compl ?_
      intro t ht
      have ht' : (1 / 2 : ℝ) ≤ |t| := by
        by_contra! hlt
        exact ht ⟨(abs_lt.mp hlt).1, (abs_lt.mp hlt).2.le⟩
      have hpow := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) ht' 3
      have hl : 1 ≤ 8 * (v * |t| ^ 3) := by
        linarith [mul_le_mul_of_nonneg_right hv (pow_nonneg (abs_nonneg t) 3)]
      simp only [neg_mul]
      rw [← mul_assoc 8]
      exact le_mul_of_one_le_left (Real.exp_pos _).le hl
    _ ≤ 8 * C / v := by
      rw [integral_const_mul, mul_div_assoc]
      exact mul_le_mul_of_nonneg_left (h v hv s) (by norm_num)

end MS319

namespace MS319
open MeasureTheory

noncomputable def character319 (k : ℤ) (t : ℝ) : ℂ :=
  Complex.exp (-2 * (Real.pi:ℂ) * Complex.I * (k:ℂ) * (t:ℂ))

private theorem character_norm (k : ℤ) (t : ℝ) : ‖character319 k t‖ = 1 := by
  simp [character319, Complex.norm_exp, Complex.mul_re, Complex.mul_im]

private theorem gauss_norm (v t : ℝ) (k : ℤ) :
    ‖gauss v t * character319 k t‖ = Real.exp (-(2*Real.pi^2*v)*t^2) := by
  rw [norm_mul, character_norm, mul_one, gauss, Complex.norm_exp]
  congr 1
  simp [Complex.mul_re, Complex.mul_im, pow_two]

private theorem gauss_integrable (v : ℝ) (hv : 0 < v) (k : ℤ) :
    Integrable (fun t => gauss v t * character319 k t) := by
  apply (integrable_exp_neg_mul_sq
    (show 0 < 2 * Real.pi^2 * v by positivity)).mono'
  · have h : Continuous (fun t => gauss v t * character319 k t) := by
      unfold gauss character319
      fun_prop
    exact h.aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun t => (gauss_norm v t k).le

private theorem gauss_integral (v : ℝ) (hv : 0 < v) (k : ℤ) :
    (∫ t : ℝ, gauss v t * character319 k t) =
      (((1 / Real.sqrt (2 * Real.pi * v)) *
        Real.exp (- (((k:ℝ)-v)^2) / (2*v)) : ℝ):ℂ) := by
  let b : ℂ := ((2*Real.pi^2*v:ℝ):ℂ)
  let u : ℂ := ((2*Real.pi*(v-(k:ℝ)):ℝ):ℂ)
  have hb : 0 < b.re := by simp only [b, Complex.ofReal_re]; positivity
  have hfun : (fun t : ℝ => gauss v t * character319 k t) =
      fun t : ℝ => Complex.exp (Complex.I*u*t) * Complex.exp (-b*(t:ℂ)^2) := by
    funext t
    rw [gauss, character319, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    unfold u b
    push_cast
    ring
  rw [hfun, fourierIntegral_gaussian hb u, Complex.ofReal_mul, Complex.ofReal_exp]
  congr 1
  · have hpi : (Real.pi:ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    have hbase : (Real.pi:ℂ) / b = ((1 / (2*Real.pi*v):ℝ):ℂ) := by
      unfold b
      push_cast
      field_simp
    rw [hbase, show (1/2:ℂ) = (((1/2:ℝ):ℂ)) by norm_num, ← Complex.ofReal_cpow (by positivity : 0 ≤ 1 / (2*Real.pi*v)) (1/2)]
    rw [← Real.sqrt_eq_rpow, Real.sqrt_div (by norm_num), Real.sqrt_one]
  · congr 1
    unfold b u
    push_cast
    have hpi : (Real.pi:ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    field_simp
    ring

private theorem compare319 (v : ℝ) (hv : 0 < v) (k : ℤ) (C c : ℝ)
    (h : ∀ t : ℝ, |t| ≤ 1/2 → ‖E v t - gauss v t‖ ≤
      C * (v * |t|^3 * Real.exp (-c*v*t^2))) :
    ‖(∫ t : ℝ in -(1/2:ℝ)..(1/2:ℝ), E v t * character319 k t) -
      (∫ t : ℝ, gauss v t * character319 k t)‖ ≤
      C * (∫ t : ℝ in Set.Ioc (-(1/2:ℝ)) (1/2:ℝ),
        v * |t|^3 * Real.exp (-c*v*t^2)) +
      ∫ t : ℝ in (Set.Ioc (-(1/2:ℝ)) (1/2:ℝ))ᶜ,
        Real.exp (-(2*Real.pi^2*v)*t^2) := by
  have hi : IntegrableOn (fun t => E v t * character319 k t)
      (Set.Ioc (-(1/2:ℝ)) (1/2:ℝ)) volume := by
    apply Continuous.integrableOn_Ioc
    unfold E character319
    fun_prop
  have hg := gauss_integrable v hv k
  rw [intervalIntegral.integral_of_le (by norm_num : -(1/2:ℝ) ≤ 1/2),
    ← integral_add_compl measurableSet_Ioc hg, ← sub_sub,
    ← integral_sub hi hg.integrableOn]
  apply (norm_sub_le ..).trans
  apply add_le_add
  · rw [← integral_const_mul]
    apply norm_integral_le_of_norm_le
    · apply Continuous.integrableOn_Ioc
      fun_prop
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      rw [← sub_mul, norm_mul, character_norm, mul_one]
      exact h t (abs_le.mpr ⟨ht.1.le, ht.2⟩)
  · refine (norm_integral_le_integral_norm _).trans_eq ?_
    simp_rw [gauss_norm]

end MS319

open MS319

theorem Conjectures.Goldbach.Ms01PoissonFourierIdentityAndGaussianLocalBound : (letI := Classical.propDecidable;
let E_v : ℝ → ℝ → ℂ := fun v t =>
  Complex.exp ((v : ℂ) * (Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (t : ℂ)) - 1))
let D_v : ℝ → ℤ → ℝ := fun v k =>
  (1 / Real.sqrt (2 * Real.pi * v)) * Real.exp (- (((k : ℝ) - v) ^ 2) / (2 * v))
(∀ (v : ℝ) (k : ℤ),
  intervalIntegral
    (fun t : ℝ => E_v v t * Complex.exp (- 2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (t : ℂ)))
    (- (1 / 2 : ℝ)) (1 / 2 : ℝ) MeasureTheory.volume =
    if 0 ≤ k then
      (((Real.exp (-v) * v ^ k.toNat / (Nat.factorial k.toNat : ℝ)) : ℝ) : ℂ)
    else 0) ∧
(∃ C : ℝ, 0 < C ∧ ∀ (v : ℝ) (k : ℤ), 1 ≤ v →
  |(if 0 ≤ k then Real.exp (-v) * v ^ k.toNat / (Nat.factorial k.toNat : ℝ) else 0) -
    D_v v k| ≤ C / v)) := by
  constructor
  · intro v k
    by_cases hk : 0 ≤ k
    · simpa only [ite_eq_left hk] using poisson v k
    · simpa only [ite_eq_right hk] using poisson v k
  obtain ⟨c, C, hc, hC, hpoint⟩ := point_error
  obtain ⟨U, hU, hu⟩ := cubic_bound c hc
  obtain ⟨V, hV, ht⟩ := tail_bound
  refine ⟨C * U + V, by positivity, ?_⟩
  intro v k hv
  have hv' := lt_of_lt_of_le zero_lt_one hv
  let := Classical.propDecidable
  have hp : ((if 0 ≤ k then Real.exp (-v) * v ^ k.toNat /
      (Nat.factorial k.toNat : ℝ) else 0 : ℝ) : ℂ) =
      (∫ t : ℝ in -(1/2:ℝ)..(1/2:ℝ), E v t * character319 k t) := by
    rw [show (∫ t : ℝ in -(1/2:ℝ)..(1/2:ℝ), E v t * character319 k t) = _ from poisson v k]
    by_cases hk : 0 ≤ k <;> simp [hk]
  rw [← Real.norm_eq_abs, ← Complex.norm_real, Complex.ofReal_sub, hp,
    ← gauss_integral v hv' k]
  refine (compare319 v hv' k C c (fun t => hpoint v t hv)).trans ?_
  rw [add_div, mul_div_assoc]
  exact add_le_add (mul_le_mul_of_nonneg_left (hu v hv) hC.le) (ht v hv)
