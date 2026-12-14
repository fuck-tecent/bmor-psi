import Mathlib
import Conjectures.Goldbach.KawadaWooley2001WaringGoldbachFourthAndFifthPowers.QuarticFirstRepeated
import Conjectures.Goldbach.KawadaWooley2001WaringGoldbachFourthAndFifthPowers.QuarticDifference
import Conjectures.Goldbach.KawadaWooley2001WaringGoldbachFourthAndFifthPowers.QuinticMinorIntegral

section
/- The Cauchy transform proof below comes from the repository's
AlpogeRouteRatiosSqrtSameConductorSymmetricZeroCount/FourierLift.lean,
blob 8252fc7a, restricted to the Fourier inversion identity. -/
namespace KawadaWooley.QuarticCauchyKernel
open Complex Real MeasureTheory Filter Set
open scoped Topology BigOperators Interval FourierTransform
noncomputable section

lemma cauchy_fourier {c : ℝ} (hc : 0 < c) (x ξ : ℝ) :
    (1 / (Real.pi : ℂ)) * ∫ y : ℝ, ((c / (c ^ 2 + (y - x) ^ 2) : ℝ) : ℂ) * Complex.exp (I * ξ * y) =
      Complex.exp (I * ξ * x - (c * |ξ| : ℂ)) := by
  let f : ℝ → ℂ := fun u => (Real.exp (-c * |u|) : ℂ)
  have hf_cont : Continuous f := by dsimp [f]; fun_prop
  have hf_int : Integrable f := by
    have h1 : IntegrableOn (fun u : ℝ => Real.exp (-c * u)) (Set.Ioi 0) :=
      integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hc) 0
    have h2 : Integrable (fun u : ℝ => Real.exp (-c * |u|)) := by
      have hpos : IntegrableOn (fun u : ℝ => Real.exp (-c * |u|)) (Set.Ioi 0) :=
        h1.congr_fun (fun u hu => by rw [abs_of_pos hu]) measurableSet_Ioi
      have hneg : IntegrableOn (fun u : ℝ => Real.exp (-c * |u|)) (Set.Iic 0) := by
        have hm : MeasurableEmbedding (fun u : ℝ => -u) := (Homeomorph.neg ℝ).measurableEmbedding
        have hpre : (fun u : ℝ => -u) ⁻¹' Set.Iic (0 : ℝ) = Set.Ici (0 : ℝ) := by
          ext u; simp
        have hmap : IntegrableOn (fun u : ℝ => Real.exp (-c * |u|)) (Set.Iic 0) ↔
            IntegrableOn (fun u : ℝ => Real.exp (-c * |-u|)) (Set.Ici 0) := by
          conv_lhs => rw [← Measure.map_neg_eq_self (volume : Measure ℝ)]
          rw [hm.integrableOn_map_iff, hpre]
          rfl
        rw [hmap, integrableOn_Ici_iff_integrableOn_Ioi]
        exact hpos.congr_fun (fun u _ => by rw [abs_neg]) measurableSet_Ioi
      have hun := hneg.union hpos
      rwa [Set.Iic_union_Ioi, MeasureTheory.integrableOn_univ] at hun
    exact Complex.ofRealCLM.integrable_comp h2
  have hfour_f : ∀ w : ℝ, 𝓕 f w = ((2 * c / (c ^ 2 + (2 * Real.pi * w) ^ 2) : ℝ) : ℂ) := by
    intro w
    rw [Real.fourier_eq]
    have hinner_rew : (∫ v : ℝ, Real.fourierChar (-inner ℝ v w) • f v) =
        ∫ u : ℝ, Real.fourierChar (-(u * w)) • f u :=
      MeasureTheory.integral_congr_ae (Eventually.of_forall fun u => by
        dsimp only
        rw [RCLike.inner_apply, conj_trivial, mul_comm])
    rw [hinner_rew]
    have hsplit : (∫ u : ℝ, Real.fourierChar (-(u * w)) • f u) =
        (∫ u in Set.Iic (0 : ℝ), Real.fourierChar (-(u * w)) • f u) +
        (∫ u in Set.Ioi (0 : ℝ), Real.fourierChar (-(u * w)) • f u) := by
      have hint : Integrable (fun u : ℝ => Real.fourierChar (-(u * w)) • f u) :=
        hf_int.norm.mono' (Continuous.aestronglyMeasurable (by dsimp [f]; fun_prop))
          (Eventually.of_forall fun u => by
            rw [Circle.smul_def, smul_eq_mul, Real.fourierChar_apply, norm_mul,
              Complex.norm_exp_ofReal_mul_I, one_mul])
      rw [← Set.compl_Iic]
      exact (MeasureTheory.integral_add_compl measurableSet_Iic hint).symm
    have hIoi : ∀ α : ℝ,
        ∫ u in Set.Ioi (0 : ℝ), Complex.exp ((-(c : ℂ) + (α : ℂ) * I) * (u : ℂ)) =
          1 / ((c : ℂ) - (α : ℂ) * I) := by
      intro α
      let z : ℂ := -(c : ℂ) + (α : ℂ) * I
      have hz0 : z ≠ 0 := fun h => by have := congrArg Complex.re h; simp [z] at this; linarith
      have hd : ∀ u ∈ Set.Ici (0 : ℝ),
          HasDerivAt (fun t : ℝ => Complex.exp (z * (t : ℂ)) / z) (Complex.exp (z * (u : ℂ))) u := by
        intro u _
        have h1 : HasDerivAt (fun t : ℝ => z * (t : ℂ)) z u := by
          simpa using (Complex.ofRealCLM.hasDerivAt (x := u)).const_mul z
        exact (h1.cexp.div_const z).congr_deriv (by field_simp [hz0])
      have hint_z : IntegrableOn (fun u : ℝ => Complex.exp (z * (u : ℂ))) (Set.Ioi 0) :=
        (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hc) 0).mono'
          (Continuous.aestronglyMeasurable (by fun_prop))
          ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun u _ => by
            rw [Complex.norm_exp]; simp [z, Complex.mul_re]))
      have hlim : Tendsto (fun t : ℝ => Complex.exp (z * (t : ℂ)) / z) atTop (𝓝 0) := by
        refine squeeze_zero_norm' ?_
          (by simpa using (Real.tendsto_exp_atBot.comp
            (Filter.Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hc) tendsto_id)).div_const ‖z‖)
        filter_upwards with t
        rw [norm_div, Complex.norm_exp]; simp [z, Complex.mul_re]
      have hev := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' hd hint_z hlim
      simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, zero_sub] at hev
      rw [hev]
      have hz0' : -(c : ℂ) + (α : ℂ) * I ≠ 0 := hz0
      have hne : (c : ℂ) - (α : ℂ) * I ≠ 0 := fun h => by
        have := congrArg Complex.re h; simp at this; linarith
      dsimp [z]
      field_simp [hz0', hne]; ring
    have hpos : ∫ u in Set.Ioi (0 : ℝ), Real.fourierChar (-(u * w)) • f u =
        1 / ((c : ℂ) + (2 * Real.pi * w : ℂ) * I) := by
      have heq : ∫ u in Set.Ioi (0 : ℝ), Real.fourierChar (-(u * w)) • f u =
          ∫ u in Set.Ioi (0 : ℝ), Complex.exp ((-(c : ℂ) + (-(2 * Real.pi * w) : ℝ) * I) * (u : ℂ)) := by
        refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
        dsimp [f]
        rw [abs_of_pos hu, Circle.smul_def, smul_eq_mul, Real.fourierChar_apply, Complex.ofReal_exp, ← Complex.exp_add]
        congr 1; push_cast; ring
      rw [heq, hIoi (-(2 * Real.pi * w))]
      push_cast; ring_nf
    have hneg : ∫ u in Set.Iic (0 : ℝ), Real.fourierChar (-(u * w)) • f u =
        1 / ((c : ℂ) - (2 * Real.pi * w : ℂ) * I) := by
      have hc' := integral_comp_neg_Ioi 0 (fun u : ℝ => Real.fourierChar (-(u * w)) • f u)
      rw [neg_zero] at hc'
      rw [← hc']
      have heq : ∫ u in Set.Ioi (0 : ℝ), Real.fourierChar (-((-u) * w)) • f (-u) =
          ∫ u in Set.Ioi (0 : ℝ), Complex.exp ((-(c : ℂ) + ((2 * Real.pi * w : ℝ) : ℂ) * I) * (u : ℂ)) := by
        refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
        dsimp [f]
        rw [abs_neg, abs_of_pos hu, Circle.smul_def, smul_eq_mul, Real.fourierChar_apply, Complex.ofReal_exp,
          ← Complex.exp_add]
        congr 1; push_cast; ring
      rw [heq, hIoi (2 * Real.pi * w)]
      push_cast; ring_nf
    rw [hsplit, hpos, hneg]
    have hd1 : (c : ℂ) - (2 * Real.pi * w : ℂ) * I ≠ 0 := fun h => by
      have := congrArg Complex.re h; simp at this; linarith
    have hd2 : (c : ℂ) + (2 * Real.pi * w : ℂ) * I ≠ 0 := fun h => by
      have := congrArg Complex.re h; simp at this; linarith
    have hd3 : (c : ℂ) ^ 2 + (2 * (Real.pi : ℂ) * (w : ℂ)) ^ 2 ≠ 0 := by
      have hr : (0 : ℝ) < c ^ 2 + (2 * Real.pi * w) ^ 2 := by positivity
      exact_mod_cast hr.ne'
    push_cast
    rw [div_add_div _ _ hd1 hd2, div_eq_div_iff (mul_ne_zero hd1 hd2) hd3]
    linear_combination 2 * (c : ℂ) * (2 * (Real.pi : ℂ) * (w : ℂ)) ^ 2 * Complex.I_sq
  have hfour_int : Integrable (𝓕 f) := by
    have hfun : 𝓕 f = fun w => ((2 * c / (c ^ 2 + (2 * Real.pi * w) ^ 2) : ℝ) : ℂ) := funext hfour_f
    rw [hfun]
    have h1 : Integrable (fun w : ℝ => (1 + ((2 * Real.pi / c) * w) ^ 2)⁻¹) :=
      integrable_inv_one_add_sq.comp_mul_left' (by positivity)
    have h2 : Integrable (fun w : ℝ => (2 / c) * (1 + ((2 * Real.pi / c) * w) ^ 2)⁻¹) :=
      h1.const_mul (2 / c)
    refine (Complex.ofRealCLM.integrable_comp h2).congr (Eventually.of_forall fun w => ?_)
    dsimp only [Function.comp_apply, Complex.ofRealCLM_apply]
    congr 1
    field_simp [hc.ne']
  have hinv := hf_cont.fourierInv_fourier_eq hf_int hfour_int
  have hat := congrFun hinv ξ
  rw [Real.fourierInv_eq] at hat
  simp_rw [hfour_f] at hat
  dsimp [f] at hat
  have hch := Measure.integral_comp_mul_left
    (g := fun y : ℝ => ((2 * c / (c ^ 2 + y ^ 2) : ℝ) : ℂ) * Complex.exp (I * ξ * y))
    (2 * Real.pi)
  rw [abs_of_pos (inv_pos.mpr (by positivity : (0 : ℝ) < 2 * Real.pi)), Complex.real_smul,
    Complex.ofReal_inv] at hch
  have hhat2 : (∫ v : ℝ, Real.fourierChar (inner ℝ v ξ) • ((2 * c / (c ^ 2 + (2 * Real.pi * v) ^ 2) : ℝ) : ℂ)) =
      ((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ y : ℝ, ((2 * c / (c ^ 2 + y ^ 2) : ℝ) : ℂ) * Complex.exp (I * ξ * y) := by
    rw [← hch]
    refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun w => ?_)
    dsimp only
    rw [Circle.smul_def, smul_eq_mul, Real.fourierChar_apply, RCLike.inner_apply, conj_trivial, mul_comm]
    congr 1; congr 1; push_cast; ring
  have hat' : (∫ v : ℝ, Real.fourierChar (inner ℝ v ξ) • ((2 * c / (c ^ 2 + (2 * Real.pi * v) ^ 2) : ℝ) : ℂ)) =
      (Real.exp (-c * |ξ|) : ℂ) := by
    simpa [RCLike.inner_apply, conj_trivial] using hat
  rw [hhat2] at hat'
  have hbase : (1 / (Real.pi : ℂ)) * ∫ y : ℝ, ((c / (c ^ 2 + y ^ 2) : ℝ) : ℂ) * Complex.exp (I * ξ * y) =
      (Real.exp (-c * |ξ|) : ℂ) := by
    have h2pull : (∫ y : ℝ, ((2 * c / (c ^ 2 + y ^ 2) : ℝ) : ℂ) * Complex.exp (I * ξ * y)) =
        2 * ∫ y : ℝ, ((c / (c ^ 2 + y ^ 2) : ℝ) : ℂ) * Complex.exp (I * ξ * y) := by
      rw [← MeasureTheory.integral_const_mul]
      exact MeasureTheory.integral_congr_ae (Eventually.of_forall fun y => by push_cast; ring)
    rw [h2pull] at hat'
    rw [← hat']
    set J : ℂ := ∫ y : ℝ, ((c / (c ^ 2 + y ^ 2) : ℝ) : ℂ) * Complex.exp (I * ξ * y)
    push_cast
    field_simp [Real.pi_ne_zero]
  have hsh := MeasureTheory.integral_sub_right_eq_self (μ := volume)
    (fun y : ℝ => ((c / (c ^ 2 + y ^ 2) : ℝ) : ℂ) * Complex.exp (I * ξ * (y + x))) x
  have hrew : (fun y : ℝ => ((c / (c ^ 2 + (y - x) ^ 2) : ℝ) : ℂ) * Complex.exp (I * ξ * y)) =
      fun y => ((c / (c ^ 2 + (y - x) ^ 2) : ℝ) : ℂ) * Complex.exp (I * ξ * (((y - x : ℝ) : ℂ) + x)) := by
    ext y; congr 2; push_cast; ring
  rw [hrew, hsh]
  have hfac : (fun y : ℝ => ((c / (c ^ 2 + y ^ 2) : ℝ) : ℂ) * Complex.exp (I * ξ * (y + x))) =
      fun y => (((c / (c ^ 2 + y ^ 2) : ℝ) : ℂ) * Complex.exp (I * ξ * y)) * Complex.exp (I * ξ * x) := by
    ext y; rw [mul_add, Complex.exp_add]; ring
  rw [hfac, MeasureTheory.integral_mul_const, ← mul_assoc, hbase,
    Complex.ofReal_exp, ← Complex.exp_add]
  congr 1; push_cast; ring


end
end KawadaWooley.QuarticCauchyKernel
end

section
noncomputable section
namespace KawadaWooley.QuarticSpacedMean
open Finset MeasureTheory QuarticRanges QuarticFirstRepeated
open QuarticWeight AnalyticNumberTheory.AdditiveNumberTheory
open scoped ComplexConjugate

theorem ker_integrable {B : ℝ} (hB : 0 < B) (c : ℝ) : Integrable (ker B c) :=
  (integrable_inv_one_add_mul_sq (show B^4≠0 by positivity)).comp_sub_right c

private theorem ker_nonneg (B c x : ℝ) : 0 ≤ ker B c x := by unfold ker; positivity

theorem ker_frequency {B : ℝ} (hB : 0 < B) (c d : ℝ) :
    ‖∫ x : ℝ, (ker B c x : ℂ)*e (x*d)‖ =
      Real.pi/B^4 * Real.exp (-(2*Real.pi/B^4)*|d|) := by
  let b := (B^4)⁻¹
  let ξ := 2*Real.pi*d
  have hb : 0 < b := by dsimp [b]; positivity
  have h := QuarticCauchyKernel.cauchy_fourier hb c ξ
  have hker (x : ℝ) : ker B c x = b*(b/(b^2+(x-c)^2)) := by
    dsimp [ker,b]
    field_simp [hB.ne']
  have he (x : ℝ) : e (x*d) = Complex.exp (Complex.I*(ξ:ℂ)*x) := by
    unfold e; dsimp [ξ];push_cast;ring_nf
  simp_rw [hker,he,Complex.ofReal_mul,show ∀ z y : ℂ, ((b:ℂ)*z)*y = (b:ℂ)*(z*y) from fun _ _ => mul_assoc ..]
  rw [integral_const_mul]
  have hh := congrArg (fun z : ℂ => ‖z‖) h
  simp only [norm_mul,norm_div,norm_one,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos Real.pi_pos,Complex.norm_exp,Complex.sub_re,Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im] at hh
  simp only [mul_zero,zero_mul,sub_zero,zero_sub] at hh
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hb]
  dsimp [b,ξ] at hh ⊢
  rw [abs_mul, abs_of_pos (by positivity : 0 < 2*Real.pi)] at hh
  convert congrArg (fun z : ℝ => (B^4)⁻¹*Real.pi*z) hh using 1
  · field_simp [Real.pi_ne_zero,hB.ne']
  · simp only [div_eq_mul_inv];ring_nf

theorem exp_row (S : Finset ℕ) (n : ℕ) {r : ℝ} (hr : 0 < r) :
    (∑ m ∈ S, Real.exp (-r*|(n:ℝ)-m|)) ≤ 2*(1+r⁻¹) := by
  let v := Real.exp (-r)
  have hv : 0 ≤ v := (Real.exp_pos _).le
  have h1 : v < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hs (T : Finset ℕ) (f : ℕ → ℕ) (hf : Set.InjOn f (T : Set ℕ)) :
      (∑ m ∈ T, v^(f m)) ≤ (1-v)⁻¹ := by
    rw [← sum_image (f := fun k : ℕ => v^k) (by exact hf)]
    rw [← tsum_geometric_of_lt_one hv h1]
    exact (hasSum_geometric_of_lt_one hv h1).summable.sum_le_tsum _ (fun k _ => pow_nonneg hv k)
  have hgeom : (1-v)⁻¹ ≤ 1+r⁻¹ := by
    have hh := Real.add_one_le_exp r
    have he := Real.exp_pos r
    have hv1 : 0 < 1-v := sub_pos.mpr h1
    apply (inv_le_iff_one_le_mul₀ hv1).2
    dsimp [v]; rw [Real.exp_neg]
    field_simp [hr,he]
    linarith only [hh]
  let T := S.filter (· ≤ n)
  let U := S.filter (fun m => ¬ m ≤ n)
  have hT := hs T (n-·) (by intro i hi j hj hij; have := (mem_filter.mp hi).2; have := (mem_filter.mp hj).2; dsimp at hij;omega)
  have hU := hs U (·-n) (by intro i hi j hj hij; have := (mem_filter.mp hi).2; have := (mem_filter.mp hj).2; dsimp at hij;omega)
  have leftSum : (∑ m ∈ T, Real.exp (-r*|(n:ℝ)-m|)) = ∑ m ∈ T, v^(n-m) := by
    apply sum_congr rfl;intro m hm
    have hm' := (mem_filter.mp hm).2
    rw [abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hm')),← Nat.cast_sub hm',mul_comm,Real.exp_nat_mul]
  have rightSum : (∑ m ∈ U, Real.exp (-r*|(n:ℝ)-m|)) = ∑ m ∈ U, v^(m-n) := by
    apply sum_congr rfl;intro m hm
    have hm' : n ≤ m := Nat.le_of_lt (lt_of_not_ge (mem_filter.mp hm).2)
    rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hm')),← Nat.cast_sub hm',mul_comm,Real.exp_nat_mul]
  rw [←sum_filter_add_sum_filter_not S (· ≤ n),←show T = S.filter (· ≤ n) from rfl,
    ←show U = S.filter (fun m => ¬m≤n) from rfl,leftSum,rightSum]
  linarith
private theorem block_expansion (P x : ℝ) :
    ((‖block P x‖^2 : ℝ):ℂ) =
      ∑ n ∈ dyadic P, ∑ m ∈ dyadic P, e (x*((n:ℝ)^4-(m:ℝ)^4)) := by
  rw [AnalyticNumberTheory.ExponentialSums.hlWaring_vmv_norm_sq_eq_mul_star]
  simp only [block,genExpSum,one_mul,star_sum,sum_mul_sum,Int.cast_pow,Int.cast_natCast,
    mul_sub,e_sub_eq_mul_neg,star_e]

/-- A Cauchy kernel of width B⁻⁴ near any real center tests a quartic block
of length P, using the spacing of its frequencies. -/
theorem spaced_mean {P B : ℝ} (hP : 1 ≤ P) (hB : 0 < B) (hPB : P^3 ≤ B^4) (c : ℝ) :
    (∫ x in (0:ℝ)..1, ker B c x * ‖block P x‖^2) ≤ (4*Real.pi+1)/P^2 := by
  let u := 2*Real.pi/B^4
  let r := u*(4*P^3)
  have hu : 0 < u := by dsimp [u]; positivity
  have hp : 0 < P := zero_lt_one.trans_le hP
  have hr : 0 < r := by dsimp [r]; positivity
  have ik := ker_integrable hB c
  have cblock : Continuous (block P) := continuous_genExpSum _ _ _
  have ib : Integrable (fun x => ker B c x * ‖block P x‖^2) := by
    refine ik.mul_bdd (cblock.norm.pow 2).aestronglyMeasurable
      (ae_of_all _ fun x => show ‖‖block P x‖^2‖ ≤ (cardinality P)^2 from ?_)
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (block_norm P x) 2
  have it (d : ℝ) : Integrable (fun x => (ker B c x : ℂ)*e (x*d)) := by
    exact ik.ofReal.mul_bdd (continuous_e.comp (continuous_id.mul continuous_const)).aestronglyMeasurable
      (ae_of_all _ fun x => (norm_e (x*d)).le)
  let f (n m : ℕ) (x : ℝ) := (ker B c x : ℂ)*e (x*((n:ℝ)^4-(m:ℝ)^4))
  have he : ((∫ x : ℝ, ker B c x * ‖block P x‖^2 : ℝ):ℂ) =
      ∑ n ∈ dyadic P, ∑ m ∈ dyadic P, ∫ x : ℝ, f n m x := by
    rw [←integral_complex_ofReal]
    simp_rw [Complex.ofReal_mul, block_expansion,Finset.mul_sum]
    rw [integral_finsetSum _ (fun n _ => integrable_finsetSum _ fun m _ => it _)]
    exact sum_congr rfl fun n _ => integral_finsetSum _ fun m _ => it _
  have hpos := integral_nonneg (μ := volume) (f := fun x => ker B c x*‖block P x‖^2)
    fun x => mul_nonneg (ker_nonneg ..) (sq_nonneg _)
  have row (n : ℕ) (hn : n ∈ dyadic P) :
      (∑ m ∈ dyadic P, ‖∫ x : ℝ, f n m x‖) ≤ Real.pi/B^4*(2*(1+r⁻¹)) := by
    apply le_trans (b := ∑ m ∈ dyadic P, (Real.pi/B^4)*Real.exp (-r*|(n:ℝ)-m|))
    · apply sum_le_sum; intro m hm
      change ‖∫ x : ℝ, (ker B c x : ℂ)*e (x*((n:ℝ)^4-(m:ℝ)^4))‖ ≤ _
      rw [ker_frequency hB]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Real.exp_le_exp.mpr
      have hspace := QuarticDifference.quartic_spacing hp.le
        (Nat.lt_of_floor_lt (mem_Ioc.mp hn).1).le (Nat.lt_of_floor_lt (mem_Ioc.mp hm).1).le
      simpa [r,mul_assoc] using neg_le_neg (mul_le_mul_of_nonneg_left hspace hu.le)
    · rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (exp_row _ _ hr) (by positivity)
  rw [intervalIntegral.integral_of_le (by norm_num : (0:ℝ)≤1)]
  apply (setIntegral_le_integral ib (ae_of_all _ fun x => mul_nonneg (ker_nonneg ..) (sq_nonneg _))).trans
  calc
    _ = ‖((∫ x : ℝ, ker B c x*‖block P x‖^2 : ℝ):ℂ)‖ := by rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hpos]
    _ ≤ ∑ n ∈ dyadic P, ∑ m ∈ dyadic P, ‖∫ x : ℝ, f n m x‖ := by
      rw [he];exact (norm_sum_le _ _).trans (sum_le_sum fun n _ => norm_sum_le _ _)
    _ ≤ cardinality P * (Real.pi/B^4*(2*(1+r⁻¹))) := by
      simpa only [sum_const,nsmul_eq_mul,cardinality] using sum_le_sum row
    _ ≤ 2*P * (Real.pi/B^4*(2*(1+r⁻¹))) := by gcongr; exact (dyadic_card_bounds hP).2
    _ = 4*Real.pi*(P/B^4)+(1/2)/P^2 := by dsimp [r,u];field_simp [Real.pi_ne_zero,hB.ne',hp.ne'];ring
    _ ≤ _ := by
      have hh : P/B^4 ≤ 1/P^2 := (div_le_div_iff₀ (by positivity) (by positivity)).2 (by nlinarith only [hPB])
      have H := mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ 4*Real.pi)
      calc _ ≤ 4*Real.pi*(1/P^2)+1/P^2 := add_le_add H (div_le_div_of_nonneg_right (by norm_num) (by positivity))
           _ = _ := by ring

theorem spaced_envelope :
    ∃ D : ℝ, 0 < D ∧ ∀ {P B : ℝ}, 1 ≤ P → 0 < B → P^3 ≤ B^4 → ∀ K : ℕ,
      (∫ x in (0:ℝ)..1, envelope B K x * ‖block P x‖^2) ≤ D/P^2 := by
  let W (q : ℕ) := (q:ℝ)*w4 q^6
  have hw : Summable W := by
    have h := weight_moment_summable (η := 1) (ξ := 6) (by norm_num) (by norm_num) (by norm_num)
    convert h using 1
    funext q
    change (q:ℝ)*w4 q^6 = (q:ℝ)^(1:ℝ)*(w4 q)^(6:ℝ)
    rw [Real.rpow_one,show (6:ℝ)=((6:ℕ):ℝ) by norm_num,Real.rpow_natCast]
  have hW (q : ℕ) : 0 ≤ W q := mul_nonneg (Nat.cast_nonneg _) (by positivity)
  let T := ∑' q : ℕ, W q
  have hT : 0 ≤ T := tsum_nonneg hW
  refine ⟨3*(4*Real.pi+1)*(1+T),by positivity,?_⟩
  intro P B hp hB hPB K
  have cblock : Continuous (block P) := continuous_genExpSum _ _ _
  have hbp : Continuous (fun x => ‖block P x‖^2) := cblock.norm.pow 2
  have kc (c : ℝ) : Continuous (ker B c) :=
    (continuous_const.add ((continuous_const.mul (continuous_id.sub continuous_const)).pow 2)).inv₀
      (fun _ => (by positivity : 0 < 1+(_ : ℝ)^2).ne')
  have hi (c : ℝ) := spaced_mean hp hB hPB c
  unfold envelope
  simp_rw [sum_mul,mul_assoc]
  rw [intervalIntegral.integral_finsetSum]
  · calc
      _ ≤ ∑ q ∈ Icc 1 K, 3 * W q * ((4*Real.pi+1)/P^2) := by
        apply sum_le_sum
        intro q hq
        rw [intervalIntegral.integral_finsetSum]
        · simp_rw [intervalIntegral.integral_const_mul]
          have he := sum_le_sum (s := range (2*q+1)) (fun (a : ℕ) _ =>
            mul_le_mul_of_nonneg_left (hi ((a:ℝ)/q)) (show 0≤w4 q^6 by positivity))
          simp only [sum_const,card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one] at he
          apply he.trans
          have hqr : 1 ≤ (q:ℝ) := by exact_mod_cast (mem_Icc.mp hq).1
          dsimp [W]
          calc _ ≤ (3*(q:ℝ))*(w4 q^6*((4*Real.pi+1)/P^2)) :=
                     mul_le_mul_of_nonneg_right (by linarith) (by positivity)
               _ = _ := by ring
        · intro a _; exact (((kc _).mul hbp).const_mul _).intervalIntegrable _ _
      _ = (3* ∑ q ∈ Icc 1 K, W q)*((4*Real.pi+1)/P^2) := by rw [←sum_mul,←mul_sum]
      _ ≤ 3*T*((4*Real.pi+1)/P^2) := by gcongr; exact hw.sum_le_tsum _ (fun i _ => hW i)
      _ ≤ _ := by rw [← mul_div_assoc]; apply div_le_div_of_nonneg_right _ (by positivity); nlinarith only [Real.pi_pos]
  · intro q _; exact (continuous_finsetSum _ fun a _ => ((kc _).mul hbp).const_mul _).intervalIntegrable _ _

end KawadaWooley.QuarticSpacedMean
end
end

section
noncomputable section
namespace KawadaWooley.QuarticPrefixPruning
open Finset MeasureTheory QuarticRanges QuarticSpacedMean

def laplace (R t : ℝ) : ℝ := Real.exp (-(2*Real.pi/R^4)*|t|)

/-- Each fourth-power frequency can be summed out against a decaying kernel.
The input width R⁴ is at least the quartic spacing Q³ and at most half the
next width Q⁴. The estimate is uniform in the remaining frequencies. -/
theorem laplace_step {Q R : ℝ} (hQ : 0 < Q) (hR : 0 < R)
    (hs : Q^3 ≤ R^4) (hl : 2*R^4 ≤ Q^4) (t : ℝ) :
    (∑ n ∈ dyadic Q, laplace R (t-(n:ℝ)^4)) ≤
      (4*Real.exp (32*Real.pi))*(R^4/Q^3)*laplace Q t := by
  classical
  by_cases hS : (dyadic Q).Nonempty
  swap
  · rw [not_nonempty_iff_eq_empty.mp hS,sum_empty]
    unfold laplace; positivity
  obtain ⟨n₀, hn₀, hmin⟩ := Set.exists_min_image (dyadic Q : Set ℕ)
    (fun n : ℕ => |t-(n:ℝ)^4|) (dyadic Q).finite_toSet hS
  let u := 2*Real.pi/R^4
  let v := 2*Real.pi/Q^4
  let r := u*Q^3
  have hu : 0 < u := by dsimp [u]; positivity
  have hv : 0 < v := by dsimp [v]; positivity
  have hr : 0 < r := by dsimp [r];positivity
  have huv : v ≤ u/2 := by
    dsimp [u,v]
    rw [div_div,div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_right hl Real.pi_pos.le]
  have hv16 : v*(16*Q^4)=32*Real.pi := by dsimp [v];field_simp [hQ.ne'];ring
  have bound (n : ℕ) (hn : n ∈ dyadic Q) :
      laplace R (t-(n:ℝ)^4) ≤ Real.exp (32*Real.pi)*laplace Q t*Real.exp (-r*|(n₀:ℝ)-n|) := by
    let d := |t-(n:ℝ)^4|
    have hd : 0 ≤ d := abs_nonneg _
    have hspan : |t| ≤ d+16*Q^4 := by
      have hh : (n:ℝ) ≤ 2*Q := (Nat.le_floor_iff (by linarith : 0≤2*Q)).mp (mem_Ioc.mp hn).2
      have hb := pow_le_pow_left₀ (Nat.cast_nonneg n) hh 4
      have htri := abs_add_le (t-(n:ℝ)^4) ((n:ℝ)^4)
      rw [sub_add_cancel,abs_of_nonneg (by positivity : 0≤(n:ℝ)^4)] at htri
      dsimp [d]; nlinarith only [htri,hb]
    have hdist : 2*Q^3*|(n₀:ℝ)-n| ≤ d := by
      have hsp := QuarticDifference.quartic_spacing hQ.le
        (Nat.lt_of_floor_lt (mem_Ioc.mp hn₀).1).le (Nat.lt_of_floor_lt (mem_Ioc.mp hn).1).le
      have hh := abs_sub_le ((n₀:ℝ)^4) t ((n:ℝ)^4)
      rw [abs_sub_comm ((n₀:ℝ)^4) t] at hh
      have hm := hmin n hn
      dsimp [d]; linarith only [hsp,hh,hm]
    change Real.exp (-u*d) ≤ Real.exp _ * Real.exp (-v*|t|)*_
    rw [←Real.exp_add,←Real.exp_add,Real.exp_le_exp]
    have ha := mul_le_mul_of_nonneg_left hspan hv.le
    rw [mul_add,hv16] at ha
    dsimp [r]
    nlinarith only [ha,mul_le_mul_of_nonneg_right huv hd,mul_le_mul_of_nonneg_left hdist hu.le]
  have hratio : 2*(1+r⁻¹) ≤ 4*(R^4/Q^3) := by
    have ha : 1 ≤ R^4/Q^3 := (one_le_div (pow_pos hQ _)).mpr hs
    have hb : r⁻¹ ≤ R^4/Q^3 := by
      dsimp [r,u]
      field_simp [hR,hQ,Real.pi_pos]
      linarith only [Real.pi_gt_three]
    linarith
  calc
    _ ≤ ∑ n ∈ dyadic Q, Real.exp (32*Real.pi)*laplace Q t*Real.exp (-r*|(n₀:ℝ)-n|) := sum_le_sum bound
    _ = (Real.exp (32*Real.pi)*laplace Q t)*(∑ n ∈ dyadic Q, Real.exp (-r*|(n₀:ℝ)-n|)) := by rw [mul_sum]
    _ ≤ (Real.exp (32*Real.pi)*laplace Q t)*(4*(R^4/Q^3)) :=
      mul_le_mul_of_nonneg_left ((exp_row _ _ hr).trans hratio) (by unfold laplace;positivity)
    _ = _ := by ring

open AnalyticNumberTheory.AdditiveNumberTheory QuarticFirstRepeated
/-- A finite multiset of frequencies indexed by its representations, including
possible repetitions of a frequency. -/
structure Frequencies where
  index : Type
  indices : Finset index
  freq : index → ℝ

def Frequencies.empty : Frequencies := ⟨Unit,{()},fun _ => 0⟩

def Frequencies.push (s : Frequencies) (Q : ℝ) : Frequencies :=
  ⟨s.index × ℕ, s.indices ×ˢ dyadic Q, fun p => s.freq p.1+(p.2:ℝ)^4⟩

def Frequencies.eval (s : Frequencies) (x : ℝ) : ℂ := ∑ n ∈ s.indices, e (x*s.freq n)

def Frequencies.count (s : Frequencies) : ℝ := s.indices.card

def Frequencies.row (s : Frequencies) (R t : ℝ) := ∑ n ∈ s.indices, laplace R (t-s.freq n)

theorem eval_empty (x : ℝ) : Frequencies.empty.eval x=1 := by simp [Frequencies.empty,Frequencies.eval,e]
theorem count_empty : Frequencies.empty.count=1 := by simp [Frequencies.empty,Frequencies.count]
theorem row_empty (R t : ℝ) : Frequencies.empty.row R t ≤ 1 := by
  simp [Frequencies.row,Frequencies.empty,laplace];positivity
theorem eval_push (s : Frequencies) (Q x : ℝ) : (s.push Q).eval x = s.eval x*block Q x := by
  simp only [Frequencies.eval,Frequencies.push,sum_product,block,genExpSum,one_mul,
    sum_mul_sum,mul_add,e_add,Int.cast_pow,Int.cast_natCast]
theorem count_push (s : Frequencies) (Q : ℝ) : (s.push Q).count = s.count*cardinality Q := by
  simp [Frequencies.push,Frequencies.count,cardinality]
def factor : ℝ := 4*Real.exp (32*Real.pi)
theorem row_push (s : Frequencies) {Q R : ℝ} (hQ : 0 < Q) (hR : 0 < R)
    (hs : Q^3 ≤ R^4) (hl : 2*R^4 ≤ Q^4) (t : ℝ) :
    (s.push Q).row R t ≤ factor*(R^4/Q^3)*s.row Q t := by
  simp only [Frequencies.push,Frequencies.row,sum_product,sub_add_eq_sub_sub,mul_sum]
  exact sum_le_sum fun n _ => laplace_step hQ hR hs hl (t-s.freq n)

theorem row_integral (s : Frequencies) {R C : ℝ} (hR : 0 < R) (hrow : ∀ t, s.row R t ≤ C) (c : ℝ) :
    (∫ x in (0:ℝ)..1, ker R c x * ‖s.eval x‖^2) ≤ Real.pi/R^4*s.count*C := by
  have ce : Continuous s.eval := continuous_finsetSum _ fun n _ =>
    continuous_e.comp (continuous_id.mul continuous_const)
  have en (x : ℝ) : ‖s.eval x‖ ≤ s.count := (norm_sum_le _ _).trans_eq (by simp [Frequencies.count,norm_e])
  have ik := ker_integrable hR c
  have ib : Integrable (fun x => ker R c x * ‖s.eval x‖^2) := by
    refine ik.mul_bdd (ce.norm.pow 2).aestronglyMeasurable
      (ae_of_all _ fun x => show ‖‖s.eval x‖^2‖ ≤ s.count^2 from ?_)
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (en _) 2
  have it (d : ℝ) : Integrable (fun x => (ker R c x : ℂ)*e (x*d)) :=
    ik.ofReal.mul_bdd (continuous_e.comp (continuous_id.mul continuous_const)).aestronglyMeasurable
      (ae_of_all _ fun x => (norm_e (x*d)).le)
  let f (n m : s.index) (x : ℝ) := (ker R c x : ℂ)*e (x*(s.freq n-s.freq m))
  have hex (x : ℝ) : ((‖s.eval x‖^2 : ℝ):ℂ) =
      ∑ n ∈ s.indices, ∑ m ∈ s.indices, e (x*(s.freq n-s.freq m)) := by
    rw [AnalyticNumberTheory.ExponentialSums.hlWaring_vmv_norm_sq_eq_mul_star]
    simp only [Frequencies.eval,star_sum,sum_mul_sum,mul_sub,e_sub_eq_mul_neg,star_e]
  have he : ((∫ x : ℝ, ker R c x * ‖s.eval x‖^2 : ℝ):ℂ) =
      ∑ n ∈ s.indices, ∑ m ∈ s.indices, ∫ x : ℝ, f n m x := by
    rw [←integral_complex_ofReal]
    simp_rw [Complex.ofReal_mul, hex,Finset.mul_sum]
    rw [integral_finsetSum _ (fun n _ => integrable_finsetSum _ fun m _ => it _)]
    exact sum_congr rfl fun n _ => integral_finsetSum _ fun m _ => it _
  have hnn (x : ℝ) : 0 ≤ ker R c x * ‖s.eval x‖^2 := by unfold ker;positivity
  rw [intervalIntegral.integral_of_le (by norm_num : (0:ℝ)≤1)]
  apply (setIntegral_le_integral ib (ae_of_all _ hnn)).trans
  calc
    _ = ‖((∫ x : ℝ, ker R c x*‖s.eval x‖^2 : ℝ):ℂ)‖ := by
      rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (integral_nonneg hnn)]
    _ ≤ ∑ n ∈ s.indices, ∑ m ∈ s.indices, ‖∫ x : ℝ, f n m x‖ := by
      rw [he];exact (norm_sum_le _ _).trans (sum_le_sum fun n _ => norm_sum_le _ _)
    _ = ∑ n ∈ s.indices, (Real.pi/R^4)*s.row R (s.freq n) := by
      simp only [f,ker_frequency hR,Frequencies.row,mul_sum,laplace]
    _ ≤ ∑ _n ∈ s.indices, (Real.pi/R^4)*C :=
      sum_le_sum fun n _ => mul_le_mul_of_nonneg_left (hrow _) (by positivity)
    _ = _ := by simp [Frequencies.count];ring

end KawadaWooley.QuarticPrefixPruning
end
end

section
noncomputable section
namespace KawadaWooley.QuinticPrefix
open Finset MeasureTheory Filter QuarticRanges QuarticSpacedMean
open KawadaQuinticIntegral KawadaQuinticMoments
open AnalyticNumberTheory.AdditiveNumberTheory

def block (Q x : ℝ) := fifth (dyadic Q) x
def width (R : ℝ) := R^(5/4:ℝ)

theorem width_fourth {R : ℝ} (hR : 0 ≤ R) : (width R)^4=R^5 := by
  rw [width,←Real.rpow_mul_natCast hR,show (5/4:ℝ)*((4:ℕ):ℝ)=(5:ℝ) by norm_num,←Real.rpow_natCast]
  norm_num

def laplace (R t : ℝ) : ℝ := Real.exp (-(2*Real.pi/R^5)*|t|)

private theorem spacing_pos {X x y : ℝ} (hX : 0 ≤ X) (hx : X ≤ x) (hy : x ≤ y) :
    5*X^4*(y-x) ≤ y^5-x^5 := by
  have hx0 := hX.trans hx
  have hy0 := hx0.trans hy
  have h1 : X^4 ≤ x^4 := by gcongr
  have h2 : X^4 ≤ y*x^3 := by
    calc X^4 = X*X^3 := by ring
         _ ≤ _ := by gcongr; linarith
  have h3 : X^4 ≤ y^2*x^2 := by
    calc X^4 = X^2*X^2 := by ring
         _ ≤ _ := by gcongr; linarith
  have h4 : X^4 ≤ y^3*x := by
    calc X^4 = X^3*X := by ring
         _ ≤ _ := mul_le_mul (pow_le_pow_left₀ hX (hx.trans hy) 3) hx hX (pow_nonneg hy0 _)
  have h5 : X^4 ≤ y^4 := by gcongr; linarith
  have h := mul_le_mul_of_nonneg_right (show 5*X^4 ≤ y^4+y^3*x+y^2*x^2+y*x^3+x^4 by linarith) (sub_nonneg.mpr hy)
  linarith only [show (y^4+y^3*x+y^2*x^2+y*x^3+x^4)*(y-x) = y^5-x^5 by ring,h]

private theorem spacing {X x y : ℝ} (hX : 0 ≤ X) (hx : X ≤ x) (hy : X ≤ y) :
    5*X^4*|x-y| ≤ |x^5-y^5| := by
  rcases le_total x y with h | h
  · rw [abs_sub_comm x y, abs_sub_comm (x^5), abs_of_nonneg (sub_nonneg.mpr h),
      abs_of_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ (hX.trans hx) h 5))]
    exact spacing_pos hX hx h
  · rw [abs_of_nonneg (sub_nonneg.mpr h),
      abs_of_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ (hX.trans hy) h 5))]
    exact spacing_pos hX hy h

theorem laplace_step {Q R : ℝ} (hQ : 0 < Q) (hR : 0 < R)
    (hs : Q^4 ≤ R^5) (hl : 2*R^5 ≤ Q^5) (t : ℝ) :
    (∑ n ∈ dyadic Q, laplace R (t-(n:ℝ)^5)) ≤
      (4*Real.exp (64*Real.pi))*(R^5/Q^4)*laplace Q t := by
  classical
  by_cases hS : (dyadic Q).Nonempty
  swap
  · rw [not_nonempty_iff_eq_empty.mp hS,sum_empty]
    unfold laplace; positivity
  obtain ⟨n₀, hn₀, hmin⟩ := Set.exists_min_image (dyadic Q : Set ℕ)
    (fun n : ℕ => |t-(n:ℝ)^5|) (dyadic Q).finite_toSet hS
  let u := 2*Real.pi/R^5
  let v := 2*Real.pi/Q^5
  let r := u*Q^4
  have hu : 0 < u := by dsimp [u]; positivity
  have hv : 0 < v := by dsimp [v]; positivity
  have hr : 0 < r := by dsimp [r];positivity
  have huv : v ≤ u/2 := by
    dsimp [u,v]
    rw [div_div,div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_right hl Real.pi_pos.le]
  have hv16 : v*(32*Q^5)=64*Real.pi := by dsimp [v];field_simp [hQ.ne'];ring
  have bound (n : ℕ) (hn : n ∈ dyadic Q) :
      laplace R (t-(n:ℝ)^5) ≤ Real.exp (64*Real.pi)*laplace Q t*Real.exp (-r*|(n₀:ℝ)-n|) := by
    let d := |t-(n:ℝ)^5|
    have hd : 0 ≤ d := abs_nonneg _
    have hspan : |t| ≤ d+32*Q^5 := by
      have hh : (n:ℝ) ≤ 2*Q := (Nat.le_floor_iff (by linarith : 0≤2*Q)).mp (mem_Ioc.mp hn).2
      have hb := pow_le_pow_left₀ (Nat.cast_nonneg n) hh 5
      have htri := abs_add_le (t-(n:ℝ)^5) ((n:ℝ)^5)
      rw [sub_add_cancel,abs_of_nonneg (by positivity : 0≤(n:ℝ)^5)] at htri
      dsimp [d]; nlinarith only [htri,hb]
    have hdist : 2*Q^4*|(n₀:ℝ)-n| ≤ d := by
      have hsp := spacing hQ.le
        (Nat.lt_of_floor_lt (mem_Ioc.mp hn₀).1).le (Nat.lt_of_floor_lt (mem_Ioc.mp hn).1).le
      have hh := abs_sub_le ((n₀:ℝ)^5) t ((n:ℝ)^5)
      rw [abs_sub_comm ((n₀:ℝ)^5) t] at hh
      have hm := hmin n hn
      dsimp [d]; nlinarith only [hsp,hh,hm,mul_nonneg (pow_nonneg hQ.le 4) (abs_nonneg ((n₀:ℝ)-n))]
    change Real.exp (-u*d) ≤ Real.exp _ * Real.exp (-v*|t|)*_
    rw [←Real.exp_add,←Real.exp_add,Real.exp_le_exp]
    have ha := mul_le_mul_of_nonneg_left hspan hv.le
    rw [mul_add,hv16] at ha
    dsimp [r]
    nlinarith only [ha,mul_le_mul_of_nonneg_right huv hd,mul_le_mul_of_nonneg_left hdist hu.le]
  have hratio : 2*(1+r⁻¹) ≤ 4*(R^5/Q^4) := by
    have ha : 1 ≤ R^5/Q^4 := (one_le_div (pow_pos hQ _)).mpr hs
    have hb : r⁻¹ ≤ R^5/Q^4 := by
      dsimp [r,u]
      field_simp [hR,hQ,Real.pi_pos]
      linarith only [Real.pi_gt_three]
    linarith
  calc
    _ ≤ ∑ n ∈ dyadic Q, Real.exp (64*Real.pi)*laplace Q t*Real.exp (-r*|(n₀:ℝ)-n|) := sum_le_sum bound
    _ = (Real.exp (64*Real.pi)*laplace Q t)*(∑ n ∈ dyadic Q, Real.exp (-r*|(n₀:ℝ)-n|)) := by rw [mul_sum]
    _ ≤ (Real.exp (64*Real.pi)*laplace Q t)*(4*(R^5/Q^4)) :=
      mul_le_mul_of_nonneg_left ((exp_row _ _ hr).trans hratio) (by unfold laplace;positivity)
    _ = _ := by ring

open QuarticPrefixPruning (Frequencies)

def push (s : Frequencies) (Q : ℝ) : Frequencies :=
  ⟨s.index × ℕ, s.indices ×ˢ dyadic Q, fun p => s.freq p.1+(p.2:ℝ)^5⟩

def row (s : Frequencies) (R t : ℝ) := ∑ n∈s.indices, laplace R (t-s.freq n)

theorem row_quartic (s : Frequencies) {R : ℝ} (hR : 0≤R) (t : ℝ) :
    s.row (width R) t=row s R t := by
  simp only [QuarticPrefixPruning.Frequencies.row,QuarticPrefixPruning.laplace,row,laplace,width_fourth hR]

theorem eval_push (s : Frequencies) (Q x : ℝ) : (push s Q).eval x = s.eval x*block Q x := by
  simp only [QuarticPrefixPruning.Frequencies.eval,push,sum_product,block,fifth,genExpSum,one_mul,
    sum_mul_sum,mul_add,e_add,Int.cast_pow,Int.cast_natCast]

theorem count_push (s : Frequencies) (Q : ℝ) : (push s Q).count=s.count*cardinality Q := by
  simp [push,QuarticPrefixPruning.Frequencies.count,cardinality]

def factor : ℝ := 4*Real.exp (64*Real.pi)

theorem row_push (s : Frequencies) {Q R : ℝ} (hQ : 0 < Q) (hR : 0 < R)
    (hs : Q^4 ≤ R^5) (hl : 2*R^5 ≤ Q^5) (t : ℝ) :
    row (push s Q) R t ≤ factor*(R^5/Q^4)*row s Q t := by
  simp only [push,row,sum_product,sub_add_eq_sub_sub,mul_sum]
  exact sum_le_sum fun n _ => laplace_step hQ hR hs hl (t-s.freq n)

def Fits (s : Frequencies) (P R K : ℝ) : Prop :=
  ∀ t : ℝ, row s R t ≤ K*(R^5/P^5)*s.count

theorem start_fit {P : ℝ} (hP : 0<P) : Fits Frequencies.empty P P 1 := by
  intro t
  rw [←row_quartic _ hP.le]
  simpa only [div_self (pow_ne_zero 5 hP.ne'),QuarticPrefixPruning.count_empty,mul_one] using
    QuarticPrefixPruning.row_empty (width P) t

theorem push_fit {s : Frequencies} {P Q R K : ℝ} (hP : 0 < P) (hQ : 1 ≤ Q)
    (hR : 0 < R) (hK : 0 ≤ K) (hs : Q^4 ≤ R^5) (hl : 2*R^5 ≤ Q^5)
    (h : Fits s P Q K) : Fits (push s Q) P R (2*factor*K) := by
  have hq := zero_lt_one.trans_le hQ
  have hf : 0 ≤ factor := by unfold factor; positivity
  have hc : 0 ≤ s.count := Nat.cast_nonneg _
  intro t
  apply (row_push s hq hR hs hl t).trans
  calc
    _ ≤ factor*(R^5/Q^4)*(K*(Q^5/P^5)*s.count) :=
      mul_le_mul_of_nonneg_left (h t) (by positivity)
    _ = (factor*K*(R^5/P^5)*s.count)*Q := by field_simp [hP.ne',hq.ne']
    _ ≤ (factor*K*(R^5/P^5)*s.count)*(2*cardinality Q) :=
      mul_le_mul_of_nonneg_left (by linarith only [(dyadic_card_bounds hQ).1]) (by positivity)
    _ = _ := by rw [count_push];ring


theorem integral_ker {s : Frequencies} {P R K : ℝ} (hP : 0<P) (hR : 0<R) (hf : Fits s P R K) (c : ℝ) :
    (∫ x in (0:ℝ)..1, QuarticFirstRepeated.ker (width R) c x*‖s.eval x‖^2) ≤ Real.pi*K*s.count^2/P^5 := by
  have h := QuarticPrefixPruning.row_integral s (Real.rpow_pos_of_pos hR (5/4)) (fun t => by
    rw [show R^(5/4:ℝ)=width R by rfl,row_quartic _ hR.le];exact hf t) c
  apply h.trans_eq
  change Real.pi/(width R)^4*s.count*(K*(R^5/P^5)*s.count)=_
  rw [width_fourth hR.le]
  field_simp [hP.ne',hR.ne']

end KawadaWooley.QuinticPrefix
end
end

section
namespace KawadaWooley.QuinticPrefix
open Filter Finset KawadaQuinticIntegral KawadaQuinticMoments
open QuarticRanges (dyadic cardinality dyadic_card_bounds)
open KawadaWooley.QuinticPruning
open QuarticPrefixPruning (Frequencies)
noncomputable section

def size (P : ℝ) (j : ℕ) := rangeSize P (min (j+1) 9)
def pre (P : ℝ) : ℕ→Frequencies
  | 0 => Frequencies.empty
  | n+1 => push (pre P n) (size P n)

theorem size_one {P : ℝ} (hp : 1≤ P) (n : ℕ) : 1≤ size P n := by
  apply Real.one_le_rpow hp
  unfold rangeExponent
  split_ifs <;> positivity

private theorem between_scales {j : ℕ} (hj : j<8) :
    4*rangeExponent (min (j+1) 9) ≤ 5*rangeExponent (min (j+2) 9) ∧
    rangeExponent (min (j+2) 9) < rangeExponent (min (j+1) 9) := by
  interval_cases j <;> norm_num [rangeExponent]

private theorem pair (j : ℕ) (hj : j<8) : ∀ᶠ P : ℝ in atTop,
    (size P j)^4 ≤ (size P (j+1))^5 ∧ 2*(size P (j+1))^5 ≤ (size P j)^5 := by
  let a := rangeExponent (min (j+1) 9)
  let b := rangeExponent (min (j+2) 9)
  have hh := between_scales hj
  have h : 0<5*(a-b) := by dsimp only [a,b];linarith only [hh.2]
  filter_upwards [eventually_ge_atTop (1:ℝ),(tendsto_rpow_atTop h).eventually_ge_atTop 2] with P hp ht
  have hp0 := zero_lt_one.trans_le hp
  change (P^a)^4≤(P^b)^5 ∧ 2*(P^b)^5≤(P^a)^5
  simp only [←Real.rpow_mul_natCast hp0.le,Nat.cast_ofNat]
  constructor
  · exact Real.rpow_le_rpow_of_exponent_le hp (by dsimp only [a,b];linarith only [hh.1])
  · exact (mul_le_mul_of_nonneg_right ht (Real.rpow_nonneg hp0.le _)).trans_eq (by
      rw [←Real.rpow_add hp0];congr 1;ring)

theorem fits (j : ℕ) (hj : j≤8) :
    ∀ᶠ P : ℝ in atTop,Fits (pre P j) P (size P j) ((2*factor)^j) := by
  induction j with
  | zero =>
    filter_upwards [eventually_gt_atTop (0:ℝ)] with P hp
    have h : size P 0=P := by norm_num [size,rangeSize,rangeExponent]
    simpa only [h,pre,pow_zero] using start_fit hp
  | succ j ih =>
    have hj' : j<8 := by omega
    filter_upwards [ih hj'.le,pair j hj',eventually_ge_atTop (1:ℝ)] with P h hp hp1
    have hfac : 0≤ factor := by unfold factor;positivity
    have hx := push_fit (zero_lt_one.trans_le hp1) (size_one hp1 j) (zero_lt_one.trans_le (size_one hp1 (j+1)))
      (show 0≤(2*factor)^j by positivity) hp.1 hp.2 h
    simpa only [pre,pow_succ,mul_comm (2*factor)] using hx

theorem adjacent (j : Fin 9) {P : ℝ} (hp : 1≤ P) :
    size P (j.val+1) ≤ size P j.val ∧ (size P j.val)^(4/5:ℝ) ≤ size P (j.val+1) := by
  have hp0 := zero_lt_one.trans_le hp
  unfold size rangeSize
  rw [←Real.rpow_mul hp0.le]
  constructor <;> apply Real.rpow_le_rpow_of_exponent_le hp <;> fin_cases j <;> norm_num [rangeExponent]

def blocks (P x : ℝ) (s n : ℕ) := ∏ i∈range n,block (size P (s+i)) x
def sizes (P : ℝ) (s n : ℕ) := ∏ i∈range n,size P (s+i)

theorem blocks_cat (P x : ℝ) (s u v : ℕ) :
    blocks P x s (u+v)=blocks P x s u*blocks P x (s+u) v := by
  simp only [blocks,Finset.prod_range_add,Nat.add_assoc]
theorem sizes_cat (P : ℝ) (s u v : ℕ) :
    sizes P s (u+v)=sizes P s u*sizes P (s+u) v := by
  simp only [sizes,Finset.prod_range_add,Nat.add_assoc]

theorem prefix_eval (P x : ℝ) (j : ℕ) : (pre P j).eval x=blocks P x 0 j := by
  induction j with
  | zero => simp [pre,QuarticPrefixPruning.eval_empty,blocks]
  | succ j ih => simp only [pre,eval_push,ih,blocks,prod_range_succ,zero_add]

theorem sizes_nn {P : ℝ} (hp : 1≤ P) (s n : ℕ) : 0≤ sizes P s n :=
  prod_nonneg fun i _ => zero_le_one.trans (size_one hp _)

theorem prefix_count {P : ℝ} (hp : 1≤ P) (j : ℕ) : (pre P j).count≤2^j*sizes P 0 j := by
  induction j with
  | zero => simp [pre,QuarticPrefixPruning.count_empty,sizes]
  | succ j ih =>
    rw [pre,count_push,pow_succ]
    have h := (dyadic_card_bounds (size_one hp j)).2
    have hmul := mul_le_mul ih h (show 0≤ cardinality (size P j) by unfold cardinality;positivity)
      (mul_nonneg (by positivity) (sizes_nn hp _ _))
    apply hmul.trans_eq
    simp only [sizes,prod_range_succ,zero_add];ring

theorem tail_trivial {P : ℝ} (hp : 1≤ P) (x : ℝ) (s n : ℕ) : ‖blocks P x s n‖≤2^n*sizes P s n := by
  have hb (Q : ℝ) : ‖block Q x‖ ≤ cardinality Q := by
    unfold block fifth AnalyticNumberTheory.AdditiveNumberTheory.genExpSum cardinality
    exact (norm_sum_le _ _).trans_eq (by simp [AnalyticNumberTheory.AdditiveNumberTheory.norm_e])
  induction n with
  | zero => simp [blocks,sizes]
  | succ n ih =>
    simp only [blocks,prod_range_succ,norm_mul,sizes,pow_succ]
    apply (mul_le_mul ih ((hb _).trans (dyadic_card_bounds (size_one hp _)).2)
      (norm_nonneg _) (mul_nonneg (by positivity) (sizes_nn hp _ _))).trans_eq
    unfold sizes
    ring

theorem full_blocks (P x : ℝ) : full (integerRanges P 1) (integerRanges P) x=blocks P x 0 10 := by
  norm_num [full,KawadaQuinticMoments.box,Fin.prod_univ_succ,tailRanges,blocks,Finset.prod_range_succ,block,size,
    integerRanges,Nat.min_def] <;> ring

theorem real_mass (P : ℝ) : realMass P=sizes P 0 10 := by
  norm_num [realMass,Fin.prod_univ_succ,sizes,Finset.prod_range_succ,size,Nat.min_def] <;> ring

end
end KawadaWooley.QuinticPrefix
end
