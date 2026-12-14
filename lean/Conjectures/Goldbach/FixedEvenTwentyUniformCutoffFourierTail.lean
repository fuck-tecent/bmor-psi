import Mathlib
open MeasureTheory Set
noncomputable section
namespace FTBox

def box (a : Fin 20 → ℝ) := Set.pi Set.univ fun i => Set.Icc 0 (a i)
def pole (s t : ℝ) : ℂ := -s - Complex.I * t
def block (q : ℂ) (a : ℝ) := (Complex.exp (q*a)-1)/q

lemma re_pole (s t : ℝ) : (pole s t).re = -s := by simp [pole]

lemma re_neg {s : ℝ} (hs : 0 < s) (t : ℝ) : (pole s t).re < 0 := by
  rw [re_pole]
  exact neg_neg_of_pos hs

lemma nz {q : ℂ} (hq : q.re < 0) : q ≠ 0 := by
  intro h
  rw [h,Complex.zero_re] at hq
  exact (lt_irrefl _ hq)

lemma block_eq {q : ℂ} (hq : q.re < 0) {a : ℝ} (ha : 0 ≤ a) :
    (∫ x in Icc (0:ℝ) a, Complex.exp (q*x)) = block q a := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le ha,
    integral_exp_mul_complex (nz hq)]
  simp [block]

lemma box_int (a : Fin 20 → ℝ) (ha : ∀ i, 0 ≤ a i)
    {q : ℂ} (hq : q.re < 0) :
    (∫ y in box a, Complex.exp (q*((∑ i, y i : ℝ):ℂ))) =
      ∏ i, block q (a i) := by
  have h (y : Fin 20 → ℝ) : Complex.exp (q*((∑ i, y i : ℝ):ℂ)) =
      ∏ i, Complex.exp (q*(y i : ℂ)) := by
    rw [Complex.ofReal_sum, Finset.mul_sum, Complex.exp_sum]
  simp_rw [h]
  rw [box,volume_pi,Measure.restrict_pi_pi]
  refine (integral_fintype_prod_eq_prod (E:=fun _ : Fin 20 => ℝ)
     (fun _ x => Complex.exp (q*x)) (μ:=fun i => volume.restrict (Icc 0 (a i)))).trans ?_
  exact Finset.prod_congr rfl fun i _ => block_eq hq (ha i)

lemma compact_box (a : Fin 20 → ℝ) : IsCompact (box a) :=
  isCompact_univ_pi fun _ => isCompact_Icc

lemma transform (a : Fin 20 → ℝ) (ha : ∀ i, 0 ≤ a i)
    {q : ℂ} (hq : q.re < 0) (c : ℝ) :
    (∫ v : ℝ, ((volume (box a ∩ {y : Fin 20 → ℝ | (∑ i, y i) ≤ v-c})).toReal : ℂ) *
      Complex.exp (q*v)) =
      (-Complex.exp (q*c)/q) * ∏ i, block q (a i) := by
  let μ := (volume : Measure (Fin 20 → ℝ)).restrict (box a)
  let : IsFiniteMeasure μ := by
    constructor
    unfold μ
    rw [Measure.restrict_apply_univ]
    exact (compact_box a).measure_lt_top
  let f (v : ℝ) (y : Fin 20 → ℝ) :=
    (Ici (c + ∑ i, y i)).indicator (fun x : ℝ => Complex.exp (q*x)) v
  have hf : Integrable (Function.uncurry f) (volume.prod μ) := by
    have hi : IntegrableOn (fun x : ℝ => Complex.exp (q*x)) (Ici c) :=
      (integrableOn_Ici_iff_integrableOn_Ioi (by finiteness)).mpr
        (integrableOn_exp_mul_complex_Ioi hq c)
    have hs : MeasurableSet {p : ℝ × (Fin 20 → ℝ) | c + (∑ i, p.2 i) ≤ p.1} :=
      measurableSet_le (by fun_prop) measurable_fst
    apply ((hi.integrable_indicator measurableSet_Ici).comp_fst μ).indicator hs |>.congr
    have hy : ∀ᵐ p : ℝ × (Fin 20 → ℝ) ∂(volume.prod μ), p.2 ∈ box a :=
      (Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem (compact_box a).measurableSet))
    filter_upwards [hy] with p hp
    have hh : 0 ≤ ∑ i, p.2 i := Finset.sum_nonneg (fun i _ => (hp i (mem_univ i)).1)
    simp only [Set.indicator,mem_ofPred_eq,mem_Ici,Function.uncurry,f]
    split_ifs <;> first | rfl | linarith
  have hleft (v : ℝ) : (∫ y, f v y ∂μ) =
      ((volume (box a ∩ {y : Fin 20 → ℝ | (∑ i, y i) ≤ v-c})).toReal : ℂ) *
        Complex.exp (q*v) := by
    let U := {y : Fin 20 → ℝ | (∑ i, y i) ≤ v-c}
    have hU : MeasurableSet U := measurableSet_le (by fun_prop) measurable_const
    have h : f v = U.indicator (fun _ => Complex.exp (q*v)) := by
      ext y
      simp only [f,U,Set.indicator,mem_Ici,mem_ofPred_eq]
      split_ifs <;> first | rfl | linarith
    rw [h,integral_indicator hU,setIntegral_const,Complex.real_smul,Measure.real,
        show μ U = volume (box a ∩ U) by rw [show μ=volume.restrict (box a) by rfl,
          Measure.restrict_apply hU,inter_comm]]
  have hright (y : Fin 20 → ℝ) : (∫ v : ℝ, f v y) =
      (-Complex.exp (q*c)/q)*Complex.exp (q*((∑ i, y i : ℝ):ℂ)) := by
    unfold f
    rw [integral_indicator measurableSet_Ici,integral_Ici_eq_integral_Ioi,
      integral_exp_mul_complex_Ioi hq,Complex.ofReal_add,mul_add,Complex.exp_add]
    ring
  rw [← box_int a ha hq,← integral_const_mul]
  simp_rw [← hleft, ← hright]
  exact integral_integral_swap hf

def widths (s : ℝ) (i : Fin 20) : ℝ := if i.val < 4 then 1/(8*s) else 1/(32*s)
def size (s : ℝ) := (8*s)^4*(32*s)^16

lemma wide : (Finset.univ.filter (fun i : Fin 20 => i.val < 4)).card = 4 := by decide
lemma narrow : (Finset.univ.filter (fun i : Fin 20 => ¬i.val < 4)).card = 16 := by decide

lemma pos_width {s : ℝ} (hs : 0 < s) (i : Fin 20) : 0 ≤ widths s i := by
  unfold widths
  split <;> positivity

lemma total {s : ℝ} (hs : 0 < s) : (∑ i, widths s i) = 1/s := by
  unfold widths
  rw [Finset.sum_ite,Finset.sum_const,Finset.sum_const,wide,narrow,nsmul_eq_mul,nsmul_eq_mul]
  push_cast
  field_simp
  ring

lemma split_prod {M : Type} [CommMonoid M] (f : ℝ → M) (s : ℝ) :
    (∏ i, f (widths s i)) = f (1/(8*s))^4 * f (1/(32*s))^16 := by
  unfold widths
  rw [Finset.prod_apply_ite,Finset.prod_const,Finset.prod_const,wide,narrow]

lemma mass {s : ℝ} (hs : 0 < s) :
    size s * (volume (box (widths s))).toReal = 1 := by
  rw [box,volume_pi_pi,ENNReal.toReal_prod]
  have hh (i : Fin 20) : (volume (Icc (0:ℝ) (widths s i))).toReal = widths s i := by
    rw [Real.volume_Icc,sub_zero,ENNReal.toReal_ofReal (pos_width hs i)]
  simp_rw [hh]
  have ht : (∏ i, widths s i) = (1/(8*s))^4 * (1/(32*s))^16 :=
    split_prod (fun x => x) s
  rw [ht,size]
  field_simp

lemma block_small {q : ℂ} (hq : q.re < 0) {x : ℝ} (hx : 0 ≤ x) :
    ‖block q x‖ ≤ x := by
  rw [← block_eq hq hx]
  apply (norm_setIntegral_le_of_norm_le_const (C := 1) isCompact_Icc.measure_lt_top ?_).trans
  · rw [one_mul,Measure.real,Real.volume_Icc,sub_zero, ENNReal.toReal_ofReal hx]
  intro t ht
  rw [Complex.norm_exp,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
  exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg hq.le ht.1)

lemma block_freq {q : ℂ} (hq : q.re < 0) {x : ℝ} (hx : 0 ≤ x) :
    ‖block q x‖ ≤ 2 / ‖q‖ := by
  rw [block,norm_div]
  apply div_le_div_of_nonneg_right _ (norm_nonneg _)
  apply (norm_sub_le _ _).trans
  rw [norm_one,Complex.norm_exp,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
  have hh := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg hq.le hx)
  linarith

def val (s d t : ℝ) : ℂ :=
  let q := pole s t
  (-Complex.exp (q*((d-1/s:ℝ):ℂ))/q) *
  (((8*s:ℝ):ℂ)*block q (1/(8*s)))^4 * (((32*s:ℝ):ℂ)*block q (1/(32*s)))^16

lemma exact_val {s : ℝ} (hs : 0 < s) (d t : ℝ) :
    (∫ v : ℝ, ((Real.exp (-s*v) * (8*s)^4 * (32*s)^16 *
        (volume (box (widths s) ∩ {y : Fin 20 → ℝ | (∑ i, y i) ≤ v-d+1/s})).toReal : ℝ) : ℂ)
      * Complex.exp (-(Complex.I * ((t*v : ℝ) : ℂ)))) = val s d t := by
  have h := transform (widths s) (pos_width hs) (re_neg hs t) (d-1/s)
  calc
    _ = (size s:ℂ)*(∫ v : ℝ, ((volume (box (widths s) ∩
        {y : Fin 20 → ℝ | (∑ i, y i) ≤ v-(d-1/s)})).toReal : ℂ) *
          Complex.exp (pole s t*v)) := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      refine Filter.Eventually.of_forall fun v => ?_
      dsimp only
      rw [show v-(d-1/s)=v-d+1/s by ring]
      simp only [size,Complex.ofReal_mul,Complex.ofReal_exp,Complex.ofReal_neg,
        Complex.ofReal_pow]
      rw [show pole s t*(v:ℂ) = - (s:ℂ)*v + -(Complex.I*((t:ℂ)*v)) by unfold pole;ring,Complex.exp_add]
      ring
    _ = _ := by
      rw [h,split_prod]
      simp only [size,val,Complex.ofReal_mul,Complex.ofReal_pow,mul_pow]
      ring

lemma pole_sq (s t : ℝ) : ‖pole s t‖^2 = s^2+t^2 := by
  rw [Complex.sq_norm,Complex.normSq_apply,re_pole]
  simp [pole]
  ring

lemma pole_ge {s : ℝ} (hs : 1 ≤ s) (t : ℝ) : max 1 |t| ≤ ‖pole s t‖ := by
  have he := pole_sq s t
  exact max_le (by nlinarith [norm_nonneg (pole s t),sq_nonneg t])
    (by nlinarith [norm_nonneg (pole s t),sq_abs t,sq_nonneg s])

def w (q : ℂ) (u : ℝ) := ‖(u:ℂ)*block q (1/u)‖

lemma bounds {q : ℂ} (hq : q.re < 0) {u : ℝ} (hu : 0 < u) :
    w q u ≤ 1 ∧ w q u ≤ 2*u / ‖q‖ := by
  rw [w,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hu]
  constructor
  · apply (mul_le_mul_of_nonneg_left (block_small hq (by positivity : 0 ≤ 1/u)) hu.le).trans
    field_simp
    exact le_rfl
  · apply (mul_le_mul_of_nonneg_left (block_freq hq (by positivity : 0 ≤ 1/u)) hu.le).trans
    exact le_of_eq (by ring)

lemma val_norm {s : ℝ} (hs : 0 < s) (d t : ℝ) :
    ‖val s d t‖ =
    (Real.exp (1-d*s) / ‖pole s t‖) * (w (pole s t) (8*s))^4 * (w (pole s t) (32*s))^16 := by
  have he : (pole s t * ((d-1/s:ℝ):ℂ)).re = 1-d*s := by
    rw [Complex.mul_re,re_pole,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
    field_simp
    ring
  dsimp only [val,w]
  rw [norm_mul,norm_mul,norm_div,norm_neg,Complex.norm_exp,he,norm_pow,norm_pow]

lemma cont {s : ℝ} (hs : 0 < s) (d : ℝ) : Continuous (val s d) := by
  have hp : Continuous (pole s) := by unfold pole;fun_prop
  have hn (t : ℝ) : pole s t ≠ 0 := nz (re_neg hs t)
  have hu (x : ℝ) : Continuous (fun t => block (pole s t) x) :=
    (((hp.mul continuous_const).cexp).sub continuous_const).div hp hn
  have hc : Continuous (fun t => -Complex.exp (pole s t*((d-1/s:ℝ):ℂ))/pole s t) :=
    ((hp.mul continuous_const).cexp.neg).div hp hn
  exact (hc.mul ((continuous_const.mul (hu (1/(8*s)))).pow 4)).mul
    ((continuous_const.mul (hu (1/(32*s)))).pow 16)

lemma weighted {s : ℝ} (hs : 1 ≤ s) (d t : ℝ) :
    ‖val s d t‖ * (max 1 |t|)^2 ≤
      Real.exp (1-d*s) * (16*s)^3 / s^2 * (1 + (s⁻¹*t)^2)⁻¹ := by
  have hs0 : 0 < s := by linarith
  have hq := re_neg hs0 t
  have hn : 0 < ‖pole s t‖ := norm_pos_iff.mpr (nz hq)
  let u := w (pole s t) (8*s)
  let v := w (pole s t) (32*s)
  have hu : 0 ≤ u := norm_nonneg _
  have hv : 0 ≤ v := norm_nonneg _
  have hu' := bounds hq (by positivity : 0 < 8*s)
  have hv' := bounds hq (by positivity : 0 < 32*s)
  have hu1 : u^4 ≤ (16*s/‖pole s t‖)^3 := by
    have h : u ≤ 16*s/‖pole s t‖ := hu'.2.trans_eq (by ring)
    exact (pow_le_pow_of_le_one hu hu'.1 (by decide : 3≤4)).trans (pow_le_pow_left₀ hu h 3)
  have hv1 : v^16 ≤ 1 := pow_le_one₀ hv hv'.1
  rw [val_norm hs0]
  calc
    _ ≤ (Real.exp (1-d*s) / ‖pole s t‖) * (16*s/‖pole s t‖)^3 * 1 * ‖pole s t‖^2 := by
      apply mul_le_mul _ (pow_le_pow_left₀ (by positivity) (pole_ge hs t) 2)
        (by positivity) (by positivity)
      exact mul_le_mul (mul_le_mul_of_nonneg_left hu1 (by positivity)) hv1
        (pow_nonneg hv _) (by positivity)
    _ = Real.exp (1-d*s) * (16*s)^3 / ‖pole s t‖^2 := by field_simp
    _ = _ := by rw [pole_sq];field_simp

lemma high {s : ℝ} (hs : 1 ≤ s) (d t : ℝ) :
    ‖val s d t‖ ≤
      (Real.exp (1-d*s) * (16*s)^4 * (64*s)^16 * 2^21) / (1+|t|)^21 := by
  have hs0 : 0 < s := by linarith
  have hq := re_neg hs0 t
  have hn : 0 < ‖pole s t‖ := norm_pos_iff.mpr (nz hq)
  have hu : w (pole s t) (8*s) ≤ 16*s / ‖pole s t‖ :=
    (bounds hq (by positivity)).2.trans_eq (by ring)
  have hv : w (pole s t) (32*s) ≤ 64*s / ‖pole s t‖ :=
    (bounds hq (by positivity)).2.trans_eq (by ring)
  have hp := pole_ge hs t
  have hh : 1+|t| ≤ 2*‖pole s t‖ := by linarith [le_max_left 1 |t|,le_max_right 1 |t|]
  have hu0 : 0 ≤ w (pole s t) (8*s) := norm_nonneg _
  have hv0 : 0 ≤ w (pole s t) (32*s) := norm_nonneg _
  rw [val_norm hs0]
  calc
    _ ≤ Real.exp (1-d*s) / ‖pole s t‖ * (16*s/‖pole s t‖)^4 * (64*s/‖pole s t‖)^16 := by gcongr
    _ = (Real.exp (1-d*s) * (16*s)^4 * (64*s)^16 * 2^21) / (2*‖pole s t‖)^21 := by
      rw [mul_pow 2]
      field_simp
    _ ≤ _ := by gcongr

lemma total_bound {s : ℝ} (hs : 1 ≤ s) (d : ℝ) :
    let f := fun t => ‖val s d t‖ * (max 1 |t|)^2
    Integrable f ∧ (∫ t, f t) / (2*Real.pi) ≤ (16:ℝ)^4*s^2*Real.exp (1-d*s)/3 := by
  intro f
  have hs0 : 0 < s := by linarith
  let A := Real.exp (1-d*s) * (16*s)^3 / s^2
  have hc : Continuous f :=
    (cont hs0 d).norm.mul ((continuous_const.max continuous_id.abs).pow 2)
  have hb := (integrable_inv_one_add_mul_sq (inv_ne_zero hs0.ne')).const_mul A
  have hi : Integrable f := by
    apply hb.mono' hc.aestronglyMeasurable
    refine Filter.Eventually.of_forall fun t => ?_
    rw [Real.norm_of_nonneg (show 0 ≤ f t by unfold f;positivity)]
    exact weighted hs d t
  refine ⟨hi, ?_⟩
  have hm := integral_mono hi hb (fun t => weighted hs d t)
  apply (div_le_div_of_nonneg_right hm (by positivity : 0 ≤ 2*Real.pi)).trans
  rw [integral_const_mul,integral_univ_inv_one_add_mul_sq,abs_of_pos (by positivity : 0 < s⁻¹)]
  unfold A
  have hp := Real.pi_pos
  field_simp
  norm_num

end FTBox
open FTBox

theorem Conjectures.Goldbach.FixedEvenTwentyUniformCutoffFourierTail : (by
  classical
  exact ∀ (s d : ℝ), 1 ≤ s → 1/s < d →
    let a : Fin 20 → ℝ := fun i => if i.val < 4 then 1/(8*s) else 1/(32*s)
    let K : Set (Fin 20 → ℝ) := Set.pi Set.univ (fun i => Set.Icc 0 (a i))
    let F : ℝ → ℝ := fun v : ℝ => Real.exp (-s*v) * (8*s)^4 * (32*s)^16 *
      (MeasureTheory.volume (K ∩ {y : Fin 20 → ℝ | (∑ i, y i) ≤ v-d+1/s})).toReal
    let T := fun ξ : ℝ => ∫ v : ℝ,
      (F v : ℂ) * Complex.exp (-(Complex.I * ((ξ*v : ℝ) : ℂ)))
    let G := fun ξ : ℝ => ‖T ξ‖ * (max 1 |ξ|)^2
    (∀ v ≥ d, F v = Real.exp (-s*v)) ∧
      MeasureTheory.Integrable G ∧
      (∫ ξ : ℝ, G ξ) / (2*Real.pi) ≤ (16 : ℝ)^4*s^2*Real.exp (1-d*s)/3 ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∀ ξ : ℝ, ‖T ξ‖ ≤ C/(1+|ξ|)^21) := by
  intro s d hs _ a K F T G
  have hs0 : 0 < s := by linarith
  have ht : T = FTBox.val s d := funext (exact_val hs0 d)
  have hg : G = fun t => ‖FTBox.val s d t‖ * (max 1 |t|)^2 := by
    unfold G
    rw [ht]
  obtain ⟨hi,hb⟩ := total_bound hs d
  refine ⟨?_,by rw [hg]; exact hi,by rw [hg]; exact hb,?_⟩
  · intro v hv
    have h : K ⊆ {y : Fin 20 → ℝ | (∑ i, y i) ≤ v-d+1/s} := by
      intro y hy
      have hh : (∑ i, y i) ≤ ∑ i, widths s i :=
        Finset.sum_le_sum fun i _ => (hy i (mem_univ i)).2
      rw [total hs0] at hh
      exact hh.trans (by linarith)
    unfold F
    rw [inter_eq_left.mpr h,mul_assoc (Real.exp _),mul_assoc (Real.exp _)]
    exact congrArg (fun x => Real.exp (-s*v)*x) (mass hs0) |>.trans (mul_one _)
  · rw [ht]
    exact ⟨_,by positivity, high hs d⟩

end
