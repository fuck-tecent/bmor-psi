import Mathlib
open MeasureTheory Set
namespace WeightedBox
noncomputable section

def sec (I : Set ℝ) (f : ℝ → ℝ → ℂ) (u : ℝ) :=
  ∫ x in {x : ℝ | x ∈ I ∧ u-x ∈ I}, f x (u-x)

lemma bound {I : Set ℝ} (hI : MeasurableSet I)
    (f : ℝ → ℝ → ℂ) {a b : ℝ → ℝ}
    (ha : IntegrableOn a I) (hb : IntegrableOn b I)
    (hf : Measurable (Function.uncurry f)) (hp : ∀ x ∈ I, ∀ y ∈ I, ‖f x y‖ ≤ a x * b y) :
    Integrable (sec I f) ∧
    (∫ u, ‖sec I f u‖) ≤ (∫ x in I, a x) * ∫ y in I, b y := by
  let G := (I ×ˢ I).indicator (Function.uncurry f)
  let H := fun z : ℝ × ℝ => G (z.2,z.1-z.2)
  have hi : Integrable (I.indicator a) := (integrable_indicator_iff hI).2 ha
  have hj : Integrable (I.indicator b) := (integrable_indicator_iff hI).2 hb
  have hdom (z : ℝ × ℝ) : ‖G z‖ ≤ I.indicator a z.1 * I.indicator b z.2 := by
    rcases z with ⟨x,y⟩
    by_cases hx : x ∈ I
    · by_cases hy : y ∈ I
      · simpa [G,hx,hy] using hp x hx y hy
      · simp [G,hy]
    · simp [G,hx]
  have hG : Integrable G ((volume : Measure ℝ).prod volume) :=
    (hi.mul_prod hj).mono' (hf.indicator (hI.prod hI)).aestronglyMeasurable
      (Filter.Eventually.of_forall hdom)
  have hH : Integrable H ((volume : Measure ℝ).prod volume) :=
    (measurePreserving_sub_prod volume volume).integrable_comp_of_integrable hG.swap
  have he : sec I f = fun u => ∫ x : ℝ, H (u,x) := by
    funext u
    have hm : MeasurableSet {x : ℝ | x ∈ I ∧ u-x ∈ I} :=
      hI.inter (hI.preimage (measurable_const.sub measurable_id))
    rw [sec,← integral_indicator hm]
    congr 1
  rw [he]
  refine ⟨hH.integral_prod_left,?_⟩
  have hs : (∫ u : ℝ, ∫ x : ℝ, ‖H (u,x)‖) = ∫ z, ‖G z‖ ∂((volume : Measure ℝ).prod volume) := by
    rw [integral_integral_swap (f := fun u x : ℝ => ‖H (u,x)‖) hH.norm,
      integral_prod _ hG.norm]
    exact integral_congr_ae (Filter.Eventually.of_forall (fun x =>
      integral_sub_right_eq_self (fun y => ‖G (x,y)‖) x))
  apply le_trans (integral_mono hH.integral_prod_left.norm hH.integral_norm_prod_left
    (fun u => norm_integral_le_integral_norm _))
  rw [hs]
  apply (integral_mono hG.norm (hi.mul_prod hj) hdom).trans
  rw [integral_prod_mul,integral_indicator hI,integral_indicator hI]

lemma logbound (Z : ℝ → ℝ) (K : ℝ) (hz : ∀ u, 0 ≤ Z u)
    (hi : Integrable Z) (hk : (∫ u, Z u) ≤ K) :
    let E := {u | 1 < Z u}
    volume E < ⊤ ∧ Integrable (fun u => max 0 (Real.log (Z u))) ∧
    (∫ u, max 0 (Real.log (Z u))) ≤ (volume E).toReal * Real.log (max 1 K) + Real.exp (-1) := by
  intro E
  let R := max 1 K
  let L := fun u => E.indicator (fun _ => Real.log R) u + Real.exp (-1) / R * Z u
  have hr : 1 ≤ R := le_max_left _ _
  have hr' : 0 < R := by linarith
  have hfin : volume E < ⊤ := hi.measure_gt_lt_top zero_lt_one
  have hE : NullMeasurableSet E volume := nullMeasurableSet_lt aemeasurable_const hi.aemeasurable
  have hc : Integrable (E.indicator (fun _ => Real.log R)) :=
    (integrable_indicator_iff₀ hE).2 (integrableOn_const hfin.ne)
  have hd := hi.const_mul (Real.exp (-1) / R)
  have hL : Integrable L := hc.add hd
  have hmax (u : ℝ) : max 0 (Real.log (Z u)) ≤ L u := by
    have h := hz u
    by_cases hh : 1 < Z u
    · have hx : 0 < Z u := by linarith
      have hl := Real.log_le_sub_one_of_pos (show 0 < Real.exp (-1)/R*Z u by positivity)
      rw [Real.log_mul (by positivity) hx.ne',Real.log_div (by positivity) hr'.ne',
        Real.log_exp] at hl
      rw [max_eq_right (Real.log_nonneg hh.le)]
      unfold L
      rw [indicator_of_mem (show u ∈ E from hh)]
      linarith
    · unfold L
      rw [indicator_of_notMem (show u ∉ E from hh), max_eq_left
        (Real.log_nonpos h (le_of_not_gt hh))]
      positivity
  have him : Integrable (fun u => max 0 (Real.log (Z u))) :=
    hL.mono' (aemeasurable_const.max hi.aemeasurable.log).aestronglyMeasurable
      (Filter.Eventually.of_forall fun u => by
        rw [Real.norm_eq_abs,abs_of_nonneg (le_max_left _ _)];exact hmax u)
  refine ⟨hfin,him,(integral_mono him hL hmax).trans ?_⟩
  unfold L
  rw [integral_add hc hd,integral_indicator₀ hE,setIntegral_const,smul_eq_mul,integral_const_mul]
  apply add_le_add le_rfl
  apply le_trans (mul_le_mul_of_nonneg_left (hk.trans (le_max_right 1 K))
    (by positivity : 0 ≤ Real.exp (-1)/R))
  exact le_of_eq (div_mul_cancel₀ _ hr'.ne')

lemma support {u T : ℝ} (hu : 2*T < |u|) (f : ℝ → ℝ → ℂ) :
    sec (Icc (-T) T) f u = 0 := by
  have he : {x : ℝ | x ∈ Icc (-T) T ∧ u-x ∈ Icc (-T) T} = ∅ := by
    ext x
    simp only [mem_ofPred_eq,mem_Icc,mem_empty_iff_false,iff_false]
    rintro ⟨⟨h1,h2⟩,h3,h4⟩
    exact hu.not_ge (abs_le.mpr ⟨by linarith,by linarith⟩)
  rw [sec,he]
  simp
end
end WeightedBox

theorem Conjectures.Goldbach.FixedEvenMovingWeightedExceptionalMeasure : (by
  classical
  exact ∀ (n : ℕ) (T H C D : ℝ) (μ : Fin n → ℝ)
    (a b : Fin n → ℝ → ℝ) (A : Fin n → ℝ → ℝ → ℂ)
    (M : ℝ → ℝ → ℂ) (G : ℝ → ℂ),
    0 ≤ T → 0 ≤ H → 0 ≤ C → 0 ≤ D → (∀ i, 0 ≤ μ i) →
    let I := Set.Icc (-T) T
    (∀ i, MeasureTheory.IntegrableOn (a i) I ∧ MeasureTheory.IntegrableOn (b i) I ∧
      (∫ x in I, |a i x|) ≤ H ∧ (∫ x in I, |b i x|) ≤ H ∧
      Measurable (Function.uncurry (A i)) ∧
      ∀ x ∈ I, ∀ y ∈ I, ‖A i x y‖ ≤ |a i x| * |b i y|) →
    Measurable (Function.uncurry M) → (∀ x ∈ I, ∀ y ∈ I, ‖M x y‖ ≤ C) →
    MeasureTheory.Integrable G → (∫ u, ‖G u‖) ≤ D → (∀ u, 2*T < |u| → G u = 0) →
    let sec := fun (f : ℝ → ℝ → ℂ) (u : ℝ) =>
      ∫ x in {x : ℝ | x ∈ I ∧ u-x ∈ I}, f x (u-x)
    let f := fun u : ℝ => (∑ i, (μ i : ℂ) * sec (A i) u) - sec M u + G u
    let Z := fun u : ℝ => (1+u^2)*‖f u‖
    let E := {u : ℝ | 1 < Z u}
    let m := (MeasureTheory.volume E).toReal
    let K := (1+4*T^2)*((∑ i, μ i)*H^2 + 4*T^2*C + D)
    MeasureTheory.Integrable Z ∧ (∫ u, Z u) ≤ K ∧
    MeasureTheory.volume E < ⊤ ∧
    MeasureTheory.Integrable (fun u => max 0 (Real.log (Z u))) ∧
    (∫ u, max 0 (Real.log (Z u))) ≤ m*Real.log (max 1 K) + Real.exp (-1)) := by
  intro n T H C D μ a b A M G ht hh hc hd hμ I h hm hM hg hG hgs sec f Z E m K
  have hA (i : Fin n) : Integrable (sec (A i)) ∧ (∫ u, ‖sec (A i) u‖) ≤ H^2 := by
    obtain ⟨ha,hb,hm1,hm2,hf,hp⟩ := h i
    have h' := WeightedBox.bound (show MeasurableSet I from measurableSet_Icc) _
      ha.abs hb.abs hf hp
    exact ⟨h'.1,h'.2.trans (by rw [sq];exact mul_le_mul hm1 hm2 (integral_nonneg fun _ => abs_nonneg _) hh)⟩
  have hconst : Integrable (sec M) ∧ (∫ u, ‖sec M u‖) ≤ 4*T^2*C := by
    have h' := WeightedBox.bound (show MeasurableSet I from measurableSet_Icc) M
      (a := fun _ => C) (b := fun _ => 1) (integrableOn_const (by unfold I; rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top))
      (integrableOn_const (by unfold I; rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)) hm (by simpa using hM)
    refine ⟨h'.1,h'.2.trans_eq ?_⟩
    unfold I
    rw [setIntegral_const,setIntegral_const,Real.volume_real_Icc_of_le (by linarith)]
    simp only [smul_eq_mul]
    ring
  let F := fun i u => (μ i : ℂ) * sec (A i) u
  have hFi (i) : Integrable (F i) := (hA i).1.const_mul _
  have hf : Integrable f :=
    ((integrable_finsetSum Finset.univ (fun i _ => hFi i)).sub hconst.1).add hg
  have hfn : (∫ u, ‖f u‖) ≤ (∑ i, μ i)*H^2 + 4*T^2*C + D := by
    have hi : Integrable (fun u => ∑ i, ‖F i u‖) :=
      integrable_finsetSum Finset.univ (fun i _ => (hFi i).norm)
    apply le_trans (integral_mono hf.norm ((hi.add hconst.1.norm).add hg.norm) (by
      intro u
      exact (norm_add_le _ _).trans (add_le_add_left
        ((norm_sub_le _ _).trans (add_le_add_left (norm_sum_le _ _) _)) _)))
    simp only [Pi.add_apply]
    have hi' : Integrable (fun u => (∑ i, ‖F i u‖) + ‖sec M u‖) := hi.add hconst.1.norm
    rw [integral_add hi' hg.norm,integral_add hi hconst.1.norm,
      integral_finsetSum Finset.univ (fun i _ => (hFi i).norm),Finset.sum_mul]
    refine add_le_add (add_le_add (Finset.sum_le_sum ?_) hconst.2) hG
    intro i _
    simp only [F,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hμ i),
      integral_const_mul]
    exact mul_le_mul_of_nonneg_left (hA i).2 (hμ i)
  have hz (u : ℝ) : 0 ≤ Z u := by unfold Z; positivity
  have hle (u : ℝ) : Z u ≤ (1+4*T^2)*‖f u‖ := by
    by_cases hu : 2*T < |u|
    · have h0 : f u = 0 := by
        have he (g) : sec g u = 0 := WeightedBox.support hu g
        simp [f,he,hgs u hu]
      simp [Z,h0]
    · have h1 := abs_le.mp (le_of_not_gt hu)
      exact mul_le_mul_of_nonneg_right
        (by nlinarith [h1.1,h1.2] : 1+u^2 ≤ 1+4*T^2) (norm_nonneg _)
  have hma := hf.norm.const_mul (1+4*T^2)
  have hzi : Integrable Z := hma.mono'
    (((show Continuous (fun u : ℝ => 1+u^2) by fun_prop).aestronglyMeasurable).mul
      hf.norm.aestronglyMeasurable)
    (Filter.Eventually.of_forall (fun u => by rw [Real.norm_eq_abs,abs_of_nonneg (hz u)];exact hle u))
  have hki : (∫ u, Z u) ≤ K := by
    apply (integral_mono hzi hma hle).trans
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left hfn (by positivity)
  exact ⟨hzi,hki,WeightedBox.logbound Z K hz hzi hki⟩
