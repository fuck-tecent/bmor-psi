import Conjectures.Tfc.Tf051.Variational
noncomputable section
open MeasureTheory TfcTf000 TfcTf000.AlphaZero TfcTf000.CriticalProfile Tf051Proof
open scoped ENNReal
namespace TF52

private lemma midEntAux {x y : ℝ} (hx : 0≤x) (hy : x≤y) :
    |ent ((x+y)/2)| ≤ |ent y| + y^2 := by
  rcases (hx.trans hy).eq_or_lt with h|h
  · have : x=0 := by linarith
    simp [ent, this, ←h]
  let z := (x+y)/2
  have hz : 0 < z := by unfold z; linarith
  have lo : Real.log y - 1 ≤ Real.log z := by
    have ht := Real.log_le_log (half_pos h) (show y/2≤z by unfold z;linarith)
    rw [Real.log_div h.ne' (by norm_num)] at ht
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have hi := Real.log_le_log hz (show z≤y by unfold z;linarith)
  have hl : |Real.log z| ≤ |Real.log y|+1 := by
    rw [abs_le]
    constructor <;> linarith [le_abs_self (Real.log y),neg_le_abs (Real.log y)]
  unfold ent
  rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg ((x+y)/2)), abs_of_nonneg (sq_nonneg y)]
  exact (mul_le_mul (pow_le_pow_left₀ hz.le (show z≤y by unfold z;linarith) 2) hl
    (abs_nonneg _) (sq_nonneg _)).trans_eq (by ring)

lemma midEnt {x y : ℝ} (hx : 0≤x) (hy : 0≤y) :
    |ent ((x+y)/2)| ≤ (|ent x| + x^2) + (|ent y| + y^2) := by
  rcases le_total x y with h|h
  · exact (midEntAux hx h).trans (le_add_of_nonneg_left (by positivity))
  rw [add_comm x y]
  exact (midEntAux hy h).trans (le_add_of_nonneg_right (by positivity))

variable {N:ℕ} {f g : Profile N}
private lemma midMem {r : ℝ≥0∞} (hf : MemLp f r (lebesgue N)) (hg : MemLp g r (lebesgue N)) :
    MemLp (fun x => (f x+g x)/2) r (lebesgue N) := by
  simpa only [Pi.add_apply,div_eq_mul_inv] using (hf.add hg).mul_const (2:ℝ)⁻¹

lemma midRaw {p t : ℝ} (_hn:2 ≤ N) (hp:1 < p) (_hu:p < 2) (_ht:0 ≤ t)
    (hf:Champion p t f) (hg:Champion p t g) :
    let w := fun x=> (f x+g x)/2
    Raw p w ∧ Proper t w := by
  intro w
  have lm := midMem hf.lm hg.lm
  have l2 := midMem hf.l2 hg.l2
  have nn : NonnegativeAE w := by
    filter_upwards [hf.nn,hg.nn] with x hx hy
    exact div_nonneg (add_nonneg hx hy) zero_le_two
  have sp : 0 < massL2 w := by
    refine lt_of_le_of_ne (massL2_nonneg w) ?_
    intro he
    have h0 := (integral_eq_zero_iff_of_nonneg (fun x => sq_nonneg |w x|) (cap_sq_int l2)).mp he.symm
    have eq : massL2 f = 0 := by
      apply integral_eq_zero_of_ae
      filter_upwards [h0,hf.nn,hg.nn] with x hx hf' hg'
      have hw : w x = 0 := abs_eq_zero.mp (sq_eq_zero_iff.mp hx)
      have hfx : f x=0 := by unfold w at hw;linarith
      simp [hfx]
    linarith [hf.unit]
  refine ⟨⟨nn,lm,l2,power_pos (by have := zero_lt_one.trans hp; positivity) lm sp,sp,?_⟩,?_⟩
  · have hk : Measurable (criticalNearKernel N 0) :=
      (measurable_norm.pow_const _).indicator measurableSet_ball
    have hi : Integrable (nearIntegrand f) (lebesgue N) := hf.near
    have hj : Integrable (nearIntegrand g) (lebesgue N) := hg.near
    apply (hi.add hj).mono'
      (hk.mul (continuous_translationError l2).measurable).aestronglyMeasurable
    filter_upwards with z
    change ‖criticalNearKernel N 0 z * translationError w z‖ ≤
      criticalNearKernel N 0 z * translationError f z + criticalNearKernel N 0 z * translationError g z
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (nearK_nn N z)
      (show 0 ≤ translationError w z from massL2_nonneg _)), ←mul_add]
    apply mul_le_mul_of_nonneg_left _ (nearK_nn N z)
    have ia := cap_sq_int (hf.l2.sub (memLp_translate hf.l2 z))
    have ib := cap_sq_int (hg.l2.sub (memLp_translate hg.l2 z))
    unfold translationError massL2
    rw [←integral_add ia ib]
    apply integral_mono (cap_sq_int (l2.sub (memLp_translate l2 z))) (ia.add ib)
    intro x
    change |(f x+g x)/2-(f (x-z)+g (x-z))/2|^2 ≤ |f x-f (x-z)|^2+|g x-g (x-z)|^2
    simp only [sq_abs]
    nlinarith [sq_nonneg (f x-f (x-z) - (g x-g (x-z))),
      sq_nonneg (f x-f (x-z)),sq_nonneg (g x-g (x-z))]
  · intro ht
    have hi := ((hf.proper ht).abs.add hf.l2.integrable_sq).add
      ((hg.proper ht).abs.add hg.l2.integrable_sq)
    have hm : Measurable ent := (measurable_id.pow_const (2:ℕ)).mul Real.measurable_log
    apply hi.mono' (hm.comp_aemeasurable l2.aestronglyMeasurable.aemeasurable).aestronglyMeasurable
    filter_upwards [hf.nn,hg.nn] with x hx hy
    rw [Real.norm_eq_abs]
    exact midEnt hx hy

end TF52
