import Mathlib
import Conjectures.Goldbach.Ogp05DiskAll.Expand

namespace GaussTrace
open GaussianChen Finset Filter DyadicChowlaOai007 DyadicChowlaOai007.TwoPointCorrelations AllScalesEPSElliott.DirectedSpectral Real GaussDisk
open scoped Classical
noncomputable section

namespace Columns
variable {L : ℝ} (c : Columns L)

def height (X L Y : ℝ) := max (Y/X) (exp (minLog L))

lemma size_range {X : ℝ} (hx : 0 < X) (I : c.Choices) (d : c.Label) {q : G}
    (hq : q ∈ c.Q) {j : ℤ} (hb : c.binOf (c.tuple d) q = j) :
    let Y := rescale (c.scale X j) (q*c.rest I d)
    Y ≤ X * N (c.portion I d) ∧ X * N (c.portion I d) ≤ Y * exp c.eps := by
  have hq0 := N_pos (c.Q_ne hq)
  have hd0 := N_pos (c.tuple_full_ne d)
  have hr := N_pos (c.merged I d hq).ne_zero
  have ht := congrArg N (c.link I d q)
  rw [N_mul,N_mul q (c.tuple d)] at ht
  have he := c.anchor_bounds hb
  have h1 := exp_le_exp.mpr he.1
  have h2 := exp_le_exp.mpr he.2.le
  rw [exp_add,exp_log hq0,exp_log hd0,← ht] at h1
  rw [exp_add,exp_add,exp_log hq0,exp_log hd0,← ht] at h2
  dsimp only [rescale,scale]
  constructor
  · rw [div_le_iff₀ hr]
    exact (mul_le_mul_of_nonneg_left h1 hx.le).trans_eq (by ring)
  · rw [div_mul_eq_mul_div,le_div_iff₀ hr]
    linarith only [mul_le_mul_of_nonneg_left h2 hx.le]

lemma size_min {X : ℝ} (hx : exp (L^200000) ≤ X) (I : c.Choices) (d : c.Label) {q : G}
    (hq : q ∈ c.Q) {j : ℤ} (hb : c.binOf (c.tuple d) q = j) :
    exp L ≤ rescale (c.scale X j) (q*c.rest I d) := by
  have hx0 := (exp_pos _).trans_le hx
  have h1 := (c.size_range hx0 I d hq hb).2
  have hn := le_mul_of_one_le_right hx0.le (N_ge (c.portion_ne I d))
  have he : L + c.eps ≤ L^200000 := by
    apply le_trans _ (pow_le_pow_right₀ c.large (by decide : 2 ≤ 200000))
    nlinarith [c.eps_one,c.hL]
  apply le_of_mul_le_mul_right _ (exp_pos c.eps)
  rw [← exp_add]
  exact (exp_le_exp.mpr he).trans (hx.trans (hn.trans h1))

lemma slice_size (hc : c.Regular) {X : ℝ} (hx : 0 < X) {I : c.Choices} (hi : I ≠ ∅)
    (d : c.Label) {q : G} (hq : q ∈ c.Q) {j : ℤ} (hb : c.binOf (c.tuple d) q = j) :
    let Y := rescale (c.scale X j) (q*c.rest I d)
    let H := height X L Y
    Waves.Shape X L Y H ∧ H ≤ N (c.portion I d) ∧ N (c.portion I d) ≤ 3*H := by
  let Y := rescale (c.scale X j) (q*c.rest I d)
  let H := height X L Y
  let z := c.portion I d
  have h0 : 0 < Y := div_pos (c.scale_pos hx j) (N_pos (c.merged I d hq).ne_zero)
  have h := c.size_range hx I d hq hb
  have hzn : exp (minLog L) ≤ N z := c.portion_lower hi d
  have he : exp c.eps ≤ N z :=
    (exp_le_exp.mpr (c.eps_one.trans (minLog_one c.large))).trans hzn
  have hxy : X ≤ Y := le_of_mul_le_mul_right
    ((mul_le_mul_of_nonneg_left he hx.le).trans h.2) (exp_pos _)
  have hlu : H ≤ N z := max_le ((div_le_iff₀' hx).mpr h.1) hzn
  have hc' : Y ≤ X*H := (div_le_iff₀' hx).mp (le_max_left _ _)
  refine ⟨⟨c.hL,hxy,hc',le_max_right _ _,hlu.trans (c.portion_top hc I d)⟩, hlu,?_⟩
  have hu : exp c.eps ≤ 3 := (exp_le_exp.mpr c.eps_one).trans (by linarith [exp_one_lt_d9])
  apply le_of_mul_le_mul_left _ hx
  exact h.2.trans ((mul_le_mul hc' hu (exp_pos _).le (h0.le.trans hc')).trans_eq (by ring))

end Columns
end
end GaussTrace

namespace GaussTrace
open GaussianChen Finset Filter DyadicChowlaOai007 DyadicChowlaOai007.TwoPointCorrelations AllScalesEPSElliott.DirectedSpectral Real GaussDisk
open scoped Classical
noncomputable section

namespace Columns
variable {L : ℝ} (c : Columns L)

def fails (r v : G) : ℝ :=
  ∑ p ∈ r.primeFactors, if p ∣ v then (1:ℝ) else 0
lemma fails_nn (r v : G) : 0 ≤ fails r v :=
  sum_nonneg fun _ _ => by split <;> norm_num

lemma one_bad {r v p : G} (hp : p ∈ r.primeFactors) (hd : p ∣ v) :
    1 ≤ fails r v := by
  have h (p : G) (_ : p ∈ r.primeFactors) : 0 ≤ if p ∣ v then (1:ℝ) else 0 :=
    by split <;> norm_num
  simpa only [fails,ite_eq_left hd] using single_le_sum h hp

lemma scale_good {f g : Fn} (hf : B f) (hg : B g) {r : G} (hr : Canonical r)
    (v w : G) :
    ‖f (r*v)*g (r*w) - (extension f r * extension g r)*(f v*g w)‖ ≤
      2*(fails r v + fails r w) := by
  have h1 := fails_nn r v
  have h2 := fails_nn r w
  by_cases he : 1 ≤ fails r v + fails r w
  · apply (norm_sub_le _ _).trans
    have ha := mul_le_mul (hf.2.1 (r*v)) (hg.2.1 (r*w)) (norm_nonneg _) zero_le_one
    have hb := mul_le_mul (ext_one hf r) (ext_one hg r) (norm_nonneg _) zero_le_one
    have hc := mul_le_mul (hf.2.1 v) (hg.2.1 w) (norm_nonneg _) zero_le_one
    have hd := mul_le_mul hb hc (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (by norm_num)
    simp only [norm_mul]
    linarith
  have hv : ∀ p ∈ r.primeFactors, ¬p ∣ v :=
    fun p hp hd => he ((one_bad hp hd).trans (le_add_of_nonneg_right h2))
  have hw : ∀ p ∈ r.primeFactors, ¬p ∣ w :=
    fun p hp hd => he ((one_bad hp hd).trans (le_add_of_nonneg_left h1))
  rw [mult_ext hf hr hv,mult_ext hg hr hw,mul_mul_mul_comm (extension f r) (f v),
    sub_self,norm_zero]
  positivity

lemma coset_fail (hc : c.Regular) {r : G} (hsub : r.primeFactors ⊆ c.pool ∪ c.pads)
    (hcard : (r.primeFactors.card:ℝ) ≤ 101*log L)
    {Y : ℝ} (hy : exp L ≤ Y) (m β x : G) :
    ∑ v ∈ coset Y m β, fails r (v+x) ≤ 4747 * Y * gain L (-99) := by
  have hy0 := (exp_pos _).le.trans hy
  have hp := gain_pos L (-100)
  unfold fails
  rw [sum_comm]
  have hb (p) (h : p ∈ r.primeFactors) :
      (∑ v ∈ coset Y m β, if p ∣ v+x then (1:ℝ) else 0) ≤ 47*(Y*gain L (-100)) := by
    have hn := (prime_of_mem_primeFactors h).ne_zero
    have hlo := exp_le_exp.mpr (hc.low p (hsub h))
    rw [exp_log (N_pos hn)] at hlo
    have hi : Y / N p ≤ Y*gain L (-100) := by
      rw [gain,neg_mul,exp_neg,div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left (inv_anti₀ (exp_pos _) hlo) hy0
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
    have h₁ := (one_le_div (N_pos hn)).mpr ((c.upper (hsub h)).trans hy)
    apply le_trans _ (coset_le hy0 hn (-x) (h₁.trans hi) hi)
    apply Nat.cast_le.mpr
    apply card_le_card
    intro v hv
    obtain ⟨hv,he⟩ := mem_filter.mp hv
    exact mem_coset.mpr ⟨(mem_coset.mp hv).1, by rwa [sub_neg_eq_add]⟩
  apply (sum_le_sum hb).trans
  rw [sum_const,nsmul_eq_mul]
  have he := hcard.trans (mul_le_mul_of_nonneg_left (log_le_self c.positive.le) (by norm_num))
  apply (mul_le_mul_of_nonneg_right he (by positivity : 0 ≤ 47*(Y*gain L (-100)))).trans
  rw [show (-99:ℝ)=1+(-100) by norm_num,← gain_add,gain_one c.positive]
  exact le_of_eq (by ring)

end Columns
end
end GaussTrace

namespace GaussTrace
open GaussianChen Finset Filter DyadicChowlaOai007 DyadicChowlaOai007.TwoPointCorrelations AllScalesEPSElliott.DirectedSpectral Real GaussDisk
open scoped Classical
noncomputable section

namespace Columns
variable {L : ℝ} (c : Columns L)

lemma dilate_error (hc : c.Regular) {f g : Fn} (hf : B f) (hg : B g)
    {r : G} (hr : Canonical r) (hs : r.primeFactors ⊆ c.pool ∪ c.pads)
    (hcard : (r.primeFactors.card:ℝ) ≤ 101*log L)
    {Y : ℝ} (hy : exp L ≤ Y) (z k m β : G) :
    ‖dilated Y f g r z k m β - (extension f r * extension g r) *
      (corr Y f g (k*z) m (β*z)/(Y:ℂ))‖ ≤ 18988 * gain L (-99) := by
  have hy0 := (exp_pos _).trans_le hy
  rw [dilated,corr,← mul_div_assoc,← sub_div,norm_div,
    Complex.norm_real,Real.norm_of_nonneg hy0.le,div_le_iff₀ hy0,mul_sum,← sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  apply (sum_le_sum (fun v _ => scale_good hf hg hr v (v+k*z))).trans
  rw [← mul_sum,sum_add_distrib]
  have h1 := c.coset_fail hc hs hcard hy m (β*z) 0
  simp only [add_zero] at h1
  have h2 := c.coset_fail hc hs hcard hy m (β*z) (k*z)
  linarith only [h1,h2]

def fitTerm (I : ℕ) (Y : ℝ) (f g : Fn) (r z q k m β : G) :=
  ((-1:ℂ)^I * ↑(actualPaddingCoefficient q / (N r * N z))) *
    ((rprod (ratio f g) r:ℂ) * phase f g z * (corr Y f g (k*z) m (β*z)/(Y:ℂ)))

def fitAt (X : ℝ) (f g : Fn) (k m β : G) (I : c.Choices) (j : ℤ) (d : c.Label) (q : G) :=
  fitTerm I.card (rescale (c.scale X j) (q*c.rest I d))
    f g (q*c.rest I d) (c.portion I d) q k m β

lemma factor_error (hc : c.Regular) {f g : Fn} (hf : B f) (hg : B g)
    {X : ℝ} (hx : exp (L^200000) ≤ X) (k m β : G) (I : c.Choices)
    (d : c.Label) {q : G} (hq : q ∈ c.Q) {j : ℤ} (hb : c.binOf (c.tuple d) q = j) :
    ‖c.rawAt X f g k m β I j d q - c.fitAt X f g k m β I j d q‖ ≤
      charge q (c.tuple d) * (18988 * gain L (-99)) := by
  let r := q*c.rest I d
  let z := c.portion I d
  have hr := c.merged I d hq
  have hnorm : N r*N z = N q * N (c.tuple d) := by
    rw [← N_mul,c.link,N_mul]
  have hv := c.dilate_error hc hf hg hr (c.merged_sub I d hq)
    (c.merged_size I d hq) (c.size_min hx I d hq hb) z k m β
  rw [rawAt,fitAt,rawTerm,fitTerm,← phase_factor hr.ne_zero (c.portion_ne I d)
    (c.together I d hq) f g,mul_assoc (phase f g _),← mul_sub,← mul_sub,norm_mul,
    norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul,Complex.norm_real,
    Real.norm_eq_abs,hnorm,← charge,abs_of_nonneg (charge_nn q (c.tuple d))]
  apply mul_le_mul_of_nonneg_left _ (charge_nn _ _)
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (phase_le _ _ _)).trans hv

end Columns
end
end GaussTrace

namespace GaussTrace
open GaussianChen Finset Filter DyadicChowlaOai007 DyadicChowlaOai007.TwoPointCorrelations AllScalesEPSElliott.DirectedSpectral Real GaussDisk
open scoped Classical
noncomputable section

namespace Columns
variable {L : ℝ} (c : Columns L)

lemma pad_charge : ∑ q ∈ c.Q, actualPaddingCoefficient q / N q ≤ c.S := by
  rw [S,← qmass_total c.pads_prime]
  exact sum_le_sum_of_subset_of_nonneg c.Q_sub
    (fun _ _ _ => div_nonneg (actualPaddingCoefficient_nonneg _) (N_nn _))

lemma total_charge : (∑ d : c.Label, ∑ q ∈ c.Q, charge q (c.tuple d)) ≤ c.S*c.V := by
  rw [← c.tuple_mass,mul_sum]
  apply sum_le_sum
  intro d _
  rw [show (∑ q ∈ c.Q, charge q (c.tuple d)) =
      (∑ q ∈ c.Q, actualPaddingCoefficient q / N q) * (N (c.tuple d))⁻¹ by
    rw [sum_mul]; simp only [charge,← div_eq_mul_inv,div_div]]
  exact mul_le_mul_of_nonneg_right c.pad_charge (inv_nonneg.mpr (N_nn _))

lemma sum_gather (F G' : ℤ → c.Label → G → ℂ) {C : ℝ} (hC : 0 ≤ C)
    (he : ∀ j ∈ c.bins, ∀ d : c.Label, ∀ q ∈ c.Q, c.binOf (c.tuple d) q = j →
      ‖F j d q - G' j d q‖ ≤ charge q (c.tuple d) * C) :
    ‖c.gather F - c.gather G'‖ ≤ c.S*c.V*C := by
  let W : ℤ → G → G → ℝ := fun _ d q => charge q d * C
  apply le_trans (b:=∑ j ∈ c.bins, ∑ d : c.Label, ∑ q ∈ c.Q,
    if c.binOf (c.tuple d) q = j then W j (c.tuple d) q else 0)
  · rw [gather,gather,← sum_sub_distrib]
    apply (norm_sum_le _ _).trans
    apply sum_le_sum
    intro j hj
    rw [← sum_sub_distrib]
    apply (norm_sum_le _ _).trans
    apply sum_le_sum
    intro d _
    rw [← sum_sub_distrib]
    apply (norm_sum_le _ _).trans
    apply sum_le_sum
    intro q hq
    split_ifs with hb
    · exact he j hj d q hq hb
    simp
  rw [c.sum_bins W]
  apply le_trans _ (mul_le_mul_of_nonneg_right c.total_charge hC)
  rw [sum_mul]
  apply sum_le_sum
  intro d _
  rw [sum_mul]
  apply sum_le_sum
  intro q _
  split
  · exact le_rfl
  exact mul_nonneg (charge_nn _ _) hC

lemma error_gather (hc : c.Regular) {f g : Fn} (hf : B f) (hg : B g)
    {X : ℝ} (hx : exp (L^200000) ≤ X) (k m β : G) (I : c.Choices) :
    ‖c.gather (c.rawAt X f g k m β I) - c.gather (c.fitAt X f g k m β I)‖ ≤
      c.S*c.V * (18988 * gain L (-99)) :=
  c.sum_gather _ _ (mul_nonneg (by norm_num) (gain_pos _ _).le)
    fun _ _ d _ hq hb => c.factor_error hc hf hg hx k m β I d hq hb
