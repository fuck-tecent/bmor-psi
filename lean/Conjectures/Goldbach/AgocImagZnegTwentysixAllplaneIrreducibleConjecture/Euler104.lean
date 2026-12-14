import Mathlib
import Conjectures.Goldbach.AgocImagZnegTwentysixAllplaneIrreducibleConjecture.Class104

/- Adapted for discriminant -104 from andrewli06's proof for discriminant -164,
Goldbach commit 1473f4907f8dd76f7c09fd1cc7ca7a9f5de3ceac, Apache-2.0.
The changes here are for the six-class bound and the prime above two. -/

open Finset Filter Topology
noncomputable section
namespace Disc104

open NumberField
open scoped Classical nonZeroDivisors

open Mine41 Real

variable {B L M : ℝ} {p : Idl}

def factor (B L : ℝ) := V g (band B L)

theorem g_eq (p : Idl) (hp : p ≠ 0) : g p = 2 * exp (-ell p) := by
  rw [g,invN,exp_neg,exp_ell hp]

theorem max_g (h : p ∈ band B L) : g p ≤ 2 * exp (-B) := by
  obtain ⟨hp,hb,_⟩ := mem_band.mp h
  rw [g_eq p hp.ne_zero]
  gcongr

theorem reg (hb : 2 ≤ B) (L : ℝ) : Regular g (band B L) := by
  intro i hi
  refine ⟨(g_pos (mem_band.mp hi).1).le,(max_g hi).trans ?_⟩
  have h : 4 ≤ exp B := by
    have ht : 2*2 ≤ exp 1 * exp 1 :=
      mul_self_le_mul_self (by norm_num) (by linarith [exp_one_gt_d9])
    rw [← exp_add] at ht
    exact le_trans (by linarith : (4:ℝ) ≤ exp (1+1)) (exp_le_exp.mpr (by linarith))
  rw [exp_neg,← div_eq_mul_inv]
  exact (div_le_div_iff₀ (exp_pos B) (by norm_num : (0:ℝ) < 2)).mpr (by linarith)

theorem weights_nn (B L : ℝ) : ∀ i ∈ band B L, 0 ≤ ell i :=
  fun _ hi => (ell_pos (mem_band.mp hi).1).le

theorem band_subset {B' L' : ℝ} (hb : B ≤ B') (hl : L' ≤ L) :
    band B' L' ⊆ band B L := by
  intro p hp
  obtain ⟨pp,h₁,h₂⟩ := mem_band.mp hp
  exact mem_band.mpr ⟨pp,hb.trans_lt h₁,h₂.trans hl⟩

theorem band_empty (h : L ≤ B) : band B L = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro p hp
  have hx := mem_band.mp hp
  exact hx.2.1.not_ge (hx.2.2.trans h)

theorem factor_pos (hb : 2 ≤ B) (L : ℝ) : 0 < factor B L := (reg hb L).V_pos

theorem factor_le_one (hb : 2 ≤ B) (L : ℝ) : factor B L ≤ 1 := (reg hb L).V_le_one

theorem factor_anti (hb : 2 ≤ B) (h : M ≤ L) : factor B L ≤ factor B M :=
  (reg hb L).V_le (band_subset le_rfl h)

theorem factor_mul (h : B ≤ M) (h' : M ≤ L) :
    factor B M * factor M L = factor B L := by
  have he : band B M ∪ band M L = band B L := by
    ext p
    simp only [mem_union,mem_band]
    grind
  have hd : Disjoint (band B M) (band M L) := by
    rw [disjoint_left]
    exact fun p hp hp' => (mem_band.mp hp').2.1.not_ge (mem_band.mp hp).2.2
  unfold factor V
  rw [← prod_union hd,he]

end Disc104
end

open Finset Filter Topology
noncomputable section
namespace Disc104

open NumberField
open scoped Classical nonZeroDivisors

open Mine41 Real

variable {B L M : ℝ} {p : Idl}

theorem log_local {x : ℝ} (h : x ≤ 1/2) :
    x ≤ -log (1-x) ∧ -log (1-x) ≤ (1+2*x)*x := by
  have hp : 0 < 1-x := by linarith
  have hb := one_sub_inv_le_log_of_pos hp
  have hu : (1-x)⁻¹ ≤ 1+(1+2*x)*x := by
    rw [← one_div,div_le_iff₀ hp]
    nlinarith [mul_nonneg (sq_nonneg x) (show 0 ≤ 1 - 2*x by linarith)]
  constructor <;> linarith [log_le_sub_one_of_pos hp]

theorem log_band (hb : 2 ≤ B) (L : ℝ) {δ : ℝ} (hd : ∀ i ∈ band B L, g i ≤ δ) :
    (∑ i ∈ band B L, g i) ≤ -log (factor B L) ∧
    -log (factor B L) ≤ (1+2*δ)*(∑ i ∈ band B L, g i) := by
  rw [factor,V,log_prod (fun _ hi => ((reg hb L).pos hi).ne'),← sum_neg_distrib,mul_sum]
  have h := reg hb L
  constructor
  · exact sum_le_sum fun i hi => (log_local (h i hi).2).1
  exact sum_le_sum fun i hi => (log_local (h i hi).2).2.trans
    (mul_le_mul_of_nonneg_right (by linarith [hd i hi]) (h i hi).1)

theorem g_band {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    Tendsto (fun L => ∑ p ∈ band (a*L) (b*L), g p) atTop (𝓝 (2*log (b/a))) := by
  simpa only [g,mul_sum] using (prime_band ha hab).const_mul 2

theorem shrink {a : ℝ} (ha : 0 < a) :
    Tendsto (fun L : ℝ => 2*exp (-(a*L))) atTop (𝓝 0) := by
  simpa only [mul_zero,Function.comp_def,id_eq] using
    (tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop ha)).const_mul 2

theorem log_band_limit {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    Tendsto (fun L => -log (factor (a*L) (b*L))) atTop (𝓝 (2*log (b/a))) := by
  have h := g_band ha hab
  have ht := (((shrink ha).const_mul 2).const_add 1).mul h
  rw [mul_zero,add_zero,one_mul] at ht
  have he := (tendsto_id.const_mul_atTop ha).eventually (eventually_ge_atTop (2:ℝ))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' h ht
  · exact he.mono fun L hl => (log_band hl (b*L) (fun i hi => max_g hi)).1
  exact he.mono fun L hl => (log_band hl (b*L) (fun i hi => max_g hi)).2

end Disc104
end

open Finset Filter Topology
noncomputable section
namespace Disc104

open NumberField
open scoped Classical nonZeroDivisors

open Mine41 Real

variable {B L M : ℝ} {p : Idl}

theorem factor_empty (h : L ≤ B) : factor B L = 1 := by
  rw [factor,band_empty h,V,prod_empty]

theorem inv_factor_limit {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    Tendsto (fun L => (factor (a*L) (b*L))⁻¹) atTop (𝓝 ((b/a)^2)) := by
  have ht := Real.continuous_exp.continuousAt.tendsto.comp (log_band_limit ha hab)
  simp only [Function.comp_def] at ht
  rw [two_mul,exp_add,exp_log (div_pos (ha.trans_le hab) ha),← sq] at ht
  apply ht.congr'
  filter_upwards [(tendsto_id.const_mul_atTop ha).eventually
    (eventually_ge_atTop (2:ℝ))] with L hl
  change 2 ≤ a*L at hl
  rw [exp_neg,exp_log (factor_pos hl (b*L))]

theorem ratio_limit (hb : 2 ≤ B) {a : ℝ} (ha : 0 < a) (ha' : a ≤ 1) :
    Tendsto (fun L => factor B (a*L) / factor B L) atTop (𝓝 ((1/a)^2)) := by
  apply (inv_factor_limit ha ha').congr'
  filter_upwards [(tendsto_id.const_mul_atTop ha).eventually
    (eventually_ge_atTop B),eventually_ge_atTop (0:ℝ)] with L hl hv
  have hx : a*L ≤ L := mul_le_of_le_one_left hv ha'
  rw [one_mul,← factor_mul (show B ≤ a*L from hl) hx,
    div_mul_eq_div_div,div_self (factor_pos hb _).ne',one_div]

theorem step_threshold :
    ∀ᶠ B in atTop, ∀ M L, 5/6*L ≤ M → M ≤ L → factor B M ≤ 3/2*factor B L := by
  have ht := inv_factor_limit (by norm_num : (0:ℝ) < 5/6) (by norm_num : (5:ℝ)/6 ≤ 1)
  obtain ⟨y,hy⟩ := eventually_atTop.1 (ht.eventually_lt_const (by norm_num :
    ((1:ℝ)/(5/6))^2 < 3/2))
  filter_upwards [eventually_ge_atTop y,eventually_ge_atTop (3:ℝ)] with B hb hb'
  intro M L h₁ h₂
  by_cases h : L ≤ B
  · rw [factor_empty (h₂.trans h),factor_empty h]
    norm_num
  have hu := hy L (by linarith)
  rw [one_mul,← one_div,div_lt_iff₀ (factor_pos (by linarith) L)] at hu
  by_cases hm : B ≤ M
  · have hcmp : factor (5/6*L) L ≤ factor M L :=
      (reg (by linarith : 2 ≤ 5/6*L) L).V_le (band_subset h₁ le_rfl)
    rw [← factor_mul hm h₂]
    have hstep : 1 ≤ 3/2 * factor M L := by linarith
    have hp := factor_pos (by linarith : 2 ≤ B) M
    linarith [mul_le_mul_of_nonneg_left hstep hp.le]
  have hcmp : factor (5/6*L) L ≤ factor B L :=
    (reg (by linarith : 2 ≤ 5/6*L) L).V_le (band_subset (by linarith) le_rfl)
  rw [factor_empty (le_of_not_ge hm)]
  linarith

end Disc104
end

open Finset Filter Topology
noncomputable section
namespace Disc104

open NumberField
open scoped Classical nonZeroDivisors

open Mine41 Real

variable {B L M : ℝ} {p : Idl}

theorem weighted_band (B : ℝ) :
    ∀ᶠ L in atTop, (∑ p ∈ band B L, ell p * g p) ≤ 201/100*L := by
  filter_upwards [prime_weighted.eventually_lt_const
    (by norm_num : (1:ℝ) < 201/200),eventually_gt_atTop (0:ℝ)] with L h hp
  rw [div_lt_iff₀ hp] at h
  calc
    _ ≤ ∑ p ∈ primes L, ell p * g p := by
      refine sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun p hm _ => ?_
      have hq := (mem_primes.mp hm).1
      exact mul_nonneg (ell_pos hq).le (g_pos hq).le
    _ = 2 * ∑ p ∈ primes L, ell p * invN p := by
      rw [mul_sum]
      exact sum_congr rfl fun p _ => mul_left_comm _ _ _
    _ ≤ _ := by linarith

theorem weighted_all :
    ∀ᶠ B in atTop, ∀ L, (∑ p ∈ band B L, ell p * g p) ≤ 201/100 * max L 0 := by
  obtain ⟨X,hx⟩ := eventually_atTop.1 (weighted_band 2)
  filter_upwards [eventually_ge_atTop X,eventually_ge_atTop (2:ℝ)] with B hb hb'
  intro L
  by_cases h : L ≤ B
  · rw [band_empty h,sum_empty]
    positivity
  refine le_trans ?_ ((hx L (by linarith)).trans
    (mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num)))
  exact sum_le_sum_of_subset_of_nonneg (band_subset hb' le_rfl) fun p hp _ =>
    mul_nonneg (weights_nn _ _ p hp) (reg le_rfl L p hp).1

theorem factor_growth (hb : 100000 ≤ B) :
    ∀ᶠ L in atTop, -log (factor B L) ≤ L / 20000 := by
  filter_upwards [weighted_band B,eventually_ge_atTop (0:ℝ)] with L h hp
  have h₂ : 2 ≤ B := by linarith
  have he := (log_band h₂ L (fun i hi => (reg h₂ L i hi).2)).2
  have hx : 100000 * (∑ i ∈ band B L, g i) ≤ ∑ i ∈ band B L, ell i * g i := by
    rw [mul_sum]
    exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_right
      (hb.trans (mem_band.mp hi).2.1.le) (reg h₂ L i hi).1
  linarith

end Disc104
end

open Finset Filter Topology
noncomputable section
namespace Disc104

open NumberField
open scoped Classical nonZeroDivisors

open Mine41 Real

variable {B L M : ℝ} {p : Idl}

theorem remainder (hb : 100000 ≤ B) :
    ∀ᶠ L in atTop, precision L * (factor B L)⁻¹^10 ≤ 1/10000 * factor B L := by
  filter_upwards [factor_growth hb,eventually_ge_atTop (100000:ℝ)] with L hl hx
  have hp := factor_pos (by linarith : 2 ≤ B) L
  apply (mul_le_mul_iff_left₀ (inv_pos.mpr hp)).mp
  rw [mul_assoc, mul_assoc (1/10000:ℝ),mul_inv_cancel₀ hp.ne',mul_one,← pow_succ]
  have eq : (factor B L)⁻¹ = exp (-log (factor B L)) := by
    rw [exp_neg, exp_log hp]
  rw [eq,← exp_nat_mul,precision,← exp_add]
  apply le_trans (exp_le_exp.mpr (show -L/200 + (10+1:ℕ)* -log (factor B L) ≤ -(10:ℝ) by
    push_cast; linarith))
  rw [exp_neg,← one_div]
  apply one_div_le_one_div_of_le (by norm_num)
  rw [show (10:ℝ) = (10:ℕ)*1 by norm_num,exp_nat_mul]
  have h := pow_le_pow_left₀ (by norm_num) (by linarith [exp_one_gt_d9] : (2.7:ℝ) ≤ exp 1) 10
  linarith

theorem sub_remainder (hb : 2 ≤ B) (M : ℝ) (hm : M ≤ L)
    (he : precision L * (factor B L)⁻¹^10 ≤ 1/10000 * factor B L) :
    precision L * (factor B M)⁻¹^10 ≤ 1/10000 * factor B L := by
  have h := one_div_le_one_div_of_le (factor_pos hb L) (factor_anti hb hm)
  simp only [one_div] at h
  exact le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (inv_nonneg.mpr (factor_pos hb M).le) h _) (exp_pos _).le) he

theorem total_remainder (hb : 2 ≤ B)
    (he : precision L * (factor B L)⁻¹^10 ≤ 1/10000 * factor B L) :
    precision L ≤ 1/10000 * factor B L := by
  have hv : 1 ≤ (factor B L)⁻¹ := by
    rw [← one_div,le_div_iff₀ (factor_pos hb L),one_mul]
    exact factor_le_one hb L
  exact (le_mul_of_one_le_right (exp_pos _).le (one_le_pow₀ hv (n := 10))).trans he

end Disc104
end
