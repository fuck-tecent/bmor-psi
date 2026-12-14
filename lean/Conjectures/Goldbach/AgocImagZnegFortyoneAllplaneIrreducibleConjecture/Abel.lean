import Mathlib

open Finset Filter Topology
noncomputable section
namespace SumEstimate

open MeasureTheory Real
open scoped Classical

variable {ι : Type*} {a b : ℝ}

def atom (x u : ℝ) : ℝ → ℝ := (Set.Ici x).indicator (fun t => u / t^2)

theorem nz {t : ℝ} (ha : 0 < a) (hab : a ≤ b) (ht : t ∈ Set.uIcc a b) : t ≠ 0 := by
  rw [Set.uIcc_of_le hab] at ht
  exact (ha.trans_le ht.1).ne'

theorem cont (u : ℝ) (ha : 0 < a) (hab : a ≤ b) :
    ContinuousOn (fun t : ℝ => u / t^2) (Set.uIcc a b) :=
  continuousOn_const.div (continuousOn_id.pow 2) fun _ ht => pow_ne_zero 2 (nz ha hab ht)

theorem int_atom (x u : ℝ) (ha : 0 < a) (hab : a ≤ b) :
    IntervalIntegrable (atom x u) volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
  exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp
    (cont u ha hab).intervalIntegrable).indicator measurableSet_Ici

theorem inv_integral (u : ℝ) (ha : 0 < a) (hab : a ≤ b) :
    (∫ t in a..b, u / t^2) = u/a-u/b := by
  have hd (t : ℝ) (ht : t ∈ Set.uIcc a b) :
      HasDerivAt (fun x : ℝ => -u * x⁻¹) (u / t^2) t := by
    convert ((hasDerivAt_id' t).inv (nz ha hab ht)).const_mul (-u) using 1
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (cont u ha hab).intervalIntegrable]
  simp only [div_eq_mul_inv]
  ring

theorem atom_integral {x : ℝ} (u : ℝ) (ha : 0 < a) (hab : a ≤ b) (hx : x ≤ b) :
    (∫ t in a..b, atom x u t) = u/(max a x)-u/b := by
  have hm := max_le hab hx
  rw [intervalIntegral.integral_of_le hab,← integral_Icc_eq_integral_Ioc,
    atom,setIntegral_indicator measurableSet_Ici,
    show Set.Icc a b ∩ Set.Ici x = Set.Icc (max a x) b by
      ext t; simp only [Set.mem_inter_iff,Set.mem_Icc,Set.mem_Ici,max_le_iff];tauto,
    integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hm]
  exact inv_integral u (ha.trans_le (le_max_left _ _)) hm

end SumEstimate
end

open Finset Filter Topology
noncomputable section
namespace SumEstimate

open MeasureTheory Real
open scoped Classical

variable {ι : Type*} {a b : ℝ}

def Nested (S : ℝ → Finset ι) (v : ι → ℝ) : Prop :=
  ∀ ⦃x y : ℝ⦄, 0 < x → x ≤ y → (S y).filter (fun i => v i ≤ x) = S x

def total (S : ℝ → Finset ι) (w : ι → ℝ) (x : ℝ) : ℝ := ∑ i ∈ S x, w i
def recip (S : ℝ → Finset ι) (v w : ι → ℝ) (x : ℝ) : ℝ :=
  ∑ i ∈ S x, w i / v i

variable {S : ℝ → Finset ι} {v : ι → ℝ}

theorem Nested.bound (hs : Nested S v) (hb : 0 < b) (i : ι) (hi : i ∈ S b) :
    v i ≤ b := by
  have h : i ∈ (S b).filter (fun j => v j ≤ b) := by rwa [hs hb le_rfl]
  exact (mem_filter.mp h).2

theorem Nested.eval (hs : Nested S v) (w : ι → ℝ) (ha : 0 < a) (hab : a ≤ b) :
    (∑ i ∈ S b, atom (v i) (w i) a) = total S w a / a^2 := by
  rw [total,← hs ha hab,sum_div,sum_filter]
  refine sum_congr rfl fun i _ => ?_
  simp only [atom,Set.indicator,Set.mem_Ici]

theorem Nested.integral (hs : Nested S v) (w : ι → ℝ) (ha : 0 < a) (hab : a ≤ b) :
    (∫ t in a..b, ∑ i ∈ S b, atom (v i) (w i) t) =
      recip S v w b - recip S v w a + total S w a / a - total S w b / b := by
  rw [intervalIntegral.integral_finsetSum
    (fun i _ => int_atom (v i) (w i) ha hab)]
  unfold recip total
  rw [← hs ha hab,sum_div,sum_div,sum_filter,sum_filter,← sum_sub_distrib,
    ← sum_add_distrib,← sum_sub_distrib]
  refine sum_congr rfl fun i hi => ?_
  rw [atom_integral _ ha hab (hs.bound (ha.trans_le hab) _ hi)]
  by_cases h : v i ≤ a
  · rw [ite_eq_left h,ite_eq_left h,max_eq_left h]
    ring
  rw [ite_eq_right h,ite_eq_right h,max_eq_right (le_of_not_ge h)]
  ring

end SumEstimate
end

open Finset Filter Topology
noncomputable section
namespace SumEstimate

open MeasureTheory Real
open scoped Classical

variable {ι : Type*} {a b : ℝ}

variable {S : ℝ → Finset ι} {v w : ι → ℝ}

theorem int_const_div (r : ℝ) (ha : 0 < a) (hab : a ≤ b) :
    (IntervalIntegrable (fun x => r/x) volume a b) ∧
      (∫ x in a..b, r/x) = r*log (b/a) := by
  constructor
  · exact (continuousOn_const.div continuousOn_id (fun _ h => nz ha hab h)).intervalIntegrable
  simp only [div_eq_mul_inv]
  rw [intervalIntegral.integral_const_mul,integral_inv (fun he => nz ha hab he rfl),div_eq_mul_inv]

theorem Nested.sandwich (hs : Nested S v) (ha : 0 < a) (hab : a ≤ b)
    {r q : ℝ} (he : ∀ x ∈ Set.Icc a b, r ≤ total S w x / x ∧ total S w x / x ≤ q) :
    r * log (b/a) ≤ recip S v w b - recip S v w a + total S w a / a - total S w b / b ∧
    recip S v w b - recip S v w a + total S w a / a - total S w b / b ≤ q * log (b/a) := by
  rw [← hs.integral w ha hab,← (int_const_div r ha hab).2,← (int_const_div q ha hab).2]
  have hi : IntervalIntegrable (fun t => ∑ i ∈ S b, atom (v i) (w i) t) volume a b := by
    simpa only [Finset.sum_fn] using IntervalIntegrable.sum (S b)
      (fun i _ => int_atom (v i) (w i) ha hab)
  constructor
  · apply intervalIntegral.integral_mono_on hab (int_const_div r ha hab).1 hi
    intro x hx
    have h := ha.trans_le hx.1
    rw [hs.eval w h hx.2,sq,div_mul_eq_div_div]
    exact div_le_div_of_nonneg_right (he x hx).1 h.le
  apply intervalIntegral.integral_mono_on hab hi (int_const_div q ha hab).1
  intro x hx
  have h := ha.trans_le hx.1
  rw [hs.eval w h hx.2,sq,div_mul_eq_div_div]
  exact div_le_div_of_nonneg_right (he x hx).2 h.le

theorem Nested.uniform (hs : Nested S v) {c : ℝ}
    (ht : Tendsto (fun x => total S w x / x) atTop (𝓝 c)) {δ : ℝ} (hd : 0 < δ) :
    ∃ A : ℝ, 2 ≤ A ∧ ∀ x y, A ≤ x → x ≤ y →
      |recip S v w y - recip S v w x - c * log (y/x)| ≤ δ * (2+log (y/x)) := by
  obtain ⟨A,hA⟩ := eventually_atTop.1 ((Metric.tendsto_nhds.mp ht) δ hd)
  refine ⟨max A 2,le_max_right _ _,fun x y hx hxy => ?_⟩
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp hx
  have hb : ∀ t ∈ Set.Icc x y, c-δ ≤ total S w t / t ∧ total S w t / t ≤ c+δ := by
    intro t ht'
    have hu := hA t (h₁.trans ht'.1)
    rw [Real.dist_eq,abs_lt] at hu
    constructor <;> linarith
  have h := hs.sandwich (by linarith : 0 < x) hxy hb
  have h₃ := hb x ⟨le_rfl,hxy⟩
  have h₄ := hb y ⟨hxy,le_rfl⟩
  rw [abs_le]
  constructor <;> linarith

end SumEstimate
end

open Finset Filter Topology
noncomputable section
namespace SumEstimate

open MeasureTheory Real
open scoped Classical

variable {ι : Type*} {a b : ℝ}

variable {S : ℝ → Finset ι} {v w : ι → ℝ} {c : ℝ}

theorem Nested.log_limit (hs : Nested S v)
    (ht : Tendsto (fun x => total S w x / x) atTop (𝓝 c)) :
    Tendsto (fun L => recip S v w (exp L) / L) atTop (𝓝 c) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨A,ha,h⟩ := hs.uniform ht (half_pos he)
  have hp : 0 < A := by linarith
  let B := max (log A) 2
  have he' : A ≤ exp B := (log_le_iff_le_exp hp).mp (le_max_left _ _)
  have hb : 2 ≤ B := le_max_right _ _
  let t := recip S v w (exp B) - c*B
  filter_upwards [eventually_ge_atTop B,eventually_gt_atTop (|t| / (ε/2))] with L hl hu
  have hl' : 0 < L := by linarith
  have h₁ := h _ _ he' (exp_le_exp.mpr hl)
  rw [log_div (exp_pos _).ne' (exp_pos _).ne',log_exp,log_exp,abs_le] at h₁
  rw [div_lt_iff₀ (half_pos he),abs_lt] at hu
  dsimp [t] at hu
  rw [Real.dist_eq,abs_lt]
  constructor
  · rw [lt_sub_iff_add_lt,lt_div_iff₀ hl']
    linarith [mul_le_mul_of_nonneg_left hb he.le]
  rw [sub_lt_iff_lt_add,div_lt_iff₀ hl']
  linarith [mul_le_mul_of_nonneg_left hb he.le]

theorem Nested.local_limit (hs : Nested S v)
    (ht : Tendsto (fun x => total S w x / x) atTop (𝓝 c))
    (ha : 0 < a) (hab : a ≤ b) :
    Tendsto (fun L => recip S v w (b*L) - recip S v w (a*L)) atTop (𝓝 (c*log (b/a))) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  have hp := log_nonneg ((one_le_div ha).mpr hab)
  let z := 2 + log (b/a)
  have hz : 0 < z := by unfold z; positivity
  obtain ⟨A,_,h⟩ := hs.uniform ht (div_pos (half_pos he) hz)
  filter_upwards [eventually_gt_atTop 0,eventually_ge_atTop (A/a)] with L hl hu
  have hx := h _ _ (show A ≤ a*L by rwa [mul_comm,← div_le_iff₀ ha])
    (mul_le_mul_of_nonneg_right hab hl.le)
  rw [mul_div_mul_right _ _ hl.ne',div_mul_cancel₀ _ hz.ne'] at hx
  rw [Real.dist_eq]
  exact hx.trans_lt (half_lt_self he)

end SumEstimate
end
