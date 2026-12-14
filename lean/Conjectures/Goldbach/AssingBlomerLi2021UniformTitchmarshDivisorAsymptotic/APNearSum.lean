import Conjectures.Goldbach.AssingBlomerLi2021UniformTitchmarshDivisorAsymptotic.APLow
import Conjectures.Goldbach.AssingBlomerLi2021UniformTitchmarshDivisorAsymptotic.APRanges

/-! Summing the error incurred by the low-conductor projection. -/
noncomputable section
open Finset Filter
open scoped Classical
namespace TDAP

def projected (a : ℤ) (q y x : ℕ) : ℝ :=
  ∑ t ∈ Ioc y x, ArithmeticFunction.vonMangoldt t * ker (Z x) a q t

def ProjectedBound : Prop :=
  ∀ᶠ x : ℕ in atTop, ∀ a : ℤ, ∀ c b y u v : ℕ, Basic x a c b → y ≤ x →
    (v:ℝ) ≤ Real.sqrt x * L x ^ 500 →
    |∑ q ∈ (mods a c b u v).filter (Near x), projected a q y x| ≤ (x:ℝ) / L x ^ 200

def IntegerBound : Prop :=
  ∀ᶠ x : ℕ in atTop, ∀ a : ℤ, ∀ c b y u v : ℕ, Basic x a c b → y ≤ x →
    (v:ℝ) ≤ Real.sqrt x * L x ^ 500 →
    |∑ q ∈ mods a c b u v, original a q y x| ≤ (x:ℝ) / L x ^ 100

theorem sqrt_le_X {x : ℕ} (hx : 1 ≤ x) : Real.sqrt x * L x ^ 500 ≤ (x:ℝ) := by
  have h : 1 ≤ (x:ℝ) := by exact_mod_cast hx
  rw [Real.sqrt_eq_rpow, l_pow, ← Real.rpow_add (by positivity : (0:ℝ) < x)]
  exact (Real.rpow_le_rpow_of_exponent_le h
    (show (1:ℝ)/2 + 0.0000000001 * (500:ℕ) ≤ 1 by norm_num)).trans_eq (Real.rpow_one _)

private theorem sum_bound {s : Finset ℕ} {f : ℕ → ℝ} {r w : ℝ}
    (hw : 0 ≤ w) (hr : 0 ≤ r)
    (hb : ∀ q ∈ s, 1 ≤ q ∧ (q:ℝ) ≤ r ∧ |f q| ≤ w) :
    |∑ q ∈ s, f q| ≤ r * w := by
  have hs : s ⊆ Icc 1 ⌊r⌋₊ := fun q hq =>
    mem_Icc.mpr ⟨(hb q hq).1, Nat.le_floor (hb q hq).2.1⟩
  have hcard : (s.card:ℝ) ≤ r :=
    (Nat.cast_le.mpr ((card_le_card hs).trans (show (Icc 1 ⌊r⌋₊).card ≤ ⌊r⌋₊ by
      rw [Nat.card_Icc]; omega))).trans (Nat.floor_le hr)
  calc
    _ ≤ ∑ q ∈ s, |f q| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _q ∈ s, w := sum_le_sum fun q hq => (hb q hq).2.2
    _ = (s.card:ℝ) * w := by rw [sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right hcard hw

theorem integer_of_projected (h : ProjectedBound) : IntegerBound := by
  filter_upwards [h, Low.ker_bound, Low.original_bound, tendsto_L.eventually_ge_atTop 3]
    with x hh hk ho hl
  intro a c b y u v hb hy hv
  have hx : 1 ≤ x := le_trans (by decide) hb.hx
  have hl1 : 1 ≤ L x := one_le_L hx
  have hr := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) x)
  have hqv (q : ℕ) (hq : q ∈ mods a c b u v) : (q:ℝ) ≤ Real.sqrt x * L x ^ 500 :=
    (Nat.cast_le.mpr (mem_Icc.mp (mem_filter.mp hq).1).2).trans hv
  have hqx (q : ℕ) (hq : q ∈ mods a c b u v) : q ≤ x :=
    Nat.cast_le.mp ((hqv q hq).trans (sqrt_le_X hx))
  let S := mods a c b u v
  let T := S.filter (Near x)
  let W := S.filter (fun q => ¬ Near x q)
  have h₁ : |∑ q ∈ W, original a q y x| ≤ (x:ℝ) / L x ^ 200 := by
    calc
      _ ≤ Real.sqrt x / L x ^ 500 * (Real.sqrt x * L x ^ 30) := by
        refine sum_bound (by positivity) (by positivity) ?_
        intro q hq
        obtain ⟨hm,hn⟩ := mem_filter.mp hq
        obtain ⟨hp,hc,_⟩ := (mem_filter.mp hm).2
        exact ⟨hp, le_of_not_ge (fun hlq => hn ⟨hlq,hqv q hm⟩), ho a q y hy hp (hqx q hm) hc⟩
      _ ≤ _ := by
        rw [div_mul_eq_mul_div, ← mul_assoc, ← sq, hr]
        apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
        rw [mul_assoc, ← pow_add]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hl1 (by decide)) (by positivity)
  have h₂ : |(∑ q ∈ T, original a q y x) - ∑ q ∈ T, projected a q y x| ≤
      (x:ℝ) / L x ^ 200 := by
    rw [← sum_sub_distrib]
    calc
      _ ≤ Real.sqrt x * L x ^ 500 * L x ^ 11000 := by
        refine sum_bound (by positivity) (by positivity) ?_
        intro q hq
        obtain ⟨hm,hn⟩ := mem_filter.mp hq
        obtain ⟨hp,hc,_⟩ := (mem_filter.mp hm).2
        exact ⟨hp, hqv q hm, hk a q y hy hp (hqx q hm) hc hn⟩
      _ ≤ _ := by
        apply (le_div_iff₀ (by positivity)).mpr
        rw [mul_assoc, mul_assoc, ← pow_add, ← pow_add]
        have hz : L x ^ (500 + (11000 + 200)) ≤ Real.sqrt x := by
          rw [l_pow, Real.sqrt_eq_rpow]
          exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hx) (by norm_num)
        exact (mul_le_mul_of_nonneg_left hz (Real.sqrt_nonneg _)).trans_eq
          ((sq _).symm.trans hr)
  have h₃ : |∑ q ∈ T, projected a q y x| ≤ (x:ℝ) / L x ^ 200 := hh a c b y u v hb hy hv
  rw [← sum_filter_add_sum_filter_not (mods a c b u v) (Near x)]
  apply (abs_add_le _ _).trans
  calc
    _ ≤ 3 * ((x:ℝ) / L x ^ 200) := by
      have hp := abs_sub_le (∑ q ∈ T, original a q y x) (∑ q ∈ T, projected a q y x) (0:ℝ)
      simp only [sub_zero] at hp
      change |∑ q ∈ T, original a q y x| + |∑ q ∈ W, original a q y x| ≤ _
      linarith only [hp, h₁, h₂, h₃]
    _ ≤ _ := by
      rw [← mul_div_assoc]
      apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
      rw [mul_comm 3, mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact (mul_le_mul_of_nonneg_right hl (by positivity)).trans
        ((pow_succ' (L x) 100).symm.le.trans (pow_le_pow_right₀ hl1 (by decide)))

end TDAP
