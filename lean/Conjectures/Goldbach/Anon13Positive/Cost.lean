import Conjectures.Goldbach.Anon13Positive.Estimate
import Conjectures.Goldbach.Anon13Zeros.OrbitIndex

namespace APos
open OAI.NumberTheory.EffectiveVojta.Transfer.StandardArithmetic
open OAI.NumberTheory.Transcendence.Arith (height height_eq Place)
open OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian (step)
open Height NumberField Finset

variable {K : Type} [Field K] [NumberField K]

theorem eval_le_mean (v : Place K) {B : ℕ} (hB : Module.finrank ℚ K ≤ B)
    (a : Cost K) (ha : 0 ≤ a) : a v ≤ B * mean a := by
  have hl : v.weight * a v ≤ mean a := by
    classical
    let S := insert v a.support
    have hs : Function.support (fun w => w.weight * a w) ⊆ (S : Set (Place K)) := by
      intro w hw
      apply mem_insert_of_mem
      exact Finsupp.mem_support_iff.mpr (fun h => hw (by simp [h]))
    rw [mean, finsum_eq_sum_of_support_subset _ hs]
    exact single_le_sum (f := fun w => w.weight * a w)
      (fun w _ => mul_nonneg w.weight_pos.le (ha w)) (mem_insert_self ..)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg B))
  rw [← mul_assoc]
  apply le_mul_of_one_le_left (ha v)
  have hr : 0 < (Module.finrank ℚ K : ℝ) := by exact_mod_cast Module.finrank_pos
  rw [Place.weight, ← mul_div_assoc, le_div_iff₀ hr, one_mul]
  exact (Nat.cast_le.mpr hB).trans (le_mul_of_one_le_right (Nat.cast_nonneg B)
    (by exact_mod_cast (show 1 ≤ v.deg from v.deg_pos)))

private theorem hit_ratio {a b x y : K} (ha : a ≠ 0) (hb : b ≠ 0) (hx : x ≠ 0) (hy : y ≠ 0)
    (n : ℕ) :
    hit ((a * x ^ n) / (b * y ^ n)) ≤ |logAbs a| + |logAbs x| + |logAbs b| + |logAbs y| := by
  intro v
  let f := fun t : K => Real.log (v.abv t)
  change (if f ((a*x^n)/(b*y^n)) = 0 then 0 else step v) ≤
    |f a| + |f x| + |f b| + |f y|
  split
  · positivity
  rename_i h
  by_cases h1 : f a = 0
  · by_cases h2 : f x = 0
    · by_cases h3 : f b = 0
      · by_cases h4 : f y = 0
        · exfalso
          apply h
          unfold f at *
          have hpa := v.abv.pos ha
          have hpb := v.abv.pos hb
          have hpx := v.abv.pos hx
          have hpy := v.abv.pos hy
          rw [map_div₀,map_mul,map_mul,map_pow,map_pow,
            Real.log_div (by positivity) (by positivity),
            Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),
            Real.log_pow,Real.log_pow,h1,h2,h3,h4]
          ring
        · exact (step_le v y h4).trans (le_add_of_nonneg_left (by positivity))
      · exact (step_le v b h3).trans (by linarith [abs_nonneg (f a),abs_nonneg (f x),abs_nonneg (f y)])
    · exact (step_le v x h2).trans (by linarith [abs_nonneg (f a),abs_nonneg (f b),abs_nonneg (f y)])
  · exact (step_le v a h1).trans (by linarith [abs_nonneg (f b),abs_nonneg (f x),abs_nonneg (f y)])

theorem ratio_bounds {D n : ℕ} (hn : 1 ≤ n) {a b x y : K}
    (ha : a ≠ 0) (hb : b ≠ 0) (hx : x ≠ 0) (hy : y ≠ 0)
    (ha' : logHeight₁ a ≤ D) (hb' : logHeight₁ b ≤ D)
    (hx' : logHeight₁ x ≤ D) (hy' : logHeight₁ y ≤ D) :
    let t := (a * x ^ n) / (b * y ^ n)
    mean (hit t) ≤ 8 * D ∧ height t ≤ 8 * D * n := by
  have hr : (1:ℝ) ≤ Module.finrank ℚ K := by
    exact_mod_cast (show 1 ≤ Module.finrank ℚ K from Module.finrank_pos)
  have hh (z : K) (hz : logHeight₁ z ≤ D) : height z ≤ D := by
    rw [height_eq]
    exact (div_le_self (zero_le_logHeight₁ _) hr).trans hz
  constructor
  · have h := mean_mono (hit_ratio ha hb hx hy n)
    simp only [mean_add,mean_abs_logAbs] at h
    exact h.trans (by linarith [hh a ha',hh b hb',hh x hx',hh y hy'])
  · rw [height_eq]
    refine (div_le_self (zero_le_logHeight₁ _) hr).trans ?_
    rw [div_eq_mul_inv]
    refine (logHeight₁_mul_le ..).trans ?_
    rw [logHeight₁_inv]
    refine (add_le_add (logHeight₁_mul_le ..) (logHeight₁_mul_le ..)).trans ?_
    rw [logHeight₁_pow, logHeight₁_pow]
    have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
    nlinarith only [ha', hb', mul_le_mul_of_nonneg_left hx' (Nat.cast_nonneg (α:=ℝ) n),
      mul_le_mul_of_nonneg_left hy' (Nat.cast_nonneg (α:=ℝ) n),
      le_mul_of_one_le_right (Nat.cast_nonneg (α:=ℝ) D) hn', Nat.cast_nonneg (α:=ℝ) D]
end APos
