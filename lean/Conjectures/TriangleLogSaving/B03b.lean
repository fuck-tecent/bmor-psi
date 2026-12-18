import Conjectures.TriangleLogSaving.B03b.PrimeGap186Data
import Mathlib

section
namespace TriangleB

open Finset

theorem inversion (N : ℕ) (hN : 1 ≤ N) (f : ℕ → ℝ) :
    (∑ k ∈ Icc 1 N, ∑ j ∈ Icc 1 N with k*j ≤ N,
      (ArithmeticFunction.moebius j : ℝ) * f (k*j)) = f 1 := by
  let T := ((Icc 1 N) ×ˢ (Icc 1 N)).filter fun v => v.1 * v.2 ≤ N
  let F := fun v : ℕ × ℕ => (ArithmeticFunction.moebius v.2 : ℝ) * f (v.1*v.2)
  let key := fun v : ℕ × ℕ => v.1 * v.2
  have hm : ∀ v ∈ T, key v ∈ Icc 1 N := by
    intro v hv
    obtain ⟨hv,hb⟩ := mem_filter.mp hv
    obtain ⟨ha,hc⟩ := mem_product.mp hv
    exact mem_Icc.mpr ⟨Nat.mul_pos (mem_Icc.mp ha).1 (mem_Icc.mp hc).1, hb⟩
  have hf (n : ℕ) (hn : n ∈ Icc 1 N) :
      T.filter (fun v => key v = n) = n.divisorsAntidiagonal := by
    obtain ⟨hn,hn'⟩ := mem_Icc.mp hn
    ext v
    rw [mem_filter, Nat.mem_divisorsAntidiagonal]
    refine ⟨fun h => ⟨h.2, by omega⟩, ?_⟩
    rintro ⟨he, hne⟩
    have ha : 0 < v.1 := Nat.pos_of_ne_zero (fun h => hne (by rw [← he, h, zero_mul]))
    have hb : 0 < v.2 := Nat.pos_of_ne_zero (fun h => hne (by rw [← he, h, mul_zero]))
    have hbound := he.le.trans hn'
    exact ⟨mem_filter.mpr ⟨mem_product.mpr
      ⟨mem_Icc.mpr ⟨ha,(Nat.le_mul_of_pos_right _ hb).trans hbound⟩,
       mem_Icc.mpr ⟨hb,(Nat.le_mul_of_pos_left _ ha).trans hbound⟩⟩, hbound⟩, he⟩
  calc
    _ = ∑ v ∈ T, F v := by simp only [T, F, sum_filter, sum_product]
    _ = ∑ n ∈ Icc 1 N, ∑ v ∈ T with key v = n, F v :=
      (sum_fiberwise_of_maps_to hm F).symm
    _ = ∑ n ∈ Icc 1 N, if n = 1 then f n else 0 := by
      refine sum_congr rfl (fun n hn => ?_)
      rw [hf n hn]
      calc
        _ = ∑ v ∈ n.divisorsAntidiagonal, (ArithmeticFunction.moebius v.2 : ℝ) * f n := by
          refine sum_congr rfl (fun v hv => ?_)
          simp only [F, (Nat.mem_divisorsAntidiagonal.mp hv).1]
        _ = _ := by
          rw [← sum_mul,
            Nat.sum_divisorsAntidiagonal' (fun _ j => (ArithmeticFunction.moebius j : ℝ))]
          change (∑ j ∈ n.divisors, (ArithmeticFunction.moebius : ArithmeticFunction ℝ) j) *
            f n = _
          rw [← ArithmeticFunction.coe_mul_zeta_apply,
            ArithmeticFunction.coe_moebius_mul_coe_zeta, ArithmeticFunction.one_apply]
          split <;> simp
    _ = f 1 := by rw [sum_ite_eq',ite_eq_left (mem_Icc.mpr ⟨le_rfl,hN⟩)]

theorem log_one {x : ℝ} (hx : 2 ≤ x) : 1 ≤ Real.logb 2 x := by
  rw [Real.le_logb_iff_rpow_le (by norm_num) (by linarith), Real.rpow_one]
  exact hx

theorem root_log {x : ℝ} (hx : 2 ≤ x) (k : ℕ) :
    Real.logb 2 (x ^ (1 / (k:ℝ))) = Real.logb 2 x / k := by
  rw [Real.logb, Real.log_rpow (by linarith : 0 < x), Real.logb]
  ring

theorem root_ge_two {x : ℝ} (hx : 2 ≤ x) {k : ℕ} (hk : k ∈ Icc 1 ⌊Real.logb 2 x⌋₊) :
    2 ≤ x ^ (1 / (k:ℝ)) := by
  have hpx : 0 < x := by linarith
  obtain ⟨hk,hk'⟩ := mem_Icc.mp hk
  have hk0 : 0 < (k:ℝ) := by exact_mod_cast (show 0 < k from hk)
  have h : 1 ≤ Real.logb 2 (x ^ (1 / (k:ℝ))) := by
    rw [root_log hx k,le_div_iff₀ hk0, one_mul]
    exact (Nat.le_floor_iff (show 0 ≤ Real.logb 2 x by linarith [log_one hx])).mp hk'
  rw [Real.le_logb_iff_rpow_le (by norm_num) (by positivity),Real.rpow_one] at h
  exact h

theorem cutoff {x : ℝ} (hx : 2 ≤ x) {k : ℕ} (hk : k ∈ Icc 1 ⌊Real.logb 2 x⌋₊) :
    Icc 1 ⌊Real.logb 2 (x ^ (1 / (k:ℝ)))⌋₊ =
      (Icc 1 ⌊Real.logb 2 x⌋₊).filter fun j => k*j ≤ ⌊Real.logb 2 x⌋₊ := by
  have hu : 0 ≤ Real.logb 2 x := by linarith [log_one hx]
  have hkn : 0 < k := (mem_Icc.mp hk).1
  have hk0 : 0 < (k:ℝ) := by exact_mod_cast hkn
  ext j
  rw [mem_Icc, root_log hx k, Nat.le_floor_iff (by positivity), le_div_iff₀ hk0,
    mul_comm, ← Nat.cast_mul, ← Nat.le_floor_iff hu, mem_filter, mem_Icc]
  exact ⟨fun h => ⟨⟨h.1, (Nat.le_mul_of_pos_left _ hkn).trans h.2⟩, h.2⟩,
    fun h => ⟨h.1.1, h.2⟩⟩

end TriangleB
end

section
namespace TriangleB

open Finset

theorem recover (PiN Ftilde : ℝ → ℝ)
    (hf : ∀ x : ℝ, 2 ≤ x →
      Ftilde x = ∑ k ∈ Icc 1 ⌊Real.logb 2 x⌋₊,
        ((ArithmeticFunction.moebius k : ℝ) / (k : ℝ)) * PiN (Real.rpow x (1 / (k : ℝ))))
    {x : ℝ} (hx : 2 ≤ x) :
    (∑ k ∈ Icc 1 ⌊Real.logb 2 x⌋₊, (1 / (k:ℝ)) * Ftilde (x ^ (1 / (k:ℝ)))) = PiN x := by
  have hN : 1 ≤ ⌊Real.logb 2 x⌋₊ := Nat.le_floor (by simpa using log_one hx)
  let f := fun n : ℕ => (1 / (n:ℝ)) * PiN (x ^ (1 / (n:ℝ)))
  apply Eq.trans _ ((inversion _ hN f).trans (by simp [f]))
  refine sum_congr rfl (fun k hk => ?_)
  rw [hf _ (root_ge_two hx hk), cutoff hx hk, mul_sum]
  refine sum_congr rfl (fun j _ => ?_)
  have he :
      Real.rpow (x ^ (1 / (k:ℝ))) (1 / (j:ℝ)) = x ^ (1 / ((k*j:ℕ):ℝ)) := by
    change (x ^ (1 / (k:ℝ))) ^ (1 / (j:ℝ)) = x ^ (1 / ((k*j:ℕ):ℝ))
    rw [Nat.cast_mul, ← Real.rpow_mul (by linarith : 0 ≤ x)]
    simp [mul_comm]
  rw [he]
  simp only [f, Nat.cast_mul, div_eq_mul_inv, mul_inv]
  ring

theorem recovery_error (PiN Ftilde piP : ℝ → ℝ)
    (hf : ∀ x : ℝ, 2 ≤ x →
      Ftilde x = ∑ k ∈ Icc 1 ⌊Real.logb 2 x⌋₊,
        ((ArithmeticFunction.moebius k : ℝ) / (k : ℝ)) * PiN (Real.rpow x (1 / (k : ℝ))))
    {x : ℝ} (hx : 2 ≤ x) :
    (∑ k ∈ Icc 1 ⌊Real.logb 2 x⌋₊, (1 / (k:ℝ)) * piP (x ^ (1 / (k:ℝ)))) - PiN x =
      ∑ k ∈ Icc 1 ⌊Real.logb 2 x⌋₊, (1 / (k:ℝ)) *
        (piP (x ^ (1 / (k:ℝ))) - Ftilde (x ^ (1 / (k:ℝ)))) := by
  simp only [mul_sub, sum_sub_distrib, recover PiN Ftilde hf hx]

theorem harmonic_error {x : ℝ} (hx : 2 ≤ x) (f : ℕ → ℝ)
    (he : ∀ k ∈ Icc 1 ⌊Real.logb 2 x⌋₊, |f k| ≤ 1/2) :
    |∑ k ∈ Icc 1 ⌊Real.logb 2 x⌋₊, (1 / (k:ℝ)) * f k| ≤
      (1 + Real.log (Real.logb 2 x))/2 := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  apply le_trans (b := ∑ k ∈ Icc 1 ⌊Real.logb 2 x⌋₊, (k:ℝ)⁻¹ * (1/2))
  · apply sum_le_sum
    intro k hk
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 1/(k:ℝ)), one_div]
    exact mul_le_mul_of_nonneg_left (he k hk) (inv_nonneg.mpr (Nat.cast_nonneg _))
  rw [← sum_mul, mul_one_div]
  have h := harmonic_floor_le_one_add_log _ (log_one hx)
  simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] at h
  exact div_le_div_of_nonneg_right h (by norm_num)

theorem recovery_bound (Ftilde piP : ℝ → ℝ)
    (he : ∀ x : ℝ, 2 ≤ x → |piP x - Ftilde x| ≤ 1/2) {x : ℝ} (hx : 2 ≤ x) :
    |∑ k ∈ Icc 1 ⌊Real.logb 2 x⌋₊, (1 / (k:ℝ)) *
        (piP (x ^ (1 / (k:ℝ))) - Ftilde (x ^ (1 / (k:ℝ))))| ≤
      (1 + Real.log (Real.logb 2 x))/2 := by
  exact harmonic_error hx
    (fun k => piP (x ^ (1 / (k:ℝ))) - Ftilde (x ^ (1 / (k:ℝ))))
    (fun k hk => he _ (root_ge_two hx hk))

end TriangleB
end

theorem Conjectures.TriangleLogSaving.B03b : (∀ (PiN Ftilde piP : ℝ → ℝ),
  (∀ x : ℝ, x < 2 → PiN x = 0 ∧ Ftilde x = 0 ∧ piP x = 0) →
  (∀ x : ℝ, 2 ≤ x →
    Ftilde x = ∑ k ∈ Finset.Icc 1 ⌊Real.logb 2 x⌋₊,
      ((ArithmeticFunction.moebius k : ℝ) / (k : ℝ)) *
        PiN (Real.rpow x (1 / (k : ℝ)))) →
  (∀ x : ℝ, 2 ≤ x → |piP x - Ftilde x| ≤ 1 / 2) →
  let PiP : ℝ → ℝ := fun x =>
    if x < 2 then 0
    else ∑ k ∈ Finset.Icc 1 ⌊Real.logb 2 x⌋₊,
      (1 / (k : ℝ)) * piP (Real.rpow x (1 / (k : ℝ)))
  (∀ x : ℝ, 2 ≤ x →
    PiP x - PiN x = ∑ k ∈ Finset.Icc 1 ⌊Real.logb 2 x⌋₊,
      (1 / (k : ℝ)) *
        (piP (Real.rpow x (1 / (k : ℝ))) - Ftilde (Real.rpow x (1 / (k : ℝ))))) ∧
  (∀ x : ℝ, 2 ≤ x →
    |PiP x - PiN x| ≤ (1 + Real.log (Real.logb 2 x)) / 2)) := by
  intro PiN Ftilde piP _ hf he PiP
  have hu (x : ℝ) (hx : 2 ≤ x) :
      PiP x - PiN x = ∑ k ∈ Finset.Icc 1 ⌊Real.logb 2 x⌋₊, (1/(k:ℝ)) *
          (piP (x ^ (1 / (k:ℝ))) - Ftilde (x ^ (1 / (k:ℝ)))) := by
    unfold PiP
    rw [ite_eq_right (not_lt.mpr hx)]
    exact TriangleB.recovery_error PiN Ftilde piP hf hx
  refine ⟨hu, fun x hx => ?_⟩
  rw [hu x hx]
  exact TriangleB.recovery_bound Ftilde piP he hx
