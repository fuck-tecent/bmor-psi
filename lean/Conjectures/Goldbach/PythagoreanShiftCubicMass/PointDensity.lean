import Conjectures.Goldbach.PythagoreanShiftCubicMass.Defs
import Conjectures.Goldbach.KcShiftThm115RTupleAverage.SelbergDensity

/-!
# Fixed small-prime cutoff in the three-dimensional sieve

We retain the local losses at primes of collision as a finite product.
The fixed cutoff gives a uniform three-logarithm saving away from these primes.
The scale choices are adapted from KcShiftThm115RTupleAverage.SelbergScales.
-/

noncomputable section
open Filter Finset KcShiftTuple

namespace ShiftCube

private lemma strong_cutoff :
    ∀ᶠ N : ℕ in atTop, 1000 * ⌊(Real.log (N : ℝ))^(5/2 : ℝ)⌋₊ ^ 2 < N := by
  have hpow : ∀ᶠ x : ℝ in atTop, (Real.log x)^5 ≤ (1/2000 : ℝ) * x := by
    filter_upwards [(isLittleO_log_rpow_rpow_atTop (5 : ℝ)
      (by norm_num : (0:ℝ) < 1)).bound (by norm_num : (0 : ℝ) < 1/2000),
      eventually_ge_atTop (1 : ℝ)] with x hx h
    have hx0 : 0 ≤ x := by linarith
    simpa only [Real.rpow_one, Real.rpow_ofNat, Real.norm_eq_abs, abs_of_nonneg hx0,
      abs_of_nonneg (pow_nonneg (Real.log_nonneg h) 5)] using hx
  filter_upwards [tendsto_natCast_atTop_atTop.eventually hpow,
    eventually_ge_atTop (1 : ℕ)] with N hN hN1
  let k := ⌊(Real.log (N : ℝ))^(5/2 : ℝ)⌋₊
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have hk' : (k : ℝ) ≤ Real.log N ^ (5/2 : ℝ) :=
    Nat.floor_le (Real.rpow_nonneg (Real.log_nonneg hN') _)
  have hsq := pow_le_pow_left₀ (Nat.cast_nonneg k) hk' 2
  rw [← Real.rpow_natCast (Real.log N ^ (5/2 : ℝ)) 2,
    ← Real.rpow_mul (Real.log_nonneg hN')] at hsq
  norm_num at hsq
  have h : 1000 * (k : ℝ)^2 < N := by linarith
  change 1000 * k^2 < N
  exact_mod_cast h

theorem eventually_cutoff :
    ∀ᶠ N : ℕ in atTop, 50 * ⌊(Real.log (N : ℝ))^(5/2 : ℝ)⌋₊ ^ 2 ≤ N := by
  filter_upwards [strong_cutoff] with N h
  omega

theorem eventually_small_shift :
    ∀ᶠ N : ℕ in atTop, ∀ k ∈ shifts N, 1 ≤ k ∧ 1000 * k ^ 2 < N := by
  filter_upwards [strong_cutoff] with N h
  intro k hk
  obtain ⟨hk1, hk2⟩ := mem_Icc.mp (mem_filter.mp hk).1
  exact ⟨hk1, (Nat.mul_le_mul_left 1000 (Nat.pow_le_pow_left hk2 2)).trans_lt h⟩

private lemma sift_nonneg {z : ℝ} {d : ℕ} :
    0 ≤ ∏ p ∈ selbergPrimes 5 z d, (1 - 3 / (p : ℝ)) := by
  refine prod_nonneg fun p hp => ?_
  have h : (5 : ℝ) < p := (mem_filter.mp hp).2.1
  exact sub_nonneg.mpr ((div_le_one (by linarith : 0 < (p : ℝ))).mpr (by linarith))

private lemma collision_product (z : ℝ) (N k : ℕ) (hd : badValue N k ≠ 0) :
    (∏ p ∈ selbergPrimes 5 z (badValue N k), (1 - 3 / (p : ℝ))) ≤
      (∏ p ∈ selbergPrimes 5 z 1, (1 - 3 / (p : ℝ))) *
        ∏ p ∈ bad N k, (1 + 10 / (p : ℝ)) := by
  let P := selbergPrimes 5 z (badValue N k)
  let S := selbergPrimes 5 z 1
  let f (p : ℕ) := 1 - 3 / (p : ℝ)
  let g (p : ℕ) := 1 + 10 / (p : ℝ)
  have hsub : P ⊆ S := by
    intro p hp
    obtain ⟨hpz, h5, _⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨hpz, h5, (mem_filter.mp hpz).2.not_dvd_one⟩
  have hbad : S \ P ⊆ bad N k := by
    intro p hp
    obtain ⟨hs, hnp⟩ := Finset.mem_sdiff.mp hp
    obtain ⟨hpz, h5, _⟩ := mem_filter.mp hs
    have hpd : p ∣ badValue N k := by
      by_contra h
      exact hnp (mem_filter.mpr ⟨hpz, h5, h⟩)
    exact mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨(mem_filter.mp hpz).2, hpd, hd⟩,
      by exact_mod_cast h5⟩
  have hcomp : 1 ≤ (∏ p ∈ S \ P, f p) * ∏ p ∈ S \ P, g p := by
    rw [← prod_mul_distrib]
    apply one_le_prod₀
    intro p hp
    have hp5 : (5 : ℝ) < p := (mem_filter.mp (Finset.mem_sdiff.mp hp).1).2.1
    have hp0 : 0 < (p : ℝ) := by linarith
    unfold f g
    field_simp
    nlinarith
  have hloss : (∏ p ∈ S \ P, g p) ≤ ∏ p ∈ bad N k, g p :=
    prod_le_prod_of_subset_of_one_le₀ hbad (fun _ _ => by unfold g; positivity)
      (fun _ _ _ => le_add_of_nonneg_right (by positivity))
  calc
    _ ≤ (∏ p ∈ P, f p) * ((∏ p ∈ S \ P, f p) * ∏ p ∈ S \ P, g p) :=
      le_mul_of_one_le_right sift_nonneg hcomp
    _ = (∏ p ∈ S, f p) * ∏ p ∈ S \ P, g p := by
      rw [← mul_assoc, mul_comm (∏ p ∈ P, f p), prod_sdiff hsub]
    _ ≤ _ := mul_le_mul_of_nonneg_left hloss sift_nonneg

private lemma scales :
    ∀ᶠ x : ℝ in atTop, ∃ z : ℝ, ∃ ξ : ℕ,
      5 ≤ z ∧ z ≤ x / 6 ∧ 1 < ξ ∧
      6 * (Real.log z + Real.log 4 + 4) ≤ Real.log ξ ∧
      Real.log z = (1/600 : ℝ) * Real.log x ∧
      (ξ : ℝ)^8 ≤ x / (Real.log x)^3 := by
  filter_upwards [eventually_ge_atTop (36 : ℝ),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (300 * (Real.log 4 + 4))),
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1/600)).eventually (eventually_ge_atTop 5),
    (isLittleO_log_rpow_rpow_atTop (3 : ℝ) (by norm_num : (0 : ℝ) < 1/3)).bound
      (by norm_num : (0 : ℝ) < 1)]
    with x hx hl hz hpow
  have hx0 : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  have hL := Real.log_pos (by linarith : 1 < x)
  have hL3 : (Real.log x)^3 ≤ x^(1/3 : ℝ) := by
    simpa only [one_mul, Real.rpow_ofNat, Real.norm_eq_abs,
      abs_of_nonneg (pow_nonneg hL.le 3), abs_of_nonneg (Real.rpow_nonneg hx0.le _)] using hpow
  let z := x^(1/600 : ℝ)
  let ξ := ⌊x^(1/12 : ℝ)⌋₊
  have hzsmall : z ≤ x / 6 := by
    apply (Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num :
      (1/600 : ℝ) ≤ 1/2)).trans
    rw [← Real.sqrt_eq_rpow]
    nlinarith [Real.sq_sqrt hx0.le, sq_nonneg (Real.sqrt x - 6)]
  have hlow : 5 ≤ x^(1/24 : ℝ) := hz.trans
    (Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num))
  have hξ : x^(1/24 : ℝ) ≤ (ξ : ℝ) := by
    have hprod : x^(1/24 : ℝ) * x^(1/24 : ℝ) = x^(1/12 : ℝ) := by
      rw [← Real.rpow_add hx0]
      norm_num
    have hf := Nat.lt_floor_add_one (x^(1/12 : ℝ))
    dsimp [ξ]
    nlinarith [sq_nonneg (x^(1/24 : ℝ) - 2)]
  have hξ5 : 5 ≤ ξ := by exact_mod_cast hlow.trans hξ
  have hlog := Real.log_le_log (by positivity) hξ
  rw [Real.log_rpow hx0] at hlog
  have hzlog : Real.log z = (1/600 : ℝ) * Real.log x := Real.log_rpow hx0 _
  refine ⟨z, ξ, hz, hzsmall, by omega, ?_, hzlog, ?_⟩
  · rw [hzlog]
    linarith
  · have hξup : (ξ : ℝ) ≤ x^(1/12 : ℝ) := Nat.floor_le (by positivity)
    rw [le_div_iff₀ (pow_pos hL 3)]
    apply (mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg ξ) hξup 8) hL3
      (pow_nonneg hL.le 3) (by positivity)).trans_eq
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le, ← Real.rpow_add hx0]
    norm_num

theorem point_budget :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop, ∀ k : ℕ, badValue N k ≠ 0 →
      ∃ z : ℝ, ∃ ξ : ℕ, 5 ≤ z ∧ z ≤ (N : ℝ)/6 ∧ 1 < ξ ∧
        6 * (Real.log z + Real.log 4 + 4) ≤ Real.log ξ ∧
        2 * (N : ℝ) * (∏ p ∈ selbergPrimes 5 z (badValue N k), (1 - 3 / (p : ℝ))) +
          (ξ : ℝ)^8 ≤ C * B N * ∏ p ∈ bad N k, (1 + 10 / (p : ℝ)) := by
  obtain ⟨A, hA, hD⟩ := selberg_density 3
  have h5 := Real.log_pos (by norm_num : (1 : ℝ) < 5)
  refine ⟨2*A*(600*Real.log 5)^3+1, by positivity, ?_⟩
  filter_upwards [tendsto_natCast_atTop_atTop.eventually scales,
    eventually_ge_atTop (1 : ℕ)] with N hsc hN
  intro k hd
  obtain ⟨z, ξ, hz, hz', hξ, hm, hlog, herr⟩ := hsc
  refine ⟨z, ξ, hz, hz', hξ, hm, ?_⟩
  have hf : (∏ p ∈ selbergPrimes 5 z 1, (1 - 3 / (p : ℝ))) ≤
      A * (Real.log 5 / Real.log z)^3 := by
    simpa only [Nat.cast_ofNat] using hD 5 z 1 (by norm_num) hz (by norm_num)
      (by simp) (by norm_num)
  let D := ∏ p ∈ bad N k, (1 + 10 / (p : ℝ))
  have hD1 : 1 ≤ D := one_le_prod₀ (fun _ _ => le_add_of_nonneg_right (by positivity))
  have hp := (collision_product z N k hd).trans
    (mul_le_mul_of_nonneg_right hf (zero_le_one.trans hD1))
  have he : (ξ : ℝ)^8 ≤ B N * D :=
    herr.trans (le_mul_of_one_le_right (div_nonneg (Nat.cast_nonneg N)
      (pow_nonneg (Real.log_nonneg (by exact_mod_cast hN)) 3)) hD1)
  apply (add_le_add (mul_le_mul_of_nonneg_left hp (by positivity : 0 ≤ 2 * (N : ℝ))) he).trans_eq
  rw [hlog]
  change 2 * (N : ℝ) * (A * (Real.log 5 / (1 / 600 * Real.log (N : ℝ))) ^ 3 * D) +
    B N * D = (2 * A * (600 * Real.log 5) ^ 3 + 1) * B N * D
  simp only [B, div_eq_mul_inv, mul_inv_rev]
  ring

end ShiftCube
