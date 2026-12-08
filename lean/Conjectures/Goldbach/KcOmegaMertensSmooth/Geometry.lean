import Conjectures.Goldbach.KcOmegaMertensSmooth.Rankin

open Finset Real Filter
open scoped BigOperators Topology

noncomputable section
namespace KcSmooth

def primes (y : ℝ) : Finset ℕ := (Finset.Icc 1 ⌊y⌋₊).filter Nat.Prime

lemma mem_primes {p : ℕ} {y : ℝ} : p ∈ primes y ↔ Nat.Prime p ∧ (p : ℝ) ≤ y := by
  simp only [primes, Finset.mem_filter, Finset.mem_Icc]
  constructor
  · intro ⟨⟨hp1, hpy⟩, hp⟩
    exact ⟨hp, (Nat.le_floor_iff' hp.ne_zero).mp hpy⟩
  · intro ⟨hp, hpy⟩
    exact ⟨⟨by have := hp.two_le; omega, Nat.le_floor hpy⟩, hp⟩

lemma primes_prime (y : ℝ) : ∀ p ∈ primes y, Nat.Prime p := fun _ hp => (mem_primes.mp hp).1

lemma two_mem_primes {y : ℝ} (hy : 2 ≤ y) : 2 ∈ primes y := mem_primes.mpr ⟨Nat.prime_two, hy⟩

lemma primeFactors_primes {d : ℕ} {y : ℝ} (h : ∀ p ∈ d.primeFactors, (p : ℝ) ≤ y) :
    ∀ p ∈ d.primeFactors, p ∈ primes y :=
  fun p hp => mem_primes.mpr ⟨Nat.prime_of_mem_primeFactors hp, h p hp⟩

lemma prime_next (R : ℝ) :
    let P := sInf {p : ℕ | Nat.Prime p ∧ R < (p : ℝ)}
    Nat.Prime P ∧ R < (P : ℝ) := by
  have hne : Set.Nonempty {p : ℕ | Nat.Prime p ∧ R < (p : ℝ)} := by
    obtain ⟨p, hp, hpn⟩ := Nat.exists_infinite_primes (⌈max 0 R⌉₊+1)
    refine ⟨p, hpn, ?_⟩
    have hc := Nat.le_ceil (max 0 R)
    have hcr : (⌈max 0 R⌉₊ : ℝ)+1 ≤ p := by exact_mod_cast hp
    linarith [le_max_right 0 R]
  exact Nat.sInf_mem hne

lemma tp_nonzero_not_dvd {b : ℤ} {p : ℕ} (hp : Nat.Prime p) (htp : tp b p ≠ 0) :
    ¬ ((p : ℤ) ∣ b) := by
  by_cases hp2 : p = 2
  · subst hp2
    by_contra h
    have he : Even b := even_iff_two_dvd.mpr h
    have ho : ¬ Odd b := Int.not_odd_iff_even.mpr he
    simp [tp, ho] at htp
  · by_contra hd
    have hp3 : 2 < p := by have := hp.two_le; omega
    simp [tp, hp2, hd] at htp

lemma next_le_of_tp {b : ℤ} {p : ℕ} {R : ℝ}
    (hsmall : ∀ p : ℕ, Nat.Prime p → (p : ℝ) ≤ R → (p : ℤ) ∣ b)
    (hp : Nat.Prime p) (htp : tp b p ≠ 0) :
    ((sInf {p : ℕ | Nat.Prime p ∧ R < (p : ℝ)} : ℕ) : ℝ) ≤ p := by
  have hnd := tp_nonzero_not_dvd hp htp
  have hR : R < (p : ℝ) := lt_of_not_ge (fun h => hnd (hsmall p hp h))
  exact_mod_cast Nat.sInf_le (show p ∈ {p : ℕ | Nat.Prime p ∧ R < (p : ℝ)} from ⟨hp, hR⟩)

lemma rankin_geometry (x X u : ℝ) (hx : 16 ≤ x)
    (hX : x^(1/2 : ℝ) ≤ X) (hXx : X ≤ 3*x)
    (hu : 2 ≤ u) (huL : u ≤ (Real.log x)^(1/2 : ℝ)) :
    let y := X^(1/u)
    let a := u / Real.log X
    2 ≤ y ∧ y ≤ x ∧ 0 ≤ a ∧ a ≤ 2/Real.sqrt (Real.log x) ∧
      (∀ p ∈ primes y, a * Real.log (p : ℝ) ≤ 1) ∧
      (∀ d : ℕ, 1 ≤ d → X^(1-1/u) ≤ (d : ℝ) →
        Real.exp (u-1) ≤ ∏ p ∈ d.primeFactors, rankin a p ^ d.factorization p) := by
  intro y a
  have hx0 : 0 < x := by linarith
  have hL : 0 < Real.log x := Real.log_pos (by linarith)
  have hsqrt : (Real.log x)^(1/2 : ℝ) = Real.sqrt (Real.log x) := Real.sqrt_eq_rpow _ |>.symm
  have hX0 : 0 < X := lt_of_lt_of_le (Real.rpow_pos_of_pos hx0 _) hX
  have hlogX : (1/2 : ℝ)*Real.log x ≤ Real.log X := by
    have h := Real.log_le_log (Real.rpow_pos_of_pos hx0 _) hX
    rw [Real.log_rpow hx0] at h
    linarith
  have hlogX0 : 0 < Real.log X := by linarith
  have ha0 : 0 ≤ a := div_nonneg (by linarith) hlogX0.le
  have haL : a ≤ 2/Real.sqrt (Real.log x) := by
    dsimp [a]
    rw [div_le_div_iff₀ hlogX0 (Real.sqrt_pos.mpr hL)]
    have hs : (Real.sqrt (Real.log x))^2 = Real.log x := Real.sq_sqrt hL.le
    rw [hsqrt] at huL
    nlinarith [mul_le_mul_of_nonneg_right huL (Real.sqrt_nonneg (Real.log x))]
  have hy2 : 2 ≤ y := by
    have hs : 0 < Real.sqrt (Real.log x) := Real.sqrt_pos.mpr hL
    have hlog2 : Real.log 2 < (1 : ℝ) := by
      exact Real.log_two_lt_d9.trans (by norm_num)
    have hL4 : 4 ≤ Real.log x := by
      rw [hsqrt] at huL
      nlinarith [Real.sq_sqrt hL.le]
    apply (Real.log_le_log_iff (by norm_num) (Real.rpow_pos_of_pos hX0 _)).mp
    rw [Real.log_rpow hX0]
    have hdiv : 1 ≤ (1/u)*Real.log X := by
      rw [one_div_mul_eq_div, le_div_iff₀ (by linarith : 0 < u)]
      rw [hsqrt] at huL
      nlinarith [Real.sq_sqrt hL.le]
    linarith
  have hyx : y ≤ x := by
    have hXu : X^(1/u) ≤ X^(1/2 : ℝ) := Real.rpow_le_rpow_of_exponent_le
      (by rw [← Real.log_nonneg_iff hX0]; linarith) (one_div_le_one_div_of_le (by norm_num) hu)
    have hsq : X^(1/2 : ℝ) ≤ x := by
      rw [← Real.sqrt_eq_rpow]
      exact (Real.sqrt_le_iff).mpr ⟨hx0.le, by nlinarith⟩
    exact hXu.trans hsq
  refine ⟨hy2, hyx, ha0, haL, ?_, ?_⟩
  · intro p hp
    have hlogp := Real.log_le_log (by exact_mod_cast (primes_prime y p hp).pos) (mem_primes.mp hp).2
    have hlogy : Real.log y = (1/u)*Real.log X := Real.log_rpow hX0 _
    have hmul := mul_le_mul_of_nonneg_left hlogp ha0
    have he : a*Real.log y = 1 := by rw [hlogy]; dsimp [a]; field_simp
    linarith
  · intro d hd hD
    have h := rankin_large a X (1-1/u) d hd ha0 hX0 hD
    have he : a*(1-1/u)*Real.log X = u-1 := by dsimp [a]; field_simp <;> ring
    rwa [he] at h

end KcSmooth
