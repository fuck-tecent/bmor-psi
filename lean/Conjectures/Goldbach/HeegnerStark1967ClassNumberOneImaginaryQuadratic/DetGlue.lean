import Conjectures.Goldbach.HeegnerStark1967ClassNumberOneImaginaryQuadratic.DetHypotheses

/- Adapted from Peter W. Murphy, tenth-discriminant v1.3.0, DOI 10.5281/zenodo.23665245.
Source: determinant/formalization/ELEM/Glue.lean. Apache-2.0; see the repository LICENSE.
Modified for the project toolchain, module layout, and reduced-form argument. -/

namespace ELEM

theorem not_isInert_of_dvd {c p : ℕ} {y : ℤ} (hy : (p : ℤ) ∣ y ^ 2 - y + c) : ¬ IsInert c p := by
  intro h
  apply h (y : ZMod p)
  have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hy
  push_cast at this
  linear_combination this

/-- A non-inert prime has an integer root of `y² - y + c` mod `p`. -/
theorem exists_dvd_of_not_isInert {c p : ℕ} (hp : p.Prime) (h : ¬ IsInert c p) :
    ∃ y : ℤ, (p : ℤ) ∣ y ^ 2 - y + c := by
  have : NeZero p := ⟨hp.ne_zero⟩
  simp only [IsInert, not_forall, not_not] at h
  obtain ⟨r, hr⟩ := h
  refine ⟨(r.val : ℤ), (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp ?_⟩
  push_cast
  rw [ZMod.natCast_zmod_val]
  linear_combination hr

/-- An odd prime `p ∣ q`, `q ≡ 3 (mod 4)`, is not inert for `c = (q+1)/4` (it ramifies): `y = (p+1)/2`
is a root, since `4 (y² - y + c) = p² + q`. -/
theorem not_isInert_of_dvd_q {p q : ℕ} (hp : p.Prime) (hp2 : p % 2 = 1) (hq : q % 4 = 3)
    (hpq : p ∣ q) : ¬ IsInert (cq q) p := by
  set y : ℤ := (((p + 1) / 2 : ℕ) : ℤ) with hy
  have h2 : 2 * y = p + 1 := by
    have : 2 * ((p + 1) / 2) = p + 1 := by omega
    rw [hy]; exact_mod_cast this
  have h4 : 4 * (cq q : ℤ) = q + 1 := by
    have : 4 * cq q = q + 1 := by unfold cq; omega
    exact_mod_cast this
  have hid : 4 * (y ^ 2 - y + cq q) = (p : ℤ) ^ 2 + q := by
    linear_combination (2 * y + (p : ℤ) + 1) * h2 - 2 * h2 + h4
  have hdvd4 : (p : ℤ) ∣ 4 * (y ^ 2 - y + cq q) := by
    rw [hid]
    exact dvd_add (dvd_pow_self _ two_ne_zero) (Int.natCast_dvd_natCast.mpr hpq)
  have hcop : IsCoprime (p : ℤ) 4 := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    have : Nat.Coprime p 4 := by
      have h2' : Nat.Coprime p 2 := (Nat.coprime_primes hp Nat.prime_two).mpr (by omega)
      simpa using Nat.Coprime.pow_right 2 h2'
    simpa [Int.gcd] using this
  exact not_isInert_of_dvd (hcop.dvd_of_dvd_mul_left hdvd4)

theorem A_eq_decomp {q R : ℕ} (hq : q.Prime) (hq4 : q % 4 = 3) (hqR : q ≤ R) :
    A R = Iinert q R + Splus q R + Real.log q / q := by
  classical
  have hq2 : q % 2 = 1 := by omega
  have hqni : ¬ IsInert (cq q) q := not_isInert_of_dvd_q hq hq2 hq4 dvd_rfl
  unfold A Iinert Splus
  rw [Nat.floor_natCast]
  set P := Nat.primesLE R
  set g : ℕ → ℝ := fun p => Real.log p / p
  rw [← Finset.sum_filter_add_sum_filter_not P (fun p => IsInert (cq q) p) g,
    ← Finset.sum_filter_add_sum_filter_not (P.filter fun p => ¬ IsInert (cq q) p) (fun p => p ≠ q) g]
  have hs : (P.filter fun p => ¬ IsInert (cq q) p).filter (fun p => p ≠ q) =
      P.filter (fun p => IsSplit q p) := by
    ext p
    rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_filter, IsSplit, and_assoc]
  have hr : (P.filter fun p => ¬ IsInert (cq q) p).filter (fun p => ¬ p ≠ q) = {q} := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_singleton, ne_eq, not_not]
    constructor
    · exact fun h => h.2
    · rintro rfl
      exact ⟨⟨by simp [P, Nat.primesLE, Nat.primesBelow, hq]; omega, hqni⟩, rfl⟩
  rw [hs, hr, Finset.sum_singleton, add_assoc]

theorem Splus_nonneg (q : ℕ) (X : ℝ) : 0 ≤ Splus q X := by
  unfold Splus
  exact Finset.sum_nonneg fun p _ => div_nonneg (Real.log_natCast_nonneg p) (Nat.cast_nonneg p)

/-- **The analytic contradiction.** No `q` satisfies `AnalyticSetting q`, given the statements of the
analytic steps. -/
theorem false_of_analyticSetting (hA : LemmaTwoA) (h8 : SplitBound) (hL3 : AuxPrime)
    (hNV : Nonvanishing) (h11 : SizeBound) (h14 : DivisibilityBound) (hE : Endpoint)
    {q : ℕ} (hset : AnalyticSetting q) : False := by
  obtain ⟨R, hRp, hRi, hR4, hR5⟩ := hL3 q hset
  obtain ⟨f, hf⟩ := hNV q R hset hRp hRi hR4 hR5
  have hY1 := h11 q R hset hRp hRi hR4 hR5 f hf
  have hY2 := h14 q R hset hRp hRi hR4 hR5 f hf
  have hq0 : 32768 ≤ q := hset.large
  have hqq4 : q ≤ q ^ 4 := Nat.le_self_pow (by norm_num) q
  have hRbig : 156 ≤ R := by omega
  have hqR : q ≤ R := by omega
  have hAR := hA R (by omega)
  have hSp := h8 q hset (R : ℝ) (by
    have : (q : ℝ) ≤ R := by exact_mod_cast hqR
    have : (0 : ℝ) ≤ q := Nat.cast_nonneg q
    linarith)
  have hdec := A_eq_decomp hset.prime (by have := hset.mod_eight; omega) hqR
  have hS13 : (R : ℝ) / 13 ≤ (Sof R : ℝ) := by
    have : R ≤ 13 * Sof R := by unfold Sof; omega
    have : (R : ℝ) ≤ 13 * (Sof R : ℝ) := by exact_mod_cast this
    linarith
  have hS0 : (0 : ℝ) < (Sof R : ℝ) := by
    have : 0 < Sof R := by unfold Sof; omega
    exact_mod_cast this
  exact hE q R (Sof R) (A R) (Iinert q R) (Splus q R)
    (Real.log (Delta q R f) / ((R : ℝ) ^ 2 * Sof R))
    (by exact_mod_cast hq0) (by exact_mod_cast hR4) (by exact_mod_cast hR5) hS13 hS0
    (Splus_nonneg q R) hdec hAR.1 hAR.2 hSp hY1 hY2


end ELEM
