import Conjectures.Goldbach.Kloosterman1926QuaternaryDiagonalQuadraticForms.SingularIntegral
import Conjectures.Goldbach.Kloosterman1926QuaternaryDiagonalQuadraticForms.ThetaCoefficient

namespace KloostermanQuaternary

open Filter Topology
open scoped BigOperators

theorem representation_of_asymptotic (A : Fin 4 → ℕ) (hA : ∀ i, 0 < A i)
    (N1 : ℕ) {K B : ℝ} (hK : 0 < K) (f : ℕ → ℕ → ℂ)
    (h0 : ∀ N, f N 0 = 0) (h1 : ∀ N, f N 1 = 1)
    (hmul : ∀ N {m n : ℕ}, m.Coprime n → f N (m * n) = f N m * f N n)
    (hDiff : ∀ (N p : ℕ) [Fact p.Prime] (k : ℕ), f N (p ^ (k + 1)) =
      (normalizedLocalCount (fun i => (A i : ℤ)) N (p ^ (k + 1)) : ℂ) -
        (normalizedLocalCount (fun i => (A i : ℤ)) N (p ^ k) : ℂ))
    (hsum : ∀ N : ℕ, N1 ≤ N → 0 < N → Summable (fun q => ‖f N q‖))
    (happrox : ∀ N : ℕ, N1 ≤ N → 0 < N →
      ‖(diagonalRepresentationCount A hA N : ℂ) * (Real.exp (-2 * Real.pi) : ℂ) -
        (K : ℂ) * (N : ℂ) * (∑' q, f N q)‖ ≤ B * (N : ℝ) ^ (15 / 16 : ℝ)) :
    ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N → N.Coprime (2 * ∏ i, A i) →
      (∀ m : ℕ, 1 ≤ m → ∃ x : Fin 4 → ℤ, Int.ModEq m (diagonalValue A x) N) →
      ∃ x : Fin 4 → ℤ, diagonalValue A x = N := by
  obtain ⟨c, hc, hseries⟩ :=
    singularSeries_lower_of_multiplicative (fun i => (A i : ℤ))
      (fun i => by exact_mod_cast (hA i).ne') (ε := 1 / 32) (by norm_num)
  have hpowlim : Tendsto (fun n : ℕ => (n : ℝ) ^ (1 / 32 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  obtain ⟨M, hM⟩ := eventually_atTop.mp ((tendsto_atTop.mp hpowlim) ((B + 1) / (K * c)))
  refine ⟨max (max N1 M) 1, ?_⟩
  intro N hN hcop hlocal
  have hN1 : N1 ≤ N := (le_max_left _ _).trans ((le_max_left _ _).trans hN)
  have hMN : M ≤ N := (le_max_right _ _).trans ((le_max_left _ _).trans hN)
  have hN0 : 0 < N := (by decide : 0 < (1 : ℕ)).trans_le ((le_max_right _ _).trans hN)
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN0
  let S : ℂ := ∑' q, f N q
  have hS : c * (N : ℝ) ^ (- (1 / 32 : ℝ)) ≤ S.re :=
    hseries N hN0 (by simpa only [Int.natAbs_natCast] using hcop) hlocal (f N)
      (h0 N) (h1 N) (hmul N) (hsum N hN1 hN0) (hDiff N)
  have hLarge : B < K * c * (N : ℝ) ^ (1 / 32 : ℝ) := by
    have h := (div_le_iff₀ (mul_pos hK hc)).mp (hM N hMN)
    rw [mul_comm] at h
    linarith
  have hSmall : B * (N : ℝ) ^ (15 / 16 : ℝ) < K * c * (N : ℝ) ^ (31 / 32 : ℝ) := by
    have h := mul_lt_mul_of_pos_right hLarge (Real.rpow_pos_of_pos hNpos (15 / 16 : ℝ))
    rw [mul_assoc (K * c), ← Real.rpow_add hNpos] at h
    simpa only [show (1 / 32 : ℝ) + 15 / 16 = 31 / 32 by norm_num] using h
  have hmain : K * c * (N : ℝ) ^ (31 / 32 : ℝ) ≤ (K * N) * S.re := by
    have he : (N : ℝ) ^ (31 / 32 : ℝ) = (N : ℝ) * (N : ℝ) ^ (- (1 / 32 : ℝ)) := by
      rw [show (31 / 32 : ℝ) = 1 + (- (1 / 32 : ℝ)) by norm_num, Real.rpow_add hNpos,
        Real.rpow_one]
    rw [he, show K * c * ((N : ℝ) * (N : ℝ) ^ (-(1 / 32 : ℝ))) =
        K * N * (c * (N : ℝ) ^ (-(1 / 32 : ℝ))) by ring]
    exact mul_le_mul_of_nonneg_left hS (mul_nonneg hK.le hNpos.le)
  let W : ℝ := (diagonalRepresentationCount A hA N : ℝ) * Real.exp (-2 * Real.pi)
  have hErr : |W - (K * N) * S.re| ≤ B * (N : ℝ) ^ (15 / 16 : ℝ) := by
    have hE := (Complex.abs_re_le_norm
      ((diagonalRepresentationCount A hA N : ℂ) * (Real.exp (-2 * Real.pi) : ℂ) -
        (K : ℂ) * (N : ℂ) * S)).trans (happrox N hN1 hN0)
    simpa only [W, ← Complex.ofReal_natCast, Complex.sub_re, ← Complex.ofReal_mul,
      Complex.re_ofReal_mul, Complex.ofReal_re] using hE
  have hW : 0 < W := by linarith [(abs_le.mp hErr).1]
  have hCount : 0 < diagonalRepresentationCount A hA N := by
    have hC := pos_of_mul_pos_left hW (Real.exp_nonneg _)
    exact_mod_cast hC
  exact (diagonalRepresentationCount_pos_iff A hA N).mp hCount

theorem representation_of_singularCoefficient_asymptotic (A : Fin 4 → ℕ) (hA : ∀ i, 0 < A i)
    (N1 : ℕ) {K B : ℝ} (hK : 0 < K)
    (happrox : ∀ N : ℕ, N1 ≤ N → 0 < N →
      ‖(diagonalRepresentationCount A hA N : ℂ) * (Real.exp (-2 * Real.pi) : ℂ) -
        (K : ℂ) * (N : ℂ) * (∑' q, singularCoefficientNat A N q)‖ ≤ B * (N : ℝ) ^ (15 / 16 : ℝ)) :
    ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N → N.Coprime (2 * ∏ i, A i) →
      (∀ m : ℕ, 1 ≤ m → ∃ x : Fin 4 → ℤ, Int.ModEq m (diagonalValue A x) N) →
      ∃ x : Fin 4 → ℤ, diagonalValue A x = N := by
  obtain ⟨_, _, hsum⟩ := singularCoefficientNat_summable_tail A hA (by norm_num : (0 : ℝ) < 1)
  refine representation_of_asymptotic A hA N1 hK (singularCoefficientNat A)
    (fun N => singularCoefficient_zero _ N) (fun N => singularCoefficient_one _ N)
    (fun N {_ _} hmn => singularCoefficient_mul _ N hmn)
    (fun N p _ k => singularCoefficient_prime_power _ N p k)
    (fun N _ hN => (hsum hN).1) happrox

theorem natural_quadruple_of_diagonal_eventual
    (h : ∀ A : Fin 4 → ℕ, (∀ i, 0 < A i) →
      ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N → N.Coprime (2 * ∏ i, A i) →
        (∀ m : ℕ, 1 ≤ m → ∃ x : Fin 4 → ℤ, Int.ModEq m (diagonalValue A x) N) →
        ∃ x : Fin 4 → ℤ, diagonalValue A x = N) :
    ∀ a b c d : ℕ, 1 ≤ a → 1 ≤ b → 1 ≤ c → 1 ≤ d →
      ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N → Nat.Coprime N (2 * a * b * c * d) →
        (∀ m : ℕ, 1 ≤ m →
          ∃ x y z w : ℕ, Nat.ModEq m (a * x ^ 2 + b * y ^ 2 + c * z ^ 2 + d * w ^ 2) N) →
        ∃ x y z w : ℕ, a * x ^ 2 + b * y ^ 2 + c * z ^ 2 + d * w ^ 2 = N := by
  intro a b c d ha hb hc hd
  let A : Fin 4 → ℕ := ![a, b, c, d]
  have hA (i : Fin 4) : 0 < A i := by
    fin_cases i
    · exact ha
    · exact hb
    · exact hc
    · exact hd
  obtain ⟨N0, hrep⟩ := h A hA
  refine ⟨N0, ?_⟩
  intro N hN hcop hlocal
  have hcop' : N.Coprime (2 * ∏ i, A i) := by
    have hp : 2 * (∏ i, A i) = 2 * a * b * c * d := by
      rw [Fin.prod_univ_four, show A 0 = a by rfl, show A 1 = b by rfl, show A 2 = c by rfl,
        show A 3 = d by rfl]
      ring
    rwa [hp]
  have hlocal' (m : ℕ) (hm : 1 ≤ m) :
      ∃ x : Fin 4 → ℤ, Int.ModEq m (diagonalValue A x) N := by
    obtain ⟨x, y, z, w, hx⟩ := hlocal m hm
    refine ⟨![(x : ℤ), y, z, w], ?_⟩
    have hx' := (Int.natCast_modEq_iff (a := a * x ^ 2 + b * y ^ 2 + c * z ^ 2 + d * w ^ 2)).mpr hx
    simpa [diagonalValue, A, Fin.sum_univ_four] using hx'
  obtain ⟨x, hx⟩ := hrep N hN hcop' hlocal'
  refine ⟨(x 0).natAbs, (x 1).natAbs, (x 2).natAbs, (x 3).natAbs, ?_⟩
  rw [diagonalValue_natAbs] at hx
  exact_mod_cast (show ((a * (x 0).natAbs ^ 2 + b * (x 1).natAbs ^ 2 +
    c * (x 2).natAbs ^ 2 + d * (x 3).natAbs ^ 2 : ℕ) : ℤ) = N by
    simpa [Fin.sum_univ_four, A] using hx)

end KloostermanQuaternary

open KloostermanQuaternary

theorem Conjectures.Goldbach.Kloosterman1926QuaternaryDiagonalQuadraticForms : (letI := Classical.propDecidable;
∀ a b c d : ℕ, 1 ≤ a → 1 ≤ b → 1 ≤ c → 1 ≤ d →
  ∃ N0 : ℕ,
    ∀ N : ℕ, N0 ≤ N → Nat.Coprime N (2 * a * b * c * d) →
      (∀ m : ℕ, 1 ≤ m →
        ∃ x y z w : ℕ, (a * x ^ 2 + b * y ^ 2 + c * z ^ 2 + d * w ^ 2) % m = N % m) →
      ∃ x y z w : ℕ, a * x ^ 2 + b * y ^ 2 + c * z ^ 2 + d * w ^ 2 = N) := by
  apply natural_quadruple_of_diagonal_eventual
  intro A hA
  obtain ⟨B, _, hB⟩ := quaternaryWeightedAsymptotic A hA
  exact representation_of_singularCoefficient_asymptotic A hA 1 (B := B)
    (gaussianMainConstant_pos A hA) (fun _ _ hN => hB hN)
