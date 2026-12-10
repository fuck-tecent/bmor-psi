import Mathlib
import Conjectures.Goldbach.SpectralLargeSieveAndDeshouillersIwaniec.SoftDefs
import Conjectures.Goldbach.SpectralLargeSieveAndDeshouillersIwaniec.LargeX
import Conjectures.Goldbach.SpectralLargeSieveAndDeshouillersIwaniec.ClassicalSieves

/-!
# Junction of the two halves of conjunct 4, and the frozen statement

* `1 ≤ X`: `DISoft.main_bound_large_X`, fed with `DISoft.conj1`.
* `X < 1`: the named hypothesis `SmallXBoundStatement` (blueprint 3.22, `smallX_bound`).

`conj4_of_smallX` is conjunct 4 of the frozen target verbatim, and `target_of_smallX` is the
frozen statement verbatim, both assuming `SmallXBoundStatement` only.
-/

namespace DISoft.SR

/-- The small X half of conjunct 4, in the form of blueprint 3.22 (`smallX_bound`). -/
def SmallXBoundStatement : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (ε X : ℝ) (φ : ℝ → ℝ) (M N : ℕ) (a b : ℕ → ℂ),
    0 < ε → ε ≤ 1/2 → 0 < X → X < 1 → 1 ≤ M → 1 ≤ N → ContDiff ℝ 4 φ →
    Function.support φ ⊆ Set.Icc (X / 2) (2 * X) →
    (∀ j : ℕ, j ≤ 4 → ∀ x : ℝ, |iteratedDeriv j φ x| ≤ X ^ (-(j : ℤ))) →
    ‖Kfull X φ M N a b‖ ≤
      C * ε ^ (-2 : ℝ) * (1 + |Real.log X|) * ((M * N : ℕ) : ℝ) ^ (1/2 + ε) * l2n M a * l2n N b

/-- `1 ≤ 2 (1 + X)^(-1/2)` for `0 < X < 1`. -/
theorem one_le_two_mul_rpow {X : ℝ} (hX : 0 < X) (hX1 : X < 1) :
    1 ≤ 2 * (1 + X) ^ (-(1 : ℝ) / 2) := by
  have h1 : (1 + X) ^ (-1 : ℝ) ≤ (1 + X) ^ (-(1 : ℝ) / 2) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  rw [Real.rpow_neg_one] at h1
  have h2 : 1 / 2 ≤ (1 + X)⁻¹ := by
    rw [inv_eq_one_div]
    exact one_div_le_one_div_of_le (by linarith) (by linarith)
  linarith

/-- For `0 < X < 1`, the small X shape is at most twice the shape of conjunct 4. -/
theorem smallX_shape {X ε ε' : ℝ} (hX : 0 < X) (hX1 : X < 1) {M N : ℕ} (hM : 1 ≤ M)
    (hN : 1 ≤ N) (hεε : ε' ≤ ε) :
    ((M * N : ℕ) : ℝ) ^ (1/2 + ε') ≤
      2 * ((1 + X) ^ (-(1 : ℝ) / 2) * Real.sqrt ((1 + X) ^ 2 + (M : ℝ)) *
        Real.sqrt ((1 + X) ^ 2 + (N : ℝ)) * ((M * N : ℕ) : ℝ) ^ ε) := by
  have hMr : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hP1 : (1 : ℝ) ≤ ((M * N : ℕ) : ℝ) := by
    rw [Nat.cast_mul]; nlinarith
  have hP0 : (0 : ℝ) ≤ ((M * N : ℕ) : ℝ) := by linarith
  have h1 : ((M * N : ℕ) : ℝ) ^ (1/2 + ε') =
      ((M * N : ℕ) : ℝ) ^ ((1 : ℝ) / 2) * ((M * N : ℕ) : ℝ) ^ ε' :=
    Real.rpow_add (by linarith) _ _
  have h2 : ((M * N : ℕ) : ℝ) ^ ε' ≤ ((M * N : ℕ) : ℝ) ^ ε :=
    Real.rpow_le_rpow_of_exponent_le hP1 hεε
  have h3 : ((M * N : ℕ) : ℝ) ^ ((1 : ℝ) / 2) = Real.sqrt M * Real.sqrt N := by
    rw [← Real.sqrt_eq_rpow, Nat.cast_mul, Real.sqrt_mul (by positivity : (0 : ℝ) ≤ M)]
  have hX2 : 0 ≤ (1 + X) ^ 2 := sq_nonneg _
  have h4 : Real.sqrt M ≤ Real.sqrt ((1 + X) ^ 2 + (M : ℝ)) := Real.sqrt_le_sqrt (by linarith)
  have h5 : Real.sqrt N ≤ Real.sqrt ((1 + X) ^ 2 + (N : ℝ)) := Real.sqrt_le_sqrt (by linarith)
  have h6 := one_le_two_mul_rpow hX hX1
  have hS : 0 ≤ Real.sqrt ((1 + X) ^ 2 + (M : ℝ)) * Real.sqrt ((1 + X) ^ 2 + (N : ℝ)) *
      ((M * N : ℕ) : ℝ) ^ ε := by positivity
  calc ((M * N : ℕ) : ℝ) ^ (1/2 + ε')
      = Real.sqrt M * Real.sqrt N * ((M * N : ℕ) : ℝ) ^ ε' := by rw [h1, h3]
    _ ≤ Real.sqrt ((1 + X) ^ 2 + (M : ℝ)) * Real.sqrt ((1 + X) ^ 2 + (N : ℝ)) *
        ((M * N : ℕ) : ℝ) ^ ε :=
      mul_le_mul (mul_le_mul h4 h5 (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) h2
        (Real.rpow_nonneg hP0 _) (by positivity)
    _ = 1 * (Real.sqrt ((1 + X) ^ 2 + (M : ℝ)) * Real.sqrt ((1 + X) ^ 2 + (N : ℝ)) *
        ((M * N : ℕ) : ℝ) ^ ε) := (one_mul _).symm
    _ ≤ (2 * (1 + X) ^ (-(1 : ℝ) / 2)) * (Real.sqrt ((1 + X) ^ 2 + (M : ℝ)) *
        Real.sqrt ((1 + X) ^ 2 + (N : ℝ)) * ((M * N : ℕ) : ℝ) ^ ε) :=
      mul_le_mul_of_nonneg_right h6 hS
    _ = _ := by ring

open Classical in
/-- Conjunct 4 of the frozen target, verbatim, assuming the small X statement. -/
theorem conj4_of_smallX (h : SmallXBoundStatement) : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ (X : ℝ) (φ : ℝ → ℝ) (M N : ℕ) (a b : ℕ → ℂ), 0 < X → 1 ≤ M → 1 ≤ N → ContDiff ℝ 4 φ → Function.support φ ⊆ Set.Icc (X / 2) (2 * X) → (∀ j : ℕ, j ≤ 4 → ∀ x : ℝ, |iteratedDeriv j φ x| ≤ X ^ (-(j : ℤ))) → let Cmax : ℕ := Nat.ceil (8 * Real.pi * Real.sqrt ((M * N : ℕ) : ℝ) / X) + 1; let kl : ℕ → ℕ → ℕ → ℂ := fun m n c => ∑ x ∈ (Finset.range c).filter (fun x => Nat.Coprime x c), Complex.exp (2 * Real.pi * Complex.I * ((((m : ℤ) * (x : ℤ) + (n : ℤ) * Nat.gcdA x c : ℤ) : ℂ) / (c : ℂ))); ‖∑ c ∈ Finset.Icc 1 Cmax, ((1 : ℂ) / (c : ℂ)) * ∑ m ∈ Finset.Icc 1 M, ∑ n ∈ Finset.Icc 1 N, a m * b n * kl m n c * (φ (4 * Real.pi * Real.sqrt ((m * n : ℕ) : ℝ) / (c : ℝ)) : ℂ)‖ ≤ C * (1 + |Real.log X|) * (1 + X) ^ (-(1 : ℝ) / 2) * Real.sqrt ((1 + X) ^ 2 + (M : ℝ)) * Real.sqrt ((1 + X) ^ 2 + (N : ℝ)) * (((M * N : ℕ) : ℝ) ^ ε) * Real.sqrt (∑ m ∈ Finset.Icc 1 M, ‖a m‖ ^ 2) * Real.sqrt (∑ n ∈ Finset.Icc 1 N, ‖b n‖ ^ 2) := by
  intro ε hε
  obtain ⟨C0, hC0, hS⟩ := h
  obtain ⟨C1, hC1, hL⟩ := DISoft.main_bound_large_X DISoft.conj1 ε hε
  have hε'0 : 0 < min ε (1 / 2 : ℝ) := lt_min hε (by norm_num)
  have hε'1 : min ε (1 / 2 : ℝ) ≤ 1 / 2 := min_le_right _ _
  have hε'ε : min ε (1 / 2 : ℝ) ≤ ε := min_le_left _ _
  have he2 : 0 < min ε (1 / 2 : ℝ) ^ (-2 : ℝ) := Real.rpow_pos_of_pos hε'0 _
  have hC2 : 0 < 2 * C0 * min ε (1 / 2 : ℝ) ^ (-2 : ℝ) := by positivity
  refine ⟨C1 + 2 * C0 * min ε (1 / 2 : ℝ) ^ (-2 : ℝ), by linarith, ?_⟩
  intro X φ M N a b hX hM hN hφ hsupp hder Cmax kl
  show ‖Kfull X φ M N a b‖ ≤ _
  have hp : 0 ≤ (1 + X) ^ (-(1 : ℝ) / 2) := Real.rpow_nonneg (by linarith) _
  have hR : 0 ≤ (1 + |Real.log X|) * (1 + X) ^ (-(1 : ℝ) / 2) *
      Real.sqrt ((1 + X) ^ 2 + (M : ℝ)) * Real.sqrt ((1 + X) ^ 2 + (N : ℝ)) *
      ((M * N : ℕ) : ℝ) ^ ε * Real.sqrt (∑ m ∈ Finset.Icc 1 M, ‖a m‖ ^ 2) *
      Real.sqrt (∑ n ∈ Finset.Icc 1 N, ‖b n‖ ^ 2) := by positivity
  rcases lt_or_ge X 1 with hX1 | hX1
  · -- small X: the named hypothesis
    have hb := hS (min ε (1 / 2)) X φ M N a b hε'0 hε'1 hX hX1 hM hN hφ hsupp hder
    unfold l2n at hb
    have hsh := smallX_shape hX hX1 hM hN hε'ε
    have hK0 : 0 ≤ C0 * min ε (1 / 2 : ℝ) ^ (-2 : ℝ) * (1 + |Real.log X|) := by positivity
    calc ‖Kfull X φ M N a b‖
        ≤ C0 * min ε (1 / 2 : ℝ) ^ (-2 : ℝ) * (1 + |Real.log X|) *
          ((M * N : ℕ) : ℝ) ^ (1/2 + min ε (1 / 2 : ℝ)) *
          Real.sqrt (∑ m ∈ Finset.Icc 1 M, ‖a m‖ ^ 2) *
          Real.sqrt (∑ n ∈ Finset.Icc 1 N, ‖b n‖ ^ 2) := hb
      _ ≤ C0 * min ε (1 / 2 : ℝ) ^ (-2 : ℝ) * (1 + |Real.log X|) *
          (2 * ((1 + X) ^ (-(1 : ℝ) / 2) * Real.sqrt ((1 + X) ^ 2 + (M : ℝ)) *
            Real.sqrt ((1 + X) ^ 2 + (N : ℝ)) * ((M * N : ℕ) : ℝ) ^ ε)) *
          Real.sqrt (∑ m ∈ Finset.Icc 1 M, ‖a m‖ ^ 2) *
          Real.sqrt (∑ n ∈ Finset.Icc 1 N, ‖b n‖ ^ 2) := by
        gcongr
      _ = (2 * C0 * min ε (1 / 2 : ℝ) ^ (-2 : ℝ)) * ((1 + |Real.log X|) *
          (1 + X) ^ (-(1 : ℝ) / 2) *
          Real.sqrt ((1 + X) ^ 2 + (M : ℝ)) * Real.sqrt ((1 + X) ^ 2 + (N : ℝ)) *
          ((M * N : ℕ) : ℝ) ^ ε * Real.sqrt (∑ m ∈ Finset.Icc 1 M, ‖a m‖ ^ 2) *
          Real.sqrt (∑ n ∈ Finset.Icc 1 N, ‖b n‖ ^ 2)) := by ring
      _ ≤ (C1 + 2 * C0 * min ε (1 / 2 : ℝ) ^ (-2 : ℝ)) * ((1 + |Real.log X|) *
          (1 + X) ^ (-(1 : ℝ) / 2) *
          Real.sqrt ((1 + X) ^ 2 + (M : ℝ)) * Real.sqrt ((1 + X) ^ 2 + (N : ℝ)) *
          ((M * N : ℕ) : ℝ) ^ ε * Real.sqrt (∑ m ∈ Finset.Icc 1 M, ‖a m‖ ^ 2) *
          Real.sqrt (∑ n ∈ Finset.Icc 1 N, ‖b n‖ ^ 2)) :=
        mul_le_mul_of_nonneg_right (by linarith) hR
      _ = _ := by ring
  · -- large X: `main_bound_large_X`
    have hb : ‖Kfull X φ M N a b‖ ≤ C1 * (1 + |Real.log X|) * (1 + X) ^ (-(1 : ℝ) / 2) *
        Real.sqrt ((1 + X) ^ 2 + (M : ℝ)) * Real.sqrt ((1 + X) ^ 2 + (N : ℝ)) *
        (((M * N : ℕ) : ℝ) ^ ε) * Real.sqrt (∑ m ∈ Finset.Icc 1 M, ‖a m‖ ^ 2) *
        Real.sqrt (∑ n ∈ Finset.Icc 1 N, ‖b n‖ ^ 2) :=
      hL X φ M N a b hX1 hM hN hφ hsupp hder
    calc ‖Kfull X φ M N a b‖
        ≤ C1 * (1 + |Real.log X|) * (1 + X) ^ (-(1 : ℝ) / 2) *
          Real.sqrt ((1 + X) ^ 2 + (M : ℝ)) * Real.sqrt ((1 + X) ^ 2 + (N : ℝ)) *
          (((M * N : ℕ) : ℝ) ^ ε) * Real.sqrt (∑ m ∈ Finset.Icc 1 M, ‖a m‖ ^ 2) *
          Real.sqrt (∑ n ∈ Finset.Icc 1 N, ‖b n‖ ^ 2) := hb
      _ = C1 * ((1 + |Real.log X|) *
          (1 + X) ^ (-(1 : ℝ) / 2) *
          Real.sqrt ((1 + X) ^ 2 + (M : ℝ)) * Real.sqrt ((1 + X) ^ 2 + (N : ℝ)) *
          ((M * N : ℕ) : ℝ) ^ ε * Real.sqrt (∑ m ∈ Finset.Icc 1 M, ‖a m‖ ^ 2) *
          Real.sqrt (∑ n ∈ Finset.Icc 1 N, ‖b n‖ ^ 2)) := by ring
      _ ≤ (C1 + 2 * C0 * min ε (1 / 2 : ℝ) ^ (-2 : ℝ)) * ((1 + |Real.log X|) *
          (1 + X) ^ (-(1 : ℝ) / 2) *
          Real.sqrt ((1 + X) ^ 2 + (M : ℝ)) * Real.sqrt ((1 + X) ^ 2 + (N : ℝ)) *
          ((M * N : ℕ) : ℝ) ^ ε * Real.sqrt (∑ m ∈ Finset.Icc 1 M, ‖a m‖ ^ 2) *
          Real.sqrt (∑ n ∈ Finset.Icc 1 N, ‖b n‖ ^ 2)) :=
        mul_le_mul_of_nonneg_right (by linarith) hR
      _ = _ := by ring

/-- The frozen statement, verbatim, assuming the small X statement. -/
theorem target_of_smallX (h : SmallXBoundStatement) : (by
  classical
  exact ((∀ (M : ℤ) (N Q : ℕ) (a : ℕ → ℂ), 1 ≤ N → 1 ≤ Q → ∑ q ∈ Finset.Icc 1 Q, ∑ r ∈ (Finset.range q).filter (fun r => Nat.Coprime r q), ‖∑ n ∈ Finset.range N, a n * Complex.exp (2 * Real.pi * Complex.I * (((r : ℂ) * ((M + (n : ℤ) : ℤ) : ℂ)) / (q : ℂ)))‖ ^ 2 ≤ ((N - 1 : ℝ) + (Q : ℝ) ^ 2) * ∑ n ∈ Finset.range N, ‖a n‖ ^ 2) ∧ (∀ (M N Q : ℕ) (a : ℕ → ℂ), 1 ≤ N → 1 ≤ Q → ∑ q ∈ Finset.Icc 1 Q, ((q : ℝ) / (Nat.totient q : ℝ)) * (if hq : q ≠ 0 then (haveI : NeZero q := ⟨hq⟩; ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive), ‖∑ n ∈ Finset.range N, a n * χ (M + n)‖ ^ 2) else 0) ≤ ((N - 1 : ℝ) + (Q : ℝ) ^ 2) * ∑ n ∈ Finset.range N, ‖a n‖ ^ 2) ∧ (∃ C : ℝ, 0 < C ∧ ∀ (T : ℝ) (N : ℕ) (a : ℕ → ℂ), 0 < T → 1 ≤ N → ∫ t in (-T)..T, ‖∑ n ∈ Finset.Icc 1 N, a n * ((n : ℂ) ^ (-(Complex.I * (t : ℂ))))‖ ^ 2 ≤ C * T ^ 2 * ∫ x in Set.Ioi (0 : ℝ), ‖∑ n ∈ (Finset.Icc 1 N).filter (fun n : ℕ => x ≤ (n : ℝ) ∧ (n : ℝ) ≤ x * Real.exp (1 / T)), a n‖ ^ 2 / x) ∧ (∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ (X : ℝ) (φ : ℝ → ℝ) (M N : ℕ) (a b : ℕ → ℂ), 0 < X → 1 ≤ M → 1 ≤ N → ContDiff ℝ 4 φ → Function.support φ ⊆ Set.Icc (X / 2) (2 * X) → (∀ j : ℕ, j ≤ 4 → ∀ x : ℝ, |iteratedDeriv j φ x| ≤ X ^ (-(j : ℤ))) → let Cmax : ℕ := Nat.ceil (8 * Real.pi * Real.sqrt ((M * N : ℕ) : ℝ) / X) + 1; let kl : ℕ → ℕ → ℕ → ℂ := fun m n c => ∑ x ∈ (Finset.range c).filter (fun x => Nat.Coprime x c), Complex.exp (2 * Real.pi * Complex.I * ((((m : ℤ) * (x : ℤ) + (n : ℤ) * Nat.gcdA x c : ℤ) : ℂ) / (c : ℂ))); ‖∑ c ∈ Finset.Icc 1 Cmax, ((1 : ℂ) / (c : ℂ)) * ∑ m ∈ Finset.Icc 1 M, ∑ n ∈ Finset.Icc 1 N, a m * b n * kl m n c * (φ (4 * Real.pi * Real.sqrt ((m * n : ℕ) : ℝ) / (c : ℝ)) : ℂ)‖ ≤ C * (1 + |Real.log X|) * (1 + X) ^ (-(1 : ℝ) / 2) * Real.sqrt ((1 + X) ^ 2 + (M : ℝ)) * Real.sqrt ((1 + X) ^ 2 + (N : ℝ)) * (((M * N : ℕ) : ℝ) ^ ε) * Real.sqrt (∑ m ∈ Finset.Icc 1 M, ‖a m‖ ^ 2) * Real.sqrt (∑ n ∈ Finset.Icc 1 N, ‖b n‖ ^ 2)))) :=
  ⟨DISoft.conj1, DISoft.conj2, DISoft.conj3, conj4_of_smallX h⟩

end DISoft.SR
