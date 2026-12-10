import Conjectures.Goldbach.KcTargetThm113Powers.PowersSharp.SevenBlocks

open Finset KcThm26
noncomputable section
namespace GoldbachPowers113

def divisorMarks (N k : ℕ) (lam : ℕ → ℝ) (u : ℕ) : Finset ℕ := by
  classical
  exact (Icc 1 N).filter (fun a => InA N k lam a ∧ a ∣ u)

def bilinearSum (N k : ℕ) (lam : ℕ → ℝ) (I₁ I₂ : Finset ℕ) (α β c : ℕ → ℂ) :=
  ∑ m ∈ I₁, ∑ n ∈ I₂, α m*β n*∑ a ∈ divisorMarks N k lam (N-m*n), c ((N-m*n)/a)

/-- Cauchy and the dyadic partition give one factor of sqrt(log N) for the
von Mangoldt weight and one factor of the actual number of multiplier scales. -/
theorem scale_sum {N k J : ℕ} {lam : ℕ → ℝ} {I₁ I₂ : Finset ℕ} {α β c : ℕ → ℂ} {K E : ℝ}
    (hN : 2 ≤ N) (hK : 0 ≤ K) (hc : ∀ q, ‖c q‖ ≤ ArithmeticFunction.vonMangoldt q)
    (hmn : ∀ m ∈ I₁, ∀ n ∈ I₂, m*n < N)
    (hA : ∀ a, 1 ≤ a → a ≤ N → InA N k lam a → 2 ≤ a ∧ a ≤ 2^J)
    (hQ : ∀ j ∈ range J, (AY N k lam (2^j)).Nonempty →
      QY N k lam bump0 I₁ I₂ α β (2^j) ≤ K*N*(2^j:ℕ)*(Real.log (N:ℝ))^(-E)) :
    ‖bilinearSum N k lam I₁ I₂ α β c‖ ≤
      (J:ℝ)*(Real.sqrt ((Real.log 4+4)*K)*N*(Real.log (N:ℝ))^((1-E)/2)) := by
  classical
  let L := Real.log (N:ℝ)
  have hL : 0 < L := Real.log_pos (by exact_mod_cast (by omega : 1<N))
  let K' := (Real.log 4+4)*K
  have hK' : 0 ≤ K' := by dsimp [K']; positivity
  have hde := decomp N k lam J I₁ I₂ α β c (divisorMarks N k lam) (by
    intro u a; simp only [divisorMarks,mem_filter]) hmn hA
  change ‖∑ m ∈ I₁, ∑ n ∈ I₂, _‖ ≤ _
  rw [hde]
  apply (norm_sum_le ..).trans
  have hs : ∀ j ∈ range J, ‖∑ q ∈ Icc 1 N, c q * SY N k lam bump0 I₁ I₂ α β (2^j) q‖ ≤
      Real.sqrt K'*N*L^((1-E)/2) := by
    intro j hj
    have hr : 0 ≤ Real.sqrt K'*N*L^((1-E)/2) := by positivity
    by_cases hne : (AY N k lam (2^j)).Nonempty
    swap
    · simpa only [fun q => SY_empty N k lam bump0 I₁ I₂ α β _ q hne,mul_zero,sum_const_zero,norm_zero] using hr
    have hy : 1 ≤ 2^j := Nat.one_le_pow _ _ (by decide)
    have hy' : 0 < ((2^j:ℕ):ℝ) := by positivity
    have hcs := cauchy_scale_mangoldt N k lam bump0 I₁ I₂ α β c hc (2^j) hy
    have hform := hQ j hj hne
    have hp : (L^((1-E)/2))^2 = L*L^(-E) := by
      rw [← Real.rpow_natCast,← Real.rpow_mul hL.le,show ((1-E)/2)*(2:ℕ) = 1 + (-E) by push_cast; ring,
        Real.rpow_add hL,Real.rpow_one]
    have hbd : _ ≤ (Real.sqrt K'*N*L^((1-E)/2))^2 := calc
      _ ≤ ((Real.log 4+4)*L*((N:ℝ)/(2^j:ℕ)))*(K*N*(2^j:ℕ)*L^(-E)) :=
          hcs.trans (mul_le_mul_of_nonneg_left hform (by positivity))
      _ = _ := by rw [mul_pow,mul_pow,Real.sq_sqrt hK',hp]; dsimp [K']; field_simp
    exact le_of_sq_le_sq hbd hr
  calc _ ≤ ∑ _j ∈ range J, Real.sqrt K'*N*L^((1-E)/2) := sum_le_sum hs
       _ = _ := by simp [K',L]

end GoldbachPowers113
