import Mathlib
import Conjectures.Goldbach.Iwaniec1978QuadraticPolynomialAlmostPrimes.BilinearDispersionAssemble

/-!
# Final Bilinear Dispersion Bound for Quadratic Polynomials

Assembles `dyadic_small_block_bound`, `dyadic_large_block_smoothed_bound`, and
`bilinear_smooth_boundary_bound` over all dyadic blocks in `[1, M] × [1, N]` to obtain
the clean global bilinear dispersion estimate `bilinear_dispersion_bound` with power saving
`O(X^{9999/10000})`.
-/

noncomputable section

open Finset Real
open scoped BigOperators Classical

namespace Iwaniec1978

set_option maxHeartbeats 800000 in
/-- Global bilinear dispersion bound for `quadRem g X (m * n)`:
for `M ≤ X^{9985/10000}`, `N ≤ X^{835/10000}`, and 1-bounded weights `α, β` supported on
squarefree integers coprime to `g.badMod` with every prime factor of `n` at least `X^{1/20000}`,
`|∑_{m ≤ M, n ≤ N, (m,n)=1} α m β n quadRem g X (m n)| ≤ C * X^{9999/10000}`. -/
theorem bilinear_dispersion_bound (g : QuadPoly) (hb : Even g.b) :
    ∃ C : ℝ, 0 < C ∧ ∀ (X M N : ℕ) (α β : ℕ → ℝ),
      2 ≤ X →
      (M : ℝ) ≤ (X : ℝ) ^ (9985 / 10000 : ℝ) →
      (N : ℝ) ≤ (X : ℝ) ^ (835 / 10000 : ℝ) →
      (∀ m, |α m| ≤ 1) → (∀ n, |β n| ≤ 1) →
      (∀ m, α m ≠ 0 → Squarefree m ∧ Nat.Coprime m g.badMod) →
      (∀ n, β n ≠ 0 → Squarefree n ∧ Nat.Coprime n g.badMod ∧
        ∀ p ∈ n.primeFactors, (X : ℝ) ^ (1 / 20000 : ℝ) ≤ (p : ℝ)) →
      |∑ m ∈ Finset.Icc 1 M, ∑ n ∈ Finset.Icc 1 N,
        if Nat.Coprime m n then α m * β n * quadRem g X (m * n) else 0| ≤
      C * (X : ℝ) ^ (9999 / 10000 : ℝ) := by
  obtain ⟨C_sm, hCsm, hsm_blk⟩ := dyadic_small_block_bound g
  obtain ⟨X₀_lg, C_lg, hX₀_lg, hClg, hlg_blk⟩ := dyadic_large_block_smoothed_bound g hb
  obtain ⟨Cd, hCd, hdiv⟩ := divisors_card_le_rpow (ε := (1 / 100000 : ℝ)) (by norm_num)
  obtain ⟨Clog, hClog, hlog_bd⟩ := log_pow_le_const_rpow (A := 2) (δ := (1 / 10000 : ℝ)) (by norm_num) (by norm_num)
  let C_g : ℝ := 4 * (g.a : ℝ) + 2 * (g.b.natAbs : ℝ) + (g.c.natAbs : ℝ) + 1
  let C_bdry : ℝ := 2 * Cd ^ 2 * C_g ^ (2 / 100000 : ℝ)
  let C_big : ℝ := max ((X₀_lg : ℝ) ^ 4 + 1) (9 * Clog * (C_sm + C_lg + C_bdry) + 1)
  have hCg1 : 1 ≤ C_g := by dsimp only [C_g]; linarith [show (0 : ℝ) ≤ 4 * (g.a : ℝ) + 2 * (g.b.natAbs : ℝ) + (g.c.natAbs : ℝ) by positivity]
  have hCbdry_pos : 0 < C_bdry := by dsimp only [C_bdry]; positivity
  refine ⟨C_big, lt_of_lt_of_le (by positivity : (0 : ℝ) < (X₀_lg : ℝ) ^ 4 + 1) (le_max_left _ _), ?_⟩
  intro X M N α β hX2 hM_hi hN_hi hα hβ hα_sf hβ_sf
  have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hX_ge1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (by omega : 1 ≤ X)
  have hX_ge2 : (2 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX2
  have hM_leX : M ≤ X := by
    have h1 : (M : ℝ) ≤ (X : ℝ) := by
      refine hM_hi.trans ?_
      conv_rhs => rw [← Real.rpow_one (X : ℝ)]
      exact Real.rpow_le_rpow_of_exponent_le hX_ge1 (by norm_num)
    exact_mod_cast h1
  have hN_leX : N ≤ X := by
    have h1 : (N : ℝ) ≤ (X : ℝ) := by
      refine hN_hi.trans ?_
      conv_rhs => rw [← Real.rpow_one (X : ℝ)]
      exact Real.rpow_le_rpow_of_exponent_le hX_ge1 (by norm_num)
    exact_mod_cast h1
  by_cases hM0 : M = 0
  · subst hM0; simp; positivity
  by_cases hN0 : N = 0
  · subst hN0; simp; positivity
  have hM1 : 1 ≤ M := Nat.pos_of_ne_zero hM0
  have hN1 : 1 ≤ N := Nat.pos_of_ne_zero hN0
  by_cases hX_large : X₀_lg ≤ X
  · -- Large X ≥ X₀_lg: dyadic decomposition + small/large blocks + smoothing boundary
    let K : ℕ := 40000
    let L : ℕ := ⌊(X : ℝ) ^ (9996 / 10000 : ℝ) / (2 * (K : ℝ))⌋₊
    have h2KL_R : ((2 * K * L : ℕ) : ℝ) ≤ (X : ℝ) ^ (9996 / 10000 : ℝ) := by
      push_cast
      have hfl : (L : ℝ) ≤ (X : ℝ) ^ (9996 / 10000 : ℝ) / (2 * (K : ℝ)) :=
        Nat.floor_le (by dsimp only [K]; positivity)
      have hK0 : (2 * (K : ℝ)) ≠ 0 := by dsimp only [K]; norm_num
      calc 2 * (K : ℝ) * (L : ℝ) ≤ 2 * (K : ℝ) * ((X : ℝ) ^ (9996 / 10000 : ℝ) / (2 * (K : ℝ))) :=
            mul_le_mul_of_nonneg_left hfl (by dsimp only [K]; positivity)
        _ = (X : ℝ) ^ (9996 / 10000 : ℝ) := mul_div_cancel₀ _ hK0
    have hKL_leX : K * L ≤ X := by
      have hle : ((K * L : ℕ) : ℝ) ≤ (X : ℝ) := by
        have h1 : ((K * L : ℕ) : ℝ) ≤ ((2 * K * L : ℕ) : ℝ) := by exact_mod_cast (by omega : K * L ≤ 2 * K * L)
        have h2 : (X : ℝ) ^ (9996 / 10000 : ℝ) ≤ (X : ℝ) := by
          conv_rhs => rw [← Real.rpow_one (X : ℝ)]
          exact Real.rpow_le_rpow_of_exponent_le hX_ge1 (by norm_num)
        exact h1.trans (h2KL_R.trans h2)
      exact_mod_cast hle
    -- Boundary error bound for any 1-bounded α', β'
    have hbdry_bound : ∀ α' β' : ℕ → ℝ, (∀ m, |α' m| ≤ 1) → (∀ n, |β' n| ≤ 1) →
        |∑ m ∈ Finset.Icc 1 M, ∑ n ∈ Finset.Icc 1 N,
          if Nat.Coprime m n then α' m * β' n * (quadCount g X (m * n) - smoothQuadCount g K L X (m * n)) else 0| ≤
        C_bdry * (X : ℝ) ^ (9998 / 10000 : ℝ) := by
      intro α' β' hα' hβ'
      have hbb := bilinear_smooth_boundary_bound g K L X M N α' β' hα' hβ' hKL_leX
      dsimp only at hbb
      set Bset := (Finset.Icc (1 - (K : ℤ) * (L : ℤ)) ((X : ℤ) + (K : ℤ) * (L : ℤ))).filter
        (fun x : ℤ => x < 1 + (K : ℤ) * (L : ℤ) ∨ (X : ℤ) - (K : ℤ) * (L : ℤ) < x)
      have hB_card : (Bset.card : ℝ) ≤ 2 * (X : ℝ) ^ (9996 / 10000 : ℝ) := by
        have hsub : Bset ⊆ Finset.Icc (1 - (K : ℤ) * (L : ℤ)) ((K : ℤ) * (L : ℤ)) ∪
            Finset.Icc ((X : ℤ) - (K : ℤ) * (L : ℤ) + 1) ((X : ℤ) + (K : ℤ) * (L : ℤ)) := by
          intro x hx
          simp only [Bset, Finset.mem_filter, Finset.mem_Icc, Finset.mem_union] at hx ⊢
          rcases hx.2 with h1 | h2
          · exact Or.inl ⟨hx.1.1, by omega⟩
          · exact Or.inr ⟨by omega, hx.1.2⟩
        have hc1 : Bset.card ≤ 4 * K * L := by
          calc Bset.card ≤ (Finset.Icc (1 - (K : ℤ) * (L : ℤ)) ((K : ℤ) * (L : ℤ))).card +
                (Finset.Icc ((X : ℤ) - (K : ℤ) * (L : ℤ) + 1) ((X : ℤ) + (K : ℤ) * (L : ℤ))).card :=
              (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
            _ = 2 * K * L + 2 * K * L := by rw [Int.card_Icc, Int.card_Icc]; omega
            _ = 4 * K * L := by ring
        calc (Bset.card : ℝ) ≤ ((4 * K * L : ℕ) : ℝ) := by exact_mod_cast hc1
          _ = 2 * ((2 * K * L : ℕ) : ℝ) := by push_cast; ring
          _ ≤ 2 * (X : ℝ) ^ (9996 / 10000 : ℝ) := mul_le_mul_of_nonneg_left h2KL_R (by norm_num)
      have hpt : ∀ x ∈ Bset, (((g.eval x).natAbs.divisors.card : ℝ) ^ 2) ≤
          Cd ^ 2 * C_g ^ (2 / 100000 : ℝ) * (X : ℝ) ^ (4 / 100000 : ℝ) := by
        intro x hx
        by_cases h0 : (g.eval x).natAbs = 0
        · rw [h0]; simp; positivity
        have hpos : 1 ≤ (g.eval x).natAbs := Nat.pos_of_ne_zero h0
        have hxI := (Finset.mem_Icc.mp (Finset.mem_filter.mp hx).1)
        have hx_abs : |(x : ℝ)| ≤ 2 * (X : ℝ) := by
          have hKL_Z : (K : ℤ) * (L : ℤ) ≤ (X : ℤ) := by exact_mod_cast hKL_leX
          have h1 : -(2 * (X : ℤ)) ≤ x ∧ x ≤ 2 * (X : ℤ) := by omega
          rw [abs_le]
          constructor
          · exact_mod_cast h1.1
          · exact_mod_cast h1.2
        have hgx : ((g.eval x).natAbs : ℝ) ≤ C_g * (X : ℝ) ^ 2 := by
          have h1 : ((g.eval x).natAbs : ℝ) = |(g.a : ℝ) * (x : ℝ) ^ 2 + (g.b : ℝ) * (x : ℝ) + (g.c : ℝ)| := by
            rw [← Int.cast_natCast (R := ℝ), ← Int.abs_eq_natAbs, Int.cast_abs]
            unfold QuadPoly.eval; push_cast; rfl
          rw [h1]
          have ht1 : |(g.a : ℝ) * (x : ℝ) ^ 2| ≤ 4 * (g.a : ℝ) * (X : ℝ) ^ 2 := by
            rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _), abs_pow]
            have hsq : |(x : ℝ)| ^ 2 ≤ (2 * (X : ℝ)) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hx_abs 2
            nlinarith [Nat.cast_nonneg (α := ℝ) g.a]
          have ht2 : |(g.b : ℝ) * (x : ℝ)| ≤ 2 * (g.b.natAbs : ℝ) * (X : ℝ) ^ 2 := by
            rw [abs_mul, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
            have hXsq : (X : ℝ) ≤ (X : ℝ) ^ 2 := by nlinarith
            nlinarith [Nat.cast_nonneg (α := ℝ) g.b.natAbs]
          have ht3 : |(g.c : ℝ)| ≤ (g.c.natAbs : ℝ) * (X : ℝ) ^ 2 := by
            rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
            have h1X2 : (1 : ℝ) ≤ (X : ℝ) ^ 2 := by nlinarith
            nlinarith [Nat.cast_nonneg (α := ℝ) g.c.natAbs]
          have htri : |(g.a : ℝ) * (x : ℝ) ^ 2 + (g.b : ℝ) * (x : ℝ) + (g.c : ℝ)| ≤
              |(g.a : ℝ) * (x : ℝ) ^ 2| + |(g.b : ℝ) * (x : ℝ)| + |(g.c : ℝ)| :=
            (abs_add_le ((g.a : ℝ) * (x : ℝ) ^ 2 + (g.b : ℝ) * (x : ℝ)) (g.c : ℝ)).trans
              (add_le_add (abs_add_le ((g.a : ℝ) * (x : ℝ) ^ 2) ((g.b : ℝ) * (x : ℝ))) le_rfl)
          dsimp only [C_g]; nlinarith [sq_nonneg (X : ℝ)]
        have hd := (hdiv _ hpos).trans (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (by positivity) hgx (by norm_num)) hCd.le)
        calc ((g.eval x).natAbs.divisors.card : ℝ) ^ 2
            ≤ (Cd * (C_g * (X : ℝ) ^ 2) ^ (1 / 100000 : ℝ)) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hd 2
          _ = Cd ^ 2 * ((C_g * (X : ℝ) ^ 2) ^ (1 / 100000 : ℝ)) ^ 2 := by ring
          _ = Cd ^ 2 * (C_g * (X : ℝ) ^ 2) ^ (2 / 100000 : ℝ) := by
              rw [← Real.rpow_natCast ((C_g * (X : ℝ) ^ 2) ^ _) 2, ← Real.rpow_mul (by positivity)]; norm_num
          _ = Cd ^ 2 * C_g ^ (2 / 100000 : ℝ) * (X : ℝ) ^ (4 / 100000 : ℝ) := by
              rw [Real.mul_rpow (by positivity) (by positivity),
                ← Real.rpow_natCast (X : ℝ) 2, ← Real.rpow_mul hX_pos.le]; norm_num; ring
      refine hbb.trans ?_
      calc ∑ x ∈ Bset, (((g.eval x).natAbs.divisors.card : ℝ) ^ 2)
          ≤ ∑ _x ∈ Bset, (Cd ^ 2 * C_g ^ (2 / 100000 : ℝ) * (X : ℝ) ^ (4 / 100000 : ℝ)) := Finset.sum_le_sum hpt
        _ = (Bset.card : ℝ) * (Cd ^ 2 * C_g ^ (2 / 100000 : ℝ) * (X : ℝ) ^ (4 / 100000 : ℝ)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (2 * (X : ℝ) ^ (9996 / 10000 : ℝ)) * (Cd ^ 2 * C_g ^ (2 / 100000 : ℝ) * (X : ℝ) ^ (4 / 100000 : ℝ)) :=
            mul_le_mul_of_nonneg_right hB_card (by positivity)
        _ = C_bdry * ((X : ℝ) ^ (9996 / 10000 : ℝ) * (X : ℝ) ^ (4 / 100000 : ℝ)) := by dsimp only [C_bdry]; ring
        _ = C_bdry * (X : ℝ) ^ (99964 / 100000 : ℝ) := by rw [← Real.rpow_add hX_pos]; norm_num
        _ ≤ C_bdry * (X : ℝ) ^ (9998 / 10000 : ℝ) :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hX_ge1 (by norm_num)) hCbdry_pos.le
    -- Dyadic partition of [1, M] and [1, N]
    let S_M : ℕ → Finset ℕ := fun j => Finset.Icc (2 ^ j) (min M (2 ^ (j + 1) - 1))
    let S_N : ℕ → Finset ℕ := fun k => Finset.Icc (2 ^ k) (min N (2 ^ (k + 1) - 1))
    let J_M := Finset.range (Nat.log 2 M + 1)
    let J_N := Finset.range (Nat.log 2 N + 1)
    have hM_part : Finset.Icc 1 M = J_M.biUnion S_M := dyadic_partition_Icc M hM1
    have hN_part : Finset.Icc 1 N = J_N.biUnion S_N := dyadic_partition_Icc N hN1
    have hM_disj := dyadic_partition_pairwiseDisjoint M
    have hN_disj := dyadic_partition_pairwiseDisjoint N
    have hj_bound : ∀ j ∈ J_M,
        |∑ m ∈ S_M j, ∑ n ∈ Finset.Icc 1 N,
          if Nat.Coprime m n then α m * β n * quadRem g X (m * n) else 0| ≤
        ((J_N.card : ℝ) * (C_sm + C_lg) + C_bdry) * (X : ℝ) ^ (9998 / 10000 : ℝ) := by
      intro j hj
      have hj_le : 2 ^ j ≤ M := by
        have hlt : j ≤ Nat.log 2 M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        exact (Nat.pow_le_pow_right (by norm_num) hlt).trans (Nat.pow_log_le_self 2 hM0)
      have hM0_hi : ((2 ^ j : ℕ) : ℝ) ≤ (X : ℝ) ^ (9985 / 10000 : ℝ) :=
        (by exact_mod_cast hj_le : ((2 ^ j : ℕ) : ℝ) ≤ (M : ℝ)).trans hM_hi
      have hM0_ge1 : 1 ≤ 2 ^ j := Nat.one_le_two_pow
      have hMhi_lt : min M (2 ^ (j + 1) - 1) < 2 * 2 ^ j := by
        have : 2 ^ (j + 1) = 2 * 2 ^ j := by ring
        have : 1 ≤ 2 ^ (j + 1) := Nat.one_le_two_pow
        exact lt_of_le_of_lt (min_le_right _ _) (by omega)
      let K_sm := J_N.filter (fun k => ((2 ^ j : ℕ) : ℝ) * ((2 ^ k : ℕ) : ℝ) ≤ (X : ℝ) ^ (9995 / 10000 : ℝ))
      let K_lg := J_N.filter (fun k => ¬(((2 ^ j : ℕ) : ℝ) * ((2 ^ k : ℕ) : ℝ) ≤ (X : ℝ) ^ (9995 / 10000 : ℝ)))
      have hJN_union : J_N = K_sm ∪ K_lg := by ext k; simp only [K_sm, K_lg, Finset.mem_union, Finset.mem_filter]; tauto
      have hK_disj : Disjoint K_sm K_lg := by
        rw [Finset.disjoint_left]; intro k h1 h2
        exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
      have hsplit_j :
          ∑ m ∈ S_M j, ∑ n ∈ Finset.Icc 1 N, (if Nat.Coprime m n then α m * β n * quadRem g X (m * n) else 0) =
          (∑ k ∈ K_sm, ∑ m ∈ S_M j, ∑ n ∈ S_N k, if Nat.Coprime m n then α m * β n * quadRem g X (m * n) else 0) +
          (∑ k ∈ K_lg, ∑ m ∈ S_M j, ∑ n ∈ S_N k, if Nat.Coprime m n then α m * β n * quadRem g X (m * n) else 0) := by
        have h1 : ∀ m ∈ S_M j,
            ∑ n ∈ Finset.Icc 1 N, (if Nat.Coprime m n then α m * β n * quadRem g X (m * n) else 0) =
            ∑ k ∈ J_N, ∑ n ∈ S_N k, (if Nat.Coprime m n then α m * β n * quadRem g X (m * n) else 0) := fun m _ => by
          rw [hN_part, Finset.sum_biUnion hN_disj]
        rw [Finset.sum_congr rfl h1, Finset.sum_comm, hJN_union, Finset.sum_union hK_disj]
      rw [hsplit_j]
      -- Bound small blocks
      have hsm_part :
          |∑ k ∈ K_sm, ∑ m ∈ S_M j, ∑ n ∈ S_N k, if Nat.Coprime m n then α m * β n * quadRem g X (m * n) else 0| ≤
          (K_sm.card : ℝ) * (C_sm * (X : ℝ) ^ (9998 / 10000 : ℝ)) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        have hpt : ∀ k ∈ K_sm,
            |∑ m ∈ S_M j, ∑ n ∈ S_N k, if Nat.Coprime m n then α m * β n * quadRem g X (m * n) else 0| ≤
            C_sm * (X : ℝ) ^ (9998 / 10000 : ℝ) := by
          intro k hk
          have hN0_ge1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
          have hNhi_lt : min N (2 ^ (k + 1) - 1) < 2 * 2 ^ k := by
            have : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
            have : 1 ≤ 2 ^ (k + 1) := Nat.one_le_two_pow
            exact lt_of_le_of_lt (min_le_right _ _) (by omega)
          have hprod_le := (Finset.mem_filter.mp hk).2
          have hbd := hsm_blk X (2 ^ j) (min M (2 ^ (j + 1) - 1)) (2 ^ k) (min N (2 ^ (k + 1) - 1))
            α β hX_ge2 hM0_ge1 hMhi_lt hN0_ge1 hNhi_lt hprod_le hα hβ hα_sf
            (fun n hn => ⟨(hβ_sf n hn).1, (hβ_sf n hn).2.1⟩)
          exact hbd.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hX_ge1 (by norm_num)) hCsm.le)
        exact (Finset.sum_le_sum hpt).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])
      -- Bound large blocks: split quadRem = (quadCount - smoothQuadCount) + (smoothQuadCount - main)
      have hlg_part :
          |∑ k ∈ K_lg, ∑ m ∈ S_M j, ∑ n ∈ S_N k, if Nat.Coprime m n then α m * β n * quadRem g X (m * n) else 0| ≤
          C_bdry * (X : ℝ) ^ (9998 / 10000 : ℝ) + (K_lg.card : ℝ) * (C_lg * (X : ℝ) ^ (9998 / 10000 : ℝ)) := by
        let U_N : Finset ℕ := K_lg.biUnion S_N
        let α_j : ℕ → ℝ := fun m => if m ∈ S_M j then α m else 0
        let β_j : ℕ → ℝ := fun n => if n ∈ U_N then β n else 0
        have hα_j : ∀ m, |α_j m| ≤ 1 := fun m => by dsimp only [α_j]; split_ifs; exact hα m; norm_num
        have hβ_j : ∀ n, |β_j n| ≤ 1 := fun n => by dsimp only [β_j]; split_ifs; exact hβ n; norm_num
        have hdisj_lg : Set.PairwiseDisjoint (↑K_lg) S_N :=
          hN_disj.subset (by intro k hk; exact (Finset.mem_filter.mp hk).1)
        have hSM_sub : S_M j ⊆ Finset.Icc 1 M := by
          rw [hM_part]; exact Finset.subset_biUnion_of_mem S_M hj
        have hUN_sub : U_N ⊆ Finset.Icc 1 N := by
          rw [hN_part]; exact Finset.biUnion_subset_biUnion_of_subset_left S_N (Finset.filter_subset _ _)
        have hrewrite_sum : ∀ F : ℕ → ℝ,
            ∑ k ∈ K_lg, ∑ m ∈ S_M j, ∑ n ∈ S_N k, (if Nat.Coprime m n then α m * β n * F (m * n) else 0) =
            ∑ m ∈ Finset.Icc 1 M, ∑ n ∈ Finset.Icc 1 N, (if Nat.Coprime m n then α_j m * β_j n * F (m * n) else 0) := by
          intro F
          rw [Finset.sum_comm]
          have hinner : ∀ m ∈ S_M j,
              ∑ k ∈ K_lg, ∑ n ∈ S_N k, (if Nat.Coprime m n then α m * β n * F (m * n) else 0) =
              ∑ n ∈ Finset.Icc 1 N, (if Nat.Coprime m n then α_j m * β_j n * F (m * n) else 0) := by
            intro m hm
            rw [← Finset.sum_biUnion hdisj_lg]
            symm
            rw [← Finset.sum_subset hUN_sub]
            · refine Finset.sum_congr rfl fun n hn => ?_
              dsimp only [α_j, β_j]; rw [if_pos hm, if_pos hn]
            · intro n _ hnot; dsimp only [β_j]; rw [if_neg hnot]; simp
          rw [Finset.sum_congr rfl hinner]
          exact Finset.sum_subset hSM_sub fun m _ hnot => by
            refine Finset.sum_eq_zero fun n _ => ?_
            dsimp only [α_j]; rw [if_neg hnot]; simp
        have hdecomp :
            (∑ k ∈ K_lg, ∑ m ∈ S_M j, ∑ n ∈ S_N k, if Nat.Coprime m n then α m * β n * quadRem g X (m * n) else 0) =
            (∑ m ∈ Finset.Icc 1 M, ∑ n ∈ Finset.Icc 1 N,
              if Nat.Coprime m n then α_j m * β_j n * (quadCount g X (m * n) - smoothQuadCount g K L X (m * n)) else 0) +
            (∑ k ∈ K_lg, ∑ m ∈ S_M j, ∑ n ∈ S_N k,
              if Nat.Coprime m n then α m * β n * (smoothQuadCount g K L X (m * n) -
                (X : ℝ) * (g.rho (m * n) : ℝ) / ((m * n : ℕ) : ℝ)) else 0) := by
          rw [← hrewrite_sum (fun d => quadCount g X d - smoothQuadCount g K L X d)]
          simp only [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => ?_
          split_ifs
          · unfold quadRem; ring
          · ring
        rw [hdecomp]
        refine (abs_add_le _ _).trans (add_le_add (hbdry_bound α_j β_j hα_j hβ_j) ?_)
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        have hpt : ∀ k ∈ K_lg,
            |∑ m ∈ S_M j, ∑ n ∈ S_N k,
              if Nat.Coprime m n then α m * β n * (smoothQuadCount g K L X (m * n) -
                (X : ℝ) * (g.rho (m * n) : ℝ) / ((m * n : ℕ) : ℝ)) else 0| ≤
            C_lg * (X : ℝ) ^ (9998 / 10000 : ℝ) := by
          intro k hk
          have hk_J := (Finset.mem_filter.mp hk).1
          have hk_le : 2 ^ k ≤ N := by
            have hlt : k ≤ Nat.log 2 N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk_J)
            exact (Nat.pow_le_pow_right (by norm_num) hlt).trans (Nat.pow_log_le_self 2 hN0)
          have hN0_hi : ((2 ^ k : ℕ) : ℝ) ≤ (X : ℝ) ^ (835 / 10000 : ℝ) :=
            (by exact_mod_cast hk_le : ((2 ^ k : ℕ) : ℝ) ≤ (N : ℝ)).trans hN_hi
          have hN0_ge1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
          have hNhi_lt : min N (2 ^ (k + 1) - 1) < 2 * 2 ^ k := by
            have : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
            have : 1 ≤ 2 ^ (k + 1) := Nat.one_le_two_pow
            exact lt_of_le_of_lt (min_le_right _ _) (by omega)
          have hprod_ge : (X : ℝ) ^ (9995 / 10000 : ℝ) ≤ ((2 ^ j : ℕ) : ℝ) * ((2 ^ k : ℕ) : ℝ) :=
            le_of_not_ge (Finset.mem_filter.mp hk).2
          exact hlg_blk X (2 ^ j) (min M (2 ^ (j + 1) - 1)) (2 ^ k) (min N (2 ^ (k + 1) - 1))
            α β hX_large hM0_ge1 hMhi_lt hM0_hi hN0_ge1 hNhi_lt hN0_hi hprod_ge hα hβ hα_sf hβ_sf
        exact (Finset.sum_le_sum hpt).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])
      have hK_sm_le : (K_sm.card : ℝ) ≤ (J_N.card : ℝ) := by exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
      have hK_lg_le : (K_lg.card : ℝ) ≤ (J_N.card : ℝ) := by exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
      refine (abs_add_le _ _).trans ((add_le_add hsm_part hlg_part).trans ?_)
      have h1 : (K_sm.card : ℝ) * (C_sm * (X : ℝ) ^ (9998 / 10000 : ℝ)) ≤
          (J_N.card : ℝ) * (C_sm * (X : ℝ) ^ (9998 / 10000 : ℝ)) :=
        mul_le_mul_of_nonneg_right hK_sm_le (by positivity)
      have h2 : (K_lg.card : ℝ) * (C_lg * (X : ℝ) ^ (9998 / 10000 : ℝ)) ≤
          (J_N.card : ℝ) * (C_lg * (X : ℝ) ^ (9998 / 10000 : ℝ)) :=
        mul_le_mul_of_nonneg_right hK_lg_le (by positivity)
      linarith
    -- Sum over j ∈ J_M and bound J_M.card, J_N.card ≤ 3 * log X
    have hlog_card : ∀ t : ℕ, 1 ≤ t → t ≤ X → ((Nat.log 2 t + 1 : ℕ) : ℝ) ≤ 3 * Real.log (X : ℝ) := by
      intro t ht1 htX
      have hpow : (2 : ℝ) ^ (Nat.log 2 t) ≤ (X : ℝ) := by
        exact_mod_cast (Nat.pow_log_le_self 2 (by omega)).trans htX
      have hlog_pow : (Nat.log 2 t : ℝ) * Real.log 2 ≤ Real.log (X : ℝ) := by
        have h := Real.log_le_log (by positivity) hpow
        rwa [Real.log_pow] at h
      have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
      have hlogX1 : (1 : ℝ) ≤ Real.log (X : ℝ) := by
        have hX8 : (10 ^ 8 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (le_trans hX₀_lg hX_large)
        have he : Real.exp 1 ≤ (X : ℝ) := by linarith [Real.exp_one_lt_d9]
        have h := Real.log_le_log (Real.exp_pos 1) he
        rwa [Real.log_exp] at h
      push_cast; nlinarith
    have hJM_le : (J_M.card : ℝ) ≤ 3 * Real.log (X : ℝ) := by
      dsimp only [J_M]; rw [Finset.card_range]; exact hlog_card M hM1 hM_leX
    have hJN_le : (J_N.card : ℝ) ≤ 3 * Real.log (X : ℝ) := by
      dsimp only [J_N]; rw [Finset.card_range]; exact hlog_card N hN1 hN_leX
    have hJM_ge1 : (1 : ℝ) ≤ (J_M.card : ℝ) := by dsimp only [J_M]; rw [Finset.card_range]; push_cast; linarith
    have hJN_ge1 : (1 : ℝ) ≤ (J_N.card : ℝ) := by dsimp only [J_N]; rw [Finset.card_range]; push_cast; linarith
    have hprod_J : (J_M.card : ℝ) * (J_N.card : ℝ) ≤ 9 * Clog * (X : ℝ) ^ (1 / 10000 : ℝ) := by
      have hlog2_le : (Real.log (X : ℝ)) ^ 2 ≤ Clog * (X : ℝ) ^ (1 / 10000 : ℝ) := by
        have h := hlog_bd (X : ℝ) hX_ge1
        rwa [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at h
      calc (J_M.card : ℝ) * (J_N.card : ℝ)
          ≤ (3 * Real.log (X : ℝ)) * (3 * Real.log (X : ℝ)) :=
            mul_le_mul hJM_le hJN_le (by positivity) (by linarith)
        _ = 9 * (Real.log (X : ℝ)) ^ 2 := by ring
        _ ≤ 9 * (Clog * (X : ℝ) ^ (1 / 10000 : ℝ)) := mul_le_mul_of_nonneg_left hlog2_le (by norm_num)
        _ = 9 * Clog * (X : ℝ) ^ (1 / 10000 : ℝ) := by ring
    rw [hM_part, Finset.sum_biUnion hM_disj]
    calc |∑ j ∈ J_M, ∑ m ∈ S_M j, ∑ n ∈ Finset.Icc 1 N,
            if Nat.Coprime m n then α m * β n * quadRem g X (m * n) else 0|
        ≤ ∑ j ∈ J_M, |∑ m ∈ S_M j, ∑ n ∈ Finset.Icc 1 N,
            if Nat.Coprime m n then α m * β n * quadRem g X (m * n) else 0| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j ∈ J_M, (((J_N.card : ℝ) * (C_sm + C_lg) + C_bdry) * (X : ℝ) ^ (9998 / 10000 : ℝ)) :=
            Finset.sum_le_sum hj_bound
      _ = (J_M.card : ℝ) * (((J_N.card : ℝ) * (C_sm + C_lg) + C_bdry) * (X : ℝ) ^ (9998 / 10000 : ℝ)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((J_M.card : ℝ) * (J_N.card : ℝ)) * (C_sm + C_lg + C_bdry) * (X : ℝ) ^ (9998 / 10000 : ℝ) := by
            have hcb : C_bdry ≤ (J_N.card : ℝ) * C_bdry := le_mul_of_one_le_left hCbdry_pos.le hJN_ge1
            have h1 : (J_N.card : ℝ) * (C_sm + C_lg) + C_bdry ≤ (J_N.card : ℝ) * (C_sm + C_lg + C_bdry) := by linarith
            have h2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ (X : ℝ) ^ (9998 / 10000 : ℝ))) (Nat.cast_nonneg (α := ℝ) J_M.card)
            linarith
      _ ≤ (9 * Clog * (X : ℝ) ^ (1 / 10000 : ℝ)) * (C_sm + C_lg + C_bdry) * (X : ℝ) ^ (9998 / 10000 : ℝ) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hprod_J (by positivity)) (by positivity)
      _ = (9 * Clog * (C_sm + C_lg + C_bdry)) * ((X : ℝ) ^ (1 / 10000 : ℝ) * (X : ℝ) ^ (9998 / 10000 : ℝ)) := by ring
      _ = (9 * Clog * (C_sm + C_lg + C_bdry)) * (X : ℝ) ^ (9999 / 10000 : ℝ) := by
            rw [← Real.rpow_add hX_pos]; norm_num
      _ ≤ C_big * (X : ℝ) ^ (9999 / 10000 : ℝ) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            exact le_trans (by linarith) (le_max_right _ _)
  · -- Small X < X₀_lg: trivial O(X^4) bound
    have hX_lt : (X : ℝ) ≤ (X₀_lg : ℝ) := by exact_mod_cast (by omega : X ≤ X₀_lg)
    have hpt : ∀ m ∈ Finset.Icc 1 M, ∀ n ∈ Finset.Icc 1 N,
        |if Nat.Coprime m n then α m * β n * quadRem g X (m * n) else 0| ≤ (X : ℝ) ^ 2 := by
      intro m hm n hn
      split_ifs
      · have hmI := Finset.mem_Icc.mp hm
        have hnI := Finset.mem_Icc.mp hn
        have hrem := abs_quadRem_le_rho g X (Nat.mul_pos hmI.1 hnI.1)
        have hrho_le : g.rho (m * n) ≤ m * n := by
          unfold QuadPoly.rho QuadPoly.rootSet
          exact (Finset.card_filter_le _ _).trans (by rw [Finset.card_range])
        have hmn_le : ((m * n : ℕ) : ℝ) ≤ (X : ℝ) ^ 2 := by
          have : m * n ≤ X * X := Nat.mul_le_mul (hmI.2.trans hM_leX) (hnI.2.trans hN_leX)
          have hcast : ((m * n : ℕ) : ℝ) ≤ ((X * X : ℕ) : ℝ) := by exact_mod_cast this
          simpa [sq, Nat.cast_mul] using hcast
        rw [abs_mul, abs_mul]
        have h1 : |α m| * |β n| ≤ 1 := by nlinarith [hα m, hβ n, abs_nonneg (α m), abs_nonneg (β n)]
        have h2 : |quadRem g X (m * n)| ≤ (X : ℝ) ^ 2 :=
          hrem.trans ((by exact_mod_cast hrho_le : (g.rho (m * n) : ℝ) ≤ ((m * n : ℕ) : ℝ)).trans hmn_le)
        nlinarith [abs_nonneg (quadRem g X (m * n))]
      · rw [abs_zero]; positivity
    have hsum_le : |∑ m ∈ Finset.Icc 1 M, ∑ n ∈ Finset.Icc 1 N,
        if Nat.Coprime m n then α m * β n * quadRem g X (m * n) else 0| ≤ (X : ℝ) ^ 4 := by
      calc |∑ m ∈ Finset.Icc 1 M, ∑ n ∈ Finset.Icc 1 N, _|
          ≤ ∑ m ∈ Finset.Icc 1 M, ∑ n ∈ Finset.Icc 1 N,
              |if Nat.Coprime m n then α m * β n * quadRem g X (m * n) else 0| :=
            (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun _ _ => Finset.abs_sum_le_sum_abs _ _)
        _ ≤ ∑ _m ∈ Finset.Icc 1 M, ∑ _n ∈ Finset.Icc 1 N, (X : ℝ) ^ 2 :=
            Finset.sum_le_sum fun m hm => Finset.sum_le_sum fun n hn => hpt m hm n hn
        _ = (M : ℝ) * ((N : ℝ) * (X : ℝ) ^ 2) := by
            simp only [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
        _ ≤ (X : ℝ) * ((X : ℝ) * (X : ℝ) ^ 2) :=
            mul_le_mul (by exact_mod_cast hM_leX) (mul_le_mul_of_nonneg_right (by exact_mod_cast hN_leX) (by positivity))
              (by positivity) hX_pos.le
        _ = (X : ℝ) ^ 4 := by ring
    have hX4_le : (X : ℝ) ^ 4 ≤ (X₀_lg : ℝ) ^ 4 * (X : ℝ) ^ (9999 / 10000 : ℝ) := by
      have h1 : (X : ℝ) ^ 4 ≤ (X₀_lg : ℝ) ^ 4 := pow_le_pow_left₀ hX_pos.le hX_lt 4
      have h2 : (1 : ℝ) ≤ (X : ℝ) ^ (9999 / 10000 : ℝ) := Real.one_le_rpow hX_ge1 (by norm_num)
      exact h1.trans (le_mul_of_one_le_right (by positivity) h2)
    have hC_ge : (X₀_lg : ℝ) ^ 4 ≤ C_big := le_trans (by linarith) (le_max_left _ _)
    exact hsum_le.trans (hX4_le.trans (mul_le_mul_of_nonneg_right hC_ge (by positivity)))

end Iwaniec1978
