import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace Z085Aux

private lemma sum_three_quarters_le (n : ℕ) :
    ∑ k ∈ Finset.range n, ((3 / 4 : ℝ) ^ k) ≤ 4 := by
  have hexact : ∑ k ∈ Finset.range n, ((3 / 4 : ℝ) ^ k) = 4 * (1 - (3 / 4 : ℝ) ^ n) := by
    induction n with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ih, pow_succ]
      ring
  rw [hexact]
  have hnn : (0 : ℝ) ≤ (3 / 4 : ℝ) ^ n := by positivity
  linarith

private lemma two_rpow_neg_half_le : Real.rpow (2 : ℝ) (-(1 / 2 : ℝ)) ≤ 3 / 4 := by
  set r : ℝ := Real.rpow (2 : ℝ) (-(1 / 2 : ℝ))
  have hr_nn : 0 ≤ r := Real.rpow_nonneg (by norm_num) _
  have hr_sq : r ^ 2 = 1 / 2 := by
    rw [sq]
    change (2 : ℝ) ^ (-(1 / 2 : ℝ)) * (2 : ℝ) ^ (-(1 / 2 : ℝ)) = 1 / 2
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    have hneg : -(1 / 2 : ℝ) + -(1 / 2 : ℝ) = -1 := by norm_num
    rw [hneg, Real.rpow_neg_one]
    norm_num
  nlinarith

private lemma rpow_neg_half_nat (k : ℕ) :
    Real.rpow (2 : ℝ) (-((k : ℝ) / 2)) ≤ (3 / 4 : ℝ) ^ k := by
  have hrew : Real.rpow (2 : ℝ) (-((k : ℝ) / 2)) = (Real.rpow (2 : ℝ) (-(1 / 2 : ℝ))) ^ k := by
    change (2 : ℝ) ^ (-((k : ℝ) / 2)) = ((2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ k
    rw [← Real.rpow_natCast ((2 : ℝ) ^ (-(1 / 2 : ℝ))) k,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    congr 1; ring
  rw [hrew]
  exact pow_le_pow_left₀ (Real.rpow_nonneg (by norm_num) _) two_rpow_neg_half_le k

end Z085Aux

theorem Conjectures.TriangleLogSaving.Z085 : (∀ (C0 : ℝ), 0 < C0 →
  ∃ C : ℝ, 0 < C ∧
    ∀ (X U : ℝ) (Jmax : ℕ),
      16 ≤ X → 1 ≤ U → U ≤ X →
      let T0 : ℝ := X / U
      let DX : ℝ := X / (Real.log (2 * X)) ^ 2
      let lowExtra : ℝ :=
        if DX / 2 ≤ T0 then C0 * U * X * (Real.log (2 * X)) ^ 2 else 0
      let highExtra : ℝ :=
        ∑ j : Fin (Jmax + 1),
          if DX / 2 ≤ (2 : ℝ) ^ j.1 * T0
          then Real.rpow (2 : ℝ) (-((j.1 : ℝ) / 2)) * C0 * U * X * (Real.log (2 * X)) ^ 2
          else 0
      lowExtra + highExtra
        ≤ C * U * X * (Real.log (2 * X)) ^ 2 *
            min 1 (Real.sqrt ((Real.log (2 * X)) ^ 2 / U))) := by
  intro C0 hC0
  refine ⟨8 * C0, by positivity, ?_⟩
  intro X U Jmax hX hU hUX T0 DX lowExtra highExtra
  have hX_pos : 0 < X := by linarith
  have hU_pos : 0 < U := by linarith
  have hlog_pos : 0 < Real.log (2 * X) := Real.log_pos (by linarith)
  set M : ℝ := C0 * U * X * (Real.log (2 * X)) ^ 2
  have hM_pos : 0 < M := by positivity
  set R : ℝ := Real.sqrt ((Real.log (2 * X)) ^ 2 / U)
  have hR_nn : 0 ≤ R := Real.sqrt_nonneg _
  have hR_sq : R ^ 2 = (Real.log (2 * X)) ^ 2 / U := Real.sq_sqrt (by positivity)
  have htarget_eq : 8 * C0 * U * X * (Real.log (2 * X)) ^ 2 * min 1 R = 8 * M * min 1 R := by
    dsimp only [M]; ring
  rw [htarget_eq]
  -- Key relation: if DX / 2 ≤ 2^k * T0, then 2^(-k/2) ≤ sqrt 2 * min 1 R
  have hkey : ∀ k : ℕ, DX / 2 ≤ (2 : ℝ) ^ k * T0 →
      Real.rpow (2 : ℝ) (-((k : ℝ) / 2)) ≤ Real.sqrt 2 * min 1 R := by
    intro k hk
    have hpow_ge : 1 ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
    have hle1 : Real.rpow (2 : ℝ) (-((k : ℝ) / 2)) ≤ 1 := by
      change (2 : ℝ) ^ (-((k : ℝ) / 2)) ≤ 1
      calc (2 : ℝ) ^ (-((k : ℝ) / 2)) ≤ (2 : ℝ) ^ (0 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by have : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k; linarith)
        _ = 1 := Real.rpow_zero 2
    -- Clean bound via squares: (2^(-k/2))^2 = 2^(-k) ≤ 2 * R^2
    have hsq : (Real.rpow (2 : ℝ) (-((k : ℝ) / 2))) ^ 2 = ((2 : ℝ) ^ k)⁻¹ := by
      rw [sq]
      change (2 : ℝ) ^ (-((k : ℝ) / 2)) * (2 : ℝ) ^ (-((k : ℝ) / 2)) = ((2 : ℝ) ^ k)⁻¹
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      have harg : -((k : ℝ) / 2) + -((k : ℝ) / 2) = -(k : ℝ) := by ring
      rw [harg, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]
    have hinv_le : ((2 : ℝ) ^ k)⁻¹ ≤ 2 * ((Real.log (2 * X)) ^ 2 / U) := by
      have h1 : X / (2 * (Real.log (2 * X)) ^ 2) ≤ (2 : ℝ) ^ k * (X / U) := by
        dsimp only [DX, T0] at hk
        have heq : X / (Real.log (2 * X)) ^ 2 / 2 = X / (2 * (Real.log (2 * X)) ^ 2) := by ring
        linarith
      have h2 : 1 / (2 * (Real.log (2 * X)) ^ 2) ≤ (2 : ℝ) ^ k / U := by
        have hmul : X * (1 / (2 * (Real.log (2 * X)) ^ 2)) ≤ X * ((2 : ℝ) ^ k / U) := by
          have ha : X * (1 / (2 * (Real.log (2 * X)) ^ 2)) = X / (2 * (Real.log (2 * X)) ^ 2) := by ring
          have hb : X * ((2 : ℝ) ^ k / U) = (2 : ℝ) ^ k * (X / U) := by ring
          linarith
        exact le_of_mul_le_mul_left hmul hX_pos
      have h3 : U ≤ (2 : ℝ) ^ k * (2 * (Real.log (2 * X)) ^ 2) := by
        have hden1 : 0 < 2 * (Real.log (2 * X)) ^ 2 := by positivity
        rw [div_le_div_iff₀ hden1 hU_pos] at h2
        linarith
      rw [inv_eq_one_div, div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ k)]
      have h4 : 2 * ((Real.log (2 * X)) ^ 2 / U) * (2 : ℝ) ^ k =
          ((2 : ℝ) ^ k * (2 * (Real.log (2 * X)) ^ 2)) / U := by ring
      rw [h4, le_div_iff₀ hU_pos]
      linarith
    have hleR : Real.rpow (2 : ℝ) (-((k : ℝ) / 2)) ≤ Real.sqrt 2 * R := by
      have hlhs_nn : 0 ≤ Real.rpow (2 : ℝ) (-((k : ℝ) / 2)) := Real.rpow_nonneg (by norm_num) _
      have hrhs_nn : 0 ≤ Real.sqrt 2 * R := by positivity
      have hsq_le : (Real.rpow (2 : ℝ) (-((k : ℝ) / 2))) ^ 2 ≤ (Real.sqrt 2 * R) ^ 2 := by
        rw [hsq, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), hR_sq]
        exact hinv_le
      nlinarith
    have hsqrt2_ge1 : (1 : ℝ) ≤ Real.sqrt 2 := by
      have hnn : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
      have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      nlinarith
    rw [mul_min_of_nonneg _ _ (Real.sqrt_nonneg 2)]
    exact le_min (by nlinarith) hleR
  -- Rewrite highExtra as M * ∑ j ∈ S, 2^(-j/2)
  set S : Finset (Fin (Jmax + 1)) :=
    Finset.univ.filter (fun j : Fin (Jmax + 1) => DX / 2 ≤ (2 : ℝ) ^ j.1 * T0)
  have hhigh_eq : highExtra = M * ∑ j ∈ S, Real.rpow (2 : ℝ) (-((j.1 : ℝ) / 2)) := by
    dsimp only [highExtra, M]
    rw [Finset.mul_sum, ← Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ => by ring
  have hsqrt2_le : Real.sqrt 2 * 5 ≤ 8 := by
    have hnn : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
    have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    nlinarith
  by_cases hlow : DX / 2 ≤ T0
  · have hlow_eq : lowExtra = M := by dsimp only [lowExtra, M]; simp only [hlow, ↓reduceIte]
    have h1_le : (1 : ℝ) ≤ Real.sqrt 2 * min 1 R := by
      have hk0 := hkey 0 (by simpa using hlow)
      simpa using hk0
    have hsum_le : ∑ j ∈ S, Real.rpow (2 : ℝ) (-((j.1 : ℝ) / 2)) ≤ 4 := by
      calc ∑ j ∈ S, Real.rpow (2 : ℝ) (-((j.1 : ℝ) / 2))
          ≤ ∑ j : Fin (Jmax + 1), Real.rpow (2 : ℝ) (-((j.1 : ℝ) / 2)) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              (fun _ _ _ => Real.rpow_nonneg (by norm_num) _)
        _ ≤ ∑ j : Fin (Jmax + 1), ((3 / 4 : ℝ) ^ j.1) :=
            Finset.sum_le_sum fun j _ => Z085Aux.rpow_neg_half_nat j.1
        _ = ∑ k ∈ Finset.range (Jmax + 1), ((3 / 4 : ℝ) ^ k) := by
            rw [Fin.sum_univ_eq_sum_range]
        _ ≤ 4 := Z085Aux.sum_three_quarters_le (Jmax + 1)
    rw [hlow_eq, hhigh_eq]
    have hmin_nn : 0 ≤ min 1 R := le_min (by norm_num) hR_nn
    have h5 : (5 : ℝ) ≤ 8 * min 1 R := by nlinarith only [h1_le, hsqrt2_le, hmin_nn]
    nlinarith only [hM_pos, hsum_le, h5]
  · have hlow_eq : lowExtra = 0 := by dsimp only [lowExtra]; simp only [hlow, ↓reduceIte]
    rw [hlow_eq, zero_add, hhigh_eq]
    by_cases hne : S.Nonempty
    · set j0 := S.min' hne
      have hj0_mem : j0 ∈ S := Finset.min'_mem S hne
      have hj0_cond : DX / 2 ≤ (2 : ℝ) ^ j0.1 * T0 := (Finset.mem_filter.mp hj0_mem).2
      have hj0_le : Real.rpow (2 : ℝ) (-((j0.1 : ℝ) / 2)) ≤ Real.sqrt 2 * min 1 R :=
        hkey j0.1 hj0_cond
      have hS_sub : S.image (fun j : Fin (Jmax + 1) => j.1 - j0.1) ⊆ Finset.range (Jmax + 1) := by
        intro k hk
        simp only [Finset.mem_image, Finset.mem_range] at hk ⊢
        rcases hk with ⟨j, _, rfl⟩
        omega
      have hinj : Set.InjOn (fun j : Fin (Jmax + 1) => j.1 - j0.1) (S : Set (Fin (Jmax + 1))) := by
        intro a ha b hb hab
        dsimp only at hab
        have ha' : j0.1 ≤ a.1 := Finset.min'_le S a ha
        have hb' : j0.1 ≤ b.1 := Finset.min'_le S b hb
        exact Fin.ext (by omega)
      have hsum_le : ∑ j ∈ S, Real.rpow (2 : ℝ) (-((j.1 : ℝ) / 2)) ≤
          Real.rpow (2 : ℝ) (-((j0.1 : ℝ) / 2)) * 4 := by
        have hfac : ∀ j ∈ S, Real.rpow (2 : ℝ) (-((j.1 : ℝ) / 2)) ≤
            Real.rpow (2 : ℝ) (-((j0.1 : ℝ) / 2)) * ((3 / 4 : ℝ) ^ (j.1 - j0.1)) := by
          intro j hj
          have hge : j0.1 ≤ j.1 := Finset.min'_le S j hj
          have hsplit : Real.rpow (2 : ℝ) (-((j.1 : ℝ) / 2)) =
              Real.rpow (2 : ℝ) (-((j0.1 : ℝ) / 2)) *
              Real.rpow (2 : ℝ) (-(((j.1 - j0.1 : ℕ) : ℝ) / 2)) := by
            change (2 : ℝ) ^ (-((j.1 : ℝ) / 2)) =
              (2 : ℝ) ^ (-((j0.1 : ℝ) / 2)) * (2 : ℝ) ^ (-(((j.1 - j0.1 : ℕ) : ℝ) / 2))
            rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
            congr 1
            have hcast : ((j.1 - j0.1 : ℕ) : ℝ) = (j.1 : ℝ) - (j0.1 : ℝ) := Nat.cast_sub hge
            rw [hcast]; ring
          rw [hsplit]
          exact mul_le_mul_of_nonneg_left (Z085Aux.rpow_neg_half_nat (j.1 - j0.1))
            (Real.rpow_nonneg (by norm_num) _)
        calc ∑ j ∈ S, Real.rpow (2 : ℝ) (-((j.1 : ℝ) / 2))
            ≤ ∑ j ∈ S, Real.rpow (2 : ℝ) (-((j0.1 : ℝ) / 2)) * ((3 / 4 : ℝ) ^ (j.1 - j0.1)) :=
              Finset.sum_le_sum hfac
          _ = Real.rpow (2 : ℝ) (-((j0.1 : ℝ) / 2)) * ∑ j ∈ S, ((3 / 4 : ℝ) ^ (j.1 - j0.1)) := by
              rw [← Finset.mul_sum]
          _ = Real.rpow (2 : ℝ) (-((j0.1 : ℝ) / 2)) *
                ∑ k ∈ S.image (fun j : Fin (Jmax + 1) => j.1 - j0.1), ((3 / 4 : ℝ) ^ k) := by
              rw [Finset.sum_image hinj]
          _ ≤ Real.rpow (2 : ℝ) (-((j0.1 : ℝ) / 2)) *
                ∑ k ∈ Finset.range (Jmax + 1), ((3 / 4 : ℝ) ^ k) := by
              apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg (by norm_num) _)
              exact Finset.sum_le_sum_of_subset_of_nonneg hS_sub (fun _ _ _ => by positivity)
          _ ≤ Real.rpow (2 : ℝ) (-((j0.1 : ℝ) / 2)) * 4 :=
              mul_le_mul_of_nonneg_left (Z085Aux.sum_three_quarters_le (Jmax + 1))
                (Real.rpow_nonneg (by norm_num) _)
      have hmin_nn : 0 ≤ min 1 R := le_min (by norm_num) hR_nn
      have h4 : ∑ j ∈ S, Real.rpow (2 : ℝ) (-((j.1 : ℝ) / 2)) ≤ 8 * min 1 R := by
        nlinarith only [hsum_le, hj0_le, hsqrt2_le, hmin_nn]
      nlinarith only [hM_pos, h4]
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty, mul_zero]
      have hmin_nn : 0 ≤ min 1 R := le_min (by norm_num) hR_nn
      positivity
