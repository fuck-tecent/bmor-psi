import Mathlib
import Conjectures.Goldbach.KcShiftCor147BilinearPrefixSupremum.Defs
import Conjectures.Goldbach.KcShiftProp148WeightedCountSizeX.Minor.SabsPrimX

/-!
# Generalized-δ Absolute Primitive Sum Bound (`SabsPrimXdStmt`)

Adapts `KcShift148.Minor.sabsPrimX` from `δ = 1 / 20` to arbitrary `0 < δ ≤ 39 / 100`,
importing all arithmetic helpers from `KcShiftProp148WeightedCountSizeX.Minor.SabsPrimX`.
-/

noncomputable section

open scoped BigOperators
open Finset

namespace KcShiftCor147

open KcShiftTII KcShiftTII.HA KcShift148 KcShift148.Minor

private lemma sabs_split_d {x ζ A₀ C : ℝ} {N : ℤ} {k a b c₂ d₂ Y : ℕ}
    {lam : ℕ → ℝ} {η ψ : ℝ → ℝ} {h α β : ℕ → ℂ}
    (hN : N ≠ 0) (hη : IsBump η) (hψ : IsCutoff ψ)
    (hA₀_pos : 0 < A₀) (hL1 : 1 ≤ Real.log x) (hY1 : 1 ≤ Y)
    (hh : ∀ a', ‖h a'‖ ≤ 1) (hαb : ∀ m, ‖α m‖ ≤ Real.log x ^ C)
    (hβb : ∀ n, ‖β n‖ ≤ Real.log x ^ C) :
    let L := Real.log x
    let I₁' := Finset.Ioc a b
    let I₂ := Finset.Ioc c₂ d₂
    let DiagSum : ℝ :=
      ∑ a' ∈ AYX x N k lam Y, ∑ b' ∈ AYX x N k lam Y,
        if Nat.Coprime a' b' then
          ∑ m ∈ I₁', ∑ r ∈ I₁', ∑ n ∈ I₂, ∑ s ∈ I₂,
            if (b' : ℤ) * m * n - (a' : ℤ) * r * s = N * ((b' : ℤ) - (a' : ℤ)) then (1 : ℝ) else 0
        else 0
    let WinSum : ℝ :=
      ∑ a' ∈ AYX x N k lam Y, ∑ b' ∈ AYX x N k lam Y,
        ∑ m ∈ I₁', ∑ r ∈ I₁', ∑ n ∈ I₂, ∑ s ∈ I₂,
          if N ∣ (b' : ℤ) * ((m * n : ℕ) : ℤ) - (a' : ℤ) * ((r * s : ℕ) : ℤ) ∧
              |(b' : ℤ) * ((m * n : ℕ) : ℤ) - (a' : ℤ) * ((r * s : ℕ) : ℤ)| ≤ 5 * |N| * (Y : ℤ)
          then (1 : ℝ) else 0
    SabsPrimX x N k lam η ψ A₀ ζ h a b c₂ d₂ Y α β ≤
      L ^ (4 * C) * (DiagSum + (16 * L ^ (3 * A₀) / (Y : ℝ)) * WinSum) := by
  classical
  intro L I₁' I₂ DiagSum WinSum
  have hLpos : 0 < L := by linarith
  have hL4C : L ^ (4 * C) = L ^ C * L ^ C * L ^ C * L ^ C := by
    rw [show 4 * C = C + C + C + C by ring, Real.rpow_add hLpos, Real.rpow_add hLpos,
      Real.rpow_add hLpos]
  have hRHS : L ^ (4 * C) * (DiagSum + (16 * L ^ (3 * A₀) / (Y : ℝ)) * WinSum) =
      ∑ a' ∈ AYX x N k lam Y, ∑ b' ∈ AYX x N k lam Y, L ^ (4 * C) *
        ((if Nat.Coprime a' b' then
          ∑ m ∈ I₁', ∑ r ∈ I₁', ∑ n ∈ I₂, ∑ s ∈ I₂,
            (if (b' : ℤ) * m * n - (a' : ℤ) * r * s = N * ((b' : ℤ) - (a' : ℤ)) then (1 : ℝ) else 0)
          else 0) +
        (16 * L ^ (3 * A₀) / (Y : ℝ)) *
          ∑ m ∈ I₁', ∑ r ∈ I₁', ∑ n ∈ I₂, ∑ s ∈ I₂,
            (if N ∣ (b' : ℤ) * ((m * n : ℕ) : ℤ) - (a' : ℤ) * ((r * s : ℕ) : ℤ) ∧
                |(b' : ℤ) * ((m * n : ℕ) : ℤ) - (a' : ℤ) * ((r * s : ℕ) : ℤ)| ≤ 5 * |N| * (Y : ℤ)
             then (1 : ℝ) else 0)) := by
    dsimp only [DiagSum, WinSum]
    simp only [Finset.mul_sum, mul_add, Finset.sum_add_distrib]
  rw [hRHS]
  unfold SabsPrimX
  refine Finset.sum_le_sum fun a' _ => Finset.sum_le_sum fun b' _ => ?_
  set I₁ := I₁'.filter (fun m => m = 1 ∨ Real.exp (Real.log x ^ ζ) < (m.minFac : ℝ))
  have hterm_le : ∀ m r n s : ℕ,
      (if Nat.Coprime a' b' ∧ Nat.Coprime b' s ∧ Nat.Coprime a' n ∧ Nat.Coprime m s ∧
          Nat.Coprime r n then
        ‖((η ((a' : ℝ) / (Y : ℝ)) * η ((b' : ℝ) / (Y : ℝ)) : ℝ) : ℂ) * h a' * star (h b') *
          α m * star (α r) * β n * star (β s) *
          Hmin x N ψ A₀ Y ((b' : ℤ) * m * n - (a' : ℤ) * r * s) a' b'‖
      else 0) ≤
      L ^ (4 * C) *
        ((if Nat.Coprime a' b' then
            (if (b' : ℤ) * m * n - (a' : ℤ) * r * s = N * ((b' : ℤ) - (a' : ℤ)) then (1 : ℝ) else 0)
          else 0) +
         (16 * L ^ (3 * A₀) / (Y : ℝ)) *
           (if N ∣ (b' : ℤ) * ((m * n : ℕ) : ℤ) - (a' : ℤ) * ((r * s : ℕ) : ℤ) ∧
               |(b' : ℤ) * ((m * n : ℕ) : ℤ) - (a' : ℤ) * ((r * s : ℕ) : ℤ)| ≤ 5 * |N| * (Y : ℤ)
            then (1 : ℝ) else 0)) := by
    intro m r n s
    have hW0 : 0 ≤ (16 * L ^ (3 * A₀) / (Y : ℝ)) *
        (if N ∣ (b' : ℤ) * ((m * n : ℕ) : ℤ) - (a' : ℤ) * ((r * s : ℕ) : ℤ) ∧
            |(b' : ℤ) * ((m * n : ℕ) : ℤ) - (a' : ℤ) * ((r * s : ℕ) : ℤ)| ≤ 5 * |N| * (Y : ℤ)
         then (1 : ℝ) else 0) := by
      split_ifs <;> positivity
    have hD0 : 0 ≤ (if Nat.Coprime a' b' then
        (if (b' : ℤ) * m * n - (a' : ℤ) * r * s = N * ((b' : ℤ) - (a' : ℤ)) then (1 : ℝ) else 0)
      else 0) := by
      split_ifs <;> norm_num
    by_cases hcond : Nat.Coprime a' b' ∧ Nat.Coprime b' s ∧ Nat.Coprime a' n ∧ Nat.Coprime m s ∧
        Nat.Coprime r n
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hcond), ite_eq_left_of_eq_true _ _ (eq_true hcond.1)]
      have hηa := hη.2.2 ((a' : ℝ) / (Y : ℝ))
      have hηb := hη.2.2 ((b' : ℝ) / (Y : ℝ))
      have hcoeff : ‖((η ((a' : ℝ) / (Y : ℝ)) * η ((b' : ℝ) / (Y : ℝ)) : ℝ) : ℂ) *
          h a' * star (h b') * α m * star (α r) * β n * star (β s)‖ ≤ L ^ (4 * C) := by
        simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_star]
        rw [abs_of_nonneg hηa.1, abs_of_nonneg hηb.1, hL4C]
        have h1 : η ((a' : ℝ) / (Y : ℝ)) * η ((b' : ℝ) / (Y : ℝ)) ≤ 1 := by
          nlinarith only [hηa.1, hηa.2, hηb.1, hηb.2]
        have h2 : η ((a' : ℝ) / (Y : ℝ)) * η ((b' : ℝ) / (Y : ℝ)) * ‖h a'‖ ≤ 1 := by
          nlinarith only [h1, hηa.1, hηb.1, hh a', norm_nonneg (h a')]
        have h3 : η ((a' : ℝ) / (Y : ℝ)) * η ((b' : ℝ) / (Y : ℝ)) * ‖h a'‖ * ‖h b'‖ ≤ 1 := by
          nlinarith only [h2, hηa.1, hηb.1, hh a', norm_nonneg (h a'), hh b', norm_nonneg (h b')]
        have h4 : ‖α m‖ * ‖α r‖ ≤ L ^ C * L ^ C :=
          mul_le_mul (hαb m) (hαb r) (norm_nonneg _) (by positivity)
        have h5 : ‖β n‖ * ‖β s‖ ≤ L ^ C * L ^ C :=
          mul_le_mul (hβb n) (hβb s) (norm_nonneg _) (by positivity)
        have h6 : (‖α m‖ * ‖α r‖) * (‖β n‖ * ‖β s‖) ≤ (L ^ C * L ^ C) * (L ^ C * L ^ C) :=
          mul_le_mul h4 h5 (by positivity) (by positivity)
        have h7 : η ((a' : ℝ) / (Y : ℝ)) * η ((b' : ℝ) / (Y : ℝ)) * ‖h a'‖ * ‖h b'‖ *
            ‖α m‖ * ‖α r‖ * ‖β n‖ * ‖β s‖ =
            (η ((a' : ℝ) / (Y : ℝ)) * η ((b' : ℝ) / (Y : ℝ)) * ‖h a'‖ * ‖h b'‖) *
            ((‖α m‖ * ‖α r‖) * (‖β n‖ * ‖β s‖)) := by ring
        rw [h7]
        calc _ ≤ 1 * ((L ^ C * L ^ C) * (L ^ C * L ^ C)) :=
              mul_le_mul h3 h6 (by positivity) zero_le_one
          _ = L ^ C * L ^ C * L ^ C * L ^ C := by ring
      have hker := SabsPX.hmin_norm_le x N hN ψ hψ A₀ hA₀_pos hL1 Y hY1
        ((b' : ℤ) * m * n - (a' : ℤ) * r * s) a' b'
      have hteq : (b' : ℤ) * m * n - (a' : ℤ) * r * s =
          (b' : ℤ) * ((m * n : ℕ) : ℤ) - (a' : ℤ) * ((r * s : ℕ) : ℤ) := by push_cast; ring
      have hker_eq : (if N ∣ (b' : ℤ) * m * n - (a' : ℤ) * r * s ∧
          |(b' : ℤ) * m * n - (a' : ℤ) * r * s| ≤ 5 * |N| * (Y : ℤ)
          then 16 * L ^ (3 * A₀) / (Y : ℝ) else 0) =
          (16 * L ^ (3 * A₀) / (Y : ℝ)) *
            (if N ∣ (b' : ℤ) * ((m * n : ℕ) : ℤ) - (a' : ℤ) * ((r * s : ℕ) : ℤ) ∧
                |(b' : ℤ) * ((m * n : ℕ) : ℤ) - (a' : ℤ) * ((r * s : ℕ) : ℤ)| ≤ 5 * |N| * (Y : ℤ)
             then (1 : ℝ) else 0) := by
        rw [hteq]; split_ifs <;> ring
      rw [hker_eq] at hker
      rw [norm_mul]
      exact mul_le_mul hcoeff hker (norm_nonneg _) (by positivity)
    · simp only [hcond, ↓reduceIte]
      exact mul_nonneg (Real.rpow_nonneg hLpos.le _) (add_nonneg hD0 hW0)
  have hsub1 : I₁ ⊆ I₁' := Finset.filter_subset _ _
  have hnn : ∀ m r n s : ℕ, 0 ≤ L ^ (4 * C) *
      ((if Nat.Coprime a' b' then
          (if (b' : ℤ) * m * n - (a' : ℤ) * r * s = N * ((b' : ℤ) - (a' : ℤ)) then (1 : ℝ) else 0)
        else 0) +
       (16 * L ^ (3 * A₀) / (Y : ℝ)) *
         (if N ∣ (b' : ℤ) * ((m * n : ℕ) : ℤ) - (a' : ℤ) * ((r * s : ℕ) : ℤ) ∧
             |(b' : ℤ) * ((m * n : ℕ) : ℤ) - (a' : ℤ) * ((r * s : ℕ) : ℤ)| ≤ 5 * |N| * (Y : ℤ)
          then (1 : ℝ) else 0)) := fun _ _ _ _ => by
    refine mul_nonneg (by positivity) (add_nonneg ?_ ?_) <;> split_ifs <;> positivity
  have hinner : ∑ m ∈ I₁, ∑ r ∈ I₁, ∑ n ∈ I₂, ∑ s ∈ I₂,
      (if Nat.Coprime a' b' ∧ Nat.Coprime b' s ∧ Nat.Coprime a' n ∧ Nat.Coprime m s ∧
          Nat.Coprime r n then
        ‖((η ((a' : ℝ) / (Y : ℝ)) * η ((b' : ℝ) / (Y : ℝ)) : ℝ) : ℂ) * h a' * star (h b') *
          α m * star (α r) * β n * star (β s) *
          Hmin x N ψ A₀ Y ((b' : ℤ) * m * n - (a' : ℤ) * r * s) a' b'‖
      else 0) ≤
      ∑ m ∈ I₁', ∑ r ∈ I₁', ∑ n ∈ I₂, ∑ s ∈ I₂,
      L ^ (4 * C) *
        ((if Nat.Coprime a' b' then
            (if (b' : ℤ) * m * n - (a' : ℤ) * r * s = N * ((b' : ℤ) - (a' : ℤ)) then (1 : ℝ) else 0)
          else 0) +
         (16 * L ^ (3 * A₀) / (Y : ℝ)) *
           (if N ∣ (b' : ℤ) * ((m * n : ℕ) : ℤ) - (a' : ℤ) * ((r * s : ℕ) : ℤ) ∧
               |(b' : ℤ) * ((m * n : ℕ) : ℤ) - (a' : ℤ) * ((r * s : ℕ) : ℤ)| ≤ 5 * |N| * (Y : ℤ)
            then (1 : ℝ) else 0)) := by
    calc _ ≤ ∑ m ∈ I₁, ∑ r ∈ I₁, ∑ n ∈ I₂, ∑ s ∈ I₂,
          L ^ (4 * C) *
            ((if Nat.Coprime a' b' then
                (if (b' : ℤ) * m * n - (a' : ℤ) * r * s = N * ((b' : ℤ) - (a' : ℤ)) then (1 : ℝ) else 0)
              else 0) +
             (16 * L ^ (3 * A₀) / (Y : ℝ)) *
               (if N ∣ (b' : ℤ) * ((m * n : ℕ) : ℤ) - (a' : ℤ) * ((r * s : ℕ) : ℤ) ∧
                   |(b' : ℤ) * ((m * n : ℕ) : ℤ) - (a' : ℤ) * ((r * s : ℕ) : ℤ)| ≤ 5 * |N| * (Y : ℤ)
                then (1 : ℝ) else 0)) :=
          Finset.sum_le_sum fun m _ => Finset.sum_le_sum fun r _ =>
            Finset.sum_le_sum fun n _ => Finset.sum_le_sum fun s _ => hterm_le m r n s
      _ ≤ ∑ m ∈ I₁', ∑ r ∈ I₁, ∑ n ∈ I₂, ∑ s ∈ I₂, _ :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub1 fun m _ _ =>
            Finset.sum_nonneg fun r _ => Finset.sum_nonneg fun n _ =>
              Finset.sum_nonneg fun s _ => hnn m r n s
      _ ≤ ∑ m ∈ I₁', ∑ r ∈ I₁', ∑ n ∈ I₂, ∑ s ∈ I₂, _ :=
          Finset.sum_le_sum fun m _ =>
            Finset.sum_le_sum_of_subset_of_nonneg hsub1 fun r _ _ =>
              Finset.sum_nonneg fun n _ => Finset.sum_nonneg fun s _ => hnn m r n s
  refine hinner.trans_eq ?_
  simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.mul_sum]
  congr 1
  by_cases hcop : Nat.Coprime a' b'
  · simp only [eq_true hcop, ↓reduceIte]
  · simp only [eq_false hcop, ↓reduceIte, Finset.sum_const_zero]

private lemma sabs_winsum_d {x : ℝ} {N : ℤ} {k M₁ M₂ a b c₂ d₂ Y : ℕ} {lam : ℕ → ℝ}
    (hN : N ≠ 0) (hxpos : 0 < x) (hL4 : 4 ≤ Real.log x)
    (hM₁_pos : 1 ≤ M₁) (hM₂_pos : 1 ≤ M₂) (hX1 : (M₁ : ℝ) * (M₂ : ℝ) ≤ x)
    (hb : b ≤ 2 * M₁) (hd : d₂ ≤ 2 * M₂) (hY1 : 1 ≤ Y)
    (hcardAY : ((AYX x N k lam Y).card : ℝ) ≤ 4 * (Y : ℝ) * VmassX x N k lam)
    (hAY_copN : ∀ d ∈ AYX x N k lam Y, Nat.Coprime d N.natAbs) :
    (∑ a' ∈ AYX x N k lam Y, ∑ b' ∈ AYX x N k lam Y,
      ∑ m ∈ Finset.Ioc a b, ∑ r ∈ Finset.Ioc a b,
      ∑ n ∈ Finset.Ioc c₂ d₂, ∑ s ∈ Finset.Ioc c₂ d₂,
        if N ∣ (b' : ℤ) * ((m * n : ℕ) : ℤ) - (a' : ℤ) * ((r * s : ℕ) : ℤ) ∧
            |(b' : ℤ) * ((m * n : ℕ) : ℤ) - (a' : ℤ) * ((r * s : ℕ) : ℤ)| ≤ 5 * |N| * (Y : ℤ)
        then (1 : ℝ) else 0) ≤
    1024 * 11 * VmassX x N k lam ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) ^ 2 * Real.log x ^ 4 := by
  classical
  set L := Real.log x
  set I₁' := Finset.Ioc a b
  set I₂ := Finset.Ioc c₂ d₂
  set X := 4 * M₁ * M₂
  have hI : ∀ m ∈ I₁', ∀ n ∈ I₂, 1 ≤ m * n ∧ m * n ≤ X := by
    intro m hm n hn
    have hm1 : 1 ≤ m := by have := (Finset.mem_Ioc.mp hm).1; omega
    have hn1 : 1 ≤ n := by have := (Finset.mem_Ioc.mp hn).1; omega
    have hm2 : m ≤ 2 * M₁ := le_trans (Finset.mem_Ioc.mp hm).2 hb
    have hn2 : n ≤ 2 * M₂ := le_trans (Finset.mem_Ioc.mp hn).2 hd
    refine ⟨Nat.mul_pos hm1 hn1, ?_⟩
    calc m * n ≤ (2 * M₁) * (2 * M₂) := Nat.mul_le_mul hm2 hn2
      _ = X := by ring
  have htau : ∑ v ∈ Finset.Ioc 0 X, (v.divisors.card : ℝ) ^ 2 ≤
      64 * ((M₁ : ℝ) * (M₂ : ℝ)) * L ^ 4 := by
    have hIeq : Finset.Ioc 0 X = Finset.Icc 1 X := by
      ext v; simp only [Finset.mem_Ioc, Finset.mem_Icc]; omega
    rw [hIeq]
    have h1 := KcThm26.MinRed.sum_tau_sq_le X
    have hXle4x : (X : ℝ) ≤ 4 * x := by simp only [X]; push_cast; linarith
    have hXge1 : (1 : ℝ) ≤ (X : ℝ) := by
      have : 1 ≤ X := Nat.mul_pos (Nat.mul_pos (by omega) hM₁_pos) hM₂_pos
      exact_mod_cast this
    have hlog4x : Real.log (max (X : ℝ) 1) + 1 ≤ 2 * L := by
      rw [max_eq_left hXge1]
      have hlog4 : Real.log 4 ≤ 2 := by
        have h2 : Real.log 2 < 1 := by
          rw [Real.log_lt_iff_lt_exp (by norm_num)]
          linarith [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)]
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; linarith
      calc Real.log (X : ℝ) + 1 ≤ Real.log (4 * x) + 1 := by
            linarith [Real.log_le_log (by linarith) hXle4x]
        _ = Real.log 4 + L + 1 := by rw [Real.log_mul (by norm_num) hxpos.ne']
        _ ≤ 2 * L := by linarith
    have hpow : (Real.log (max (X : ℝ) 1) + 1) ^ 4 ≤ (2 * L) ^ 4 :=
      pow_le_pow_left₀ (by have := Real.log_nonneg (le_max_right (X : ℝ) 1); linarith) hlog4x 4
    calc ∑ v ∈ Finset.Icc 1 X, (v.divisors.card : ℝ) ^ 2
        ≤ (X : ℝ) * (Real.log (max (X : ℝ) 1) + 1) ^ 4 := h1
      _ ≤ (X : ℝ) * (2 * L) ^ 4 := mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg _)
      _ = 64 * ((M₁ : ℝ) * (M₂ : ℝ)) * L ^ 4 := by simp only [X]; push_cast; ring
  have hpair_win : ∀ a' ∈ AYX x N k lam Y, ∀ b' ∈ AYX x N k lam Y,
      ∑ m ∈ I₁', ∑ r ∈ I₁', ∑ n ∈ I₂, ∑ s ∈ I₂,
        (if N ∣ (b' : ℤ) * ((m * n : ℕ) : ℤ) - (a' : ℤ) * ((r * s : ℕ) : ℤ) ∧
            |(b' : ℤ) * ((m * n : ℕ) : ℤ) - (a' : ℤ) * ((r * s : ℕ) : ℤ)| ≤ 5 * |N| * (Y : ℤ)
         then (1 : ℝ) else 0) ≤
      11 * (64 * ((M₁ : ℝ) * (M₂ : ℝ)) * L ^ 4) := by
    intro a' ha' b' hb'
    have haY : Y ≤ a' := (Finset.mem_Icc.mp (Finset.mem_filter.mp ha').1).1
    have hbY : Y ≤ b' := (Finset.mem_Icc.mp (Finset.mem_filter.mp hb').1).1
    have hw := SabsPX.window_div_le I₁' I₂ X hI N hN a' b' Y hY1 haY hbY
      (hAY_copN a' ha') (hAY_copN b' hb')
    exact hw.trans (mul_le_mul_of_nonneg_left htau (by norm_num))
  calc _ ≤ ∑ _a' ∈ AYX x N k lam Y, ∑ _b' ∈ AYX x N k lam Y,
          11 * (64 * ((M₁ : ℝ) * (M₂ : ℝ)) * L ^ 4) :=
        Finset.sum_le_sum fun a' ha' => Finset.sum_le_sum fun b' hb' => hpair_win a' ha' b' hb'
    _ = ((AYX x N k lam Y).card : ℝ) ^ 2 * (11 * (64 * ((M₁ : ℝ) * (M₂ : ℝ)) * L ^ 4)) := by
        simp [sq, mul_assoc]
    _ ≤ (4 * (Y : ℝ) * VmassX x N k lam) ^ 2 * (11 * (64 * ((M₁ : ℝ) * (M₂ : ℝ)) * L ^ 4)) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hcardAY 2)
          (by positivity)
    _ = 1024 * 11 * VmassX x N k lam ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) ^ 2 * L ^ 4 := by ring

private lemma sabs_diagsum_d {x : ℝ} {N : ℤ} {k M₁ M₂ a b c₂ d₂ Y : ℕ} {lam : ℕ → ℝ}
    (hx14 : 14 ≤ x) (hL4 : 4 ≤ Real.log x)
    (hM₁_pos : 1 ≤ M₁) (hM₂_pos : 1 ≤ M₂) (hX1 : (M₁ : ℝ) * (M₂ : ℝ) ≤ x)
    (hNx250 : (N.natAbs : ℝ) ≤ (M₁ : ℝ) * (M₂ : ℝ) / 250)
    (hMa : M₁ ≤ a) (hab : a ≤ b) (hb : b ≤ 2 * M₁)
    (hMc : M₂ ≤ c₂) (hcd : c₂ ≤ d₂) (hd : d₂ ≤ 2 * M₂)
    (hY1 : 1 ≤ Y)
    (hcardAY : ((AYX x N k lam Y).card : ℝ) ≤ 4 * (Y : ℝ) * VmassX x N k lam)
    (hsum_inv : ∑ a' ∈ AYX x N k lam Y, (1 : ℝ) / (a' : ℝ) ≤ VmassX x N k lam)
    (hAY_sq : ∀ d ∈ AYX x N k lam Y, d * d ≤ M₁ ∧ (d : ℝ) ≤ x)
    (hAY_copN : ∀ d ∈ AYX x N k lam Y, Nat.Coprime d N.natAbs) :
    (∑ a' ∈ AYX x N k lam Y, ∑ b' ∈ AYX x N k lam Y,
      if Nat.Coprime a' b' then
        ∑ m ∈ Finset.Ioc a b, ∑ r ∈ Finset.Ioc a b,
        ∑ n ∈ Finset.Ioc c₂ d₂, ∑ s ∈ Finset.Ioc c₂ d₂,
          if (b' : ℤ) * m * n - (a' : ℤ) * r * s = N * ((b' : ℤ) - (a' : ℤ)) then (1 : ℝ) else 0
      else 0) ≤
    1024 * VmassX x N k lam ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) * Real.log x ^ 2 := by
  classical
  set L := Real.log x
  set I₁' := Finset.Ioc a b
  set I₂ := Finset.Ioc c₂ d₂
  have hxpos : 0 < x := by linarith
  have hMN_gt : (N.natAbs : ℤ) < (M₁ : ℤ) * (M₂ : ℤ) := by
    have hM12_pos : (0 : ℝ) < (M₁ : ℝ) * (M₂ : ℝ) := by positivity
    have h2 : (N.natAbs : ℝ) < (M₁ : ℝ) * (M₂ : ℝ) := by linarith
    exact_mod_cast h2
  have hcof : ∀ d ∈ AYX x N k lam Y,
      ∑ q ∈ Finset.Icc 1 (4 * M₁ * M₂ + N.natAbs),
        (((I₁' ×ˢ I₂).filter (fun p => ((p.1 * p.2 : ℕ) : ℤ) - N = (d : ℤ) * (q : ℤ))).card : ℝ) ^ 2 ≤
      256 * ((M₁ : ℝ) * (M₂ : ℝ)) * L ^ 2 / (d : ℝ) := by
    intro d hd_mem
    have hdY : Y ≤ d := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd_mem).1).1
    have hd1 : 1 ≤ d := le_trans hY1 hdY
    have hdsq := (hAY_sq d hd_mem).1
    have hdx := (hAY_sq d hd_mem).2
    have hcopN := hAY_copN d hd_mem
    have h1 := SabsPX.cofactor_sq_sum_shift_le (N := N) hM₁_pos hM₂_pos hMa hab hb hMc hcd hd
      hd1 hcopN hdsq
    set K := 4 * M₁ * M₂ + N.natAbs + 10
    set H := ((K : ℤ) * (d : ℤ) + N).toNat
    have h0_ge1 : (1 : ℤ) ≤ (K : ℤ) * (d : ℤ) + N := by
      have hN_ge : -(N.natAbs : ℤ) ≤ N := neg_le_of_abs_le (by rw [Int.abs_eq_natAbs])
      have hKd : (K : ℤ) ≤ (K : ℤ) * (d : ℤ) := by
        have : (1 : ℤ) ≤ (d : ℤ) := by exact_mod_cast hd1
        nlinarith only [this, show (0 : ℤ) ≤ (K : ℤ) by positivity]
      have hKeq : (K : ℤ) = 4 * (M₁ : ℤ) * (M₂ : ℤ) + (N.natAbs : ℤ) + 10 := by
        simp only [K]; push_cast; ring
      have hM12_nn : (0 : ℤ) ≤ (M₁ : ℤ) * (M₂ : ℤ) := by positivity
      linarith only [hN_ge, hKd, hKeq, hM12_nn]
    have hH_le : 2 * (H : ℝ) ≤ x ^ 3 := by
      have hNle : N ≤ (N.natAbs : ℤ) := le_trans (le_abs_self N) (by rw [Int.abs_eq_natAbs])
      have hHz : (H : ℤ) ≤ (K : ℤ) * (d : ℤ) + (N.natAbs : ℤ) := by
        rw [Int.toNat_of_nonneg (by linarith only [h0_ge1])]
        linarith only [hNle]
      have hHr : (H : ℝ) ≤ (K : ℝ) * (d : ℝ) + (N.natAbs : ℝ) := by exact_mod_cast hHz
      have hNx : (N.natAbs : ℝ) ≤ x / 250 := by linarith only [hNx250, hX1]
      have hKr : (K : ℝ) ≤ 5 * x := by
        have hKeqR : (K : ℝ) = 4 * ((M₁ : ℝ) * (M₂ : ℝ)) + (N.natAbs : ℝ) + 10 := by
          simp only [K]; push_cast; ring
        linarith only [hKeqR, hX1, hNx, hx14]
      have hH6 : (H : ℝ) ≤ 5 * x * x + x := by
        have hKd_le : (K : ℝ) * (d : ℝ) ≤ (5 * x) * x :=
          mul_le_mul hKr hdx (Nat.cast_nonneg d) (by linarith only [hxpos])
        linarith only [hHr, hKd_le, hNx, hxpos]
      have h2H : 2 * (H : ℝ) ≤ 14 * x ^ 2 := by nlinarith only [hH6, hx14]
      nlinarith only [h2H, hx14, sq_nonneg x]
    have hHpos : (0 : ℝ) < 2 * (H : ℝ) := by
      have : 1 ≤ H := by omega
      exact_mod_cast (show 0 < 2 * H by omega)
    have hlogH : Real.log (2 * (H : ℝ)) + 1 ≤ 4 * L := by
      have hlog1 : Real.log (2 * (H : ℝ)) ≤ Real.log (x ^ 3) := Real.log_le_log hHpos hH_le
      rw [Real.log_pow] at hlog1; push_cast at hlog1; linarith only [hlog1, hL4]
    have hlogH_nn : 0 ≤ Real.log (2 * (H : ℝ)) + 1 := by
      have h1 : (1 : ℝ) ≤ 2 * (H : ℝ) := by exact_mod_cast (show 1 ≤ 2 * H by omega)
      linarith only [Real.log_nonneg h1]
    have hsq : (Real.log (2 * (H : ℝ)) + 1) ^ 2 ≤ (4 * L) ^ 2 :=
      pow_le_pow_left₀ hlogH_nn hlogH 2
    refine h1.trans ?_
    rw [show 256 * ((M₁ : ℝ) * (M₂ : ℝ)) * L ^ 2 / (d : ℝ) =
        16 * (M₁ : ℝ) * (M₂ : ℝ) * (4 * L) ^ 2 / (d : ℝ) by ring]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hsq (by positivity)) (Nat.cast_nonneg _)
  have hpair_diag : ∀ a' ∈ AYX x N k lam Y, ∀ b' ∈ AYX x N k lam Y,
      (if Nat.Coprime a' b' then
        ∑ m ∈ I₁', ∑ r ∈ I₁', ∑ n ∈ I₂, ∑ s ∈ I₂,
          if (b' : ℤ) * m * n - (a' : ℤ) * r * s = N * ((b' : ℤ) - (a' : ℤ)) then (1 : ℝ) else 0
      else 0) ≤
      128 * ((M₁ : ℝ) * (M₂ : ℝ)) * L ^ 2 * ((1 : ℝ) / (a' : ℝ) + (1 : ℝ) / (b' : ℝ)) := by
    intro a' ha' b' hb'
    split_ifs with hcop
    · have ha1 : 1 ≤ a' := le_trans hY1 (Finset.mem_Icc.mp (Finset.mem_filter.mp ha').1).1
      have hb1 : 1 ≤ b' := le_trans hY1 (Finset.mem_Icc.mp (Finset.mem_filter.mp hb').1).1
      have h1 := SabsPX.diag_pair_le hMa hb hMc hd hMN_gt ha1 hb1 hcop
      have h2 := hcof a' ha'
      have h3 := hcof b' hb'
      have e1 : 256 * ((M₁ : ℝ) * (M₂ : ℝ)) * L ^ 2 / (a' : ℝ) =
          2 * (128 * ((M₁ : ℝ) * (M₂ : ℝ)) * L ^ 2 * ((1 : ℝ) / (a' : ℝ))) := by ring
      have e2 : 256 * ((M₁ : ℝ) * (M₂ : ℝ)) * L ^ 2 / (b' : ℝ) =
          2 * (128 * ((M₁ : ℝ) * (M₂ : ℝ)) * L ^ 2 * ((1 : ℝ) / (b' : ℝ))) := by ring
      rw [e1] at h2
      rw [e2] at h3
      linarith only [h1, h2, h3]
    · positivity
  have hsum_pair : ∑ a' ∈ AYX x N k lam Y, ∑ b' ∈ AYX x N k lam Y,
      ((1 : ℝ) / (a' : ℝ) + (1 : ℝ) / (b' : ℝ)) ≤ 8 * (Y : ℝ) * VmassX x N k lam ^ 2 := by
    have heq : ∑ a' ∈ AYX x N k lam Y, ∑ b' ∈ AYX x N k lam Y,
        ((1 : ℝ) / (a' : ℝ) + (1 : ℝ) / (b' : ℝ)) =
        2 * ((AYX x N k lam Y).card : ℝ) * ∑ a' ∈ AYX x N k lam Y, (1 : ℝ) / (a' : ℝ) := by
      simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
      ring
    rw [heq]
    have hV0 : 0 ≤ VmassX x N k lam := by
      unfold VmassX
      exact Finset.prod_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity
    have h1 : ((AYX x N k lam Y).card : ℝ) * ∑ a' ∈ AYX x N k lam Y, (1 : ℝ) / (a' : ℝ) ≤
        (4 * (Y : ℝ) * VmassX x N k lam) * VmassX x N k lam :=
      mul_le_mul hcardAY hsum_inv (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
    linarith
  calc _ ≤ ∑ a' ∈ AYX x N k lam Y, ∑ b' ∈ AYX x N k lam Y,
          128 * ((M₁ : ℝ) * (M₂ : ℝ)) * L ^ 2 * ((1 : ℝ) / (a' : ℝ) + (1 : ℝ) / (b' : ℝ)) :=
        Finset.sum_le_sum fun a' ha' => Finset.sum_le_sum fun b' hb' => hpair_diag a' ha' b' hb'
    _ = 128 * ((M₁ : ℝ) * (M₂ : ℝ)) * L ^ 2 *
          ∑ a' ∈ AYX x N k lam Y, ∑ b' ∈ AYX x N k lam Y,
            ((1 : ℝ) / (a' : ℝ) + (1 : ℝ) / (b' : ℝ)) := by
        simp_rw [← Finset.mul_sum]
    _ ≤ 128 * ((M₁ : ℝ) * (M₂ : ℝ)) * L ^ 2 * (8 * (Y : ℝ) * VmassX x N k lam ^ 2) :=
        mul_le_mul_of_nonneg_left hsum_pair (by positivity)
    _ = 1024 * VmassX x N k lam ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) * L ^ 2 := by ring

theorem sabsPrimXd : SabsPrimXdStmt := by
  classical
  intro θ₂ ζ ι ϱ δ C E ζβ k hδ0 hδ39 hP η ψ hη hψ
  have hPF := paramHypX_facts hP
  obtain ⟨hθ₂, hθ₂h, _hθζ, _hζ1, _hζh, hι, _hsum, _hϱ, hC, hE, _hζβ, hF0, hk, hιk⟩ := hP
  set A₀ := A0par C E ζ ζβ ι ϱ k with hA₀def
  set B₀ := B0parX C E ζ ζβ ι ϱ k with hB₀def
  have hA₀_pos : 0 < A₀ := by linarith [hPF.2.2.1]
  have hB₀_pos : 0 < B₀ := by linarith [hPF.2.2.2.2.2.2.2.2.2]
  set C' : ℝ := 1024 + 16384 * 11 with hC'def
  have hC'pos : 0 < C' := by positivity
  set L₁ : ℝ := max 4 ((4 * (k : ℝ) / δ) ^ (1 / (1 - θ₂))) with hL₁def
  set x₀ : ℝ := max 14 (Real.exp L₁) with hx₀def
  have hx₀3 : (3 : ℝ) ≤ x₀ := by linarith [le_max_left (14 : ℝ) (Real.exp L₁)]
  refine ⟨C', hC'pos, x₀, hx₀3, ?_⟩
  intro x hx N hN lam M₁ M₂ a b c₂ d₂ α β hD h hh Y hY1 _hAYne
  obtain ⟨hFam, hRng, hCoe⟩ := hD
  obtain ⟨hM₁_x, hM₂_x, _hX34, hX1, hNx250, hMa, hb, hMc, hd⟩ := hRng
  obtain ⟨hαb, hβb, _, _⟩ := hCoe
  set L := Real.log x with hLdef
  have hx14 : (14 : ℝ) ≤ x := le_trans (le_max_left _ _) hx
  have hxpos : 0 < x := by linarith
  have hxexpL1 : Real.exp L₁ ≤ x := le_trans (le_max_right _ _) hx
  have hL_ge_L1 : L₁ ≤ L := by
    rw [← Real.log_exp L₁]
    exact Real.log_le_log (Real.exp_pos L₁) hxexpL1
  have hL4 : (4 : ℝ) ≤ L := le_trans (le_max_left _ _) hL_ge_L1
  have hL_k : (4 * (k : ℝ) / δ) ^ (1 / (1 - θ₂)) ≤ L := le_trans (le_max_right _ _) hL_ge_L1
  have hL1_gt : (1 : ℝ) < L := by linarith
  have hL1 : (1 : ℝ) ≤ L := by linarith
  have hLpos : 0 < L := by linarith
  have hV0 : 0 ≤ VmassX x N k lam := by
    unfold VmassX
    exact Finset.prod_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity
  have hrhs_nn : 0 ≤ C' * VmassX x N k lam ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) *
      L ^ (4 * C + 3 * A₀ + 8) := by positivity
  by_cases hab : a ≤ b
  swap
  · have hemp : Finset.Ioc a b = ∅ := Finset.Ioc_eq_empty (by omega)
    have hzero : SabsPrimX x N k lam η ψ A₀ ζ h a b c₂ d₂ Y α β = 0 := by
      simp [SabsPrimX, hemp]
    rw [hzero]; exact hrhs_nn
  by_cases hcd : c₂ ≤ d₂
  swap
  · have hemp : Finset.Ioc c₂ d₂ = ∅ := Finset.Ioc_eq_empty (by omega)
    have hzero : SabsPrimX x N k lam η ψ A₀ ζ h a b c₂ d₂ Y α β = 0 := by
      simp [SabsPrimX, hemp]
    rw [hzero]; exact hrhs_nn
  have hxd : (1 : ℝ) ≤ x ^ δ := Real.one_le_rpow (by linarith) hδ0.le
  have hx39 : (1 : ℝ) ≤ x ^ (39 / 100 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
  have hM₁_pos : 1 ≤ M₁ := by
    have : (1 : ℝ) ≤ (M₁ : ℝ) := hxd.trans hM₁_x
    exact_mod_cast this
  have hM₂_pos : 1 ≤ M₂ := by
    have : (1 : ℝ) ≤ (M₂ : ℝ) := hx39.trans hM₂_x
    exact_mod_cast this
  have h4k_le : 4 * (k : ℝ) * L ^ θ₂ ≤ δ * L := by
    have h1θ : 0 < 1 - θ₂ := by linarith
    have hpow : 4 * (k : ℝ) / δ ≤ L ^ (1 - θ₂) := by
      calc 4 * (k : ℝ) / δ
          = ((4 * (k : ℝ) / δ) ^ (1 / (1 - θ₂))) ^ (1 - θ₂) := by
              rw [← Real.rpow_mul (by positivity), one_div_mul_cancel h1θ.ne', Real.rpow_one]
        _ ≤ L ^ (1 - θ₂) := Real.rpow_le_rpow (by positivity) hL_k h1θ.le
    have h1 := mul_le_mul_of_nonneg_right hpow (by positivity : 0 ≤ δ * L ^ θ₂)
    have h2 : (4 * (k : ℝ) / δ) * (δ * L ^ θ₂) = 4 * (k : ℝ) * L ^ θ₂ := by
      field_simp [hδ0.ne']
    have h3 : L ^ (1 - θ₂) * (δ * L ^ θ₂) = δ * L := by
      rw [show L ^ (1 - θ₂) * (δ * L ^ θ₂) = δ * (L ^ (1 - θ₂) * L ^ θ₂) by ring,
        ← Real.rpow_add hLpos, show (1 - θ₂) + θ₂ = 1 by ring, Real.rpow_one]
    linarith
  have hsum_lam : ∑ i ∈ Finset.Icc 1 k, lam i ≤ (k : ℝ) * L ^ θ₂ := by
    calc ∑ i ∈ Finset.Icc 1 k, lam i
        ≤ ∑ _i ∈ Finset.Icc 1 k, lam k :=
          Finset.sum_le_sum fun i hi =>
            lam_mono hFam hB₀_pos hL1_gt i k (Finset.mem_Icc.mp hi).1 (Finset.mem_Icc.mp hi).2 le_rfl
      _ = (k : ℝ) * lam k := by
          rw [Finset.sum_const, Nat.card_Icc, show k + 1 - 1 = k by omega, nsmul_eq_mul]
      _ ≤ (k : ℝ) * L ^ θ₂ := mul_le_mul_of_nonneg_left hFam.2.1 (Nat.cast_nonneg k)
  have hAY_sq : ∀ d ∈ AYX x N k lam Y, d * d ≤ M₁ ∧ (d : ℝ) ≤ x := by
    intro d hd_mem
    have hInAX := (Finset.mem_filter.mp hd_mem).2
    have hd_exp : (d : ℝ) ≤ Real.exp (2 * ∑ i ∈ Finset.Icc 1 k, lam i) :=
      (inAX_bounds hFam hB₀_pos hL1_gt hInAX).2.1
    have hd_exp2 : (d : ℝ) ≤ Real.exp (2 * (k : ℝ) * L ^ θ₂) :=
      hd_exp.trans (Real.exp_le_exp.mpr (by linarith))
    have hsq : ((d * d : ℕ) : ℝ) ≤ (M₁ : ℝ) := by
      push_cast
      calc (d : ℝ) * (d : ℝ)
          ≤ Real.exp (2 * (k : ℝ) * L ^ θ₂) * Real.exp (2 * (k : ℝ) * L ^ θ₂) :=
            mul_le_mul hd_exp2 hd_exp2 (Nat.cast_nonneg _) (by positivity)
        _ = Real.exp (4 * (k : ℝ) * L ^ θ₂) := by rw [← Real.exp_add]; ring_nf
        _ ≤ Real.exp (δ * L) := Real.exp_le_exp.mpr h4k_le
        _ = x ^ δ := by rw [Real.rpow_def_of_pos hxpos, mul_comm]
        _ ≤ (M₁ : ℝ) := hM₁_x
    have hdx : (d : ℝ) ≤ x := by
      calc (d : ℝ) ≤ Real.exp (2 * (k : ℝ) * L ^ θ₂) := hd_exp2
        _ ≤ Real.exp L := Real.exp_le_exp.mpr (by
            have hkθ : 0 ≤ (k : ℝ) * L ^ θ₂ := mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg hLpos.le θ₂)
            have hδL : δ * L ≤ L := by nlinarith only [hδ39, hLpos]
            linarith only [h4k_le, hkθ, hδL])
        _ = x := Real.exp_log hxpos
    exact ⟨by exact_mod_cast hsq, hdx⟩
  have hAY_copN : ∀ d ∈ AYX x N k lam Y, Nat.Coprime d N.natAbs := fun d hd_mem =>
    (inAX_bounds hFam hB₀_pos hL1_gt (Finset.mem_filter.mp hd_mem).2).2.2.1
  have hcardAY : ((AYX x N k lam Y).card : ℝ) ≤ 4 * (Y : ℝ) * VmassX x N k lam :=
    card_AYX_le hFam hB₀_pos hL1_gt Y
  have hsum_inv : ∑ a' ∈ AYX x N k lam Y, (1 : ℝ) / (a' : ℝ) ≤ VmassX x N k lam :=
    sum_inv_AYX_le_VmassX hFam hB₀_pos hL1_gt Y
  have hsplit := sabs_split_d (ζ := ζ) (k := k) (a := a) (b := b) (c₂ := c₂) (d₂ := d₂) (lam := lam)
    hN hη hψ hA₀_pos hL1 hY1 hh hαb hβb
  have hWinSum := sabs_winsum_d (a := a) (c₂ := c₂) hN hxpos hL4 hM₁_pos hM₂_pos hX1 hb hd hY1 hcardAY hAY_copN
  have hDiagSum := sabs_diagsum_d hx14 hL4 hM₁_pos hM₂_pos hX1 hNx250 hMa hab hb hMc hcd hd hY1
    hcardAY hsum_inv hAY_sq hAY_copN
  set DiagSum : ℝ :=
    ∑ a' ∈ AYX x N k lam Y, ∑ b' ∈ AYX x N k lam Y,
      if Nat.Coprime a' b' then
        ∑ m ∈ Finset.Ioc a b, ∑ r ∈ Finset.Ioc a b,
        ∑ n ∈ Finset.Ioc c₂ d₂, ∑ s ∈ Finset.Ioc c₂ d₂,
          if (b' : ℤ) * m * n - (a' : ℤ) * r * s = N * ((b' : ℤ) - (a' : ℤ)) then (1 : ℝ) else 0
      else 0
  set WinSum : ℝ :=
    ∑ a' ∈ AYX x N k lam Y, ∑ b' ∈ AYX x N k lam Y,
      ∑ m ∈ Finset.Ioc a b, ∑ r ∈ Finset.Ioc a b,
      ∑ n ∈ Finset.Ioc c₂ d₂, ∑ s ∈ Finset.Ioc c₂ d₂,
        if N ∣ (b' : ℤ) * ((m * n : ℕ) : ℤ) - (a' : ℤ) * ((r * s : ℕ) : ℤ) ∧
            |(b' : ℤ) * ((m * n : ℕ) : ℤ) - (a' : ℤ) * ((r * s : ℕ) : ℤ)| ≤ 5 * |N| * (Y : ℤ)
        then (1 : ℝ) else 0
  have hYpos : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast hY1
  have hWinTerm : (16 * L ^ (3 * A₀) / (Y : ℝ)) * WinSum ≤
      16384 * 11 * VmassX x N k lam ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) *
        (Y : ℝ) * (L ^ (3 * A₀) * L ^ 4) := by
    calc (16 * L ^ (3 * A₀) / (Y : ℝ)) * WinSum
        ≤ (16 * L ^ (3 * A₀) / (Y : ℝ)) *
            (1024 * 11 * VmassX x N k lam ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) *
              (Y : ℝ) ^ 2 * L ^ 4) :=
          mul_le_mul_of_nonneg_left hWinSum (by positivity)
      _ = 16384 * 11 * VmassX x N k lam ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) *
            (Y : ℝ) * (L ^ (3 * A₀) * L ^ 4) := by field_simp [hYpos.ne']; ring
  have hL2_le : L ^ (4 * C) * L ^ 2 ≤ L ^ (4 * C + 3 * A₀ + 8) := by
    rw [← Real.rpow_natCast L 2, ← Real.rpow_add hLpos]
    exact Real.rpow_le_rpow_of_exponent_le hL1 (by push_cast; linarith)
  have hL4_le : L ^ (4 * C) * (L ^ (3 * A₀) * L ^ 4) ≤ L ^ (4 * C + 3 * A₀ + 8) := by
    rw [← Real.rpow_natCast L 4, ← Real.rpow_add hLpos, ← Real.rpow_add hLpos]
    exact Real.rpow_le_rpow_of_exponent_le hL1 (by push_cast; linarith)
  dsimp only at hsplit
  calc SabsPrimX x N k lam η ψ A₀ ζ h a b c₂ d₂ Y α β
      ≤ L ^ (4 * C) * (DiagSum + (16 * L ^ (3 * A₀) / (Y : ℝ)) * WinSum) := hsplit
    _ ≤ L ^ (4 * C) * (1024 * VmassX x N k lam ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) * L ^ 2 +
          16384 * 11 * VmassX x N k lam ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) *
            (Y : ℝ) * (L ^ (3 * A₀) * L ^ 4)) :=
        mul_le_mul_of_nonneg_left (add_le_add hDiagSum hWinTerm) (by positivity)
    _ = 1024 * (VmassX x N k lam ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ)) * (L ^ (4 * C) * L ^ 2) +
          16384 * 11 * (VmassX x N k lam ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ)) *
            (L ^ (4 * C) * (L ^ (3 * A₀) * L ^ 4)) := by ring
    _ ≤ 1024 * (VmassX x N k lam ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ)) *
            L ^ (4 * C + 3 * A₀ + 8) +
          16384 * 11 * (VmassX x N k lam ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ)) *
            L ^ (4 * C + 3 * A₀ + 8) := by
        exact add_le_add (mul_le_mul_of_nonneg_left hL2_le (by positivity))
          (mul_le_mul_of_nonneg_left hL4_le (by positivity))
    _ = C' * VmassX x N k lam ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) *
          L ^ (4 * C + 3 * A₀ + 8) := by simp only [hC'def]; ring

end KcShiftCor147
