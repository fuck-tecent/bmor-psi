import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Data.Finset.Card
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

theorem Conjectures.TriangleLogSaving.Y062 : (∀ (X M : ℕ) (C a : ℝ) (f : Fin M → Fin X → ℝ),
  4 ≤ X → 0 ≤ C → 0 ≤ a →
  let k : ℕ := ⌈Real.log (X : ℝ)⌉₊
  let norm2k : (Fin X → ℝ) → ℝ := fun g =>
    Real.rpow ((1 / (X : ℝ)) * ∑ i : Fin X, |g i| ^ (2 * k)) (1 / (2 * (k : ℝ)))
  (∀ m : Fin M, norm2k (f m) ≤ C * Real.rpow (k : ℝ) a) →
  (∀ (p q : ℕ), p ≤ q → q ≤ M → ∀ i : Fin X,
    |∑ m ∈ Finset.univ.filter (fun m : Fin M => p ≤ m.1 ∧ m.1 < q), f m i|
      ≤ Real.sqrt (Real.exp 1) * C * ((q - p : ℕ) : ℝ) * Real.rpow (k : ℝ) a) ∧
  (let gconst : Fin M → Fin X → ℝ := fun _ _ => C * Real.rpow (k : ℝ) a;
    (∀ m : Fin M, norm2k (gconst m) = C * Real.rpow (k : ℝ) a) ∧
    (∀ i : Fin X, (∑ m : Fin M, gconst m i) = C * (M : ℝ) * Real.rpow (k : ℝ) a))) := by
  intro X M C a f hX hC ha
  dsimp only
  intro hnorm
  set k : ℕ := ⌈Real.log (X : ℝ)⌉₊
  have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hX_gt1 : (1 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 1 < X)
  have hlog_pos : 0 < Real.log (X : ℝ) := Real.log_pos hX_gt1
  have hk_ge_log : Real.log (X : ℝ) ≤ (k : ℝ) := Nat.le_ceil (Real.log (X : ℝ))
  have hk_pos_real : (0 : ℝ) < (k : ℝ) := lt_of_lt_of_le hlog_pos hk_ge_log
  have hk_ne : (k : ℝ) ≠ 0 := hk_pos_real.ne'
  have hp_pos : (0 : ℝ) < 1 / (2 * (k : ℝ)) := by positivity
  have hX_rpow_le : Real.rpow (X : ℝ) (1 / (2 * (k : ℝ))) ≤ Real.sqrt (Real.exp 1) := by
    have hlhs : Real.rpow (X : ℝ) (1 / (2 * (k : ℝ))) =
        Real.exp (Real.log (X : ℝ) * (1 / (2 * (k : ℝ)))) :=
      Real.rpow_def_of_pos hX_pos (1 / (2 * (k : ℝ)))
    have hrhs : Real.sqrt (Real.exp 1) = Real.exp (1 / 2) := by
      rw [Real.sqrt_eq_iff_eq_sq (Real.exp_pos 1).le (Real.exp_pos (1 / 2)).le, sq, ← Real.exp_add]
      congr 1; norm_num
    rw [hlhs, hrhs]
    apply Real.exp_le_exp.mpr
    have hdiv : Real.log (X : ℝ) * (1 / (2 * (k : ℝ))) ≤ (k : ℝ) * (1 / (2 * (k : ℝ))) :=
      mul_le_mul_of_nonneg_right hk_ge_log hp_pos.le
    have hsimp : (k : ℝ) * (1 / (2 * (k : ℝ))) = 1 / 2 := by field_simp [hk_ne]
    linarith
  have hka_nn : 0 ≤ Real.rpow (k : ℝ) a := Real.rpow_nonneg hk_pos_real.le a
  have hCka_nn : 0 ≤ C * Real.rpow (k : ℝ) a := mul_nonneg hC hka_nn
  constructor
  · intro p q hpq hqM i
    set S : Finset (Fin M) := Finset.univ.filter (fun m : Fin M => p ≤ m.1 ∧ m.1 < q)
    have hcard : S.card = q - p := by
      have himg : S.image Fin.val = Finset.Ico p q := by
        ext n
        simp only [S, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_Ico]
        constructor
        · rintro ⟨m, ⟨h1, h2⟩, rfl⟩; exact ⟨h1, h2⟩
        · rintro ⟨h1, h2⟩; exact ⟨⟨n, by omega⟩, ⟨h1, h2⟩, rfl⟩
      rw [← Finset.card_image_of_injective S Fin.val_injective, himg, Nat.card_Ico]
    have hpt : ∀ m : Fin M, |f m i| ≤ Real.sqrt (Real.exp 1) * (C * Real.rpow (k : ℝ) a) := by
      intro m
      have hsum_nn : 0 ≤ ∑ j : Fin X, |f m j| ^ (2 * k) :=
        Finset.sum_nonneg fun j _ => by positivity
      have hmul_rpow :
          Real.rpow (X : ℝ) (1 / (2 * (k : ℝ))) *
            Real.rpow ((1 / (X : ℝ)) * ∑ j : Fin X, |f m j| ^ (2 * k)) (1 / (2 * (k : ℝ))) =
          Real.rpow (∑ j : Fin X, |f m j| ^ (2 * k)) (1 / (2 * (k : ℝ))) := by
        change (X : ℝ) ^ (1 / (2 * (k : ℝ))) *
            ((1 / (X : ℝ)) * ∑ j : Fin X, |f m j| ^ (2 * k)) ^ (1 / (2 * (k : ℝ))) =
          (∑ j : Fin X, |f m j| ^ (2 * k)) ^ (1 / (2 * (k : ℝ)))
        rw [← Real.mul_rpow hX_pos.le (by positivity)]
        congr 1; field_simp [hX_pos.ne']
      have hsingle : |f m i| ^ (2 * k) ≤ ∑ j : Fin X, |f m j| ^ (2 * k) :=
        Finset.single_le_sum (f := fun j : Fin X => |f m j| ^ (2 * k))
          (fun j _ => by positivity) (Finset.mem_univ i)
      have hcancel : Real.rpow (|f m i| ^ (2 * k)) (1 / (2 * (k : ℝ))) = |f m i| := by
        change (|f m i| ^ (2 * k)) ^ (1 / (2 * (k : ℝ))) = |f m i|
        rw [← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg (f m i))]
        have hexp : ((2 * k : ℕ) : ℝ) * (1 / (2 * (k : ℝ))) = 1 := by
          push_cast; field_simp [hk_ne]
        rw [hexp, Real.rpow_one]
      have hfi_le : |f m i| ≤ Real.rpow (X : ℝ) (1 / (2 * (k : ℝ))) *
          Real.rpow ((1 / (X : ℝ)) * ∑ j : Fin X, |f m j| ^ (2 * k)) (1 / (2 * (k : ℝ))) := by
        rw [hmul_rpow, ← hcancel]
        exact Real.rpow_le_rpow (by positivity) hsingle hp_pos.le
      have hnorm_nn : 0 ≤ Real.rpow ((1 / (X : ℝ)) * ∑ j : Fin X, |f m j| ^ (2 * k)) (1 / (2 * (k : ℝ))) :=
        Real.rpow_nonneg (by positivity) _
      have hprod := mul_le_mul hX_rpow_le (hnorm m) hnorm_nn (Real.sqrt_nonneg _)
      linarith
    calc |∑ m ∈ S, f m i|
        ≤ ∑ m ∈ S, |f m i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _m ∈ S, (Real.sqrt (Real.exp 1) * (C * Real.rpow (k : ℝ) a)) :=
          Finset.sum_le_sum fun m _ => hpt m
      _ = (S.card : ℝ) * (Real.sqrt (Real.exp 1) * (C * Real.rpow (k : ℝ) a)) := by
          simp only [Finset.sum_const, nsmul_eq_mul]
      _ = Real.sqrt (Real.exp 1) * C * ((q - p : ℕ) : ℝ) * Real.rpow (k : ℝ) a := by
          rw [hcard]; ring
  · constructor
    · intro _m
      have hsum : (∑ _i : Fin X, |C * Real.rpow (k : ℝ) a| ^ (2 * k)) =
          (X : ℝ) * (C * Real.rpow (k : ℝ) a) ^ (2 * k) := by
        simp only [abs_of_nonneg hCka_nn, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]
      rw [hsum]
      have hsimp : (1 / (X : ℝ)) * ((X : ℝ) * (C * Real.rpow (k : ℝ) a) ^ (2 * k)) =
          (C * Real.rpow (k : ℝ) a) ^ (2 * k) := by
        field_simp [hX_pos.ne']
      rw [hsimp]
      change ((C * Real.rpow (k : ℝ) a) ^ (2 * k)) ^ (1 / (2 * (k : ℝ))) = C * Real.rpow (k : ℝ) a
      rw [← Real.rpow_natCast, ← Real.rpow_mul hCka_nn]
      have hexp : ((2 * k : ℕ) : ℝ) * (1 / (2 * (k : ℝ))) = 1 := by
        push_cast; field_simp [hk_ne]
      rw [hexp, Real.rpow_one]
    · intro _i
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
