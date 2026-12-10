import Mathlib
import Conjectures.Goldbach.KcOmegaAlmostAllShort.Defs
import Conjectures.Goldbach.KcOmegaAlmostAllShort.ShortMinorArcsA
import Conjectures.Goldbach.KcOmegaAlmostAllShort.ShortMinorArcsB

namespace KcAAS

namespace SMA
noncomputable section

open Finset Filter MeasureTheory Goldbach GoldbachSmoothing
open scoped BigOperators Interval Classical


lemma char_error_L2_bound
    {C_V : ℝ} (hCV : 0 < C_V)
    (hVar : ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (X' δ δs : ℝ),
      100 ≤ X' → 0 < δ → δ ≤ 1 / 4 → 0 < δs → δs ≤ δ →
      ∫ t in X'..(2 * X'), ‖smoothedDiff χ δ δs t‖ ^ 2 ≤
        C_V * X' ^ 2 * δ * (Real.log X') ^ 2 * (Real.log (4 * (q : ℝ) / δ)) ^ 2)
    {q : ℕ} [NeZero q] {X' H H1 : ℝ}
    (hX' : 100 ≤ X') (hH_lo : 1000 ≤ H) (hH_hi : H ≤ X' ^ ((1 : ℝ) / 3))
    (hq_le : (q : ℝ) ≤ Real.sqrt H) (hH1_lo : Real.sqrt H / 2 ≤ H1)
    (hH1_hi : H1 ≤ H) (hq_div_H1 : (q : ℝ) / H1 ≤ 2 / Real.sqrt H) :
    let I_X : Finset ℕ := Ioc ⌊X'⌋₊ ⌊2 * X'⌋₊
    ∑ χ : DirichletCharacter ℂ q,
      ∫ θ in (-(1 / H1))..(1 / H1), ‖∑ n ∈ I_X, (twistedCoefficient χ n - principalFlag χ) * eC ((n : ℝ) * θ)‖ ^ 2 ≤
      (2 * Real.pi ^ 2) * (10 + 2304 + 9216 + 64 * C_V) * X' * H ^ (-(1 : ℝ) / 6) * (Real.log X') ^ 4 := by
  intro I_X
  have hX'pos : 0 < X' := by linarith
  have hHpos : 0 < H := by linarith
  have hsqrtH_ge : 30 ≤ Real.sqrt H := (Real.le_sqrt (by norm_num) hHpos.le).mpr (by linarith)
  have hH1_ge2pi : 2 * Real.pi ≤ H1 := by linarith [Real.pi_lt_four]
  have hH1_pos : 0 < H1 := by linarith
  have hH1_le_X4 : H1 ≤ X' / 4 := by
    have h4 : 4 * X' ^ ((1 : ℝ) / 3) ≤ X' := by
      by_contra hlt; push Not at hlt
      have h3 : (4 * X' ^ ((1 : ℝ) / 3)) ^ 3 = 64 * X' := by
        rw [mul_pow, ← Real.rpow_natCast (X' ^ ((1 : ℝ) / 3)) 3, ← Real.rpow_mul hX'pos.le]; norm_num
      have hlt3 := pow_lt_pow_left₀ hlt hX'pos.le (by norm_num : 3 ≠ 0)
      have h64 : 64 ≤ X' ^ 2 := by nlinarith only [hX']
      nlinarith [hlt3, h3, h64]
    linarith
  set L : ℝ := Real.log X'; set K : ℕ := ⌈H ^ ((1 : ℝ) / 3)⌉₊
  have hL4 : 4 < L := lt_of_lt_of_le log_hundred_gt_four (Real.log_le_log (by norm_num) hX')
  have hH13_ge : 2 ≤ H ^ ((1 : ℝ) / 3) := by
    rw [show (2 : ℝ) = (8 : ℝ) ^ ((1 : ℝ) / 3) by rw [show (8 : ℝ) = (2 : ℝ) ^ (3 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]; norm_num]
    exact Real.rpow_le_rpow (by norm_num) (by linarith) (by norm_num)
  have hK_ge : H ^ ((1 : ℝ) / 3) ≤ (K : ℝ) := Nat.le_ceil _
  have hK_le : (K : ℝ) ≤ 2 * H ^ ((1 : ℝ) / 3) := by linarith [Nat.ceil_lt_add_one (by positivity : 0 ≤ H ^ ((1 : ℝ) / 3))]
  have hK_ge1 : 1 ≤ K := by exact_mod_cast (by linarith : (1 : ℝ) ≤ (K : ℝ))
  have hcard : (Fintype.card (DirichletCharacter ℂ q) : ℝ) ≤ (q : ℝ) := by
    rw [← Nat.card_eq_fintype_card, DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ q]
    exact_mod_cast Nat.totient_le q
  have hsum_bd : ∑ χ : DirichletCharacter ℂ q,
        ∫ θ in (-(1 / H1))..(1 / H1), ‖∑ n ∈ I_X, (twistedCoefficient χ n - principalFlag χ) * eC ((n : ℝ) * θ)‖ ^ 2 ≤
      (2 * Real.pi ^ 2) * (q : ℝ) *
        (10 * H1 * L ^ 2 + 2304 * X' * L ^ 2 / (K : ℝ) ^ 2 + 2304 * X' * L ^ 2 / H1 ^ 2 + 16 * C_V * (K : ℝ) * X' * L ^ 4 / H1) :=
    calc _ ≤ ∑ _χ : DirichletCharacter ℂ q, ((2 * Real.pi ^ 2 / H1 ^ 2) *
              (10 * H1 ^ 3 * L ^ 2 + 2304 * X' * (H1 ^ 2 / (K : ℝ) ^ 2 + 1) * L ^ 2 + 16 * C_V * (K : ℝ) * X' * H1 * L ^ 4)) :=
            sum_le_sum fun χ _ => char_error_single_bound hCV hVar χ hX' hH_hi hq_le hH1_ge2pi hH1_le_X4 hK_ge1
      _ = (Fintype.card (DirichletCharacter ℂ q) : ℝ) * ((2 * Real.pi ^ 2) *
            (10 * H1 * L ^ 2 + 2304 * X' * L ^ 2 / (K : ℝ) ^ 2 + 2304 * X' * L ^ 2 / H1 ^ 2 + 16 * C_V * (K : ℝ) * X' * L ^ 4 / H1)) := by
          rw [sum_const, card_univ, nsmul_eq_mul]; congr 1; field_simp [hH1_pos.ne']; ring
      _ ≤ _ := (mul_le_mul_of_nonneg_right hcard (by positivity)).trans_eq (by ring)
  have hL24 : L ^ 2 ≤ L ^ 4 := by
    have hL1 : 1 ≤ L ^ 2 := by nlinarith only [hL4]
    nlinarith only [hL1, sq_nonneg L]
  have hsqrtH : Real.sqrt H = H ^ ((1 : ℝ) / 2) := Real.sqrt_eq_rpow H
  have hT1 : (q : ℝ) * (10 * H1 * L ^ 2) ≤ 10 * X' * H ^ (-(1 : ℝ) / 6) * L ^ 4 := by
    have hqH1 : (q : ℝ) * H1 ≤ X' * H ^ (-(1 : ℝ) / 6) := by
      have h32 : Real.sqrt H * H ≤ X' ^ ((1 : ℝ) / 2) := by
        rw [hsqrtH, ← Real.rpow_add_one hHpos.ne', show (1 : ℝ) / 2 + 1 = 3 / 2 by norm_num]
        exact (Real.rpow_le_rpow hHpos.le hH_hi (by norm_num)).trans_eq (by rw [← Real.rpow_mul hX'pos.le]; norm_num)
      have h16 : H ^ ((1 : ℝ) / 6) ≤ X' ^ ((1 : ℝ) / 2) :=
        calc H ^ ((1 : ℝ) / 6) ≤ (X' ^ ((1 : ℝ) / 3)) ^ ((1 : ℝ) / 6) := Real.rpow_le_rpow hHpos.le hH_hi (by norm_num)
          _ = X' ^ ((1 : ℝ) / 18) := by rw [← Real.rpow_mul hX'pos.le]; norm_num
          _ ≤ X' ^ ((1 : ℝ) / 2) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      refine (mul_le_mul hq_le hH1_hi hH1_pos.le (Real.sqrt_nonneg _)).trans (h32.trans ?_)
      rw [show -(1 : ℝ) / 6 = -((1 : ℝ) / 6) by ring, Real.rpow_neg hHpos.le, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos hHpos _)]
      exact (mul_le_mul_of_nonneg_left h16 (by positivity)).trans_eq (by rw [← Real.rpow_add hX'pos]; norm_num)
    exact (show (q : ℝ) * (10 * H1 * L ^ 2) = 10 * ((q : ℝ) * H1) * L ^ 2 by ring).le.trans
      ((mul_le_mul (mul_le_mul_of_nonneg_left hqH1 (by norm_num)) hL24 (sq_nonneg _) (by positivity)).trans_eq (by ring))
  have hT2 : (q : ℝ) * (2304 * X' * L ^ 2 / (K : ℝ) ^ 2) ≤ 2304 * X' * H ^ (-(1 : ℝ) / 6) * L ^ 4 := by
    have hK2 : H ^ ((2 : ℝ) / 3) ≤ (K : ℝ) ^ 2 :=
      (show H ^ ((2 : ℝ) / 3) = (H ^ ((1 : ℝ) / 3)) ^ 2 by rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hHpos.le]; norm_num).le.trans
        (pow_le_pow_left₀ (by positivity) hK_ge 2)
    have hqK : (q : ℝ) / (K : ℝ) ^ 2 ≤ H ^ (-(1 : ℝ) / 6) :=
      (div_le_div₀ (Real.sqrt_nonneg _) hq_le (by positivity) hK2).trans_eq
        (by rw [hsqrtH, ← Real.rpow_sub hHpos]; congr 1; norm_num)
    exact (show (q : ℝ) * (2304 * X' * L ^ 2 / (K : ℝ) ^ 2) = 2304 * X' * ((q : ℝ) / (K : ℝ) ^ 2) * L ^ 2 by ring).le.trans
      (mul_le_mul (mul_le_mul_of_nonneg_left hqK (by positivity)) hL24 (sq_nonneg _) (by positivity))
  have hT3 : (q : ℝ) * (2304 * X' * L ^ 2 / H1 ^ 2) ≤ 9216 * X' * H ^ (-(1 : ℝ) / 6) * L ^ 4 := by
    have hqH : (q : ℝ) / H1 ^ 2 ≤ 4 * H ^ (-(1 : ℝ) / 6) :=
      calc (q : ℝ) / H1 ^ 2 = ((q : ℝ) / H1) * (1 / H1) := by ring
        _ ≤ (2 / Real.sqrt H) * (2 / Real.sqrt H) :=
            mul_le_mul hq_div_H1 (by rw [div_le_div_iff₀ hH1_pos (Real.sqrt_pos.mpr hHpos)]; linarith) (by positivity) (by positivity)
        _ = 4 * H ^ (-1 : ℝ) := by
            rw [show (2 / Real.sqrt H) * (2 / Real.sqrt H) = 4 / (Real.sqrt H * Real.sqrt H) by ring, Real.mul_self_sqrt hHpos.le, Real.rpow_neg_one, div_eq_mul_inv]
        _ ≤ 4 * H ^ (-(1 : ℝ) / 6) := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)) (by norm_num)
    exact (show (q : ℝ) * (2304 * X' * L ^ 2 / H1 ^ 2) = 2304 * X' * ((q : ℝ) / H1 ^ 2) * L ^ 2 by ring).le.trans
      ((mul_le_mul (mul_le_mul_of_nonneg_left hqH (by positivity)) hL24 (sq_nonneg _) (by positivity)).trans_eq (by ring))
  have hT4 : (q : ℝ) * (16 * C_V * (K : ℝ) * X' * L ^ 4 / H1) ≤ 64 * C_V * X' * H ^ (-(1 : ℝ) / 6) * L ^ 4 := by
    have hqK : ((q : ℝ) / H1) * (K : ℝ) ≤ 4 * H ^ (-(1 : ℝ) / 6) :=
      (mul_le_mul hq_div_H1 hK_le (by positivity) (by positivity)).trans_eq
        (by rw [hsqrtH, show 2 / H ^ ((1 : ℝ) / 2) * (2 * H ^ ((1 : ℝ) / 3)) = 4 * (H ^ ((1 : ℝ) / 3) / H ^ ((1 : ℝ) / 2)) by ring, ← Real.rpow_sub hHpos]; congr 2; norm_num)
    calc (q : ℝ) * (16 * C_V * (K : ℝ) * X' * L ^ 4 / H1) = 16 * C_V * X' * (((q : ℝ) / H1) * (K : ℝ)) * L ^ 4 := by ring
      _ ≤ 16 * C_V * X' * (4 * H ^ (-(1 : ℝ) / 6)) * L ^ 4 := by gcongr
      _ = 64 * C_V * X' * H ^ (-(1 : ℝ) / 6) * L ^ 4 := by ring
  calc ∑ χ : DirichletCharacter ℂ q, _
      ≤ (2 * Real.pi ^ 2) * ((q : ℝ) * (10 * H1 * L ^ 2) + (q : ℝ) * (2304 * X' * L ^ 2 / (K : ℝ) ^ 2) +
          (q : ℝ) * (2304 * X' * L ^ 2 / H1 ^ 2) + (q : ℝ) * (16 * C_V * (K : ℝ) * X' * L ^ 4 / H1)) := hsum_bd.trans_eq (by ring)
    _ ≤ (2 * Real.pi ^ 2) * (10 * X' * H ^ (-(1 : ℝ) / 6) * L ^ 4 + 2304 * X' * H ^ (-(1 : ℝ) / 6) * L ^ 4 +
          9216 * X' * H ^ (-(1 : ℝ) / 6) * L ^ 4 + 64 * C_V * X' * H ^ (-(1 : ℝ) / 6) * L ^ 4) :=
        mul_le_mul_of_nonneg_left (by linarith only [hT1, hT2, hT3, hT4]) (by positivity)
    _ = _ := by ring


lemma expSum_fBlock_char_decomp {q : ℕ} [NeZero q] (a : ℤ) (hcop : Nat.Coprime a.natAbs q)
    {X' : ℝ} (hX'pos : 0 < X') (θ : ℝ) :
    let I_X : Finset ℕ := Ioc ⌊X'⌋₊ ⌊2 * X'⌋₊
    expSum (fBlock X') ((a : ℝ) / (q : ℝ) + θ) =
      (∑ n ∈ I_X.filter (fun n => ¬ Nat.Coprime n q),
        (ArithmeticFunction.vonMangoldt n : ℂ) * eC (((a * (n : ℤ) : ℤ) : ℝ) / (q : ℝ)) * eC ((n : ℝ) * θ)) +
      ((gaussUnitSum (1 : DirichletCharacter ℂ q) / (Nat.totient q : ℂ)) * ∑ n ∈ I_X, eC ((n : ℝ) * θ)) +
      ((1 / (Nat.totient q : ℂ)) * ∑ χ : DirichletCharacter ℂ q,
        gaussUnitSum χ⁻¹ * χ (a : ZMod q) * ∑ n ∈ I_X, (twistedCoefficient χ n - principalFlag χ) * eC ((n : ℝ) * θ)) := by
  intro I_X
  have hsum_IX : expSum (fBlock X') ((a : ℝ) / (q : ℝ) + θ) =
      ∑ n ∈ I_X, (ArithmeticFunction.vonMangoldt n : ℂ) * eC (((a * (n : ℤ) : ℤ) : ℝ) / (q : ℝ)) * eC ((n : ℝ) * θ) := by
    rw [expSum_eq_sum_of_subset (fBlock_support_subset hX'pos), sum_image (fun _ _ _ _ h => Nat.cast_injective h)]
    refine sum_congr rfl fun n hn => ?_
    have hn1 : X' < (n : ℝ) := (Nat.floor_lt hX'pos.le).mp (mem_Ioc.mp hn).1
    have hn2 : (n : ℝ) ≤ 2 * X' := (show (n : ℝ) ≤ (⌊2 * X'⌋₊ : ℝ) by exact_mod_cast (mem_Ioc.mp hn).2).trans (Nat.floor_le (by positivity))
    rw [show fBlock X' (n : ℤ) = (ArithmeticFunction.vonMangoldt n : ℂ) by unfold fBlock; simp [hn1, hn2], mul_assoc, ← eC_add]
    congr 2; push_cast; ring
  rw [hsum_IX, ← sum_filter_add_sum_filter_not I_X (fun n => ¬ Nat.Coprime n q)]
  have ha_unit : IsUnit (a : ZMod q) := by
    have h1 := (ZMod.isUnit_iff_coprime a.natAbs q).mpr hcop
    rcases Int.natAbs_eq a with hp | hn
    · have : (a : ZMod q) = ((a.natAbs : ℕ) : ZMod q) := by rw [← Int.cast_natCast, ← hp]
      rwa [this]
    · have : (a : ZMod q) = -((a.natAbs : ℕ) : ZMod q) := by rw [← Int.cast_natCast, ← Int.cast_neg, ← hn]
      rw [this]; exact h1.neg
  have hterm_cop : ∀ n ∈ I_X, (if Nat.Coprime n q then
      (ArithmeticFunction.vonMangoldt n : ℂ) * eC (((a * (n : ℤ) : ℤ) : ℝ) / (q : ℝ)) * eC ((n : ℝ) * θ) else 0) =
      (1 / (Nat.totient q : ℂ)) * ∑ χ : DirichletCharacter ℂ q,
        gaussUnitSum χ⁻¹ * χ (a : ZMod q) * (twistedCoefficient χ n * eC ((n : ℝ) * θ)) := fun n _ => by
    by_cases hnc : Nat.Coprime n q
    · rw [ite_eq_left hnc, eQ_int_mul a n, eQ_eq_char_sum (ha_unit.mul ((ZMod.isUnit_iff_coprime n q).mpr hnc))]
      have hre : (ArithmeticFunction.vonMangoldt n : ℂ) * ((1 / (Nat.totient q : ℂ)) * ∑ χ : DirichletCharacter ℂ q,
            gaussUnitSum χ⁻¹ * χ ((a : ZMod q) * (n : ZMod q))) * eC ((n : ℝ) * θ) =
          (1 / (Nat.totient q : ℂ)) * ((ArithmeticFunction.vonMangoldt n : ℂ) *
            ((∑ χ : DirichletCharacter ℂ q, gaussUnitSum χ⁻¹ * χ ((a : ZMod q) * (n : ZMod q))) * eC ((n : ℝ) * θ))) := by ring
      rw [hre]; congr 1; rw [sum_mul, mul_sum]
      exact sum_congr rfl fun χ _ => by unfold twistedCoefficient; rw [Pi.mul_apply, map_mul]; ring
    · rw [ite_eq_right hnc]; symm; rw [mul_eq_zero]; right
      exact sum_eq_zero fun χ _ => by
        unfold twistedCoefficient; rw [Pi.mul_apply, MulChar.map_nonunit χ (fun h => hnc ((ZMod.isUnit_iff_coprime n q).mp h))]; ring
  have hcop_part : (∑ n ∈ I_X.filter (fun n => ¬¬ Nat.Coprime n q),
        (ArithmeticFunction.vonMangoldt n : ℂ) * eC (((a * (n : ℤ) : ℤ) : ℝ) / (q : ℝ)) * eC ((n : ℝ) * θ)) =
      ((gaussUnitSum (1 : DirichletCharacter ℂ q) / (Nat.totient q : ℂ)) * ∑ n ∈ I_X, eC ((n : ℝ) * θ)) +
      ((1 / (Nat.totient q : ℂ)) * ∑ χ : DirichletCharacter ℂ q,
        gaussUnitSum χ⁻¹ * χ (a : ZMod q) * ∑ n ∈ I_X, (twistedCoefficient χ n - principalFlag χ) * eC ((n : ℝ) * θ)) := by
    rw [sum_filter, sum_congr rfl fun n hn => by simp only [not_not]; exact hterm_cop n hn, ← mul_sum, sum_comm,
      show (∑ χ : DirichletCharacter ℂ q, ∑ n ∈ I_X, gaussUnitSum χ⁻¹ * χ (a : ZMod q) * (twistedCoefficient χ n * eC ((n : ℝ) * θ))) =
        ∑ χ : DirichletCharacter ℂ q, gaussUnitSum χ⁻¹ * χ (a : ZMod q) * ∑ n ∈ I_X, twistedCoefficient χ n * eC ((n : ℝ) * θ) from
        sum_congr rfl fun _ _ => (mul_sum _ _ _).symm]
    have hsp : ∀ χ : DirichletCharacter ℂ q, (∑ n ∈ I_X, twistedCoefficient χ n * eC ((n : ℝ) * θ)) =
        principalFlag χ * (∑ n ∈ I_X, eC ((n : ℝ) * θ)) + ∑ n ∈ I_X, (twistedCoefficient χ n - principalFlag χ) * eC ((n : ℝ) * θ) := fun χ => by
      rw [mul_sum, ← sum_add_distrib]; exact sum_congr rfl fun _ _ => by ring
    simp_rw [hsp, mul_add, sum_add_distrib, mul_add]; congr 1
    rw [sum_eq_single (1 : DirichletCharacter ℂ q) (fun _ _ hne => by unfold principalFlag; simp [hne]) (fun h => absurd (mem_univ _) h),
      inv_one, MulChar.one_apply ha_unit]; unfold principalFlag; simp; ring
  rw [hcop_part]; ring


lemma norm_add_three_sq_le (x y z : ℂ) : ‖x + y + z‖ ^ 2 ≤ 3 * ‖x‖ ^ 2 + 3 * ‖y‖ ^ 2 + 3 * ‖z‖ ^ 2 := by
  have h1 : ‖x + y + z‖ ≤ ‖x‖ + ‖y‖ + ‖z‖ := (norm_add_le (x + y) z).trans (add_le_add (norm_add_le x y) le_rfl)
  nlinarith only [pow_le_pow_left₀ (norm_nonneg _) h1 2, sq_nonneg (‖x‖ - ‖y‖), sq_nonneg (‖y‖ - ‖z‖), sq_nonneg (‖x‖ - ‖z‖)]


lemma short_minor_arc_sup_bound (B ε : ℝ) (hB : 0 < B) (hε : 0 < ε) :
    ∃ Ustar : ℝ, 0 < Ustar ∧ ∀ U : ℝ, Ustar ≤ U →
      ∃ Vstar : ℝ, 0 < Vstar ∧ ∀ V : ℝ, Vstar ≤ V →
        ∃ C_sup : ℝ, 0 < C_sup ∧ ∃ X0 : ℝ, 100 ≤ X0 ∧ ∀ X' : ℝ, X0 ≤ X' →
          ∀ H : ℝ, X' ^ ((8 : ℝ) / 33 + ε) ≤ H → H ≤ X' ^ ((1 : ℝ) / 3) →
            ∀ ϑ0 : ℝ,
              ∫ ϑ in (Mset X' U V)ᶜ ∩ Set.Icc (ϑ0 - 1 / (2 * H)) (ϑ0 + 1 / (2 * H)),
                ‖expSum (fBlock X') ϑ‖ ^ 2 ≤ C_sup * X' * (Real.log X') ^ (-B) := by
  obtain ⟨C_V, hCV, hVar⟩ := grh_short_interval_L2_variance
  refine ⟨B, hB, fun U hU => ⟨B, hB, fun V hV => ?_⟩⟩
  set C_err : ℝ := (2 * Real.pi ^ 2) * (10 + 2304 + 9216 + 64 * C_V)
  set C_sup : ℝ := 3 * (2048 + 8 + C_err)
  obtain ⟨X_pow, hX_pow_ge, hX_pow⟩ := log_rpow_le_rpow_threshold (p := B + 6) (c := (4 : ℝ) / 99) (by linarith) (by norm_num)
  set X_H : ℝ := (1000 : ℝ) ^ ((33 : ℝ) / 8)
  refine ⟨C_sup, by dsimp [C_sup, C_err]; positivity, max X_pow X_H, le_trans hX_pow_ge (le_max_left _ _), fun X' hX' H hH_lo hH_hi ϑ0 => ?_⟩
  have hX'100 : 100 ≤ X' := le_trans hX_pow_ge (le_trans (le_max_left _ _) hX')
  have hX'pos : 0 < X' := by linarith
  have hX'_pow := hX_pow X' (le_trans (le_max_left _ _) hX')
  have hH_833 : X' ^ ((8 : ℝ) / 33) ≤ H := (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)).trans hH_lo
  have hH_1000 : 1000 ≤ H :=
    ((show (1000 : ℝ) = X_H ^ ((8 : ℝ) / 33) by dsimp [X_H]; rw [← Real.rpow_mul (by norm_num)]; norm_num).le.trans
      (Real.rpow_le_rpow (by positivity) (le_trans (le_max_right _ _) hX') (by norm_num))).trans hH_833
  have hHpos : 0 < H := by linarith
  set Q1 : ℝ := Real.sqrt H
  have hQ1_ge : 30 ≤ Q1 := (Real.le_sqrt (by norm_num) hHpos.le).mpr (by linarith)
  set NQ : ℕ := ⌊Q1⌋₊
  have hNQ_pos : 0 < NQ := Nat.floor_pos.mpr (by linarith)
  obtain ⟨r, hr_dist, hr_den⟩ := Real.exists_rat_abs_sub_le_and_den_le ϑ0 hNQ_pos
  set a : ℤ := r.num; set q : ℕ := r.den
  have hq_pos : 0 < q := r.pos; have : NeZero q := ⟨hq_pos.ne'⟩; have hcop : Nat.Coprime a.natAbs q := r.reduced
  have hq_le_Q1 : (q : ℝ) ≤ Q1 := (show (q : ℝ) ≤ (NQ : ℝ) by exact_mod_cast hr_den).trans (Nat.floor_le (by linarith))
  have hdist_Q1 : |ϑ0 - (a : ℝ) / (q : ℝ)| ≤ 1 / ((q : ℝ) * Q1) := by
    rw [← Rat.cast_def r]
    exact hr_dist.trans (div_le_div_of_nonneg_left zero_le_one (by positivity)
      (by rw [mul_comm (q : ℝ) Q1]; exact mul_le_mul_of_nonneg_right (Nat.lt_floor_add_one Q1).le (Nat.cast_nonneg q)))
  set H1 : ℝ := min H ((q : ℝ) * Q1 / 2)
  have hH1_lo : Q1 / 2 ≤ H1 := le_min (by nlinarith only [Real.sq_sqrt hHpos.le, hQ1_ge]) (by nlinarith only [show (1 : ℝ) ≤ q by exact_mod_cast hq_pos, hQ1_ge])
  have hH1_hi : H1 ≤ H := min_le_left _ _
  have hH1_pos : 0 < H1 := by linarith
  have hq_div_H1 : (q : ℝ) / H1 ≤ 2 / Q1 := by
    rcases le_or_gt H ((q : ℝ) * Q1 / 2) with hle | hgt
    · dsimp [H1]; rw [min_eq_left hle, div_le_div_iff₀ hHpos (by linarith)]; nlinarith only [hq_le_Q1, Real.mul_self_sqrt hHpos.le, hQ1_ge]
    · dsimp [H1]; rw [min_eq_right hgt.le]; field_simp [(by positivity : (q : ℝ) ≠ 0), (by linarith : Q1 ≠ 0)]; exact le_rfl
  set I_X : Finset ℕ := Ioc ⌊X'⌋₊ ⌊2 * X'⌋₊
  set I_M : Set ℝ := {θ : ℝ | (a : ℝ) / (q : ℝ) + θ ∉ Mset X' U V ∧ |θ| ≤ 1 / H1}
  have hIM_meas : MeasurableSet I_M :=
    (((Mset_measurable X' U V).compl).preimage (measurable_const.add measurable_id)).inter (isClosed_le continuous_abs continuous_const).measurableSet
  have hIM_sub : I_M ⊆ Set.Icc (-(1 / H1)) (1 / H1) := fun _ hθ => abs_le.mp hθ.2
  have hf_fin := fBlock_support_finite hX'pos
  have hshift_int : ∫ ϑ in (Mset X' U V)ᶜ ∩ Set.Icc (ϑ0 - 1 / (2 * H)) (ϑ0 + 1 / (2 * H)), ‖expSum (fBlock X') ϑ‖ ^ 2 ≤
      ∫ θ in I_M, ‖expSum (fBlock X') ((a : ℝ) / (q : ℝ) + θ)‖ ^ 2 := by
    let S1 : Set ℝ := (Mset X' U V)ᶜ ∩ Set.Icc (ϑ0 - 1 / (2 * H)) (ϑ0 + 1 / (2 * H))
    have hS1_m : MeasurableSet S1 := (Mset_measurable X' U V).compl.inter measurableSet_Icc
    let S2 : Set ℝ := {θ : ℝ | (a : ℝ) / (q : ℝ) + θ ∈ S1}
    have hS2_sub : S2 ⊆ I_M := fun θ hθ => ⟨hθ.1, by
      have h1 : |((a : ℝ) / (q : ℝ) + θ) - ϑ0| ≤ 1 / (2 * H) := abs_le.mpr ⟨by linarith [hθ.2.1], by linarith [hθ.2.2]⟩
      have htri : |θ| ≤ |((a : ℝ) / (q : ℝ) + θ) - ϑ0| + |ϑ0 - (a : ℝ) / (q : ℝ)| := by
        simpa only [show (((a : ℝ) / (q : ℝ) + θ) - ϑ0) + (ϑ0 - (a : ℝ) / (q : ℝ)) = θ by ring] using abs_add_le (((a : ℝ) / (q : ℝ) + θ) - ϑ0) (ϑ0 - (a : ℝ) / (q : ℝ))
      have hb1 : 1 / (2 * H) ≤ 1 / (2 * H1) := one_div_le_one_div_of_le (by positivity) (by linarith)
      have hb2 : 1 / ((q : ℝ) * Q1) ≤ 1 / (2 * H1) := one_div_le_one_div_of_le (by positivity) (by linarith [min_le_right H ((q : ℝ) * Q1 / 2)])
      have hsum1 : 1 / (2 * H1) + 1 / (2 * H1) = 1 / H1 := by field_simp [hH1_pos.ne']; norm_num
      linarith⟩
    have hS2_m : MeasurableSet S2 := hS1_m.preimage (measurable_const.add measurable_id)
    have hchg : ∫ ϑ in S1, ‖expSum (fBlock X') ϑ‖ ^ 2 = ∫ θ in S2, ‖expSum (fBlock X') ((a : ℝ) / (q : ℝ) + θ)‖ ^ 2 := by
      rw [← integral_indicator hS1_m, ← integral_indicator hS2_m,
        ← integral_add_left_eq_self (fun ϑ => S1.indicator (fun x => ‖expSum (fBlock X') x‖ ^ 2) ϑ) ((a : ℝ) / (q : ℝ))]; congr 1
    rw [hchg]
    exact setIntegral_mono_set (((continuous_pow 2).comp ((expSum_continuous hf_fin).comp (continuous_const.add continuous_id)).norm).continuousOn.integrableOn_Icc.mono_set hIM_sub)
      (Eventually.of_forall fun _ => sq_nonneg _) (Eventually.of_forall hS2_sub)
  let S_bad : ℝ → ℂ := fun θ => ∑ n ∈ I_X.filter (fun n => ¬ Nat.Coprime n q),
    (ArithmeticFunction.vonMangoldt n : ℂ) * eC (((a * (n : ℤ) : ℤ) : ℝ) / (q : ℝ)) * eC ((n : ℝ) * θ)
  let S_main : ℝ → ℂ := fun θ => (gaussUnitSum (1 : DirichletCharacter ℂ q) / (Nat.totient q : ℂ)) * ∑ n ∈ I_X, eC ((n : ℝ) * θ)
  let S_err : ℝ → ℂ := fun θ => (1 / (Nat.totient q : ℂ)) * ∑ χ : DirichletCharacter ℂ q,
    gaussUnitSum χ⁻¹ * χ (a : ZMod q) * ∑ n ∈ I_X, (twistedCoefficient χ n - principalFlag χ) * eC ((n : ℝ) * θ)
  have hSbad_c : Continuous S_bad := cont_finset_sum _ _ fun _ _ => continuous_const.mul (eC_continuous.comp (continuous_const.mul continuous_id))
  have hSmain_c : Continuous S_main := continuous_const.mul (cont_finset_sum I_X _ fun _ _ => eC_continuous.comp (continuous_const.mul continuous_id))
  have hSerr_c : Continuous S_err := continuous_const.mul (cont_finset_sum _ _ fun _ _ =>
    continuous_const.mul (cont_finset_sum I_X _ fun _ _ => continuous_const.mul (eC_continuous.comp (continuous_const.mul continuous_id))))
  have h3sq : ∫ θ in I_M, ‖expSum (fBlock X') ((a : ℝ) / (q : ℝ) + θ)‖ ^ 2 ≤
      3 * (∫ θ in I_M, ‖S_bad θ‖ ^ 2) + 3 * (∫ θ in I_M, ‖S_main θ‖ ^ 2) + 3 * (∫ θ in I_M, ‖S_err θ‖ ^ 2) := by
    have h1 : IntegrableOn (fun θ => ‖S_bad θ‖ ^ 2) I_M volume := ((continuous_pow 2).comp hSbad_c.norm).continuousOn.integrableOn_Icc.mono_set hIM_sub
    have h2 : IntegrableOn (fun θ => ‖S_main θ‖ ^ 2) I_M volume := ((continuous_pow 2).comp hSmain_c.norm).continuousOn.integrableOn_Icc.mono_set hIM_sub
    have h3 : IntegrableOn (fun θ => ‖S_err θ‖ ^ 2) I_M volume := ((continuous_pow 2).comp hSerr_c.norm).continuousOn.integrableOn_Icc.mono_set hIM_sub
    have h12 : IntegrableOn (fun θ => 3 * ‖S_bad θ‖ ^ 2 + 3 * ‖S_main θ‖ ^ 2) I_M volume := (h1.const_mul 3).add (h2.const_mul 3)
    have h123 : IntegrableOn (fun θ => (3 * ‖S_bad θ‖ ^ 2 + 3 * ‖S_main θ‖ ^ 2) + 3 * ‖S_err θ‖ ^ 2) I_M volume := h12.add (h3.const_mul 3)
    calc ∫ θ in I_M, ‖expSum (fBlock X') ((a : ℝ) / (q : ℝ) + θ)‖ ^ 2
        ≤ ∫ θ in I_M, ((3 * ‖S_bad θ‖ ^ 2 + 3 * ‖S_main θ‖ ^ 2) + 3 * ‖S_err θ‖ ^ 2) :=
          setIntegral_mono_on (((continuous_pow 2).comp ((expSum_continuous hf_fin).comp (continuous_const.add continuous_id)).norm).continuousOn.integrableOn_Icc.mono_set hIM_sub)
            h123 hIM_meas fun θ _ => by
              rw [expSum_fBlock_char_decomp a hcop hX'pos θ]; exact norm_add_three_sq_le (S_bad θ) (S_main θ) (S_err θ)
      _ = _ := by rw [integral_add h12 (h3.const_mul 3), integral_add (h1.const_mul 3) (h2.const_mul 3),
          integral_const_mul, integral_const_mul, integral_const_mul]
  set L : ℝ := Real.log X'
  have hL4 : 4 < L := lt_of_lt_of_le log_hundred_gt_four (Real.log_le_log (by norm_num) hX'100)
  have hL_pow_save : ∀ k : ℝ, 0 ≤ k → k ≤ 6 → H ^ (-(1 : ℝ) / 6) * L ^ k ≤ L ^ (-B) := fun k _ hk6 => by
    have hH_le : H ^ (-(1 : ℝ) / 6) ≤ X' ^ (-(4 : ℝ) / 99) := by
      have h1 : X' ^ ((4 : ℝ) / 99) ≤ H ^ ((1 : ℝ) / 6) :=
        (show X' ^ ((4 : ℝ) / 99) = (X' ^ ((8 : ℝ) / 33)) ^ ((1 : ℝ) / 6) by rw [← Real.rpow_mul hX'pos.le]; congr 1; norm_num).le.trans
          (Real.rpow_le_rpow (by positivity) hH_833 (by norm_num))
      rw [show -(1 : ℝ) / 6 = -((1 : ℝ) / 6) by ring, show -(4 : ℝ) / 99 = -((4 : ℝ) / 99) by ring, Real.rpow_neg hHpos.le, Real.rpow_neg hX'pos.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos hX'pos _) h1
    refine (mul_le_mul hH_le (Real.rpow_le_rpow_of_exponent_le (by linarith) hk6) (Real.rpow_nonneg (by linarith) _) (by positivity)).trans ?_
    rw [show -(4 : ℝ) / 99 = -((4 : ℝ) / 99) by ring, Real.rpow_neg hX'pos.le, inv_mul_eq_div, div_le_iff₀ (Real.rpow_pos_of_pos hX'pos _)]
    rw [show L ^ (6 : ℝ) = L ^ (-B) * L ^ (B + 6) by rw [← Real.rpow_add (by linarith)]; congr 1; ring]
    exact mul_le_mul_of_nonneg_left hX'_pow (by positivity)
  have hBad_bd : ∫ θ in I_M, ‖S_bad θ‖ ^ 2 ≤ 2048 * X' * L ^ (-B) := by
    have hq_2X : (q : ℝ) ≤ 2 * X' := by
      have : Q1 ≤ X' := Real.sqrt_le_iff.mpr ⟨hX'pos.le, by
        have := Real.rpow_le_rpow_of_exponent_le (x := X') (by linarith) (by norm_num : (1 : ℝ) / 3 ≤ 2); norm_cast at this; linarith⟩
      linarith
    have hvol : volume.real I_M ≤ 2 / H1 :=
      (measureReal_mono hIM_sub measure_Icc_lt_top.ne).trans_eq (by rw [Real.volume_real_Icc_of_le (by linarith [div_pos zero_lt_one hH1_pos])]; ring)
    have h1H1 : 1 / H1 ≤ H ^ (-(1 : ℝ) / 6) := by
      have h2 : 2 ≤ H ^ ((1 : ℝ) / 3) := by
        rw [show (2 : ℝ) = (8 : ℝ) ^ ((1 : ℝ) / 3) by rw [show (8 : ℝ) = (2 : ℝ) ^ (3 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]; norm_num]
        exact Real.rpow_le_rpow (by norm_num) (by linarith) (by norm_num)
      have hH1_ge : H ^ ((1 : ℝ) / 6) ≤ H1 := by
        have hmul : H ^ ((1 : ℝ) / 6) * H ^ ((1 : ℝ) / 3) = Q1 := by dsimp [Q1]; rw [← Real.rpow_add hHpos, Real.sqrt_eq_rpow]; congr 1; norm_num
        linarith [mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg hHpos.le ((1 : ℝ) / 6))]
      rw [show -(1 : ℝ) / 6 = -((1 : ℝ) / 6) by ring, Real.rpow_neg hHpos.le, one_div]
      exact inv_anti₀ (Real.rpow_pos_of_pos hHpos _) hH1_ge
    calc ∫ θ in I_M, ‖S_bad θ‖ ^ 2 ≤ ∫ _θ in I_M, (32 * L ^ 3) ^ 2 :=
          setIntegral_mono_on (((continuous_pow 2).comp hSbad_c.norm).continuousOn.integrableOn_Icc.mono_set hIM_sub)
            (integrableOn_const (hs := ((measure_mono hIM_sub).trans_lt measure_Icc_lt_top).ne)) hIM_meas
            fun θ _ => pow_le_pow_left₀ (norm_nonneg _) (noncoprime_vonMangoldt_sum_bound hq_pos hX'100 hq_2X a θ) 2
      _ = volume.real I_M * (1024 * L ^ 6) := by rw [setIntegral_const, smul_eq_mul]; ring
      _ ≤ 2048 * (1 / H1) * L ^ (6 : ℝ) := by norm_cast; exact (mul_le_mul_of_nonneg_right hvol (by positivity)).trans_eq (by ring)
      _ ≤ 2048 * (X' * H ^ (-(1 : ℝ) / 6)) * L ^ (6 : ℝ) := by
          have : 1 / H1 ≤ X' * H ^ (-(1 : ℝ) / 6) := h1H1.trans ((one_mul _).symm.le.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity)))
          gcongr
      _ = 2048 * X' * (H ^ (-(1 : ℝ) / 6) * L ^ (6 : ℝ)) := by ring
      _ ≤ 2048 * X' * L ^ (-B) := mul_le_mul_of_nonneg_left (hL_pow_save 6 (by norm_num) le_rfl) (by positivity)
  have hMain_bd : ∫ θ in I_M, ‖S_main θ‖ ^ 2 ≤ 8 * X' * L ^ (-B) := by
    have hLU : L ^ (-U) ≤ L ^ (-B) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    have hLV : L ^ (-V) ≤ L ^ (-B) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    exact ((main_term_L2_bound (q := q) (H1 := H1) a hcop hX'100 (lt_of_lt_of_le hB hU) (lt_of_lt_of_le hB hV) (by linarith)).trans
      (mul_le_mul_of_nonneg_left (add_le_add hLU hLV) (by positivity))).trans_eq (by ring)
  have hErr_bd : ∫ θ in I_M, ‖S_err θ‖ ^ 2 ≤ C_err * X' * L ^ (-B) := by
    let Eχ : DirichletCharacter ℂ q → ℝ → ℂ := fun χ θ => ∑ n ∈ I_X, (twistedCoefficient χ n - principalFlag χ) * eC ((n : ℝ) * θ)
    have hCS : ∀ θ : ℝ, ‖S_err θ‖ ^ 2 ≤ ∑ χ : DirichletCharacter ℂ q, ‖Eχ χ θ‖ ^ 2 := fun θ => by
      dsimp [S_err]; rw [norm_mul, norm_div, norm_one, Complex.norm_natCast, mul_pow, one_div, inv_pow]
      have hphi_pos : (0 : ℝ) < (Nat.totient q : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq_pos
      have htri : ‖∑ χ : DirichletCharacter ℂ q, gaussUnitSum χ⁻¹ * χ (a : ZMod q) * Eχ χ θ‖ ≤
          ∑ χ : DirichletCharacter ℂ q, ‖gaussUnitSum χ⁻¹‖ * ‖Eχ χ θ‖ :=
        (norm_sum_le _ _).trans (sum_le_sum fun χ _ => by
          rw [norm_mul, norm_mul]
          exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (DirichletCharacter.norm_le_one χ _) (norm_nonneg _)) (norm_nonneg _)).trans_eq (by ring))
      have hcs := (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans (sum_mul_sq_le_sq_mul_sq univ _ _)
      rw [sum_norm_sq_gaussUnitSum q] at hcs
      exact (mul_le_mul_of_nonneg_left hcs (by positivity)).trans_eq (inv_mul_cancel_left₀ (pow_ne_zero 2 hphi_pos.ne') _)
    have hE_int : ∀ χ : DirichletCharacter ℂ q, IntegrableOn (fun θ => ‖Eχ χ θ‖ ^ 2) I_M volume := fun χ =>
      ((continuous_pow 2).comp (cont_finset_sum I_X _ fun _ _ => continuous_const.mul (eC_continuous.comp (continuous_const.mul continuous_id))).norm).continuousOn.integrableOn_Icc.mono_set hIM_sub
    calc ∫ θ in I_M, ‖S_err θ‖ ^ 2
        ≤ ∫ θ in I_M, ∑ χ : DirichletCharacter ℂ q, ‖Eχ χ θ‖ ^ 2 :=
          setIntegral_mono_on (((continuous_pow 2).comp hSerr_c.norm).continuousOn.integrableOn_Icc.mono_set hIM_sub)
            (integrable_finsetSum univ fun χ _ => hE_int χ) hIM_meas fun θ _ => hCS θ
      _ = ∑ χ : DirichletCharacter ℂ q, ∫ θ in I_M, ‖Eχ χ θ‖ ^ 2 := integral_finsetSum univ fun χ _ => hE_int χ
      _ ≤ ∑ χ : DirichletCharacter ℂ q, ∫ θ in (-(1 / H1))..(1 / H1), ‖Eχ χ θ‖ ^ 2 := sum_le_sum fun χ _ => by
          rw [intervalIntegral.integral_of_le (by linarith [div_pos zero_lt_one hH1_pos]), setIntegral_congr_set Ioc_ae_eq_Icc]
          exact setIntegral_mono_set
            ((continuous_pow 2).comp (cont_finset_sum I_X _ fun _ _ => continuous_const.mul (eC_continuous.comp (continuous_const.mul continuous_id))).norm).continuousOn.integrableOn_Icc
            (Eventually.of_forall fun _ => sq_nonneg _) (Eventually.of_forall hIM_sub)
      _ ≤ C_err * X' * H ^ (-(1 : ℝ) / 6) * L ^ 4 := char_error_L2_bound hCV hVar hX'100 hH_1000 hH_hi hq_le_Q1 hH1_lo hH1_hi hq_div_H1
      _ = C_err * X' * (H ^ (-(1 : ℝ) / 6) * L ^ (4 : ℝ)) := by norm_cast; ring
      _ ≤ C_err * X' * L ^ (-B) := mul_le_mul_of_nonneg_left (hL_pow_save 4 (by norm_num) (by norm_num)) (by positivity)
  exact (hshift_int.trans h3sq).trans (by dsimp [C_sup]; linarith only [hBad_bd, hMain_bd, hErr_bd])

end
end SMA

noncomputable section

open Finset Filter MeasureTheory Goldbach GoldbachSmoothing
open scoped BigOperators Interval Classical
open SMA


theorem short_minor_arcs_L2_sum
    (A' ε : ℝ) (hA' : 0 < A') (hε : 0 < ε) :
    ∃ Ustar : ℝ, 0 < Ustar ∧ ∀ U : ℝ, Ustar ≤ U →
      ∃ Vstar : ℝ, 0 < Vstar ∧ ∀ V : ℝ, Vstar ≤ V →
        ∃ C : ℝ, 0 < C ∧ ∃ X0 : ℝ, 4 ≤ X0 ∧ ∀ X' : ℝ, X0 ≤ X' →
          ∀ H : ℝ, X' ^ ((8 : ℝ) / 33 + ε) ≤ H → H ≤ X' ^ ((1 : ℝ) / 3) →
            ∀ g : ℤ → ℂ, (Function.support g).Finite →
              ∀ N0 : ℤ,
                ∑ N ∈ Finset.Icc (N0 - ⌊H⌋) (N0 + ⌊H⌋),
                  ‖(∑' n : ℤ, fBlock X' n * g (N - n)) -
                    MeasureTheory.integral (MeasureTheory.volume.restrict (Mset X' U V ∩ Set.Ico 0 1))
                      (fun ϑ : ℝ => expSum (fBlock X') ϑ * expSum g ϑ *
                        Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (N : ℂ) * (ϑ : ℂ)))‖ ^ 2 ≤
                  C * H * X' * (Real.log X') ^ ((1 - A') / 2) * (∑' n : ℤ, ‖g n‖ ^ 2) := by
  obtain ⟨Ustar, hUstar, hrest⟩ := short_minor_arc_sup_bound (A' + 1) ε (by linarith) hε
  refine ⟨Ustar, hUstar, fun U hU => ?_⟩
  obtain ⟨Vstar, hVstar, hrest2⟩ := hrest U hU
  refine ⟨Vstar, hVstar, fun V hV => ?_⟩
  obtain ⟨C_sup, hC_sup, X0, hX0, hsup⟩ := hrest2 V hV
  refine ⟨120 * Real.sqrt C_sup, by positivity, X0, by linarith, fun X' hX' H hH_lo hH_hi g hg N0 => ?_⟩
  have hX'100 : 100 ≤ X' := le_trans hX0 hX'
  have hX'pos : 0 < X' := by linarith
  have hLpos : 0 < Real.log X' := Real.log_pos (by linarith)
  have hH1 : 1 ≤ H := (Real.one_le_rpow (by linarith) (by positivity)).trans hH_lo
  set I_X : Finset ℕ := Ioc ⌊X'⌋₊ ⌊2 * X'⌋₊
  set Ups : ℝ := Real.sqrt (C_sup * X' * (Real.log X') ^ (-(A' + 1)))
  have hUps_sq : Ups ^ 2 = C_sup * X' * (Real.log X') ^ (-(A' + 1)) := Real.sq_sqrt (by positivity)
  have hfejer := fejer_major_minor_sum_bound (fBlock X') g (fBlock_support_finite hX'pos) hg
    (Mset X' U V) (Mset_measurable X' U V) (Mset_periodic X' U V) H hH1 N0 Ups (Real.sqrt_nonneg _)
    (fun ϑ0 => (hsup X' hX' H hH_lo hH_hi ϑ0).trans_eq hUps_sq.symm)
  have hfL2 : Real.sqrt (∑' n : ℤ, ‖fBlock X' n‖ ^ 2) ≤ 3 * Real.sqrt X' * Real.log X' := by
    have hsum_le : (∑' n : ℤ, ‖fBlock X' n‖ ^ 2) ≤ 8 * X' * (Real.log X') ^ 2 := by
      rw [tsum_eq_sum (s := I_X.image (fun n : ℕ => (n : ℤ)))
        (fun z hz => by have : fBlock X' z = 0 := by_contra fun h => hz (fBlock_support_subset hX'pos h); simp [this]),
        sum_image (fun _ _ _ _ h => Nat.cast_injective h)]
      have hterm : ∀ n ∈ I_X, ‖fBlock X' (n : ℤ)‖ ^ 2 ≤ 4 * (Real.log X') ^ 2 := fun n hn => by
        have hn1 : X' < (n : ℝ) := (Nat.floor_lt hX'pos.le).mp (mem_Ioc.mp hn).1
        have hn2 : (n : ℝ) ≤ 2 * X' := (show (n : ℝ) ≤ (⌊2 * X'⌋₊ : ℝ) by exact_mod_cast (mem_Ioc.mp hn).2).trans (Nat.floor_le (by positivity))
        rw [show fBlock X' (n : ℤ) = (ArithmeticFunction.vonMangoldt n : ℂ) by unfold fBlock; simp [hn1, hn2],
          Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
        have hlog2 : Real.log (2 * X') ≤ 2 * Real.log X' := by
          rw [Real.log_mul (by norm_num) hX'pos.ne']
          have : Real.log 2 ≤ 1 := by rw [Real.log_le_iff_le_exp (by norm_num)]; linarith [Real.exp_one_gt_d9]
          linarith [log_hundred_gt_four, Real.log_le_log (by norm_num) hX'100]
        have hΛ := ArithmeticFunction.vonMangoldt_le_log.trans ((Real.log_le_log (lt_trans hX'pos hn1) hn2).trans hlog2)
        linarith [pow_le_pow_left₀ ArithmeticFunction.vonMangoldt_nonneg hΛ 2]
      have hcard : (I_X.card : ℝ) ≤ 2 * X' := by
        dsimp [I_X]; rw [Nat.card_Ioc]
        exact (show ((⌊2 * X'⌋₊ - ⌊X'⌋₊ : ℕ) : ℝ) ≤ (⌊2 * X'⌋₊ : ℝ) by exact_mod_cast Nat.sub_le _ _).trans (Nat.floor_le (by positivity))
      calc ∑ n ∈ I_X, ‖fBlock X' (n : ℤ)‖ ^ 2 ≤ ∑ _n ∈ I_X, (4 * (Real.log X') ^ 2) := sum_le_sum hterm
        _ = (I_X.card : ℝ) * (4 * (Real.log X') ^ 2) := by simp
        _ ≤ 8 * X' * (Real.log X') ^ 2 := (mul_le_mul_of_nonneg_right hcard (by positivity)).trans_eq (by ring)
    calc Real.sqrt (∑' n : ℤ, ‖fBlock X' n‖ ^ 2)
        ≤ Real.sqrt ((3 * Real.sqrt X' * Real.log X') ^ 2) :=
          Real.sqrt_le_sqrt (by rw [mul_pow, mul_pow, Real.sq_sqrt hX'pos.le]; nlinarith only [hsum_le, hX'pos, sq_nonneg (Real.log X')])
      _ = 3 * Real.sqrt X' * Real.log X' := Real.sqrt_sq (by positivity)
  have hUps_prod : Ups * (3 * Real.sqrt X' * Real.log X') = 3 * Real.sqrt C_sup * X' * (Real.log X') ^ ((1 - A') / 2) := by
    dsimp [Ups]; rw [Real.sqrt_mul (by positivity), Real.sqrt_mul hC_sup.le]
    have hL_pow : Real.sqrt ((Real.log X') ^ (-(A' + 1))) * Real.log X' = (Real.log X') ^ ((1 - A') / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hLpos.le, ← Real.rpow_add_one hLpos.ne']; congr 1; ring
    calc _ = 3 * Real.sqrt C_sup * (Real.sqrt X' * Real.sqrt X') * (Real.sqrt ((Real.log X') ^ (-(A' + 1))) * Real.log X') := by ring
      _ = _ := by rw [Real.mul_self_sqrt hX'pos.le, hL_pow]
  calc ∑ N ∈ Icc (N0 - ⌊H⌋) (N0 + ⌊H⌋), _
      ≤ 40 * H * Ups * Real.sqrt (∑' n : ℤ, ‖fBlock X' n‖ ^ 2) * (∑' n : ℤ, ‖g n‖ ^ 2) := hfejer
    _ ≤ 40 * H * (Ups * (3 * Real.sqrt X' * Real.log X')) * (∑' n : ℤ, ‖g n‖ ^ 2) :=
        mul_le_mul_of_nonneg_right (by rw [mul_assoc (40 * H)]; exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hfL2 (Real.sqrt_nonneg _)) (by positivity))
          (tsum_nonneg fun _ => sq_nonneg _)
    _ = 120 * Real.sqrt C_sup * H * X' * (Real.log X') ^ ((1 - A') / 2) * (∑' n : ℤ, ‖g n‖ ^ 2) := by rw [hUps_prod]; ring

end
end KcAAS
