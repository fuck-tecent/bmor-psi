import Conjectures.TuranHypergraphs.ChungLuFiveVertexInequality
import Conjectures.TuranHypergraphs.GiraudCubicMomentBound
import Conjectures.TuranHypergraphs.ChungLuFiniteAndDensityBound.Weight
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Sigma
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

open Finset
open scoped BigOperators Classical

namespace ChungLuBoundAux

private lemma weighted_cs {α : Type*} (s : Finset α) (wt f g : α → ℚ)
    (hwt : ∀ i ∈ s, 0 ≤ wt i) :
    (∑ i ∈ s, wt i * f i * g i) ^ 2 ≤
      (∑ i ∈ s, wt i * f i ^ 2) * (∑ i ∈ s, wt i * g i ^ 2) := by
  have hnn : 0 ≤ ∑ i ∈ s, ∑ j ∈ s, wt i * wt j * (f i * g j - f j * g i) ^ 2 :=
    Finset.sum_nonneg fun i hi => Finset.sum_nonneg fun j hj =>
      mul_nonneg (mul_nonneg (hwt i hi) (hwt j hj)) (sq_nonneg _)
  have hexp : ∑ i ∈ s, ∑ j ∈ s, wt i * wt j * (f i * g j - f j * g i) ^ 2 =
      2 * ((∑ i ∈ s, wt i * f i ^ 2) * (∑ j ∈ s, wt j * g j ^ 2) -
        (∑ i ∈ s, wt i * f i * g i) ^ 2) := by
    have h1 : ∀ i ∈ s, ∑ j ∈ s, wt i * wt j * (f i * g j - f j * g i) ^ 2 =
        (wt i * f i ^ 2) * (∑ j ∈ s, wt j * g j ^ 2) -
        2 * (wt i * f i * g i) * (∑ j ∈ s, wt j * f j * g j) +
        (wt i * g i ^ 2) * (∑ j ∈ s, wt j * f j ^ 2) := by
      intro i _
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_mul]
    have h2 : ∑ i ∈ s, 2 * (wt i * f i * g i) = 2 * ∑ i ∈ s, wt i * f i * g i :=
      (Finset.mul_sum _ _ _).symm
    rw [h2]; ring
  linarith

private lemma quad_from_moments (S A B U1 V1 U2 V2 UV : ℚ)
    (hS_pos : 0 < S) (hA_pos : 0 < A) (hU2_nn : 0 ≤ U2) (_hV2_nn : 0 ≤ V2)
    (hU1V1 : B ≤ U1 + V1)
    (hU2_le : S * U2 ≤ A ^ 2)
    (h4V2 : 4 * V2 ≤ U2 + UV)
    (hcs_UV : UV ^ 2 ≤ U2 * V2)
    (hcs_U1 : U1 ^ 2 ≤ S * U2)
    (hcs_V1 : V1 ^ 2 ≤ S * V2)
    (hratio_q : 8 * A < 9 * B) :
    4 * A ^ 2 + 4 * B ^ 2 ≤ 9 * A * B := by
  have hU1_le_A : U1 ≤ A := by
    have hsq : U1 ^ 2 ≤ A ^ 2 := le_trans hcs_U1 hU2_le
    nlinarith only [hsq, hA_pos]
  let r : ℚ := B - A
  have hgoal_eq : 4 * A ^ 2 + 4 * B ^ 2 - 9 * A * B = 4 * r ^ 2 - A * r - A ^ 2 := by
    dsimp only [r]; ring
  by_cases hr_le : r ≤ (5 : ℚ) / 9 * A
  · have hr_lb : -(1 : ℚ) / 9 * A < r := by dsimp only [r]; linarith only [hratio_q]
    have hneg : 4 * r ^ 2 - A * r - A ^ 2 ≤ 0 := by
      nlinarith only [hr_le, hr_lb, hA_pos]
    linarith only [hgoal_eq, hneg]
  · push Not at hr_le
    have hr_pos : 0 < r := by linarith only [hr_le, hA_pos]
    have hV1_ge : r ≤ V1 := by dsimp only [r]; linarith only [hU1V1, hU1_le_A]
    have hSV2_ge : r ^ 2 ≤ S * V2 := le_trans (by nlinarith only [hr_pos, hV1_ge]) hcs_V1
    let x : ℚ := S * U2
    let y : ℚ := S * V2
    have hx_nn : 0 ≤ x := mul_nonneg hS_pos.le hU2_nn
    have hy_gt : (25 : ℚ) / 81 * A ^ 2 < y := by
      have h1 : (25 : ℚ) / 81 * A ^ 2 < r ^ 2 := by nlinarith only [hr_le, hA_pos]
      linarith only [h1, hSV2_ge]
    have h4y_gt_x : x < 4 * y := by
      nlinarith only [hU2_le, hy_gt, hA_pos]
    have h4V2_gt : U2 < 4 * V2 := by
      nlinarith only [h4y_gt_x, hS_pos]
    have hquad_UV : (4 * V2 - U2) ^ 2 ≤ U2 * V2 := by
      have h1 : 0 ≤ 4 * V2 - U2 := by linarith only [h4V2_gt]
      have h2 : 4 * V2 - U2 ≤ UV := by linarith only [h4V2]
      have h3 : (4 * V2 - U2) ^ 2 ≤ UV ^ 2 := by nlinarith only [h1, h2]
      linarith only [h3, hcs_UV]
    have hquad_xy : 16 * y ^ 2 - 9 * x * y + x ^ 2 ≤ 0 := by
      have h1 : 16 * V2 ^ 2 - 9 * U2 * V2 + U2 ^ 2 ≤ 0 := by linarith only [hquad_UV]
      have h2 : 16 * y ^ 2 - 9 * x * y + x ^ 2 = S ^ 2 * (16 * V2 ^ 2 - 9 * U2 * V2 + U2 ^ 2) := by
        dsimp only [x, y]; ring
      rw [h2]
      exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg S) h1
    have hmono_x : 16 * y ^ 2 - 9 * A ^ 2 * y + A ^ 4 ≤ 16 * y ^ 2 - 9 * x * y + x ^ 2 := by
      have hdiff : (16 * y ^ 2 - 9 * x * y + x ^ 2) - (16 * y ^ 2 - 9 * A ^ 2 * y + A ^ 4) =
          (A ^ 2 - x) * (9 * y - A ^ 2 - x) := by ring
      have h9y : A ^ 2 + x ≤ 9 * y := by nlinarith only [hU2_le, hy_gt, hA_pos]
      have hprod : 0 ≤ (A ^ 2 - x) * (9 * y - A ^ 2 - x) :=
        mul_nonneg (by linarith only [hU2_le]) (by linarith only [h9y])
      linarith only [hdiff, hprod]
    have hmono_y : 16 * r ^ 4 - 9 * A ^ 2 * r ^ 2 + A ^ 4 ≤ 16 * y ^ 2 - 9 * A ^ 2 * y + A ^ 4 := by
      have hdiff : (16 * y ^ 2 - 9 * A ^ 2 * y + A ^ 4) - (16 * r ^ 4 - 9 * A ^ 2 * r ^ 2 + A ^ 4) =
          (y - r ^ 2) * (16 * y + 16 * r ^ 2 - 9 * A ^ 2) := by ring
      have hr2_gt : (25 : ℚ) / 81 * A ^ 2 < r ^ 2 := by nlinarith only [hr_le, hA_pos]
      have h16 : 9 * A ^ 2 ≤ 16 * y + 16 * r ^ 2 := by nlinarith only [hy_gt, hr2_gt, hA_pos]
      have hprod : 0 ≤ (y - r ^ 2) * (16 * y + 16 * r ^ 2 - 9 * A ^ 2) :=
        mul_nonneg (by linarith only [hSV2_ge]) (by linarith only [h16])
      linarith only [hdiff, hprod]
    have hquartic : 16 * r ^ 4 - 9 * A ^ 2 * r ^ 2 + A ^ 4 ≤ 0 := by
      linarith only [hquad_xy, hmono_x, hmono_y]
    have hfac : (4 * r ^ 2 - A * r - A ^ 2) * (4 * r ^ 2 + A * r - A ^ 2) =
        16 * r ^ 4 - 9 * A ^ 2 * r ^ 2 + A ^ 4 := by ring
    have hpos_fac : 0 < 4 * r ^ 2 + A * r - A ^ 2 := by nlinarith only [hr_le, hA_pos]
    have hneg_fac : 4 * r ^ 2 - A * r - A ^ 2 ≤ 0 := by
      by_contra hpos
      push Not at hpos
      have : 0 < (4 * r ^ 2 - A * r - A ^ 2) * (4 * r ^ 2 + A * r - A ^ 2) :=
        mul_pos hpos hpos_fac
      linarith only [this, hfac, hquartic]
    linarith only [hgoal_eq, hneg_fac]

private lemma quad_mono_int (A0 B0 U V : ℕ)
    (hV_pos : 0 < V) (hB0_pos : 0 < B0)
    (hVA_lt_UB : V * A0 < U * B0)
    (hUV1 : 8 * U < 9 * V)
    (hUV2 : 9 * U * V < 4 * U ^ 2 + 4 * V ^ 2) :
    9 * A0 * B0 < 4 * A0 ^ 2 + 4 * B0 ^ 2 := by
  have hVA : (V : ℤ) * A0 < (U : ℤ) * B0 := by exact_mod_cast hVA_lt_UB
  have h89 : 8 * (U : ℤ) < 9 * (V : ℤ) := by exact_mod_cast hUV1
  have hB0Z : (0 : ℤ) < B0 := by exact_mod_cast hB0_pos
  have hVZ : (0 : ℤ) < V := by exact_mod_cast hV_pos
  have hUV2Z : 9 * (U : ℤ) * V < 4 * (U : ℤ) ^ 2 + 4 * (V : ℤ) ^ 2 := by exact_mod_cast hUV2
  have h9V : 4 * ((V : ℤ) * A0) + 4 * ((U : ℤ) * B0) < 9 * (V : ℤ) * B0 := by
    have h8UB : 8 * (U : ℤ) * B0 < 9 * (V : ℤ) * B0 := by nlinarith only [h89, hB0Z]
    linarith only [hVA, h8UB]
  have hfac : ((4 * (A0 : ℤ) ^ 2 + 4 * (B0 : ℤ) ^ 2 - 9 * (A0 : ℤ) * B0) * (V : ℤ) ^ 2) -
      ((4 * (U : ℤ) ^ 2 + 4 * (V : ℤ) ^ 2 - 9 * (U : ℤ) * V) * (B0 : ℤ) ^ 2) =
      ((U : ℤ) * B0 - (V : ℤ) * A0) * (9 * (V : ℤ) * B0 - 4 * ((V : ℤ) * A0) - 4 * ((U : ℤ) * B0)) := by
    ring
  have hprod_pos : 0 < ((U : ℤ) * B0 - (V : ℤ) * A0) *
      (9 * (V : ℤ) * B0 - 4 * ((V : ℤ) * A0) - 4 * ((U : ℤ) * B0)) :=
    mul_pos (by linarith only [hVA]) (by linarith only [h9V])
  have hbase_pos : 0 < (4 * (U : ℤ) ^ 2 + 4 * (V : ℤ) ^ 2 - 9 * (U : ℤ) * V) * (B0 : ℤ) ^ 2 :=
    mul_pos (by linarith only [hUV2Z]) (sq_pos_of_pos hB0Z)
  have hmul_pos : 0 < (4 * (A0 : ℤ) ^ 2 + 4 * (B0 : ℤ) ^ 2 - 9 * (A0 : ℤ) * B0) * (V : ℤ) ^ 2 := by
    linarith only [hfac, hprod_pos, hbase_pos]
  have hstrict : 0 < 4 * (A0 : ℤ) ^ 2 + 4 * (B0 : ℤ) ^ 2 - 9 * (A0 : ℤ) * B0 := by
    by_contra hle
    push Not at hle
    have := mul_nonpos_of_nonpos_of_nonneg hle (sq_nonneg (V : ℤ))
    linarith only [this, hmul_pos]
  have hZ : 9 * (A0 : ℤ) * B0 < 4 * (A0 : ℤ) ^ 2 + 4 * (B0 : ℤ) ^ 2 := by linarith only [hstrict]
  exact_mod_cast hZ

private lemma asymp_UV (p q m : ℕ) (hq : 0 < q) (hp : p < q)
    (hpq : 9 * p * q + q ^ 2 < 18 * p ^ 2) (hm : 120 * q ^ 3 + 1 ≤ m) :
    let U := 3 * (q - p) * (p * (m + 1) + q)
    let V := 2 * p * q * m
    8 * U < 9 * V ∧ 9 * U * V < 4 * U ^ 2 + 4 * V ^ 2 := by
  intro U V
  have hp_pos : 0 < p := by
    by_contra h0
    have : p = 0 := by omega
    rw [this] at hpq
    nlinarith only [hpq, hq]
  have h2p_gt_q : q < 2 * p := by nlinarith only [hpq]
  set a := 3 * (q - p)
  set b := 2 * q
  have hU : U = a * p * m + a * (p + q) := by dsimp only [U, a]; ring
  have hV : V = b * p * m := by dsimp only [V, b]; ring
  rw [hU, hV]
  constructor
  · have hba : 8 * a ≤ 9 * b := by dsimp only [a, b]; omega
    have hlead : 6 * q ≤ 9 * b - 8 * a := by dsimp only [a, b]; omega
    have ha_le : a ≤ 3 * q := by dsimp only [a]; omega
    have hpq_le : p + q ≤ 2 * q := by omega
    have hL : 8 * a * (p + q) ≤ 48 * q ^ 2 := by
      have h1 : a * (p + q) ≤ (3 * q) * (2 * q) := Nat.mul_le_mul ha_le hpq_le
      nlinarith only [h1]
    have hR : 6 * q * 1 * (120 * q ^ 3 + 1) ≤ (9 * b - 8 * a) * p * m :=
      Nat.mul_le_mul (Nat.mul_le_mul hlead hp_pos) hm
    have hq2_le : q ^ 2 ≤ q ^ 4 := by
      have hq1 : 1 ≤ q := hq
      have h1 : q ^ 2 * 1 ≤ q ^ 2 * q ^ 2 := Nat.mul_le_mul_left (q ^ 2) (by nlinarith only [hq1])
      linarith only [h1]
    have h1 : 8 * a * (p + q) < (9 * b - 8 * a) * p * m := by
      have h2 : 48 * q ^ 2 < 6 * q * 1 * (120 * q ^ 3 + 1) := by
        have hq4 : 6 * q * 1 * (120 * q ^ 3 + 1) = 720 * q ^ 4 + 6 * q := by ring
        nlinarith only [hq4, hq2_le, hq]
      omega
    have h1Z : 8 * (a : ℤ) * ((p : ℤ) + q) < (9 * (b : ℤ) - 8 * (a : ℤ)) * p * m := by
      zify [hba] at h1; exact h1
    have hgoalZ : 8 * ((a : ℤ) * p * m + a * (p + q)) < 9 * ((b : ℤ) * p * m) := by
      linarith only [h1Z]
    exact_mod_cast hgoalZ
  · have hpZ : (1 : ℤ) ≤ p := by exact_mod_cast hp_pos
    have hqZ : (1 : ℤ) ≤ q := by exact_mod_cast hq
    have hmZ : 120 * (q : ℤ) ^ 3 + 1 ≤ (m : ℤ) := by exact_mod_cast hm
    have hpqZ : 9 * (p : ℤ) * q + (q : ℤ) ^ 2 < 18 * (p : ℤ) ^ 2 := by exact_mod_cast hpq
    have haZ : (a : ℤ) = 3 * ((q : ℤ) - p) := by dsimp only [a]; zify [hp.le]
    have hbZ : (b : ℤ) = 2 * (q : ℤ) := by dsimp only [b]; push_cast; ring
    have hq3_pos : (0 : ℤ) < (q : ℤ) ^ 3 := pow_pos (by linarith only [hqZ]) 3
    have ha_nn : (0 : ℤ) ≤ a := Nat.cast_nonneg _
    have ha_le : (a : ℤ) ≤ 3 * q := by linarith only [haZ, hpZ]
    have h9b_eq : 9 * (b : ℤ) - 8 * (a : ℤ) = 24 * (p : ℤ) - 6 * (q : ℤ) := by
      linarith only [haZ, hbZ]
    have h9b_nn : 0 ≤ 9 * (b : ℤ) - 8 * (a : ℤ) := by
      have : (q : ℤ) < 2 * (p : ℤ) := by exact_mod_cast h2p_gt_q
      linarith only [h9b_eq, this]
    have h9b_le : 9 * (b : ℤ) - 8 * (a : ℤ) ≤ 18 * (q : ℤ) := by
      have : (p : ℤ) < (q : ℤ) := by exact_mod_cast hp
      linarith only [h9b_eq, this]
    have hpq_le : (p : ℤ) + q ≤ 2 * q := by
      have : (p : ℤ) < (q : ℤ) := by exact_mod_cast hp
      linarith only [this]
    have hL : (9 * (b : ℤ) - 8 * (a : ℤ)) * (a : ℤ) * ((p : ℤ) + q) ≤ 108 * (q : ℤ) ^ 3 := by
      have h1 : (9 * (b : ℤ) - 8 * (a : ℤ)) * (a : ℤ) ≤ (18 * (q : ℤ)) * (3 * (q : ℤ)) :=
        mul_le_mul h9b_le ha_le ha_nn (by linarith only [hqZ])
      have h2 : ((9 * (b : ℤ) - 8 * (a : ℤ)) * (a : ℤ)) * ((p : ℤ) + q) ≤
          ((18 * (q : ℤ)) * (3 * (q : ℤ))) * (2 * (q : ℤ)) :=
        mul_le_mul h1 hpq_le (by linarith only [hpZ, hqZ]) (by nlinarith only [hqZ])
      nlinarith only [h2]
    set D : ℤ := 18 * (p : ℤ) ^ 2 - 9 * (p : ℤ) * (q : ℤ) - (q : ℤ) ^ 2
    have hD1 : 1 ≤ D := by dsimp only [D]; linarith only [hpqZ]
    have hlead : 4 * (a : ℤ) ^ 2 + 4 * (b : ℤ) ^ 2 - 9 * (a : ℤ) * (b : ℤ) = 2 * D := by
      dsimp only [D]; rw [haZ, hbZ]; ring
    have hR : 2 * (120 * (q : ℤ) ^ 3 + 1) ≤ 2 * D * (p : ℤ) * (m : ℤ) := by
      have h1 : 1 * 1 ≤ D * (p : ℤ) := mul_le_mul hD1 hpZ (by norm_num) (by linarith only [hD1])
      have h2 : 1 * (120 * (q : ℤ) ^ 3 + 1) ≤ (D * (p : ℤ)) * (m : ℤ) :=
        mul_le_mul h1 hmZ (by linarith only [hq3_pos]) (by linarith only [h1])
      nlinarith only [h2]
    have hbound : (9 * (b : ℤ) - 8 * (a : ℤ)) * (a : ℤ) * ((p : ℤ) + q) < 2 * D * (p : ℤ) * (m : ℤ) := by
      linarith only [hL, hR, hq3_pos]
    have hexp : 4 * ((a : ℤ) * p * m + a * (p + q)) ^ 2 + 4 * ((b : ℤ) * p * m) ^ 2 -
        9 * ((a : ℤ) * p * m + a * (p + q)) * ((b : ℤ) * p * m) =
        (p : ℤ) * (m : ℤ) * (2 * D * (p : ℤ) * (m : ℤ) -
          (9 * (b : ℤ) - 8 * (a : ℤ)) * (a : ℤ) * ((p : ℤ) + q)) +
        4 * (a : ℤ) ^ 2 * ((p : ℤ) + q) ^ 2 := by
      linear_combination (p : ℤ) ^ 2 * (m : ℤ) ^ 2 * hlead
    have hpm_pos : (0 : ℤ) < (p : ℤ) * (m : ℤ) :=
      mul_pos (by linarith only [hpZ]) (by linarith only [hmZ, hq3_pos])
    have hterm1 : 0 < (p : ℤ) * (m : ℤ) * (2 * D * (p : ℤ) * (m : ℤ) -
        (9 * (b : ℤ) - 8 * (a : ℤ)) * (a : ℤ) * ((p : ℤ) + q)) :=
      mul_pos hpm_pos (by linarith only [hbound])
    have hterm2 : 0 ≤ 4 * (a : ℤ) ^ 2 * ((p : ℤ) + q) ^ 2 := by positivity
    have hgoalZ : 9 * ((a : ℤ) * p * m + a * (p + q)) * ((b : ℤ) * p * m) <
        4 * ((a : ℤ) * p * m + a * (p + q)) ^ 2 + 4 * ((b : ℤ) * p * m) ^ 2 := by
      linarith only [hexp, hterm1, hterm2]
    exact_mod_cast hgoalZ

private lemma sum_dbar_eq (N : ℕ) (F : Finset (Finset (Fin N)))
    (hF3 : ∀ e ∈ F, e.card = 3) :
    let Pairs : Finset (Finset (Fin N)) := (Finset.univ : Finset (Fin N)).powersetCard 2
    let dbar : Finset (Fin N) → ℕ := fun p =>
      ((Finset.univ : Finset (Fin N)).filter (fun k => k ∉ p ∧ insert k p ∉ F)).card
    ∑ p ∈ Pairs, dbar p = 3 * (N.choose 3 - F.card) := by
  intro Pairs dbar
  let All : Finset (Finset (Fin N)) := (Finset.univ : Finset (Fin N)).powersetCard 3
  let NonE := All \ F
  have hFsub : F ⊆ All := fun e he => Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hF3 e he⟩
  have hAll : All.card = N.choose 3 := by
    dsimp only [All]; rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  have hNonE : NonE.card = N.choose 3 - F.card := by
    dsimp only [NonE]; rw [Finset.card_sdiff_of_subset hFsub, hAll]
  let Big := Pairs.sigma (fun p => (Finset.univ : Finset (Fin N)).filter (fun k => k ∉ p ∧ insert k p ∉ F))
  have hLHS : ∑ p ∈ Pairs, dbar p = Big.card := (Finset.card_sigma _ _).symm
  rw [hLHS, ← hNonE]
  have hmaps : ∀ x ∈ Big, insert x.2 x.1 ∈ NonE := by
    intro x hx
    rcases Finset.mem_sigma.mp hx with ⟨hp, hk⟩
    have hpc : x.1.card = 2 := (Finset.mem_powersetCard.mp hp).2
    rcases (Finset.mem_filter.mp hk).2 with ⟨hkp, hnotF⟩
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,
      by rw [Finset.card_insert_of_notMem hkp, hpc]⟩, hnotF⟩
  have hfib : ∀ e ∈ NonE, (Big.filter (fun x => insert x.2 x.1 = e)).card = 3 := by
    intro e he
    rcases Finset.mem_sdiff.mp he with ⟨heAll, heNotF⟩
    have hec : e.card = 3 := (Finset.mem_powersetCard.mp heAll).2
    have hbij : (Big.filter (fun x => insert x.2 x.1 = e)).card = e.card := by
      refine Finset.card_bij (fun x _ => x.2) ?_ ?_ ?_
      · intro x hx
        rcases Finset.mem_filter.mp hx with ⟨_, heq⟩
        rw [← heq]; exact Finset.mem_insert_self _ _
      · intro x1 hx1 x2 hx2 hk_eq
        rcases Finset.mem_filter.mp hx1 with ⟨hx1B, he1⟩
        rcases Finset.mem_filter.mp hx2 with ⟨hx2B, he2⟩
        rcases Finset.mem_sigma.mp hx1B with ⟨_, hk1⟩
        rcases Finset.mem_sigma.mp hx2B with ⟨_, hk2⟩
        have hkp1 : x1.2 ∉ x1.1 := (Finset.mem_filter.mp hk1).2.1
        have hkp2 : x2.2 ∉ x2.1 := (Finset.mem_filter.mp hk2).2.1
        have hp_eq : x1.1 = x2.1 := by
          have h1 : (insert x1.2 x1.1).erase x1.2 = x1.1 := Finset.erase_insert hkp1
          have h2 : (insert x2.2 x2.1).erase x2.2 = x2.1 := Finset.erase_insert hkp2
          rw [← h1, ← h2, he1, he2, hk_eq]
        cases x1; cases x2; dsimp only at hp_eq hk_eq; subst hp_eq; subst hk_eq; rfl
      · intro k hk
        let p := e.erase k
        have hkp : k ∉ p := Finset.notMem_erase k e
        have hins : insert k p = e := Finset.insert_erase hk
        have hpc : p.card = 2 := by rw [Finset.card_erase_of_mem hk, hec]
        refine ⟨⟨p, k⟩, ?_, rfl⟩
        rw [Finset.mem_filter]
        exact ⟨Finset.mem_sigma.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hpc⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hkp, hins.symm ▸ heNotF⟩⟩, hins⟩
    rw [hbij, hec]
  rw [Finset.card_eq_sum_card_fiberwise hmaps, Finset.sum_congr rfl hfib, Finset.sum_const,
    smul_eq_mul, mul_comm]

private lemma choose2_eq_nat (N : ℕ) : 2 * N.choose 2 = N * (N - 1) := by
  induction N with
  | zero => rfl
  | succ k ih =>
    rw [Nat.choose_succ_succ, Nat.choose_one_right, Nat.add_sub_cancel]
    have : 2 * (k + k.choose 2) = 2 * k + 2 * k.choose 2 := by ring
    rw [this, ih]
    cases k with
    | zero => rfl
    | succ m => simp only [Nat.add_sub_cancel]; ring

private lemma choose3_eq_nat (N : ℕ) : 6 * N.choose 3 = N * (N - 1) * (N - 2) := by
  induction N with
  | zero => rfl
  | succ k ih =>
    rw [Nat.choose_succ_succ]
    have h2 := choose2_eq_nat k
    have : 6 * (k.choose 2 + k.choose 3) = 3 * (2 * k.choose 2) + 6 * k.choose 3 := by ring
    rw [this, h2, ih]
    cases k with
    | zero => rfl
    | succ m =>
      cases m with
      | zero => rfl
      | succ r =>
        have h1 : r + 1 + 1 + 1 - 1 = r + 2 := by omega
        have h2' : r + 1 + 1 + 1 - 2 = r + 1 := by omega
        have h3 : r + 1 + 1 - 1 = r + 1 := by omega
        have h4 : r + 1 + 1 - 2 = r := by omega
        rw [h1, h2', h3, h4]
        ring

private lemma part1 (N : ℕ) (F : Finset (Finset (Fin N)))
    (hN4 : 4 ≤ N)
    (hF3 : ∀ e ∈ F, e.card = 3)
    (hK4 : ∀ S : Finset (Fin N), S.card = 4 → ¬ S.powersetCard 3 ⊆ F) :
    let ebar : ℕ := N.choose 3 - F.card
    let A0 : ℕ := 3 * ebar * (6 * F.card + N * (N - 1))
    let B0 : ℕ := 2 * N * (N - 1) * (N - 3) * F.card
    2 * F.card < N.choose 3 ∨ 9 * B0 ≤ 8 * A0 ∨ 4 * A0 ^ 2 + 4 * B0 ^ 2 ≤ 9 * A0 * B0 := by
  dsimp only
  by_cases hlow : 2 * F.card < N.choose 3
  · exact Or.inl hlow
  right
  by_cases hratio : 9 * (2 * N * (N - 1) * (N - 3) * F.card) ≤
      8 * (3 * (N.choose 3 - F.card) * (6 * F.card + N * (N - 1)))
  · exact Or.inl hratio
  right
  push Not at hlow hratio
  let Pairs : Finset (Finset (Fin N)) := (Finset.univ : Finset (Fin N)).powersetCard 2
  let d : Finset (Fin N) → ℕ := fun p =>
    ((Finset.univ : Finset (Fin N)).filter (fun k => k ∉ p ∧ insert k p ∈ F)).card
  let dbar : Finset (Fin N) → ℕ := fun p =>
    ((Finset.univ : Finset (Fin N)).filter (fun k => k ∉ p ∧ insert k p ∉ F)).card
  let W : Finset (Fin N) → ℕ := fun p =>
    (((Finset.univ : Finset (Fin N)) ×ˢ (Finset.univ : Finset (Fin N))).filter (fun ak =>
      ak.1 ∉ p ∧ ak.2 ∉ p ∧ ak.1 ≠ ak.2 ∧ insert ak.2 p ∉ F ∧
      (∀ e ∈ (insert ak.1 (insert ak.2 p)).powersetCard 3, e ≠ insert ak.2 p → e ∈ F))).card
  let w : Finset (Fin N) → ℚ := fun p => (W p : ℚ) / (dbar p : ℚ)
  let ebar : ℕ := N.choose 3 - F.card
  let A0 : ℕ := 3 * ebar * (6 * F.card + N * (N - 1))
  let B0 : ℕ := 2 * N * (N - 1) * (N - 3) * F.card
  change 4 * A0 ^ 2 + 4 * B0 ^ 2 ≤ 9 * A0 * B0
  -- First rule out ebar = 0
  have hebar_pos : 0 < ebar := by
    by_contra h0
    have he0 : ebar = 0 := by omega
    have hFsub : F ⊆ (Finset.univ : Finset (Fin N)).powersetCard 3 := fun e he =>
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hF3 e he⟩
    have hAll : ((Finset.univ : Finset (Fin N)).powersetCard 3).card = N.choose 3 := by
      rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    have hFle : F.card ≤ N.choose 3 := hAll ▸ Finset.card_le_card hFsub
    have hFeq : F = (Finset.univ : Finset (Fin N)).powersetCard 3 :=
      Finset.eq_of_subset_of_card_le hFsub (by dsimp only [ebar] at he0; omega)
    let S : Finset (Fin N) := ({⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩} : Finset (Fin N))
    have hSc : S.card = 4 := by
      dsimp only [S]
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_singleton] <;> simp [Fin.ext_iff]
    apply hK4 S hSc
    intro e he
    rw [hFeq, Finset.mem_powersetCard]
    exact ⟨Finset.subset_univ _, (Finset.mem_powersetCard.mp he).2⟩
  -- Invoke the three structural theorems
  have hwt := ChungLuBoundWeight.chung_lu_weight_identity N F hF3 hK4
  have h5 := Conjectures.TuranHypergraphs.ChungLuFiveVertexInequality N F hF3 hK4
  have hgir := Conjectures.TuranHypergraphs.GiraudCubicMomentBound N F hN4 hF3 hlow
  dsimp only at hwt h5 hgir
  rcases hwt with ⟨hdbar0, _, hsum_dw⟩
  have hdb_w : ∀ p ∈ Pairs, (dbar p : ℚ) * w p = (W p : ℚ) := by
    intro p hp
    dsimp only [w]
    by_cases h0 : dbar p = 0
    · have hw0 : W p = 0 := hdbar0 p hp h0
      rw [h0, hw0]; simp
    · have hne : (dbar p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr h0
      field_simp [hne]
  have hsum_dbar : (∑ p ∈ Pairs, (dbar p : ℚ)) = (3 * ebar : ℚ) := by
    have hnat := sum_dbar_eq N F hF3
    exact_mod_cast hnat
  have hN1_pos : (0 : ℚ) < (N : ℚ) * ((N - 1 : ℕ) : ℚ) := by
    have h1 : 0 < N * (N - 1) := by
      have : 1 ≤ N - 1 := by omega
      positivity
    exact_mod_cast h1
  let NN : ℚ := (N : ℚ) * ((N - 1 : ℕ) : ℚ)
  let S : ℚ := (3 * ebar : ℚ)
  let A : ℚ := (A0 : ℚ) / NN
  let B : ℚ := (B0 : ℚ) / NN
  have hS_pos : 0 < S := by dsimp only [S]; positivity
  have hA_pos : 0 < A := by
    dsimp only [A, A0]
    apply div_pos _ hN1_pos
    have : 0 < 3 * ebar * (6 * F.card + N * (N - 1)) := by
      have h1 : 0 < N * (N - 1) := by
        have : 1 ≤ N - 1 := by omega
        positivity
      positivity
    exact_mod_cast this
  have hB_eq : B = ((2 * (N - 3) * F.card : ℕ) : ℚ) := by
    have hB0q : (B0 : ℚ) = ((2 * (N - 3) * F.card : ℕ) : ℚ) * NN := by
      dsimp only [B0, NN]; push_cast; ring
    dsimp only [B]
    rw [hB0q, mul_div_cancel_right₀ _ hN1_pos.ne']
  -- Define u_p = d_p + 1/2, v_p = w_p - 1/2
  let u : Finset (Fin N) → ℚ := fun p => (d p : ℚ) + (1 : ℚ) / 2
  let v : Finset (Fin N) → ℚ := fun p => w p - (1 : ℚ) / 2
  let U1 : ℚ := ∑ p ∈ Pairs, (dbar p : ℚ) * u p
  let V1 : ℚ := ∑ p ∈ Pairs, (dbar p : ℚ) * v p
  let U2 : ℚ := ∑ p ∈ Pairs, (dbar p : ℚ) * u p ^ 2
  let V2 : ℚ := ∑ p ∈ Pairs, (dbar p : ℚ) * v p ^ 2
  let UV : ℚ := ∑ p ∈ Pairs, (dbar p : ℚ) * u p * v p
  have hU1V1 : B ≤ U1 + V1 := by
    have hsum_eq : U1 + V1 = ∑ p ∈ Pairs, ((d p * dbar p + W p : ℕ) : ℚ) := by
      dsimp only [U1, V1]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p hp => ?_
      dsimp only [u, v]
      have hdw := hdb_w p hp
      push_cast
      linarith only [hdw]
    rw [hsum_eq, ← Nat.cast_sum, hsum_dw, hB_eq]
    have : 2 * (N - 3) * F.card ≤ 2 * (N - 3) * F.card +
        (((Finset.univ : Finset (Fin N)).powersetCard 4).filter (fun S => (S.powersetCard 3 ∩ F).card = 1)).card :=
      Nat.le_add_right _ _
    exact_mod_cast this
  -- Bound S * U2 ≤ A^2 from Giraud
  have hU2_le : S * U2 ≤ A ^ 2 := by
    have hch2 : (N.choose 2 : ℚ) = NN / 2 := by
      have h2 := choose2_eq_nat N
      have h2q : (2 : ℚ) * (N.choose 2 : ℚ) = NN := by dsimp only [NN]; exact_mod_cast h2
      linarith only [h2q]
    have hstep : (3 : ℚ) * (F.card : ℚ) / (N.choose 2 : ℚ) + (1 : ℚ) / 2 ≤ A / S := by
      rw [hch2]
      have hne1 : NN ≠ 0 := hN1_pos.ne'
      have hne2 : S ≠ 0 := hS_pos.ne'
      have hA_simp : A / S = (6 * (F.card : ℚ) + NN) / NN := by
        dsimp only [A, A0, S, NN] at hne1 hne2 ⊢
        push_cast
        field_simp [hne1, hne2]
      have hlhs : (3 : ℚ) * (F.card : ℚ) / (NN / 2) + (1 : ℚ) / 2 =
          (6 * (F.card : ℚ) + (1 : ℚ) / 2 * NN) / NN := by
        field_simp [hne1]; ring
      rw [hA_simp, hlhs]
      apply div_le_div_of_nonneg_right _ hN1_pos.le
      linarith only [hN1_pos]
    have hU2_eq : U2 = ∑ p ∈ Pairs, ((d p : ℚ) + (1 : ℚ) / 2) ^ 2 * (dbar p : ℚ) := by
      dsimp only [U2, u]; refine Finset.sum_congr rfl fun p _ => by ring
    have hgir' : U2 ≤ S * (A / S) ^ 2 := by
      rw [hU2_eq]
      refine le_trans hgir ?_
      have hnn : 0 ≤ (3 : ℚ) * (F.card : ℚ) / (N.choose 2 : ℚ) + (1 : ℚ) / 2 := by positivity
      have hsq : ((3 : ℚ) * (F.card : ℚ) / (N.choose 2 : ℚ) + (1 : ℚ) / 2) ^ 2 ≤ (A / S) ^ 2 := by
        nlinarith only [hnn, hstep]
      exact mul_le_mul_of_nonneg_left hsq hS_pos.le
    have hmul := mul_le_mul_of_nonneg_left hgir' hS_pos.le
    have hsimp : S * (S * (A / S) ^ 2) = A ^ 2 := by field_simp [hS_pos.ne']
    linarith only [hmul, hsimp]
  -- Key inequality: 4 * V2 ≤ U2 + UV from ChungLuFiveVertexInequality
  have h4V2 : 4 * V2 ≤ U2 + UV := by
    have hpoint : ∀ p ∈ Pairs,
        (dbar p : ℚ) * (4 * v p ^ 2 - u p * v p - u p ^ 2) =
        (dbar p : ℚ) * w p * (4 * w p - 3) - (d p : ℚ) * (dbar p : ℚ) * ((d p : ℚ) + w p - 1) -
        (3 : ℚ) / 2 * ((dbar p : ℚ) * u p + (dbar p : ℚ) * v p) + (dbar p : ℚ) := by
      intro p _; dsimp only [u, v]; ring
    have hsum_id : 4 * V2 - UV - U2 =
        (∑ p ∈ Pairs, (dbar p : ℚ) * w p * (4 * w p - 3)) -
        (∑ p ∈ Pairs, (d p : ℚ) * (dbar p : ℚ) * ((d p : ℚ) + w p - 1)) -
        (3 : ℚ) / 2 * (U1 + V1) + S := by
      have hL : 4 * V2 - UV - U2 = ∑ p ∈ Pairs, (dbar p : ℚ) * (4 * v p ^ 2 - u p * v p - u p ^ 2) := by
        dsimp only [V2, UV, U2]
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun p _ => by ring
      rw [hL, Finset.sum_congr rfl hpoint, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_add_distrib, hsum_dbar]
    have hSB : S ≤ (3 : ℚ) / 2 * B := by
      rw [hB_eq]
      have hebar_le : ebar ≤ F.card := by dsimp only [ebar]; omega
      have hN3 : 1 ≤ N - 3 := by omega
      have hnat : 3 * ebar ≤ 3 * ((N - 3) * F.card) := by
        calc 3 * ebar ≤ 3 * F.card := Nat.mul_le_mul_left 3 hebar_le
          _ = 3 * (1 * F.card) := by ring
          _ ≤ 3 * ((N - 3) * F.card) := Nat.mul_le_mul_left 3 (Nat.mul_le_mul_right _ hN3)
      have hq : S ≤ 3 * (((N - 3) * F.card : ℕ) : ℚ) := by dsimp only [S]; exact_mod_cast hnat
      push_cast at hq ⊢
      linarith only [hq]
    linarith only [hsum_id, h5, hU1V1, hSB]
  -- Cauchy-Schwarz bounds
  have hwt_nn : ∀ p ∈ Pairs, (0 : ℚ) ≤ (dbar p : ℚ) := fun p _ => Nat.cast_nonneg _
  have hcs_UV : UV ^ 2 ≤ U2 * V2 := weighted_cs Pairs (fun p => (dbar p : ℚ)) u v hwt_nn
  have hcs_U1 : U1 ^ 2 ≤ S * U2 := by
    have h := weighted_cs Pairs (fun p => (dbar p : ℚ)) (fun _ => 1) u hwt_nn
    have h1 : (∑ p ∈ Pairs, (dbar p : ℚ) * 1 * u p) = U1 := by
      dsimp only [U1]; refine Finset.sum_congr rfl fun p _ => by ring
    have h2 : (∑ p ∈ Pairs, (dbar p : ℚ) * (1 : ℚ) ^ 2) = S := by
      dsimp only [S]; rw [← hsum_dbar]; refine Finset.sum_congr rfl fun p _ => by ring
    rw [h1, h2] at h; exact h
  have hcs_V1 : V1 ^ 2 ≤ S * V2 := by
    have h := weighted_cs Pairs (fun p => (dbar p : ℚ)) (fun _ => 1) v hwt_nn
    have h1 : (∑ p ∈ Pairs, (dbar p : ℚ) * 1 * v p) = V1 := by
      dsimp only [V1]; refine Finset.sum_congr rfl fun p _ => by ring
    have h2 : (∑ p ∈ Pairs, (dbar p : ℚ) * (1 : ℚ) ^ 2) = S := by
      dsimp only [S]; rw [← hsum_dbar]; refine Finset.sum_congr rfl fun p _ => by ring
    rw [h1, h2] at h; exact h
  have hratio_q : 8 * A < 9 * B := by
    have h1 : (8 * A0 : ℚ) < (9 * B0 : ℚ) := by exact_mod_cast hratio
    have h2 := div_lt_div_of_pos_right h1 hN1_pos
    dsimp only [A, B]
    rw [mul_div_assoc, mul_div_assoc] at h2
    exact h2
  have hU2_nn : 0 ≤ U2 := Finset.sum_nonneg fun p _ => mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
  have hV2_nn : 0 ≤ V2 := Finset.sum_nonneg fun p _ => mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
  have hAB_q : 4 * A ^ 2 + 4 * B ^ 2 ≤ 9 * A * B :=
    quad_from_moments S A B U1 V1 U2 V2 UV hS_pos hA_pos hU2_nn hV2_nn
      hU1V1 hU2_le h4V2 hcs_UV hcs_U1 hcs_V1 hratio_q
  -- Clear denominator NN^2 to get integer inequality
  have hAB_nat_q : (4 * A0 ^ 2 + 4 * B0 ^ 2 : ℚ) ≤ (9 * A0 * B0 : ℚ) := by
    have hmul := mul_le_mul_of_nonneg_right hAB_q (sq_nonneg NN)
    have hne : NN ≠ 0 := hN1_pos.ne'
    have hL : (4 * A ^ 2 + 4 * B ^ 2) * NN ^ 2 = 4 * (A0 : ℚ) ^ 2 + 4 * (B0 : ℚ) ^ 2 := by
      dsimp only [A, B]; field_simp [hne]
    have hR : (9 * A * B) * NN ^ 2 = 9 * (A0 : ℚ) * (B0 : ℚ) := by
      dsimp only [A, B]; field_simp [hne]
    rw [hL, hR] at hmul; exact hmul
  exact_mod_cast hAB_nat_q

private lemma ratio_bound_of_part1 (p q N : ℕ) (F : Finset (Finset (Fin N)))
    (hN4 : 4 ≤ N) (hq : 0 < q) (hpq : 9 * p * q + q ^ 2 < 18 * p ^ 2)
    (hF3 : ∀ e ∈ F, e.card = 3)
    (hK4 : ∀ S : Finset (Fin N), S.card = 4 → ¬ S.powersetCard 3 ⊆ F)
    (hUV : let U := 3 * (q - p) * (p * (N - 2) + q)
           let V := 2 * p * q * (N - 3)
           8 * U < 9 * V ∧ 9 * U * V < 4 * U ^ 2 + 4 * V ^ 2) :
    q * F.card ≤ p * N.choose 3 := by
  by_cases hp_ge : q ≤ p
  · have hFsub : F ⊆ (Finset.univ : Finset (Fin N)).powersetCard 3 := fun e he =>
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hF3 e he⟩
    have hFle : F.card ≤ N.choose 3 := by
      have hAll : ((Finset.univ : Finset (Fin N)).powersetCard 3).card = N.choose 3 := by
        rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
      exact hAll ▸ Finset.card_le_card hFsub
    exact Nat.mul_le_mul hp_ge hFle
  by_contra hgt
  push Not at hgt hp_ge
  have hp_pos : 0 < p := by
    by_contra h0
    have : p = 0 := by omega
    rw [this] at hpq
    nlinarith only [hpq, hq]
  have h2p_gt_q : q < 2 * p := by nlinarith only [hpq]
  have hF_pos : 0 < F.card := by
    by_contra h0
    have : F.card = 0 := by omega
    rw [this, mul_zero] at hgt
    omega
  have hlow : ¬ (2 * F.card < N.choose 3) := by
    intro hlt
    have h1 : 2 * q * F.card < q * N.choose 3 := by nlinarith only [hlt, hq]
    have h2 : 2 * p * N.choose 3 < 2 * q * F.card := by nlinarith only [hgt]
    nlinarith only [h1, h2, h2p_gt_q]
  have hch3 := choose3_eq_nat N
  let ebar := N.choose 3 - F.card
  let A0 := 3 * ebar * (6 * F.card + N * (N - 1))
  let B0 := 2 * N * (N - 1) * (N - 3) * F.card
  let U := 3 * (q - p) * (p * (N - 2) + q)
  let V := 2 * p * q * (N - 3)
  have hVA_lt_UB : V * A0 < U * B0 := by
    have hFsub : F ⊆ (Finset.univ : Finset (Fin N)).powersetCard 3 := fun e he =>
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hF3 e he⟩
    have hFle : F.card ≤ N.choose 3 := by
      have hAll : ((Finset.univ : Finset (Fin N)).powersetCard 3).card = N.choose 3 := by
        rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
      exact hAll ▸ Finset.card_le_card hFsub
    have hqebar : q * ebar < (q - p) * N.choose 3 := by
      dsimp only [ebar]
      zify [hFle, hp_ge.le] at hgt ⊢
      linarith only [hgt]
    have h6qebar : 6 * q * ebar < (q - p) * (N * (N - 1) * (N - 2)) := by
      rw [← hch3]; nlinarith only [hqebar]
    have h6F : p * (N - 2) * (6 * F.card + N * (N - 1)) < 6 * (p * (N - 2) + q) * F.card := by
      have : p * (N - 2) * (N * (N - 1)) = 6 * (p * N.choose 3) := by
        calc p * (N - 2) * (N * (N - 1)) = p * (N * (N - 1) * (N - 2)) := by ring
          _ = p * (6 * N.choose 3) := by rw [← hch3]
          _ = 6 * (p * N.choose 3) := by ring
      nlinarith only [this, hgt]
    have hN2_pos : 0 < N - 2 := by omega
    have hN3_pos : 0 < N - 3 := by omega
    have hprod : (N - 2) * (V * A0) < (N - 2) * (U * B0) := by
      have hL : (N - 2) * (V * A0) = (N - 3) * (6 * q * ebar) * (p * (N - 2) * (6 * F.card + N * (N - 1))) := by
        dsimp only [V, A0]; ring
      have hR : (N - 2) * (U * B0) = (N - 3) * ((q - p) * (N * (N - 1) * (N - 2))) * (6 * (p * (N - 2) + q) * F.card) := by
        dsimp only [U, B0]; ring
      rw [hL, hR]
      rcases Nat.eq_zero_or_pos ebar with he0 | hepos
      · rw [he0]; simp only [mul_zero, zero_mul]
        have hqp : 0 < q - p := by omega
        have hN1 : 0 < N - 1 := by omega
        positivity
      · have hpos1 : 0 < (N - 3) * (6 * q * ebar) := by positivity
        have h1 := Nat.mul_lt_mul_of_pos_left h6F hpos1
        have h2 := Nat.mul_le_mul_right (6 * (p * (N - 2) + q) * F.card)
          (Nat.mul_le_mul_left (N - 3) h6qebar.le)
        exact lt_of_lt_of_le h1 h2
    exact Nat.lt_of_mul_lt_mul_left hprod
  have hB0_pos : 0 < B0 := by
    dsimp only [B0]
    have : 0 < N - 1 := by omega
    have : 0 < N - 3 := by omega
    positivity
  have hV_pos : 0 < V := by
    dsimp only [V]
    have : 0 < N - 3 := by omega
    positivity
  rcases hUV with ⟨hUV1, hUV2⟩
  have hA0_ne_disj : ¬ (9 * B0 ≤ 8 * A0) := by
    intro hle
    have h1 : 9 * V * B0 ≤ 8 * V * A0 := by nlinarith only [hle, hV_pos]
    have h2 : 8 * V * A0 < 8 * U * B0 := by nlinarith only [hVA_lt_UB]
    have h3 : 8 * U * B0 < 9 * V * B0 := Nat.mul_lt_mul_of_pos_right hUV1 hB0_pos
    omega
  have hquad_viol : 9 * A0 * B0 < 4 * A0 ^ 2 + 4 * B0 ^ 2 :=
    quad_mono_int A0 B0 U V hV_pos hB0_pos hVA_lt_UB hUV1 hUV2
  rcases part1 N F hN4 hF3 hK4 with h1 | h2 | h3
  · exact hlow h1
  · exact hA0_ne_disj h2
  · change 4 * A0 ^ 2 + 4 * B0 ^ 2 ≤ 9 * A0 * B0 at h3
    omega

end ChungLuBoundAux

theorem Conjectures.TuranHypergraphs.ChungLuFiniteAndDensityBound : (by
  classical
  exact
    (∀ (N : ℕ) (F : Finset (Finset (Fin N))),
      4 ≤ N →
      (∀ e ∈ F, e.card = 3) →
      (∀ S : Finset (Fin N), S.card = 4 → ¬ S.powersetCard 3 ⊆ F) →
      let ebar : ℕ := N.choose 3 - F.card
      let A0 : ℕ := 3 * ebar * (6 * F.card + N * (N - 1))
      let B0 : ℕ := 2 * N * (N - 1) * (N - 3) * F.card
      2 * F.card < N.choose 3 ∨ 9 * B0 ≤ 8 * A0 ∨ 4 * A0 ^ 2 + 4 * B0 ^ 2 ≤ 9 * A0 * B0) ∧
    (∀ (N : ℕ) (F : Finset (Finset (Fin N))),
      34 ≤ N →
      (∀ e ∈ F, e.card = 3) →
      (∀ S : Finset (Fin N), S.card = 4 → ¬ S.powersetCard 3 ⊆ F) →
      8 * F.card ≤ 5 * N.choose 3) ∧
    (∀ (N : ℕ) (F : Finset (Finset (Fin N))),
      170 ≤ N →
      (∀ e ∈ F, e.card = 3) →
      (∀ S : Finset (Fin N), S.card = 4 → ¬ S.powersetCard 3 ⊆ F) →
      5 * F.card ≤ 3 * N.choose 3) ∧
    (∀ (p q : ℕ), 0 < q → 9 * p * q + q ^ 2 < 18 * p ^ 2 →
      ∃ N0 : ℕ, ∀ (N : ℕ), N0 ≤ N →
        ∀ F : Finset (Finset (Fin N)),
          (∀ e ∈ F, e.card = 3) →
          (∀ S : Finset (Fin N), S.card = 4 → ¬ S.powersetCard 3 ⊆ F) →
          q * F.card ≤ p * N.choose 3)) := by
  refine ⟨ChungLuBoundAux.part1, ?_, ?_, ?_⟩
  · intro N F hN34 hF3 hK4
    by_cases h34 : N = 34
    · subst h34
      have hch : (34 : ℕ).choose 3 = 5984 := by decide
      rw [hch]
      by_contra hgt; push Not at hgt
      have hFge : 3741 ≤ F.card := by omega
      have hFsub : F ⊆ (Finset.univ : Finset (Fin 34)).powersetCard 3 := fun e he =>
        Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hF3 e he⟩
      have hFle : F.card ≤ 5984 := by
        have hAll : ((Finset.univ : Finset (Fin 34)).powersetCard 3).card = 5984 := by
          rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]; decide
        exact hAll ▸ Finset.card_le_card hFsub
      have hp1 := ChungLuBoundAux.part1 34 F (by omega) hF3 hK4
      dsimp only at hp1
      rw [hch] at hp1
      rcases hp1 with h1 | h2 | h3
      · omega
      · zify [hFle] at h2
        have hFgeZ : (3741 : ℤ) ≤ F.card := by exact_mod_cast hFge
        have hFleZ : (F.card : ℤ) ≤ 5984 := by exact_mod_cast hFle
        nlinarith only [h2, hFgeZ, hFleZ]
      · zify [hFle] at h3
        set x : ℤ := (F.card : ℤ) - 3741
        have hx0 : 0 ≤ x := by dsimp only [x]; omega
        have hxU : x ≤ 2243 := by dsimp only [x]; omega
        have hF_eq : (F.card : ℤ) = 3741 + x := by dsimp only [x]; ring
        rw [hF_eq] at h3
        let A0 : ℤ := 3 * (2243 - x) * (6 * (3741 + x) + 1122)
        let B0 : ℤ := 69564 * (3741 + x)
        have h3' : 4 * A0 ^ 2 + 4 * B0 ^ 2 ≤ 9 * A0 * B0 := by
          dsimp only [A0, B0]; convert h3 using 1 <;> ring
        have hVA : 3741 * A0 ≤ 158589072 * (3741 + x) := by
          dsimp only [A0]; nlinarith only [hx0]
        have hdiff : (4 * A0 ^ 2 + 4 * B0 ^ 2 - 9 * A0 * B0) * 3741 ^ 2 ≥
            (4 * 158589072 ^ 2 + 4 * 260238924 ^ 2 - 9 * 158589072 * 260238924) * (3741 + x) ^ 2 := by
          have h3a : (4 * A0 ^ 2 + 4 * B0 ^ 2 - 9 * A0 * B0) * 3741 ^ 2 -
              (4 * 158589072 ^ 2 + 4 * 260238924 ^ 2 - 9 * 158589072 * 260238924) * (3741 + x) ^ 2 =
              (158589072 * (3741 + x) - 3741 * A0) *
                (9 * 260238924 * (3741 + x) - 4 * 3741 * A0 - 4 * 158589072 * (3741 + x)) := by
            dsimp only [B0]; ring
          have hfac1 : 0 ≤ 158589072 * (3741 + x) - 3741 * A0 := by linarith only [hVA]
          have hfac2 : 0 ≤ 9 * 260238924 * (3741 + x) - 4 * 3741 * A0 - 4 * 158589072 * (3741 + x) := by
            linarith only [hVA, hx0]
          have hprod : 0 ≤ (158589072 * (3741 + x) - 3741 * A0) *
              (9 * 260238924 * (3741 + x) - 4 * 3741 * A0 - 4 * 158589072 * (3741 + x)) :=
            mul_nonneg hfac1 hfac2
          linarith only [h3a, hprod]
        nlinarith only [h3', hdiff, hx0]
    · have hN35 : 35 ≤ N := by omega
      refine ChungLuBoundAux.ratio_bound_of_part1 5 8 N F (by omega) (by omega) (by norm_num) hF3 hK4 ?_
      dsimp only
      have hN2 : (N - 2 : ℕ) = N - 3 + 1 := by omega
      rw [hN2]
      set m := N - 3
      have hm : 32 ≤ m := by omega
      constructor <;> nlinarith only [hm]
  · intro N F hN170 hF3 hK4
    refine ChungLuBoundAux.ratio_bound_of_part1 3 5 N F (by omega) (by omega) (by norm_num) hF3 hK4 ?_
    dsimp only
    have hN2 : (N - 2 : ℕ) = N - 3 + 1 := by omega
    rw [hN2]
    set m := N - 3
    have hm : 167 ≤ m := by omega
    constructor <;> nlinarith only [hm]
  · intro p q hq hpq
    by_cases hp_ge : q ≤ p
    · refine ⟨4, fun N _ F hF3 _ => ?_⟩
      have hFsub : F ⊆ (Finset.univ : Finset (Fin N)).powersetCard 3 := fun e he =>
        Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hF3 e he⟩
      have hFle : F.card ≤ N.choose 3 := by
        have hAll : ((Finset.univ : Finset (Fin N)).powersetCard 3).card = N.choose 3 := by
          rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
        exact hAll ▸ Finset.card_le_card hFsub
      exact Nat.mul_le_mul hp_ge hFle
    push Not at hp_ge
    refine ⟨4 + 120 * q ^ 3, fun N hN F hF3 hK4 => ?_⟩
    refine ChungLuBoundAux.ratio_bound_of_part1 p q N F (by omega) hq hpq hF3 hK4 ?_
    dsimp only
    have hN2 : N - 2 = (N - 3) + 1 := by omega
    rw [hN2]
    exact ChungLuBoundAux.asymp_UV p q (N - 3) hq hp_ge hpq (by omega)
