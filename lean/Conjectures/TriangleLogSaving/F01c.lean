import Conjectures.TriangleLogSaving.F01c.PrimeGap186Data.CapData24
import Conjectures.TriangleLogSaving.F01c.PrimeGap186Data.CapData25
import Conjectures.TriangleLogSaving.F01c.PrimeGap186Data.CapData26
import Conjectures.TriangleLogSaving.F01b
import Mathlib

namespace FareySum

noncomputable section

def c (a : ℕ) : ℝ := ∑' n : ℕ, TriangleF.h a (n+1) / ((n+1:ℕ):ℝ)

def weights (a : ℕ) : ℝ := c (a+1) / ((a+1:ℕ):ℝ)^3

def major (a : ℕ) : ℝ := 1 / ((a+1:ℕ):ℝ)^2

def rows (β : ℝ) (a : ℕ) : ℝ :=
  ∑' q : ℕ, if ((a+1:ℕ):ℝ) ≤ β * ((q+1:ℕ):ℝ) then
    TriangleF.g (a+1) (q+1) / ((q+1:ℕ):ℝ)^4 else 0

theorem major_sum : Summable major :=
  (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2))

theorem weight_pos (a : ℕ) : 0 < weights a :=
  div_pos (TriangleF.constant_pos (a+1) (by omega)).2 (by positivity)

theorem weights_sum : Summable weights := by
  obtain ⟨B,hB,hall⟩ := TriangleF.global_estimate TriangleF.local_bound 1 (by norm_num)
  apply Summable.of_nonneg_of_le (fun a => (weight_pos a).le) _ (major_sum.mul_left B)
  intro a
  obtain ⟨hs,hsum⟩ := hall (a+1) (by omega)
  have hc : c (a+1) ≤ B * ((a+1:ℕ):ℝ) := by
    refine le_trans ?_ (le_trans hsum (mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr (Nat.card_divisors_le_self _)) hB.le))
    apply Summable.tsum_le_tsum _ (TriangleF.constant_pos (a+1) (by omega)).1 hs
    intro n
    simp only [TriangleF.w, ArithmeticFunction.coe_mk, Real.rpow_one]
    exact div_le_div_of_nonneg_right (le_abs_self _) (by positivity)
  unfold weights major
  exact (div_le_div_of_nonneg_right hc (by positivity :
    0 ≤ ((a+1:ℕ):ℝ)^3)).trans_eq (by field_simp)

theorem row_scale {a β p C : ℝ} (ha : 1 ≤ a) (hb : 0 < β) (hp : 3 ≤ p)
    (hc : 0 ≤ C) : C * a * (a / β) ^ (-p) ≤
      C * β ^ p * (1 / a ^ 2) := by
  have ha' : 0 < a := by linarith
  have hpow : a^3 ≤ a^p := by
    simpa using Real.rpow_le_rpow_of_exponent_le ha
      (show ((3:ℕ):ℝ) ≤ p by simpa)
  rw [Real.rpow_neg (by positivity), Real.div_rpow ha'.le hb.le, inv_div]
  refine (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left
    (Real.rpow_nonneg hb.le p) (pow_pos ha' _) hpow) (by positivity : 0 ≤ C * a)).trans_eq ?_
  field_simp

theorem row_estimate (ε : ℝ) (he : 0 < ε) (he' : ε < 1/2) :
    ∃ C : ℝ, 0 < C ∧ ∀ β : ℝ, 0 < β → β ≤ 1/2 → ∀ a : ℕ,
      |rows β a - weights a * (β^3/3)| ≤ C * β^(7/2-ε) * major a := by
  obtain ⟨C,hC,hall⟩ := Conjectures.TriangleLogSaving.F01b (1/2+ε)
    (by linarith) (by linarith)
  refine ⟨C,hC,?_⟩
  intro β hb hb' a
  let n := a + 1
  have hn : 1 ≤ (n:ℝ) := Nat.one_le_cast.mpr (Nat.succ_pos a)
  have hn' : 0 < (n:ℝ) := by linarith
  have hQ : 1 ≤ (n:ℝ) / β := (le_div_iff₀ hb).mpr (by linarith)
  have hraw := (hall n (n/β) (by omega) hQ).2.2.2
  have htail :
      |(∑' q : ℕ, if (n:ℝ)/β ≤ ((q+1:ℕ):ℝ) then
          TriangleF.g n (q+1) / ((q+1:ℕ):ℝ)^4 else 0) - c n / (3*(n/β)^3)| ≤
      C * (n.divisors.card:ℝ) * ((n:ℝ)/β) ^ (1/2+ε-4) := by
    have eqpow : Real.rpow (n/β) (1/2+ε-4) = (n/β)^(1/2+ε-4) := rfl
    simpa only [eqpow, c, TriangleF.h_apply, TriangleF.g, ArithmeticFunction.coe_mk] using hraw
  have hterm : c n / (3*(n/β)^3) = weights a * (β^3/3) := by
    change _ = c n / (n:ℝ)^3 * _
    field_simp
  have hrows : (∑' q : ℕ, if (n:ℝ)/β ≤ ((q+1:ℕ):ℝ) then
      TriangleF.g n (q+1) / ((q+1:ℕ):ℝ)^4 else 0) = rows β a := by
    unfold rows
    apply tsum_congr
    intro q
    simp only [n, div_le_iff₀ hb, mul_comm _ β]
  rw [hterm, hrows, show 1/2+ε-4 = -(7/2-ε) by ring] at htail
  refine htail.trans (le_trans ?_ (row_scale hn hb (by linarith : 3 ≤ 7/2-ε) hC.le))
  have ht : (n.divisors.card:ℝ) ≤ n := Nat.cast_le.mpr (Nat.card_divisors_le_self n)
  gcongr


theorem farey (ε : ℝ) (he : 0 < ε) (he' : ε < 1/2) :
    Summable weights ∧ 0 < (∑' a : ℕ, weights a) ∧
      ∃ C : ℝ, 0 < C ∧ ∀ β : ℝ, 0 < β → β ≤ 1/2 →
        |(∑' a : ℕ, rows β a) - ((∑' a : ℕ, weights a) / 3) * β^3| ≤
        C * Real.rpow β (7 / 2 - ε) := by
  obtain ⟨C,hC,hall⟩ := row_estimate ε he he'
  have hpos : 0 < ∑' a : ℕ, major a := major_sum.tsum_pos
    (fun a => by unfold major; positivity) 0 (by norm_num [major])
  refine ⟨weights_sum, weights_sum.tsum_pos (fun a => (weight_pos a).le) 0 (weight_pos 0),
    C * (∑' a : ℕ, major a), by positivity, ?_⟩
  intro β hb hb'
  let p : ℝ := 7/2-ε
  let err := fun a => rows β a - weights a * (β^3 / 3)
  have bound (a : ℕ) : ‖err a‖ ≤ C * β^p * major a := by
    rw [Real.norm_eq_abs]
    exact hall β hb hb' a
  have hs := major_sum.mul_left (C * β^p)
  have heS : Summable err := .of_norm_bounded hs bound
  have hw := weights_sum.mul_right (β^3/3)
  have hr : Summable (rows β) := by
    simpa only [err, sub_add_cancel] using heS.add hw
  have e : (∑' a, err a) = (∑' a : ℕ, rows β a) - ((∑' a, weights a) / 3) * β ^ 3 := by
    unfold err
    rw [hr.tsum_sub hw, tsum_mul_right]
    ring
  rw [← e, ← Real.norm_eq_abs]
  refine (norm_tsum_le_tsum_norm heS.norm).trans ((heS.norm.tsum_le_tsum bound hs).trans_eq ?_)
  rw [tsum_mul_left]
  change C * β^p * _ = _ * β^p
  ring

end
end FareySum

theorem Conjectures.TriangleLogSaving.F01c : (∀ ε : ℝ, 0 < ε → ε < 1 / 2 →
  let ga : ℕ → ℕ → ℝ := fun a q =>
    if q = 0 then 0
    else (if Squarefree q then 1 else 0) *
      ((q : ℝ) / (Nat.totient q : ℝ)) ^ 4 *
      (if Nat.Coprime q a then 1 else 0)
  let ha : ℕ → ℕ → ℝ := fun a n =>
    ∑ d ∈ Nat.divisors n, ga a d * (ArithmeticFunction.moebius (n / d) : ℝ)
  let ca : ℕ → ℝ := fun a =>
    ∑' d : ℕ, ha a (d + 1) / ((d + 1 : ℕ) : ℝ)
  let Kprime : ℝ :=
    ∑' a : ℕ, ca (a + 1) / ((a + 1 : ℕ) : ℝ) ^ 3
  let nu : ℝ → ℝ := fun β =>
    ∑' a : ℕ, ∑' q : ℕ,
      if ((a + 1 : ℕ) : ℝ) ≤ β * ((q + 1 : ℕ) : ℝ) then
        ga (a + 1) (q + 1) / ((q + 1 : ℕ) : ℝ) ^ 4
      else 0
  Summable (fun a : ℕ => ca (a + 1) / ((a + 1 : ℕ) : ℝ) ^ 3) ∧
  0 < Kprime ∧
  ∃ C : ℝ, 0 < C ∧ ∀ β : ℝ, 0 < β → β ≤ 1 / 2 →
    |nu β - (Kprime / 3) * β ^ 3| ≤ C * Real.rpow β (7 / 2 - ε)) := by
  intro ε he he' ga ha ca Kprime nu
  have hc : ca = FareySum.c := by
    funext a
    unfold ca FareySum.c
    apply tsum_congr
    intro n
    rw [TriangleF.h_apply]
    rfl
  have hK : Kprime = ∑' a, FareySum.weights a := by
    unfold Kprime
    rw [hc]
    rfl
  have hu : nu = (fun β => ∑' a, FareySum.rows β a) := rfl
  rw [hc, hK, hu]
  exact FareySum.farey ε he he'
