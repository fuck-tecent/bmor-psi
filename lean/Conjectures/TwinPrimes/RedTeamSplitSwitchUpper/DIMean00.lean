import Mathlib
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack14
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack62
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack63
import Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DIAux00

/-
Adapted for version 4.36 from github.com/Galuisss/erdos-287-lean,
revision 5c8d4de04cfcc78f4fe458a526186930c3f3a6ef.
Copyright the Erdos287 contributors. Apache-2.0, see LICENSE.
Selected declarations, adjusted proofs and imports.
-/

-- Adapted from Erdos287.ClassicalDI.IntervalMean.Constants
section
namespace Erdos287.ClassicalDI.IntervalMean

noncomputable section

set_option maxHeartbeats 2600000 in
def d : ℝ := 1 / 10 ^ 15

set_option maxHeartbeats 2600000 in
def epsilon : ℝ := d / 10

set_option maxHeartbeats 2600000 in
def v : ℝ := 1 / 10 ^ 18

set_option maxHeartbeats 2600000 in
def initialConstant : ℝ :=
  Real.exp (10 ^ 9) * (10 ^ 8 / v) ^ (20 : ℕ) *
    (2 / v) ^ ((2 : ℝ) ^ (1 / v + 1))

set_option maxHeartbeats 2600000 in
def exchangeConstant : ℝ := Real.exp (10 ^ 9)

set_option maxHeartbeats 2600000 in
def recursionExponent : ℕ := 10 ^ 50

set_option maxHeartbeats 2600000 in
def recursionThreshold : ℝ := (2 : ℝ) ^ (recursionExponent : ℝ)

set_option maxHeartbeats 2600000 in
def averageExponent : ℕ := Classical.choose (show ∃ n : ℕ, n = 10 ^ 22 from ⟨_, rfl⟩)

set_option maxHeartbeats 2600000 in
lemma averageExponent_value : averageExponent = 10 ^ 22 :=
  Classical.choose_spec (show ∃ n : ℕ, n = 10 ^ 22 from ⟨_, rfl⟩)

set_option maxHeartbeats 2600000 in
def averageConstant : ℝ := (2 : ℝ) ^ ((2 : ℝ) ^ averageExponent)

set_option maxHeartbeats 2600000 in
def initialExponent : ℕ := Classical.choose (show ∃ n : ℕ, n = 10 ^ 20 from ⟨_, rfl⟩)

set_option maxHeartbeats 2600000 in
lemma initialExponent_value : initialExponent = 10 ^ 20 :=
  Classical.choose_spec (show ∃ n : ℕ, n = 10 ^ 20 from ⟨_, rfl⟩)

set_option maxHeartbeats 2600000 in
def initialConstantMajorant : ℝ := (2 : ℝ) ^ ((2 : ℝ) ^ initialExponent)

set_option maxHeartbeats 2600000 in
def exchangeDyadicFactor : ℝ := (2 : ℝ) ^ (17 : ℕ)

set_option maxHeartbeats 2600000 in
theorem d_pos : 0 < d := by norm_num [d]

set_option maxHeartbeats 2600000 in
theorem epsilon_pos : 0 < epsilon := div_pos d_pos (by norm_num)

set_option maxHeartbeats 2600000 in
theorem v_pos : 0 < v := by norm_num [v]

set_option maxHeartbeats 2600000 in
theorem initialConstant_pos : 0 < initialConstant := by
  have hv := v_pos
  unfold initialConstant
  positivity

set_option maxHeartbeats 2600000 in
theorem exchangeConstant_pos : 0 < exchangeConstant := Real.exp_pos _

set_option maxHeartbeats 2600000 in
theorem recursionThreshold_pos : 0 < recursionThreshold := Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) (recursionExponent : ℝ)

set_option maxHeartbeats 2600000 in
theorem averageConstant_pos : 0 < averageConstant := Real.rpow_pos_of_pos (by norm_num) _

end

end Erdos287.ClassicalDI.IntervalMean
end

-- Adapted from Erdos287.ClassicalDI.IntervalMean.Abel
section
namespace Erdos287.ClassicalDI.IntervalMean

noncomputable section

open Finset

set_option maxHeartbeats 2600000 in
theorem norm_sum_range_smul_le_variation {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℂ H] (a : ℕ → ℂ) (v : ℕ → H) (n : ℕ) {B : ℝ} (hB : 0 ≤ B)
    (hpartial : ∀ k ≤ n, ‖∑ i ∈ range k, v i‖ ≤ B)
    (ha : ∀ i, ‖a i‖ = 1) :
    ‖∑ i ∈ range n, a i • v i‖ ≤
      (1 + ∑ i ∈ range (n - 1), ‖a (i + 1) - a i‖) * B := by
  rw [sum_range_by_parts]
  calc
    _ ≤ ‖a (n - 1) • ∑ i ∈ range n, v i‖ +
        ‖∑ i ∈ range (n - 1), (a (i + 1) - a i) • ∑ j ∈ range (i + 1), v j‖ :=
      norm_sub_le _ _
    _ ≤ B + ∑ i ∈ range (n - 1), ‖a (i + 1) - a i‖ * B := by
      apply add_le_add
      · simpa only [norm_smul, ha, one_mul] using hpartial n le_rfl
      · apply (norm_sum_le _ _).trans
        apply sum_le_sum
        intro i hi
        rw [norm_smul]
        exact mul_le_mul_of_nonneg_left (hpartial (i + 1) (by have := mem_range.mp hi; omega))
          (norm_nonneg _)
    _ = _ := by rw [← sum_mul]; ring

set_option maxHeartbeats 2600000 in
def unitPhase (x : ℝ) : ℂ := Complex.exp (Complex.I * (x : ℂ))

set_option maxHeartbeats 2600000 in
theorem unitPhase_norm (x : ℝ) : ‖unitPhase x‖ = 1 := by
  simp [unitPhase, Complex.norm_exp, Complex.mul_re]

set_option maxHeartbeats 2600000 in
theorem norm_unitPhase_sub_le (x y : ℝ) : ‖unitPhase x - unitPhase y‖ ≤ |x - y| := by
  have he : unitPhase x - unitPhase y = unitPhase y * (unitPhase (x - y) - 1) := by
    rw [mul_sub, mul_one]
    unfold unitPhase
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [he, norm_mul, unitPhase_norm, one_mul]
  simpa only [unitPhase, Real.norm_eq_abs] using (Real.norm_exp_I_mul_ofReal_sub_one_le (x := x - y))

set_option maxHeartbeats 2600000 in
def logPhase (t x : ℝ) : ℂ := unitPhase (t * Real.log x)

set_option maxHeartbeats 2600000 in
theorem logPhase_norm (t x : ℝ) : ‖logPhase t x‖ = 1 := unitPhase_norm _

set_option maxHeartbeats 2600000 in
theorem norm_logPhase_sub_le (t : ℝ) {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    ‖logPhase t y - logPhase t x‖ ≤ |t| * (Real.log y - Real.log x) := by
  have hlog := Real.log_le_log hx hxy
  have h := norm_unitPhase_sub_le (t * Real.log y) (t * Real.log x)
  simpa only [logPhase, ← mul_sub, abs_mul, abs_of_nonneg (sub_nonneg.mpr hlog)] using h

set_option maxHeartbeats 2600000 in
theorem sum_range_step (f : ℕ → ℝ) (n : ℕ) :
    (∑ i ∈ range n, (f (i + 1) - f i)) = f n - f 0 := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, ih]; ring

set_option maxHeartbeats 2600000 in
theorem logPhase_variation_le (t : ℝ) {a : ℝ} (ha : 0 < a) (n : ℕ)
    (hlen : a + ((n - 1 : ℕ) : ℝ) ≤ 2 * a) :
    (∑ i ∈ range (n - 1), ‖logPhase t (a + (i + 1 : ℕ)) - logPhase t (a + i)‖) ≤
      |t| * Real.log 2 := by
  calc
    _ ≤ ∑ i ∈ range (n - 1), |t| * (Real.log (a + (i + 1 : ℕ)) - Real.log (a + i)) := by
      apply sum_le_sum
      intro i hi
      apply norm_logPhase_sub_le t (by positivity)
      push_cast
      linarith
    _ = |t| * (Real.log (a + ((n - 1 : ℕ) : ℝ)) - Real.log a) := by
      rw [← mul_sum, sum_range_step (fun i => Real.log (a + i))]
      simp
    _ ≤ |t| * Real.log 2 := by
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      have hx : 0 < a + ((n - 1 : ℕ) : ℝ) := by positivity
      rw [← Real.log_div hx.ne' ha.ne']
      exact Real.log_le_log (div_pos hx ha) ((div_le_iff₀ ha).mpr hlen)

set_option maxHeartbeats 2600000 in
theorem norm_sum_range_logPhase_smul_le {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℂ H] (v : ℕ → H) (t : ℝ) {a : ℝ} (ha : 0 < a) (n : ℕ)
    (hlen : a + ((n - 1 : ℕ) : ℝ) ≤ 2 * a) {B : ℝ} (hB : 0 ≤ B)
    (hpartial : ∀ k ≤ n, ‖∑ i ∈ range k, v i‖ ≤ B) :
    ‖∑ i ∈ range n, logPhase t (a + i) • v i‖ ≤ (1 + |t| * Real.log 2) * B := by
  have h := norm_sum_range_smul_le_variation (fun i => logPhase t (a + i)) v n hB hpartial
    (fun i => logPhase_norm _ _)
  exact h.trans (mul_le_mul_of_nonneg_right
    (add_le_add le_rfl (logPhase_variation_le t ha n hlen)) hB)

end

end Erdos287.ClassicalDI.IntervalMean
end

-- Adapted from Erdos287.ClassicalDI.IntervalMean.RecursionArithmetic
section
namespace Erdos287.ClassicalDI.IntervalMean

noncomputable section

set_option maxHeartbeats 2600000 in
def recursionWeight (L P : ℝ) : ℝ := L ^ (2 - 2 * d) / P

set_option maxHeartbeats 2600000 in
def exchangedLevel (L : ℝ) (i : Fin 18) : ℝ := (2 : ℝ) ^ i.val * L ^ (1 - 2 * d)

set_option maxHeartbeats 2600000 in
theorem recursionThreshold_ge_two : 2 ≤ recursionThreshold := by
  unfold recursionThreshold
  rw [Real.rpow_natCast]
  have hn : 1 ≤ recursionExponent := by unfold recursionExponent; norm_num
  simpa only [pow_one] using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hn

set_option maxHeartbeats 2600000 in
theorem recursion_level_shrinks {L : ℝ} (hL : recursionThreshold ≤ L) (i : Fin 18) :
    exchangedLevel L i ≤ L / 2 := by
  have hL0 : 0 < L := recursionThreshold_pos.trans_le hL
  have hd : 0 ≤ 2 * d := by have := d_pos; positivity
  have hN : (18 : ℝ) ≤ (recursionExponent : ℝ) * (2 * d) := by
    unfold recursionExponent d
    norm_num
  have hp : (2 : ℝ) ^ (18 : ℕ) ≤ L ^ (2 * d) := by
    calc
      _ = (2 : ℝ) ^ (18 : ℝ) := (Real.rpow_natCast _ _).symm
      _ ≤ (2 : ℝ) ^ ((recursionExponent : ℝ) * (2 * d)) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) hN
      _ = recursionThreshold ^ (2 * d) := by
        unfold recursionThreshold
        exact Real.rpow_mul (by norm_num) _ _
      _ ≤ L ^ (2 * d) := Real.rpow_le_rpow recursionThreshold_pos.le hL hd
  have he : L ^ (2 * d) * L ^ (1 - 2 * d) = L := by
    rw [← Real.rpow_add hL0]
    simp only [show 2 * d + (1 - 2 * d) = (1 : ℝ) by ring, Real.rpow_one]
  have hm := mul_le_mul_of_nonneg_right hp (Real.rpow_nonneg hL0.le (1 - 2 * d))
  rw [he] at hm
  have hi : (2 : ℝ) ^ i.val ≤ (2 : ℝ) ^ (17 : ℕ) :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  have hs := mul_le_mul_of_nonneg_right hi (Real.rpow_nonneg hL0.le (1 - 2 * d))
  unfold exchangedLevel
  norm_num only [show (2 : ℝ) ^ (18 : ℕ) = 2 * (2 : ℝ) ^ (17 : ℕ) by norm_num] at hm
  linarith

set_option maxHeartbeats 2600000 in
theorem ceil_rank_decreases {L L' : ℝ} (hL : 2 ≤ L) (hLp : 0 ≤ L')
    (hshrink : L' ≤ L / 2) : ⌈L'⌉₊ < ⌈L⌉₊ := by
  have hceil := Nat.ceil_lt_add_one hLp
  have hbound : L' + 1 ≤ L := by linarith
  have hh : (⌈L'⌉₊ : ℝ) < (⌈L⌉₊ : ℝ) := hceil.trans_le (hbound.trans (Nat.le_ceil L))
  exact_mod_cast hh

set_option maxHeartbeats 2600000 in
theorem recursion_ratio_identity {L L' P : ℝ} (hL : 0 < L) (hLp : 0 < L') (hP : 0 < P) :
    (recursionWeight L P / recursionWeight L' P) ^ (1 / 2 : ℝ) * L' ^ (1 + 4 * d) =
      L ^ (1 + 4 * d) * (L' / L) ^ (5 * d) := by
  have hq : recursionWeight L P / recursionWeight L' P = (L / L') ^ (2 - 2 * d) := by
    unfold recursionWeight
    rw [Real.div_rpow hL.le hLp.le]
    field_simp
  rw [hq, ← Real.rpow_mul (div_nonneg hL.le hLp.le),
    show (2 - 2 * d) * (1 / 2) = 1 - d by ring,
    Real.div_rpow hL.le hLp.le, Real.div_rpow hLp.le hL.le]
  have heL : L ^ (1 + 4 * d) = L ^ (1 - d) * L ^ (5 * d) := by
    rw [← Real.rpow_add hL]
    congr 1
    ring
  have heLp : L' ^ (1 + 4 * d) = L' ^ (1 - d) * L' ^ (5 * d) := by
    rw [← Real.rpow_add hLp]
    congr 1
    ring
  rw [heL, heLp]
  field_simp

end

end Erdos287.ClassicalDI.IntervalMean
end

-- Adapted from Erdos287.ClassicalDI.IntervalMean.Exchange.Numbers
section
namespace Erdos287.ClassicalDI.IntervalMean

noncomputable section

set_option maxHeartbeats 2600000 in
lemma numerical_geometry_coefficient : (10 : ℝ)^60*Real.exp 301200 ≤ Real.exp 600000 := by
  have hp : (2 : ℝ)^200≤Real.exp 200 := by
    calc
      _ ≤ (Real.exp 1)^200 := pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_two.le 200
      _ = _ := by rw [← Real.exp_nat_mul]; norm_num
  have hn : (10 : ℝ)^60≤(2 : ℝ)^200 := by norm_num
  calc
    _ ≤ Real.exp 200*Real.exp 301200 := mul_le_mul_of_nonneg_right (hn.trans hp) (Real.exp_pos _).le
    _ = Real.exp 301400 := by rw [← Real.exp_add]; norm_num
    _ ≤ _ := Real.exp_le_exp.mpr (by norm_num)

set_option maxHeartbeats 2600000 in
lemma numerical_ordinary_coefficient : (10 : ℝ)^52*Real.exp 301200 ≤ Real.exp 600000 := by
  exact (mul_le_mul_of_nonneg_right (by norm_num : (10 : ℝ)^52≤10^60) (Real.exp_pos _).le).trans
    numerical_geometry_coefficient

set_option maxHeartbeats 2600000 in
lemma numerical_source_coefficient : (10 : ℝ)^15*Real.exp 301200 ≤ Real.exp 600000 := by
  exact (mul_le_mul_of_nonneg_right (by norm_num : (10 : ℝ)^15≤10^60) (Real.exp_pos _).le).trans
    numerical_geometry_coefficient

set_option maxHeartbeats 2600000 in
lemma numerical_exceptional_coefficient : (36*Real.exp 200*(10 : ℝ)^16)*(10 : ℝ)^35 ≤ Real.exp 600000 := by
  calc
    _ = (36*(10 : ℝ)^51)*Real.exp 200 := by ring
    _ ≤ (10 : ℝ)^60*Real.exp 301200 := by
      gcongr
      · norm_num
      · norm_num
    _ ≤ _ := numerical_geometry_coefficient

set_option maxHeartbeats 2600000 in
lemma numerical_once_exchange_coefficient : 64*Real.exp 600000 ≤ exchangeConstant := by
  have h : (64 : ℝ)≤Real.exp 100 := by linarith [Real.add_one_le_exp (100 : ℝ)]
  calc
    _ ≤ Real.exp 100*Real.exp 600000 := mul_le_mul_of_nonneg_right h (Real.exp_pos _).le
    _ = Real.exp 600100 := by rw [← Real.exp_add]; norm_num
    _ ≤ _ := Real.exp_le_exp.mpr (by norm_num [exchangeConstant])

end

end Erdos287.ClassicalDI.IntervalMean
end

-- Adapted from Erdos287.ClassicalDI.IntervalMean.InverseRepresentatives
section
namespace Erdos287.ClassicalDI.IntervalMean

noncomputable section

open Finset

set_option maxHeartbeats 2600000 in
def inversePair {q : ℕ} (u : (ZMod q)ˣ) : ℤ × ℤ :=
  ((u : ZMod q).valMinAbs, ((u⁻¹ : (ZMod q)ˣ) : ZMod q).valMinAbs)

set_option maxHeartbeats 2600000 in
theorem inversePair_injective (q : ℕ) : Function.Injective (@inversePair q) := by
  intro u v huv
  apply Units.ext
  have h := congrArg Prod.fst huv
  exact ZMod.injective_valMinAbs h

set_option maxHeartbeats 2600000 in
theorem inversePair_dvd {q : ℕ} (u : (ZMod q)ˣ) :
    (q : ℤ) ∣ (inversePair u).1 * (inversePair u).2 - 1 := by
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
  simp only [Int.cast_sub, Int.cast_mul, inversePair, ZMod.coe_valMinAbs,
    Units.val_inv_eq_inv_val, Units.mul_inv, Int.cast_one, sub_self]

set_option maxHeartbeats 2600000 in
theorem inversePair_nonzero {q : ℕ} (hq : 1 < q) (u : (ZMod q)ˣ) :
    (inversePair u).1 ≠ 0 ∧ (inversePair u).2 ≠ 0 := by
  letI : Fact (1 < q) := ⟨hq⟩
  constructor
  · exact (ZMod.valMinAbs_eq_zero _).not.mpr (Units.ne_zero u)
  · exact (ZMod.valMinAbs_eq_zero _).not.mpr (Units.ne_zero (u⁻¹))

set_option maxHeartbeats 2600000 in
theorem inversePair_abs_le {q : ℕ} [NeZero q] (u : (ZMod q)ˣ) :
    (inversePair u).1.natAbs ≤ q / 2 ∧ (inversePair u).2.natAbs ≤ q / 2 :=
  ⟨ZMod.natAbs_valMinAbs_le _, ZMod.natAbs_valMinAbs_le _⟩

set_option maxHeartbeats 2600000 in
theorem inversePair_product_one {q : ℕ} (u : (ZMod q)ˣ)
    (h : (inversePair u).1 * (inversePair u).2 = 1) :
    inversePair u = (1, 1) ∨ inversePair u = (-1, -1) := by
  rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp h with h | h
  · exact Or.inl (Prod.ext h.1 h.2)
  · exact Or.inr (Prod.ext h.1 h.2)

set_option maxHeartbeats 2600000 in
theorem modulus_mem_inverse_divisors {q : ℕ} (hq : 0 < q) {a b : ℤ}
    (hne : a * b ≠ 1) (hdiv : (q : ℤ) ∣ a * b - 1) :
    q ∈ (a * b - 1).natAbs.divisors := by
  apply Nat.mem_divisors.mpr
  refine ⟨?_, ?_⟩
  · exact Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr hdiv)
  · intro hz
    have hzero : a * b - 1 = 0 := Int.natAbs_eq_zero.mp hz
    exact hne (by linarith)

end

end Erdos287.ClassicalDI.IntervalMean
end

-- Adapted from Erdos287.ClassicalDI.IntervalMean.RecursionGeometry
section
namespace Erdos287.ClassicalDI.IntervalMean

noncomputable section

set_option maxHeartbeats 2600000 in
theorem recursionWeight_pos {L P : ℝ} (hL : 0 < L) (hP : 0 < P) :
    0 < recursionWeight L P :=
  div_pos (Real.rpow_pos_of_pos hL _) hP

set_option maxHeartbeats 2600000 in
theorem recursion_power_decomposition {L : ℝ} (hL : 0 < L) :
    L ^ (2 - 2 * d) = L * L ^ (1 - 2 * d) := by
  calc
    _ = L ^ (1 + (1 - 2 * d)) := by congr 1; ring
    _ = L ^ (1 : ℝ) * L ^ (1 - 2 * d) := Real.rpow_add hL _ _
    _ = _ := by rw [Real.rpow_one]

set_option maxHeartbeats 2600000 in
theorem recursion_center_identity {L P : ℝ} (hL : 0 < L) (hP : 0 < P) :
    P * recursionWeight L P / L = L ^ (1 - 2 * d) := by
  unfold recursionWeight
  rw [recursion_power_decomposition hL]
  field_simp

set_option maxHeartbeats 2600000 in
theorem recursionWeight_ge_one {L P : ℝ} (hL : 1 ≤ L) (hP : 0 < P) (hPL : P ≤ L) :
    1 ≤ recursionWeight L P := by
  apply (le_div_iff₀ hP).mpr
  have hpow : L ^ (1 : ℝ) ≤ L ^ (2 - 2 * d) :=
    Real.rpow_le_rpow_of_exponent_le hL (by norm_num [d])
  rw [Real.rpow_one] at hpow
  simpa only [one_mul] using hPL.trans hpow

set_option maxHeartbeats 2600000 in
theorem recursionWeight_le_square {L P : ℝ} (hL : 1 ≤ L) (hP : 1 ≤ P) :
    recursionWeight L P ≤ L ^ (2 : ℕ) := by
  have hL0 : 0 < L := zero_lt_one.trans_le hL
  have hp : L ^ (2 - 2 * d) ≤ L ^ ((2 : ℕ) : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hL (by norm_num [d])
  rw [Real.rpow_natCast] at hp
  exact (div_le_self (Real.rpow_nonneg hL0.le _) hP).trans hp

set_option maxHeartbeats 2600000 in
theorem recursion_center_le_level {L : ℝ} (hL : 1 ≤ L) : L ^ (1 - 2 * d) ≤ L := by
  simpa only [Real.rpow_one] using
    Real.rpow_le_rpow_of_exponent_le hL (show 1 - 2 * d ≤ 1 by have := d_pos; linarith)

set_option maxHeartbeats 2600000 in
theorem recursionWeight_le_level_of_high {L P : ℝ} (hL : 0 < L) (hP : 0 < P)
    (hhigh : L ^ (1 - 2 * d) ≤ P) : recursionWeight L P ≤ L := by
  apply (div_le_iff₀ hP).mpr
  rw [recursion_power_decomposition hL]
  exact mul_le_mul_of_nonneg_left hhigh hL.le

set_option maxHeartbeats 2600000 in
theorem recursionWeight_mono {L L' P : ℝ} (hLp : 0 < L') (hLL : L' ≤ L) (hP : 0 < P) :
    recursionWeight L' P ≤ recursionWeight L P := by
  unfold recursionWeight
  exact div_le_div_of_nonneg_right
    (Real.rpow_le_rpow hLp.le hLL (by norm_num [d])) hP.le

set_option maxHeartbeats 2600000 in
theorem recursion_logarithmic_bound {L P : ℝ} (hL : 1 ≤ L) (hP : 1 ≤ P) :
    1 + Real.log (2 * recursionWeight L P) ≤ 1 + 3 * Real.log (2 * L) := by
  have hL0 : 0 < L := zero_lt_one.trans_le hL
  have hP0 : 0 < P := zero_lt_one.trans_le hP
  have hY0 := recursionWeight_pos hL0 hP0
  have hy := Real.log_le_log hY0 (recursionWeight_le_square hL hP)
  rw [Real.log_pow] at hy
  norm_num only [Nat.cast_ofNat] at hy
  have hlogL := Real.log_nonneg hL
  have hlog2 := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)
  rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hY0.ne',
    Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hL0.ne']
  linarith

set_option maxHeartbeats 2600000 in
theorem exchangedLevel_ge_frequency {L P : ℝ} (hL : 0 < L) (hP : 1 ≤ P)
    (hlow : P ≤ L ^ (1 - 2 * d)) (i : Fin 18) :
    1 ≤ exchangedLevel L i ∧ P ≤ exchangedLevel L i := by
  have hC0 : 0 ≤ L ^ (1 - 2 * d) := Real.rpow_nonneg hL.le _
  have hp : (1 : ℝ) ≤ 2 ^ i.val := one_le_pow₀ (by norm_num)
  have hc : L ^ (1 - 2 * d) ≤ exchangedLevel L i :=
    le_mul_of_one_le_left hC0 hp
  exact ⟨hP.trans (hlow.trans hc), hlow.trans hc⟩

set_option maxHeartbeats 2600000 in
theorem exchangedLevel_ratio_power {L : ℝ} (hL : 0 < L) (i : Fin 18) :
    (exchangedLevel L i / L) ^ (5 * d) ≤
      exchangeDyadicFactor ^ (5 * d) * L ^ (-(10 * d ^ (2 : ℕ))) := by
  have hr : exchangedLevel L i / L = (2 : ℝ) ^ i.val * L ^ (-(2 * d)) := by
    have he : L ^ (1 - 2 * d) = L * L ^ (-(2 * d)) := by
      calc
        _ = L ^ (1 + (-(2 * d))) := by congr 1
        _ = L ^ (1 : ℝ) * L ^ (-(2 * d)) := Real.rpow_add hL _ _
        _ = _ := by rw [Real.rpow_one]
    unfold exchangedLevel
    rw [he]
    field_simp
  have hi : (2 : ℝ) ^ i.val ≤ exchangeDyadicFactor := by
    unfold exchangeDyadicFactor
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  rw [hr, Real.mul_rpow (by positivity) (Real.rpow_nonneg hL.le _), ← Real.rpow_mul hL.le]
  have he : -(2 * d) * (5 * d) = -(10 * d ^ (2 : ℕ)) := by ring
  rw [he]
  exact mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow (by positivity) hi (by have := d_pos; positivity))
    (Real.rpow_nonneg hL.le _)

end

end Erdos287.ClassicalDI.IntervalMean
end

-- Adapted from Erdos287.ClassicalDI.IntervalMean.RecursionContraction
section
namespace Erdos287.ClassicalDI.IntervalMean

noncomputable section

set_option maxHeartbeats 2600000 in
theorem logarithmic_budget_le_power {L a : ℝ} (hL : 1 ≤ L) (ha : 0 < a) (ha1 : a ≤ 1) :
    1 + 3 * Real.log (2 * L) ≤ (10 / a) * L ^ a := by
  have hL0 : 0 < L := zero_lt_one.trans_le hL
  have hp : 1 ≤ L ^ a := Real.one_le_rpow hL ha.le
  have hlog := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hL0 a)
  rw [Real.log_rpow hL0] at hlog
  have h2 : Real.log (2 : ℝ) ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    norm_num at h
    exact h
  have h2a := mul_le_mul_of_nonneg_left h2 ha.le
  rw [Real.log_mul (by norm_num) hL0.ne']
  rw [show (10 / a) * L ^ a = (10 * L ^ a) / a by ring]
  apply (le_div_iff₀ ha).mpr
  nlinarith

set_option maxHeartbeats 2600000 in
theorem recursion_log_lower {L : ℝ} (hL : recursionThreshold ≤ L) :
    (10 : ℝ) ^ (49 : ℕ) ≤ Real.log L := by
  have h := Real.log_le_log recursionThreshold_pos hL
  have hR : Real.log recursionThreshold = (recursionExponent : ℝ) * Real.log 2 := by
    unfold recursionThreshold
    rw [Real.log_rpow (by norm_num : (0 : ℝ) < 2)]
  rw [hR] at h
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hm := mul_le_mul_of_nonneg_left hlog2 (Nat.cast_nonneg recursionExponent)
  norm_num [recursionExponent] at hm h ⊢
  linarith

set_option maxHeartbeats 2600000 in
theorem recursion_constant_power_payment {L : ℝ} (hL : recursionThreshold ≤ L) :
    20 * exchangeConstant * exchangeDyadicFactor ^ (5 * d) / d ^ (2 : ℕ) ≤
      L ^ (9 * d ^ (2 : ℕ)) := by
  have hL0 : 0 < L := recursionThreshold_pos.trans_le hL
  have hd := d_pos
  have hC := exchangeConstant_pos
  have hA : 0 < exchangeDyadicFactor := by unfold exchangeDyadicFactor; positivity
  have hApow : 0 < exchangeDyadicFactor ^ (5 * d) := Real.rpow_pos_of_pos hA _
  have hlogL := recursion_log_lower hL
  have hlog2 : Real.log (2 : ℝ) ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    norm_num at h
    exact h
  have hlogA : Real.log exchangeDyadicFactor ≤ 17 := by
    unfold exchangeDyadicFactor
    rw [Real.log_pow]
    norm_num only [Nat.cast_ofNat]
    linarith
  have hlogd : -Real.log d ≤ (10 : ℝ) ^ (15 : ℕ) := by
    rw [← Real.log_inv]
    have h := Real.log_le_self (by positivity : 0 ≤ d⁻¹)
    norm_num [d] at h ⊢
    exact h
  have h20 : Real.log (20 : ℝ) ≤ 20 := Real.log_le_self (by norm_num)
  have h5d : 0 ≤ 5 * d := by positivity
  have hAprod := mul_le_mul_of_nonneg_left hlogA h5d
  have hAprod_le : 5 * d * Real.log exchangeDyadicFactor ≤ 17 := by
    have ht : 5 * d ≤ 1 := by norm_num [d]
    nlinarith only [hAprod, ht]
  have hsmall : Real.log (20 * exchangeConstant * exchangeDyadicFactor ^ (5 * d) / d ^ (2 : ℕ)) ≤
      (10 : ℝ) ^ (16 : ℕ) := by
    rw [Real.log_div (by positivity) (pow_ne_zero _ hd.ne'),
      Real.log_mul (by positivity) (Real.rpow_pos_of_pos hA _).ne',
      Real.log_mul (by norm_num) exchangeConstant_pos.ne', Real.log_pow,
      Real.log_rpow hA]
    unfold exchangeConstant
    rw [Real.log_exp]
    norm_num only [Nat.cast_ofNat]
    nlinarith only [h20, hAprod_le, hlogd]
  apply (Real.log_le_log_iff (by positivity : 0 < 20 * exchangeConstant * exchangeDyadicFactor ^ (5 * d) / d ^ (2 : ℕ))
    (Real.rpow_pos_of_pos hL0 _)).mp
  rw [Real.log_rpow hL0]
  have ht : (10 : ℝ) ^ (16 : ℕ) ≤ 9 * d ^ (2 : ℕ) * (10 : ℝ) ^ (49 : ℕ) := by
    norm_num [d]
  exact hsmall.trans (ht.trans (mul_le_mul_of_nonneg_left hlogL (by positivity)))

set_option maxHeartbeats 2600000 in
theorem recursion_contraction {L : ℝ} (hL : recursionThreshold ≤ L) :
    exchangeConstant * (1 + 3 * Real.log (2 * L)) * exchangeDyadicFactor ^ (5 * d) *
      L ^ (-(10 * d ^ (2 : ℕ))) ≤ 1 / 2 := by
  have hbase : (1 : ℝ) ≤ recursionThreshold := by linarith [recursionThreshold_ge_two]
  have hL1 : 1 ≤ L := hbase.trans hL
  have hL0 : 0 < L := zero_lt_one.trans_le hL1
  have hd := d_pos
  have hC := exchangeConstant_pos
  have hA : 0 < exchangeDyadicFactor := by unfold exchangeDyadicFactor; positivity
  have hApow : 0 < exchangeDyadicFactor ^ (5 * d) := Real.rpow_pos_of_pos hA _
  have ha : 0 < d ^ (2 : ℕ) := pow_pos hd _
  have ha1 : d ^ (2 : ℕ) ≤ 1 := by norm_num [d]
  have hb := logarithmic_budget_le_power hL1 ha ha1
  have hp := recursion_constant_power_payment hL
  have he : L ^ d ^ (2 : ℕ) * L ^ (-(10 * d ^ (2 : ℕ))) = L ^ (-(9 * d ^ (2 : ℕ))) := by
    rw [← Real.rpow_add hL0]
    congr 1
    ring
  calc
    _ ≤ exchangeConstant * ((10 / d ^ (2 : ℕ)) * L ^ (d ^ (2 : ℕ))) *
        exchangeDyadicFactor ^ (5 * d) * L ^ (-(10 * d ^ (2 : ℕ))) := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb hC.le) hApow.le)
        (Real.rpow_nonneg hL0.le _)
    _ = (10 * exchangeConstant * exchangeDyadicFactor ^ (5 * d) / d ^ (2 : ℕ)) *
        L ^ (-(9 * d ^ (2 : ℕ))) := by
      rw [show exchangeConstant * ((10 / d ^ (2 : ℕ)) * L ^ (d ^ (2 : ℕ))) *
          exchangeDyadicFactor ^ (5 * d) * L ^ (-(10 * d ^ (2 : ℕ))) =
        (10 * exchangeConstant * exchangeDyadicFactor ^ (5 * d) / d ^ (2 : ℕ)) *
          (L ^ (d ^ (2 : ℕ)) * L ^ (-(10 * d ^ (2 : ℕ)))) by ring, he]
    _ ≤ 1 / 2 := by
      rw [Real.rpow_neg hL0.le, ← div_eq_mul_inv]
      apply (div_le_iff₀ (Real.rpow_pos_of_pos hL0 _)).mpr
      have hh := mul_le_mul_of_nonneg_left hp (by norm_num : (0 : ℝ) ≤ 1 / 2)
      convert hh using 1 <;> ring

end

end Erdos287.ClassicalDI.IntervalMean
end

-- Adapted from Erdos287.ClassicalDI.IntervalMean.InverseFourier
section
namespace Erdos287.ClassicalDI.IntervalMean

noncomputable section

open Kloosterman

set_option maxHeartbeats 2600000 in
theorem signedRepresentative_fourier_bound {q : ℕ} [NeZero q] (A : ℤ) (len : ℕ)
    (u : ZMod q) (hu : u ≠ 0) :
    ‖intervalFourier q A len u‖ ≤ (q : ℝ) / (u.valMinAbs.natAbs : ℝ) := by
  have hq : (0 : ℝ) < q := by exact_mod_cast NeZero.pos q
  have hr : 0 < u.valMinAbs.natAbs := Int.natAbs_pos.mpr ((ZMod.valMinAbs_eq_zero u).not.mpr hu)
  have hr0 : (0 : ℝ) < u.valMinAbs.natAbs := by exact_mod_cast hr
  have he : (u.valMinAbs.natAbs : ℝ) = min (u.val : ℝ) ((q : ℝ) - u.val) := by
    rw [ZMod.valMinAbs_natAbs_eq_min, Nat.cast_min, Nat.cast_sub (ZMod.val_lt u).le]
  have hl := stdAddChar_sub_one_lower u.val (ZMod.val_lt u).le
  rw [ZMod.natCast_zmod_val, ← he] at hl
  have hm := mul_le_mul_of_nonneg_left hl (norm_nonneg (intervalFourier q A len u))
  have hb := mul_le_mul_of_nonneg_left (intervalFourier_norm_mul A len u) hq.le
  apply (le_div_iff₀ hr0).mpr
  nlinarith

set_option maxHeartbeats 2600000 in
theorem signedRepresentative_fourier_min {q : ℕ} [NeZero q] (A : ℤ) (len : ℕ)
    (u : ZMod q) (hu : u ≠ 0) :
    ‖intervalFourier q A len u‖ ≤ min (len : ℝ) ((q : ℝ) / (u.valMinAbs.natAbs : ℝ)) :=
  le_min (intervalFourier_norm_le_length A len u) (signedRepresentative_fourier_bound A len u hu)

end

end Erdos287.ClassicalDI.IntervalMean
end

-- Adapted from Erdos287.ClassicalDI.IntervalMean.InverseFibres
section
namespace Erdos287.ClassicalDI.IntervalMean

noncomputable section

open Finset

open scoped Classical

set_option maxHeartbeats 2600000 in
def modulusUnits (q : ℕ+) : Finset (ZMod (q : ℕ))ˣ := by
  letI : NeZero (q : ℕ) := ⟨q.pos.ne'⟩
  exact univ

set_option maxHeartbeats 2600000 in
def inverseIndices (S : Finset ℕ+) : Finset (Σ q : ℕ+, (ZMod (q : ℕ))ˣ) :=
  S.sigma modulusUnits

set_option maxHeartbeats 2600000 in
def inverseFibre (S : Finset ℕ+) (p : ℤ × ℤ) : Finset (Σ q : ℕ+, (ZMod (q : ℕ))ˣ) :=
  (inverseIndices S).filter (fun x => inversePair x.2 = p)

set_option maxHeartbeats 2600000 in
theorem inverseFibre_card_le (S : Finset ℕ+) (p : ℤ × ℤ) (hp : p.1 * p.2 ≠ 1) :
    (inverseFibre S p).card ≤ (p.1 * p.2 - 1).natAbs.divisors.card := by
  apply card_le_card_of_injOn (fun x => (x.1 : ℕ))
  · intro x hx
    have he := (mem_filter.mp hx).2
    apply modulus_mem_inverse_divisors x.1.pos hp
    simpa only [he] using inversePair_dvd x.2
  · intro x hx y hy hxy
    obtain ⟨q, u⟩ := x
    obtain ⟨r, v⟩ := y
    have hqr : q = r := PNat.coe_injective hxy
    subst r
    have hu := (mem_filter.mp hx).2
    have hv := (mem_filter.mp hy).2
    have huv : u = v := inversePair_injective (q : ℕ) (hu.trans hv.symm)
    subst v
    rfl

end

end Erdos287.ClassicalDI.IntervalMean
end

-- Adapted from Erdos287.ClassicalDI.IntervalMean.SignedHarmonic
section
namespace Erdos287.ClassicalDI.IntervalMean

noncomputable section

open Finset

open scoped Classical

set_option maxHeartbeats 2600000 in
def signedRange (K : ℕ) : Finset ℤ :=
  ((Icc 1 K).image (fun n : ℕ => (n : ℤ))) ∪
    ((Icc 1 K).image (fun n : ℕ => -(n : ℤ)))

set_option maxHeartbeats 2600000 in
theorem mem_signedRange {K : ℕ} {x : ℤ} : x ∈ signedRange K ↔ 0 < x.natAbs ∧ x.natAbs ≤ K := by
  simp only [signedRange, mem_union, mem_image, mem_Icc]
  constructor
  · rintro (⟨n, hn, rfl⟩ | ⟨n, hn, rfl⟩)
    all_goals
      simpa only [Int.natAbs_natCast, Int.natAbs_neg] using
        (show 0 < n ∧ n ≤ K from ⟨by omega, hn.2⟩)
  · intro hx
    rcases Int.natAbs_eq x with h | h
    · left
      exact ⟨x.natAbs, hx, h.symm⟩
    · right
      refine ⟨x.natAbs, hx, ?_⟩
      omega

set_option maxHeartbeats 2600000 in
theorem signedRange_reciprocal (K : ℕ) :
    (∑ x ∈ signedRange K, (x.natAbs : ℝ)⁻¹) = 2 * (harmonic K : ℝ) := by
  have hd : Disjoint ((Icc 1 K).image (fun n : ℕ => (n : ℤ)))
      ((Icc 1 K).image (fun n : ℕ => -(n : ℤ))) := by
    apply disjoint_left.mpr
    intro x hx hy
    obtain ⟨n, hn, rfl⟩ := mem_image.mp hx
    obtain ⟨m, hm, he⟩ := mem_image.mp hy
    have hn' := (mem_Icc.mp hn).1
    have hm' := (mem_Icc.mp hm).1
    omega
  have hi : Function.Injective (fun n : ℕ => (n : ℤ)) := Int.ofNat_injective
  have hn : Function.Injective (fun n : ℕ => -(n : ℤ)) := neg_injective.comp Int.ofNat_injective
  unfold signedRange
  rw [sum_union hd, sum_image (fun _ _ _ _ h => hi h), sum_image (fun _ _ _ _ h => hn h)]
  simp only [Int.natAbs_natCast, Int.natAbs_neg]
  rw [harmonic_eq_sum_Icc]
  push_cast
  ring

set_option maxHeartbeats 2600000 in
theorem signedRange_reciprocal_bound (K : ℕ) :
    (∑ x ∈ signedRange K, (x.natAbs : ℝ)⁻¹) ≤ 2 * (1 + Real.log K) := by
  rw [signedRange_reciprocal]
  exact mul_le_mul_of_nonneg_left (harmonic_le_one_add_log K) (by norm_num)

set_option maxHeartbeats 2600000 in
theorem fibre_sum_le {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]
    (S : Finset ι) (T : Finset κ) (f : ι → κ) (w : κ → ℝ) {C : ℝ}
    (hmap : ∀ x ∈ S, f x ∈ T) (hw : ∀ y ∈ T, 0 ≤ w y)
    (hcard : ∀ y ∈ T, ((S.filter (fun x => f x = y)).card : ℝ) ≤ C) :
    (∑ x ∈ S, w (f x)) ≤ C * ∑ y ∈ T, w y := by
  rw [← sum_fiberwise_of_maps_to' hmap w]
  calc
    _ = ∑ y ∈ T, ((S.filter (fun x => f x = y)).card : ℝ) * w y := by
      apply sum_congr rfl
      intro y hy
      simp only [sum_const, nsmul_eq_mul]
    _ ≤ ∑ y ∈ T, C * w y := sum_le_sum (fun y hy => mul_le_mul_of_nonneg_right (hcard y hy) (hw y hy))
    _ = _ := (mul_sum ..).symm

end

end Erdos287.ClassicalDI.IntervalMean
end

-- Adapted from Erdos287.ClassicalDI.IntervalMean.DivisorBound
section
namespace Erdos287.ClassicalDI.IntervalMean

noncomputable section

set_option maxHeartbeats 2600000 in
theorem log_one_add_le_scaled {q t : ℝ} (hq : 1 ≤ q) (ht : 0 ≤ t) :
    q * Real.log (1 + t) ≤ t + q * Real.log q := by
  have hq0 : 0 < q := zero_lt_one.trans_le hq
  have hp : 0 < (1 + t) / q := div_pos (by linarith) hq0
  have h := Real.log_le_sub_one_of_pos hp
  rw [Real.log_div (by linarith : 1 + t ≠ 0) hq0.ne'] at h
  have hm := mul_le_mul_of_nonneg_left h hq0.le
  have he : q * ((1 + t) / q - 1) = 1 + t - q := by field_simp
  rw [he] at hm
  nlinarith

set_option maxHeartbeats 2600000 in
theorem divisor_card_explicit (r : ℕ) (hr : 0 < r) {n : ℕ} (hn : 0 < n) :
    (n.divisors.card : ℝ) ≤
      (2 : ℝ) ^ ((2 : ℝ) ^ r) * (n : ℝ) ^ (2 / (r : ℝ)) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have ht : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg hn1
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
  have hτ : 0 < n.divisors.card := Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr hn.ne'⟩
  have hτ0 : (0 : ℝ) < n.divisors.card := by exact_mod_cast hτ
  have hpow := Erdos287.divisor_power_pointwise r hn
  have hlog := Real.log_le_log (pow_pos hτ0 r) hpow
  rw [Real.log_pow, Real.log_mul hn0.ne' (pow_pos (by linarith : 0 < 1 + Real.log (n : ℝ)) _).ne',
    Real.log_pow] at hlog
  push_cast at hlog
  have hq : 1 ≤ (2 : ℝ) ^ r := one_le_pow₀ (by norm_num)
  have haux := log_one_add_le_scaled hq ht
  rw [Real.log_pow] at haux
  have hb : Real.log (n.divisors.card : ℝ) ≤
      ((2 : ℝ) ^ r) * Real.log 2 + (2 / (r : ℝ)) * Real.log n := by
    apply (mul_le_mul_iff_left₀ hr0).mp
    have he : (((2 : ℝ) ^ r) * Real.log 2 + (2 / (r : ℝ)) * Real.log n) * (r : ℝ) =
        (r : ℝ) * ((2 : ℝ) ^ r) * Real.log 2 + 2 * Real.log n := by field_simp
    rw [he]
    nlinarith [haux]
  have he := Real.exp_le_exp.mpr hb
  rw [Real.exp_log hτ0, Real.exp_add] at he
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), Real.rpow_def_of_pos hn0]
  convert he using 1 <;> congr 1 <;> ring

set_option maxHeartbeats 2600000 in
def divisorOrder : ℕ := 10 ^ 18

set_option maxHeartbeats 2600000 in
def divisorConstant : ℝ := (2 : ℝ) ^ ((2 : ℝ) ^ divisorOrder)

set_option maxHeartbeats 2600000 in
theorem divisorOrder_pos : 0 < divisorOrder := by unfold divisorOrder; positivity

set_option maxHeartbeats 2600000 in
theorem divisor_card_small_power {n : ℕ} (hn : 0 < n) :
    (n.divisors.card : ℝ) ≤ divisorConstant * (n : ℝ) ^ (2 * v) := by
  have h := divisor_card_explicit divisorOrder divisorOrder_pos hn
  have he : 2 / (divisorOrder : ℝ) = 2 * v := by unfold divisorOrder v; norm_num
  unfold divisorConstant
  simpa only [he] using h

end

end Erdos287.ClassicalDI.IntervalMean
end
