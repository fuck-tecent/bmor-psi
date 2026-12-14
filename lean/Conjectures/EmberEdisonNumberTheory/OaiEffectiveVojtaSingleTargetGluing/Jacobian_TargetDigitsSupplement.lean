import Conjectures.EmberEdisonNumberTheory.OaiEffectiveVojtaTargetSplitting.Jacobian_TargetDigits
import Mathlib
import Conjectures.EmberEdisonNumberTheory.OaiEffectiveVojtaGluingInputs.Jacobian_AugmentedDiscrepancy
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part099ProbesMain
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part014Determinant

/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1.
Apache License 2.0: https://www.apache.org/licenses/LICENSE-2.0
-/

noncomputable section
namespace OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing

open OAI.NumberTheory.ABC.Witt MvPolynomial OAI.NumberTheory.ABC.Rational.Probes
open scoped OAI.NumberTheory.Transcendence.MvPolynomialNorm
open Real (exp log)

private theorem one_add_quarter_pow_four_le_exp {x : ℝ} (hx : 0 ≤ x) :
    (1 + x / 4) ^ 4 ≤ exp x := by
  have hbase : 1 + x / 4 ≤ exp (x / 4) := by
    simpa only [add_comm] using Real.add_one_le_exp (x / 4)
  calc
    (1 + x / 4) ^ 4 ≤ exp (x / 4) ^ 4 :=
      pow_le_pow_left₀ (by positivity) hbase 4
    _ = exp x := by
      rw [← Real.exp_nat_mul]
      exact congrArg exp (by ring)

private theorem one_add_fifth_pow_five_le_exp {x : ℝ} (hx : 0 ≤ x) :
    (1 + x / 5) ^ 5 ≤ exp x := by
  have hbase : 1 + x / 5 ≤ exp (x / 5) := by
    simpa only [add_comm] using Real.add_one_le_exp (x / 5)
  calc
    (1 + x / 5) ^ 5 ≤ exp (x / 5) ^ 5 :=
      pow_le_pow_left₀ (by positivity) hbase 5
    _ = exp x := by
      rw [← Real.exp_nat_mul]
      exact congrArg exp (by ring)

private theorem two_mul_cube_le_exp_of_ten_pow_ten_le {x : ℝ} (hx : 10 ^ 10 ≤ x) :
    2 * x ^ 3 ≤ exp x := by
  have hx0 : 0 ≤ x := by
    have h10 : (0 : ℝ) ≤ 10 ^ 10 := by positivity
    exact h10.trans hx
  have hx512 : (512 : ℝ) ≤ x := by
    have h10 : (512 : ℝ) ≤ 10 ^ 10 := by norm_num
    exact h10.trans hx
  have hfactor : 2 ≤ x / 256 := by
    rw [le_div_iff₀ (by norm_num)]
    linarith
  have hscaled := mul_le_mul_of_nonneg_left hfactor (pow_nonneg hx0 3)
  calc
    2 * x ^ 3 = x ^ 3 * 2 := by ring
    _ ≤ x ^ 3 * (x / 256) := hscaled
    _ = (x / 4) ^ 4 := by ring
    _ ≤ (1 + x / 4) ^ 4 :=
      pow_le_pow_left₀ (by positivity) (by linarith) 4
    _ ≤ exp x := one_add_quarter_pow_four_le_exp hx0

private theorem four_mul_fourth_le_exp_of_ten_pow_ten_le {x : ℝ} (hx : 10 ^ 10 ≤ x) :
    4 * x ^ 4 ≤ exp x := by
  have hx0 : 0 ≤ x := by
    have h10 : (0 : ℝ) ≤ 10 ^ 10 := by positivity
    exact h10.trans hx
  have hx12500 : (12500 : ℝ) ≤ x := by
    have h10 : (12500 : ℝ) ≤ 10 ^ 10 := by norm_num
    exact h10.trans hx
  have hfactor : 4 ≤ x / 3125 := by
    rw [le_div_iff₀ (by norm_num)]
    linarith
  have hscaled := mul_le_mul_of_nonneg_left hfactor (pow_nonneg hx0 4)
  calc
    4 * x ^ 4 = x ^ 4 * 4 := by ring
    _ ≤ x ^ 4 * (x / 3125) := hscaled
    _ = (x / 5) ^ 5 := by ring
    _ ≤ (1 + x / 5) ^ 5 :=
      pow_le_pow_left₀ (by positivity) (by linarith) 5
    _ ≤ exp x := one_add_fifth_pow_five_le_exp hx0

private theorem two_mul_le_exp_of_ten_pow_ten_le {x : ℝ} (hx : 10 ^ 10 ≤ x) :
    2 * x ≤ exp x := by
  have hx1 : 1 ≤ x := by
    have h10 : (1 : ℝ) ≤ 10 ^ 10 := by norm_num
    exact h10.trans hx
  have hcube : x ≤ x ^ 3 := le_self_pow₀ hx1 (by decide)
  calc
    2 * x ≤ 2 * x ^ 3 := mul_le_mul_of_nonneg_left hcube (by norm_num)
    _ ≤ exp x := two_mul_cube_le_exp_of_ten_pow_ten_le hx

private theorem two_mul_le_cube_of_ten_pow_ten_le {x : ℝ} (hx : 10 ^ 10 ≤ x) :
    2 * x ≤ x ^ 3 := by
  have hx0 : 0 ≤ x := by
    have h10 : (0 : ℝ) ≤ 10 ^ 10 := by positivity
    exact h10.trans hx
  have hx1 : 1 ≤ x := by
    have h10 : (1 : ℝ) ≤ 10 ^ 10 := by norm_num
    exact h10.trans hx
  have hx2 : 2 ≤ x := by
    have h10 : (2 : ℝ) ≤ 10 ^ 10 := by norm_num
    exact h10.trans hx
  have hsquare : x ≤ x ^ 2 := by
    calc
      x = x * 1 := by ring
      _ ≤ x * x := mul_le_mul_of_nonneg_left hx1 hx0
      _ = x ^ 2 := by ring
  have hcube : x ^ 2 ≤ x ^ 3 := by
    calc
      x ^ 2 = x * x := by ring
      _ ≤ x * x ^ 2 := mul_le_mul_of_nonneg_left hsquare hx0
      _ = x ^ 3 := by ring
  calc
    2 * x = x * 2 := by ring
    _ ≤ x * x := mul_le_mul_of_nonneg_left hx2 hx0
    _ = x ^ 2 := by ring
    _ ≤ x ^ 3 := hcube

 

namespace Augmented

variable {B K H : ℝ} (a : Augmented B K H)

section
def size (i : Option a.ι) : ℝ := sizes H a.z₀ i

def len (i : a.ι) : ℕ := ⌊K * a.size (some i)⌋₊ + 1

 
abbrev Axis := Option ((i : a.ι) × Fin (a.len i))

def code (i : Option a.ι) : MvPolynomial a.Axis ℤ :=
  i.elim (X none) (fun j => Digits.poly none (fun k => some ⟨j, k⟩))

def decode (x : a.Axis → ℤ) (i : Option a.ι) : ℤ := eval x (a.code i)

 
def mult : MvPolynomial a.Axis ℤ := X none ^ a.L * a.code (some a.d)

end

lemma decode_none (x : a.Axis → ℤ) : a.decode x none = x none := eval_X ..

lemma base_pos : (0 : ℝ) < a.z₀ none :=
  (Real.exp_pos _).trans_le a.base.1

lemma away_code (i : Option a.ι) : Deg away 1 (a.code i) := by
  cases i with
  | none => exact Deg.X zero_le_one
  | some i =>
    simp only [code, Option.elim_some, Digits.poly]
    refine Deg.sum fun k _ => ?_
    rw [← add_zero (1 : ℝ)]
    refine (Deg.X le_rfl).mul (((Deg.X le_rfl).pow _).mono ?_)
    exact (mul_zero _).le

lemma value_mult {x : a.Axis → ℤ} (hx : a.decode x = a.z₀) :
    |(eval x a.mult : ℝ)| = exp (a.T * H) := by
  rw [mult, map_mul, map_pow, eval_X, ← a.decode_none x, ← decode, hx]
  exact a.value

 

variable (g : Scale B K H)
include g

private lemma size_nonneg (i) : 0 ≤ a.size i := sizes_nonneg g.Hpos.le _ _

lemma size_le (i) : a.size i ≤ B := sizes_le g.Hpos g.Bpos.le (a.small i)

 

lemma size_L : a.L + K * a.size (some a.d) ≤ K * a.T := by
  have eq := a.value
  push_cast at eq
  have hn : (a.z₀ none : ℝ) ^ a.L * a.z₀ (some a.d) ≠ 0 :=
    abs_pos.mp (eq.symm ▸ Real.exp_pos _)
  have h := congrArg log eq
  rw [Real.log_abs, Real.log_mul (left_ne_zero_of_mul hn) (right_ne_zero_of_mul hn),
    Real.log_pow, Real.log_exp] at h
  have hL := mul_le_mul_of_nonneg_left
    ((Real.le_log_iff_exp_le a.base_pos).mpr a.base.1) (Nat.cast_nonneg a.L)
  have hk := g.Kpos
  have hh := g.Hpos
  unfold size sizes
  field_simp at hL ⊢
  linear_combination hL + K * h

private lemma len_le (i) : a.len i ≤ K * a.size (some i) + 1 := by
  rw [len, Nat.cast_add_one]
  exact add_le_add (Nat.floor_le (mul_nonneg g.Kpos.le (a.size_nonneg g _))) le_rfl

private lemma step (i) : K * a.size i + 1 ≤ K * B + 1 :=
  (add_le_add) (mul_le_mul_of_nonneg_left (a.size_le g i) g.Kpos.le) le_rfl

private lemma len_le' (i) : a.len i ≤ K * B + 1 :=
  (a.len_le g i).trans (a.step g _)

lemma degree_code (i) : (a.code i).totalDegree ≤ K * a.size i + 1 := by
  cases i with
  | none =>
    rw [code, Option.elim_none, totalDegree_X, Nat.cast_one]
    exact le_add_of_nonneg_left (mul_nonneg g.Kpos.le (a.size_nonneg g _))
  | some i => exact (Nat.cast_le.mpr (Digits.degree ..)).trans (a.len_le g i)

private lemma degree_code' (i) : (a.code i).totalDegree ≤ K * B + 1 :=
  (a.degree_code g i).trans (a.step g _)

private lemma norm_code (i) : ‖a.code i‖ ≤ K * B + 1 := by
  cases i with
  | none =>
    rw [code, Option.elim_none, norm_X]
    exact le_add_of_nonneg_left (mul_nonneg g.Kpos.le g.Bpos.le)
  | some i => exact (Digits.norm_le ..).trans (a.len_le' g i)

lemma degree_mult : a.mult.totalDegree ≤ B ^ 3 * K := by
  rw [mult]
  refine (Nat.cast_le.mpr (totalDegree_mul ..)).trans ?_
  rw [totalDegree_X_pow, Nat.cast_add]
  refine (add_le_add le_rfl (a.degree_code g _)).trans ?_
  rw [← add_assoc]
  refine (add_le_add (a.size_L g) le_rfl).trans ?_
  have hKB : 1 ≤ K * B := by
    have h : K ≤ K * B := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left g.oneB g.Kpos.le
    exact g.oneK.trans h
  have hB3 : 2 * B ≤ B ^ 3 := two_mul_le_cube_of_ten_pow_ten_le g.hB
  calc
    K * a.T + 1 ≤ K * B + 1 :=
      (add_le_add) (mul_le_mul_of_nonneg_left a.hT' g.Kpos.le) le_rfl
    _ ≤ 2 * (K * B) := by linarith
    _ = K * (2 * B) := by ring
    _ ≤ K * B ^ 3 := mul_le_mul_of_nonneg_left hB3 g.Kpos.le
    _ = B ^ 3 * K := by ring

lemma norm_mult : ‖a.mult‖ ≤ exp (exp^[2] K) := by
  refine (norm_mul_le ..).trans ((mul_le_mul (norm_pow_le ..) (a.norm_code g _)
    (norm_nonneg _) (by positivity)).trans ?_)
  rw [norm_X, one_pow, one_mul]
  change _ ≤ exp (exp (exp K))
  have hKbig : 10 ^ 10 ≤ K := g.hB.trans g.BK
  have hK1 : 1 ≤ K := g.oneK
  have hK2 : 2 ≤ K := by
    have h10 : (2 : ℝ) ≤ 10 ^ 10 := by norm_num
    exact h10.trans hKbig
  have hKB : K * B ≤ K ^ 2 := by
    calc
      K * B ≤ K * K := mul_le_mul_of_nonneg_left g.BK g.Kpos.le
      _ = K ^ 2 := by ring
  have hKsq : 1 ≤ K ^ 2 := by
    calc
      (1 : ℝ) = 1 ^ 2 := by norm_num
      _ ≤ K ^ 2 := pow_le_pow_left₀ (by norm_num) hK1 2
  have hK23 : K ^ 2 ≤ K ^ 3 := by
    calc
      K ^ 2 = K ^ 2 * 1 := by ring
      _ ≤ K ^ 2 * K := mul_le_mul_of_nonneg_left hK1 (sq_nonneg K)
      _ = K ^ 3 := by ring
  calc
    K * B + 1 ≤ 2 * K ^ 2 := by linarith
    _ ≤ 2 * K ^ 3 := mul_le_mul_of_nonneg_left hK23 (by norm_num)
    _ ≤ exp K := two_mul_cube_le_exp_of_ten_pow_ten_le hKbig
    _ ≤ exp (exp K) := Real.exp_monotone (le_exp K)
    _ ≤ exp (exp (exp K)) := Real.exp_monotone (le_exp (exp K))

lemma card_axis : Fintype.card a.Axis ≤ exp^[2] K := by
  rw [Fintype.card_option, Fintype.card_sigma, Nat.cast_add_one, Nat.cast_sum]
  simp only [Fintype.card_fin]
  refine (add_le_add (Finset.sum_le_sum fun i _ => a.len_le' g i) le_rfl).trans ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  change _ ≤ exp (exp K)
  have hKbig : 10 ^ 10 ≤ K := g.hB.trans g.BK
  have hfactor : 0 ≤ K * B + 1 :=
    (add_nonneg) (mul_nonneg g.Kpos.le g.Bpos.le) zero_le_one
  have hB2 : B ^ 2 ≤ K ^ 2 := pow_le_pow_left₀ g.Bpos.le g.BK 2
  have hterm : K * B ^ 2 ≤ K ^ 3 := by
    calc
      K * B ^ 2 ≤ K * K ^ 2 := mul_le_mul_of_nonneg_left hB2 g.Kpos.le
      _ = K ^ 3 := by ring
  have hB1 : B + 1 ≤ K ^ 3 := by
    have hBK1 : B + 1 ≤ 2 * K := by linarith [g.BK, g.oneK]
    exact hBK1.trans (two_mul_le_cube_of_ten_pow_ten_le hKbig)
  calc
    (Fintype.card a.ι : ℝ) * (K * B + 1) + 1
        ≤ B * (K * B + 1) + 1 :=
      (add_le_add) (mul_le_mul_of_nonneg_right a.card hfactor) le_rfl
    _ = K * B ^ 2 + B + 1 := by ring
    _ ≤ 2 * K ^ 3 := by linarith
    _ ≤ exp K := two_mul_cube_le_exp_of_ten_pow_ten_le hKbig
    _ ≤ exp (exp K) := Real.exp_monotone (le_exp K)

 

omit g in

private lemma signed {z b : ℤ} {n : ℕ} (hb : 0 ≤ b) (h : |z| < b ^ n) :
    ∃ d : Fin n → ℤ, (∑ i, d i * b ^ i.val) = z ∧ ∀ i, |d i| ≤ b := by
  lift b to ℕ using hb
  have h' : z.natAbs < b ^ n := by
    rw [← Nat.cast_lt (α := ℤ), Int.natCast_natAbs, Nat.cast_pow]
    exact h
  obtain ⟨c, hc⟩ := finFunctionFinEquiv.surjective (⟨z.natAbs, h'⟩ : Fin (b ^ n))
  refine ⟨fun i => z.sign * (c i).val, ?_, fun i => ?_⟩
  · have e : ∑ i, (c i).val * b ^ i.val = z.natAbs := by
      rw [← finFunctionFinEquiv_apply, hc]
    simp only [mul_assoc, ← Finset.mul_sum]
    refine Eq.trans ?_ (Int.sign_mul_natAbs _)
    rw [← e]
    push_cast
    rfl
  · have hi : ((c i).val : ℤ) ≤ b := by exact_mod_cast (c i).isLt.le
    rcases Int.sign_trichotomy z with h | h | h <;> simp [h, hi]

private lemma fits (i : a.ι) : |a.z₀ (some i)| < a.z₀ none ^ a.len i := by
  have h : K * a.size (some i) < a.len i := by
    rw [len, Nat.cast_add_one]
    exact Nat.lt_floor_add_one _
  rw [size, sizes, ← mul_div_assoc, div_lt_iff₀ g.Hpos, mul_comm K,
    ← lt_div_iff₀ g.Kpos, mul_div_assoc] at h
  rw [← Int.cast_lt (R := ℝ), Int.cast_abs, Int.cast_pow]
  refine (Real.le_exp_log _).trans_lt ?_
  rw [Real.log_abs]
  refine (Real.exp_lt_exp.mpr h).trans_le ?_
  rw [Real.exp_nat_mul]
  exact pow_le_pow_left₀ (Real.exp_pos _).le a.base.1 _

lemma target :
    ∃ x, a.decode x = a.z₀ ∧ ∀ j, |(x j : ℝ)| ≤ 2 * exp (H / K) := by
  have hb := a.base_pos.le
  choose d hd small using fun i => signed (by exact_mod_cast hb) (a.fits g i)
  let x : a.Axis → ℤ := fun v => v.elim (a.z₀ none) (fun p => d p.1 p.2)
  refine ⟨x, funext ?_, fun j => le_trans ?_ a.base.2⟩
  · rintro (_ | i)
    · exact a.decode_none x
    · simp only [decode, code, Option.elim_some, Digits.poly, map_sum, map_mul, map_pow, eval_X]
      exact hd i
  · rcases j with _ | ⟨i, k⟩
    · exact (abs_of_nonneg hb).le
    · exact_mod_cast small i k

 

omit g in
private lemma eval_congr {σ : Type} {x y : σ → ℤ} {q : ℤ}
    (h : ∀ i, x i ≡ y i [ZMOD q]) (f : MvPolynomial σ ℤ) :
    eval x f ≡ eval y f [ZMOD q] := by
  induction f using MvPolynomial.induction_on with
  | C => rw [eval_C, eval_C]
  | add _ _ hf hg => rw [map_add, map_add]; exact hf.add hg
  | mul_X _ i hf => rw [map_mul, map_mul, eval_X, eval_X]; exact hf.mul (h i)

private def adjust (x : a.Axis → ℤ) (t : a.ι → ℤ) : a.Axis → ℤ :=
  fun v => x v + v.elim 0 (fun p => if p.2.val = 0 then t p.1 else 0)

omit g in
private lemma decode_adjust (x : a.Axis → ℤ) (t : a.ι → ℤ) (i : a.ι) :
    a.decode (a.adjust x t) (some i) = a.decode x (some i) + t i := by
  have : NeZero (a.len i) := ⟨Nat.succ_ne_zero _⟩
  simp [decode, code, Digits.poly, adjust, add_mul, Finset.sum_add_distrib, ite_mul]

private lemma size_decode {x : a.Axis → ℤ} {J : ℝ} (hJ : 1 ≤ J)
    (hx : ∀ v, ‖x v‖ ≤ exp (K ^ 2 * J)) (i) :
    ‖a.decode x i‖ ≤ exp (exp K * J) := by
  have hj := zero_le_one.trans hJ
  refine (norm_eval_le_pow (Real.one_le_exp (by positivity)) hx _).trans ?_
  refine (mul_le_mul_of_nonneg_right (a.norm_code g i) (by positivity)).trans ?_
  have hJ0 : 0 ≤ J := zero_le_one.trans hJ
  have hKbig : 10 ^ 10 ≤ K := g.hB.trans g.BK
  have hK1 : 1 ≤ K := g.oneK
  have hK2 : 2 ≤ K := by
    have h10 : (2 : ℝ) ≤ 10 ^ 10 := by norm_num
    exact h10.trans hKbig
  have hKB : K * B ≤ K ^ 2 := by
    calc
      K * B ≤ K * K := mul_le_mul_of_nonneg_left g.BK g.Kpos.le
      _ = K ^ 2 := by ring
  have hKsq : 1 ≤ K ^ 2 := by
    calc
      (1 : ℝ) = 1 ^ 2 := by norm_num
      _ ≤ K ^ 2 := pow_le_pow_left₀ (by norm_num) hK1 2
  have hK23 : K ^ 2 ≤ K ^ 3 := by
    calc
      K ^ 2 = K ^ 2 * 1 := by ring
      _ ≤ K ^ 2 * K := mul_le_mul_of_nonneg_left hK1 (sq_nonneg K)
      _ = K ^ 3 := by ring
  have hcoeff0 : K * B + 1 ≤ 2 * K ^ 2 := by linarith
  have hcoeffExp : 2 * K ^ 2 ≤ exp K := by
    calc
      2 * K ^ 2 ≤ 2 * K ^ 3 := mul_le_mul_of_nonneg_left hK23 (by norm_num)
      _ ≤ exp K := two_mul_cube_le_exp_of_ten_pow_ten_le hKbig
  have hfourth : 4 * K ^ 4 ≤ exp K :=
    four_mul_fourth_le_exp_of_ten_pow_ten_le hKbig
  have hKpow : K ≤ K ^ 4 := le_self_pow₀ hK1 (by decide)
  have hquarter : K ≤ exp K / 4 := by
    rw [le_div_iff₀ (by norm_num)]
    have h4K : 4 * K ≤ 4 * K ^ 4 := mul_le_mul_of_nonneg_left hKpow (by norm_num)
    linarith
  have harg : K ≤ exp K * J / 4 := by
    calc
      K ≤ exp K / 4 := hquarter
      _ = exp K / 4 * 1 := by ring
      _ ≤ exp K / 4 * J := mul_le_mul_of_nonneg_left hJ (by positivity)
      _ = exp K * J / 4 := by ring
  have hcoeff : K * B + 1 ≤ exp (exp K * J / 4) :=
    hcoeff0.trans (hcoeffExp.trans (Real.exp_monotone harg))
  have hprod : K ^ 2 * (K * B + 1) ≤ 2 * K ^ 4 := by
    calc
      K ^ 2 * (K * B + 1) ≤ K ^ 2 * (2 * K ^ 2) :=
        mul_le_mul_of_nonneg_left hcoeff0 (sq_nonneg K)
      _ = 2 * K ^ 4 := by ring
  have hhalf : 2 * K ^ 4 ≤ exp K / 2 := by
    rw [le_div_iff₀ (by norm_num)]
    have hEq : 2 * K ^ 4 * 2 = 4 * K ^ 4 := by ring
    rw [hEq]
    exact hfourth
  have hexp : (K * B + 1) * (K ^ 2 * J) ≤ exp K * J / 2 := by
    calc
      (K * B + 1) * (K ^ 2 * J) = K ^ 2 * (K * B + 1) * J := by ring
      _ ≤ 2 * K ^ 4 * J := mul_le_mul_of_nonneg_right hprod hJ0
      _ ≤ exp K / 2 * J := mul_le_mul_of_nonneg_right hhalf hJ0
      _ = exp K * J / 2 := by ring
  have hfactor : 0 ≤ K * B + 1 :=
    (add_nonneg (mul_nonneg g.Kpos.le g.Bpos.le) zero_le_one)
  have hdegreeNat : (a.code i).totalDegree ≤ ⌊K * B + 1⌋₊ :=
    (Nat.le_floor_iff hfactor).mpr (a.degree_code' g i)
  have hfloor : (⌊K * B + 1⌋₊ : ℝ) ≤ K * B + 1 :=
    Nat.floor_le hfactor
  have hpow : exp (K ^ 2 * J) ^ (a.code i).totalDegree ≤
      exp (K ^ 2 * J) ^ ⌊K * B + 1⌋₊ :=
    pow_le_pow_right₀ (Real.one_le_exp (by positivity)) hdegreeNat
  calc
    (K * B + 1) * exp (K ^ 2 * J) ^ (a.code i).totalDegree
        ≤ exp (exp K * J / 4) * exp (K ^ 2 * J) ^ ⌊K * B + 1⌋₊ :=
      mul_le_mul hcoeff hpow (by positivity) (by positivity)
    _ = exp (exp K * J / 4) * exp (⌊K * B + 1⌋₊ * (K ^ 2 * J)) := by
      rw [← Real.exp_nat_mul]
    _ ≤ exp (exp K * J / 4) * exp ((K * B + 1) * (K ^ 2 * J)) :=
      mul_le_mul_of_nonneg_left
        (Real.exp_monotone (mul_le_mul_of_nonneg_right hfloor (by positivity)))
        (Real.exp_pos _).le
    _ ≤ exp (exp K * J / 4) * exp (exp K * J / 2) :=
      mul_le_mul_of_nonneg_left (Real.exp_monotone hexp) (Real.exp_pos _).le
    _ = exp (exp K * J / 4 + exp K * J / 2) :=
      (Real.exp_add _ _).symm
    _ ≤ exp (exp K * J) := Real.exp_monotone (by linarith)

private lemma size_adjust {x : a.Axis → ℤ} {z : Option a.ι → ℤ} {J : ℝ} (hJ : 1 ≤ J)
    (hx : ∀ v, ‖x v‖ ≤ exp (K ^ 2 * J)) (hz : ∀ i, ‖z i‖ ≤ exp (K ^ 2 * J)) (v) :
    ‖a.adjust x (fun i => z (some i) - a.decode x (some i)) v‖ ≤ exp (exp^[2] K * J) := by
  have room : exp (K ^ 2 * J) + (exp (K ^ 2 * J) + exp (exp K * J)) ≤
      exp (exp (exp K) * J) := by
    have hJ0 : 0 ≤ J := zero_le_one.trans hJ
    have hKbig : 10 ^ 10 ≤ K := g.hB.trans g.BK
    have hK1 : 1 ≤ K := g.oneK
    have hK23 : K ^ 2 ≤ K ^ 3 := by
      calc
        K ^ 2 = K ^ 2 * 1 := by ring
        _ ≤ K ^ 2 * K := mul_le_mul_of_nonneg_left hK1 (sq_nonneg K)
        _ = K ^ 3 := by ring
    have hKsq : K ^ 2 ≤ exp K := by
      calc
        K ^ 2 ≤ K ^ 3 := hK23
        _ ≤ 2 * K ^ 3 := by linarith [pow_nonneg g.Kpos.le 3]
        _ ≤ exp K := two_mul_cube_le_exp_of_ten_pow_ten_le hKbig
    have hbase : exp (K ^ 2 * J) ≤ exp (exp K * J) :=
      Real.exp_monotone (mul_le_mul_of_nonneg_right hKsq hJ0)
    have h3K : 3 ≤ K := by
      have h10 : (3 : ℝ) ≤ 10 ^ 10 := by norm_num
      exact h10.trans hKbig
    have h3E : 3 ≤ exp K := h3K.trans (le_exp K)
    have h3EJ : 3 ≤ exp K * J := by
      have h3J : 3 ≤ 3 * J := by linarith
      exact h3J.trans (mul_le_mul_of_nonneg_right h3E hJ0)
    have h3exp : 3 ≤ exp (exp K * J) := h3EJ.trans (le_exp _)
    have hEbig : 10 ^ 10 ≤ exp K := hKbig.trans (le_exp K)
    have h2E : 2 * exp K ≤ exp (exp K) :=
      two_mul_le_exp_of_ten_pow_ten_le hEbig
    have h2EJ : 2 * exp K * J ≤ exp (exp K) * J :=
      mul_le_mul_of_nonneg_right h2E hJ0
    calc
      exp (K ^ 2 * J) + (exp (K ^ 2 * J) + exp (exp K * J))
          ≤ exp (exp K * J) + (exp (exp K * J) + exp (exp K * J)) :=
        (add_le_add) hbase (add_le_add hbase le_rfl)
      _ = 3 * exp (exp K * J) := by ring
      _ ≤ exp (exp K * J) * exp (exp K * J) :=
        mul_le_mul_of_nonneg_right h3exp (Real.exp_pos _).le
      _ = exp (exp K * J + exp K * J) :=
        (Real.exp_add _ _).symm
      _ = exp (2 * exp K * J) := congrArg exp (by ring)
      _ ≤ exp (exp (exp K) * J) := Real.exp_monotone h2EJ
  refine (norm_add_le ..).trans (le_trans (add_le_add (hx v) ?_) room)
  rcases v with _ | ⟨i, j⟩
  · rw [Option.elim_none, norm_zero]
    positivity
  rw [Option.elim_some]
  split
  · exact (norm_sub_le ..).trans (add_le_add (hz _) (a.size_decode g hJ hx _))
  · rw [norm_zero]
    positivity

 
lemma lift_digits {x₀ : a.Axis → ℤ} (hx₀ : a.decode x₀ = a.z₀)
    (ℓ : ℕ) (hℓ : ℓ.Prime) (he : ¬ (ℓ : ℤ) ∣ a.e) :
    ∃ y, a.label (a.decode y) ∧ (∀ v, (ℓ : ℤ) ^ a.s ∣ y v - x₀ v) ∧
      ∀ v, |(y v : ℝ)| ≤ exp (exp^[2] K * liftBound K H ℓ) := by
  obtain ⟨z, good, red, small⟩ := a.lift ℓ hℓ he
  rw [← hx₀] at red
  
  let q := (ℓ : ℤ) ^ a.s
  let x : a.Axis → ℤ := fun v => v.elim (z none) (fun _ => x₀ v % q)
  have xb : x none ≡ x₀ none [ZMOD q] := by
    rw [← a.decode_none x₀]
    exact red none
  have hx (v) : x v ≡ x₀ v [ZMOD q] := by
    cases v
    · exact xb
    · exact Int.mod_modEq ..
  
  let t (i) := z (some i) - a.decode x (some i)
  have ht (i) : t i ≡ 0 [ZMOD q] := by
    rw [← sub_self (a.decode x₀ (some i))]
    exact (red (some i)).sub (eval_congr hx _)
  have eq : a.decode (a.adjust x t) = z := by
    funext j
    cases j with
    | none => rw [decode_none, adjust, Option.elim_none, add_zero]; rfl
    | some i => rw [decode_adjust]; exact add_sub_cancel ..
  refine ⟨a.adjust x t, eq.symm ▸ good, ?_, ?_⟩
  · intro v
    apply Int.modEq_iff_dvd.mp
    symm
    rw [← add_zero (x₀ v)]
    refine (hx v).add ?_
    rcases v with _ | ⟨i, j⟩
    · rfl
    rw [Option.elim_some]
    split
    · exact ht i
    · rfl
  · intro v
    rw [← Int.norm_eq_abs]
    simp only [← Int.norm_eq_abs] at small
    apply a.size_adjust g (g.one_le_liftBound _) _ small
    rintro (_ | j)
    · exact small none
    · rw [Int.norm_eq_abs]
      exact g.abs_residue hℓ.pos ((a.hs'.trans g.BK).trans
        (le_self_pow₀ g.oneK (by decide))) _

end Augmented

end OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing
