import Mathlib
import Conjectures.Goldbach.BwSphereMeanSquare.Binary.Induction

namespace SpHG
open Finset SpBW
open scoped Classical
noncomputable section

lemma rounded (x y : ℝ) :
    |x-y-(round (x-y) : ℝ)| ≤ ‖e x - e y‖ := by
  let r := x-y-(round (x-y) : ℝ)
  have h : ‖e x - e y‖ = ‖e r - 1‖ := by
    have he : e x = e r * e y := by
      calc
        _ = e (r + y + round (x-y)) := by congr 1; unfold r; ring
        _ = _ := by rw [e_add,e_add,e_int,mul_one]
    rw [he,← sub_one_mul,norm_mul,e_norm,mul_one]
  rw [h]
  change |r| ≤ ‖Complex.exp (((2 * Real.pi * r : ℝ) : ℂ) * Complex.I) - 1‖
  rw [mul_comm _ Complex.I,Complex.norm_exp_I_mul_ofReal_sub_one,Real.norm_eq_abs,
    abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2),show 2*Real.pi*r/2 = Real.pi*r by ring]
  have hr : |r| ≤ 1/2 := abs_sub_round _
  have hs := Real.mul_abs_le_abs_sin (x:=Real.pi*r) (by
    rw [abs_mul,abs_of_pos Real.pi_pos]
    linarith only [mul_le_mul_of_nonneg_left hr Real.pi_pos.le])
  rw [abs_mul,abs_of_pos Real.pi_pos, ← mul_assoc, div_mul_cancel₀ _ Real.pi_ne_zero] at hs
  linarith [abs_nonneg r]

end
end SpHG

namespace SpHG
open Finset SpBW
open scoped Classical
noncomputable section

def diffCoef (b : ℕ) (u : ℕ → ℤ) (j : ℕ) : ℤ := (b:ℤ)*u (j+1)-u j

def digit (b : ℕ) (u : ℕ → ℤ) (j : ℕ) (x : ℝ) :=
  ((u j * (b:ℤ)^j : ℤ):ℝ)*x

def mark (b : ℕ) (u : ℕ → ℤ) (j : ℕ) (x : ℝ) : ℤ :=
  round (digit b u (j+1) x - digit b u j x)

def enc (b n : ℕ) (u : ℕ → ℤ) (x : ℝ) : ℤ × (Fin n → ℤ) :=
  (if 2 ≤ n then mark b u 1 x else 0,
    fun i => if 1 ≤ i.val ∧ i.val+2 ≤ n then
      diffCoef b u i.val * mark b u (i.val+1) x -
      (b:ℤ) * diffCoef b u (i.val+1) * mark b u i.val x else 0)

lemma digit_diff (b : ℕ) (u : ℕ → ℤ) (j : ℕ) (x : ℝ) :
    digit b u (j+1) x - digit b u j x = (diffCoef b u j : ℝ)*(b:ℝ)^j*x := by
  unfold digit diffCoef
  push_cast
  rw [pow_succ];ring

def phases (b : ℕ) (u : ℕ → ℤ) (x : ℝ) (j : ℕ) := e (digit b u j x)

def center (n : ℕ) (z : ℕ → ℂ) : ℂ := (n : ℂ)⁻¹ * ∑ j ∈ Icc 1 n, z j

def err (b : ℕ) (u : ℕ → ℤ) (j : ℕ) (x : ℝ) :=
  (mark b u j x : ℝ) - (digit b u (j+1) x - digit b u j x)

lemma err_half (b : ℕ) (u : ℕ → ℤ) (j : ℕ) (x : ℝ) :
    |err b u j x| ≤ 1/2 := by
  rw [err,abs_sub_comm]
  exact abs_sub_round _

lemma err_one (b : ℕ) (u : ℕ → ℤ) (j : ℕ) (x : ℝ) (w : ℂ) :
    |err b u j x| ≤ ‖phases b u x (j+1) - w‖ + ‖phases b u x j - w‖ := by
  rw [err,abs_sub_comm]
  refine (rounded _ _).trans ?_
  rw [norm_sub_rev (phases b u x j) w]
  have hh := norm_add_le (phases b u x (j+1) - w) (w - phases b u x j)
  rw [sub_add_sub_cancel] at hh
  exact hh

end
end SpHG

namespace SpHG
open Finset

variable {b n : ℕ} {u : ℕ → ℤ} {x y : ℝ}

private lemma diam_ne (hb : 2 ≤ b)
    (hu : ∀ j ∈ Icc 1 n, 1 ≤ (u j).natAbs ∧ (u j).natAbs ≤ b - 1)
    (j : ℕ) (hj : 1 ≤ j) (hj' : j < n) : diffCoef b u j ≠ 0 := by
  intro he
  unfold diffCoef at he
  have hh := congrArg Int.natAbs (sub_eq_zero.mp he)
  rw [Int.natAbs_mul, Int.natAbs_natCast] at hh
  have hl := (hu j (mem_Icc.mpr ⟨hj,hj'.le⟩)).2
  have hq := (hu (j+1) (mem_Icc.mpr (by omega))).1
  have := Nat.le_mul_of_pos_right b hq
  omega

private lemma mark_unique (hb : 2 ≤ b)
    (hu : ∀ j ∈ Icc 1 n, 1 ≤ (u j).natAbs ∧ (u j).natAbs ≤ b - 1)
    (he : enc b n u x = enc b n u y) (j : ℕ) (hj : 1 ≤ j) (hj' : j < n) :
    mark b u j x = mark b u j y := by
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases h : j = 0
    · subst j
      have hh := congrArg Prod.fst he
      simpa [enc, show 2 ≤ n by omega] using hh
    have hp : 1 ≤ j ∧ j+2 ≤ n := by omega
    have hs := congrFun (congrArg Prod.snd he) (⟨j, by omega⟩ : Fin n)
    simp only [enc, ite_eq_left hp] at hs
    rw [ih hp.1 (by omega)] at hs
    exact mul_left_cancel₀ (diam_ne hb hu j hp.1 (by omega)) (sub_left_inj.mp hs)

theorem diameter (b n : ℕ) (u : ℕ → ℤ) (hb : 2 ≤ b) (hn : 1 ≤ n)
    (hu : ∀ j ∈ Icc 1 n, 1 ≤ (u j).natAbs ∧ (u j).natAbs ≤ b - 1)
    (x y : ℝ) (hx : x ∈ Set.Icc (0:ℝ) 1) (hy : y ∈ Set.Icc (0:ℝ) 1)
    (he : enc b n u x = enc b n u y) : |x-y| ≤ (b:ℝ)*(b:ℝ)^(-(n:ℤ)) := by
  have hb' : 0 < (b:ℝ) := by exact_mod_cast (show 0 < b by omega)
  have hprod : (b:ℝ)^(n-1) * |x-y| ≤ 1 := by
    by_cases h : n = 1
    · rw [h, Nat.sub_self, pow_zero, one_mul, abs_le]
      constructor <;> linarith [hx.1,hx.2,hy.1,hy.2]
    let j := n-1
    have hj : 1 ≤ j := by dsimp [j]; omega
    have hj' : j < n := by dsimp [j]; omega
    have hc : (1 : ℝ) ≤ |(diffCoef b u j : ℝ)| := by
      have hi := abs_pos.mpr (diam_ne hb hu j hj hj')
      exact_mod_cast (show (1 : ℤ) ≤ |diffCoef b u j| by omega)
    have hm := mark_unique hb hu he j hj hj'
    have hgap : |(diffCoef b u j : ℝ) * (b:ℝ)^j * (x-y)| ≤ 1 := by
      have h₁ := abs_le.mp (err_half b u j x)
      have h₂ := abs_le.mp (err_half b u j y)
      rw [err, digit_diff, hm] at h₁
      rw [err, digit_diff] at h₂
      rw [abs_le]
      constructor <;> linarith only [h₁.1,h₁.2,h₂.1,h₂.2]
    rw [abs_mul, abs_mul, abs_of_pos (pow_pos hb' j), mul_assoc] at hgap
    exact (le_mul_of_one_le_left (by positivity) hc).trans hgap
  rw [zpow_neg, zpow_natCast, ← div_eq_mul_inv, le_div_iff₀ (pow_pos hb' n)]
  rw [show (b:ℝ)^n = (b:ℝ)^(n-1)*b by rw [← pow_succ, Nat.sub_add_cancel hn]]
  linarith only [mul_le_mul_of_nonneg_right hprod hb'.le]

end SpHG

namespace SpHG
open Finset SpBW
open scoped Classical
noncomputable section

def radix (b : ℕ) := 2*b^3+1
def space (b : ℕ) := 48*(radix b)^2

variable {b n : ℕ} {u : ℕ → ℤ}

lemma coef_size {j : ℕ} (hb : 2 ≤ b) (hu : ∀ j ∈ Icc 1 n,
    1 ≤ (u j).natAbs ∧ (u j).natAbs ≤ b-1) (hj : 1 ≤ j) (hj' : j+1 ≤ n) :
    |(diffCoef b u j : ℝ)| ≤ 2*(b:ℝ)^2 := by
  have hu' (i) (hi : i ∈ Icc 1 n) : |(u i:ℝ)| ≤ b := by
    have : |u i| ≤ (b:ℤ) := by
      rw [← Int.natCast_natAbs];exact_mod_cast (hu i hi).2.trans (Nat.sub_le b 1)
    exact_mod_cast this
  unfold diffCoef
  push_cast
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg b : (0:ℝ) ≤ b)]
  have hb' : (2:ℝ) ≤ b := by exact_mod_cast hb
  nlinarith only [mul_le_mul_of_nonneg_left (hu' (j+1) (mem_Icc.mpr (by omega))) ((Nat.cast_nonneg b : (0:ℝ) ≤ b)),
    hu' j (mem_Icc.mpr (by omega)),mul_le_mul_of_nonneg_right hb' (Nat.cast_nonneg b),(Nat.cast_nonneg b : (0:ℝ) ≤ b)]

lemma radix_le (hb : 2 ≤ b) :
    2*(b:ℝ)^2 ≤ radix b ∧ (b:ℝ)*(2*(b:ℝ)^2) ≤ radix b ∧ (radix b:ℝ) ≤ space b := by
  have hh : (2:ℝ) ≤ b := by exact_mod_cast hb
  have h : 1 ≤ (radix b:ℝ) := by unfold radix;push_cast;linarith [show (0:ℝ) ≤ b^3 by positivity]
  refine ⟨?_,?_,?_⟩
  · unfold radix;push_cast
    nlinarith [mul_le_mul_of_nonneg_right hh (sq_nonneg (b:ℝ))]
  · unfold radix;push_cast;linarith
  · unfold space;push_cast;nlinarith

lemma initial {x : ℝ} (hb : 2 ≤ b) (hu : ∀ j ∈ Icc 1 n,
    1 ≤ (u j).natAbs ∧ (u j).natAbs ≤ b-1) (hx : x ∈ Set.Icc (0:ℝ) 1) :
    |(enc b n u x).1| ≤ (space b:ℤ) := by
  dsimp only [enc]
  split
  next hn =>
    have he := err_half b u 1 x
    rw [err,digit_diff,pow_one] at he
    have hs := (abs_sub_abs_le_abs_sub _ _).trans he
    rw [abs_mul,abs_mul,abs_of_nonneg hx.1,abs_of_nonneg (Nat.cast_nonneg b : (0:ℝ) ≤ b)] at hs
    have hh := mul_le_of_le_one_right
      (show 0 ≤ |(diffCoef b u 1:ℝ)| *(b:ℝ) by positivity) hx.2
    have hu' := coef_size hb hu (by decide : 1 ≤ 1) hn
    have h1 : |(mark b u 1 x:ℝ)| ≤ (radix b:ℝ) := by
      unfold radix
      push_cast
      linarith only [hs,hh,mul_le_mul_of_nonneg_right hu' (Nat.cast_nonneg b)]
    exact_mod_cast h1.trans (radix_le hb).2.2
  next => simp

end
end SpHG

namespace SpHG
open Finset SpBW
open scoped Classical
noncomputable section

variable {b n : ℕ} {u : ℕ → ℤ}

lemma error_pair (hb : 2 ≤ b) (hu : ∀ j ∈ Icc 1 n,
    1 ≤ (u j).natAbs ∧ (u j).natAbs ≤ b-1) (x : ℝ)
    (i : Fin n) (hi : 1 ≤ i.val ∧ i.val + 2 ≤ n) :
    |((enc b n u x).2 i:ℝ)| ≤ (radix b:ℝ) *
      (|err b u (i.val+1) x| + |err b u i.val x|) := by
  let j := i.val
  have hc := coef_size hb hu hi.1 (by omega)
  have hc' := coef_size hb hu (show 1 ≤ i.val+1 by omega) (by omega)
  have hr : |(diffCoef b u j : ℝ)| ≤ radix b := hc.trans (radix_le hb).1
  have hr' : |(b:ℝ)*(diffCoef b u (j+1) : ℝ)| ≤ radix b := by
    rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg b : (0:ℝ) ≤ b)]
    exact (mul_le_mul_of_nonneg_left hc' (Nat.cast_nonneg _)).trans (radix_le hb).2.1
  have he : ((enc b n u x).2 i:ℝ) = (diffCoef b u j:ℝ) * err b u (j+1) x -
      (b:ℝ) * (diffCoef b u (j+1):ℝ) * err b u j x := by
    dsimp only [enc,err,j]
    rw [ite_eq_left hi,digit_diff,digit_diff,pow_succ]
    push_cast;ring
  rw [he,mul_add]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_mul ((b:ℝ)*_)]
  exact add_le_add (mul_le_mul_of_nonneg_right hr (abs_nonneg _))
    (mul_le_mul_of_nonneg_right hr' (abs_nonneg _))

lemma symbol_size (hb : 2 ≤ b) (hu : ∀ j ∈ Icc 1 n,
    1 ≤ (u j).natAbs ∧ (u j).natAbs ≤ b-1) (x : ℝ)
    (i : Fin n) : |(enc b n u x).2 i| ≤ (space b:ℤ) := by
  by_cases hi : 1 ≤ i.val ∧ i.val + 2 ≤ n
  · have h : |((enc b n u x).2 i:ℝ)| ≤ space b := by
      refine (error_pair hb hu x i hi).trans (le_trans ?_ (radix_le hb).2.2)
      apply mul_le_of_le_one_right (Nat.cast_nonneg _)
      linarith only [err_half b u (i.val+1) x,err_half b u i.val x]
    exact_mod_cast h
  simp [enc,hi]

lemma tax {a c d r : ℝ} (hr : 0 ≤ r) (h : 1 ≤ r*((a+c)+(c+d))) :
    1 ≤ 8*r^2*(a^2+c^2+d^2) := by
  have hu : ((a+c)+(c+d))^2 ≤ 8*(a^2+c^2+d^2) := by
    nlinarith only [sq_nonneg (a-c),sq_nonneg (c-d),sq_nonneg (a-d),sq_nonneg a,sq_nonneg d]
  have hx := mul_le_mul_of_nonneg_left hu (sq_nonneg r)
  have ht := pow_le_pow_left₀ (by norm_num) h 2
  rw [mul_pow,one_pow] at ht
  linarith only [ht,hx]

end
end SpHG
