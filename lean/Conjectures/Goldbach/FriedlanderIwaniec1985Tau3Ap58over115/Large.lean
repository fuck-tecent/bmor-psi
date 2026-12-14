import Conjectures.Goldbach.FriedlanderIwaniec1985Tau3Ap58over115.LargeFourier

/-!
Box estimate E₃ of Heath-Brown, *The divisor function d₃(n) in arithmetic
progressions*, Acta Arith. 47 (1986), §6. The estimate here allows arbitrary
endpoints of the third interval and only requires U,V ≤ q for the two
short intervals.
-/

noncomputable section
open Finset

namespace Dwork.Tau
namespace Recip

def shape (q U V : ℕ) : ℝ :=
  (V : ℝ) ^ (3 / 4 : ℝ) * (U : ℝ) ^ (1 / 2 : ℝ) * (q : ℝ) ^ (1 / 4 : ℝ) *
    (1 + (U : ℝ) ^ (3 / 8 : ℝ) * (q : ℝ) ^ (-1 / 8 : ℝ))

lemma shape_nonneg (q U V : ℕ) : 0 ≤ shape q U V := by
  unfold shape
  positivity

private lemma scale_eq {q : ℕ} [NeZero q] (U : ℕ) :
    scale q U = ((U : ℝ) ^ (3 / 8 : ℝ) * (q : ℝ) ^ (-1 / 8 : ℝ)) ^ 4 := by
  have hq : 0 < (q : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  rw [mul_pow, ← Real.rpow_mul_natCast (by positivity : 0 ≤ (U : ℝ)),
    ← Real.rpow_mul_natCast hq.le, show (3 / 8 : ℝ) * (↑(4 : ℕ) : ℝ) = 1 + 1 / 2 by norm_num,
    show (-1 / 8 : ℝ) * (↑(4 : ℕ) : ℝ) = 1 / 2 - 1 by norm_num,
    Real.rpow_add_of_nonneg (by positivity) (by norm_num) (by norm_num),
    Real.rpow_sub hq, Real.rpow_one, Real.rpow_one, scale, rad, Real.sqrt_mul hq.le,
    Real.sqrt_eq_rpow, Real.sqrt_eq_rpow]
  ring

private lemma one_plus_four {x : ℝ} (hx : 0 ≤ x) : 1 + x ^ 4 ≤ (1 + x) ^ 4 := by
  linarith only [show 0 ≤ 4 * x + 6 * x ^ 2 + 4 * x ^ 3 by positivity]

lemma shape_four {q : ℕ} [NeZero q] (U V : ℕ) :
    (V : ℝ) ^ 3 * q * (U : ℝ) ^ 2 * (1 + scale q U) ≤ shape q U V ^ 4 := by
  have hv : ((V : ℝ) ^ (3 / 4 : ℝ)) ^ 4 = (V : ℝ) ^ 3 := by
    rw [← Real.rpow_mul_natCast (by positivity), ← Real.rpow_natCast V 3]
    norm_num
  have hu : ((U : ℝ) ^ (1 / 2 : ℝ)) ^ 4 = (U : ℝ) ^ 2 := by
    rw [← Real.rpow_mul_natCast (by positivity), ← Real.rpow_natCast U 2]
    norm_num
  have hq : ((q : ℝ) ^ (1 / 4 : ℝ)) ^ 4 = (q : ℝ) := by
    rw [← Real.rpow_mul_natCast (by positivity)]
    norm_num
  rw [shape, mul_pow, mul_pow, mul_pow, hv, hu, hq, scale_eq]
  rw [show (V : ℝ) ^ 3 * q * (U : ℝ) ^ 2 = (V : ℝ) ^ 3 * U ^ 2 * q by ring]
  exact mul_le_mul_of_nonneg_left (one_plus_four (by positivity)) (by positivity)

private lemma le_four {x : ℝ} (h : 1 ≤ x) : x ≤ x ^ 4 := by
  simpa using pow_le_pow_right₀ h (by decide : (1 : ℕ) ≤ 4)

variable {q u U v V a : ℕ} [NeZero q]

theorem block_bound {D : ℝ} (hV : V ≤ q) (ha : a.Coprime q) (hD : 1 ≤ D)
    (h4 : (∑ k : ZMod q, ‖invK u U k‖ ^ 4) ≤ D * q * (U : ℝ) ^ 2 * (1 + scale q U))
    (t : ZMod q) :
    ‖block u U v V a t‖ ≤ (t.val.gcd q : ℝ) * D * shape q U V := by
  have hd : 1 ≤ (t.val.gcd q : ℝ) := by
    exact_mod_cast Nat.gcd_pos_of_pos_right _ (Nat.pos_of_ne_zero (NeZero.ne q))
  have hs := shape_nonneg q U V
  have hB := scale_nonneg q U
  apply (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) (by decide : (4 : ℕ) ≠ 0)).mp
  calc
    _ ≤ _ := block_four u U hV ha t
    _ ≤ (V : ℝ) ^ 3 * ((t.val.gcd q : ℝ) * (D * q * U ^ 2 * (1 + scale q U))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h4 (by positivity)) (by positivity)
    _ = ((t.val.gcd q : ℝ) * D) * ((V : ℝ) ^ 3 * q * U ^ 2 * (1 + scale q U)) := by ring
    _ ≤ ((t.val.gcd q : ℝ) * D) ^ 4 * (shape q U V) ^ 4 :=
      mul_le_mul (le_four (one_le_mul_of_one_le_of_one_le hd hD)) (shape_four U V)
        (by positivity) (by positivity)
    _ = _ := (mul_pow _ _ _).symm

end Recip
open Recip

/-- E₃ in the full range needed by the reciprocal argument. -/
theorem large_general (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ X q u U v V w W : ℕ, ∀ [NeZero q],
      2 ≤ X → q ≤ X → u < U → U ≤ q → V ≤ q →
      ∀ a b : ℕ, a.Coprime q → b.Coprime q →
        |N q a (Ioc u U) (Ioc v V) (Ioc w W) - N q b (Ioc u U) (Ioc v V) (Ioc w W)| ≤
          C * (X : ℝ) ^ ε * shape q U V := by
  have hδ : 0 < ε / 2 := by positivity
  obtain ⟨M,hM,h4⟩ := fourth_bound _ hδ
  obtain ⟨A,hA,hcoef⟩ := sum_norm_coef_gcd _ hδ
  refine ⟨2 * M * A, by positivity, ?_⟩
  intro X q u U v V w W _ hX hqX hu hU hV a b ha hb
  let D := M * (X : ℝ) ^ (ε / 2)
  have hx : 1 ≤ (X : ℝ) := by exact_mod_cast (show 1 ≤ X by omega)
  have hq : 0 < (q : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hD : 1 ≤ D := one_le_mul_of_one_le_of_one_le hM (Real.one_le_rpow hx hδ.le)
  have h4' := h4 X q u U hX hqX hu hU
  have hs := shape_nonneg q U V
  have hfreq (t : ZMod q) :
      ‖block u U v V a t‖ + ‖block u U v V b t‖ ≤
      (t.val.gcd q : ℝ) * (2 * D * shape q U V) := by
    refine (add_le_add (block_bound hV ha hD h4' t)
      (block_bound hV hb hD h4' t)).trans_eq ?_
    ring
  have hcoef' : (∑ t ∈ (univ : Finset (ZMod q)).erase 0,
      ‖coef (Ioc w W) t‖ * (t.val.gcd q : ℝ)) ≤ A * (X : ℝ) ^ (ε / 2) * q := by
    exact (hcoef q w W).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity)
        (by exact_mod_cast hqX) hδ.le) (by positivity)) hq.le)
  calc
    _ ≤ _ := abs_N_sub_le u U v V (Ioc w W) ha hb
    _ ≤ (q : ℝ)⁻¹ * ((∑ t ∈ (univ : Finset (ZMod q)).erase 0,
        ‖coef (Ioc w W) t‖ * (t.val.gcd q : ℝ)) * (2 * D * shape q U V)) := by
      rw [sum_mul]
      refine mul_le_mul_of_nonneg_left (sum_le_sum fun t _ => ?_) (by positivity)
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (hfreq t) (norm_nonneg _)
    _ ≤ (q : ℝ)⁻¹ * (A * (X : ℝ) ^ (ε / 2) * q * (2 * D * shape q U V)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcoef'
        (by positivity)) (by positivity)
    _ = _ := by
      have he : (X : ℝ) ^ ε = (X : ℝ) ^ (ε / 2) * (X : ℝ) ^ (ε / 2) := by
        rw [← Real.rpow_add (by positivity), add_halves]
      rw [he]
      unfold D
      field_simp

theorem large : Large := by
  intro ε hε
  obtain ⟨C,hC,h⟩ := large_general ε hε
  refine ⟨C,hC,?_⟩
  intro X q u U v V w W hX hq hqX hu _ _ hUV _ _ _ hv _ hlo a b ha hb
  have : NeZero q := ⟨by omega⟩
  have hx : 1 ≤ (X : ℝ) := by exact_mod_cast (show 1 ≤ X by omega)
  have hvq : V ≤ q := by
    exact_mod_cast hv.trans ((Real.rpow_le_rpow_of_exponent_le hx
      (by norm_num : (29 / 100 : ℝ) ≤ 30 / 100)).trans hlo)
  exact h X q u U v V w W hX hqX hu (hUV.trans hvq) hvq a b ha hb

end Dwork.Tau
