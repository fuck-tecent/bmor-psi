import Conjectures.Goldbach.ChowlaLiouvilleUniformShifts.CuLongMajorAux

/-!
Adapted from Goldbach-Proofs contributors, Apache-2.0,
ChowlaTypicalLiouvilleCancellation.lean, ChowlaMajor.major_arc_chowla_bound.
In this range the lower bound for the physical scale belongs to X,
while the positive shift can be as small as one.
-/

noncomputable section
open Finset Filter
open scoped BigOperators Classical
namespace CU.ShortMajor

structure Limits (ε A C L : ℝ) : Prop where
  one : 1 ≤ L
  coeff : C ≤ L^2
  half : L^(3/5:ℝ) ≤ L/2
  prime : 64 * L^(3*A+1) ≤ Real.exp (L^(ε/8))
  column : L^A ≤ Real.exp (L/100)

lemma eventually_limits {ε : ℝ} (he : 0 < ε) (A C : ℝ) :
    ∀ᶠ H : ℕ in atTop, Limits ε A C (Real.log H) := by
  obtain ⟨L₁,_,h₁⟩ := Long.exp_rpow_beats_poly_maj (C := 64) (α := 3*A+1)
    (c := 1) (β := ε/8) zero_lt_one (by linarith)
  obtain ⟨L₂,_,h₂⟩ := Long.exp_rpow_beats_poly_maj (C := 1) (α := A)
    (c := 1/100) (β := 1) (by norm_num) zero_lt_one
  have ht := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  apply ht.eventually
  filter_upwards [eventually_ge_atTop 1, eventually_ge_atTop C,
    eventually_ge_atTop L₁, eventually_ge_atTop L₂,
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 2/5)).eventually_ge_atTop 2]
    with L hL hC hl₁ hl₂ hp
  have hL₀ : 0 < L := zero_lt_one.trans_le hL
  refine ⟨hL,hC.trans (le_self_pow₀ hL (by decide : (2:ℕ) ≠ 0)),?_,?_,?_⟩
  · have hmul := mul_le_mul_of_nonneg_left hp (Real.rpow_nonneg hL₀.le (3/5:ℝ))
    rw [← Real.rpow_add hL₀, show (3/5:ℝ) + 2/5 = 1 by norm_num, Real.rpow_one] at hmul
    linarith
  · simpa only [one_mul] using h₁ L hl₁
  · simpa only [Real.rpow_one,one_mul,one_div_mul_eq_div] using h₂ L hl₂

variable {L ε A C : ℝ}

lemma Limits.x_lower (hl : Limits ε A C L) {X : ℝ}
    (hx : Real.exp L * Real.exp (-(L^(3/5:ℝ))) ≤ X) :
    Real.exp (L/100) ≤ X^(1/50:ℝ) := by
  have hhalf : Real.exp (L/2) ≤ X := by
    rw [← Real.exp_add] at hx
    exact (Real.exp_le_exp.mpr (by linarith [hl.half])).trans hx
  refine le_trans ?_ (Real.rpow_le_rpow (Real.exp_nonneg _) hhalf
    (by norm_num : (0:ℝ) ≤ 1/50))
  rw [← Real.exp_mul]
  exact le_of_eq (congrArg Real.exp (by ring))

lemma Limits.z_bounds (hl : Limits ε A C L) (he : ε < 1) (ha : 1 ≤ A) :
    8 ≤ ⌊Real.exp (L^(1/2-ε/16))⌋₊ ∧ L^A < Real.exp (L^(ε/8)) ∧
      Real.exp (L^(ε/8)) ≤ Real.exp (L^(1/2-ε/16)) := by
  have hZ := Real.exp_le_exp.mpr (Real.rpow_le_rpow_of_exponent_le hl.one
    (by linarith : ε/8 ≤ 1/2-ε/16))
  have ha₁ := Real.one_le_rpow hl.one (by linarith : 0 ≤ A)
  have hr := Real.rpow_le_rpow_of_exponent_le hl.one (by linarith : A ≤ 3*A+1)
  exact ⟨Nat.le_floor (by push_cast; linarith [hl.prime]),
    by linarith [hl.prime],hZ⟩

lemma coprime_m {q h Z m : ℕ} (hq : 1 ≤ q) (hqZ : q ≤ Z)
    (hm : 0 < m) (hmh : m.Coprime h) (hweight : GoldbachQuasiRh.q25 Z m ≠ 0) :
    m.Coprime (q*h) := by
  refine Nat.Coprime.mul_right ?_ hmh
  rw [Nat.coprime_iff_gcd_eq_one]
  by_contra hne
  obtain ⟨p,hp,hdiv⟩ := Nat.exists_prime_and_dvd hne
  have hpm : p ∣ m := hdiv.trans (Nat.gcd_dvd_left _ _)
  have hpq : p ∣ q := hdiv.trans (Nat.gcd_dvd_right _ _)
  have hrough : ∀ r ∈ m.primeFactors, Z < r := by
    unfold GoldbachQuasiRh.q25 at hweight
    split_ifs at hweight with hh
    · exact hh
    · exact absurd rfl hweight
  exact (hrough p (Nat.mem_primeFactors.mpr ⟨hp,hpm,hm.ne'⟩)).not_ge
    ((Nat.le_of_dvd hq hpq).trans hqZ)

lemma pay {D V Y X T R : ℝ} (hl : Limits ε A C L)
    (hv : 0 < V) (hy : 0 < Y) (hr : 1 ≤ R) (ht : 0 ≤ T) (htx : T ≤ X) :
    V^(-2:ℝ) * Y⁻¹ * C * (L^A)^8 *
      ((Y*V)^2 * T * L^(-(D+8*A+2)) * R) / R ≤ X * Y * L^(-D) := by
  have hl₀ := zero_lt_one.trans_le hl.one
  have hr₀ := zero_lt_one.trans_le hr
  have hv₂ : V^(-2:ℝ) * V^2 = 1 := by
    rw [show (-2:ℝ) = -((2:ℕ):ℝ) by norm_num, Real.rpow_neg hv.le,
      Real.rpow_natCast, inv_mul_cancel₀ (pow_ne_zero 2 hv.ne')]
  have hp : (L^A)^8 * L^2 * L^(-(D+8*A+2)) = L^(-D) := by
    rw [← Real.rpow_natCast (L^A), ← Real.rpow_mul hl₀.le, ← Real.rpow_natCast L 2,
      ← Real.rpow_add hl₀, ← Real.rpow_add hl₀]
    congr 1
    push_cast
    ring
  rw [← mul_assoc, mul_div_cancel_right₀ _ hr₀.ne']
  calc
    _ ≤ V^(-2:ℝ) * Y⁻¹ * L^2 * (L^A)^8 *
        ((Y*V)^2 * X * L^(-(D+8*A+2))) := by gcongr; exact hl.coeff
    _ = (V^(-2:ℝ) * V^2) * (Y⁻¹ * Y^2) * X *
        ((L^A)^8 * L^2 * L^(-(D+8*A+2))) := by ring
    _ = _ := by rw [hp,hv₂,sq,inv_mul_cancel_left₀ hy.ne']; ring

end CU.ShortMajor
end
