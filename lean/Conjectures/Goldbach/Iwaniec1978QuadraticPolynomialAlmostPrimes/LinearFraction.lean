import Mathlib
import Conjectures.SieveParity.KloostermanGeneralWeilBound
import Conjectures.Goldbach.Iwaniec1978QuadraticPolynomialAlmostPrimes.QuadArith
import Conjectures.Goldbach.Iwaniec1978QuadraticPolynomialAlmostPrimes.QuadForms

/-!
# Linear-Fraction Kloosterman Sums and Phase Cancellation

This module wraps the composite-modulus 1D Weil bound from
`Conjectures.SieveParity.KloostermanGeneralWeilBound` into:
1. Signed / shifted / punctured 1D Kloosterman sum bounds,
2. CRT factorization of complete periodic sums modulo coprime moduli,
3. The exact quadratic-root linear-fraction phase identity (`m' = g.a * m`, `T = δ + s * k`),
4. Discrete Fourier completion and Abel summation for incomplete periodic sums.
-/

noncomputable section

open Finset Complex Real
open scoped BigOperators Classical

namespace Iwaniec1978

/-- Standard additive character `e(t) = exp(2 π i t)`. -/
def e (t : ℝ) : ℂ :=
  Complex.exp ((2 * (Real.pi : ℂ) * Complex.I) * (t : ℂ))

lemma e_zero : e 0 = 1 := by
  simp [e]

lemma e_add (x y : ℝ) : e (x + y) = e x * e y := by
  unfold e
  push_cast
  rw [mul_add, Complex.exp_add]

lemma e_neg (x : ℝ) : e (-x) = (e x)⁻¹ := by
  unfold e
  push_cast
  rw [mul_neg, Complex.exp_neg]

lemma e_sub (x y : ℝ) : e (x - y) = e x * e (-y) := by
  rw [sub_eq_add_neg, e_add]

lemma norm_e (t : ℝ) : ‖e t‖ = 1 := by
  unfold e
  have h : (2 * (Real.pi : ℂ) * Complex.I) * (t : ℂ) = ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

lemma star_e (t : ℝ) : star (e t) = e (-t) := by
  unfold e
  have h1 : (2 * (Real.pi : ℂ) * Complex.I) * (t : ℂ) = ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  have h2 : (2 * (Real.pi : ℂ) * Complex.I) * ((-t : ℝ) : ℂ) =
      (-((2 * Real.pi * t : ℝ) : ℂ)) * Complex.I := by
    push_cast; ring
  rw [h1, h2]
  change (starRingEnd ℂ) (Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I)) = _
  rw [← Complex.exp_conj]
  congr 1
  simp [map_ofNat, Complex.conj_ofReal]

lemma e_int (k : ℤ) : e (k : ℝ) = 1 := by
  unfold e
  rw [Complex.ofReal_intCast]
  have h : (2 * (Real.pi : ℂ) * Complex.I) * (k : ℂ) = (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
    ring
  rw [h, Complex.exp_int_mul_two_pi_mul_I]

lemma e_add_int (t : ℝ) (k : ℤ) : e (t + (k : ℝ)) = e t := by
  rw [e_add, e_int, mul_one]

lemma e_div_eq_of_modEq {q : ℕ} (hq : 0 < q) {a b : ℤ} (h : a ≡ b [ZMOD (q : ℤ)]) :
    e ((a : ℝ) / (q : ℝ)) = e ((b : ℝ) / (q : ℝ)) := by
  rcases Int.modEq_iff_dvd.mp h with ⟨k, hk⟩
  have ha : (a : ℝ) = (b : ℝ) - (q : ℝ) * (k : ℝ) := by
    have : a = b - (q : ℤ) * k := by linarith
    exact_mod_cast this
  have hqR : (q : ℝ) ≠ 0 := by positivity
  have hdiv : (a : ℝ) / (q : ℝ) = (b : ℝ) / (q : ℝ) + ((-k : ℤ) : ℝ) := by
    rw [ha]; push_cast; field_simp; ring
  rw [hdiv, e_add_int]

lemma norm_e_sub_e_le (x y : ℝ) : ‖e x - e y‖ ≤ 2 * Real.pi * |x - y| := by
  have hfact : e x - e y = e y * (e (x - y) - 1) := by
    rw [e_sub, e_neg]
    have hne : e y ≠ 0 := by
      intro h0
      have := norm_e y
      rw [h0, norm_zero] at this
      norm_num at this
    field_simp
  rw [hfact, norm_mul, norm_e, one_mul]
  set θ : ℝ := Real.pi * (x - y)
  have h1 : e (x - y) - 1 = e ((x - y) / 2) * (e ((x - y) / 2) - e (-((x - y) / 2))) := by
    rw [mul_sub, ← e_add, ← e_add]
    have ha : (x - y) / 2 + (x - y) / 2 = x - y := by ring
    have hb : (x - y) / 2 + -((x - y) / 2) = 0 := by ring
    rw [ha, hb, e_zero]
  rw [h1, norm_mul, norm_e, one_mul]
  have h2 : e ((x - y) / 2) - e (-((x - y) / 2)) = 2 * Complex.I * (Real.sin θ : ℂ) := by
    unfold e
    have hL : (2 * (Real.pi : ℂ) * Complex.I) * (((x - y) / 2 : ℝ) : ℂ) = (θ : ℂ) * Complex.I := by
      dsimp only [θ]; push_cast; ring
    have hR : (2 * (Real.pi : ℂ) * Complex.I) * ((-((x - y) / 2) : ℝ) : ℂ) = (-(θ : ℂ)) * Complex.I := by
      dsimp only [θ]; push_cast; ring
    rw [hL, hR, Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]
    have hsin : Complex.sin (θ : ℂ) = (Real.sin θ : ℂ) := (Complex.ofReal_sin θ).symm
    rw [hsin]; ring
  rw [h2, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one, Complex.norm_real,
    Real.norm_eq_abs]
  have hsin_le : |Real.sin θ| ≤ |θ| := Real.abs_sin_le_abs
  have hθ_abs : |θ| = Real.pi * |x - y| := by
    dsimp only [θ]; rw [abs_mul, abs_of_pos Real.pi_pos]
  linarith

private lemma gcd_gcd_eq_gcd_gcd (a b q : ℕ) :
    Nat.gcd (Nat.gcd a b) q = Nat.gcd (Nat.gcd a q) (Nat.gcd b q) := by
  refine Nat.dvd_antisymm ?_ ?_
  · refine Nat.dvd_gcd (Nat.dvd_gcd ?_ (Nat.gcd_dvd_right _ _))
      (Nat.dvd_gcd ?_ (Nat.gcd_dvd_right _ _))
    · exact dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _)
    · exact dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
  · refine Nat.dvd_gcd (Nat.dvd_gcd ?_ ?_) ?_
    · exact dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _)
    · exact dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)
    · exact dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)

private lemma isUnit_intCast_zmod_iff {q : ℕ} [NeZero q] (x : ℤ) :
    IsUnit (x : ZMod q) ↔ Nat.Coprime x.natAbs q := by
  rw [← ZMod.isUnit_iff_coprime]
  rcases Int.natAbs_eq x with hx | hx
  · have hcast : (x : ZMod q) = (x.natAbs : ZMod q) := by
      have := congrArg (Int.cast (R := ZMod q)) hx
      simpa using this
    rw [hcast]
  · have hcast : (x : ZMod q) = -(x.natAbs : ZMod q) := by
      have := congrArg (Int.cast (R := ZMod q)) hx
      simpa using this
    rw [hcast]
    exact ⟨fun h => by simpa using h.neg, fun h => h.neg⟩

private lemma coprime_natAbs_iff_of_modEq {q : ℕ} (hq : 0 < q) {x y : ℤ}
    (h : x ≡ y [ZMOD (q : ℤ)]) :
    Nat.Coprime x.natAbs q ↔ Nat.Coprime y.natAbs q := by
  have : NeZero q := ⟨hq.ne'⟩
  have hZ : (x : ZMod q) = (y : ZMod q) := (ZMod.intCast_eq_intCast_iff x y q).mpr h
  rw [← isUnit_intCast_zmod_iff, ← isUnit_intCast_zmod_iff, hZ]

private lemma zmod_inv_eq_unit_inv {q : ℕ} [NeZero q] (u : (ZMod q)ˣ) :
    ((u : ZMod q)⁻¹ : ZMod q) = ((u⁻¹ : (ZMod q)ˣ) : ZMod q) := by
  have h1 : (u : ZMod q) * (u : ZMod q)⁻¹ = 1 := ZMod.mul_inv_of_unit _ u.isUnit
  have h2 : ((u⁻¹ : (ZMod q)ˣ) : ZMod q) * (u : ZMod q) = 1 := by
    exact_mod_cast u.inv_mul
  calc (u : ZMod q)⁻¹ = 1 * (u : ZMod q)⁻¹ := (one_mul _).symm
    _ = (((u⁻¹ : (ZMod q)ˣ) : ZMod q) * (u : ZMod q)) * (u : ZMod q)⁻¹ := by rw [h2]
    _ = ((u⁻¹ : (ZMod q)ˣ) : ZMod q) * ((u : ZMod q) * (u : ZMod q)⁻¹) := by ring
    _ = ((u⁻¹ : (ZMod q)ˣ) : ZMod q) := by rw [h1, mul_one]

/-- Canonical modular inverse representative in `[0, q)` of `x : ℤ` modulo `q : ℕ`. -/
def invMod (q : ℕ) (x : ℤ) : ℤ :=
  (((x : ZMod q)⁻¹).val : ℤ)

lemma invMod_eq_of_modEq {q : ℕ} {x y : ℤ} (h : x ≡ y [ZMOD (q : ℤ)]) :
    invMod q x = invMod q y := by
  unfold invMod
  have hZ : (x : ZMod q) = (y : ZMod q) := (ZMod.intCast_eq_intCast_iff x y q).mpr h
  rw [hZ]

lemma invMod_mul_modEq {q : ℕ} (hq : 0 < q) {x : ℤ} (hcop : Nat.Coprime x.natAbs q) :
    x * invMod q x ≡ 1 [ZMOD (q : ℤ)] := by
  have : NeZero q := ⟨hq.ne'⟩
  have hunit : IsUnit (x : ZMod q) := (isUnit_intCast_zmod_iff x).mpr hcop
  have hmulZ : (x : ZMod q) * (x : ZMod q)⁻¹ = 1 := ZMod.mul_inv_of_unit _ hunit
  have hval : ((invMod q x : ℤ) : ZMod q) = (x : ZMod q)⁻¹ := by
    unfold invMod
    rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  refine (ZMod.intCast_eq_intCast_iff _ _ q).mp ?_
  push_cast
  rw [hval, hmulZ]

lemma invMod_mul_right_modEq {q : ℕ} (hq : 0 < q) {x : ℤ} (hcop : Nat.Coprime x.natAbs q) :
    invMod q x * x ≡ 1 [ZMOD (q : ℤ)] := by
  rw [mul_comm]; exact invMod_mul_modEq hq hcop

lemma invMod_coprime {q : ℕ} (hq : 0 < q) {x : ℤ} (hcop : Nat.Coprime x.natAbs q) :
    Nat.Coprime (invMod q x).natAbs q := by
  have : NeZero q := ⟨hq.ne'⟩
  have hmul := invMod_mul_right_modEq hq hcop
  have hZ : ((invMod q x : ℤ) : ZMod q) * (x : ZMod q) = 1 := by
    have := (ZMod.intCast_eq_intCast_iff _ _ q).mpr hmul
    simpa using this
  exact (isUnit_intCast_zmod_iff (invMod q x)).mp (isUnit_iff_exists_inv.mpr ⟨(x : ZMod q), hZ⟩)

/-- Signed 1D Kloosterman sum modulo `q ≥ 1`. -/
def klSum (q : ℕ) [NeZero q] (a b : ℤ) : ℂ :=
  ∑ x : (ZMod q)ˣ,
    e (((a * ((x : ZMod q).val : ℤ) + b * (((x⁻¹ : (ZMod q)ˣ) : ZMod q).val : ℤ)) : ℝ) / (q : ℝ))

/-- All-modulus 1D Weil bound for signed integer frequencies `a, b : ℤ`, directly derived from
`Conjectures.SieveParity.KloostermanGeneralWeilBound`. -/
theorem klSum_weil (q : ℕ) (hq : 1 ≤ q) [NeZero q] (a b : ℤ) :
    ‖klSum q a b‖ ≤
      (q.divisors.card : ℝ) *
        Real.sqrt ((Nat.gcd (Nat.gcd a.natAbs b.natAbs) q : ℝ) * (q : ℝ)) := by
  have hq_pos : 0 < q := by omega
  have hqZ_pos : (0 : ℤ) < (q : ℤ) := by exact_mod_cast hq_pos
  let a' : ℕ := (a % (q : ℤ)).toNat
  let b' : ℕ := (b % (q : ℤ)).toNat
  have ha'_eq : (a' : ℤ) = a % (q : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg a hqZ_pos.ne')
  have hb'_eq : (b' : ℤ) = b % (q : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg b hqZ_pos.ne')
  have ha_mod : a ≡ (a' : ℤ) [ZMOD (q : ℤ)] := by rw [ha'_eq]; exact (Int.mod_modEq a (q : ℤ)).symm
  have hb_mod : b ≡ (b' : ℤ) [ZMOD (q : ℤ)] := by rw [hb'_eq]; exact (Int.mod_modEq b (q : ℤ)).symm
  have hkl_eq : klSum q a b =
      ∑ x : (ZMod q)ˣ,
        Complex.exp ((2 * (Real.pi : ℂ) * Complex.I) *
          (((a' * (x : ZMod q).val + b' * ((x⁻¹ : (ZMod q)ˣ) : ZMod q).val : ℕ) : ℂ) / (q : ℂ))) := by
    unfold klSum
    refine Finset.sum_congr rfl fun x _ => ?_
    have hmod : a * ((x : ZMod q).val : ℤ) + b * (((x⁻¹ : (ZMod q)ˣ) : ZMod q).val : ℤ) ≡
        ((a' * (x : ZMod q).val + b' * ((x⁻¹ : (ZMod q)ˣ) : ZMod q).val : ℕ) : ℤ) [ZMOD (q : ℤ)] := by
      push_cast
      exact (ha_mod.mul_right _).add (hb_mod.mul_right _)
    have h1 := e_div_eq_of_modEq hq_pos hmod
    have hL : (((a * ((x : ZMod q).val : ℤ) + b * (((x⁻¹ : (ZMod q)ˣ) : ZMod q).val : ℤ)) : ℤ) : ℝ) / (q : ℝ) =
        ((a * ((x : ZMod q).val : ℤ) + b * (((x⁻¹ : (ZMod q)ˣ) : ZMod q).val : ℤ)) : ℝ) / (q : ℝ) := by
      push_cast; rfl
    rw [← hL, h1]
    unfold e
    push_cast
    rfl
  have hW := Conjectures.SieveParity.KloostermanGeneralWeilBound q a' b' hq
  dsimp only at hW
  split_ifs at hW with h0
  · exact absurd h0 (NeZero.ne q)
  rw [hkl_eq]
  have hgcd_eq : Nat.gcd (Nat.gcd a' b') q = Nat.gcd (Nat.gcd a.natAbs b.natAbs) q := by
    have hg1 : Nat.gcd a' q = Nat.gcd a.natAbs q := by
      have h1 : Nat.gcd a' q = Int.gcd (a' : ℤ) (q : ℤ) := by simp [Int.gcd]
      have h2 : Nat.gcd a.natAbs q = Int.gcd a (q : ℤ) := by simp [Int.gcd]
      have h3 : Int.gcd (a' : ℤ) (q : ℤ) = Int.gcd a (q : ℤ) := by
        rw [ha'_eq]; exact Int.gcd_emod a (q : ℤ)
      exact h1.trans (h3.trans h2.symm)
    have hg2 : Nat.gcd b' q = Nat.gcd b.natAbs q := by
      have h1 : Nat.gcd b' q = Int.gcd (b' : ℤ) (q : ℤ) := by simp [Int.gcd]
      have h2 : Nat.gcd b.natAbs q = Int.gcd b (q : ℤ) := by simp [Int.gcd]
      have h3 : Int.gcd (b' : ℤ) (q : ℤ) = Int.gcd b (q : ℤ) := by
        rw [hb'_eq]; exact Int.gcd_emod b (q : ℤ)
      exact h1.trans (h3.trans h2.symm)
    rw [gcd_gcd_eq_gcd_gcd, hg1, hg2, ← gcd_gcd_eq_gcd_gcd]
  rw [← hgcd_eq]
  exact hW

/-- Shifted and linearly scaled 1D Kloosterman sum bound modulo `q ≥ 1`. -/
theorem shifted_kloosterman_weil (q : ℕ) (hq : 1 ≤ q) {c : ℤ} (hc : Nat.Coprime c.natAbs q)
    (d k lam : ℤ) :
    ‖∑ r ∈ (Finset.range q).filter (fun r : ℕ => Nat.Coprime (c * (r : ℤ) + d).natAbs q),
        e (((k * (r : ℤ) + lam * invMod q (c * (r : ℤ) + d)) : ℝ) / (q : ℝ))‖ ≤
      (q.divisors.card : ℝ) *
        Real.sqrt ((Nat.gcd (Nat.gcd k.natAbs lam.natAbs) q : ℝ) * (q : ℝ)) := by
  have hq_pos : 0 < q := by omega
  have : NeZero q := ⟨hq_pos.ne'⟩
  let cinv : ℤ := invMod q c
  have hcinv_mul : c * cinv ≡ 1 [ZMOD (q : ℤ)] := invMod_mul_modEq hq_pos hc
  have hcinv_cop : Nat.Coprime cinv.natAbs q := invMod_coprime hq_pos hc
  let S : Finset ℕ := (Finset.range q).filter (fun r : ℕ => Nat.Coprime (c * (r : ℤ) + d).natAbs q)
  have hbij :
      ∑ r ∈ S, e (((k * (r : ℤ) + lam * invMod q (c * (r : ℤ) + d)) : ℝ) / (q : ℝ)) =
      e (((-k * cinv * d : ℤ) : ℝ) / (q : ℝ)) * klSum q (k * cinv) lam := by
    rw [klSum, Finset.mul_sum]
    refine Finset.sum_bij
      (fun r hr =>
        ZMod.unitOfCoprime (((c * (r : ℤ) + d : ℤ) : ZMod q).val) (by
          have hrc : Nat.Coprime (c * (r : ℤ) + d).natAbs q := (Finset.mem_filter.mp hr).2
          have hu : IsUnit ((c * (r : ℤ) + d : ℤ) : ZMod q) :=
            (isUnit_intCast_zmod_iff _).mpr hrc
          exact (ZMod.isUnit_iff_coprime _ q).mp (by rwa [ZMod.natCast_zmod_val])))
      (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
    · intro r₁ hr₁ r₂ hr₂ heq
      have h1 : ((c * (r₁ : ℤ) + d : ℤ) : ZMod q) = ((c * (r₂ : ℤ) + d : ℤ) : ZMod q) := by
        have hval := congrArg (fun u : (ZMod q)ˣ => (u : ZMod q)) heq
        simpa [ZMod.unitOfCoprime, ZMod.natCast_zmod_val] using hval
      have h2 : (c : ZMod q) * (r₁ : ZMod q) = (c : ZMod q) * (r₂ : ZMod q) := by
        push_cast at h1; linear_combination h1
      have hcinvZ : (cinv : ZMod q) * (c : ZMod q) = 1 := by
        have := (ZMod.intCast_eq_intCast_iff _ _ q).mpr hcinv_mul
        push_cast at this; linear_combination this
      have h3 : (r₁ : ZMod q) = (r₂ : ZMod q) := by
        calc (r₁ : ZMod q) = ((cinv : ZMod q) * (c : ZMod q)) * (r₁ : ZMod q) := by rw [hcinvZ, one_mul]
          _ = (cinv : ZMod q) * ((c : ZMod q) * (r₁ : ZMod q)) := by ring
          _ = (cinv : ZMod q) * ((c : ZMod q) * (r₂ : ZMod q)) := by rw [h2]
          _ = ((cinv : ZMod q) * (c : ZMod q)) * (r₂ : ZMod q) := by ring
          _ = (r₂ : ZMod q) := by rw [hcinvZ, one_mul]
      have hmod : r₁ ≡ r₂ [MOD q] := (ZMod.natCast_eq_natCast_iff r₁ r₂ q).mp h3
      rw [Nat.ModEq, Nat.mod_eq_of_lt (Finset.mem_range.mp (Finset.mem_filter.mp hr₁).1),
        Nat.mod_eq_of_lt (Finset.mem_range.mp (Finset.mem_filter.mp hr₂).1)] at hmod
      exact hmod
    · intro u _
      let rZ : ZMod q := (cinv : ZMod q) * ((u : ZMod q) - (d : ZMod q))
      have hcinvZ : (c : ZMod q) * (cinv : ZMod q) = 1 := by
        have := (ZMod.intCast_eq_intCast_iff _ _ q).mpr hcinv_mul
        simpa using this
      have hcr : ((c * (rZ.val : ℤ) + d : ℤ) : ZMod q) = (u : ZMod q) := by
        push_cast
        rw [ZMod.natCast_zmod_val]
        dsimp only [rZ]
        calc (c : ZMod q) * ((cinv : ZMod q) * ((u : ZMod q) - (d : ZMod q))) + (d : ZMod q)
            = ((c : ZMod q) * (cinv : ZMod q)) * ((u : ZMod q) - (d : ZMod q)) + (d : ZMod q) := by ring
          _ = (u : ZMod q) := by rw [hcinvZ]; ring
      have hcop_r : Nat.Coprime (c * (rZ.val : ℤ) + d).natAbs q :=
        (isUnit_intCast_zmod_iff _).mp (hcr ▸ u.isUnit)
      refine ⟨rZ.val, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (ZMod.val_lt rZ), hcop_r⟩, ?_⟩
      ext
      simp only [ZMod.coe_unitOfCoprime, ZMod.natCast_zmod_val]
      exact hcr
    · intro r hr
      set u : (ZMod q)ˣ := ZMod.unitOfCoprime (((c * (r : ℤ) + d : ℤ) : ZMod q).val) _
      have hu_eq : (u : ZMod q) = ((c * (r : ℤ) + d : ℤ) : ZMod q) := by
        simp [u, ZMod.coe_unitOfCoprime]
      have hinv_eq : (((u⁻¹ : (ZMod q)ˣ) : ZMod q).val : ℤ) = invMod q (c * (r : ℤ) + d) := by
        unfold invMod
        rw [← hu_eq, zmod_inv_eq_unit_inv]
      have hcinvZ : (cinv : ZMod q) * (c : ZMod q) = 1 := by
        have := (ZMod.intCast_eq_intCast_iff _ _ q).mpr hcinv_mul
        push_cast at this; linear_combination this
      have hr_mod : (r : ℤ) ≡ cinv * (((u : ZMod q).val : ℤ) - d) [ZMOD (q : ℤ)] := by
        refine (ZMod.intCast_eq_intCast_iff _ _ q).mp ?_
        push_cast
        rw [ZMod.natCast_zmod_val, hu_eq]
        push_cast
        calc (r : ZMod q) = ((cinv : ZMod q) * (c : ZMod q)) * (r : ZMod q) := by rw [hcinvZ, one_mul]
          _ = (cinv : ZMod q) * ((c : ZMod q) * (r : ZMod q) + (d : ZMod q) - (d : ZMod q)) := by ring
      have harg_mod :
          k * (r : ℤ) + lam * invMod q (c * (r : ℤ) + d) ≡
          (-k * cinv * d) +
            ((k * cinv) * ((u : ZMod q).val : ℤ) + lam * (((u⁻¹ : (ZMod q)ˣ) : ZMod q).val : ℤ))
          [ZMOD (q : ℤ)] := by
        rw [hinv_eq]
        have h1 := hr_mod.mul_left k
        have h2 : k * (cinv * (((u : ZMod q).val : ℤ) - d)) =
            (-k * cinv * d) + (k * cinv) * ((u : ZMod q).val : ℤ) := by ring
        rw [h2] at h1
        have h3 := h1.add_right (lam * invMod q (c * (r : ℤ) + d))
        rwa [add_assoc] at h3
      have heq := e_div_eq_of_modEq hq_pos harg_mod
      have hL : (((k * (r : ℤ) + lam * invMod q (c * (r : ℤ) + d)) : ℤ) : ℝ) / (q : ℝ) =
          ((k * (r : ℤ) + lam * invMod q (c * (r : ℤ) + d)) : ℝ) / (q : ℝ) := by push_cast; rfl
      rw [← hL, heq, ← e_add]
      congr 1
      push_cast
      ring
  rw [hbij, norm_mul, norm_e, one_mul]
  have hW := klSum_weil q hq (k * cinv) lam
  have hgcd_eq : Nat.gcd (Nat.gcd (k * cinv).natAbs lam.natAbs) q =
      Nat.gcd (Nat.gcd k.natAbs lam.natAbs) q := by
    have h1 : Nat.gcd (k.natAbs * cinv.natAbs) q = Nat.gcd k.natAbs q :=
      Nat.Coprime.gcd_mul_right_cancel k.natAbs hcinv_cop
    rw [Int.natAbs_mul, gcd_gcd_eq_gcd_gcd, h1, ← gcd_gcd_eq_gcd_gcd]
  rwa [hgcd_eq] at hW

/-- Punctured prime 1D Kloosterman sum bound: removing at most one extra residue class
`c r + d' ≡ 0 (mod p)` changes the Weil bound from `2 √(g p)` to `3 √(g p)`. -/
theorem punctured_prime_kloosterman_weil {p : ℕ} (hp : p.Prime) {c : ℤ}
    (hc : ¬(p ∣ c.natAbs)) (d d' k lam : ℤ) :
    ‖∑ r ∈ (Finset.range p).filter (fun r : ℕ => ¬((p : ℤ) ∣ c * (r : ℤ) + d) ∧
          ¬((p : ℤ) ∣ c * (r : ℤ) + d')),
        e (((k * (r : ℤ) + lam * invMod p (c * (r : ℤ) + d)) : ℝ) / (p : ℝ))‖ ≤
      3 * Real.sqrt ((Nat.gcd (Nat.gcd k.natAbs lam.natAbs) p : ℝ) * (p : ℝ)) := by
  have hcop_c : Nat.Coprime c.natAbs p := (hp.coprime_iff_not_dvd.mpr hc).symm
  have hp1 : 1 ≤ p := hp.one_le
  let f : ℕ → ℂ := fun r => e (((k * (r : ℤ) + lam * invMod p (c * (r : ℤ) + d)) : ℝ) / (p : ℝ))
  let Sfull : Finset ℕ := (Finset.range p).filter (fun r : ℕ => Nat.Coprime (c * (r : ℤ) + d).natAbs p)
  let Spunc : Finset ℕ := (Finset.range p).filter
    (fun r : ℕ => ¬((p : ℤ) ∣ c * (r : ℤ) + d) ∧ ¬((p : ℤ) ∣ c * (r : ℤ) + d'))
  let Sbad : Finset ℕ := (Finset.range p).filter
    (fun r : ℕ => ¬((p : ℤ) ∣ c * (r : ℤ) + d) ∧ ((p : ℤ) ∣ c * (r : ℤ) + d'))
  have hndvd_iff : ∀ x : ℤ, ¬((p : ℤ) ∣ x) ↔ Nat.Coprime x.natAbs p := by
    intro x
    rw [Int.natCast_dvd]
    exact (hp.coprime_iff_not_dvd.symm).trans Nat.coprime_comm
  have hsplit : Sfull = Spunc ∪ Sbad := by
    ext r
    simp only [Sfull, Spunc, Sbad, Finset.mem_union, Finset.mem_filter, ← hndvd_iff]
    tauto
  have hdisj : Disjoint Spunc Sbad := by
    rw [Finset.disjoint_left]
    intro r h1 h2
    exact (Finset.mem_filter.mp h1).2.2 (Finset.mem_filter.mp h2).2.2
  have hsum_eq : ∑ r ∈ Spunc, f r = (∑ r ∈ Sfull, f r) - ∑ r ∈ Sbad, f r := by
    rw [hsplit, Finset.sum_union hdisj]; ring
  have hbad_card : Sbad.card ≤ 1 := by
    rw [Finset.card_le_one]
    intro r₁ hr₁ r₂ hr₂
    have h1 := (Finset.mem_filter.mp hr₁).2.2
    have h2 := (Finset.mem_filter.mp hr₂).2.2
    have hd : (p : ℤ) ∣ c * ((r₁ : ℤ) - (r₂ : ℤ)) := by
      have hsub := dvd_sub h1 h2
      have : c * (r₁ : ℤ) + d' - (c * (r₂ : ℤ) + d') = c * ((r₁ : ℤ) - (r₂ : ℤ)) := by ring
      rwa [this] at hsub
    have hcop_int : IsCoprime (p : ℤ) c := by
      have : Nat.Coprime p c.natAbs := hcop_c.symm
      exact Int.isCoprime_iff_nat_coprime.mpr (by simpa using this)
    have hr_dvd : (p : ℤ) ∣ (r₁ : ℤ) - (r₂ : ℤ) := hcop_int.dvd_of_dvd_mul_left hd
    have hmod : r₁ ≡ r₂ [MOD p] := (Int.natCast_modEq_iff).mp (Int.modEq_iff_dvd.mpr hr_dvd).symm
    rw [Nat.ModEq, Nat.mod_eq_of_lt (Finset.mem_range.mp (Finset.mem_filter.mp hr₁).1),
      Nat.mod_eq_of_lt (Finset.mem_range.mp (Finset.mem_filter.mp hr₂).1)] at hmod
    exact hmod
  have hbad_norm : ‖∑ r ∈ Sbad, f r‖ ≤ 1 := by
    calc ‖∑ r ∈ Sbad, f r‖
        ≤ ∑ r ∈ Sbad, ‖f r‖ := norm_sum_le _ _
      _ = (Sbad.card : ℝ) := by
          simp only [f, norm_e, Finset.sum_const, nsmul_eq_mul, mul_one]
      _ ≤ 1 := by exact_mod_cast hbad_card
  have hfull_norm := shifted_kloosterman_weil p hp1 hcop_c d k lam
  have hdiv_p : p.divisors.card = 2 := by
    rw [hp.divisors, Finset.card_pair hp.ne_one.symm]
  rw [hdiv_p] at hfull_norm
  have hg_ge : (1 : ℝ) ≤ (Nat.gcd (Nat.gcd k.natAbs lam.natAbs) p : ℝ) * (p : ℝ) := by
    have hg1 : 1 ≤ Nat.gcd (Nat.gcd k.natAbs lam.natAbs) p :=
      Nat.pos_of_ne_zero (fun h0 => hp.ne_zero (Nat.gcd_eq_zero_iff.mp h0).2)
    have : (1 : ℝ) ≤ (Nat.gcd (Nat.gcd k.natAbs lam.natAbs) p : ℝ) := by exact_mod_cast hg1
    have hpR : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp1
    nlinarith
  have hsqrt_ge : 1 ≤ Real.sqrt ((Nat.gcd (Nat.gcd k.natAbs lam.natAbs) p : ℝ) * (p : ℝ)) := by
    rw [Real.le_sqrt (by norm_num) (by linarith)]
    linarith
  calc ‖∑ r ∈ Spunc, f r‖
      = ‖(∑ r ∈ Sfull, f r) - ∑ r ∈ Sbad, f r‖ := by rw [hsum_eq]
    _ ≤ ‖∑ r ∈ Sfull, f r‖ + ‖∑ r ∈ Sbad, f r‖ := norm_sub_le _ _
    _ ≤ 2 * Real.sqrt ((Nat.gcd (Nat.gcd k.natAbs lam.natAbs) p : ℝ) * (p : ℝ)) + 1 := by
        have h2 : ((2 : ℕ) : ℝ) = 2 := by norm_num
        rw [h2] at hfull_norm
        linarith
    _ ≤ 3 * Real.sqrt ((Nat.gcd (Nat.gcd k.natAbs lam.natAbs) p : ℝ) * (p : ℝ)) := by linarith

/-- CRT splitting of complete periodic sums modulo coprime `q₁, q₂`. -/
theorem complete_sum_crt_mul {q₁ q₂ : ℕ} (hq₁ : 0 < q₁) (hq₂ : 0 < q₂) (hcop : Nat.Coprime q₁ q₂)
    (P₁ P₂ : ℕ → Prop) (F₁ F₂ : ℕ → ℂ)
    (hP₁ : ∀ a b, a ≡ b [MOD q₁] → (P₁ a ↔ P₁ b))
    (hP₂ : ∀ a b, a ≡ b [MOD q₂] → (P₂ a ↔ P₂ b))
    (hF₁ : ∀ a b, a ≡ b [MOD q₁] → F₁ a = F₁ b)
    (hF₂ : ∀ a b, a ≡ b [MOD q₂] → F₂ a = F₂ b) :
    (∑ r ∈ (Finset.range (q₁ * q₂)).filter (fun r => P₁ r ∧ P₂ r), F₁ r * F₂ r) =
      (∑ r₁ ∈ (Finset.range q₁).filter P₁, F₁ r₁) *
        (∑ r₂ ∈ (Finset.range q₂).filter P₂, F₂ r₂) := by
  rw [Finset.sum_mul_sum, ← Finset.sum_product']
  refine Finset.sum_bij (fun r _ => (r % q₁, r % q₂)) ?_ ?_ ?_ ?_
  · intro r hr
    rw [Finset.mem_filter, Finset.mem_range] at hr
    rw [Finset.mem_product, Finset.mem_filter, Finset.mem_filter, Finset.mem_range, Finset.mem_range]
    exact ⟨⟨Nat.mod_lt r hq₁, (hP₁ r (r % q₁) (Nat.mod_modEq r q₁).symm).mp hr.2.1⟩,
      ⟨Nat.mod_lt r hq₂, (hP₂ r (r % q₂) (Nat.mod_modEq r q₂).symm).mp hr.2.2⟩⟩
  · intro r₁ hr₁ r₂ hr₂ heq
    rw [Prod.mk.injEq] at heq
    have h1 : r₁ ≡ r₂ [MOD q₁] := heq.1
    have h2 : r₁ ≡ r₂ [MOD q₂] := heq.2
    have h12 : r₁ ≡ r₂ [MOD q₁ * q₂] := (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨h1, h2⟩
    rw [Nat.ModEq, Nat.mod_eq_of_lt (Finset.mem_range.mp (Finset.mem_filter.mp hr₁).1),
      Nat.mod_eq_of_lt (Finset.mem_range.mp (Finset.mem_filter.mp hr₂).1)] at h12
    exact h12
  · intro p hp
    rw [Finset.mem_product, Finset.mem_filter, Finset.mem_filter, Finset.mem_range, Finset.mem_range] at hp
    let x := Nat.chineseRemainder hcop p.1 p.2
    let r := x.val % (q₁ * q₂)
    have hr1 : r ≡ p.1 [MOD q₁] :=
      ((Nat.mod_modEq x.val (q₁ * q₂)).of_dvd (dvd_mul_right q₁ q₂)).trans x.property.1
    have hr2 : r ≡ p.2 [MOD q₂] :=
      ((Nat.mod_modEq x.val (q₁ * q₂)).of_dvd (dvd_mul_left q₂ q₁)).trans x.property.2
    refine ⟨r, ?_, ?_⟩
    · rw [Finset.mem_filter, Finset.mem_range]
      exact ⟨Nat.mod_lt _ (Nat.mul_pos hq₁ hq₂),
        (hP₁ r p.1 hr1).mpr hp.1.2, (hP₂ r p.2 hr2).mpr hp.2.2⟩
    · ext
      · rw [Nat.ModEq, Nat.mod_eq_of_lt hp.1.1] at hr1; exact hr1
      · rw [Nat.ModEq, Nat.mod_eq_of_lt hp.2.1] at hr2; exact hr2
  · intro r _
    rw [hF₁ r (r % q₁) (Nat.mod_modEq r q₁).symm, hF₂ r (r % q₂) (Nat.mod_modEq r q₂).symm]

/-- Punctured squarefree 1D Kloosterman sum bound: by CRT induction over prime factors of `u`. -/
theorem punctured_squarefree_kloosterman_weil {u : ℕ} (hu : Squarefree u) {c : ℤ}
    (hc : Nat.Coprime c.natAbs u) (d d' k lam : ℤ) :
    ‖∑ r ∈ (Finset.range u).filter (fun r : ℕ =>
          Nat.Coprime (c * (r : ℤ) + d).natAbs u ∧ Nat.Coprime (c * (r : ℤ) + d').natAbs u),
        e (((k * (r : ℤ) + lam * invMod u (c * (r : ℤ) + d)) : ℝ) / (u : ℝ))‖ ≤
      (3 : ℝ) ^ u.primeFactors.card *
        Real.sqrt ((Nat.gcd (Nat.gcd k.natAbs lam.natAbs) u : ℝ) * (u : ℝ)) := by
  induction u using Nat.strongRecOn generalizing k lam with
  | ind u ih =>
    by_cases hu0 : u = 0
    · subst hu0; exact absurd hu (by simp)
    by_cases hu1 : u = 1
    · subst hu1
      simp only [Nat.primeFactors_one, Finset.card_empty, pow_zero, Nat.cast_one,
        mul_one, Nat.gcd_one_right, Real.sqrt_one]
      have hsub : (Finset.range 1).filter (fun r : ℕ =>
            Nat.Coprime (c * (r : ℤ) + d).natAbs 1 ∧ Nat.Coprime (c * (r : ℤ) + d').natAbs 1) = {0} := by
        ext r; simp
      rw [hsub, Finset.sum_singleton, norm_e]
    obtain ⟨p, hp, hpu⟩ := Nat.exists_prime_and_dvd hu1
    rcases hpu with ⟨v, rfl⟩
    have hv_pos : 0 < v := Nat.pos_of_ne_zero (fun hv0 => hu0 (by rw [hv0, mul_zero]))
    have hpv : Nat.Coprime p v := by
      refine hp.coprime_iff_not_dvd.mpr fun hdiv => ?_
      exact hp.not_isUnit (hu p (mul_dvd_mul_left p hdiv))
    have hv_sq : Squarefree v := hu.of_mul_right
    have hv_lt : v < p * v := by nlinarith [hp.two_le]
    have hc_p : ¬(p ∣ c.natAbs) := by
      intro hdiv
      have hg := Nat.dvd_gcd hdiv (dvd_mul_right p v)
      rw [hc.gcd_eq_one] at hg
      exact hp.not_dvd_one hg
    have hc_v : Nat.Coprime c.natAbs v := (Nat.coprime_mul_iff_right.mp hc).2
    let vinv : ℤ := invMod p (v : ℤ)
    let pinv : ℤ := invMod v (p : ℤ)
    have hvinv : (v : ℤ) * vinv ≡ 1 [ZMOD (p : ℤ)] :=
      invMod_mul_modEq hp.pos (by simpa using hpv.symm)
    have hpinv : (p : ℤ) * pinv ≡ 1 [ZMOD (v : ℤ)] :=
      invMod_mul_modEq hv_pos (by simpa using hpv)
    have hbez : (v : ℤ) * vinv + (p : ℤ) * pinv ≡ 1 [ZMOD ((p * v : ℕ) : ℤ)] := by
      have h1 : (v : ℤ) * vinv + (p : ℤ) * pinv ≡ 1 [ZMOD (p : ℤ)] := by
        have h0 : (p : ℤ) * pinv ≡ 0 [ZMOD (p : ℤ)] := Int.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)
        simpa using hvinv.add h0
      have h2 : (v : ℤ) * vinv + (p : ℤ) * pinv ≡ 1 [ZMOD (v : ℤ)] := by
        have h0 : (v : ℤ) * vinv ≡ 0 [ZMOD (v : ℤ)] := Int.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)
        simpa using h0.add hpinv
      have hcopZ : IsCoprime (p : ℤ) (v : ℤ) := Int.isCoprime_iff_nat_coprime.mpr (by simpa using hpv)
      push_cast
      exact Int.modEq_iff_dvd.mpr (hcopZ.mul_dvd (Int.modEq_iff_dvd.mp h1) (Int.modEq_iff_dvd.mp h2))
    have hsplit :
        (∑ r ∈ (Finset.range (p * v)).filter (fun r : ℕ =>
              Nat.Coprime (c * (r : ℤ) + d).natAbs (p * v) ∧
              Nat.Coprime (c * (r : ℤ) + d').natAbs (p * v)),
            e (((k * (r : ℤ) + lam * invMod (p * v) (c * (r : ℤ) + d)) : ℝ) / ((p * v : ℕ) : ℝ))) =
        (∑ r ∈ (Finset.range p).filter (fun r : ℕ =>
              Nat.Coprime (c * (r : ℤ) + d).natAbs p ∧ Nat.Coprime (c * (r : ℤ) + d').natAbs p),
            e ((((k * vinv) * (r : ℤ) + (lam * vinv) * invMod p (c * (r : ℤ) + d)) : ℝ) / (p : ℝ))) *
        (∑ r ∈ (Finset.range v).filter (fun r : ℕ =>
              Nat.Coprime (c * (r : ℤ) + d).natAbs v ∧ Nat.Coprime (c * (r : ℤ) + d').natAbs v),
            e ((((k * pinv) * (r : ℤ) + (lam * pinv) * invMod v (c * (r : ℤ) + d)) : ℝ) / (v : ℝ))) := by
      have hpred : ∀ r : ℕ,
          (Nat.Coprime (c * (r : ℤ) + d).natAbs (p * v) ∧
           Nat.Coprime (c * (r : ℤ) + d').natAbs (p * v)) ↔
          ((Nat.Coprime (c * (r : ℤ) + d).natAbs p ∧ Nat.Coprime (c * (r : ℤ) + d').natAbs p) ∧
           (Nat.Coprime (c * (r : ℤ) + d).natAbs v ∧ Nat.Coprime (c * (r : ℤ) + d').natAbs v)) := by
        intro r
        rw [Nat.coprime_mul_iff_right, Nat.coprime_mul_iff_right]
        tauto
      have hterm : ∀ r ∈ (Finset.range (p * v)).filter (fun r : ℕ =>
            Nat.Coprime (c * (r : ℤ) + d).natAbs (p * v) ∧
            Nat.Coprime (c * (r : ℤ) + d').natAbs (p * v)),
          e (((k * (r : ℤ) + lam * invMod (p * v) (c * (r : ℤ) + d)) : ℝ) / ((p * v : ℕ) : ℝ)) =
          e ((((k * vinv) * (r : ℤ) + (lam * vinv) * invMod p (c * (r : ℤ) + d)) : ℝ) / (p : ℝ)) *
          e ((((k * pinv) * (r : ℤ) + (lam * pinv) * invMod v (c * (r : ℤ) + d)) : ℝ) / (v : ℝ)) := by
        intro r hr
        have hrc := (Finset.mem_filter.mp hr).2.1
        have hinv_pv := invMod_mul_modEq (Nat.mul_pos hp.pos hv_pos) hrc
        have hp_mod : invMod (p * v) (c * (r : ℤ) + d) ≡ invMod p (c * (r : ℤ) + d) [ZMOD (p : ℤ)] := by
          have h1 : (c * (r : ℤ) + d) * invMod (p * v) (c * (r : ℤ) + d) ≡ 1 [ZMOD (p : ℤ)] :=
            hinv_pv.of_dvd (by push_cast; exact dvd_mul_right _ _)
          have h2 : invMod p (c * (r : ℤ) + d) * ((c * (r : ℤ) + d) * invMod (p * v) (c * (r : ℤ) + d)) ≡
              invMod p (c * (r : ℤ) + d) * 1 [ZMOD (p : ℤ)] := h1.mul_left _
          have h3 : (invMod p (c * (r : ℤ) + d) * (c * (r : ℤ) + d)) * invMod (p * v) (c * (r : ℤ) + d) ≡
              1 * invMod (p * v) (c * (r : ℤ) + d) [ZMOD (p : ℤ)] :=
            (invMod_mul_right_modEq hp.pos (Nat.coprime_mul_iff_right.mp hrc).1).mul_right _
          rw [mul_assoc] at h3
          simpa using h3.symm.trans h2
        have hv_mod : invMod (p * v) (c * (r : ℤ) + d) ≡ invMod v (c * (r : ℤ) + d) [ZMOD (v : ℤ)] := by
          have h1 : (c * (r : ℤ) + d) * invMod (p * v) (c * (r : ℤ) + d) ≡ 1 [ZMOD (v : ℤ)] :=
            hinv_pv.of_dvd (by push_cast; exact dvd_mul_left _ _)
          have h2 : invMod v (c * (r : ℤ) + d) * ((c * (r : ℤ) + d) * invMod (p * v) (c * (r : ℤ) + d)) ≡
              invMod v (c * (r : ℤ) + d) * 1 [ZMOD (v : ℤ)] := h1.mul_left _
          have h3 : (invMod v (c * (r : ℤ) + d) * (c * (r : ℤ) + d)) * invMod (p * v) (c * (r : ℤ) + d) ≡
              1 * invMod (p * v) (c * (r : ℤ) + d) [ZMOD (v : ℤ)] :=
            (invMod_mul_right_modEq hv_pos (Nat.coprime_mul_iff_right.mp hrc).2).mul_right _
          rw [mul_assoc] at h3
          simpa using h3.symm.trans h2
        set N0 : ℤ := k * (r : ℤ) + lam * invMod (p * v) (c * (r : ℤ) + d)
        set N1 : ℤ := (k * vinv) * (r : ℤ) + (lam * vinv) * invMod p (c * (r : ℤ) + d)
        set N2 : ℤ := (k * pinv) * (r : ℤ) + (lam * pinv) * invMod v (c * (r : ℤ) + d)
        have hN_mod : N0 ≡ (v : ℤ) * N1 + (p : ℤ) * N2 [ZMOD ((p * v : ℕ) : ℤ)] := by
          have h1 : N0 ≡ N0 * ((v : ℤ) * vinv + (p : ℤ) * pinv) [ZMOD ((p * v : ℕ) : ℤ)] := by
            simpa using (hbez.mul_left N0).symm
          have hp_eq : (v : ℤ) * (N0 * vinv) ≡ (v : ℤ) * N1 [ZMOD ((p * v : ℕ) : ℤ)] := by
            have hsub : N0 * vinv ≡ N1 [ZMOD (p : ℤ)] := by
              have hA : k * (r : ℤ) * vinv + lam * invMod (p * v) (c * (r : ℤ) + d) * vinv ≡
                  k * (r : ℤ) * vinv + lam * invMod p (c * (r : ℤ) + d) * vinv [ZMOD (p : ℤ)] :=
                Int.ModEq.add_left _ ((hp_mod.mul_left lam).mul_right vinv)
              have hL : N0 * vinv = k * (r : ℤ) * vinv + lam * invMod (p * v) (c * (r : ℤ) + d) * vinv := by
                dsimp only [N0]; ring
              have hR : N1 = k * (r : ℤ) * vinv + lam * invMod p (c * (r : ℤ) + d) * vinv := by
                dsimp only [N1]; ring
              rwa [hL, hR]
            rcases Int.modEq_iff_dvd.mp hsub with ⟨t, ht⟩
            exact Int.modEq_iff_dvd.mpr ⟨t, by push_cast; linear_combination (v : ℤ) * ht⟩
          have hv_eq : (p : ℤ) * (N0 * pinv) ≡ (p : ℤ) * N2 [ZMOD ((p * v : ℕ) : ℤ)] := by
            have hsub : N0 * pinv ≡ N2 [ZMOD (v : ℤ)] := by
              have hA : k * (r : ℤ) * pinv + lam * invMod (p * v) (c * (r : ℤ) + d) * pinv ≡
                  k * (r : ℤ) * pinv + lam * invMod v (c * (r : ℤ) + d) * pinv [ZMOD (v : ℤ)] :=
                Int.ModEq.add_left _ ((hv_mod.mul_left lam).mul_right pinv)
              have hL : N0 * pinv = k * (r : ℤ) * pinv + lam * invMod (p * v) (c * (r : ℤ) + d) * pinv := by
                dsimp only [N0]; ring
              have hR : N2 = k * (r : ℤ) * pinv + lam * invMod v (c * (r : ℤ) + d) * pinv := by
                dsimp only [N2]; ring
              rwa [hL, hR]
            rcases Int.modEq_iff_dvd.mp hsub with ⟨t, ht⟩
            exact Int.modEq_iff_dvd.mpr ⟨t, by push_cast; linear_combination (p : ℤ) * ht⟩
          have hcomb : N0 * ((v : ℤ) * vinv + (p : ℤ) * pinv) = (v : ℤ) * (N0 * vinv) + (p : ℤ) * (N0 * pinv) := by
            ring
          rw [hcomb] at h1
          exact h1.trans (hp_eq.add hv_eq)
        have heq := e_div_eq_of_modEq (Nat.mul_pos hp.pos hv_pos) hN_mod
        have hL : ((N0 : ℤ) : ℝ) / ((p * v : ℕ) : ℝ) =
            ((k * (r : ℤ) + lam * invMod (p * v) (c * (r : ℤ) + d)) : ℝ) / ((p * v : ℕ) : ℝ) := by
          dsimp only [N0]; push_cast; rfl
        rw [← hL, heq, ← e_add]
        congr 1
        have hpR : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
        have hvR : (v : ℝ) ≠ 0 := by exact_mod_cast hv_pos.ne'
        dsimp only [N1, N2]
        push_cast
        field_simp
      rw [Finset.sum_congr rfl hterm]
      have hfilt :
          (Finset.range (p * v)).filter (fun r : ℕ =>
              Nat.Coprime (c * (r : ℤ) + d).natAbs (p * v) ∧
              Nat.Coprime (c * (r : ℤ) + d').natAbs (p * v)) =
          (Finset.range (p * v)).filter (fun r : ℕ =>
              (Nat.Coprime (c * (r : ℤ) + d).natAbs p ∧ Nat.Coprime (c * (r : ℤ) + d').natAbs p) ∧
              (Nat.Coprime (c * (r : ℤ) + d).natAbs v ∧ Nat.Coprime (c * (r : ℤ) + d').natAbs v)) := by
        ext r; simp only [Finset.mem_filter, hpred]
      rw [hfilt]
      convert complete_sum_crt_mul hp.pos hv_pos hpv
        (fun r : ℕ => Nat.Coprime (c * (r : ℤ) + d).natAbs p ∧ Nat.Coprime (c * (r : ℤ) + d').natAbs p)
        (fun r : ℕ => Nat.Coprime (c * (r : ℤ) + d).natAbs v ∧ Nat.Coprime (c * (r : ℤ) + d').natAbs v)
        (fun r : ℕ => e ((((k * vinv) * (r : ℤ) + (lam * vinv) * invMod p (c * (r : ℤ) + d)) : ℝ) / (p : ℝ)))
        (fun r : ℕ => e ((((k * pinv) * (r : ℤ) + (lam * pinv) * invMod v (c * (r : ℤ) + d)) : ℝ) / (v : ℝ)))
        (by
          intro a b hab
          have habZ : (a : ℤ) ≡ (b : ℤ) [ZMOD (p : ℤ)] := Int.natCast_modEq_iff.mpr hab
          exact and_congr
            (coprime_natAbs_iff_of_modEq hp.pos ((habZ.mul_left c).add_right d))
            (coprime_natAbs_iff_of_modEq hp.pos ((habZ.mul_left c).add_right d')))
        (by
          intro a b hab
          have habZ : (a : ℤ) ≡ (b : ℤ) [ZMOD (v : ℤ)] := Int.natCast_modEq_iff.mpr hab
          exact and_congr
            (coprime_natAbs_iff_of_modEq hv_pos ((habZ.mul_left c).add_right d))
            (coprime_natAbs_iff_of_modEq hv_pos ((habZ.mul_left c).add_right d')))
        (by
          intro a b hab
          have habZ : (a : ℤ) ≡ (b : ℤ) [ZMOD (p : ℤ)] := Int.natCast_modEq_iff.mpr hab
          have hinv_eq : invMod p (c * (a : ℤ) + d) = invMod p (c * (b : ℤ) + d) :=
            invMod_eq_of_modEq ((habZ.mul_left c).add_right d)
          rw [hinv_eq]
          have hmod := (habZ.mul_left (k * vinv)).add_right ((lam * vinv) * invMod p (c * (b : ℤ) + d))
          have heq := e_div_eq_of_modEq hp.pos hmod
          simpa [Int.cast_add, Int.cast_mul] using heq)
        (by
          intro a b hab
          have habZ : (a : ℤ) ≡ (b : ℤ) [ZMOD (v : ℤ)] := Int.natCast_modEq_iff.mpr hab
          have hinv_eq : invMod v (c * (a : ℤ) + d) = invMod v (c * (b : ℤ) + d) :=
            invMod_eq_of_modEq ((habZ.mul_left c).add_right d)
          rw [hinv_eq]
          have hmod := (habZ.mul_left (k * pinv)).add_right ((lam * pinv) * invMod v (c * (b : ℤ) + d))
          have heq := e_div_eq_of_modEq hv_pos hmod
          simpa [Int.cast_add, Int.cast_mul] using heq)
    rw [hsplit, norm_mul]
    have hp_filt :
        (Finset.range p).filter (fun r : ℕ =>
            Nat.Coprime (c * (r : ℤ) + d).natAbs p ∧ Nat.Coprime (c * (r : ℤ) + d').natAbs p) =
        (Finset.range p).filter (fun r : ℕ =>
            ¬((p : ℤ) ∣ c * (r : ℤ) + d) ∧ ¬((p : ℤ) ∣ c * (r : ℤ) + d')) := by
      ext r
      have hiff : ∀ x : ℤ, Nat.Coprime x.natAbs p ↔ ¬((p : ℤ) ∣ x) := fun x => by
        rw [Int.natCast_dvd, Nat.coprime_comm]; exact hp.coprime_iff_not_dvd
      simp only [Finset.mem_filter, hiff]
    rw [hp_filt]
    have hBp := punctured_prime_kloosterman_weil hp hc_p d d' (k * vinv) (lam * vinv)
    have hBv := ih v hv_lt hv_sq hc_v (k * pinv) (lam * pinv)
    have hvinv_cop : Nat.Coprime vinv.natAbs p := invMod_coprime hp.pos (by simpa using hpv.symm)
    have hpinv_cop : Nat.Coprime pinv.natAbs v := invMod_coprime hv_pos (by simpa using hpv)
    have hgcd_p : Nat.gcd (Nat.gcd (k * vinv).natAbs (lam * vinv).natAbs) p =
        Nat.gcd (Nat.gcd k.natAbs lam.natAbs) p := by
      rw [Int.natAbs_mul, Int.natAbs_mul, gcd_gcd_eq_gcd_gcd,
        Nat.Coprime.gcd_mul_right_cancel _ hvinv_cop,
        Nat.Coprime.gcd_mul_right_cancel _ hvinv_cop, ← gcd_gcd_eq_gcd_gcd]
    have hgcd_v : Nat.gcd (Nat.gcd (k * pinv).natAbs (lam * pinv).natAbs) v =
        Nat.gcd (Nat.gcd k.natAbs lam.natAbs) v := by
      rw [Int.natAbs_mul, Int.natAbs_mul, gcd_gcd_eq_gcd_gcd,
        Nat.Coprime.gcd_mul_right_cancel _ hpinv_cop,
        Nat.Coprime.gcd_mul_right_cancel _ hpinv_cop, ← gcd_gcd_eq_gcd_gcd]
    rw [hgcd_p] at hBp
    rw [hgcd_v] at hBv
    have hpf : (p * v).primeFactors.card = v.primeFactors.card + 1 := by
      rw [Nat.primeFactors_mul hp.ne_zero hv_pos.ne', Finset.card_union_of_disjoint]
      · rw [hp.primeFactors, Finset.card_singleton]; ring
      · rw [Finset.disjoint_left]
        intro q hqp hqv
        have hqp' : q = p := by simpa [hp.primeFactors] using hqp
        subst hqp'
        exact hp.not_dvd_one (hpv.gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl (Nat.dvd_of_mem_primeFactors hqv))
    have hgcd_mul : Nat.gcd (Nat.gcd k.natAbs lam.natAbs) (p * v) =
        Nat.gcd (Nat.gcd k.natAbs lam.natAbs) p * Nat.gcd (Nat.gcd k.natAbs lam.natAbs) v :=
      Nat.Coprime.gcd_mul _ hpv
    have hBp' : ‖∑ r ∈ (Finset.range p).filter (fun r : ℕ =>
            ¬((p : ℤ) ∣ c * (r : ℤ) + d) ∧ ¬((p : ℤ) ∣ c * (r : ℤ) + d')),
          e ((((k * vinv) * (r : ℤ) + (lam * vinv) * invMod p (c * (r : ℤ) + d)) : ℝ) / (p : ℝ))‖ ≤
        3 * Real.sqrt ((Nat.gcd (Nat.gcd k.natAbs lam.natAbs) p : ℝ) * (p : ℝ)) := by
      simpa only [Int.cast_mul] using hBp
    have hBv' : ‖∑ r ∈ (Finset.range v).filter (fun r : ℕ =>
            Nat.Coprime (c * (r : ℤ) + d).natAbs v ∧ Nat.Coprime (c * (r : ℤ) + d').natAbs v),
          e ((((k * pinv) * (r : ℤ) + (lam * pinv) * invMod v (c * (r : ℤ) + d)) : ℝ) / (v : ℝ))‖ ≤
        (3 : ℝ) ^ v.primeFactors.card *
          Real.sqrt ((Nat.gcd (Nat.gcd k.natAbs lam.natAbs) v : ℝ) * (v : ℝ)) := by
      simpa only [Int.cast_mul] using hBv
    have hmul_le := mul_le_mul hBp' hBv' (norm_nonneg _) (by positivity)
    refine hmul_le.trans_eq ?_
    rw [hpf, pow_succ', hgcd_mul]
    have hsq_p : 0 ≤ (Nat.gcd (Nat.gcd k.natAbs lam.natAbs) p : ℝ) * (p : ℝ) := by positivity
    have hsq :
        Real.sqrt ((Nat.gcd (Nat.gcd k.natAbs lam.natAbs) p : ℝ) * (p : ℝ)) *
          Real.sqrt ((Nat.gcd (Nat.gcd k.natAbs lam.natAbs) v : ℝ) * (v : ℝ)) =
        Real.sqrt (((Nat.gcd (Nat.gcd k.natAbs lam.natAbs) p *
            Nat.gcd (Nat.gcd k.natAbs lam.natAbs) v : ℕ) : ℝ) * ((p * v : ℕ) : ℝ)) := by
      rw [← Real.sqrt_mul hsq_p]
      congr 1; push_cast; ring
    linear_combination (3 : ℝ) ^ v.primeFactors.card * 3 * hsq

/-- Exact quadratic-root phase identity with `m' = g.a * m` and `T = δ + s * k`.
For a root `ν ∈ g.rootSet (m * n)` and an `SL₂(ℤ)` representation `Q₀.act M = (m', B_{m'}, c_{m'})`
with `M.s > 0`, `T = (s * (2 g.a ν + g.b) + 2 a₀ r + b₀ s) / (2 m')` is an integer satisfying:
- exact fraction: `ν / (m n) = T / (s n) - (2 a₀ r + (b₀ + g.b) s) / (2 s m' n)`,
- `r * T ≡ 1 [ZMOD s]`,
- `(2 a₀ r + (b₀ - B_n) s) * T ≡ 2 a₀ [ZMOD n]`. -/
theorem quad_root_phase_decomp (g : QuadPoly) (hb : Even g.b)
    {Q₀ : BinQuad} (hQ₀_disc : Q₀.disc = g.disc)
    {m n ν : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hcop_mn : Nat.Coprime (g.a * m) n) (hcop_n2a : Nat.Coprime n (2 * Q₀.a.natAbs))
    (hν : ν ∈ g.rootSet (m * n))
    {M : SL2Z} (hs_pos : 0 < M.s)
    (hact_a : (Q₀.act M).a = ((g.a * m : ℕ) : ℤ))
    (hact_b : (Q₀.act M).b = (2 * (g.a : ℤ) * (ν : ℤ) + g.b) % (2 * ((g.a * m : ℕ) : ℤ))) :
    let m' : ℕ := g.a * m
    let s : ℕ := M.s.natAbs
    let B_n : ℤ := g.rootLift n (ν % n)
    ∃ T : ℤ,
      ((ν : ℝ) / ((m * n : ℕ) : ℝ) =
        (T : ℝ) / ((s * n : ℕ) : ℝ) -
          ((2 * Q₀.a * M.r + (Q₀.b + g.b) * M.s : ℤ) : ℝ) /
            (2 * (s : ℝ) * (m' : ℝ) * (n : ℝ))) ∧
      (M.r * T ≡ 1 [ZMOD (s : ℤ)]) ∧
      ((2 * Q₀.a * M.r + (Q₀.b - B_n) * M.s) * T ≡ 2 * Q₀.a [ZMOD (n : ℤ)]) := by
  intro m' s B_n
  have hm'_pos : 0 < m' := Nat.mul_pos g.a_pos (by omega)
  have hm'_posZ : (0 : ℤ) < (m' : ℤ) := by exact_mod_cast hm'_pos
  have hs_eq : (s : ℤ) = M.s := Int.natAbs_of_nonneg hs_pos.le
  let Bfull : ℤ := 2 * (g.a : ℤ) * (ν : ℤ) + g.b
  let qk : ℤ := Bfull / (2 * (m' : ℤ))
  have hBfull_eq : Bfull = (Q₀.act M).b + 2 * (m' : ℤ) * qk := by
    have hdiv := Int.mul_ediv_add_emod Bfull (2 * (m' : ℤ))
    rw [hact_b]
    dsimp only [Bfull, qk, m'] at hdiv ⊢
    linarith
  let T : ℤ := M.δ + M.s * qk
  have hrel := Q₀.act_b_linear_rel M
  rw [hact_a] at hrel
  have h2mT : 2 * (m' : ℤ) * T = M.s * Bfull + (2 * Q₀.a * M.r + Q₀.b * M.s) := by
    dsimp only [T, m']
    rw [hBfull_eq]
    dsimp only [m']
    linear_combination -hrel
  refine ⟨T, ?_, ?_, ?_⟩
  · have hmR : (m : ℝ) ≠ 0 := by positivity
    have hnR : (n : ℝ) ≠ 0 := by positivity
    have haR : (g.a : ℝ) ≠ 0 := by have := g.a_pos; positivity
    have hsR : (s : ℝ) ≠ 0 := by
      have : 0 < s := Int.natAbs_pos.mpr hs_pos.ne'
      positivity
    have h2mTR : 2 * ((g.a : ℝ) * (m : ℝ)) * (T : ℝ) =
        (s : ℝ) * (2 * (g.a : ℝ) * (ν : ℝ) + (g.b : ℝ)) +
          (2 * (Q₀.a : ℝ) * (M.r : ℝ) + (Q₀.b : ℝ) * (s : ℝ)) := by
      rw [← hs_eq] at h2mT
      dsimp only [m', Bfull] at h2mT
      exact_mod_cast h2mT
    have hm'R : (m' : ℝ) = (g.a : ℝ) * (m : ℝ) := by dsimp only [m']; push_cast; rfl
    have hsR_eq : (M.s : ℝ) = (s : ℝ) := by exact_mod_cast hs_eq.symm
    rw [hm'R]
    push_cast
    rw [hsR_eq]
    field_simp
    linear_combination -h2mTR
  · rw [hs_eq]
    refine Int.modEq_iff_dvd.mpr ⟨-(M.β + M.r * qk), ?_⟩
    dsimp only [T]
    linear_combination -M.det_one
  · have hBn_cong : Bfull ≡ B_n [ZMOD (2 * (n : ℤ))] := by
      dsimp only [Bfull, B_n]
      exact g.rootLift_modEq_factor
    have hBn_cong_n : Bfull ≡ B_n [ZMOD (n : ℤ)] :=
      hBn_cong.of_dvd (dvd_mul_left (n : ℤ) 2)
    have hBn_sq : (n : ℤ) ∣ B_n ^ 2 - g.disc := by
      have hν_n : ν % n ∈ g.rootSet n := by
        have hcomm : ν ∈ g.rootSet (n * m) := by rwa [mul_comm]
        exact g.rootLift_mem_rootSet_mod (by omega) hcomm
      exact dvd_trans (dvd_mul_left (n : ℤ) 4) (g.rootLift_sq_sub_disc_dvd hb hν_n)
    have h4am' : 4 * Q₀.a * (m' : ℤ) = (2 * Q₀.a * M.r + Q₀.b * M.s) ^ 2 - g.disc * M.s ^ 2 := by
      have ha_ev : Q₀.eval M.r M.s = (m' : ℤ) := by rw [← Q₀.act_a M, hact_a]
      rw [← ha_ev, ← hQ₀_disc]
      unfold BinQuad.eval BinQuad.disc; ring
    have h4am'_mod : 4 * Q₀.a * (m' : ℤ) ≡
        (2 * Q₀.a * M.r + (Q₀.b + B_n) * M.s) * (2 * Q₀.a * M.r + (Q₀.b - B_n) * M.s)
        [ZMOD (n : ℤ)] := by
      rw [h4am']
      rcases hBn_sq with ⟨w, hw⟩
      refine Int.modEq_iff_dvd.mpr ⟨-w * M.s ^ 2, ?_⟩
      linear_combination -M.s ^ 2 * hw
    have hstep1 : 4 * Q₀.a * (m' : ℤ) * T ≡
        2 * Q₀.a * (2 * Q₀.a * M.r + (Q₀.b + B_n) * M.s) [ZMOD (n : ℤ)] := by
      have h2mT_n : 2 * (m' : ℤ) * T ≡ 2 * Q₀.a * M.r + (Q₀.b + B_n) * M.s [ZMOD (n : ℤ)] := by
        rw [h2mT]
        have h1 : M.s * Bfull + (2 * Q₀.a * M.r + Q₀.b * M.s) ≡
            M.s * B_n + (2 * Q₀.a * M.r + Q₀.b * M.s) [ZMOD (n : ℤ)] :=
          (hBn_cong_n.mul_left M.s).add_right _
        have h2 : M.s * B_n + (2 * Q₀.a * M.r + Q₀.b * M.s) =
            2 * Q₀.a * M.r + (Q₀.b + B_n) * M.s := by ring
        rwa [h2] at h1
      have hmul := h2mT_n.mul_left (2 * Q₀.a)
      have hL : 2 * Q₀.a * (2 * (m' : ℤ) * T) = 4 * Q₀.a * (m' : ℤ) * T := by ring
      rwa [hL] at hmul
    have hprod_mod :
        (2 * Q₀.a * M.r + (Q₀.b + B_n) * M.s) *
          ((2 * Q₀.a * M.r + (Q₀.b - B_n) * M.s) * T - 2 * Q₀.a) ≡ 0 [ZMOD (n : ℤ)] := by
      have hA : (2 * Q₀.a * M.r + (Q₀.b + B_n) * M.s) *
            (2 * Q₀.a * M.r + (Q₀.b - B_n) * M.s) * T ≡
          2 * Q₀.a * (2 * Q₀.a * M.r + (Q₀.b + B_n) * M.s) [ZMOD (n : ℤ)] :=
        (h4am'_mod.symm.mul_right T).trans hstep1
      have hB := Int.modEq_iff_dvd.mp hA
      refine Int.modEq_zero_iff_dvd.mpr ?_
      rcases hB with ⟨w, hw⟩
      exact ⟨-w, by linear_combination -hw⟩
    have hcop_4am' : IsCoprime (n : ℤ) (4 * Q₀.a * (m' : ℤ)) := by
      have h2 : Nat.Coprime n 2 := (Nat.coprime_mul_iff_right.mp hcop_n2a).1
      have ha : Nat.Coprime n Q₀.a.natAbs := (Nat.coprime_mul_iff_right.mp hcop_n2a).2
      have hm' : Nat.Coprime n m' := hcop_mn.symm
      have h4 : Nat.Coprime n 4 := by
        have : (4 : ℕ) = 2 * 2 := by norm_num
        rw [this]; exact h2.mul_right h2
      have hall : Nat.Coprime n (4 * Q₀.a.natAbs * m') := (h4.mul_right ha).mul_right hm'
      have habs : (4 * Q₀.a * (m' : ℤ)).natAbs = 4 * Q₀.a.natAbs * m' := by
        rw [Int.natAbs_mul, Int.natAbs_mul]; rfl
      exact Int.isCoprime_iff_nat_coprime.mpr (by rw [Int.natAbs_natCast, habs]; exact hall)
    have hcop_fac : IsCoprime (n : ℤ) (2 * Q₀.a * M.r + (Q₀.b + B_n) * M.s) := by
      have hcop_prod : IsCoprime (n : ℤ)
          ((2 * Q₀.a * M.r + (Q₀.b + B_n) * M.s) * (2 * Q₀.a * M.r + (Q₀.b - B_n) * M.s)) := by
        rcases Int.modEq_iff_dvd.mp h4am'_mod with ⟨w, hw⟩
        have heq : (2 * Q₀.a * M.r + (Q₀.b + B_n) * M.s) *
            (2 * Q₀.a * M.r + (Q₀.b - B_n) * M.s) = 4 * Q₀.a * (m' : ℤ) + (n : ℤ) * w := by
          linarith
        rw [heq]
        rcases hcop_4am' with ⟨u, v, huv⟩
        exact ⟨u - v * w, v, by linear_combination huv⟩
      exact hcop_prod.of_mul_right_left
    have hdvd : (n : ℤ) ∣ (2 * Q₀.a * M.r + (Q₀.b - B_n) * M.s) * T - 2 * Q₀.a :=
      hcop_fac.dvd_of_dvd_mul_left (Int.modEq_zero_iff_dvd.mp hprod_mod)
    exact (Int.modEq_iff_dvd.mpr hdvd).symm

/-- Geometric sum bound on `e(k * r / q)` over an integer interval `[a, b]` for `1 ≤ k < q`. -/
lemma norm_geom_sum_e_le {q k : ℕ} (hk1 : 1 ≤ k) (hkq : k < q) (a b : ℤ) :
    ‖∑ r ∈ Finset.Icc a b, e (((k : ℝ) * (r : ℝ)) / (q : ℝ))‖ ≤
      (q : ℝ) / (2 * ((min k (q - k) : ℕ) : ℝ)) := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hmin_pos : (0 : ℝ) < ((min k (q - k) : ℕ) : ℝ) := by
    exact_mod_cast (lt_min (by omega : 0 < k) (by omega : 0 < q - k))
  by_cases hab : b < a
  · have hemp : Finset.Icc a b = ∅ := Finset.Icc_eq_empty (not_le.mpr hab)
    rw [hemp, Finset.sum_empty, norm_zero]
    positivity
  have hle : a ≤ b := not_lt.mp hab
  let n : ℕ := (b - a + 1).toNat
  have hreidx : ∑ r ∈ Finset.Icc a b, e (((k : ℝ) * (r : ℝ)) / (q : ℝ)) =
      e (((k : ℝ) * (a : ℝ)) / (q : ℝ)) *
        ∑ j ∈ Finset.range n, (e ((k : ℝ) / (q : ℝ))) ^ j := by
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun r _ => (r - a).toNat) ?_ ?_ ?_ ?_
    · intro r hr
      rw [Finset.mem_Icc] at hr
      rw [Finset.mem_range]
      omega
    · intro r₁ hr₁ r₂ hr₂ heq
      rw [Finset.mem_Icc] at hr₁ hr₂
      omega
    · intro j hj
      rw [Finset.mem_range] at hj
      refine ⟨a + (j : ℤ), Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro r hr
      rw [Finset.mem_Icc] at hr
      have hpow : (e ((k : ℝ) / (q : ℝ))) ^ (r - a).toNat =
          e (((k : ℝ) * ((r - a).toNat : ℝ)) / (q : ℝ)) := by
        unfold e
        rw [← Complex.exp_nat_mul]
        congr 1
        push_cast; ring
      rw [hpow, ← e_add]
      congr 1
      have hcast : (((r - a).toNat : ℕ) : ℝ) = (r : ℝ) - (a : ℝ) := by
        have : ((r - a).toNat : ℤ) = r - a := Int.toNat_of_nonneg (by omega)
        exact_mod_cast this
      rw [hcast]; ring
  rw [hreidx, norm_mul, norm_e, one_mul]
  let z : ℂ := e ((k : ℝ) / (q : ℝ))
  have hθ_pos : 0 < (k : ℝ) / (q : ℝ) := div_pos hk_pos hq_pos
  have hθ_lt : (k : ℝ) / (q : ℝ) < 1 := (div_lt_one hq_pos).mpr (by exact_mod_cast hkq)
  have hsin_lb : 2 * (min ((k : ℝ) / (q : ℝ)) (1 - (k : ℝ) / (q : ℝ))) ≤
      Real.sin (Real.pi * ((k : ℝ) / (q : ℝ))) := by
    set θ : ℝ := (k : ℝ) / (q : ℝ)
    by_cases hhalf : θ ≤ 1 / 2
    · rw [min_eq_left (by linarith)]
      have h1 := Real.mul_le_sin (x := Real.pi * θ) (by positivity) (by nlinarith [Real.pi_pos])
      have h2 : 2 / Real.pi * (Real.pi * θ) = 2 * θ := by field_simp
      linarith
    · rw [min_eq_right (by linarith)]
      have hsym : Real.sin (Real.pi * θ) = Real.sin (Real.pi * (1 - θ)) := by
        rw [mul_sub, mul_one, Real.sin_pi_sub]
      rw [hsym]
      have h1 := Real.mul_le_sin (x := Real.pi * (1 - θ)) (by nlinarith [Real.pi_pos])
        (by nlinarith [Real.pi_pos])
      have h2 : 2 / Real.pi * (Real.pi * (1 - θ)) = 2 * (1 - θ) := by field_simp
      linarith
  have hnorm_sub : ‖z - 1‖ = 2 * Real.sin (Real.pi * ((k : ℝ) / (q : ℝ))) := by
    have h1 : z - 1 = e ((k : ℝ) / (2 * (q : ℝ))) *
        (e ((k : ℝ) / (2 * (q : ℝ))) - e (-((k : ℝ) / (2 * (q : ℝ))))) := by
      rw [mul_sub, ← e_add, ← e_add]
      have ha : (k : ℝ) / (2 * (q : ℝ)) + (k : ℝ) / (2 * (q : ℝ)) = (k : ℝ) / (q : ℝ) := by ring
      have hb : (k : ℝ) / (2 * (q : ℝ)) + -((k : ℝ) / (2 * (q : ℝ))) = 0 := by ring
      rw [ha, hb, e_zero]
    rw [h1, norm_mul, norm_e, one_mul]
    set φ : ℝ := Real.pi * ((k : ℝ) / (q : ℝ))
    have h2 : e ((k : ℝ) / (2 * (q : ℝ))) - e (-((k : ℝ) / (2 * (q : ℝ)))) =
        2 * Complex.I * (Real.sin φ : ℂ) := by
      unfold e
      have hL : (2 * (Real.pi : ℂ) * Complex.I) * (((k : ℝ) / (2 * (q : ℝ)) : ℝ) : ℂ) =
          (φ : ℂ) * Complex.I := by dsimp only [φ]; push_cast; ring
      have hR : (2 * (Real.pi : ℂ) * Complex.I) * ((-((k : ℝ) / (2 * (q : ℝ))) : ℝ) : ℂ) =
          (-(φ : ℂ)) * Complex.I := by dsimp only [φ]; push_cast; ring
      rw [hL, hR, Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]
      have : Complex.sin (φ : ℂ) = (Real.sin φ : ℂ) := (Complex.ofReal_sin φ).symm
      rw [this]
      ring
    rw [h2, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (Real.sin_pos_of_pos_of_lt_pi (by positivity)
        (by nlinarith [Real.pi_pos]))]
  have hmin_eq : min ((k : ℝ) / (q : ℝ)) (1 - (k : ℝ) / (q : ℝ)) =
      ((min k (q - k) : ℕ) : ℝ) / (q : ℝ) := by
    have h1 : 1 - (k : ℝ) / (q : ℝ) = ((q - k : ℕ) : ℝ) / (q : ℝ) := by
      rw [Nat.cast_sub hkq.le]; field_simp
    rw [h1]
    by_cases hle' : k ≤ q - k
    · have hleR : (k : ℝ) / (q : ℝ) ≤ ((q - k : ℕ) : ℝ) / (q : ℝ) :=
        div_le_div_of_nonneg_right (by exact_mod_cast hle') hq_pos.le
      rw [min_eq_left hleR, min_eq_left hle']
    · have hge : q - k ≤ k := by omega
      have hgeR : ((q - k : ℕ) : ℝ) / (q : ℝ) ≤ (k : ℝ) / (q : ℝ) :=
        div_le_div_of_nonneg_right (by exact_mod_cast hge) hq_pos.le
      rw [min_eq_right hgeR, min_eq_right hge]
  have hdenom_lb : 4 * ((min k (q - k) : ℕ) : ℝ) / (q : ℝ) ≤ ‖z - 1‖ := by
    rw [hnorm_sub, mul_div_assoc, ← hmin_eq]
    linarith
  have hz_ne : z ≠ 1 := by
    intro h1
    rw [h1, sub_self, norm_zero] at hdenom_lb
    have : 0 < 4 * ((min k (q - k) : ℕ) : ℝ) / (q : ℝ) := by positivity
    linarith
  have hgeom : ∑ j ∈ Finset.range n, z ^ j = (z ^ n - 1) / (z - 1) :=
    geom_sum_eq hz_ne n
  rw [hgeom, norm_div]
  have hnum_le : ‖z ^ n - 1‖ ≤ 2 := by
    calc ‖z ^ n - 1‖ ≤ ‖z ^ n‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = 1 + 1 := by rw [norm_pow, norm_e, one_pow, norm_one]
      _ = 2 := by norm_num
  have hdenom_pos : 0 < ‖z - 1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hz_ne)
  calc ‖z ^ n - 1‖ / ‖z - 1‖
      ≤ 2 / (4 * ((min k (q - k) : ℕ) : ℝ) / (q : ℝ)) :=
        div_le_div₀ (by norm_num) hnum_le (by positivity) hdenom_lb
    _ = (q : ℝ) / (2 * ((min k (q - k) : ℕ) : ℝ)) := by field_simp; ring

/-- Discrete Fourier completion for an incomplete interval sum of a `q`-periodic function `F`. -/
theorem incomplete_periodic_sum_fourier_bound {q : ℕ} (hq : 1 ≤ q) (F : ℤ → ℂ)
    (hper : ∀ r : ℤ, F (r + (q : ℤ)) = F r) (a b : ℤ) :
    let L : ℕ := (Finset.Icc a b).card
    let Fhat : ℕ → ℂ := fun k =>
      ∑ t ∈ Finset.range q, F (t : ℤ) * e (-((k : ℝ) * (t : ℝ)) / (q : ℝ))
    ‖∑ r ∈ Finset.Icc a b, F r‖ ≤
      ((L : ℝ) / (q : ℝ)) * ‖Fhat 0‖ +
        ∑ k ∈ Finset.Ico 1 q, (1 / (2 * ((min k (q - k) : ℕ) : ℝ))) * ‖Fhat k‖ := by
  intro L Fhat
  have hq_pos : 0 < q := by omega
  have hqR_pos : (0 : ℝ) < (q : ℝ) := by positivity
  have hper_mod : ∀ r : ℤ, F r = F ((r % (q : ℤ))) := by
    intro r
    have hdiv := Int.mul_ediv_add_emod r (q : ℤ)
    have hshift : ∀ m : ℤ, ∀ x : ℤ, F (x + (q : ℤ) * m) = F x := by
      intro m
      induction m using Int.induction_on with
      | zero => intro x; simp
      | succ n ih =>
        intro x
        have : x + (q : ℤ) * ((n : ℤ) + 1) = (x + (q : ℤ) * (n : ℤ)) + (q : ℤ) := by ring
        rw [this, hper, ih]
      | pred n ih =>
        intro x
        have hstep : (x + (q : ℤ) * (-(n : ℤ) - 1)) + (q : ℤ) = x + (q : ℤ) * (-(n : ℤ)) := by ring
        calc F (x + (q : ℤ) * (-(n : ℤ) - 1))
            = F ((x + (q : ℤ) * (-(n : ℤ) - 1)) + (q : ℤ)) := (hper _).symm
          _ = F (x + (q : ℤ) * (-(n : ℤ))) := by rw [hstep]
          _ = F x := ih x
    have hr : r = r % (q : ℤ) + (q : ℤ) * (r / (q : ℤ)) := by linarith
    conv_lhs => rw [hr]
    exact hshift (r / (q : ℤ)) (r % (q : ℤ))
  have horth : ∀ r : ℤ,
      F r = (1 / (q : ℂ)) * ∑ k ∈ Finset.range q, Fhat k * e (((k : ℝ) * (r : ℝ)) / (q : ℝ)) := by
    intro r
    let t₀ : ℕ := (r % (q : ℤ)).toNat
    have ht₀_lt : t₀ < q := by
      have h1 : 0 ≤ r % (q : ℤ) := Int.emod_nonneg r (by positivity)
      have h2 : r % (q : ℤ) < (q : ℤ) := Int.emod_lt_of_pos r (by positivity)
      omega
    have ht₀_eq : (t₀ : ℤ) = r % (q : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg r (by positivity))
    have hFr : F r = F (t₀ : ℤ) := by rw [ht₀_eq]; exact hper_mod r
    rw [hFr]
    have hswap :
        ∑ k ∈ Finset.range q, Fhat k * e (((k : ℝ) * (r : ℝ)) / (q : ℝ)) =
        ∑ t ∈ Finset.range q, F (t : ℤ) *
          ∑ k ∈ Finset.range q, e (((k : ℝ) * ((r - (t : ℤ) : ℤ) : ℝ)) / (q : ℝ)) := by
      simp_rw [Fhat, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [mul_assoc, ← e_add]
      congr 2; push_cast; ring
    rw [hswap]
    have hinner : ∀ t ∈ Finset.range q,
        ∑ k ∈ Finset.range q, e (((k : ℝ) * ((r - (t : ℤ) : ℤ) : ℝ)) / (q : ℝ)) =
          if t = t₀ then (q : ℂ) else 0 := by
      intro t ht
      have ht_lt : t < q := Finset.mem_range.mp ht
      split_ifs with htt
      · subst htt
        have hmod : r - (t₀ : ℤ) ≡ 0 [ZMOD (q : ℤ)] := by
          rw [ht₀_eq]; exact Int.modEq_zero_iff_dvd.mpr ⟨r / (q : ℤ), by
            have := Int.mul_ediv_add_emod r (q : ℤ); linarith⟩
        have hterm : ∀ k ∈ Finset.range q,
            e (((k : ℝ) * ((r - (t₀ : ℤ) : ℤ) : ℝ)) / (q : ℝ)) = 1 := by
          intro k _
          have hk : (k : ℤ) * (r - (t₀ : ℤ)) ≡ 0 [ZMOD (q : ℤ)] := by
            simpa using hmod.mul_left (k : ℤ)
          have h := e_div_eq_of_modEq hq_pos hk
          simpa [e_zero] using h
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
      · let z : ℂ := e (((r - (t : ℤ) : ℤ) : ℝ) / (q : ℝ))
        have hz_pow : ∀ k : ℕ, e (((k : ℝ) * ((r - (t : ℤ) : ℤ) : ℝ)) / (q : ℝ)) = z ^ k := by
          intro k; unfold z e; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
        simp_rw [hz_pow]
        have hz_ne : z ≠ 1 := by
          intro h1
          have harg : ∃ m : ℤ, ((r - (t : ℤ) : ℤ) : ℝ) / (q : ℝ) = (m : ℝ) := by
            unfold z e at h1
            rw [Complex.exp_eq_one_iff] at h1
            rcases h1 with ⟨m, hm⟩
            refine ⟨m, ?_⟩
            have h2pi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
              have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
              exact mul_ne_zero (mul_ne_zero two_ne_zero hpi) Complex.I_ne_zero
            have hm' : ((((r - (t : ℤ) : ℤ) : ℝ) / (q : ℝ) : ℝ) : ℂ) = (m : ℂ) := by
              apply mul_left_cancel₀ h2pi
              linear_combination hm
            exact_mod_cast hm'
          rcases harg with ⟨m, hm⟩
          have hdvd : (q : ℤ) ∣ r - (t : ℤ) := by
            refine ⟨m, ?_⟩
            have hqR_ne : (q : ℝ) ≠ 0 := hqR_pos.ne'
            have : ((r - (t : ℤ) : ℤ) : ℝ) = (q : ℝ) * (m : ℝ) := by
              field_simp at hm; linarith
            exact_mod_cast this
          have hmod_rt : r ≡ (t : ℤ) [ZMOD (q : ℤ)] := (Int.modEq_iff_dvd.mpr hdvd).symm
          have hrem : (t₀ : ℤ) = (t : ℤ) := by
            rw [ht₀_eq, hmod_rt, Int.emod_eq_of_lt (by omega) (by exact_mod_cast ht_lt)]
          exact htt (by omega)
        rw [geom_sum_eq hz_ne q]
        have hzq : z ^ q = 1 := by
          rw [← hz_pow q]
          have : ((q : ℝ) * ((r - (t : ℤ) : ℤ) : ℝ)) / (q : ℝ) = ((r - (t : ℤ) : ℤ) : ℝ) := by
            field_simp
          rw [this, e_int]
        rw [hzq, sub_self, zero_div]
    have hsum_eval :
        ∑ t ∈ Finset.range q, F (t : ℤ) *
          ∑ k ∈ Finset.range q, e (((k : ℝ) * ((r - (t : ℤ) : ℤ) : ℝ)) / (q : ℝ)) =
        F (t₀ : ℤ) * (q : ℂ) := by
      have hcongr :
          ∑ t ∈ Finset.range q, F (t : ℤ) *
            ∑ k ∈ Finset.range q, e (((k : ℝ) * ((r - (t : ℤ) : ℤ) : ℝ)) / (q : ℝ)) =
          ∑ t ∈ Finset.range q, if t = t₀ then F (t : ℤ) * (q : ℂ) else 0 := by
        refine Finset.sum_congr rfl fun t ht => ?_
        rw [hinner t ht]; split_ifs <;> ring
      rw [hcongr, Finset.sum_ite_eq' (Finset.range q) t₀]
      split_ifs with hmem
      · rfl
      · exact absurd (Finset.mem_range.mpr ht₀_lt) hmem
    rw [hsum_eval]
    have hqC : (q : ℂ) ≠ 0 := by exact_mod_cast hq_pos.ne'
    field_simp
  have hmain :
      ∑ r ∈ Finset.Icc a b, F r =
      (1 / (q : ℂ)) * ∑ k ∈ Finset.range q,
        Fhat k * ∑ r ∈ Finset.Icc a b, e (((k : ℝ) * (r : ℝ)) / (q : ℝ)) := by
    calc ∑ r ∈ Finset.Icc a b, F r
        = ∑ r ∈ Finset.Icc a b, (1 / (q : ℂ)) *
            ∑ k ∈ Finset.range q, Fhat k * e (((k : ℝ) * (r : ℝ)) / (q : ℝ)) :=
          Finset.sum_congr rfl fun r _ => horth r
      _ = (1 / (q : ℂ)) * ∑ r ∈ Finset.Icc a b,
            ∑ k ∈ Finset.range q, Fhat k * e (((k : ℝ) * (r : ℝ)) / (q : ℝ)) := by
          rw [Finset.mul_sum]
      _ = (1 / (q : ℂ)) * ∑ k ∈ Finset.range q,
            Fhat k * ∑ r ∈ Finset.Icc a b, e (((k : ℝ) * (r : ℝ)) / (q : ℝ)) := by
          congr 1; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ => (Finset.mul_sum _ _ _).symm
  rw [hmain, norm_mul, one_div, norm_inv, Complex.norm_natCast]
  have hsplit_q : Finset.range q = insert 0 (Finset.Ico 1 q) := by
    ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
  rw [hsplit_q, Finset.sum_insert (by simp)]
  calc (q : ℝ)⁻¹ * ‖Fhat 0 * (∑ r ∈ Finset.Icc a b, e ((0 * (r : ℝ)) / (q : ℝ))) +
          ∑ k ∈ Finset.Ico 1 q, Fhat k * ∑ r ∈ Finset.Icc a b, e (((k : ℝ) * (r : ℝ)) / (q : ℝ))‖
      ≤ (q : ℝ)⁻¹ * (‖Fhat 0 * ∑ r ∈ Finset.Icc a b, e ((0 * (r : ℝ)) / (q : ℝ))‖ +
          ∑ k ∈ Finset.Ico 1 q, ‖Fhat k * ∑ r ∈ Finset.Icc a b, e (((k : ℝ) * (r : ℝ)) / (q : ℝ))‖) := by
        refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans ?_) (by positivity)
        exact add_le_add le_rfl (norm_sum_le _ _)
    _ = (q : ℝ)⁻¹ * ‖Fhat 0 * ∑ r ∈ Finset.Icc a b, e ((0 * (r : ℝ)) / (q : ℝ))‖ +
          ∑ k ∈ Finset.Ico 1 q, (q : ℝ)⁻¹ * ‖Fhat k * ∑ r ∈ Finset.Icc a b, e (((k : ℝ) * (r : ℝ)) / (q : ℝ))‖ := by
        rw [mul_add]
        congr 1
        exact Finset.mul_sum _ _ _
    _ ≤ ((L : ℝ) / (q : ℝ)) * ‖Fhat 0‖ +
          ∑ k ∈ Finset.Ico 1 q, (1 / (2 * ((min k (q - k) : ℕ) : ℝ))) * ‖Fhat k‖ := by
        refine add_le_add ?_ (Finset.sum_le_sum fun k hk => ?_)
        · rw [norm_mul]
          have h0 : ∑ r ∈ Finset.Icc a b, e ((0 * (r : ℝ)) / (q : ℝ)) = (L : ℂ) := by
            simp [e_zero, L]
          rw [h0, Complex.norm_natCast]
          have : (q : ℝ)⁻¹ * (‖Fhat 0‖ * (L : ℝ)) = (L : ℝ) / (q : ℝ) * ‖Fhat 0‖ := by ring
          exact this.le
        · rw [Finset.mem_Ico] at hk
          rw [norm_mul]
          have hG := norm_geom_sum_e_le hk.1 hk.2 a b
          have h1 : (q : ℝ)⁻¹ * (‖Fhat k‖ * ‖∑ r ∈ Finset.Icc a b, e (((k : ℝ) * (r : ℝ)) / (q : ℝ))‖) ≤
              (q : ℝ)⁻¹ * (‖Fhat k‖ * ((q : ℝ) / (2 * ((min k (q - k) : ℕ) : ℝ)))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hG (norm_nonneg _)) (by positivity)
          have h2 : (q : ℝ)⁻¹ * (‖Fhat k‖ * ((q : ℝ) / (2 * ((min k (q - k) : ℕ) : ℝ)))) =
              1 / (2 * ((min k (q - k) : ℕ) : ℝ)) * ‖Fhat k‖ := by
            have hq_ne : (q : ℝ) ≠ 0 := hqR_pos.ne'
            field_simp
          linarith

/-- Discrete Abel summation bound on an integer interval `[a, b]`:
`‖∑_{r ∈ [a, b]} φ(r) F(r)‖ ≤ (‖φ(b)‖ + ∑_{r ∈ [a, b)} ‖φ(r+1) - φ(r)‖) * B`
whenever every initial sum `‖∑_{t ∈ [a, u]} F(t)‖ ≤ B`. -/
theorem abel_summation_Icc_bound (φ F : ℤ → ℂ) (a b : ℤ) {B : ℝ} (hB : 0 ≤ B)
    (hpref : ∀ u ∈ Finset.Icc a b, ‖∑ t ∈ Finset.Icc a u, F t‖ ≤ B) :
    ‖∑ r ∈ Finset.Icc a b, φ r * F r‖ ≤
      (‖φ b‖ + ∑ r ∈ Finset.Ico a b, ‖φ (r + 1) - φ r‖) * B := by
  by_cases hab : b < a
  · have hemp : Finset.Icc a b = ∅ := Finset.Icc_eq_empty (not_le.mpr hab)
    rw [hemp, Finset.sum_empty, norm_zero]
    exact mul_nonneg (add_nonneg (norm_nonneg _) (Finset.sum_nonneg fun _ _ => norm_nonneg _)) hB
  have hle : a ≤ b := not_lt.mp hab
  let S : ℤ → ℂ := fun u => ∑ t ∈ Finset.Icc a u, F t
  have hident_nat : ∀ n : ℕ,
      ∑ r ∈ Finset.Icc a (a + (n : ℤ)), φ r * F r =
      φ (a + (n : ℤ)) * S (a + (n : ℤ)) -
        ∑ r ∈ Finset.Ico a (a + (n : ℤ)), (φ (r + 1) - φ r) * S r := by
    intro n
    induction n with
    | zero => simp [S]
    | succ k ih =>
      have hcast : a + ((k + 1 : ℕ) : ℤ) = (a + (k : ℤ)) + 1 := by push_cast; ring
      rw [hcast]
      have hIcc : Finset.Icc a ((a + (k : ℤ)) + 1) =
          insert ((a + (k : ℤ)) + 1) (Finset.Icc a (a + (k : ℤ))) := by
        ext r; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hIco : Finset.Ico a ((a + (k : ℤ)) + 1) =
          insert (a + (k : ℤ)) (Finset.Ico a (a + (k : ℤ))) := by
        ext r; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      have hnot_Icc : (a + (k : ℤ)) + 1 ∉ Finset.Icc a (a + (k : ℤ)) := by simp
      have hnot_Ico : a + (k : ℤ) ∉ Finset.Ico a (a + (k : ℤ)) := by simp
      have hS_succ : S ((a + (k : ℤ)) + 1) = S (a + (k : ℤ)) + F ((a + (k : ℤ)) + 1) := by
        dsimp only [S]
        rw [hIcc, Finset.sum_insert hnot_Icc, add_comm]
      rw [hIcc, Finset.sum_insert hnot_Icc, ih, hIco, Finset.sum_insert hnot_Ico, hS_succ]
      ring
  have hident :
      ∑ r ∈ Finset.Icc a b, φ r * F r =
      φ b * S b - ∑ r ∈ Finset.Ico a b, (φ (r + 1) - φ r) * S r := by
    have hb_eq : b = a + ((b - a).toNat : ℤ) := by omega
    conv_lhs => rw [hb_eq]
    conv_rhs => rw [hb_eq]
    exact hident_nat (b - a).toNat
  rw [hident]
  calc ‖φ b * S b - ∑ r ∈ Finset.Ico a b, (φ (r + 1) - φ r) * S r‖
      ≤ ‖φ b * S b‖ + ‖∑ r ∈ Finset.Ico a b, (φ (r + 1) - φ r) * S r‖ := norm_sub_le _ _
    _ ≤ ‖φ b‖ * ‖S b‖ + ∑ r ∈ Finset.Ico a b, ‖(φ (r + 1) - φ r) * S r‖ := by
        rw [norm_mul]
        exact add_le_add le_rfl (norm_sum_le _ _)
    _ ≤ ‖φ b‖ * B + ∑ r ∈ Finset.Ico a b, ‖φ (r + 1) - φ r‖ * B := by
        refine add_le_add
          (mul_le_mul_of_nonneg_left (hpref b (Finset.right_mem_Icc.mpr hle)) (norm_nonneg _))
          (Finset.sum_le_sum fun r hr => ?_)
        rw [norm_mul]
        have hr_mem : r ∈ Finset.Icc a b := Finset.Ico_subset_Icc_self hr
        exact mul_le_mul_of_nonneg_left (hpref r hr_mem) (norm_nonneg _)
    _ = (‖φ b‖ + ∑ r ∈ Finset.Ico a b, ‖φ (r + 1) - φ r‖) * B := by
        rw [← Finset.sum_mul, add_mul]

end Iwaniec1978
