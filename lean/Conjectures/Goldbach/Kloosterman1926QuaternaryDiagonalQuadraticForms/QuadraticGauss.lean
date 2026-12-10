import Mathlib
import Conjectures.Goldbach.Kloosterman1926QuaternaryDiagonalQuadraticForms.FareyDissection
import Conjectures.Goldbach.Kloosterman1926QuaternaryDiagonalQuadraticForms.GaussianPoisson
import Conjectures.Goldbach.Kloosterman1926QuaternaryDiagonalQuadraticForms.LocalDensity
import Conjectures.SieveParity.KloostermanPrimePowerWeil

namespace KloostermanQuaternary

open Finset
open Conjectures.SieveParity.KloostermanPrimePowerWeil_aux
open scoped BigOperators

noncomputable section

def quadraticGauss {q : ℕ} [NeZero q] (A B : ZMod q) : ℂ :=
  ∑ x : ZMod q, ZMod.stdAddChar (A * x ^ 2 + B * x)

theorem quadraticGauss_complete_square {q : ℕ} [NeZero q] (A B t : ZMod q)
    (ht : 2 * A * t = B) :
    quadraticGauss A B = ZMod.stdAddChar (-(A * t ^ 2)) * quadraticGauss A 0 := by
  unfold quadraticGauss
  rw [Finset.mul_sum]
  calc
    _ = ∑ x : ZMod q, ZMod.stdAddChar (A * (x + -t) ^ 2 + B * (x + -t)) := by
      exact (Equiv.sum_comp (Equiv.addRight (-t)) _).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro x _
      rw [← AddChar.map_add_eq_mul, ← ht]
      congr 1
      ring

theorem quadraticGauss_crt {m n : ℕ} [NeZero m] [NeZero n] (h : m.Coprime n)
    (A B : ZMod (m * n)) :
    quadraticGauss A B =
      quadraticGauss ((m.gcdB n : ZMod m) * (ZMod.chineseRemainder h A).1)
        ((m.gcdB n : ZMod m) * (ZMod.chineseRemainder h B).1) *
      quadraticGauss ((m.gcdA n : ZMod n) * (ZMod.chineseRemainder h A).2)
        ((m.gcdA n : ZMod n) * (ZMod.chineseRemainder h B).2) := by
  let e := ZMod.chineseRemainder h
  let f : ZMod (m * n) →+* ZMod m := (RingHom.fst _ _).comp e.toRingHom
  let g : ZMod (m * n) →+* ZMod n := (RingHom.snd _ _).comp e.toRingHom
  let H : ZMod m × ZMod n → ℂ := fun p =>
    ZMod.stdAddChar ((m.gcdB n : ZMod m) * f A * p.1 ^ 2 + (m.gcdB n : ZMod m) * f B * p.1) *
    ZMod.stdAddChar ((m.gcdA n : ZMod n) * g A * p.2 ^ 2 + (m.gcdA n : ZMod n) * g B * p.2)
  unfold quadraticGauss
  rw [sum_mul]
  simp_rw [mul_sum]
  change _ = ∑ x : ZMod m, ∑ y : ZMod n, H (x, y)
  rw [← Fintype.sum_prod_type H]
  apply Fintype.sum_equiv e.toEquiv
  intro x
  rw [stdAddChar_crt m n h]
  change ZMod.stdAddChar ((m.gcdB n : ZMod m) * f (A * x ^ 2 + B * x)) *
    ZMod.stdAddChar ((m.gcdA n : ZMod n) * g (A * x ^ 2 + B * x)) = H (e x)
  change _ = ZMod.stdAddChar ((m.gcdB n : ZMod m) * f A * (f x) ^ 2 +
      (m.gcdB n : ZMod m) * f B * f x) *
    ZMod.stdAddChar ((m.gcdA n : ZMod n) * g A * (g x) ^ 2 +
      (m.gcdA n : ZMod n) * g B * g x)
  simp only [map_add, map_mul, map_pow]
  congr 2 <;> ring

private def binaryIsometry {R : Type*} [CommRing R] (r u v : R) (h : Rˣ)
    (heq : u ^ 2 + r * v ^ 2 = ↑h) : R × R ≃ R × R where
  toFun p := (u * p.1 - r * v * p.2, v * p.1 + u * p.2)
  invFun p := (↑h⁻¹ * (u * p.1 + r * v * p.2), ↑h⁻¹ * (u * p.2 - v * p.1))
  left_inv p := by
    apply Prod.ext
    · change ↑h⁻¹ * (u * (u * p.1 - r * v * p.2) + r * v * (v * p.1 + u * p.2)) = p.1
      rw [show u * (u * p.1 - r * v * p.2) + r * v * (v * p.1 + u * p.2) =
        (u ^ 2 + r * v ^ 2) * p.1 by ring, heq, ← mul_assoc, Units.inv_mul, one_mul]
    · change ↑h⁻¹ * (u * (v * p.1 + u * p.2) - v * (u * p.1 - r * v * p.2)) = p.2
      rw [show u * (v * p.1 + u * p.2) - v * (u * p.1 - r * v * p.2) =
        (u ^ 2 + r * v ^ 2) * p.2 by ring, heq, ← mul_assoc, Units.inv_mul, one_mul]
  right_inv p := by
    apply Prod.ext
    · change u * (↑h⁻¹ * (u * p.1 + r * v * p.2)) -
        r * v * (↑h⁻¹ * (u * p.2 - v * p.1)) = p.1
      rw [show u * (↑h⁻¹ * (u * p.1 + r * v * p.2)) -
        r * v * (↑h⁻¹ * (u * p.2 - v * p.1)) =
        ↑h⁻¹ * ((u ^ 2 + r * v ^ 2) * p.1) by ring, heq, ← mul_assoc, Units.inv_mul, one_mul]
    · change v * (↑h⁻¹ * (u * p.1 + r * v * p.2)) +
        u * (↑h⁻¹ * (u * p.2 - v * p.1)) = p.2
      rw [show v * (↑h⁻¹ * (u * p.1 + r * v * p.2)) +
        u * (↑h⁻¹ * (u * p.2 - v * p.1)) =
        ↑h⁻¹ * ((u ^ 2 + r * v ^ 2) * p.2) by ring, heq, ← mul_assoc, Units.inv_mul, one_mul]

theorem quadraticGauss_mul_binary_isometry {q : ℕ} [NeZero q] (A r u v : ZMod q)
    (h : (ZMod q)ˣ) (heq : u ^ 2 + r * v ^ 2 = ↑h) :
    quadraticGauss ((h : ZMod q) * A) 0 * quadraticGauss ((h : ZMod q) * (A * r)) 0 =
      quadraticGauss A 0 * quadraticGauss (A * r) 0 := by
  let e := binaryIsometry r u v h heq
  let ψ : AddChar (ZMod q) ℂ := ZMod.stdAddChar
  have hprod (a b : ZMod q) :
      quadraticGauss a 0 * quadraticGauss b 0 =
        ∑ x : ZMod q × ZMod q, ψ (a * x.1 ^ 2 + b * x.2 ^ 2) := by
    unfold quadraticGauss
    rw [sum_mul]
    simp_rw [mul_sum, zero_mul, add_zero, Fintype.sum_prod_type, AddChar.map_add_eq_mul, ψ]
  rw [hprod, hprod]
  have he := Equiv.sum_comp e (fun x : ZMod q × ZMod q => ψ (A * x.1 ^ 2 + (A * r) * x.2 ^ 2))
  rw [← he]
  refine sum_congr rfl fun x _ => ?_
  congr 1
  change (h : ZMod q) * A * x.1 ^ 2 + (h : ZMod q) * (A * r) * x.2 ^ 2 =
    A * (u * x.1 - r * v * x.2) ^ 2 + A * r * (v * x.1 + u * x.2) ^ 2
  rw [← heq]
  ring

theorem quadraticGauss_mul_common_unit {q : ℕ} [NeZero q] (hq : Odd q)
    (A B h : (ZMod q)ˣ) :
    quadraticGauss (h.val * A.val) 0 * quadraticGauss (h.val * B.val) 0 =
      quadraticGauss (A : ZMod q) 0 * quadraticGauss (B : ZMod q) 0 := by
  let r := A⁻¹ * B
  have hr : (A : ZMod q) * (r : ZMod q) = B.val := by
    change (A : ZMod q) * ↑(A⁻¹ * B) = B.val
    rw [← Units.val_mul, mul_inv_cancel_left]
  obtain ⟨u, v, huv⟩ := binary_odd_modulus_represents_unit hq isUnit_one r.isUnit h.isUnit
  rw [one_mul] at huv
  simpa only [hr] using quadraticGauss_mul_binary_isometry (A : ZMod q) r u v h huv

theorem quadraticGauss_mul_four_common_unit {q : ℕ} [NeZero q] (hq : Odd q)
    (A : Fin 4 → (ZMod q)ˣ) (h : (ZMod q)ˣ) :
    (∏ i, quadraticGauss (h.val * (A i).val) 0) = ∏ i, quadraticGauss (A i : ZMod q) 0 := by
  rw [Fin.prod_univ_four, Fin.prod_univ_four]
  rw [mul_assoc (_ * _) _ _, mul_assoc (_ * _) _ _,
    quadraticGauss_mul_common_unit hq (A 0) (A 1) h,
    quadraticGauss_mul_common_unit hq (A 2) (A 3) h]

theorem quadraticGauss_mul_four_phase {q : ℕ} [NeZero q] (hq : Odd q)
    (two : (ZMod q)ˣ) (htwo : (two : ZMod q) = 2) (A : Fin 4 → (ZMod q)ˣ)
    (B : Fin 4 → ZMod q) (h : (ZMod q)ˣ) :
    (∏ i, quadraticGauss (h.val * (A i).val) (B i)) =
      ZMod.stdAddChar
        (-(∑ i, (A i : ZMod q) * (((two * A i)⁻¹ : (ZMod q)ˣ) * B i) ^ 2) *
          ((h⁻¹).val : ZMod q)) *
        ∏ i, quadraticGauss (A i : ZMod q) 0 := by
  let b (i : Fin 4) : ZMod q := ((two * A i)⁻¹ : (ZMod q)ˣ) * B i
  have hphase (i : Fin 4) :
      quadraticGauss (h.val * (A i).val) (B i) =
        ZMod.stdAddChar (-((A i : ZMod q) * b i ^ 2 * (h⁻¹).val)) *
          quadraticGauss (h.val * (A i).val) 0 := by
    let t := ((h⁻¹).val : ZMod q) * b i
    have ht : 2 * ((h : ZMod q) * (A i).val) * t = B i := by
      have hu : (h : ZMod q) * (h⁻¹).val = 1 := Units.mul_inv h
      change 2 * ((h : ZMod q) * (A i).val) * ((h⁻¹).val * (↑((two * A i)⁻¹) * B i)) = _
      rw [show 2 * ((h : ZMod q) * (A i).val) * ((h⁻¹).val * (↑((two * A i)⁻¹) * B i)) =
        ((h : ZMod q) * (h⁻¹).val) * (((two : ZMod q) * (A i).val) * ↑((two * A i)⁻¹)) * B i by
        rw [htwo]; ring, hu, ← Units.val_mul, Units.mul_inv, mul_one, one_mul]
    rw [quadraticGauss_complete_square _ _ _ ht]
    have hh : (h : ZMod q) * (h⁻¹).val = 1 := Units.mul_inv h
    congr 2
    change -(h.val * (A i).val * ((h⁻¹).val * b i) ^ 2) = _
    calc
      _ = -(((h : ZMod q) * (h⁻¹).val) * ((A i : ZMod q) * b i ^ 2 * (h⁻¹).val)) := by ring
      _ = _ := by rw [hh, one_mul]
  simp_rw [hphase]
  rw [Finset.prod_mul_distrib, quadraticGauss_mul_four_common_unit hq]
  simp only [Fin.prod_univ_four, Fin.sum_univ_four, ← AddChar.map_add_eq_mul]
  congr 2
  dsimp [b]
  ring

private theorem gauss_product_eq_vector_sum {q : ℕ} [NeZero q] (A : Fin 4 → ℤ)
    (N : ℤ) (h : ZMod q) :
    ZMod.stdAddChar (-(N : ZMod q) * h) *
      (∏ i, quadraticGauss (h * (A i : ZMod q)) 0) =
      ∑ x : Fin 4 → ZMod q, ZMod.stdAddChar ((∑ i, (A i : ZMod q) * x i ^ 2 -
        (N : ZMod q)) * h) := by
  classical
  simp only [quadraticGauss, zero_mul, add_zero]
  rw [Fintype.prod_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [Fin.prod_univ_four, Fin.sum_univ_four, ← AddChar.map_add_eq_mul]
  congr 1
  ring

theorem localSolutionCount_fourier {q : ℕ} [NeZero q] (A : Fin 4 → ℤ) (N : ℤ) :
    (∑ h : ZMod q, ZMod.stdAddChar (-(N : ZMod q) * h) *
      (∏ i, quadraticGauss (h * (A i : ZMod q)) 0)) =
      (q : ℂ) * localSolutionCount A N q := by
  classical
  simp_rw [gauss_product_eq_vector_sum]
  rw [Finset.sum_comm]
  simp_rw [mul_comm (∑ i, (A i : ZMod q) * _ ^ 2 - (N : ZMod q)),
    AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar q), ZMod.card, sub_eq_zero]
  unfold localSolutionCount
  rw [Fintype.card_subtype]
  simp only [Nat.cast_ite, Nat.cast_zero]
  rw [← Finset.sum_filter]
  simp [mul_comm]

def diagonalGaussFrequency {q : ℕ} [NeZero q] (A : Fin 4 → ℤ) (N : ℤ) (h : ZMod q) : ℂ :=
  ZMod.stdAddChar (-(N : ZMod q) * h) * ∏ i, quadraticGauss (h * (A i : ZMod q)) 0

def primitiveGaussCoefficient (A : Fin 4 → ℤ) (N : ℤ) (q : ℕ) [NeZero q] : ℂ :=
  (∑ u : (ZMod q)ˣ, diagonalGaussFrequency A N (u : ZMod q)) / (q : ℂ) ^ 4

private theorem diagonalGaussFrequency_lift (A : Fin 4 → ℤ) (N : ℤ) (q r : ℕ)
    [NeZero q] [NeZero r] (h : ZMod q) :
    diagonalGaussFrequency A N ((r * h.val : ℕ) : ZMod (q * r)) =
      (r : ℂ) ^ 4 * diagonalGaussFrequency A N h := by
  have hG (i : Fin 4) :
      quadraticGauss (((r * h.val : ℕ) : ZMod (q * r)) * (A i : ZMod (q * r))) 0 =
        (r : ℂ) * quadraticGauss (h * (A i : ZMod q)) 0 := by
    unfold quadraticGauss
    simp only [zero_mul, add_zero, Nat.cast_mul]
    simp_rw [mul_assoc (r : ZMod (q * r)), stdAddChar_mul_modulus_cast,
      map_mul, map_pow, map_natCast, map_intCast, ZMod.natCast_zmod_val]
    exact oddPrimePower_sum_reduction q r (fun x => ZMod.stdAddChar (h * (A i : ZMod q) * x ^ 2))
  have hphase :
      ZMod.stdAddChar (-(N : ZMod (q * r)) * ((r * h.val : ℕ) : ZMod (q * r))) =
        ZMod.stdAddChar (-(N : ZMod q) * h) := by
    rw [Nat.cast_mul, mul_left_comm, stdAddChar_mul_modulus_cast, map_mul, map_neg,
      map_intCast, map_natCast, ZMod.natCast_zmod_val]
  unfold diagonalGaussFrequency
  rw [hphase]
  simp only [hG, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  ring

private theorem isUnit_cast_prime_power_mul {p : ℕ} (hp : p.Prime) (k n : ℕ) :
    IsUnit (n : ZMod (p ^ k * p)) ↔ ¬ p ∣ n := by
  rw [ZMod.isUnit_iff_coprime, ← pow_succ, Nat.coprime_pow_right_iff (Nat.succ_pos _),
    Nat.coprime_comm, hp.coprime_iff_not_dvd]

private def primePowerNonunitEquiv (p : ℕ) [Fact p.Prime] (k : ℕ) :
    ZMod (p ^ k) ≃ {u : ZMod (p ^ k * p) // ¬ IsUnit u} where
  toFun h := ⟨(p * h.val : ℕ), fun hu =>
    ((isUnit_cast_prime_power_mul (Fact.out : p.Prime) k _).mp hu) (dvd_mul_right _ _)⟩
  invFun h := (h.val.val / p : ℕ)
  left_inv h := by
    have hp := (Fact.out : p.Prime).pos
    have hlt : p * h.val < p ^ k * p := by
      rw [mul_comm (p ^ k)]
      exact Nat.mul_lt_mul_of_pos_left (ZMod.val_lt h) hp
    change (((((p * h.val : ℕ) : ZMod (p ^ k * p)).val / p : ℕ) : ZMod (p ^ k))) = h
    rw [ZMod.val_cast_of_lt hlt, Nat.mul_div_cancel_left _ hp, ZMod.natCast_zmod_val]
  right_inv h := by
    have hp := (Fact.out : p.Prime).pos
    have hlt : h.val.val / p < p ^ k := (Nat.div_lt_iff_lt_mul hp).mpr (ZMod.val_lt _)
    have hd : p ∣ h.val.val := by
      by_contra hd
      exact h.property (by
        rw [← ZMod.natCast_zmod_val h.val]
        exact (isUnit_cast_prime_power_mul (Fact.out : p.Prime) k _).mpr hd)
    apply Subtype.ext
    change ((p * (((h.val.val / p : ℕ) : ZMod (p ^ k)).val) : ℕ) : ZMod (p ^ k * p)) = h.val
    rw [ZMod.val_cast_of_lt hlt, Nat.mul_div_cancel' hd, ZMod.natCast_zmod_val]

private def unitSubtypeEquiv {R : Type*} [Monoid R] : Rˣ ≃ {u : R // IsUnit u} where
  toFun u := ⟨u.val, u.isUnit⟩
  invFun u := u.property.unit
  left_inv u := Units.ext (u.isUnit.unit_spec)
  right_inv u := Subtype.ext (u.property.unit_spec)

theorem primitiveGaussCoefficient_prime_power (A : Fin 4 → ℤ) (N : ℤ) (p : ℕ)
    [Fact p.Prime] (k : ℕ) :
    primitiveGaussCoefficient A N (p ^ k * p) =
      (localSolutionCount A N (p ^ k * p) : ℂ) / ((p ^ k * p : ℕ) : ℂ) ^ 3 -
        (localSolutionCount A N (p ^ k) : ℂ) / ((p ^ k : ℕ) : ℂ) ^ 3 := by
  classical
  let m := p ^ k
  let q := p ^ k * p
  let F : ZMod q → ℂ := diagonalGaussFrequency A N
  have hU : (∑ u : (ZMod q)ˣ, F (u : ZMod q)) = ∑ u : {u : ZMod q // IsUnit u}, F u.val :=
    Fintype.sum_equiv unitSubtypeEquiv _ _ fun _ => rfl
  have hV : (∑ u : {u : ZMod q // ¬ IsUnit u}, F u.val) =
      (p : ℂ) ^ 4 * ∑ h : ZMod m, diagonalGaussFrequency A N h := by
    rw [Finset.mul_sum]
    apply Fintype.sum_equiv (primePowerNonunitEquiv p k).symm
    intro u
    have hu := (primePowerNonunitEquiv p k).apply_symm_apply u
    conv_lhs => rw [← hu]
    exact diagonalGaussFrequency_lift A N m p _
  have hsplit := Fintype.sum_subtype_add_sum_subtype (fun u : ZMod q => IsUnit u) F
  rw [← hU, hV] at hsplit
  have hfull : (∑ h : ZMod q, F h) = (q : ℂ) * localSolutionCount A N q :=
    localSolutionCount_fourier A N
  have hfull_m : (∑ h : ZMod m, diagonalGaussFrequency A N h) =
      (m : ℂ) * localSolutionCount A N m := localSolutionCount_fourier A N
  have hsum := eq_sub_of_add_eq (hsplit.trans hfull)
  change (∑ u : (ZMod q)ˣ, F (u : ZMod q)) / (q : ℂ) ^ 4 =
    (localSolutionCount A N q : ℂ) / (q : ℂ) ^ 3 -
      (localSolutionCount A N m : ℂ) / (m : ℂ) ^ 3
  rw [hsum, hfull_m]
  have hq : (q : ℂ) = (m : ℂ) * (p : ℂ) := Nat.cast_mul _ _
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hm0 : (m : ℂ) ≠ 0 := by
    exact_mod_cast (pow_ne_zero k (Fact.out : p.Prime).ne_zero)
  generalize localSolutionCount A N q = u
  generalize localSolutionCount A N m = v
  rw [hq]
  field_simp


/-- Completion of the four quadratic Gauss factors on a one-sided Farey arc. -/
theorem farey_four_gauss_weil {Q r s : ℕ} [NeZero r] [NeZero s]
    (h : r.Coprime s) (hs : Odd s) (A : Fin 4 → ℕ) (hA : ∀ i, 0 < A i)
    (hAs : ∀ i, (A i).Coprime s) (B : Fin 4 → ZMod (r * s)) (N : ℤ)
    (e : (ZMod (r * s))ˣ) {t : ℝ} (ht : 0 < t) :
    ‖∑ u : (ZMod (r * s))ˣ, if t ≤ fareyWidth Q (r * s) ((e : ZMod (r * s)) * ↑(u⁻¹)) then
      ZMod.stdAddChar ((N : ZMod (r * s)) * (u : ZMod (r * s))) *
        ∏ i, quadraticGauss ((u : ZMod (r * s)) * (A i : ZMod (r * s))) (B i) else 0‖ ≤
      (3 + 2 * Real.log (r * s : ℕ)) *
        ((r : ℝ) * (∏ i, Real.sqrt ((r : ℝ) * (2 * (A i : ℝ)))) *
          ((s.divisors.card : ℝ) * Real.sqrt (s.gcd N.natAbs) * Real.sqrt s)) * (s : ℝ) ^ 2 := by
  classical
  let crt := ZMod.chineseRemainder h
  let f : ZMod (r * s) →+* ZMod r := (RingHom.fst _ _).comp crt.toRingHom
  let g : ZMod (r * s) →+* ZMod s := (RingHom.snd _ _).comp crt.toRingHom
  let fr := Units.map f.toMonoidHom
  let gs := Units.map g.toMonoidHom
  let kr := r.gcdB s
  let ks := r.gcdA s
  have hk := Conjectures.SieveParity.KloostermanGeneralWeilBound_aux.localGlobal_bezout_coprime r s h
  have hkr : IsUnit (kr : ZMod r) := ZMod.isUnit_intCast_iff_isCoprime kr r |>.mpr
    (Int.isCoprime_iff_gcd_eq_one.mpr (by simpa [Int.gcd_def, kr] using hk.1.gcd_eq_one))
  have hks : IsUnit (ks : ZMod s) := ZMod.isUnit_intCast_iff_isCoprime ks s |>.mpr
    (Int.isCoprime_iff_gcd_eq_one.mpr (by simpa [Int.gcd_def, ks] using hk.2.gcd_eq_one))
  let two : (ZMod s)ˣ := ZMod.unitOfCoprime 2 (Nat.coprime_two_left.mpr hs)
  have htwo : (two : ZMod s) = 2 := ZMod.coe_unitOfCoprime ..
  let As (i : Fin 4) : (ZMod s)ˣ := hks.unit * ZMod.unitOfCoprime (A i) (hAs i)
  let Bs (i : Fin 4) : ZMod s := (ks : ZMod s) * g (B i)
  have hAs' (i : Fin 4) : (As i : ZMod s) = (ks : ZMod s) * (A i : ZMod s) := by
    simp only [As, Units.val_mul, IsUnit.unit_spec, ZMod.coe_unitOfCoprime]
  let P : ZMod s := -(∑ i, (As i : ZMod s) * (((two * As i)⁻¹ : (ZMod s)ˣ) * Bs i) ^ 2)
  let C : ℂ := ∏ i, quadraticGauss (As i : ZMod s) 0
  let d : ℤ := N * ks * ((gs e : ZMod s).val : ℤ)
  let m : ZMod s := P * (↑((gs e)⁻¹) : ZMod s)
  let W (v : ZMod r) : ℂ := if IsUnit v then
      ZMod.stdAddChar ((N : ZMod r) * (kr : ZMod r) * (fr e : ZMod r) * v⁻¹) *
        ∏ i, quadraticGauss (((kr : ZMod r) * (fr e : ZMod r) * v⁻¹) * (A i : ZMod r))
          ((kr : ZMod r) * f (B i)) else 0
  let Amp : ℝ := ∏ i, Real.sqrt ((r : ℝ) * (2 * (A i : ℝ)))
  have hW (v : ZMod r) : ‖W v‖ ≤ Amp := by
    dsimp only [W, Amp]
    split_ifs with hu
    · rw [norm_mul, stdAddChar_norm, one_mul, norm_prod]
      apply prod_le_prod₀ (fun _ _ => norm_nonneg _)
      intro i _
      have hv : IsUnit v⁻¹ := by
        obtain ⟨vu, rfl⟩ := hu
        rw [ZMod.inv_coe_unit]
        exact (vu⁻¹).isUnit
      exact zmodQuadraticGauss_norm_le_two_mul r (A i) (hA i) _ _
        ((hkr.mul (fr e).isUnit).mul hv)
    · rw [norm_zero]
      positivity
  have hC : ‖C‖ = (s : ℝ) ^ 2 := by
    unfold C
    rw [norm_prod]
    calc
      _ = ∏ _i : Fin 4, Real.sqrt (s : ℝ) := by
        apply prod_congr rfl
        intro i _
        exact zmodQuadraticGauss_norm_eq_of_isUnit s _ _ (htwo ▸ two.isUnit.mul (As i).isUnit)
      _ = _ := by
        rw [prod_const, card_univ, Fintype.card_fin, show (4 : ℕ) = 2 * 2 by decide,
          pow_mul, Real.sq_sqrt (Nat.cast_nonneg _)]
  have hd : s.gcd d.natAbs = s.gcd N.natAbs := by
    have hec := ZMod.val_coe_unit_coprime (gs e)
    unfold d
    rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast,
      hec.gcd_mul_right_cancel_right, hk.2.symm.gcd_mul_right_cancel_right]
  have hF (v : ZMod (r * s)) (hv : ¬ IsUnit v) : fareyCrtPhase h W m d v = 0 := by
    have hnot : ¬ (IsUnit (f v) ∧ IsUnit (g v)) := by
      intro hh
      have hu : IsUnit (crt v) := Prod.isUnit_iff.mpr hh
      have hu' := hu.map crt.symm.toRingHom
      change IsUnit (crt.symm (crt v)) at hu'
      rw [crt.symm_apply_apply] at hu'
      exact hv hu'
    rcases not_and_or.mp hnot with hfr | hgs
    · change W (f v) * (ZMod.stdAddChar (m * g v) * reciprocalPhase s d (g v)) = 0
      simp only [W, hfr, ite_false, zero_mul]
    · change W (f v) * (ZMod.stdAddChar (m * g v) * reciprocalPhase s d (g v)) = 0
      simp only [reciprocalPhase, hgs, ite_false, mul_zero]
  let E := (Equiv.inv ((ZMod (r * s))ˣ)).trans (Equiv.mulLeft e)
  let U (u : (ZMod (r * s))ˣ) := ZMod.stdAddChar ((N : ZMod (r * s)) * (u : ZMod (r * s))) *
    ∏ i, quadraticGauss ((u : ZMod (r * s)) * (A i : ZMod (r * s))) (B i)
  have hpoint (v : (ZMod (r * s))ˣ) : U (E v) = fareyCrtPhase h W m d (v : ZMod (r * s)) * C := by
    let x := E v
    have hfx : f (x : ZMod (r * s)) = (fr e : ZMod r) * (f (v : ZMod (r * s)))⁻¹ := by
      show f (((e : ZMod (r * s)) * (↑(v⁻¹) : ZMod (r * s)))) = _
      rw [map_mul, ← ZMod.inv_coe_unit, zmod_map_inv_of_isUnit _ v.isUnit]
      rfl
    have hgx : gs x = gs e * (gs v)⁻¹ := by
      change gs (e * v⁻¹) = _
      rw [map_mul, map_inv]
    have hG (i : Fin 4) : quadraticGauss ((x : ZMod (r * s)) * (A i : ZMod (r * s))) (B i) =
        quadraticGauss (((kr : ZMod r) * f (x : ZMod (r * s))) * (A i : ZMod r)) ((kr : ZMod r) * f (B i)) *
          quadraticGauss ((gs x : ZMod s) * (As i : ZMod s)) (Bs i) := by
      rw [quadraticGauss_crt h]
      change quadraticGauss ((kr : ZMod r) * f ((x : ZMod (r * s)) * (A i : ZMod (r * s))))
          ((kr : ZMod r) * f (B i)) *
        quadraticGauss ((ks : ZMod s) * g ((x : ZMod (r * s)) * (A i : ZMod (r * s)))) (Bs i) = _
      simp only [map_mul, map_natCast, hAs']
      change quadraticGauss _ _ * quadraticGauss ((ks : ZMod s) * (g (x : ZMod (r * s)) * (A i : ZMod s))) _ =
        quadraticGauss _ _ * quadraticGauss (g (x : ZMod (r * s)) * ((ks : ZMod s) * (A i : ZMod s))) _
      congr 2 <;> ring
    have hchar : ZMod.stdAddChar ((N : ZMod (r * s)) * (x : ZMod (r * s))) =
        ZMod.stdAddChar ((N : ZMod r) * (kr : ZMod r) * f (x : ZMod (r * s))) *
          ZMod.stdAddChar ((N : ZMod s) * (ks : ZMod s) * (gs x : ZMod s)) := by
      rw [stdAddChar_crt r s h]
      change ZMod.stdAddChar ((kr : ZMod r) * f ((N : ZMod (r * s)) * (x : ZMod (r * s)))) *
          ZMod.stdAddChar ((ks : ZMod s) * g ((N : ZMod (r * s)) * (x : ZMod (r * s)))) = _
      simp only [map_mul, map_intCast]
      rw [show g (x : ZMod (r * s)) = (gs x : ZMod s) from rfl]
      congr 2 <;> ring
    change U x = _
    unfold U
    rw [hchar]
    simp_rw [hG]
    rw [prod_mul_distrib, quadraticGauss_mul_four_phase hs two htwo As Bs (gs x)]
    change _ = W (f (v : ZMod (r * s))) *
      (ZMod.stdAddChar (m * g (v : ZMod (r * s))) * reciprocalPhase s d (g (v : ZMod (r * s)))) * C
    have hfr : IsUnit (f (v : ZMod (r * s))) := (fr v).isUnit
    have hgs : IsUnit (g (v : ZMod (r * s))) := (gs v).isUnit
    simp only [W, hfr, ite_true, reciprocalPhase, hgs, hfx]
    rw [hgx, mul_inv_rev, inv_inv]
    simp only [Units.val_mul, d, m, Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val]
    rw [show g (v : ZMod (r * s)) = (gs v : ZMod s) from rfl, ZMod.inv_coe_unit (gs v)]
    have hm : P * ((gs v : ZMod s) * (↑((gs e)⁻¹) : ZMod s)) =
        P * (↑((gs e)⁻¹) : ZMod s) * (gs v : ZMod s) := by ring
    rw [hm]
    simp only [C, ← mul_assoc]
    ring
  have hreindex : (∑ u : (ZMod (r * s))ˣ,
      if t ≤ fareyWidth Q (r * s) ((e : ZMod (r * s)) * ↑(u⁻¹)) then U u else 0) =
      (∑ v : ZMod (r * s), if t ≤ fareyWidth Q (r * s) v then fareyCrtPhase h W m d v else 0) * C := by
    rw [sum_farey_cutoff_eq_units_of_support _ hF, sum_mul]
    have heq (v : (ZMod (r * s))ˣ) : (e : ZMod (r * s)) * ↑((E v)⁻¹) = (v : ZMod (r * s)) := by
      change (e : ZMod (r * s)) * ↑((e * v⁻¹)⁻¹) = _
      rw [← Units.val_mul, mul_inv_rev, inv_inv, ← mul_assoc, mul_comm e v, mul_assoc,
        mul_inv_cancel, mul_one]
    let H (u : (ZMod (r * s))ˣ) := if t ≤ fareyWidth Q (r * s) ((e : ZMod (r * s)) * ↑(u⁻¹)) then U u else 0
    change (∑ u, H u) = _
    rw [← Equiv.sum_comp E H]
    apply sum_congr rfl
    intro v _
    dsimp only [H]
    rw [heq, hpoint]
    split_ifs <;> simp
  change ‖∑ u : (ZMod (r * s))ˣ,
      if t ≤ fareyWidth Q (r * s) ((e : ZMod (r * s)) * ↑(u⁻¹)) then U u else 0‖ ≤ _
  rw [hreindex, norm_mul, hC]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  simpa only [hd] using farey_weighted_crt_weil h W m d ht hW


private theorem sum_over_pair_mul {X Y : Type*} [Fintype X] [Fintype Y]
    (F : X → ℂ) (G : Y → ℂ) :
    (∑ p : X × Y, F p.1 * G p.2) = (∑ x, F x) * ∑ y, G y := by
  rw [Fintype.sum_prod_type, sum_mul]
  exact sum_congr rfl fun x _ => (mul_sum (Finset.univ : Finset Y) G (F x)).symm

set_option maxHeartbeats 1000000 in
theorem primitiveGaussCoefficient_mul {m n : ℕ} [NeZero m] [NeZero n]
    (h : m.Coprime n) (A : Fin 4 → ℤ) (N : ℤ) :
    primitiveGaussCoefficient A N (m * n) =
      primitiveGaussCoefficient A N m * primitiveGaussCoefficient A N n := by
  let e := ZMod.chineseRemainder h
  let f : ZMod (m * n) →+* ZMod m := (RingHom.fst _ _).comp e.toRingHom
  let g : ZMod (m * n) →+* ZMod n := (RingHom.snd _ _).comp e.toRingHom
  have hb : (m : ℤ) * m.gcdA n + (n : ℤ) * m.gcdB n = 1 := by
    simpa [h.gcd_eq_one] using (Nat.gcd_eq_gcd_ab m n).symm
  have hm : (n : ZMod m) * (m.gcdB n : ZMod m) = 1 := by
    have hh := congrArg (fun z : ℤ => (z : ZMod m)) hb
    simpa [Int.cast_natCast] using hh
  have hn : (m : ZMod n) * (m.gcdA n : ZMod n) = 1 := by
    have hh := congrArg (fun z : ℤ => (z : ZMod n)) hb
    simpa [Int.cast_natCast] using hh
  let u : (ZMod m)ˣ := ⟨(m.gcdB n : ZMod m), n, by rw [mul_comm, hm], hm⟩
  let v : (ZMod n)ˣ := ⟨(m.gcdA n : ZMod n), m, by rw [mul_comm, hn], hn⟩
  let e' : (ZMod (m * n))ˣ ≃ (ZMod m)ˣ × (ZMod n)ˣ :=
    ((Units.mapEquiv e.toMulEquiv).trans MulEquiv.prodUnits).toEquiv.trans
      (Equiv.prodCongr (Equiv.mulLeft u) (Equiv.mulLeft v))
  have he' (x : (ZMod (m * n))ˣ) :
      ((e' x).1.val, (e' x).2.val) =
        ((m.gcdB n : ZMod m) * f (x : ZMod (m * n)),
          (m.gcdA n : ZMod n) * g (x : ZMod (m * n))) := rfl
  have hx (x : ZMod (m * n)) :
      diagonalGaussFrequency A N x =
        diagonalGaussFrequency A N ((m.gcdB n : ZMod m) * f x) *
          diagonalGaussFrequency A N ((m.gcdA n : ZMod n) * g x) := by
    let a := (m.gcdB n : ZMod m) * f x
    let b := (m.gcdA n : ZMod n) * g x
    have hG (i : Fin 4) : quadraticGauss (x * (A i : ZMod (m * n))) 0 =
        quadraticGauss (a * (A i : ZMod m)) 0 * quadraticGauss (b * (A i : ZMod n)) 0 := by
      have he := quadraticGauss_crt h (x * (A i : ZMod (m * n))) 0
      change quadraticGauss (x * (A i : ZMod (m * n))) 0 =
        quadraticGauss ((m.gcdB n : ZMod m) * f (x * (A i : ZMod (m * n))))
          ((m.gcdB n : ZMod m) * f 0) *
        quadraticGauss ((m.gcdA n : ZMod n) * g (x * (A i : ZMod (m * n))))
          ((m.gcdA n : ZMod n) * g 0) at he
      simpa only [a, b, map_mul, map_zero, mul_zero, map_intCast, mul_assoc] using he
    have hC : ZMod.stdAddChar (-(N : ZMod (m * n)) * x) =
        ZMod.stdAddChar (-(N : ZMod m) * a) * ZMod.stdAddChar (-(N : ZMod n) * b) := by
      have hc := stdAddChar_crt m n h (-(N : ZMod (m * n)) * x)
      change ZMod.stdAddChar (-(N : ZMod (m * n)) * x) =
        ZMod.stdAddChar ((m.gcdB n : ZMod m) * f (-(N : ZMod (m * n)) * x)) *
        ZMod.stdAddChar ((m.gcdA n : ZMod n) * g (-(N : ZMod (m * n)) * x)) at hc
      simp only [map_mul, map_neg, map_intCast] at hc
      calc
        _ = _ := hc
        _ = _ := by
          dsimp only [a, b]
          congr 2 <;> ring
    have hP :
        (∏ i : Fin 4, quadraticGauss (x * (A i : ZMod (m * n))) 0) =
          (∏ i : Fin 4, quadraticGauss (a * (A i : ZMod m)) 0) *
            ∏ i : Fin 4, quadraticGauss (b * (A i : ZMod n)) 0 :=
      (Finset.prod_congr rfl (fun i _ => hG i)).trans (Finset.prod_mul_distrib)
    change diagonalGaussFrequency A N x = diagonalGaussFrequency A N a * diagonalGaussFrequency A N b
    unfold diagonalGaussFrequency
    exact (congrArg₂ (· * ·) hC hP).trans (mul_mul_mul_comm _ _ _ _)
  have hfreq (x : (ZMod (m * n))ˣ) :
      diagonalGaussFrequency A N (x : ZMod (m * n)) =
        diagonalGaussFrequency A N (e' x).1.val * diagonalGaussFrequency A N (e' x).2.val := by
    have hfst : (e' x).1.val = (m.gcdB n : ZMod m) * f x.val := congrArg Prod.fst (he' x)
    have hsnd : (e' x).2.val = (m.gcdA n : ZMod n) * g x.val := congrArg Prod.snd (he' x)
    rw [hfst, hsnd]
    exact hx x.val
  have hsum :
      (∑ x : (ZMod (m * n))ˣ, diagonalGaussFrequency A N x.val) =
        (∑ x : (ZMod m)ˣ, diagonalGaussFrequency A N x.val) *
          (∑ y : (ZMod n)ˣ, diagonalGaussFrequency A N y.val) := by
    let F (x : (ZMod m)ˣ) : ℂ := diagonalGaussFrequency A N x.val
    let G (y : (ZMod n)ˣ) : ℂ := diagonalGaussFrequency A N y.val
    have hr : (∑ x : (ZMod (m * n))ˣ, diagonalGaussFrequency A N x.val) =
        ∑ p : (ZMod m)ˣ × (ZMod n)ˣ, F p.1 * G p.2 :=
      Fintype.sum_equiv e' _ _ hfreq
    exact hr.trans (sum_over_pair_mul F G)
  unfold primitiveGaussCoefficient
  rw [hsum, Nat.cast_mul, mul_pow, div_mul_div_comm]

def singularCoefficient (A : Fin 4 → ℤ) (N : ℤ) (q : ℕ) : ℂ :=
  if hq : q = 0 then 0 else
    letI : NeZero q := ⟨hq⟩
    primitiveGaussCoefficient A N q

theorem singularCoefficient_of_neZero (A : Fin 4 → ℤ) (N : ℤ) (q : ℕ) [NeZero q] :
    singularCoefficient A N q = primitiveGaussCoefficient A N q := by
  simp [singularCoefficient, NeZero.ne q]

@[simp] theorem singularCoefficient_zero (A : Fin 4 → ℤ) (N : ℤ) :
    singularCoefficient A N 0 = 0 := by
  simp [singularCoefficient]

@[simp] theorem singularCoefficient_one (A : Fin 4 → ℤ) (N : ℤ) :
    singularCoefficient A N 1 = 1 := by
  rw [singularCoefficient_of_neZero]
  have hz (x : ZMod 1) : x = 0 := Subsingleton.elim _ _
  simp [primitiveGaussCoefficient, diagonalGaussFrequency, quadraticGauss, hz]

theorem singularCoefficient_mul (A : Fin 4 → ℤ) (N : ℤ) {m n : ℕ} (h : m.Coprime n) :
    singularCoefficient A N (m * n) =
      singularCoefficient A N m * singularCoefficient A N n := by
  by_cases hm : m = 0
  · simp [hm]
  by_cases hn : n = 0
  · simp [hn]
  let : NeZero m := ⟨hm⟩
  let : NeZero n := ⟨hn⟩
  rw [singularCoefficient_of_neZero, singularCoefficient_of_neZero, singularCoefficient_of_neZero]
  exact primitiveGaussCoefficient_mul h A N

theorem singularCoefficient_prime_power (A : Fin 4 → ℤ) (N : ℤ) (p : ℕ)
    [Fact p.Prime] (k : ℕ) :
    singularCoefficient A N (p ^ (k + 1)) =
      (normalizedLocalCount A N (p ^ (k + 1)) : ℂ) - (normalizedLocalCount A N (p ^ k) : ℂ) := by
  change singularCoefficient A N (p ^ k * p) =
      (normalizedLocalCount A N (p ^ k * p) : ℂ) - (normalizedLocalCount A N (p ^ k) : ℂ)
  rw [singularCoefficient_of_neZero]
  simpa only [normalizedLocalCount, Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_natCast] using
    primitiveGaussCoefficient_prime_power A N p k

theorem singularSeries_lower (A : Fin 4 → ℤ) (hA : ∀ i, A i ≠ 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∀ N : ℕ, 0 < N →
      N.Coprime (2 * ∏ i, (A i).natAbs) →
      (∀ m : ℕ, 1 ≤ m → ∃ x : Fin 4 → ℤ, Int.ModEq m (∑ i, A i * x i ^ 2) N) →
      Summable (fun q => ‖singularCoefficient A N q‖) →
      c * (N : ℝ) ^ (-ε) ≤ (∑' q, singularCoefficient A N q).re := by
  obtain ⟨c, hc, h⟩ := singularSeries_lower_of_multiplicative A hA hε
  refine ⟨c, hc, ?_⟩
  intro N hN hcop hlocal hs
  exact h N hN hcop hlocal (singularCoefficient A N) (singularCoefficient_zero A N)
    (singularCoefficient_one A N) (fun hmn => singularCoefficient_mul A N hmn) hs
    (singularCoefficient_prime_power A N)

abbrev singularCoefficientNat (A : Fin 4 → ℕ) (N q : ℕ) : ℂ :=
  singularCoefficient (fun i => (A i : ℤ)) (N : ℤ) q

theorem singularCoefficientNat_of_neZero (A : Fin 4 → ℕ) (N q : ℕ) [NeZero q] :
    singularCoefficientNat A N q = primitiveGaussCoefficient (fun i => (A i : ℤ)) N q :=
  singularCoefficient_of_neZero _ _ q

private theorem gauss_amp_split (A : Fin 4 → ℕ) (r : ℕ) :
    (∏ i, Real.sqrt ((r : ℝ) * (2 * (A i : ℝ)))) =
      (r : ℝ)^2 * (∏ i, Real.sqrt (2 * (A i : ℝ))) := by
  simp_rw [Real.sqrt_mul (Nat.cast_nonneg r)]
  rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin]
  have hp : Real.sqrt (r : ℝ) ^ 4 = (r : ℝ) ^ 2 := by
    rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, Real.sq_sqrt (Nat.cast_nonneg r)]
  rw [hp]

/-- The cutoff bound expressed using the individual summands of the modulus sum. -/
theorem farey_four_gauss_weil_scaled {Q r s : ℕ} [NeZero r] [NeZero s]
    (h : r.Coprime s) (hs : Odd s) (A : Fin 4 → ℕ) (hA : ∀ i, 0 < A i)
    (hAs : ∀ i, (A i).Coprime s) (B : Fin 4 → ZMod (r * s)) (N : ℤ)
    (e : (ZMod (r * s))ˣ) {t : ℝ} (ht : 0 < t) :
    ‖∑ u : (ZMod (r * s))ˣ, if t ≤ fareyWidth Q (r * s) ((e : ZMod (r * s)) * ↑(u⁻¹)) then
      ZMod.stdAddChar ((N : ZMod (r * s)) * (u : ZMod (r * s))) *
        ∏ i, quadraticGauss ((u : ZMod (r * s)) * (A i : ZMod (r * s))) (B i) else 0‖ ≤
      ((r * s : ℕ) : ℝ) ^ 3 * (∏ i, Real.sqrt (2 * (A i : ℝ))) *
        ((3 + 2 * Real.log (r * s : ℕ)) * (s.divisors.card : ℝ) *
          (Real.sqrt (s.gcd N.natAbs) / Real.sqrt s)) := by
  refine (farey_four_gauss_weil h hs A hA hAs B N e ht).trans_eq ?_
  rw [gauss_amp_split, Nat.cast_mul]
  have hs₀ : (0 : ℝ) < s := by exact_mod_cast NeZero.pos s
  have hs' : (s : ℝ)^2 * Real.sqrt s = (s : ℝ)^3 / Real.sqrt s := by
    rw [eq_div_iff (Real.sqrt_pos.mpr hs₀).ne', mul_assoc, ← pow_two, Real.sq_sqrt hs₀.le]
    ring
  let C := ∏ i, Real.sqrt (2 * (A i : ℝ))
  let L := 3 + 2 * Real.log ((r : ℝ) * s)
  let G := Real.sqrt (s.gcd N.natAbs)
  let V := (s.divisors.card : ℝ)
  change L * ((r : ℝ) * ((r : ℝ)^2 * C) * (V * G * Real.sqrt s)) * (s : ℝ)^2 =
    ((r : ℝ) * s)^3 * C * (L * V * (G / Real.sqrt s))
  calc
    _ = C * L * V * G * ((r : ℝ)^3 * ((s : ℝ)^2 * Real.sqrt s)) := by ring
    _ = _ := by rw [hs']; ring

/-- The cutoff bound with the good and bad parts chosen from the modulus. -/
theorem farey_four_gauss_weil_modulus {Q q : ℕ} [NeZero q]
    (A : Fin 4 → ℕ) (hA : ∀ i, 0 < A i) (B : Fin 4 → ZMod q) (N : ℤ)
    (e : (ZMod q)ˣ) {t : ℝ} (ht : 0 < t) :
    let s := fareyGoodPart (2 * ∏ i, A i).primeFactors q
    ‖∑ u : (ZMod q)ˣ, if t ≤ fareyWidth Q q ((e : ZMod q) * ↑(u⁻¹)) then
      ZMod.stdAddChar ((N : ZMod q) * (u : ZMod q)) *
        ∏ i, quadraticGauss ((u : ZMod q) * (A i : ZMod q)) (B i) else 0‖ ≤
      (q : ℝ)^3 * (∏ i, Real.sqrt (2 * (A i : ℝ))) *
        ((3 + 2 * Real.log q) * (s.divisors.card : ℝ) *
          (Real.sqrt (s.gcd N.natAbs) / Real.sqrt s)) := by
  intro s
  let D := 2 * ∏ i, A i
  let r := fareyBadPart D.primeFactors q
  have hD : D ≠ 0 := Nat.ne_of_gt (Nat.mul_pos (by decide) (prod_pos (fun i _ => hA i)))
  have hmul : r * s = q := farey_parts_mul (NeZero.ne q) D.primeFactors
  have hne : r * s ≠ 0 := by rw [hmul]; exact NeZero.ne q
  have hpos := mul_ne_zero_iff.mp hne
  let : NeZero r := ⟨hpos.1⟩
  let : NeZero s := ⟨hpos.2⟩
  have hsD : D.Coprime s := (farey_good_part_coprime hD q).symm
  have hs : Odd s := Nat.coprime_two_left.mp (hsD.of_dvd_left (dvd_mul_right ..))
  have hAs (i : Fin 4) : (A i).Coprime s := hsD.of_dvd_left
    ((dvd_prod_of_mem A (mem_univ i)).trans (dvd_mul_left ..))
  let P (q' : ℕ) [NeZero q'] (B' : Fin 4 → ZMod q') (e' : (ZMod q')ˣ) :=
    ‖∑ u : (ZMod q')ˣ, if t ≤ fareyWidth Q q' ((e' : ZMod q') * ↑(u⁻¹)) then
      ZMod.stdAddChar ((N : ZMod q') * (u : ZMod q')) *
        ∏ i, quadraticGauss ((u : ZMod q') * (A i : ZMod q')) (B' i) else 0‖ ≤
      (q' : ℝ)^3 * (∏ i, Real.sqrt (2 * (A i : ℝ))) *
        ((3 + 2 * Real.log q') * (s.divisors.card : ℝ) *
          (Real.sqrt (s.gcd N.natAbs) / Real.sqrt s))
  have hp (q' : ℕ) [NeZero q'] (h' : r * s = q')
      (B' : Fin 4 → ZMod q') (e' : (ZMod q')ˣ) : P q' B' e' := by
    subst q'
    exact farey_four_gauss_weil_scaled (farey_parts_coprime D.primeFactors q) hs A hA hAs B' N e' ht
  exact hp q hmul B e

/-- Absolute bound for one normalized singular-series coefficient. -/
theorem primitiveGaussCoefficient_norm_le {r s : ℕ} [NeZero r] [NeZero s]
    (h : r.Coprime s) (hs : Odd s) (A : Fin 4 → ℕ) (hA : ∀ i, 0 < A i)
    (hAs : ∀ i, (A i).Coprime s) (N : ℕ) :
    ‖primitiveGaussCoefficient (fun i => (A i : ℤ)) N (r * s)‖ ≤
      (∏ i, Real.sqrt (2 * (A i : ℝ))) *
        (((3 + 2 * Real.log (r * s : ℕ)) * (s.divisors.card : ℝ) *
          (Real.sqrt (s.gcd N : ℕ) / Real.sqrt s)) / (r * s : ℕ)) := by
  have hr₀ : (0 : ℝ) < r := by exact_mod_cast NeZero.pos r
  have hs₀ : (0 : ℝ) < s := by exact_mod_cast NeZero.pos s
  let t : ℝ := 1 / (2 * ((r * s : ℕ) : ℝ) * ((r * s : ℕ) : ℝ))
  have ht : 0 < t := by dsimp [t]; push_cast; positivity
  have hcut (u : (ZMod (r * s))ˣ) : t ≤ fareyWidth (r * s) (r * s) ((1 : ZMod (r * s)) * ↑(u⁻¹)) :=
    (farey_width_bounds le_rfl _).1
  have hm := farey_four_gauss_weil (Q := r * s) h hs A hA hAs (fun _ => 0) (-(N : ℤ)) 1 ht
  simp only [Units.val_one, hcut, ite_true, Int.cast_neg, Int.cast_natCast, Int.natAbs_neg,
    Int.natAbs_natCast] at hm
  have hsinv : Real.sqrt (s : ℝ) / s = 1 / Real.sqrt s := by
    rw [div_eq_div_iff hs₀.ne' (Real.sqrt_pos.mpr hs₀).ne', ← pow_two, Real.sq_sqrt hs₀.le, one_mul]
  unfold primitiveGaussCoefficient
  rw [norm_div, norm_pow, Complex.norm_natCast]
  simp only [diagonalGaussFrequency, Int.cast_natCast]
  refine (div_le_div_of_nonneg_right hm (by positivity)).trans_eq ?_
  rw [gauss_amp_split, Nat.cast_mul]
  let L := 3 + 2 * Real.log ((r : ℝ) * s)
  let G := Real.sqrt (s.gcd N : ℕ)
  let V := (s.divisors.card : ℝ)
  let C := ∏ i, Real.sqrt (2 * (A i : ℝ))
  change L * ((r : ℝ) * ((r : ℝ)^2 * C) * (V * G * Real.sqrt s)) * (s : ℝ)^2 / ((r : ℝ) * s)^4 =
    C * (L * V * (G / Real.sqrt s) / ((r : ℝ) * s))
  calc
    _ = C * (L * V * (G * (Real.sqrt s / s)) / ((r : ℝ) * s)) := by field_simp
    _ = _ := by rw [hsinv]; ring

private theorem series_gcd_rpow_sum_le {N : ℕ} (hN : 0 < N) (Q : ℕ) :
    (∑ s ∈ Icc 1 Q, Real.sqrt (s.gcd N : ℕ) * (s : ℝ) ^ (-(9 / 8 : ℝ))) ≤
      (N.divisors.card : ℝ) * (∑' s : ℕ, (s : ℝ) ^ (-(9 / 8 : ℝ))) := by
  classical
  have hp : Summable (fun s : ℕ => (s : ℝ) ^ (-(9 / 8 : ℝ))) := Real.summable_nat_rpow.mpr (by norm_num)
  calc
    _ ≤ ∑ s ∈ Icc 1 Q, ∑ d ∈ N.divisors,
        if d ∣ s then Real.sqrt (d : ℝ) * (s : ℝ) ^ (-(9 / 8 : ℝ)) else 0 := by
      apply sum_le_sum
      intro s _
      have hd : s.gcd N ∈ N.divisors := Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right s N, hN.ne'⟩
      have hb := single_le_sum (f := fun d : ℕ => if d ∣ s then
        Real.sqrt (d : ℝ) * (s : ℝ) ^ (-(9 / 8 : ℝ)) else 0)
        (fun _ _ => by split_ifs <;> positivity) hd
      simpa only [Nat.gcd_dvd_left, ite_true] using hb
    _ = ∑ d ∈ N.divisors, ∑ s ∈ Icc 1 Q,
        if d ∣ s then Real.sqrt (d : ℝ) * (s : ℝ) ^ (-(9 / 8 : ℝ)) else 0 := sum_comm
    _ ≤ ∑ _d ∈ N.divisors, ∑' s : ℕ, (s : ℝ) ^ (-(9 / 8 : ℝ)) := by
      apply sum_le_sum
      intro d hd
      have hdpos : 0 < d := Nat.pos_of_mem_divisors hd
      have hdR : (0 : ℝ) < d := by exact_mod_cast hdpos
      rw [← sum_filter]
      have heq : (∑ s ∈ (Icc 1 Q).filter (fun s => d ∣ s), Real.sqrt (d : ℝ) * (s : ℝ) ^ (-(9 / 8 : ℝ))) =
          ∑ j ∈ Icc 1 (Q / d), Real.sqrt (d : ℝ) * ((d * j : ℕ) : ℝ) ^ (-(9 / 8 : ℝ)) := by
        symm
        refine sum_bij (fun j _ => d * j) ?_ ?_ ?_ (fun _ _ => rfl)
        · intro j hj
          obtain ⟨hj₁, hj₂⟩ := mem_Icc.mp hj
          exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos hdpos hj₁,
            by rw [mul_comm]; exact (Nat.le_div_iff_mul_le hdpos).mp hj₂⟩, dvd_mul_right d j⟩
        · intro j _ k _ h
          exact Nat.eq_of_mul_eq_mul_left hdpos h
        · intro s hs
          obtain ⟨hsmem, ⟨j, rfl⟩⟩ := mem_filter.mp hs
          obtain ⟨hs₁, hs₂⟩ := mem_Icc.mp hsmem
          refine ⟨j, mem_Icc.mpr ⟨?_, ?_⟩, rfl⟩
          · by_contra! hj
            have : j = 0 := by omega
            simp [this] at hs₁
          · exact (Nat.le_div_iff_mul_le hdpos).mpr (by simpa only [mul_comm j d] using hs₂)
      rw [heq]
      refine (sum_le_sum fun j _ => ?_).trans (hp.sum_le_tsum _ (fun j _ => by positivity))
      rw [Nat.cast_mul, Real.mul_rpow hdR.le (Nat.cast_nonneg _), ← mul_assoc, Real.sqrt_eq_rpow,
        ← Real.rpow_add hdR]
      exact mul_le_of_le_one_left (by positivity)
        (Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hdpos) (by norm_num))
    _ = _ := by simp

private theorem series_log_le (q : ℕ) (hq : 0 < q) :
    3 + 2 * Real.log q ≤ 35 * (q : ℝ) ^ (1 / 16 : ℝ) := by
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hp := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hqR (1 / 16 : ℝ))
  rw [Real.log_rpow hqR] at hp
  have h₁ : 1 ≤ (q : ℝ) ^ (1 / 16 : ℝ) := Real.one_le_rpow (by exact_mod_cast hq) (by norm_num)
  linarith only [hp, h₁]

private theorem series_pointwise_moment {r s q N : ℕ} [NeZero r] [NeZero s]
    (h : r.Coprime s) (hs : Odd s) (he : r * s = q)
    (A : Fin 4 → ℕ) (hA : ∀ i, 0 < A i) (hAs : ∀ i, (A i).Coprime s)
    {M : ℝ} (hM : 1 ≤ M) (hcard : ∀ n : ℕ, 1 ≤ n → (n.divisors.card : ℝ) ≤ M * (n : ℝ) ^ (1 / 16 : ℝ)) :
    (q : ℝ) ^ (1 / 4 : ℝ) * ‖singularCoefficientNat A N q‖ ≤
      (∏ i, Real.sqrt (2 * (A i : ℝ))) * (35 * M) *
        ((Real.sqrt (r : ℝ))⁻¹ * (Real.sqrt (s.gcd N : ℕ) * (s : ℝ) ^ (-(9 / 8 : ℝ)))) := by
  subst q
  have hqpos : 0 < r * s := Nat.mul_pos (NeZero.pos r) (NeZero.pos s)
  have hqR : (0 : ℝ) < ((r * s : ℕ) : ℝ) := by exact_mod_cast hqpos
  have hrR : (0 : ℝ) < r := by exact_mod_cast NeZero.pos r
  have hsR : (0 : ℝ) < s := by exact_mod_cast NeZero.pos s
  have hlog₀ : 0 ≤ (3 + 2 * Real.log (r * s : ℕ)) := by
    have h := Real.log_nonneg (by exact_mod_cast hqpos : (1 : ℝ) ≤ (r * s : ℕ))
    linarith
  have hfactor := mul_le_mul (series_log_le (r * s) hqpos)
    (hcard s (NeZero.pos s)) (Nat.cast_nonneg _) (by positivity)
  have hbound := (primitiveGaussCoefficient_norm_le h hs A hA hAs N).trans
    (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hfactor (by positivity)) hqR.le)
      (by positivity))
  rw [singularCoefficientNat_of_neZero]
  refine (mul_le_mul_of_nonneg_left hbound (by positivity)).trans ?_
  let C := ∏ i, Real.sqrt (2 * (A i : ℝ))
  let G := Real.sqrt (s.gcd N : ℕ)
  have hpowQ : ((r * s : ℕ) : ℝ) ^ (1 / 4 : ℝ) * ((r * s : ℕ) : ℝ) ^ (1 / 16 : ℝ) / (r * s : ℕ) =
      (r : ℝ) ^ (-(11 / 16 : ℝ)) * (s : ℝ) ^ (-(11 / 16 : ℝ)) := by
    rw [← Real.rpow_add hqR]
    conv_lhs => arg 2; rw [← Real.rpow_one (((r * s : ℕ) : ℝ))]
    rw [← Real.rpow_sub hqR, show (1 / 4 + 1 / 16 - 1 : ℝ) = -(11 / 16) by norm_num,
      Nat.cast_mul, Real.mul_rpow hrR.le hsR.le]
  have hpowS : (s : ℝ) ^ (-(11 / 16 : ℝ)) * (s : ℝ) ^ (1 / 16 : ℝ) / Real.sqrt s =
      (s : ℝ) ^ (-(9 / 8 : ℝ)) := by
    rw [← Real.rpow_add hsR, Real.sqrt_eq_rpow, ← Real.rpow_sub hsR]
    norm_num
  have hpowR : (r : ℝ) ^ (-(11 / 16 : ℝ)) ≤ (Real.sqrt (r : ℝ))⁻¹ := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hrR.le]
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast NeZero.pos r) (by norm_num)
  change ((r * s : ℕ) : ℝ) ^ (1 / 4 : ℝ) *
      (C * ((35 * ((r * s : ℕ) : ℝ) ^ (1 / 16 : ℝ) * (M * (s : ℝ) ^ (1 / 16 : ℝ))) *
        (G / Real.sqrt s) / (r * s : ℕ))) ≤ _
  calc
    _ = C * (35 * M) * (G * (((r * s : ℕ) : ℝ) ^ (1 / 4 : ℝ) *
        ((r * s : ℕ) : ℝ) ^ (1 / 16 : ℝ) / (r * s : ℕ)) * ((s : ℝ) ^ (1 / 16 : ℝ) / Real.sqrt s)) := by ring
    _ = C * (35 * M) * ((r : ℝ) ^ (-(11 / 16 : ℝ)) * (G * (s : ℝ) ^ (-(9 / 8 : ℝ)))) := by
      rw [hpowQ, ← hpowS]
      ring
    _ ≤ _ := by gcongr

private theorem singularCoefficientNat_moment_bound (A : Fin 4 → ℕ) (hA : ∀ i, 0 < A i) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {N : ℕ}, 0 < N → ∀ Q : ℕ,
      (∑ q ∈ Icc 1 Q, (q : ℝ) ^ (1 / 4 : ℝ) * ‖singularCoefficientNat A N q‖) ≤
        C * (N.divisors.card : ℝ) := by
  classical
  let D : ℕ := 2 * ∏ i, A i
  let S := D.primeFactors
  have hD : D ≠ 0 := Nat.ne_of_gt (Nat.mul_pos (by decide) (prod_pos (fun i _ => hA i)))
  obtain ⟨M, hM, hcard⟩ := farey_divisors_card_le_rpow (1 / 16) (by norm_num)
  obtain ⟨R, hR, hrBound⟩ := sum_farey_factored_inv_sqrt_le S
  let P := ∑' s : ℕ, (s : ℝ) ^ (-(9 / 8 : ℝ))
  let L := (∏ i, Real.sqrt (2 * (A i : ℝ))) * (35 * M)
  have hP : 0 ≤ P := tsum_nonneg (fun _ => by positivity)
  have hL : 0 ≤ L := by dsimp [L]; positivity
  refine ⟨L * R * P, by positivity, fun {N} hN Q => ?_⟩
  let B := (Icc 1 Q).filter (fun r => r ∈ Nat.factoredNumbers S)
  let T := B ×ˢ Icc 1 Q
  let e (q : ℕ) := (fareyBadPart S q, fareyGoodPart S q)
  let G (s : ℕ) := Real.sqrt (s.gcd N : ℕ) * (s : ℝ) ^ (-(9 / 8 : ℝ))
  have hparts {q : ℕ} (hq : q ∈ Icc 1 Q) :
      0 < (e q).1 ∧ 0 < (e q).2 ∧ (e q).1 * (e q).2 = q := by
    have hq0 : q ≠ 0 := by have := (mem_Icc.mp hq).1; omega
    have he : (e q).1 * (e q).2 = q := farey_parts_mul hq0 S
    have hpos := mul_ne_zero_iff.mp (show (e q).1 * (e q).2 ≠ 0 by rwa [he])
    exact ⟨Nat.pos_of_ne_zero hpos.1, Nat.pos_of_ne_zero hpos.2, he⟩
  have he : Set.InjOn e (Icc 1 Q) := by
    intro q hq q' hq' h
    have hh := congrArg (fun p : ℕ × ℕ => p.1 * p.2) h
    rw [(hparts hq).2.2, (hparts hq').2.2] at hh
    exact hh
  have ht : (Icc 1 Q).image e ⊆ T := by
    intro v hv
    obtain ⟨q, hq, rfl⟩ := mem_image.mp hv
    obtain ⟨hr, hs, hmul⟩ := hparts hq
    obtain ⟨hq₁, hq₂⟩ := mem_Icc.mp hq
    have hrQ : (e q).1 ≤ Q := (Nat.le_of_dvd hq₁ ⟨_, hmul.symm⟩).trans hq₂
    have hsQ : (e q).2 ≤ Q := (Nat.le_of_dvd hq₁ ⟨_, by rw [mul_comm, hmul]⟩).trans hq₂
    exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨hr, hrQ⟩, farey_bad_part_factored S q⟩,
      mem_Icc.mpr ⟨hs, hsQ⟩⟩
  have hpt (q : ℕ) (hq : q ∈ Icc 1 Q) :
      (q : ℝ) ^ (1 / 4 : ℝ) * ‖singularCoefficientNat A N q‖ ≤
        L * ((Real.sqrt ((e q).1 : ℝ))⁻¹ * G (e q).2) := by
    obtain ⟨hr, hs, hmul⟩ := hparts hq
    let : NeZero (e q).1 := ⟨hr.ne'⟩
    let : NeZero (e q).2 := ⟨hs.ne'⟩
    have hsD : D.Coprime (e q).2 := (farey_good_part_coprime hD q).symm
    have hsOdd : Odd (e q).2 := Nat.coprime_two_left.mp (hsD.of_dvd_left (dvd_mul_right ..))
    have hAs (i : Fin 4) : (A i).Coprime (e q).2 := hsD.of_dvd_left
      ((dvd_prod_of_mem A (mem_univ i)).trans (dvd_mul_left ..))
    exact series_pointwise_moment (farey_parts_coprime S q) hsOdd hmul A hA hAs hM hcard
  calc
    _ ≤ ∑ p ∈ T, L * ((Real.sqrt (p.1 : ℝ))⁻¹ * G p.2) :=
      sum_le_sum_of_injOn e he ht hpt (fun _ _ _ => by positivity)
    _ = L * ((∑ r ∈ B, (Real.sqrt (r : ℝ))⁻¹) * ∑ s ∈ Icc 1 Q, G s) := by
      rw [← mul_sum, sum_product, sum_mul]
      simp only [mul_sum]
    _ ≤ L * (R * ((N.divisors.card : ℝ) * P)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul (hrBound Q) (series_gcd_rpow_sum_le hN Q)
        (sum_nonneg fun _ _ => by positivity) hR) hL
    _ = _ := by ring

set_option maxHeartbeats 1000000 in
/-- Absolute convergence and a uniform power-saving bound for the tail of the singular series. -/
theorem singularCoefficientNat_summable_tail (A : Fin 4 → ℕ) (hA : ∀ i, 0 < A i)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {N : ℕ}, 0 < N →
      Summable (fun q => ‖singularCoefficientNat A N q‖) ∧
      ∀ {Q : ℕ}, 0 < Q →
        (∑' q : ℕ, if Q < q then ‖singularCoefficientNat A N q‖ else 0) ≤
          C * (N : ℝ) ^ δ * (Q : ℝ) ^ (-(1 / 4 : ℝ)) := by
  classical
  obtain ⟨C, hC, hm⟩ := singularCoefficientNat_moment_bound A hA
  obtain ⟨M, hM, hdiv⟩ := farey_divisors_card_le_rpow δ hδ
  refine ⟨C * M, by positivity, fun {N} hN => ?_⟩
  let F (q : ℕ) := ‖singularCoefficientNat A N q‖
  let W (q : ℕ) := (q : ℝ) ^ (1 / 4 : ℝ) * F q
  have hW (q : ℕ) : 0 ≤ W q := by dsimp [W, F]; positivity
  have hF0 : F 0 = 0 := by simp [F, singularCoefficientNat]
  have hW0 : W 0 = 0 := by simp [W, hF0]
  have hbounded (P : ℕ) : ∑ q ∈ range P, W q ≤ C * (N.divisors.card : ℝ) := by
    cases P with
    | zero => simp only [range_zero, sum_empty]; positivity
    | succ P =>
      have hset : Ico 1 (P + 1) = Icc 1 P := by ext x; simp
      rw [sum_range_eq_add_Ico _ (Nat.succ_pos P), hW0, zero_add]
      exact hset ▸ hm hN P
  have hws : Summable W := summable_of_sum_range_le hW hbounded
  have hwt : ∑' q, W q ≤ C * (N.divisors.card : ℝ) := hws.tsum_le_of_sum_range_le hbounded
  have hFle (q : ℕ) : F q ≤ W q := by
    by_cases hq : q = 0
    · simp [hq, hF0, hW0]
    · exact le_mul_of_one_le_left (norm_nonneg _) (Real.one_le_rpow (by exact_mod_cast Nat.pos_of_ne_zero hq) (by norm_num))
  have hFs : Summable F := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hFle hws
  refine ⟨hFs, fun {Q} hQ => ?_⟩
  let E := (Q : ℝ) ^ (-(1 / 4 : ℝ))
  have hE : 0 ≤ E := by positivity
  have hQpos : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hcomp (q : ℕ) : (if Q < q then F q else 0) ≤ E * W q := by
    split_ifs with hq
    · have hQq : (Q : ℝ) ≤ q := by exact_mod_cast hq.le
      have hOne : E * (Q : ℝ) ^ (1 / 4 : ℝ) = 1 := by
        dsimp only [E]
        rw [← Real.rpow_add hQpos]
        norm_num
      have hpow : 1 ≤ E * (q : ℝ) ^ (1 / 4 : ℝ) := by
        have hle : (Q : ℝ) ^ (1 / 4 : ℝ) ≤ (q : ℝ) ^ (1 / 4 : ℝ) :=
          Real.rpow_le_rpow hQpos.le hQq (by norm_num)
        exact hOne.symm.le.trans (mul_le_mul_of_nonneg_left hle hE)
      dsimp only [W]
      rw [← mul_assoc]
      exact le_mul_of_one_le_left (norm_nonneg _) hpow
    · exact mul_nonneg hE (hW q)
  have hsE : Summable (fun q : ℕ => E * W q) := hws.mul_left E
  have hst : Summable (fun q : ℕ => if Q < q then F q else 0) :=
    Summable.of_nonneg_of_le (fun _ => by split_ifs <;> positivity) hcomp hsE
  calc
    _ ≤ ∑' q, E * W q := hst.tsum_le_tsum hcomp hsE
    _ ≤ E * (C * (N.divisors.card : ℝ)) := by
      rw [tsum_mul_left]; exact mul_le_mul_of_nonneg_left hwt hE
    _ ≤ E * (C * (M * (N : ℝ) ^ δ)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hdiv N hN) hC) hE
    _ = _ := by ring


end

end KloostermanQuaternary
