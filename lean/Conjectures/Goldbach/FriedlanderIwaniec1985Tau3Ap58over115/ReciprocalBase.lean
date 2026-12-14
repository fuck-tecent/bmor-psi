import Mathlib

/-!
Reciprocal pairs for an arbitrary modulus. This is the lattice step of
D. R. Heath-Brown, *The divisor function d₃(n) in arithmetic progressions*,
Acta Arith. 47 (1986), §6, pp. 46–47.
https://matwbn.icm.edu.pl/ksiazki/aa/aa47/aa4713.pdf

We allow the signed error in Dirichlet approximation to vanish. We will
charge that case by the gcd of the reciprocal sum and the modulus.
-/

noncomputable section
open Finset

namespace Dwork.Tau.Recip

def units (q u U : ℕ) : Finset ℕ :=
  (Ioc u U).filter (fun x => x.Coprime q)

def pairs (q u U : ℕ) : Finset (ℕ × ℕ) :=
  units q u U ×ˢ units q u U

def invSum (q : ℕ) (z : ℕ × ℕ) : ZMod q :=
  (z.1 : ZMod q)⁻¹ + (z.2 : ZMod q)⁻¹

def fiber {q : ℕ} (u U : ℕ) (s : ZMod q) : Finset (ℕ × ℕ) :=
  (pairs q u U).filter (fun z => invSum q z = s)

def rad (q U : ℕ) : ℝ := Real.sqrt ((q : ℝ) * U)

def scale (q U : ℕ) : ℝ := (U : ℝ) * rad q U / q

variable {q u U : ℕ} {x y : ℕ} {z z' : ℕ × ℕ} {s : ZMod q}

lemma mem_units {x : ℕ} : x ∈ units q u U ↔ (u < x ∧ x ≤ U) ∧ x.Coprime q := by
  simp only [units, mem_filter, mem_Ioc]

lemma mem_pairs : z ∈ pairs q u U ↔ z.1 ∈ units q u U ∧ z.2 ∈ units q u U :=
  mem_product

lemma mem_fiber : z ∈ fiber u U s ↔ z ∈ pairs q u U ∧ invSum q z = s :=
  mem_filter

lemma units_card_le (q u U : ℕ) : (units q u U).card ≤ U := by
  exact (card_filter_le _ _).trans (by rw [Nat.card_Ioc]; omega)

lemma rad_nonneg (q U : ℕ) : 0 ≤ rad q U := Real.sqrt_nonneg _

lemma rad_sq (q U : ℕ) : rad q U ^ 2 = (q : ℝ) * U :=
  Real.sq_sqrt (by positivity)

lemma scale_nonneg (q U : ℕ) : 0 ≤ scale q U :=
  div_nonneg (mul_nonneg (by positivity) (rad_nonneg q U)) (by positivity)

lemma mul_invSum (h : z ∈ pairs q u U) :
    invSum q z * z.1 * z.2 = (z.1 : ZMod q) + z.2 := by
  obtain ⟨h₁,h₂⟩ := mem_pairs.mp h
  calc
    _ = z.2 * ((z.1 : ZMod q) * (z.1 : ZMod q)⁻¹) +
        z.1 * ((z.2 : ZMod q) * (z.2 : ZMod q)⁻¹) := by unfold invSum; ring
    _ = _ := by
      rw [ZMod.coe_mul_inv_eq_one _ (mem_units.mp h₁).2,
        ZMod.coe_mul_inv_eq_one _ (mem_units.mp h₂).2, mul_one, mul_one, add_comm]

lemma inv_inj [NeZero q] (hU : U ≤ q) (hx : x ∈ units q u U) (hy : y ∈ units q u U)
    (he : (x : ZMod q)⁻¹ = (y : ZMod q)⁻¹) : x = y := by
  obtain ⟨⟨hx,hx'⟩,cx⟩ := mem_units.mp hx
  obtain ⟨⟨hy,hy'⟩,cy⟩ := mem_units.mp hy
  have hz : (x : ZMod q) = y := by
    calc
      (x : ZMod q) = x * ((y : ZMod q) * (y : ZMod q)⁻¹) := by
        rw [ZMod.coe_mul_inv_eq_one _ cy, mul_one]
      _ = y * ((x : ZMod q) * (x : ZMod q)⁻¹) := by rw [he]; ring
      _ = y := by rw [ZMod.coe_mul_inv_eq_one _ cx, mul_one]
  have h₁ : ((x - 1 : ℕ) : ZMod q) + 1 = x := by
    rw [← Nat.cast_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega)]
  have h₂ : ((y - 1 : ℕ) : ZMod q) + 1 = y := by
    rw [← Nat.cast_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega)]
  have he' := congrArg ZMod.val (add_right_cancel (h₁.trans (hz.trans h₂.symm)))
  rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at he'
  omega

lemma fst_inj [NeZero q] (hU : U ≤ q) (hz : z ∈ fiber u U s) (hz' : z' ∈ fiber u U s)
    (h : z.1 = z'.1) : z = z' := by
  obtain ⟨hp,he⟩ := mem_fiber.mp hz
  obtain ⟨hp',he'⟩ := mem_fiber.mp hz'
  refine Prod.ext h (inv_inj hU (mem_pairs.mp hp).2 (mem_pairs.mp hp').2 ?_)
  unfold invSum at he he'
  rw [h] at he
  exact add_left_cancel (he.trans he'.symm)

lemma snd_inj [NeZero q] (hU : U ≤ q) (hz : z ∈ fiber u U s) (hz' : z' ∈ fiber u U s)
    (h : z.2 = z'.2) : z = z' := by
  obtain ⟨hp,he⟩ := mem_fiber.mp hz
  obtain ⟨hp',he'⟩ := mem_fiber.mp hz'
  refine Prod.ext (inv_inj hU (mem_pairs.mp hp).1 (mem_pairs.mp hp').1 ?_) h
  unfold invSum at he he'
  rw [h] at he
  exact add_right_cancel (he.trans he'.symm)

lemma card_fiber_le [NeZero q] (hU : U ≤ q) (s : ZMod q) :
    (fiber u U s).card ≤ U := by
  refine le_trans (card_le_card_of_injOn Prod.fst ?_ ?_) (units_card_le q u U)
  · exact fun _ h => (mem_pairs.mp (mem_fiber.mp h).1).1
  · exact fun _ h _ h' => fst_inj hU h h'

lemma gcd_dvd_sum [NeZero q] (h : z ∈ pairs q u U) :
    (invSum q z).val.gcd q ∣ z.1 + z.2 := by
  have he : (invSum q z).val * z.1 * z.2 ≡ z.1 + z.2 [MOD q] := by
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_add, ZMod.natCast_zmod_val, mul_invSum h]
  exact (he.dvd_iff (Nat.gcd_dvd_right _ _)).mp
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (Nat.gcd_dvd_left _ _) _) _)

lemma approximation [NeZero q] (s : ZMod q) (hU : 0 < U) :
    ∃ α γ : ℤ, 0 < α ∧ (γ : ZMod q) = (α : ZMod q) * s ∧
      (α : ℝ) ≤ rad q U ∧ |(γ : ℝ)| * U ≤ rad q U := by
  have hq : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  have hq' : 0 < (q : ℝ) := by exact_mod_cast hq
  have hu' : 0 < (U : ℝ) := by exact_mod_cast hU
  have hr : 1 ≤ rad q U := by
    rw [rad, Real.le_sqrt (by norm_num) (by positivity), one_pow]
    exact one_le_mul_of_one_le_of_one_le (by exact_mod_cast hq) (by exact_mod_cast hU)
  have hn := Nat.floor_pos.mpr hr
  obtain ⟨j,k,hk,hk',hd⟩ := Real.exists_int_int_abs_mul_sub_le
    ((s.val : ℝ) / q) hn
  let γ := k * (s.val : ℤ) - j * q
  refine ⟨k, γ, hk, ?_, ?_, ?_⟩
  · simp [γ]
  · exact le_trans (by exact_mod_cast hk' : (k : ℝ) ≤ ↑⌊rad q U⌋₊)
      (Nat.floor_le (rad_nonneg q U))
  · have hr' : 0 < rad q U := by linarith
    have he : (γ : ℝ) = (k * ((s.val : ℝ) / q) - j) * (q : ℝ) := by
      simp only [γ, Int.cast_sub, Int.cast_mul, Int.cast_natCast]
      field_simp
    rw [he, abs_mul, abs_of_pos hq', mul_assoc, ← rad_sq]
    have hd' := hd.trans (one_div_le_one_div_of_le hr' (Nat.lt_floor_add_one _).le)
    refine (mul_le_mul_of_nonneg_right hd' (sq_nonneg _)).trans_eq ?_
    field_simp

lemma scale_large [NeZero q] {α : ℤ} (ha : 0 < α) (hα : (α : ℝ) ≤ rad q U)
    (h : (α : ZMod q) * s = 0) : (U : ℝ) ≤ (s.val.gcd q : ℝ) * scale q U := by
  have hq : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  have hd : q ∣ α.toNat * s.val.gcd q := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_mul, ← ZMod.mul_inv_eq_gcd s,
      ← mul_assoc]
    have hcast : (α.toNat : ZMod q) = α := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg ha.le]
    rw [hcast, h, zero_mul]
  have he : (q : ℝ) ≤ (α : ℝ) * s.val.gcd q := by
    have hn := Nat.le_of_dvd (Nat.mul_pos (show 0 < α.toNat by omega)
      (Nat.gcd_pos_of_pos_right _ hq)) hd
    have hcast : (α.toNat : ℝ) = α := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg ha.le]
    rw [← hcast]
    exact_mod_cast hn
  have he' := he.trans (mul_le_mul_of_nonneg_right hα (by positivity))
  rw [scale, ← mul_div_assoc, le_div_iff₀ (by positivity : 0 < (q : ℝ))]
  exact (mul_le_mul_of_nonneg_left he' (by positivity : 0 ≤ (U : ℝ))).trans_eq (by ring)

end Dwork.Tau.Recip
