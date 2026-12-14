import Conjectures.Goldbach.Dyadic2kLitHighModulusGhClosure.Part014
import Conjectures.SieveParity.KloostermanGeneralWeilBound

/- TriWeilRam -/
section

/-! Sharp control when the first frequency vanishes. The starting Möbius
identity is from Dyadic2kLitHighModulusGhClosure.Part014 (HBWideZero).
Taking the difference on each prime power before taking absolute values
avoids a divisor-count loss. -/

namespace Tri
open Finset ArithmeticFunction Goldbach.Dyadic2k.HighModulus
open scoped ArithmeticFunction.Moebius
noncomputable section

private def truncId (m : ℕ) : ArithmeticFunction ℝ :=
  ⟨fun d => if d ∣ m then (d:ℝ) else 0, by simp⟩

private theorem trunc_apply (m d : ℕ) :
    truncId m d = if d ∣ m then (d:ℝ) else 0 := rfl

private theorem trunc_mult (m : ℕ) : IsMultiplicative (truncId m) := by
  refine ⟨by simp [trunc_apply], ?_⟩
  intro a b h
  have hiff : a*b ∣ m ↔ a ∣ m ∧ b ∣ m := by
    exact ⟨fun hv => ⟨dvd_of_mul_right_dvd hv, dvd_of_mul_left_dvd hv⟩,
      fun hv => h.mul_dvd_of_dvd_of_dvd hv.1 hv.2⟩
  by_cases ha : a ∣ m <;> by_cases hb : b ∣ m <;> simp [trunc_apply, hiff, ha, hb]

private def localRam (m : ℕ) : ArithmeticFunction ℝ :=
  (μ : ArithmeticFunction ℝ) * truncId m

private theorem local_mult (m : ℕ) : IsMultiplicative (localRam m) :=
  isMultiplicative_moebius.intCast.mul (trunc_mult m)

private theorem local_apply (m c : ℕ) :
    localRam m c = ∑ d ∈ c.divisors, (μ d:ℝ) * truncId m (c/d) := by
  simp only [localRam, ArithmeticFunction.mul_apply, intCoe_apply]
  rw [Nat.sum_divisorsAntidiagonal
    (fun a b => (μ a:ℝ) * truncId m b)]

private theorem local_pp (m : ℕ) {p : ℕ} (hp : p.Prime) (j : ℕ) :
    localRam m (p^(j+1)) = truncId m (p^(j+1)) - truncId m (p^j) := by
  rw [local_apply, Nat.sum_divisors_prime_pow hp, sum_range_succ', sum_range_succ']
  have hz (i : ℕ) : μ (p^(i+1+1)) = 0 := by
    rw [moebius_apply_prime_pow hp (by omega), ite_eq_right (by omega)]
  simp only [hz, Int.cast_zero, zero_mul, sum_const_zero, zero_add, pow_one,
    pow_zero, Nat.div_one, moebius_apply_one, Int.cast_one, one_mul]
  rw [moebius_apply_prime hp, pow_succ, Nat.mul_div_cancel _ hp.pos]
  push_cast
  ring

private theorem trunc_bound {m c d : ℕ} (hc : 0 < c) (hd : d ∣ c) :
    0 ≤ truncId m d ∧ truncId m d ≤ (c.gcd m:ℝ) := by
  rw [trunc_apply]
  split
  · rename_i h
    refine ⟨by positivity, ?_⟩
    exact_mod_cast Nat.le_of_dvd (Nat.gcd_pos_of_pos_left m hc) (Nat.dvd_gcd hd h)
  · exact ⟨le_rfl, by positivity⟩

private theorem local_bound (m c : ℕ) : |localRam m c| ≤ (c.gcd m:ℝ) := by
  induction c using Nat.recOnPrimeCoprime with
  | zero => simp
  | prime_pow p j hp =>
    cases j with
    | zero => simp [(local_mult m).1]
    | succ j =>
      rw [local_pp m hp]
      have hpos := pow_pos hp.pos (j+1)
      obtain ⟨ha,ha'⟩ := trunc_bound (m := m) hpos (dvd_refl _)
      obtain ⟨hb,hb'⟩ := trunc_bound (m := m) hpos (pow_dvd_pow p (Nat.le_succ j))
      rw [abs_le]
      constructor <;> linarith
  | coprime a b _ _ h ha hb =>
    rw [(local_mult m).map_mul_of_coprime h, abs_mul, Nat.gcd_comm, h.gcd_mul,
      Nat.gcd_comm m a, Nat.gcd_comm m b, Nat.cast_mul]
    exact mul_le_mul ha hb (abs_nonneg _) (by positivity)

theorem ram_le {c : ℕ} [NeZero c] (b : ZMod c) :
    ‖kloostermanSum c 0 b‖ ≤ (c.gcd b.val:ℝ) := by
  have heq : kloostermanSum c 0 b = (localRam b.val c:ℂ) := by
    calc
      _ = kloostermanSum c ((b.val:ℤ) : ZMod c) 0 := by
        simp only [Int.cast_natCast, ZMod.natCast_zmod_val, kloostermanSum,
          zero_mul, zero_add, add_zero]
        exact Equiv.sum_comp (Equiv.inv (ZMod c)ˣ) (fun x : (ZMod c)ˣ =>
          ZMod.stdAddChar (b * (x : ZMod c)))
      _ = _ := by
        rw [WideZero.kloostermanSum_zero_eq_moebius, local_apply, Complex.ofReal_sum]
        refine sum_congr rfl fun d _ => ?_
        simp only [Int.natCast_dvd_natCast, trunc_apply]
        split <;> simp
  rw [heq, Complex.norm_real, Real.norm_eq_abs]
  exact local_bound _ _

variable {c : ℕ} [NeZero c]

theorem gcd_val_int (c : ℕ) [NeZero c] (m : ℤ) :
    c.gcd (m : ZMod c).val = c.gcd m.natAbs := by
  have h := Int.gcd_emod m c
  rw [← ZMod.val_intCast] at h
  rw [Nat.gcd_comm c _, Nat.gcd_comm c _]
  simpa only [Int.gcd_def, Int.natAbs_natCast] using h

theorem gcd_val_unit (a : ZMod c) {u : ZMod c} (hu : IsUnit u) :
    c.gcd (a * u).val = c.gcd a.val := by
  have hh : u.val.Coprime c :=
    (ZMod.isUnit_iff_coprime _ _).mp (by rw [ZMod.natCast_zmod_val]; exact hu)
  rw [ZMod.val_mul, Nat.gcd_comm c, ← Nat.gcd_rec, hh.gcd_mul_right_cancel_right]

theorem gcd_val_mul (m : ℤ) {u : ZMod c} (hu : IsUnit u) :
    c.gcd ((m:ZMod c) * u).val = c.gcd m.natAbs := by
  rw [gcd_val_unit _ hu, gcd_val_int]

theorem ram_mul (m : ℤ) {u : ZMod c} (hu : IsUnit u) :
    ‖kloostermanSum c 0 ((m : ZMod c)*u)‖ ≤ (c.gcd m.natAbs:ℝ) := by
  simpa only [gcd_val_mul m hu] using ram_le ((m : ZMod c)*u)

theorem ram_mul_prod (A J : ℤ) {u : ZMod c} (hu : IsUnit u) :
    ‖kloostermanSum c 0 ((A : ZMod c) * J * u)‖ ≤ (c.gcd (A*J).natAbs:ℝ) := by
  rw [← Int.cast_mul]
  exact ram_mul _ hu

theorem ram_prod (A J : ℤ) {u : ZMod c} (hu : IsUnit u) :
    ‖kloostermanSum c 0 ((A : ZMod c) * J * u)‖ ≤
      (c.gcd A.natAbs:ℝ) * (c.gcd J.natAbs:ℝ) := by
  refine (ram_mul_prod A J hu).trans ?_
  rw [Int.natAbs_mul]
  have hpos := Nat.mul_pos (Nat.gcd_pos_of_pos_left A.natAbs (NeZero.pos c))
    (Nat.gcd_pos_of_pos_left J.natAbs (NeZero.pos c))
  let g := c.gcd (A.natAbs * J.natAbs)
  have hg : g ∣ c := Nat.gcd_dvd_left _ _
  have hm : g ∣ g.gcd A.natAbs * g.gcd J.natAbs :=
    Nat.dvd_gcd_mul_gcd_iff_dvd_mul.mpr (Nat.gcd_dvd_right _ _)
  exact_mod_cast Nat.le_of_dvd hpos (hm.trans (Nat.mul_dvd_mul
    (Nat.gcd_dvd_gcd_of_dvd_left _ hg) (Nat.gcd_dvd_gcd_of_dvd_left _ hg)))

end
end Tri

end

/- TriWeil -/
section

/-! The general Weil--Estermann bound with the first frequency singled out.
The exponential normalization follows KloostermanGeneralWeilBound
(subfish-zhou/goldbach-lean, Apache-2.0). -/

namespace Tri
open Finset Goldbach.Dyadic2k.HighModulus

variable {c : ℕ} [NeZero c]

theorem weil_full (a b : ZMod c) :
    ‖kloostermanSum c a b‖ ≤ (c.divisors.card:ℝ) * Real.sqrt c *
      Real.sqrt (c.gcd (a.val.gcd b.val)) := by
  have h := Conjectures.SieveParity.KloostermanGeneralWeilBound c a.val b.val (NeZero.pos c)
  dsimp only at h
  rw [dite_eq_right (NeZero.ne c)] at h
  rw [kloostermanSum]
  refine le_trans (le_of_eq (congrArg norm (sum_congr rfl ?_))) (h.trans_eq ?_)
  · intro x _
    have hx :
        a * (x : ZMod c) + b * ((x⁻¹ : (ZMod c)ˣ) : ZMod c) =
          (((a.val * (x : ZMod c).val + b.val * ((x⁻¹ : (ZMod c)ˣ) : ZMod c).val : ℕ)
            : ℤ) : ZMod c) := by
      push_cast
      simp only [ZMod.natCast_zmod_val]
    rw [hx, ZMod.stdAddChar_coe, Int.cast_natCast, mul_div_assoc]
  · rw [Real.sqrt_mul (by positivity), Nat.gcd_comm _ c, mul_right_comm, mul_assoc]

theorem weil_le (a b : ZMod c) :
    ‖kloostermanSum c a b‖ ≤ (c.divisors.card:ℝ) * Real.sqrt c * Real.sqrt (c.gcd a.val) := by
  refine (weil_full a b).trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (by positivity))
  exact_mod_cast Nat.le_of_dvd (Nat.gcd_pos_of_pos_left a.val (NeZero.pos c))
    (Nat.gcd_dvd_gcd_of_dvd_right c (Nat.gcd_dvd_left _ _))

theorem weil_mul (m : ℤ) {u : ZMod c} (hu : IsUnit u) (b : ZMod c) :
    ‖kloostermanSum c ((m:ZMod c) * u) b‖ ≤
      (c.divisors.card:ℝ) * Real.sqrt c * Real.sqrt (c.gcd m.natAbs) := by
  simpa only [gcd_val_mul m hu] using weil_le ((m:ZMod c) * u) b

end Tri

end
