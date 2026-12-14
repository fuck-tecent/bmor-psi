import Conjectures.Goldbach.FriedlanderIwaniec1985Tau3Ap58over115.TauCRTDefs

/-!
Multiplicativity under a simultaneous rotation of the frequencies.
The same two rotations work at all arguments of the complete sums.
-/

noncomputable section

open Finset
open scoped ComplexConjugate

namespace Dwork.Tau

variable {q m n : ℕ} [NeZero q] [NeZero m] [NeZero n]

theorem K_eq_K3 {r s : ZMod q} (hr : IsUnit r) (hs : IsUnit s) (t : ZMod q) :
    K r s t = K3 (r * s * t) := by
  obtain ⟨a, rfl⟩ := hr
  obtain ⟨b, rfl⟩ := hs
  unfold K3 K
  conv_rhs => rw [← Equiv.sum_comp (Equiv.mulLeft a)]
  refine sum_congr rfl fun x _ => ?_
  conv_rhs => rw [← Equiv.sum_comp (Equiv.mulLeft b)]
  refine sum_congr rfl fun y _ => ?_
  simp only [Equiv.coe_mulLeft, Units.val_mul, one_mul]
  congr 2
  rw [show a * x * (b * y) = (a * b) * (x * y) by ac_rfl, mul_inv_rev (a * b) (x * y), Units.val_mul]
  calc
    _ = (↑(a * b) * (↑((a * b)⁻¹) : ZMod q)) * (t * (↑((x * y)⁻¹) : ZMod q)) := by
      simp [← Units.val_mul]
    _ = _ := by rw [Units.val_mul a b]; ring

theorem K_swap (r s t : ZMod q) : K r s t = K s r t := by
  unfold K
  rw [sum_comm]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  rw [mul_comm y x, add_comm (r * y.val)]

theorem K_swap_last (r s t : ZMod q) : K r s t = K r t s := by
  unfold K
  refine sum_congr rfl fun x _ => ?_
  let e : Equiv.Perm (ZMod q)ˣ := (Equiv.mulLeft x).trans (Equiv.inv _)
  conv_rhs => rw [← Equiv.sum_comp e]
  refine sum_congr rfl fun y _ => ?_
  change _ = phase (r * x.val + t * ((x * y)⁻¹).val + s * ((x * (x * y)⁻¹)⁻¹).val)
  rw [show (x * (x * y)⁻¹)⁻¹ = y by simp, add_right_comm]

theorem K_zero_last (r s : ZMod q) :
    K r s 0 = (∑ x : (ZMod q)ˣ, phase (r * (x : ZMod q))) *
      (∑ y : (ZMod q)ˣ, phase (s * (y : ZMod q))) := by
  simp only [K, zero_mul, add_zero, phase_add, ← mul_sum, ← sum_mul]

theorem K_zero_diff (r s t : ZMod q) (h : r = 0 ∨ s = 0 ∨ t = 0)
    {a b : ZMod q} (ha : IsUnit a) (hb : IsUnit b) :
    K r s (a * t) = K r s (b * t) := by
  have aux (u : ZMod q) (hu : IsUnit u) (v : ZMod q) :
      K v (u * t) 0 = K v t 0 := by
    obtain ⟨u,rfl⟩ := hu
    rw [K_zero_last, K_zero_last]
    apply congrArg ((∑ x : (ZMod q)ˣ, phase (v * (x : ZMod q))) * ·)
    conv_rhs => rw [← Equiv.sum_comp (Equiv.mulLeft u)]
    simp only [Equiv.coe_mulLeft, Units.val_mul, mul_assoc, mul_left_comm t]
  rcases h with rfl | rfl | rfl
  · rw [K_swap, K_swap 0 s, K_swap_last, K_swap_last s 0, aux _ ha, aux _ hb]
  · rw [K_swap_last, K_swap_last r 0, aux _ ha, aux _ hb]
  · simp only [mul_zero]

namespace CRT

def L (h : m.Coprime n) : ZMod (m * n) →+* ZMod m :=
  (RingHom.fst _ _).comp (ZMod.chineseRemainder h).toRingHom

def R (h : m.Coprime n) : ZMod (m * n) →+* ZMod n :=
  (RingHom.snd _ _).comp (ZMod.chineseRemainder h).toRingHom

def units (h : m.Coprime n) : (ZMod (m * n))ˣ ≃* (ZMod m)ˣ × (ZMod n)ˣ :=
  (Units.mapEquiv (ZMod.chineseRemainder h).toMulEquiv).trans MulEquiv.prodUnits

omit [NeZero m] [NeZero n] in
theorem L_unit (h : m.Coprime n) (z : (ZMod (m * n))ˣ) :
    L h z.val = (units h z).1.val := rfl

omit [NeZero m] [NeZero n] in
theorem R_unit (h : m.Coprime n) (z : (ZMod (m * n))ˣ) :
    R h z.val = (units h z).2.val := rfl

theorem sum_units (h : m.Coprime n) (f : (ZMod m)ˣ → ℂ) (g : (ZMod n)ˣ → ℂ) :
    (∑ x : (ZMod (m * n))ˣ, f (units h x).1 * g (units h x).2) =
      (∑ x, f x) * ∑ y, g y := by
  refine (Equiv.sum_comp (units h).toEquiv (fun z => f z.1 * g z.2)).trans ?_
  rw [Fintype.sum_prod_type]
  simp only [← mul_sum, ← sum_mul]

omit [NeZero q] in
theorem gcd_unit {x : ZMod q} (hx : IsUnit x) (z : ZMod q) :
    (x * z).val.gcd q = z.val.gcd q := by
  obtain ⟨x,rfl⟩ := hx
  rw [ZMod.val_mul, ← Nat.gcd_rec, Nat.gcd_comm]
  exact (ZMod.val_coe_unit_coprime x).gcd_mul_left_cancel _

theorem gcd_split (h : m.Coprime n) (z : ZMod (m * n)) :
    z.val.gcd (m * n) = (L h z).val.gcd m * (R h z).val.gcd n := by
  have e₁ : L h z = (z.val : ZMod m) := by
    rw [← map_natCast (L h), ZMod.natCast_zmod_val]
  have e₂ : R h z = (z.val : ZMod n) := by
    rw [← map_natCast (R h), ZMod.natCast_zmod_val]
  rw [e₁, e₂, ZMod.val_natCast, ZMod.val_natCast, ← Nat.gcd_rec, ← Nat.gcd_rec,
    h.gcd_mul, Nat.gcd_comm m, Nat.gcd_comm n]

def Rotation (h : m.Coprime n) (a : ZMod m) (b : ZMod n) : Prop :=
  ∀ z, phase z = phase (a * L h z) * phase (b * R h z)

theorem rotation (h : m.Coprime n) :
    ∃ a : ZMod m, ∃ b : ZMod n, IsUnit a ∧ IsUnit b ∧ Rotation h a b :=
  phase_crt h

variable {h : m.Coprime n} {a : ZMod m} {b : ZMod n}

theorem K_crt (hr : Rotation h a b) (r s t : ZMod (m * n)) :
    K r s t = K (a * L h r) (a * L h s) (a * L h t) *
      K (b * R h r) (b * R h s) (b * R h t) := by
  unfold K
  rw [← sum_units h]
  refine sum_congr rfl fun x _ => ?_
  rw [← sum_units h]
  refine sum_congr rfl fun y _ => ?_
  rw [hr]
  simp only [map_add, map_mul, L_unit, R_unit, map_inv, Prod.fst_mul, Prod.snd_mul,
    Prod.fst_inv, Prod.snd_inv, mul_add, ← mul_assoc]

theorem K3_crt (hr : Rotation h a b) (ha : IsUnit a) (hb : IsUnit b) (z : ZMod (m * n)) :
    K3 z = K3 (a ^ 3 * L h z) * K3 (b ^ 3 * R h z) := by
  unfold K3
  rw [K_crt hr, map_one, map_one, mul_one, mul_one, K_eq_K3 ha ha, K_eq_K3 hb hb]
  simp only [K3, pow_succ, pow_zero, one_mul, ← mul_assoc]

theorem S_crt (hr : Rotation h a b) (ha : IsUnit a) (hb : IsUnit b)
    (k t u : ZMod (m * n)) :
    S k t u = S (a * L h k) (a ^ 3 * L h t) (a ^ 3 * L h u) *
      S (b * R h k) (b ^ 3 * R h t) (b ^ 3 * R h u) := by
  unfold S
  rw [← sum_units h]
  refine sum_congr rfl fun x _ => ?_
  rw [hr, K3_crt hr ha hb, K3_crt hr ha hb]
  simp only [map_mul, L_unit, R_unit, ← mul_assoc]
  ring

end CRT
end Dwork.Tau
