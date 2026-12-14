import Mathlib
import Conjectures.Goldbach.MrtTaoTeravainen2018LiouvilleThreePointSignPatterns.CutSmallTransferenceBase
import Conjectures.Goldbach.MrtTaoTeravainen2018LiouvilleThreePointSignPatterns.GrhRoughModelDensity

/-!
# Direct 3-Step Gowers Cauchy-Schwarz, Interval U3 Identity, and LinearForms4 Bridge

Pure Mathlib module (zero `Main`, zero `P792`):
- `cutCorr3_pow8_le_u3Pow8Real`: direct 3-step Cauchy-Schwarz `(cutCorr3 P f v)^8 <= u3Pow8Real f`,
- `u3Pow8Real_interval_eq_u3GowersPow8`: exact bridge from `ZMod P` to `u3GowersPow8 H` for `4 * H < P`,
- `LinearForms4` (definitionally identical to `GreenTao.LinearForms 4`) and
  `cutSmall3_sub_one_of_linearForms4`.
-/

namespace MrtTt2018

open scoped BigOperators
open Finset Real

noncomputable section

/-! ## Section 1: Direct 3-Step Gowers Cauchy-Schwarz -/

/-- Direct 3-step Gowers Cauchy-Schwarz inequality for `cutCorr3` on any `ZMod P` (`P >= 1`). -/
theorem cutCorr3_pow8_le_u3Pow8Real {P : ℕ} [NeZero P] (f : ZMod P → ℝ)
    (v : Fin 3 → (Fin 3 → ZMod P) → ℝ)
    (hv_b : ∀ i x, |v i x| ≤ 1) (hv_ind : ∀ i, IndepOf3 i (v i)) :
    (cutCorr3 P f v) ^ 8 ≤ u3Pow8Real f := by
  have hPpos : (0 : ℝ) < (P : ℝ) := Nat.cast_pos.mpr (NeZero.pos P)
  let a0 : ZMod P → ZMod P → ℝ := fun x1 x2 => v 0 ![0, x1, x2]
  let a1 : ZMod P → ZMod P → ℝ := fun x0 x2 => v 1 ![x0, 0, x2]
  let a2 : ZMod P → ZMod P → ℝ := fun x0 x1 => v 2 ![x0, x1, 0]
  have ha0 : ∀ x : Fin 3 → ZMod P, v 0 x = a0 (x 1) (x 2) := fun x =>
    hv_ind 0 x ![0, x 1, x 2] fun j hj => by fin_cases j <;> simp at hj ⊢
  have ha1 : ∀ x : Fin 3 → ZMod P, v 1 x = a1 (x 0) (x 2) := fun x =>
    hv_ind 1 x ![x 0, 0, x 2] fun j hj => by fin_cases j <;> simp at hj ⊢
  have ha2 : ∀ x : Fin 3 → ZMod P, v 2 x = a2 (x 0) (x 1) := fun x =>
    hv_ind 2 x ![x 0, x 1, 0] fun j hj => by fin_cases j <;> simp at hj ⊢
  have ha0_sq : ∀ x1 x2, a0 x1 x2 ^ 2 ≤ 1 := fun x1 x2 => by
    rw [← sq_abs]; exact (pow_le_pow_left₀ (abs_nonneg _) (hv_b 0 _) 2).trans_eq (one_pow 2)
  have ha1_sq : ∀ x0 x2, a1 x0 x2 ^ 2 ≤ 1 := fun x0 x2 => by
    rw [← sq_abs]; exact (pow_le_pow_left₀ (abs_nonneg _) (hv_b 1 _) 2).trans_eq (one_pow 2)
  have ha2_sq : ∀ x0 x1, a2 x0 x1 ^ 2 ≤ 1 := fun x0 x1 => by
    rw [← sq_abs]; exact (pow_le_pow_left₀ (abs_nonneg _) (hv_b 2 _) 2).trans_eq (one_pow 2)
  have hsum_sq_le : ∀ {α : Type} [Fintype α] (w g : α → ℝ), (∀ x, w x ^ 2 ≤ 1) →
      (∑ x : α, w x * g x) ^ 2 ≤ (Fintype.card α : ℝ) * ∑ x : α, g x ^ 2 := fun w g hw => by
    calc (∑ x, w x * g x) ^ 2
        ≤ (∑ x, w x ^ 2) * (∑ x, g x ^ 2) := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ w g
      _ ≤ (∑ _x, (1 : ℝ)) * (∑ x, g x ^ 2) :=
          mul_le_mul_of_nonneg_right (Finset.sum_le_sum fun x _ => hw x)
            (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      _ = (Fintype.card _ : ℝ) * ∑ x, g x ^ 2 := by simp
  have hS_eq : ∑ x : Fin 3 → ZMod P, f (∑ i : Fin 3, x i) * ∏ i : Fin 3, v i x =
      ∑ p : ZMod P × ZMod P, a0 p.1 p.2 *
        ∑ x0 : ZMod P, f (x0 + p.1 + p.2) * a1 x0 p.2 * a2 x0 p.1 := by
    let e : (ZMod P × ZMod P) × ZMod P ≃ (Fin 3 → ZMod P) :=
      { toFun := fun q => ![q.2, q.1.1, q.1.2]
        invFun := fun x => ((x 1, x 2), x 0)
        left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
        right_inv := fun x => by funext i; fin_cases i <;> rfl }
    rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x0 _ => ?_
    rw [Fin.sum_univ_three, Fin.prod_univ_three, ha0, ha1, ha2]
    simp only [e, Equiv.coe_fn_mk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  set S : ℝ := ∑ x : Fin 3 → ZMod P, f (∑ i : Fin 3, x i) * ∏ i : Fin 3, v i x
  set T1 : ℝ := ∑ p : ZMod P × ZMod P,
    (∑ x0 : ZMod P, f (x0 + p.1 + p.2) * a1 x0 p.2 * a2 x0 p.1) ^ 2
  have hstep1 : S ^ 2 ≤ (P : ℝ) ^ 2 * T1 := by
    have h1 := hsum_sq_le (fun p : ZMod P × ZMod P => a0 p.1 p.2)
      (fun p => ∑ x0 : ZMod P, f (x0 + p.1 + p.2) * a1 x0 p.2 * a2 x0 p.1)
      (fun p => ha0_sq p.1 p.2)
    rw [Fintype.card_prod, ZMod.card, Nat.cast_mul, ← sq] at h1
    simpa only [S, hS_eq, T1] using h1
  have hT1_eq : T1 = ∑ q : (ZMod P × ZMod P) × ZMod P,
      (a1 q.1.1 q.2 * a1 (q.1.1 + q.1.2) q.2) *
      ∑ x1 : ZMod P, f (q.1.1 + x1 + q.2) * f (q.1.1 + x1 + q.2 + q.1.2) *
        a2 q.1.1 x1 * a2 (q.1.1 + q.1.2) x1 := by
    dsimp only [T1]
    rw [Fintype.sum_prod_type]
    have hsq : ∀ x1 x2 : ZMod P,
        (∑ x0 : ZMod P, f (x0 + x1 + x2) * a1 x0 x2 * a2 x0 x1) ^ 2 =
        ∑ x0 : ZMod P, ∑ h1 : ZMod P,
          (a1 x0 x2 * a1 (x0 + h1) x2) *
            (f (x0 + x1 + x2) * f (x0 + x1 + x2 + h1) * a2 x0 x1 * a2 (x0 + h1) x1) := fun x1 x2 => by
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun x0 _ => ?_
      rw [Finset.mul_sum, ← sum_add_right_zmod (fun y =>
        (f (x0 + x1 + x2) * a1 x0 x2 * a2 x0 x1) * (f (y + x1 + x2) * a1 y x2 * a2 y x1)) x0]
      refine Finset.sum_congr rfl fun h1 _ => ?_
      rw [show h1 + x0 = x0 + h1 by ring, show x0 + h1 + x1 + x2 = x0 + x1 + x2 + h1 by ring]; ring
    simp_rw [hsq, Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    calc ∑ x2 : ZMod P, ∑ x1 : ZMod P, ∑ x0 : ZMod P, ∑ h1 : ZMod P,
            (a1 x0 x2 * a1 (x0 + h1) x2) *
              (f (x0 + x1 + x2) * f (x0 + x1 + x2 + h1) * a2 x0 x1 * a2 (x0 + h1) x1)
        = ∑ x2 : ZMod P, ∑ x0 : ZMod P, ∑ h1 : ZMod P, ∑ x1 : ZMod P,
            (a1 x0 x2 * a1 (x0 + h1) x2) *
              (f (x0 + x1 + x2) * f (x0 + x1 + x2 + h1) * a2 x0 x1 * a2 (x0 + h1) x1) := by
          refine Finset.sum_congr rfl fun x2 _ => ?_
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun x0 _ => Finset.sum_comm
      _ = ∑ x0 : ZMod P, ∑ h1 : ZMod P, ∑ x2 : ZMod P,
            (a1 x0 x2 * a1 (x0 + h1) x2) *
              ∑ x1 : ZMod P, f (x0 + x1 + x2) * f (x0 + x1 + x2 + h1) *
                a2 x0 x1 * a2 (x0 + h1) x1 := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun x0 _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun h1 _ => Finset.sum_congr rfl fun x2 _ =>
            (Finset.mul_sum ..).symm
  set T2 : ℝ := ∑ q : (ZMod P × ZMod P) × ZMod P,
    (∑ x1 : ZMod P, f (q.1.1 + x1 + q.2) * f (q.1.1 + x1 + q.2 + q.1.2) *
      a2 q.1.1 x1 * a2 (q.1.1 + q.1.2) x1) ^ 2
  have hstep2 : T1 ^ 2 ≤ (P : ℝ) ^ 3 * T2 := by
    have h2 := hsum_sq_le (fun q : (ZMod P × ZMod P) × ZMod P => a1 q.1.1 q.2 * a1 (q.1.1 + q.1.2) q.2)
      (fun q => ∑ x1 : ZMod P, f (q.1.1 + x1 + q.2) * f (q.1.1 + x1 + q.2 + q.1.2) *
        a2 q.1.1 x1 * a2 (q.1.1 + q.1.2) x1)
      (fun q => by rw [mul_pow]; exact mul_le_one₀ (ha1_sq _ _) (sq_nonneg _) (ha1_sq _ _))
    rw [Fintype.card_prod, Fintype.card_prod, ZMod.card] at h2
    have hcard : (((P * P * P : ℕ) : ℝ)) = (P : ℝ) ^ 3 := by push_cast; ring
    rw [hcard] at h2
    simpa only [hT1_eq, T2] using h2
  have hT2_eq : T2 = ∑ r : (ZMod P × ZMod P) × (ZMod P × ZMod P),
      (a2 r.1.1 r.2.1 * a2 (r.1.1 + r.1.2) r.2.1 *
        a2 r.1.1 (r.2.1 + r.2.2) * a2 (r.1.1 + r.1.2) (r.2.1 + r.2.2)) *
      ∑ x2 : ZMod P, f (r.1.1 + r.2.1 + x2) * f (r.1.1 + r.2.1 + x2 + r.1.2) *
        f (r.1.1 + r.2.1 + x2 + r.2.2) * f (r.1.1 + r.2.1 + x2 + r.1.2 + r.2.2) := by
    dsimp only [T2]
    simp_rw [Fintype.sum_prod_type]
    have hsq : ∀ x0 h1 x2 : ZMod P,
        (∑ x1 : ZMod P, f (x0 + x1 + x2) * f (x0 + x1 + x2 + h1) * a2 x0 x1 * a2 (x0 + h1) x1) ^ 2 =
        ∑ x1 : ZMod P, ∑ h2 : ZMod P,
          (a2 x0 x1 * a2 (x0 + h1) x1 * a2 x0 (x1 + h2) * a2 (x0 + h1) (x1 + h2)) *
            (f (x0 + x1 + x2) * f (x0 + x1 + x2 + h1) *
              f (x0 + x1 + x2 + h2) * f (x0 + x1 + x2 + h1 + h2)) := fun x0 h1 x2 => by
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun x1 _ => ?_
      rw [Finset.mul_sum, ← sum_add_right_zmod (fun y =>
        (f (x0 + x1 + x2) * f (x0 + x1 + x2 + h1) * a2 x0 x1 * a2 (x0 + h1) x1) *
        (f (x0 + y + x2) * f (x0 + y + x2 + h1) * a2 x0 y * a2 (x0 + h1) y)) x1]
      refine Finset.sum_congr rfl fun h2 _ => ?_
      rw [show h2 + x1 = x1 + h2 by ring, show x0 + (x1 + h2) + x2 = x0 + x1 + x2 + h2 by ring,
        show x0 + x1 + x2 + h2 + h1 = x0 + x1 + x2 + h1 + h2 by ring]; ring
    simp_rw [hsq]
    refine Finset.sum_congr rfl fun x0 _ => Finset.sum_congr rfl fun h1 _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x1 _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun h2 _ => (Finset.mul_sum ..).symm
  set T3 : ℝ := ∑ r : (ZMod P × ZMod P) × (ZMod P × ZMod P),
    (∑ x2 : ZMod P, f (r.1.1 + r.2.1 + x2) * f (r.1.1 + r.2.1 + x2 + r.1.2) *
      f (r.1.1 + r.2.1 + x2 + r.2.2) * f (r.1.1 + r.2.1 + x2 + r.1.2 + r.2.2)) ^ 2
  have hstep3 : T2 ^ 2 ≤ (P : ℝ) ^ 4 * T3 := by
    have h3 := hsum_sq_le
      (fun r : (ZMod P × ZMod P) × (ZMod P × ZMod P) =>
        a2 r.1.1 r.2.1 * a2 (r.1.1 + r.1.2) r.2.1 *
          a2 r.1.1 (r.2.1 + r.2.2) * a2 (r.1.1 + r.1.2) (r.2.1 + r.2.2))
      (fun r => ∑ x2 : ZMod P, f (r.1.1 + r.2.1 + x2) * f (r.1.1 + r.2.1 + x2 + r.1.2) *
        f (r.1.1 + r.2.1 + x2 + r.2.2) * f (r.1.1 + r.2.1 + x2 + r.1.2 + r.2.2))
      (fun r => by
        rw [mul_pow, mul_pow, mul_pow]
        exact mul_le_one₀ (mul_le_one₀ (mul_le_one₀ (ha2_sq _ _) (sq_nonneg _) (ha2_sq _ _))
          (sq_nonneg _) (ha2_sq _ _)) (sq_nonneg _) (ha2_sq _ _))
    simp only [Fintype.card_prod, ZMod.card] at h3
    have hcard : (((P * P * (P * P) : ℕ) : ℝ)) = (P : ℝ) ^ 4 := by push_cast; ring
    rw [hcard] at h3
    simpa only [hT2_eq, T3] using h3
  have hT3_eq : T3 = (P : ℝ) ^ 6 * u3Pow8Real f := by
    dsimp only [T3]
    simp_rw [Fintype.sum_prod_type]
    let C : ZMod P → ZMod P → ZMod P → ZMod P → ℝ := fun z h1 h2 h3 =>
      f z * f (z + h1) * f (z + h2) * f (z + h3) *
      f (z + h1 + h2) * f (z + h1 + h3) * f (z + h2 + h3) * f (z + h1 + h2 + h3)
    have hshift : ∀ x0 h1 x1 h2 : ZMod P,
        (∑ x2 : ZMod P, f (x0 + x1 + x2) * f (x0 + x1 + x2 + h1) *
          f (x0 + x1 + x2 + h2) * f (x0 + x1 + x2 + h1 + h2)) ^ 2 =
        ∑ z : ZMod P, ∑ h3 : ZMod P, C z h1 h2 h3 := fun x0 h1 x1 h2 => by
      have hz := sum_add_right_zmod (fun z => f z * f (z + h1) * f (z + h2) * f (z + h1 + h2)) (x0 + x1)
      have hz' : ∑ x2 : ZMod P, f (x0 + x1 + x2) * f (x0 + x1 + x2 + h1) *
            f (x0 + x1 + x2 + h2) * f (x0 + x1 + x2 + h1 + h2) =
          ∑ z : ZMod P, f z * f (z + h1) * f (z + h2) * f (z + h1 + h2) := by
        rw [← hz]; refine Finset.sum_congr rfl fun x2 _ => by
          rw [show x2 + (x0 + x1) = x0 + x1 + x2 by ring]
      rw [hz', sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [Finset.mul_sum, ← sum_add_right_zmod (fun y =>
        (f z * f (z + h1) * f (z + h2) * f (z + h1 + h2)) *
        (f y * f (y + h1) * f (y + h2) * f (y + h1 + h2))) z]
      refine Finset.sum_congr rfl fun h3 _ => ?_
      dsimp only [C]
      rw [show h3 + z = z + h3 by ring, show z + h3 + h1 = z + h1 + h3 by ring,
        show z + h3 + h2 = z + h2 + h3 by ring,
        show z + h1 + h3 + h2 = z + h1 + h2 + h3 by ring]; ring
    simp_rw [hshift]
    have hconst : ∀ g : ZMod P → ZMod P → ℝ,
        ∑ _x0 : ZMod P, ∑ h1 : ZMod P, ∑ _x1 : ZMod P, ∑ h2 : ZMod P, g h1 h2 =
          (P : ℝ) ^ 2 * ∑ h1 : ZMod P, ∑ h2 : ZMod P, g h1 h2 := fun g => by
      simp_rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, ← Finset.mul_sum]
      ring
    rw [hconst]
    have hcomm :
        ∑ h1 : ZMod P, ∑ h2 : ZMod P, ∑ z : ZMod P, ∑ h3 : ZMod P, C z h1 h2 h3 =
        ∑ z : ZMod P, ∑ h1 : ZMod P, ∑ h2 : ZMod P, ∑ h3 : ZMod P, C z h1 h2 h3 := by
      rw [Finset.sum_comm]
      calc ∑ h2, ∑ h1, ∑ z, ∑ h3, C z h1 h2 h3
          = ∑ h2, ∑ z, ∑ h1, ∑ h3, C z h1 h2 h3 := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ z, ∑ h2, ∑ h1, ∑ h3, C z h1 h2 h3 := Finset.sum_comm
        _ = _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    rw [hcomm, u3Pow8Real]
    field_simp [hPpos.ne']; rfl
  have hS4 : S ^ 4 ≤ (P : ℝ) ^ 7 * T2 := by
    calc S ^ 4 = (S ^ 2) ^ 2 := by ring
      _ ≤ ((P : ℝ) ^ 2 * T1) ^ 2 := pow_le_pow_left₀ (sq_nonneg S) hstep1 2
      _ = (P : ℝ) ^ 4 * T1 ^ 2 := by ring
      _ ≤ (P : ℝ) ^ 4 * ((P : ℝ) ^ 3 * T2) := mul_le_mul_of_nonneg_left hstep2 (by positivity)
      _ = (P : ℝ) ^ 7 * T2 := by ring
  have hS8 : S ^ 8 ≤ (P : ℝ) ^ 24 * u3Pow8Real f := by
    calc S ^ 8 = (S ^ 4) ^ 2 := by ring
      _ ≤ ((P : ℝ) ^ 7 * T2) ^ 2 := pow_le_pow_left₀ (by positivity) hS4 2
      _ = (P : ℝ) ^ 14 * T2 ^ 2 := by ring
      _ ≤ (P : ℝ) ^ 14 * ((P : ℝ) ^ 4 * T3) := mul_le_mul_of_nonneg_left hstep3 (by positivity)
      _ = (P : ℝ) ^ 24 * u3Pow8Real f := by rw [hT3_eq]; ring
  unfold cutCorr3
  rw [div_pow, div_le_iff₀ (by positivity)]
  calc S ^ 8 ≤ (P : ℝ) ^ 24 * u3Pow8Real f := hS8
    _ = u3Pow8Real f * ((P : ℝ) ^ 3) ^ 8 := by ring

lemma u3Pow8Real_nonneg {P : ℕ} [NeZero P] (f : ZMod P → ℝ) : 0 ≤ u3Pow8Real f := by
  have h := cutCorr3_pow8_le_u3Pow8Real f (fun _ _ => 0) (fun _ _ => by simp) (fun _ _ _ _ => rfl)
  exact le_trans (by positivity) h

lemma abs_avg_le_u3Pow8Real_rpow {P : ℕ} [NeZero P] (f : ZMod P → ℝ) :
    |(∑ x : ZMod P, f x) / (P : ℝ)| ≤ (u3Pow8Real f) ^ (1 / 8 : ℝ) := by
  have hPne : (P : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne P)
  have h8 := cutCorr3_pow8_le_u3Pow8Real f (fun _ _ => 1) (fun _ _ => by simp) (fun _ _ _ _ => rfl)
  unfold cutCorr3 at h8
  simp only [Finset.prod_const_one, mul_one, sum_comp_sum3] at h8
  rw [show (P : ℝ) ^ 2 * (∑ s : ZMod P, f s) / (P : ℝ) ^ 3 = (∑ s : ZMod P, f s) / (P : ℝ) by
    field_simp [hPne]] at h8
  have h8' : |(∑ x : ZMod P, f x) / (P : ℝ)| ^ (8 : ℕ) ≤ u3Pow8Real f := by
    rw [show (8 : ℕ) = 2 * 4 by norm_num, pow_mul, sq_abs, ← pow_mul]; exact h8
  have hrp := Real.rpow_le_rpow (by positivity) h8' (show (0 : ℝ) ≤ 1 / 8 by norm_num)
  rw [← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _)] at hrp
  norm_num at hrp
  exact hrp

lemma norm_cutCorr3_complex_le_u3 {P : ℕ} [NeZero P] (f : ZMod P → ℝ)
    (v : Fin 3 → (Fin 3 → ZMod P) → ℂ)
    (hv_b : ∀ i x, ‖v i x‖ ≤ 1) (hv_ind : ∀ i, IndepOf3 i (v i)) :
    ‖(P : ℂ)⁻¹ ^ 3 * ∑ x : Fin 3 → ZMod P, (f (∑ i : Fin 3, x i) : ℂ) * ∏ i : Fin 3, v i x‖ ≤
      8 * (u3Pow8Real f) ^ (1 / 8 : ℝ) := by
  refine norm_cutCorr3_complex_le_of_real_bound f v hv_b hv_ind fun w hwb hwi => ?_
  have h8 := cutCorr3_pow8_le_u3Pow8Real f w hwb hwi
  have h8' : |cutCorr3 P f w| ^ (8 : ℕ) ≤ u3Pow8Real f := by
    rw [show (8 : ℕ) = 2 * 4 by norm_num, pow_mul, sq_abs, ← pow_mul]; exact h8
  have hrp := Real.rpow_le_rpow (by positivity) h8' (show (0 : ℝ) ≤ 1 / 8 by norm_num)
  rw [← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _)] at hrp
  norm_num at hrp
  exact hrp

/-! ## Section 2: Exact Interval U3 Identity -/

/-- For `4 * H < P`, the `ZMod P` Gowers `U^3` 8th power of an interval-supported function
equals `(H / P)^4 * u3GowersPow8 H f`. -/
theorem u3Pow8Real_interval_eq_u3GowersPow8 {H P : ℕ} [NeZero P] (hHP : 4 * H < P)
    (f : ℕ → ℝ) :
    u3Pow8Real (fun x : ZMod P => if 1 ≤ x.val ∧ x.val ≤ H then f x.val else 0) =
      ((H : ℝ) / (P : ℝ)) ^ 4 * u3GowersPow8 H f := by
  have hPpos : (0 : ℝ) < (P : ℝ) := Nat.cast_pos.mpr (NeZero.pos P)
  rcases Nat.eq_zero_or_pos H with rfl | hHpos
  · have hzero : (fun x : ZMod P => if 1 ≤ x.val ∧ x.val ≤ 0 then f x.val else 0) = fun _ => 0 :=
      funext fun x => ite_eq_right fun ⟨a, b⟩ => by omega
    rw [hzero]; simp [u3Pow8Real, u3GowersPow8]
  have hHposR : (0 : ℝ) < (H : ℝ) := Nat.cast_pos.mpr hHpos
  let F : ZMod P → ℝ := fun x => if 1 ≤ x.val ∧ x.val ≤ H then f x.val else 0
  let gZ : ℤ → ℝ := fun z => if 1 ≤ z ∧ z ≤ (H : ℤ) then f z.toNat else 0
  have hF_of_int : ∀ z : ℤ, -(3 * (H : ℤ)) ≤ z → z ≤ 4 * (H : ℤ) → F (z : ZMod P) = gZ z := by
    intro z hlo hhi
    dsimp only [F, gZ]
    by_cases hz : 1 ≤ z ∧ z ≤ (H : ℤ)
    · have hlt : z.toNat < P := by omega
      have hcast : (z : ZMod P) = ((z.toNat : ℕ) : ZMod P) := by
        rw [← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]
      have hval : (z : ZMod P).val = z.toNat := by rw [hcast, ZMod.val_natCast_of_lt hlt]
      rw [hval, ite_eq_left ⟨by omega, by omega⟩, ite_eq_left hz]
    · rw [ite_eq_right hz, ite_eq_right]
      rintro ⟨h1, h2⟩
      have hdvd : (P : ℤ) ∣ z - ((z : ZMod P).val : ℤ) := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; simp
      have habs : |z - ((z : ZMod P).val : ℤ)| < (P : ℤ) := by
        rw [abs_lt]; constructor <;> omega
      have heq := Int.eq_zero_of_abs_lt_dvd hdvd habs
      omega
  have hcube_eq : ∀ n h1 h2 h3 : ℤ,
      n ∈ Finset.Icc (1 : ℤ) H → h1 ∈ Finset.Icc (-(H : ℤ)) H →
      h2 ∈ Finset.Icc (-(H : ℤ)) H → h3 ∈ Finset.Icc (-(H : ℤ)) H →
      F (n : ZMod P) * F ((n : ZMod P) + (h1 : ZMod P)) *
        F ((n : ZMod P) + (h2 : ZMod P)) * F ((n : ZMod P) + (h3 : ZMod P)) *
        F ((n : ZMod P) + (h1 : ZMod P) + (h2 : ZMod P)) *
        F ((n : ZMod P) + (h1 : ZMod P) + (h3 : ZMod P)) *
        F ((n : ZMod P) + (h2 : ZMod P) + (h3 : ZMod P)) *
        F ((n : ZMod P) + (h1 : ZMod P) + (h2 : ZMod P) + (h3 : ZMod P)) =
      ∏ ω : Fin 3 → Bool, gZ (n + cubeOffsetZ h1 h2 h3 ω) := by
    intro n h1 h2 h3 hn hh1 hh2 hh3
    rcases Finset.mem_Icc.mp hn with ⟨hn1, hnH⟩
    rcases Finset.mem_Icc.mp hh1 with ⟨h1l, h1u⟩
    rcases Finset.mem_Icc.mp hh2 with ⟨h2l, h2u⟩
    rcases Finset.mem_Icc.mp hh3 with ⟨h3l, h3u⟩
    have h8 : ∀ a b c : ℤ, -(3 * (H : ℤ)) ≤ n + a + b + c → n + a + b + c ≤ 4 * (H : ℤ) →
        F ((n : ZMod P) + (a : ZMod P) + (b : ZMod P) + (c : ZMod P)) = gZ (n + a + b + c) := by
      intro a b c hl hu
      have hcast : ((n + a + b + c : ℤ) : ZMod P) =
          (n : ZMod P) + (a : ZMod P) + (b : ZMod P) + (c : ZMod P) := by push_cast; rfl
      rw [← hcast]; exact hF_of_int _ hl hu
    have hprod8 : ∏ ω : Fin 3 → Bool, gZ (n + cubeOffsetZ h1 h2 h3 ω) =
        gZ n * gZ (n + h1) * gZ (n + h2) * gZ (n + h3) *
        gZ (n + h1 + h2) * gZ (n + h1 + h3) * gZ (n + h2 + h3) * gZ (n + h1 + h2 + h3) := by
      let e : (Fin 3 → Bool) ≃ Bool × Bool × Bool :=
        { toFun := fun ω => (ω 0, ω 1, ω 2)
          invFun := fun p i => match i with | ⟨0, _⟩ => p.1 | ⟨1, _⟩ => p.2.1 | ⟨2, _⟩ => p.2.2
          left_inv := fun ω => by funext i; fin_cases i <;> rfl
          right_inv := fun ⟨_, _, _⟩ => rfl }
      rw [← Equiv.prod_comp e.symm]
      simp_rw [Fintype.prod_prod_type, Fintype.prod_bool]
      simp only [e, Equiv.coe_fn_symm_mk, cubeOffsetZ, ↓reduceIte, Bool.false_eq_true, add_zero, zero_add]
      ring
    rw [hprod8]
    rw [hF_of_int n (by omega) (by omega),
      show F ((n : ZMod P) + (h1 : ZMod P)) = gZ (n + h1) by simpa using h8 h1 0 0 (by omega) (by omega),
      show F ((n : ZMod P) + (h2 : ZMod P)) = gZ (n + h2) by simpa using h8 h2 0 0 (by omega) (by omega),
      show F ((n : ZMod P) + (h3 : ZMod P)) = gZ (n + h3) by simpa using h8 h3 0 0 (by omega) (by omega),
      show F ((n : ZMod P) + (h1 : ZMod P) + (h2 : ZMod P)) = gZ (n + h1 + h2) by
        simpa using h8 h1 h2 0 (by omega) (by omega),
      show F ((n : ZMod P) + (h1 : ZMod P) + (h3 : ZMod P)) = gZ (n + h1 + h3) by
        simpa using h8 h1 h3 0 (by omega) (by omega),
      show F ((n : ZMod P) + (h2 : ZMod P) + (h3 : ZMod P)) = gZ (n + h2 + h3) by
        simpa using h8 h2 h3 0 (by omega) (by omega),
      h8 h1 h2 h3 (by omega) (by omega)]
  let Bz : Finset ((ℤ × ℤ) × (ℤ × ℤ)) :=
    (Finset.Icc (1 : ℤ) H ×ˢ Finset.Icc (-(H : ℤ)) H) ×ˢ
      (Finset.Icc (-(H : ℤ)) H ×ˢ Finset.Icc (-(H : ℤ)) H)
  let cast4 : (ℤ × ℤ) × (ℤ × ℤ) → (ZMod P × ZMod P) × (ZMod P × ZMod P) :=
    fun p => (((p.1.1 : ZMod P), (p.1.2 : ZMod P)), ((p.2.1 : ZMod P), (p.2.2 : ZMod P)))
  let valP : (ZMod P × ZMod P) × (ZMod P × ZMod P) → ℝ := fun q =>
    F q.1.1 * F (q.1.1 + q.1.2) * F (q.1.1 + q.2.1) * F (q.1.1 + q.2.2) *
    F (q.1.1 + q.1.2 + q.2.1) * F (q.1.1 + q.1.2 + q.2.2) *
    F (q.1.1 + q.2.1 + q.2.2) * F (q.1.1 + q.1.2 + q.2.1 + q.2.2)
  have hinj : Set.InjOn cast4 (Bz : Set ((ℤ × ℤ) × (ℤ × ℤ))) := by
    intro p hp q hq hEq
    have hcast_inj : ∀ a b : ℤ, -(H : ℤ) ≤ a → a ≤ H → -(H : ℤ) ≤ b → b ≤ H →
        (a : ZMod P) = (b : ZMod P) → a = b := fun a b hal hau hbl hbu hab => by
      have hdvd : (P : ℤ) ∣ a - b := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (by simp [hab])
      have habs : |a - b| < (P : ℤ) := by rw [abs_lt]; constructor <;> omega
      linarith [Int.eq_zero_of_abs_lt_dvd hdvd habs]
    simp only [Bz, Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_Icc] at hp hq
    refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_)
    · exact hcast_inj _ _ (by omega) hp.1.1.2 (by omega) hq.1.1.2 (congrArg (fun r => r.1.1) hEq)
    · exact hcast_inj _ _ hp.1.2.1 hp.1.2.2 hq.1.2.1 hq.1.2.2 (congrArg (fun r => r.1.2) hEq)
    · exact hcast_inj _ _ hp.2.1.1 hp.2.1.2 hq.2.1.1 hq.2.1.2 (congrArg (fun r => r.2.1) hEq)
    · exact hcast_inj _ _ hp.2.2.1 hp.2.2.2 hq.2.2.1 hq.2.2.2 (congrArg (fun r => r.2.2) hEq)
  have hzero_out : ∀ q : (ZMod P × ZMod P) × (ZMod P × ZMod P),
      q ∉ Bz.image cast4 → valP q = 0 := by
    intro q hnot
    by_contra hne
    have hF0 : F q.1.1 ≠ 0 := fun h => hne (by simp [valP, h])
    have hF1 : F (q.1.1 + q.1.2) ≠ 0 := fun h => hne (by simp [valP, h])
    have hF2 : F (q.1.1 + q.2.1) ≠ 0 := fun h => hne (by simp [valP, h])
    have hF3 : F (q.1.1 + q.2.2) ≠ 0 := fun h => hne (by simp [valP, h])
    have hbnd : ∀ z : ZMod P, F z ≠ 0 → 1 ≤ z.val ∧ z.val ≤ H := fun z hz => by
      dsimp only [F] at hz; by_contra h; exact hz (ite_eq_right h)
    have b0 := hbnd _ hF0; have b1 := hbnd _ hF1; have b2 := hbnd _ hF2; have b3 := hbnd _ hF3
    let p : (ℤ × ℤ) × (ℤ × ℤ) :=
      (((q.1.1.val : ℤ), ((q.1.1 + q.1.2).val : ℤ) - (q.1.1.val : ℤ)),
       (((q.1.1 + q.2.1).val : ℤ) - (q.1.1.val : ℤ), ((q.1.1 + q.2.2).val : ℤ) - (q.1.1.val : ℤ)))
    have hpBz : p ∈ Bz := by
      simp only [Bz, Finset.mem_product, Finset.mem_Icc, p]
      exact ⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩⟩
    have hcast_p : cast4 p = q := by
      rcases q with ⟨⟨x, h1⟩, ⟨h2, h3⟩⟩
      simp only [cast4, p]
      refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_) <;> simp
    exact hnot (Finset.mem_image.mpr ⟨p, hpBz, hcast_p⟩)
  have hsum_eq :
      ∑ x : ZMod P, ∑ h1 : ZMod P, ∑ h2 : ZMod P, ∑ h3 : ZMod P,
        F x * F (x + h1) * F (x + h2) * F (x + h3) *
        F (x + h1 + h2) * F (x + h1 + h3) * F (x + h2 + h3) * F (x + h1 + h2 + h3) =
      ∑ n ∈ Finset.Icc (1 : ℤ) H, ∑ h1 ∈ Finset.Icc (-(H : ℤ)) H,
        ∑ h2 ∈ Finset.Icc (-(H : ℤ)) H, ∑ h3 ∈ Finset.Icc (-(H : ℤ)) H,
          ∏ ω : Fin 3 → Bool, gZ (n + cubeOffsetZ h1 h2 h3 ω) := by
    calc _ = ∑ q : (ZMod P × ZMod P) × (ZMod P × ZMod P), valP q := by
          simp only [Fintype.sum_prod_type, valP]
      _ = ∑ q ∈ Bz.image cast4, valP q := by
          symm; exact Finset.sum_subset (Finset.subset_univ _) fun q _ hq => hzero_out q hq
      _ = ∑ p ∈ Bz, valP (cast4 p) := Finset.sum_image hinj
      _ = ∑ p ∈ Bz, ∏ ω : Fin 3 → Bool, gZ (p.1.1 + cubeOffsetZ p.1.2 p.2.1 p.2.2 ω) := by
          refine Finset.sum_congr rfl fun p hp => ?_
          simp only [Bz, Finset.mem_product] at hp
          exact hcube_eq p.1.1 p.1.2 p.2.1 p.2.2 hp.1.1 hp.1.2 hp.2.1 hp.2.2
      _ = _ := by dsimp only [Bz]; simp only [Finset.sum_product]
  change (P : ℝ)⁻¹ ^ 4 * _ = _
  rw [hsum_eq, u3GowersPow8]
  field_simp [hPpos.ne', hHposR.ne']; rfl

/-! ## Section 3: LinearForms4 Bridge to U3 and CutSmall3 -/

/-- Green-Tao linear form of order 4 (definitionally identical to `GreenTao.gtForm 4`). -/
abbrev gtForm4 {N : ℕ} (j : Fin 4) (y : Fin 4 → ZMod N) : ZMod N :=
  ∑ i : Fin 4, (((j : ℕ) : ZMod N) - ((i : ℕ) : ZMod N)) * y i

/-- Coordinate selector of order 4 (definitionally identical to `GreenTao.selPt`). -/
abbrev selPt4 {α : Type*} (ω : Fin 4 → Bool) (x0 x1 : Fin 4 → α) : Fin 4 → α :=
  fun i => cond (ω i) (x1 i) (x0 i)

/-- 4-linear forms condition on `ZMod N` (definitionally identical to `GreenTao.LinearForms 4`). -/
abbrev LinearForms4 (N : ℕ) [NeZero N] (ν : ZMod N → ℝ) (η : ℝ) : Prop :=
  (∀ x, 0 ≤ ν x) ∧
    ∀ S : Finset (Fin 4 × (Fin 4 → Bool)), (∀ s ∈ S, s.2 s.1 = false) →
      |(∑ x0 : Fin 4 → ZMod N, ∑ x1 : Fin 4 → ZMod N,
          ∏ s ∈ S, ν (gtForm4 s.1 (selPt4 s.2 x0 x1))) / (N : ℝ) ^ (2 * 4) - 1| ≤ η

private lemma zmod_two_ne_zero {P : ℕ} [NeZero P] (hP5 : 5 ≤ P) : (2 : ZMod P) ≠ 0 := by
  intro h; have hv := congrArg ZMod.val h
  rw [show (2 : ZMod P) = ((2 : ℕ) : ZMod P) from rfl, ZMod.val_natCast_of_lt (by omega),
    ZMod.val_zero] at hv; omega

private lemma zmod_three_ne_zero {P : ℕ} [NeZero P] (hP5 : 5 ≤ P) : (3 : ZMod P) ≠ 0 := by
  intro h; have hv := congrArg ZMod.val h
  rw [show (3 : ZMod P) = ((3 : ℕ) : ZMod P) from rfl, ZMod.val_natCast_of_lt (by omega),
    ZMod.val_zero] at hv; omega

private def lf4CubeEquiv {P : ℕ} [NeZero P] [Fact P.Prime] (hP5 : 5 ≤ P) :
    ((ZMod P × ZMod P) × (ZMod P × ZMod P)) × ((ZMod P × ZMod P) × (ZMod P × ZMod P)) ≃
      (Fin 4 → ZMod P) × (Fin 4 → ZMod P) where
  toFun q :=
    let a1 := -q.1.1.1 - 2 * q.2.2.1 - 3 * q.2.2.2
    (fun i => if i = 0 then q.2.1.1 else if i = 1 then a1 else if i = 2 then q.2.2.1 else q.2.2.2,
     fun i => if i = 0 then q.2.1.2 else if i = 1 then a1 - q.1.1.2
       else if i = 2 then q.2.2.1 - (2 : ZMod P)⁻¹ * q.1.2.1 else q.2.2.2 - (3 : ZMod P)⁻¹ * q.1.2.2)
  invFun p :=
    (((-p.1 1 - 2 * p.1 2 - 3 * p.1 3, -(p.2 1 - p.1 1)),
      (-2 * (p.2 2 - p.1 2), -3 * (p.2 3 - p.1 3))),
     ((p.1 0, p.2 0), (p.1 2, p.1 3)))
  left_inv q := by
    rcases q with ⟨⟨⟨z, h1⟩, ⟨h2, h3⟩⟩, ⟨⟨a0, b0⟩, ⟨a2, a3⟩⟩⟩
    have hc2 := zmod_two_ne_zero hP5; have hc3 := zmod_three_ne_zero hP5
    refine Prod.ext (Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_)) (Prod.ext (Prod.ext rfl rfl) (Prod.ext rfl rfl))
    · change -(-z - 2 * a2 - 3 * a3) - 2 * a2 - 3 * a3 = z; ring
    · change -((-z - 2 * a2 - 3 * a3 - h1) - (-z - 2 * a2 - 3 * a3)) = h1; ring
    · change -2 * ((a2 - (2 : ZMod P)⁻¹ * h2) - a2) = h2
      linear_combination h2 * mul_inv_cancel₀ hc2
    · change -3 * ((a3 - (3 : ZMod P)⁻¹ * h3) - a3) = h3
      linear_combination h3 * mul_inv_cancel₀ hc3
  right_inv p := by
    rcases p with ⟨x0, x1⟩
    have hc2 := zmod_two_ne_zero hP5; have hc3 := zmod_three_ne_zero hP5
    refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
    · fin_cases i
      · rfl
      · change -(-x0 1 - 2 * x0 2 - 3 * x0 3) - 2 * x0 2 - 3 * x0 3 = x0 1; ring
      · rfl
      · rfl
    · fin_cases i
      · rfl
      · change (-(-x0 1 - 2 * x0 2 - 3 * x0 3) - 2 * x0 2 - 3 * x0 3) - (-(x1 1 - x0 1)) = x1 1; ring
      · change x0 2 - (2 : ZMod P)⁻¹ * (-2 * (x1 2 - x0 2)) = x1 2
        linear_combination (x1 2 - x0 2) * inv_mul_cancel₀ hc2
      · change x0 3 - (3 : ZMod P)⁻¹ * (-3 * (x1 3 - x0 3)) = x1 3
        linear_combination (x1 3 - x0 3) * inv_mul_cancel₀ hc3

/-- From `LinearForms4 P ν η` for prime `P >= 5`, deduce `u3Pow8Real (ν - 1) <= 256 * η`. -/
theorem u3Pow8Real_sub_one_le_of_linearForms4 {P : ℕ} [NeZero P] (hNp : P.Prime) (hP5 : 5 ≤ P)
    {ν : ZMod P → ℝ} {η : ℝ} (hLF : LinearForms4 P ν η) :
    u3Pow8Real (fun x => ν x - 1) ≤ 256 * η := by
  have : Fact P.Prime := ⟨hNp⟩
  have hPpos : (0 : ℝ) < (P : ℝ) := Nat.cast_pos.mpr hNp.pos
  let mkOm : (Fin 3 → Bool) → (Fin 4 → Bool) := fun τ => Fin.cons false τ
  let allS : Finset (Fin 4 × (Fin 4 → Bool)) :=
    Finset.univ.image fun τ : Fin 3 → Bool => ((0 : Fin 4), mkOm τ)
  have hmk_inj : Function.Injective (fun τ : Fin 3 → Bool => ((0 : Fin 4), mkOm τ)) := fun a b h => by
    funext i; simpa [mkOm] using congrFun (congrArg Prod.snd h) i.succ
  have hallS_card : allS.card = 8 := by
    rw [Finset.card_image_of_injective _ hmk_inj, Finset.card_univ]; decide
  have hprod_eval : ∀ (z h1 h2 h3 a0 b0 a2 a3 : ZMod P),
      let p := lf4CubeEquiv hP5 (((z, h1), (h2, h3)), ((a0, b0), (a2, a3)))
      (∏ s ∈ allS, (ν (gtForm4 s.1 (selPt4 s.2 p.1 p.2)) - 1)) =
        (ν z - 1) * (ν (z + h1) - 1) * (ν (z + h2) - 1) * (ν (z + h3) - 1) *
        (ν (z + h1 + h2) - 1) * (ν (z + h1 + h3) - 1) *
        (ν (z + h2 + h3) - 1) * (ν (z + h1 + h2 + h3) - 1) := by
    intro z h1 h2 h3 a0 b0 a2 a3 p
    have hgt : ∀ τ : Fin 3 → Bool,
        gtForm4 0 (selPt4 (mkOm τ) p.1 p.2) =
          z + (if τ 0 then h1 else 0) + (if τ 1 then h2 else 0) + (if τ 2 then h3 else 0) := by
      intro τ
      have h2c : (2 : ZMod P) * (2 : ZMod P)⁻¹ = 1 := mul_inv_cancel₀ (zmod_two_ne_zero hP5)
      have h3c : (3 : ZMod P) * (3 : ZMod P)⁻¹ = 1 := mul_inv_cancel₀ (zmod_three_ne_zero hP5)
      unfold gtForm4 selPt4
      rw [Fin.sum_univ_four]
      have h0 : mkOm τ 0 = false := rfl
      have h1' : mkOm τ 1 = τ 0 := rfl
      have h2' : mkOm τ 2 = τ 1 := rfl
      have h3' : mkOm τ 3 = τ 2 := rfl
      rw [h0, h1', h2', h3']
      simp only [Fin.val_zero, Fin.val_one, Fin.val_two, show ((3 : Fin 4) : ℕ) = 3 by rfl,
        Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, p, lf4CubeEquiv, Equiv.coe_fn_mk]
      have hd1 : (1 : Fin 4) ≠ 0 := by decide
      have hd20 : (2 : Fin 4) ≠ 0 := by decide
      have hd21 : (2 : Fin 4) ≠ 1 := by decide
      have hd30 : (3 : Fin 4) ≠ 0 := by decide
      have hd31 : (3 : Fin 4) ≠ 1 := by decide
      have hd32 : (3 : Fin 4) ≠ 2 := by decide
      simp only [hd1, hd20, hd21, hd30, hd31, hd32, ↓reduceIte]
      cases τ 0 <;> cases τ 1 <;> cases τ 2 <;>
        simp only [Bool.cond_true, Bool.cond_false, ↓reduceIte, Bool.false_eq_true]
      · ring
      · linear_combination h3 * h3c
      · linear_combination h2 * h2c
      · linear_combination h2 * h2c + h3 * h3c
      · ring
      · linear_combination h3 * h3c
      · linear_combination h2 * h2c
      · linear_combination h2 * h2c + h3 * h3c
    rw [Finset.prod_image (fun _ _ _ _ h => hmk_inj h)]
    have hrew : ∏ τ : Fin 3 → Bool, (ν (gtForm4 0 (selPt4 (mkOm τ) p.1 p.2)) - 1) =
        ∏ τ : Fin 3 → Bool,
          (ν (z + (if τ 0 then h1 else 0) + (if τ 1 then h2 else 0) + (if τ 2 then h3 else 0)) - 1) :=
      Finset.prod_congr rfl fun τ _ => by rw [hgt τ]
    rw [hrew]
    let e : (Fin 3 → Bool) ≃ Bool × Bool × Bool :=
      { toFun := fun τ => (τ 0, τ 1, τ 2)
        invFun := fun q i => match i with | ⟨0, _⟩ => q.1 | ⟨1, _⟩ => q.2.1 | ⟨2, _⟩ => q.2.2
        left_inv := fun τ => by funext i; fin_cases i <;> rfl
        right_inv := fun ⟨_, _, _⟩ => rfl }
    rw [← Equiv.prod_comp e.symm]
    simp_rw [Fintype.prod_prod_type, Fintype.prod_bool]
    simp only [e, Equiv.coe_fn_symm_mk, ↓reduceIte, Bool.false_eq_true, add_zero]
    ring
  have hu3_eq : u3Pow8Real (fun x => ν x - 1) =
      (∑ x0 : Fin 4 → ZMod P, ∑ x1 : Fin 4 → ZMod P,
        ∏ s ∈ allS, (ν (gtForm4 s.1 (selPt4 s.2 x0 x1)) - 1)) / (P : ℝ) ^ (2 * 4) := by
    let D : ZMod P → ZMod P → ZMod P → ZMod P → ℝ := fun z h1 h2 h3 =>
      (ν z - 1) * (ν (z + h1) - 1) * (ν (z + h2) - 1) * (ν (z + h3) - 1) *
      (ν (z + h1 + h2) - 1) * (ν (z + h1 + h3) - 1) *
      (ν (z + h2 + h3) - 1) * (ν (z + h1 + h2 + h3) - 1)
    have hsum_eq :
        ∑ x0 : Fin 4 → ZMod P, ∑ x1 : Fin 4 → ZMod P,
          ∏ s ∈ allS, (ν (gtForm4 s.1 (selPt4 s.2 x0 x1)) - 1) =
        (P : ℝ) ^ 4 * ∑ z : ZMod P, ∑ h1 : ZMod P, ∑ h2 : ZMod P, ∑ h3 : ZMod P, D z h1 h2 h3 := by
      rw [← Fintype.sum_prod_type', ← Equiv.sum_comp (lf4CubeEquiv hP5), Fintype.sum_prod_type]
      have hinner : ∀ q1 : (ZMod P × ZMod P) × (ZMod P × ZMod P),
          ∑ q2 : (ZMod P × ZMod P) × (ZMod P × ZMod P),
            ∏ s ∈ allS, (ν (gtForm4 s.1 (selPt4 s.2 (lf4CubeEquiv hP5 (q1, q2)).1
              (lf4CubeEquiv hP5 (q1, q2)).2)) - 1) =
          (P : ℝ) ^ 4 * D q1.1.1 q1.1.2 q1.2.1 q1.2.2 := fun q1 => by
        have hpt : ∀ q2 : (ZMod P × ZMod P) × (ZMod P × ZMod P),
            ∏ s ∈ allS, (ν (gtForm4 s.1 (selPt4 s.2 (lf4CubeEquiv hP5 (q1, q2)).1
              (lf4CubeEquiv hP5 (q1, q2)).2)) - 1) = D q1.1.1 q1.1.2 q1.2.1 q1.2.2 :=
          fun q2 => hprod_eval q1.1.1 q1.1.2 q1.2.1 q1.2.2 q2.1.1 q2.1.2 q2.2.1 q2.2.2
        simp_rw [hpt, Finset.sum_const, Finset.card_univ, Fintype.card_prod, ZMod.card, nsmul_eq_mul]
        push_cast; ring
      simp_rw [hinner, ← Finset.mul_sum, Fintype.sum_prod_type]
    rw [hsum_eq, u3Pow8Real]
    dsimp only [D]
    field_simp [hPpos.ne']; ring
  rw [hu3_eq]
  refine (le_abs_self _).trans ?_
  let L : Finset (Fin 4 × (Fin 4 → Bool)) → ℝ := fun S =>
    (∑ x0 : Fin 4 → ZMod P, ∑ x1 : Fin 4 → ZMod P,
      ∏ s ∈ S, ν (gtForm4 s.1 (selPt4 s.2 x0 x1))) / (P : ℝ) ^ (2 * 4)
  let c : Finset (Fin 4 × (Fin 4 → Bool)) → ℝ := fun S => ∏ _s ∈ allS \ S, (-1 : ℝ)
  have hc_abs : ∀ S, |c S| = 1 := fun S => by simp [c]
  have hsum_c : ∑ S ∈ allS.powerset, c S = 0 := by
    have h := Finset.prod_add (fun _ : Fin 4 × (Fin 4 → Bool) => (1 : ℝ)) (fun _ => (-1 : ℝ)) allS
    simp only [Finset.prod_const_one, one_mul, add_neg_cancel] at h
    have hne : allS.Nonempty := ⟨(0, mkOm (fun _ => false)), Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩⟩
    rw [show (∑ S ∈ allS.powerset, c S) = ∑ S ∈ allS.powerset, ∏ _s ∈ allS \ S, (-1 : ℝ) from rfl, ← h]
    exact Finset.prod_eq_zero hne.choose_spec rfl
  have hexp : ∀ x0 x1 : Fin 4 → ZMod P,
      ∏ s ∈ allS, (ν (gtForm4 s.1 (selPt4 s.2 x0 x1)) - 1) =
        ∑ S ∈ allS.powerset, c S * ∏ s ∈ S, ν (gtForm4 s.1 (selPt4 s.2 x0 x1)) := fun x0 x1 => by
    have h := Finset.prod_add (fun s : Fin 4 × (Fin 4 → Bool) => ν (gtForm4 s.1 (selPt4 s.2 x0 x1)))
      (fun _ => (-1 : ℝ)) allS
    simp only [← sub_eq_add_neg] at h
    rw [h]
    exact Finset.sum_congr rfl fun S _ => by dsimp only [c]; ring
  have htot :
      (∑ x0 : Fin 4 → ZMod P, ∑ x1 : Fin 4 → ZMod P,
        ∏ s ∈ allS, (ν (gtForm4 s.1 (selPt4 s.2 x0 x1)) - 1)) / (P : ℝ) ^ (2 * 4) =
      ∑ S ∈ allS.powerset, c S * (L S - 1) := by
    have h1 : (∑ x0 : Fin 4 → ZMod P, ∑ x1 : Fin 4 → ZMod P,
        ∏ s ∈ allS, (ν (gtForm4 s.1 (selPt4 s.2 x0 x1)) - 1)) / (P : ℝ) ^ (2 * 4) =
        ∑ S ∈ allS.powerset, c S * L S := by
      simp_rw [hexp]
      have hcomm2 :
          ∑ x0 : Fin 4 → ZMod P, ∑ x1 : Fin 4 → ZMod P, ∑ S ∈ allS.powerset,
            c S * ∏ s ∈ S, ν (gtForm4 s.1 (selPt4 s.2 x0 x1)) =
          ∑ S ∈ allS.powerset, c S * ∑ x0 : Fin 4 → ZMod P, ∑ x1 : Fin 4 → ZMod P,
            ∏ s ∈ S, ν (gtForm4 s.1 (selPt4 s.2 x0 x1)) := by
        calc _ = ∑ x0, ∑ S ∈ allS.powerset, ∑ x1, c S * ∏ s ∈ S, ν (gtForm4 s.1 (selPt4 s.2 x0 x1)) :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ S ∈ allS.powerset, ∑ x0, ∑ x1, c S * ∏ s ∈ S, ν (gtForm4 s.1 (selPt4 s.2 x0 x1)) :=
              Finset.sum_comm
          _ = _ := Finset.sum_congr rfl fun S _ => by simp_rw [← Finset.mul_sum]
      rw [hcomm2, Finset.sum_div]
      exact Finset.sum_congr rfl fun S _ => by dsimp only [L]; rw [mul_div_assoc]
    rw [h1]
    have h2 : ∑ S ∈ allS.powerset, c S * (L S - 1) =
        (∑ S ∈ allS.powerset, c S * L S) - ∑ S ∈ allS.powerset, c S := by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun S _ => by ring
    rw [h2, hsum_c, sub_zero]
  rw [htot]
  calc |∑ S ∈ allS.powerset, c S * (L S - 1)|
      ≤ ∑ S ∈ allS.powerset, |c S * (L S - 1)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _S ∈ allS.powerset, η := Finset.sum_le_sum fun S hS => by
        rw [abs_mul, hc_abs S, one_mul]
        refine hLF.2 S fun s hs => ?_
        have hsAll := Finset.mem_powerset.mp hS hs
        obtain ⟨τ, _, rfl⟩ := Finset.mem_image.mp hsAll
        rfl
    _ = 256 * η := by
        rw [Finset.sum_const, Finset.card_powerset, hallS_card, nsmul_eq_mul]; norm_num

/-- From `LinearForms4 P ν η` for prime `P >= 5` with `256 * η <= ε^8`, deduce `CutSmall3 P (ν - 1) ε`. -/
theorem cutSmall3_sub_one_of_linearForms4 {P : ℕ} [NeZero P] (hNp : P.Prime) (hP5 : 5 ≤ P)
    {ν : ZMod P → ℝ} {η ε : ℝ} (hε : 0 ≤ ε) (hLF : LinearForms4 P ν η) (hη : 256 * η ≤ ε ^ 8) :
    CutSmall3 P (fun x => ν x - 1) ε := by
  intro u hu
  have h8 := cutCorr3_pow8_le_u3Pow8Real (fun x => ν x - 1) u
    (fun i x => abs_le.mpr ⟨by linarith [(hu.1 i x).1], (hu.1 i x).2⟩) hu.2
  have hu3 := u3Pow8Real_sub_one_le_of_linearForms4 hNp hP5 hLF
  have hpow : |cutCorr3 P (fun x => ν x - 1) u| ^ (8 : ℕ) ≤ ε ^ (8 : ℕ) := by
    rw [show (8 : ℕ) = 2 * 4 by norm_num, pow_mul, sq_abs, ← pow_mul]
    exact h8.trans (hu3.trans hη)
  exact le_of_pow_le_pow_left₀ (by norm_num : (8 : ℕ) ≠ 0) hε hpow

end

end MrtTt2018
