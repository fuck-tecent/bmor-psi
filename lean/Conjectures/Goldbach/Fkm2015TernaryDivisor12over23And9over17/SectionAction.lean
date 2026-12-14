import Conjectures.Goldbach.Fkm2015TernaryDivisor12over23And9over17.Section
import Conjectures.Goldbach.Fkm2015TernaryDivisor12over23And9over17.PositiveComm
import Conjectures.Goldbach.Fkm2015TernaryDivisor12over23And9over17.Connections
import Mathlib.Tactic.Module

/-!
## Connection on the two finite sections

All calculations below take place after applying a linear map killing
the six relation spaces. In particular no multiplication of two classes
in the differential quotient is used.
-/

noncomputable section
namespace Dwork.FKM
open DworkSpace
namespace SectionCalc

variable {p : ℕ} [Fact p.Prime] {P : EndW p} {a b l : ℂ_[p]}

private def mon (p : ℕ) [Fact p.Prime] (i j k : ℕ) := U p ^ i * V p ^ j * Z p ^ k

private lemma mon_u (i j k : ℕ) : mon p (i+1) j k = U p * mon p i j k := by
  rw [mon, mon, pow_succ']
  ac_rfl

private lemma mon_v (i j k : ℕ) : mon p i (j+1) k = V p * mon p i j k := by
  rw [mon, mon, pow_succ']
  ac_rfl

private lemma mon_z (i j k : ℕ) : mon p i j (k+1) = Z p * mon p i j k := by
  rw [mon, mon, pow_succ']
  ac_rfl

private lemma eval_x (hx : ∀ f, P (dxe false f) = 0) (i j k : ℕ) :
    P (X 0 (mon p i j k)) = (((i : ℂ_[p]) + k) • P (mon p i j k) +
      P (mon p (i+1) j k)) + P (mon p i j (k+1)) := by
  have h := hx (mon p i j k)
  simp only [dxe, dx, Bool.false_eq_true, ite_false, sub_zero, sub_apply, map_sub,
    sub_eq_zero] at h
  rw [sub_eq_iff_eq_add] at h
  rw [h, mon_u, mon_z, mon, X3_UVZ, X5_UVZ]
  simp only [map_add, map_smul]
  module

private lemma eval_y (hy : ∀ f, P (dye true false f) = 0) (i j k : ℕ) :
    P (X 1 (mon p i j k)) = (((j : ℂ_[p]) + k) • P (mon p i j k) +
      P (mon p i (j+1) k)) + P (mon p i j (k+1)) := by
  have h := hy (mon p i j k)
  simp only [dye, dy, Bool.true_and, Bool.false_eq_true, ite_true, ite_false,
    sub_zero, sub_apply, map_sub, sub_eq_zero] at h
  rw [sub_eq_iff_eq_add] at h
  rw [h, mon_v, mon_z, mon, X4_UVZ, X5_UVZ]
  simp only [map_add, map_smul]
  module

private lemma eval_z (hz : ∀ f, P (dz f) = 0) (i j k : ℕ) :
    P (X 2 (mon p i j k)) = (k : ℂ_[p]) • P (mon p i j k) +
      P (mon p i j (k+1)) := by
  have h := hz (mon p i j k)
  simp only [dz, sub_apply, map_sub, sub_eq_zero] at h
  rw [h, mon_z, mon, X5_UVZ, map_add, map_smul]

private lemma lower_x (h1 : ∀ f, P (R1 a f) = 0) (i j k : ℕ) :
    P (X 0 (mon p (i+1) j k)) = (dworkGamma p ^ 2 * a) • P (mon p i j k) := by
  have h := h1 (mon p i j k)
  simp only [R1, L1, M1, mulLeftCLM_apply, sub_mul, Algebra.algebraMap_eq_smul_one,
    smul_mul_assoc, one_mul, map_sub, map_smul, sub_eq_zero] at h
  have he : X 0 (mon p (i+1) j k) =
      dworkGamma p ^ 2 • ((var 0 * var 3) * mon p i j k) := by
    rw [mon, X0_UVZ]
    change dworkGamma p • (var 0 * mon p (i+1) j k) = _
    rw [mon_u, U, smul_mul_assoc, mul_smul_comm, smul_smul, sq, mul_assoc]
  rw [he, map_smul, h, smul_smul]

private lemma lower_y (h2 : ∀ f, P (R2 true b f) = 0) (i j k : ℕ) :
    P (X 1 (mon p i (j+1) k)) = (dworkGamma p ^ 2 * b) • P (mon p i j k) := by
  have h := h2 (mon p i j k)
  simp only [R2, L2, ite_true, M2, mulLeftCLM_apply, sub_mul, Algebra.algebraMap_eq_smul_one,
    smul_mul_assoc, one_mul, map_sub, map_smul, sub_eq_zero] at h
  have he : X 1 (mon p i (j+1) k) =
      dworkGamma p ^ 2 • ((var 1 * var 4) * mon p i j k) := by
    rw [mon, X1_UVZ]
    change dworkGamma p • (var 1 * mon p i (j+1) k) = _
    rw [mon_v, V, smul_mul_assoc, mul_smul_comm, smul_smul, sq, mul_assoc]
  rw [he, map_smul, h, smul_smul]

private lemma lower_z (h3 : ∀ f, P (R3 true l f) = 0) (i j k : ℕ) :
    P (X 2 (mon p i j (k+1))) = l • P (mon p (i+1) (j+1) k) := by
  have h := h3 (mon p i j k)
  simp only [R3, L3, M3, ite_true, mulLeftCLM_apply, sub_mul, smul_mul_assoc,
    map_sub, map_smul, sub_eq_zero] at h
  have he : X 2 (mon p i j (k+1)) =
      dworkGamma p ^ 2 • ((var 2 * var 5) * mon p i j k) := by
    rw [mon, X2_UVZ]
    change dworkGamma p • (var 2 * mon p i j (k+1)) = _
    rw [mon_z, Z, smul_mul_assoc, mul_smul_comm, smul_smul, sq, mul_assoc]
  rw [he, map_smul, h, mon_u, mon_v, U, V, smul_mul_assoc, smul_mul_assoc, mul_smul_comm,
    ← mul_assoc]
  simp only [map_smul]
  module

private lemma xz (hx : ∀ f, P (dxe false f) = 0) (hz : ∀ f, P (dz f) = 0)
    (h3 : ∀ f, P (R3 true l f) = 0) (j : ℕ) :
    P (X 0 (mon p 0 j 1)) = P (mon p 1 j 1) + l • P (mon p 1 (j+1) 0) := by
  rw [eval_x hx, ← lower_z h3 0 j 0, eval_z hz]
  simp only [Nat.cast_zero, zero_add, Nat.cast_one, one_smul]
  abel

private lemma yz (hy : ∀ f, P (dye true false f) = 0) (hz : ∀ f, P (dz f) = 0)
    (h3 : ∀ f, P (R3 true l f) = 0) (i : ℕ) :
    P (X 1 (mon p i 0 1)) = P (mon p i 1 1) + l • P (mon p (i+1) 1 0) := by
  rw [eval_y hy, ← lower_z h3 i 0 0, eval_z hz]
  simp only [Nat.cast_zero, zero_add, Nat.cast_one, one_smul]
  abel

private lemma x8 (hx : ∀ f, P (dxe false f) = 0) (hy : ∀ f, P (dye true false f) = 0)
    (hz : ∀ f, P (dz f) = 0) (h1 : ∀ f, P (R1 a f) = 0) (h2 : ∀ f, P (R2 true b f) = 0)
    (h3 : ∀ f, P (R3 true l f) = 0) (j : Fin 8) :
    let A := dworkGamma p ^ 2 * a
    let B := dworkGamma p ^ 2 * b
    P (X 0 (basis8 p l j)) =
    ![P (U p) + P (Z p), A • P 1, P (U p * V p) + P (V p * Z p),
      P (U p * Z p) + l • P (U p * V p), A • P (V p), A • P (Z p),
      P (R p l) + (l*B) • P (U p),
      ((1-l)*A) • P (V p * Z p) - (l*A) • P (V p)] j := by
  fin_cases j <;> simp [basis8]
  · simpa [mon] using eval_x hx 0 0 0
  · simpa [mon] using lower_x h1 0 0 0
  · simpa [mon] using eval_x hx 0 1 0
  · simpa [mon] using xz hx hz h3 0
  · simpa [mon] using lower_x h1 0 1 0
  · simpa [mon] using lower_x h1 0 0 1
  · have he := lower_y h2 1 0 0
    rw [eval_y hy] at he
    have hq := xz hx hz h3 1
    rw [show P (mon p 1 (1+1) 0) = _ from
      (eq_sub_of_add_eq' (eq_sub_of_add_eq he))] at hq
    simp [mon] at hq
    rw [hq, R, map_sub, map_smul, map_smul]
    module
  · have hA := lower_x h1 0 1 1
    have hB := lower_x h1 0 1 0
    simp [mon] at hA hB
    rw [R, map_sub, map_smul, map_smul, map_sub, map_smul, map_smul, hA, hB,
      smul_smul, smul_smul]

private lemma y8 (hx : ∀ f, P (dxe false f) = 0) (hy : ∀ f, P (dye true false f) = 0)
    (hz : ∀ f, P (dz f) = 0) (h1 : ∀ f, P (R1 a f) = 0) (h2 : ∀ f, P (R2 true b f) = 0)
    (h3 : ∀ f, P (R3 true l f) = 0) (j : Fin 8) :
    let A := dworkGamma p ^ 2 * a
    let B := dworkGamma p ^ 2 * b
    P (X 1 (basis8 p l j)) =
    ![P (V p) + P (Z p), P (U p * V p) + P (U p * Z p), B • P 1,
      P (V p * Z p) + l • P (U p * V p), B • P (U p),
      P (R p l) + (l*A) • P (V p), B • P (Z p),
      ((1-l)*B) • P (U p * Z p) - (l*B) • P (U p)] j := by
  fin_cases j <;> simp [basis8]
  · simpa [mon] using eval_y hy 0 0 0
  · simpa [mon] using eval_y hy 1 0 0
  · simpa [mon] using lower_y h2 0 0 0
  · simpa [mon] using yz hy hz h3 0
  · simpa [mon] using lower_y h2 1 0 0
  · have he := lower_x h1 0 1 0
    rw [eval_x hx] at he
    have hq := yz hy hz h3 1
    rw [show P (mon p (1+1) 1 0) = _ from
      (eq_sub_of_add_eq' (eq_sub_of_add_eq he))] at hq
    simp [mon] at hq
    rw [hq, R, map_sub, map_smul, map_smul]
    module
  · simpa [mon] using lower_y h2 0 0 1
  · have hA := lower_y h2 1 0 1
    have hB := lower_y h2 1 0 0
    simp [mon] at hA hB
    rw [R, map_sub, map_smul, map_smul, map_sub, map_smul, map_smul, hA, hB,
      smul_smul, smul_smul]

end SectionCalc

open SectionCalc
variable {p : ℕ} [Fact p.Prime]

theorem action8 {a b l : ℂ_[p]} {P : EndW p}
    (hx : ∀ f, P (dxe false f) = 0) (hy : ∀ f, P (dye true false f) = 0)
    (hz : ∀ f, P (dz f) = 0) (h1 : ∀ f, P (R1 a f) = 0)
    (h2 : ∀ f, P (R2 true b f) = 0) (h3 : ∀ f, P (R3 true l f) = 0) (j : Fin 8) :
    P (H true (basis8 p l j)) =
      P (∑ i, (G8 (dworkGamma p ^ 2 * a) (dworkGamma p ^ 2 * b) l i j) • basis8 p l i) := by
  rw [H, add_apply, smul_apply, smul_apply, map_add, map_smul, map_smul,
    x8 hx hy hz h1 h2 h3 j, y8 hx hy hz h1 h2 h3 j]
  fin_cases j <;>
    simp [r, s, G8, basis8, Fin.sum_univ_succ] <;> module

theorem actions8 {l : ℂ_[p]} {P : EndW p}
    (hx : ∀ f, P (dxe false f) = 0) (hy : ∀ f, P (dye true false f) = 0)
    (hz : ∀ f, P (dz f) = 0) (h1 : ∀ f, P (R1 0 f) = 0)
    (h2 : ∀ f, P (R2 true 0 f) = 0) (h3 : ∀ f, P (R3 true l f) = 0) (j : Fin 8) :
    P (X 0 (basis8 p l j)) = P (∑ i, X₁₈ l i j • basis8 p l i) ∧
    P (X 1 (basis8 p l j)) = P (∑ i, X₂₈ l i j • basis8 p l i) := by
  rw [x8 hx hy hz h1 h2 h3 j, y8 hx hy hz h1 h2 h3 j]
  fin_cases j <;> simp [X₁₈, X₂₈, basis8, Fin.sum_univ_succ, add_comm]

namespace SectionCalc

variable {P : EndW p} {a l : ℂ_[p]}

private lemma y_to_z (hy : ∀ f, P (dye false false f) = 0) (f : W p) :
    P (X 1 f) = P (X 5 f) := by
  simpa [dye, dy, sub_eq_zero] using hy f

private lemma lower_q (hy : ∀ f, P (dye false false f) = 0)
    (hz : ∀ f, P (dz f) = 0) (h3 : ∀ f, P (R3 false l f) = 0) (i : ℕ) :
    P (X 1 (U p ^ i * Q p)) = (dworkGamma p ^ 2 * l) • P (U p ^ (i+1)) := by
  have h := h3 (mon p i 0 0)
  simp only [R3, L3, M3, Bool.false_eq_true, ite_false, mulLeftCLM_apply, sub_mul,
    smul_mul_assoc, map_sub, map_smul, sub_eq_zero] at h
  have he : X 1 (X 2 (mon p i 0 1)) = dworkGamma p ^ 3 •
      ((var 1 * var 2 * var 5) * mon p i 0 0) := by
    rw [mon, X2_UVZ, map_smul, X_mul, euler_var, ite_eq_right (by decide : (1 : Fin 6) ≠ 2),
      zero_mul, zero_add, X1_UVZ]
    change dworkGamma p • (var 2 * (dworkGamma p • (var 1 * mon p i 0 (0+1)))) = _
    rw [mon_z, Z, smul_mul_assoc]
    simp only [mul_smul_comm, smul_smul]
    rw [show dworkGamma p * (dworkGamma p * dworkGamma p) = dworkGamma p ^ 3 by ring]
    congr 1
    ac_rfl
  have hg : X 5 (mon p i 0 1) = U p ^ i * Q p := by
    rw [mon, X5_UVZ, Q]
    simp
    ring
  have hd (f : W p) : P (X 2 f) = P (X 5 f) := by simpa [dz, sub_eq_zero] using hz f
  have hs := congrArg P he
  rw [y_to_z hy, X_comm 5 2, hd, hg, map_smul, h] at hs
  rw [y_to_z hy, hs]
  simp only [mon, pow_zero, mul_one]
  rw [pow_succ' (U p), U, smul_mul_assoc, map_smul]
  module

private lemma eval_y6 (hy : ∀ f, P (dye false false f) = 0) (i k : ℕ) :
    P (X 1 (mon p i 0 k)) = (k : ℂ_[p]) • P (mon p i 0 k) + P (mon p i 0 (k+1)) := by
  rw [y_to_z hy, mon_z, mon, X5_UVZ, map_add, map_smul]

private lemma x6 (hx : ∀ f, P (dxe false f) = 0) (hy : ∀ f, P (dye false false f) = 0)
    (hz : ∀ f, P (dz f) = 0) (h1 : ∀ f, P (R1 a f) = 0)
    (h3 : ∀ f, P (R3 false l f) = 0) (j : Fin 6) :
    let A := dworkGamma p ^ 2 * a
    let D := dworkGamma p ^ 2 * l
    P (X 0 (basis6 p j)) =
    ![P (U p) + P (Z p), P (U p * Z p) + P (Q p), P (U p * Q p) + D • P (U p),
      A • P 1, A • P (Z p), A • P (Q p)] j := by
  fin_cases j <;> simp [basis6]
  · simpa [mon] using eval_x hx 0 0 0
  · have h := eval_x hx 0 0 1
    simp [mon] at h
    rw [h, Q, map_add]
    abel
  · have h := lower_q hy hz h3 0
    simp only [pow_zero, one_mul, Nat.zero_add, pow_one, y_to_z hy] at h
    have ht := hx (Q p)
    simp only [dxe, dx, Bool.false_eq_true, ite_false, sub_zero, sub_apply, map_sub,
      sub_eq_zero, h] at ht
    have hu : X 3 (Q p) = U p * Q p := by
      have hk (k : ℕ) : X 3 (Z p ^ k) = U p * Z p ^ k := by simpa using X3_UVZ p 0 0 k
      have hk1 := hk 1
      rw [pow_one] at hk1
      rw [Q, map_add, hk, hk1, mul_add]
    rw [hu] at ht
    exact sub_eq_iff_eq_add'.mp ht
  · simpa [mon] using lower_x h1 0 0 0
  · simpa [mon] using lower_x h1 0 0 1
  · have hA := lower_x h1 0 0 2
    have hB := lower_x h1 0 0 1
    simp [mon] at hA hB
    rw [Q, mul_add, map_add, map_add, hA, hB, map_add, smul_add]

private lemma y6 (hx : ∀ f, P (dxe false f) = 0) (hy : ∀ f, P (dye false false f) = 0)
    (hz : ∀ f, P (dz f) = 0) (h1 : ∀ f, P (R1 a f) = 0)
    (h3 : ∀ f, P (R3 false l f) = 0) (j : Fin 6) :
    let A := dworkGamma p ^ 2 * a
    let D := dworkGamma p ^ 2 * l
    P (X 1 (basis6 p j)) =
    ![P (Z p), P (Q p), D • P (U p), P (U p * Z p), P (U p * Q p),
      D • (A • P 1 - P (U p * Z p) - P (U p))] j := by
  fin_cases j <;> simp [basis6]
  · simpa [mon] using eval_y6 hy 0 0
  · simpa [mon, Q, add_comm] using eval_y6 hy 0 1
  · simpa using lower_q hy hz h3 0
  · simpa [mon] using eval_y6 hy 1 0
  · simpa [mon, Q, mul_add, add_comm] using eval_y6 hy 1 1
  · have he := lower_x h1 0 0 0
    rw [eval_x hx] at he
    have hq := lower_q hy hz h3 1
    simp [mon] at he hq
    rw [hq, eq_sub_of_add_eq' (eq_sub_of_add_eq he)]

end SectionCalc

theorem action6 {a l : ℂ_[p]} {P : EndW p}
    (hx : ∀ f, P (dxe false f) = 0) (hy : ∀ f, P (dye false false f) = 0)
    (hz : ∀ f, P (dz f) = 0) (h1 : ∀ f, P (R1 a f) = 0)
    (h3 : ∀ f, P (R3 false l f) = 0) (j : Fin 6) :
    P (H false (basis6 p j)) =
      P (∑ i, (G6 (dworkGamma p ^ 2 * a) (dworkGamma p ^ 2 * l) i j) • basis6 p i) := by
  rw [H, add_apply, smul_apply, smul_apply, map_add, map_smul, map_smul,
    x6 hx hy hz h1 h3 j, y6 hx hy hz h1 h3 j]
  fin_cases j <;>
    simp [r, s, G6, basis6, Fin.sum_univ_succ] <;> module

theorem actions6 {P : EndW p}
    (hx : ∀ f, P (dxe false f) = 0) (hy : ∀ f, P (dye false false f) = 0)
    (hz : ∀ f, P (dz f) = 0) (h1 : ∀ f, P (R1 0 f) = 0)
    (h3 : ∀ f, P (R3 false 0 f) = 0) (j : Fin 6) :
    P (X 0 (basis6 p j)) = P (∑ i, X₁₆ ℂ_[p] i j • basis6 p i) ∧
    P (X 1 (basis6 p j)) = P (∑ i, X₂₆ ℂ_[p] i j • basis6 p i) := by
  rw [x6 hx hy hz h1 h3 j, y6 hx hy hz h1 h3 j]
  fin_cases j <;> simp [X₁₆, X₂₆, basis6, Fin.sum_univ_succ, add_comm]

end Dwork.FKM
