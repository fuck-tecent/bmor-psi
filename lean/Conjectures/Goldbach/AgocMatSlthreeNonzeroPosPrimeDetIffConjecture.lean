import Mathlib

namespace Conjectures.Goldbach.SlthreeSplit

private theorem shift {a b m : ℤ} (ha : IsCoprime a m) (h : m ∣ b - a) :
    IsCoprime b m := by
  obtain ⟨t, ht⟩ := h
  rw [show b = a + m * t by linarith]
  exact ha.add_mul_left_left _

private theorem residues (k : ℤ) (m : ℕ) (hm : m ≠ 0) (hk : 2 ∣ m → 2 ∣ k) :
    ∃ x : ℤ, IsCoprime x (m : ℤ) ∧ IsCoprime (k + x) (m : ℤ) := by
  induction m using Nat.recOnPrimeCoprime with
  | zero => contradiction
  | prime_pow p n hp =>
    by_cases hn : n = 0
    · simp only [hn, pow_zero, Nat.cast_one]
      exact ⟨0, isCoprime_one_right, isCoprime_one_right⟩
    have h := Nat.prime_iff_prime_int.mp hp
    push_cast
    by_cases ha : (p : ℤ) ∣ k + 1
    · have hb : ¬ (p : ℤ) ∣ k + -1 := by
        intro hb
        have ht : (p : ℤ) ∣ 2 := by
          convert dvd_sub ha hb using 1
          ring
        have he : p = 2 := (Nat.dvd_prime Nat.prime_two).mp
          (Int.ofNat_dvd.mp ht) |>.resolve_left hp.ne_one
        subst p
        have hd := hk (dvd_pow_self 2 hn)
        norm_num at ha
        omega
      exact ⟨-1, isCoprime_one_left.neg_left, (h.coprime_iff_not_dvd.mpr hb).symm.pow_right⟩
    · exact ⟨1, isCoprime_one_left, (h.coprime_iff_not_dvd.mpr ha).symm.pow_right⟩
  | coprime a b ha hb hab ia ib =>
    obtain ⟨x, hx, hx'⟩ := ia (by omega) (fun h => hk (dvd_mul_of_dvd_left h b))
    obtain ⟨y, hy, hy'⟩ := ib (by omega) (fun h => hk (dvd_mul_of_dvd_right h a))
    obtain ⟨u,v,hu⟩ := Nat.isCoprime_iff_coprime.mpr hab
    let z := x + u * a * (y - x)
    have h₁ : (a : ℤ) ∣ z - x := ⟨u * (y - x), by unfold z; ring⟩
    have h₂ : (b : ℤ) ∣ z - y := by
      refine ⟨v * (x - y), ?_⟩
      unfold z
      linear_combination (y - x) * hu
    push_cast
    exact ⟨z, (shift hx h₁).mul_right (shift hy h₂),
      (shift hx' (by simpa using h₁ : (a : ℤ) ∣ k + z - (k + x))).mul_right
        (shift hy' (by simpa using h₂ : (b : ℤ) ∣ k + z - (k + y)))⟩

private def Good (z : ℤ) := 0 < z ∧ z.natAbs.Prime

private theorem getPrime {a m : ℤ} (hm : m ≠ 0) (ha : IsCoprime a m) :
    ∃ p : ℤ, Good p ∧ m ∣ p - a := by
  obtain ⟨p, hp, hpr, he⟩ := Nat.forall_exists_prime_gt_and_zmodEq 0
    (Int.natAbs_ne_zero.mpr hm) (a := a) (by rw [Int.natCast_natAbs]; exact ha.abs_right)
  refine ⟨p, ⟨by omega, by simpa⟩, ?_⟩
  exact Int.natAbs_dvd.mp (Int.modEq_iff_dvd.mp he.symm)

private theorem twoForms (a b c d : ℤ) (hn : 1 - c*d ≠ 0)
    (he : 2 ∣ 1 - c*d → 2 ∣ b + a) :
    ∃ u v : ℤ, Good (a + u + c*v) ∧ Good (b + d*u + v) := by
  let m := 1 - c*d
  have hk : 2 ∣ m.natAbs → 2 ∣ b - d*a := by
    intro ht
    have ht' : (2 : ℤ) ∣ 1 - c*d := Int.dvd_natAbs.mp (Int.ofNat_dvd.mpr ht)
    have ho : ¬ (2 : ℤ) ∣ d := by
      intro h
      have h' := dvd_mul_of_dvd_right h c
      omega
    have hd : (2 : ℤ) ∣ d + 1 := by omega
    convert dvd_sub (he ht') (dvd_mul_of_dvd_left hd a) using 1
    ring
  obtain ⟨x, hx, hy⟩ := residues (b - d*a) m.natAbs (Int.natAbs_ne_zero.mpr hn) hk
  rw [Int.natCast_natAbs, IsCoprime.abs_right_iff] at hx hy
  have hc : IsCoprime c m := ⟨d, 1, by unfold m; ring⟩
  obtain ⟨p, hp, s, hs⟩ := getPrime hn (hc.mul_left hx)
  obtain ⟨q, hq, t, ht⟩ := getPrime hn hy
  let v := t + x - d*s
  refine ⟨p - a - c*v, v, ?_, ?_⟩
  · convert hp using 1
    ring
  · convert hq using 1
    unfold v
    linear_combination d * hs - ht

private abbrev M := Matrix (Fin 3) (Fin 3) ℤ
private def Split (A : M) := ∃ X Y : M, X.trace = 0 ∧ Y.trace = 0 ∧
    Good X.det ∧ Good Y.det ∧ X + Y = A
private def Div (r : ℤ) (A : M) := ∀ i j, r ∣ A i j

private theorem evenSum (A X : M) (h : Div 2 A) :
    (2 : ℤ) ∣ (A - X).det + X.det := by
  let f : ℤ →+* ZMod 2 := Int.castRingHom _
  have hz : f.mapMatrix A = 0 := by
    ext i j
    change (A i j : ZMod 2) = 0
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (h i j)
  have ht : f ((A - X).det + X.det) = 0 := by
    rw [map_add, f.map_det, f.map_det, map_sub, hz, zero_sub, Matrix.det_neg]
    rw [Fintype.card_fin]
    ring
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp ht

private theorem chooseCol (a b : ℤ) (h : a ≠ 0 ∨ b ≠ 0) :
    ∃ r s i j g : ℤ, r*j - s*i = 1 ∧ a = g*i ∧ b = g*j ∧ g ≠ 0 := by
  have hg : (a.gcd b : ℤ) ≠ 0 := by
    exact_mod_cast mt (Int.gcd_eq_zero_iff.mp) (by tauto)
  obtain ⟨i, hi⟩ := Int.gcd_dvd_left a b
  obtain ⟨j, hj⟩ := Int.gcd_dvd_right a b
  refine ⟨a.gcdB b, -a.gcdA b, i, j, _, ?_, hi, hj, hg⟩
  apply mul_left_cancel₀ hg
  linear_combination - Int.gcd_eq_gcd_ab a b - (a.gcdA b) * hi - (a.gcdB b) * hj

private theorem chooseShift (z g d : ℤ) (hg : g ≠ 0) :
    ∃ t : ℤ, 1 - (z - t*g)*d ≠ 0 ∧ (2 ∣ 1 - (z - t*g)*d → 2 ∣ g) := by
  have aux : ∃ t : ℤ, 2 ∣ z - t*g ∨ 2 ∣ g := by
    by_cases h : 2 ∣ z
    · exact ⟨0, Or.inl (by simpa)⟩
    · exact ⟨1, by rw [one_mul]; omega⟩
  obtain ⟨t, ht⟩ := aux
  by_cases h : 1 - (z - t*g)*d = 0
  · have he : 2 ∣ g := by
      rcases ht with ht|ht
      · have := dvd_mul_of_dvd_left ht d
        omega
      · exact ht
    refine ⟨t + 1, ?_, fun _ => he⟩
    have hd : d ≠ 0 := by intro hd; simp [hd] at h
    intro h'
    apply mul_ne_zero hg hd
    linear_combination h' - h
  · refine ⟨t, h, fun hc => ?_⟩
    rcases ht with ht|ht
    · have := dvd_mul_of_dvd_left ht d
      omega
    · exact ht

private def minor₁ (X : M) := X 1 0 * X 2 1 - X 2 0 * X 1 1
private def minor₂ (X : M) := X 2 0 * X 1 2 - X 1 0 * X 2 2
private def row (u v : ℤ) : M := !![0,v,u; 0,0,0; 0,0,0]

private theorem detRow (X : M) (u v : ℤ) :
    (X + row u v).det = X.det + minor₁ X * u + minor₂ X * v := by
  simp [Matrix.det_fin_three, row, minor₁, minor₂]
  ring

private theorem detSubRow (X : M) (u v : ℤ) :
    (X - row u v).det = X.det - minor₁ X * u - minor₂ X * v := by
  simp [Matrix.det_fin_three, row, minor₁, minor₂]
  ring

private theorem completeSplit (A X : M) (ha : A.trace = 0) (hx : X.trace = 0)
    (h₁ : minor₁ X = 1) (h₂ : minor₂ (A-X) = -1)
    (hn : 1 - minor₂ X * (-minor₁ (A-X)) ≠ 0)
    (he : 2 ∣ 1 - minor₂ X * (-minor₁ (A-X)) → Div 2 A) : Split A := by
  obtain ⟨u,v,hu,hv⟩ := twoForms X.det (A-X).det _ _ hn (fun h => evenSum A X (he h))
  have hr : (row u v).trace = 0 := by simp [Matrix.trace_fin_three, row]
  refine ⟨X + row u v, A-X-row u v, by rw [Matrix.trace_add, hx, hr, add_zero],
    by rw [Matrix.trace_sub, Matrix.trace_sub, ha, hx, hr]; ring, ?_, ?_, by abel⟩
  · rwa [detRow, h₁, one_mul]
  · rw [detSubRow, h₂]
    convert hv using 1
    ring

set_option maxHeartbeats 800000 in
private theorem firstCol (A : M) (ha : A.trace = 0) (h : A 1 0 ≠ 0 ∨ A 2 0 ≠ 0)
    (he : 2 ∣ A 1 0 → 2 ∣ A 2 0 → Div 2 A) : Split A := by
  obtain ⟨r,s,i,j,g,hu,hi,hj,hg⟩ := chooseCol _ _ h
  let w := A 1 0 - r
  let y := A 2 0 - s
  have hw : w*j - y*i = -1 := by
    unfold w y
    linear_combination j * hi - i * hj - hu
  have hw' : r*y - s*w = g := by
    unfold w y
    linear_combination r * hj - s * hi + g * hu
  let d := y * (A 1 1 - i) - w * (A 2 1 - j)
  let z := s * (A 1 2 + i) - r * (A 2 2 + j)
  obtain ⟨t, ht, ht'⟩ := chooseShift z g d hg
  let l := A 1 2 + i + t*w
  let m := A 2 2 + j + t*y
  let X : M := !![-i-m,0,0; r,i,l; s,j,m]
  have hx : X.trace = 0 := by simp [Matrix.trace_fin_three, X]; ring
  have h₁ : minor₁ X = 1 := by simpa [minor₁, X] using hu
  have h₂ : minor₂ (A-X) = -1 := by
    change (A 2 0 - s) * (A 1 2 - l) - (A 1 0 - r) * (A 2 2 - m) = -1
    change y * (A 1 2 - l) - w * (A 2 2 - m) = -1
    unfold l m
    linear_combination hw
  have hc : minor₂ X = z - t*g := by
    change s*l - r*m = _
    unfold l m z
    linear_combination -t * hw'
  have hd : -minor₁ (A-X) = d := by
    change -(w * (A 2 1 - j) - y * (A 1 1 - i)) = d
    unfold d
    ring
  apply completeSplit A X ha hx h₁ h₂
  · rwa [hc, hd]
  · rw [hc, hd]
    intro hdiv
    exact he (hi.symm ▸ dvd_mul_of_dvd_left (ht' hdiv) i)
      (hj.symm ▸ dvd_mul_of_dvd_left (ht' hdiv) j)

private def Bad (A : M) := A.trace = 0 ∧ ¬ Split A

private theorem conjugate (A P Q : M) (hp : P * Q = 1) (ha : Bad A) :
    Bad (Q * A * P) := by
  have hq : Q * P = 1 := mul_eq_one_comm.mp hp
  constructor
  · rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hp, one_mul, ha.1]
  · rintro ⟨X,Y,hx,hy,dx,dy,hs⟩
    have tr (Z : M) : (P * Z * Q).trace = Z.trace := by
      rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hq, one_mul]
    have dt (Z : M) : (P * Z * Q).det = Z.det := by
      rw [Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← Matrix.det_mul, hp,
        Matrix.det_one, one_mul]
    apply ha.2
    refine ⟨P * X * Q, P * Y * Q, by rwa [tr], by rwa [tr], by rwa [dt], by rwa [dt], ?_⟩
    rw [← add_mul, ← mul_add, hs, ← mul_assoc, ← mul_assoc, hp, one_mul, mul_assoc, hp, mul_one]

set_option maxHeartbeats 1200000 in
private theorem allEntries (n : ℤ) (hn : n = 2 ∨ n = 0)
    (col : ∀ A : M, Bad A → n ∣ A 1 0 ∧ n ∣ A 2 0) (A : M) (ha : Bad A) : Div n A := by
  let P : M := !![0,1,0; 1,0,0; 0,0,1]
  let Q : M := !![0,0,1; 0,1,0; 1,0,0]
  let U : M := !![1,0,0; 1,1,0; 1,0,1]
  let V : M := !![1,0,0; -1,1,0; -1,0,1]
  have hp : P * P = 1 := by decide
  have hq : Q * Q = 1 := by decide
  have hu : U * V = 1 := by decide
  obtain ⟨h10,h20⟩ := col A ha
  have h₁ := col _ (conjugate A P P hp ha)
  have h₂ := col _ (conjugate A Q Q hq ha)
  have h₃ := col _ (conjugate A U V hu ha)
  simp [P, Q, U, V, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_three] at h₁ h₂ h₃
  have ht := ha.1
  rw [Matrix.trace_fin_three] at ht
  have hd : n ∣ A 0 0 ∧ n ∣ A 1 1 ∧ n ∣ A 2 2 := by
    rcases hn with rfl|rfl
    · omega
    · simp only [zero_dvd_iff] at *
      omega
  intro i j
  fin_cases i <;> fin_cases j <;> simp <;> tauto

private theorem splitNonzero (A : M) (ht : A.trace = 0) (h : A ≠ 0) : Split A := by
  by_contra hs
  have he : ∀ B : M, Bad B → Div 2 B := by
    apply allEntries 2 (Or.inl rfl)
    intro B hb
    by_contra hn
    apply hb.2
    apply firstCol B hb.1
    · by_contra! hz
      exact hn (by simp [hz.1, hz.2])
    · exact fun u v => (hn ⟨u,v⟩).elim
  have hz : ∀ B : M, Bad B → Div 0 B := by
    apply allEntries 0 (Or.inr rfl)
    intro B hb
    simp only [zero_dvd_iff]
    by_contra! hn
    apply hb.2
    exact firstCol B hb.1 (by tauto) (fun _ _ => he B hb)
  apply h
  ext i j
  exact zero_dvd_iff.mp (hz A ⟨ht, hs⟩ i j)

end Conjectures.Goldbach.SlthreeSplit

open Conjectures.Goldbach.SlthreeSplit

theorem Conjectures.Goldbach.AgocMatSlthreeNonzeroPosPrimeDetIffConjecture : (by
  classical
  exact ∀ A : Matrix (Fin 3) (Fin 3) ℤ,
    Matrix.trace A = 0 →
    ((∃ X Y : Matrix (Fin 3) (Fin 3) ℤ,
      Matrix.trace X = 0 ∧ Matrix.trace Y = 0 ∧
      0 < X.det ∧ 0 < Y.det ∧
      X.det.natAbs.Prime ∧ Y.det.natAbs.Prime ∧
      X + Y = A) ↔ A ≠ 0)) := by
  intro A ht
  constructor
  · rintro ⟨X,Y,_,_,hx,hy,_,_,hs⟩ hz
    rw [hz] at hs
    have hneg : Y = -X := by rw [← neg_eq_iff_add_eq_zero.mpr hs]
    rw [hneg, Matrix.det_neg, Fintype.card_fin] at hy
    norm_num at hy
    omega
  · intro h
    obtain ⟨X,Y,hx,hy,dx,dy,hs⟩ := splitNonzero A ht h
    exact ⟨X,Y,hx,hy,dx.1,dy.1,dx.2,dy.2,hs⟩
