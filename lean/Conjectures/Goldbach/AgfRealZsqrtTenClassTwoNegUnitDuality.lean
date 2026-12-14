import Mathlib

namespace AgfRealZsqrtTenClassTwoNegUnitDuality_aux

open Zsqrtd

theorem cancelLeft {d : ℤ} {p a b : Zsqrtd d} (hn : p.norm ≠ 0)
    (h : p * a = p * b) : a = b := by
  apply Zsqrtd.eq_of_smul_eq_smul_left hn
  rw [norm_eq_mul_conj, mul_comm p, mul_assoc, mul_assoc, h]

theorem dividesInt {d : ℤ} {p : Zsqrtd d} (hp : Prime p) (hn : p.norm ≠ 0)
    {a : ℤ} (ha : ¬ IsUnit (a : Zsqrtd d)) (hd : a ∣ p.norm) :
    p ∣ (a : Zsqrtd d) := by
  obtain ⟨b, h⟩ := hd
  have hv : p ∣ (a : Zsqrtd d) * (b : Zsqrtd d) := by
    rw [← Int.cast_mul, ← h, norm_eq_mul_conj]
    exact dvd_mul_right _ _
  rcases hp.dvd_or_dvd hv with hx | ⟨w, hw⟩
  · exact hx
  have he : star p = (a : Zsqrtd d) * w := by
    apply cancelLeft hn
    rw [← norm_eq_mul_conj, h, Int.cast_mul, hw]
    ac_rfl
  have hq : p = (a : Zsqrtd d) * star w := by
    simpa [mul_comm] using congrArg star he
  rcases hp.dvd_or_dvd (show p ∣ (a : Zsqrtd d) * star w from ⟨1, by rw [mul_one, ← hq]⟩) with hh | ⟨v, hv⟩
  · exact hh
  exfalso
  apply ha
  apply isUnit_iff_dvd_one.mpr
  refine ⟨v, cancelLeft hn ?_⟩
  rw [mul_one, mul_left_comm, ← hv]
  exact hq

theorem normDvd {d : ℤ} {p z : Zsqrtd d} (h : p ∣ z) : p.norm ∣ z.norm := by
  obtain ⟨w, rfl⟩ := h
  rw [norm_mul]
  exact dvd_mul_right _ _

theorem notTwo (z : Zsqrtd 10) : z.norm.natAbs ≠ 2 := by
  have h : z.norm ≡ z.re * z.re [ZMOD 5] := by
    rw [norm_def]
    exact (Int.ModEq.refl _).sub (show 10 * z.im * z.im ≡ 0 * z.im * z.im [ZMOD 5] from
      ((show (10 : ℤ) ≡ 0 [ZMOD 5] by decide).mul (Int.ModEq.refl _)).mul (Int.ModEq.refl _)) |>.trans (by simp)
  have hv := h.trans ((Int.mod_modEq z.re 5).mul (Int.mod_modEq z.re 5)).symm
  have hr : z.re % 5 = 0 ∨ z.re % 5 = 1 ∨ z.re % 5 = 2 ∨ z.re % 5 = 3 ∨ z.re % 5 = 4 := by omega
  unfold Int.ModEq at hv
  rcases hr with hr | hr | hr | hr | hr <;> rw [hr] at hv <;> omega

theorem smallProduct (x y : Zsqrtd 10) (h : x.norm.natAbs * y.norm.natAbs = 10 ∨
    x.norm.natAbs * y.norm.natAbs = 6) : IsUnit x ∨ IsUnit y := by
  rw [← norm_eq_one_iff, ← norm_eq_one_iff]
  have hx := notTwo x
  have hy := notTwo y
  generalize x.norm.natAbs = a at *
  generalize y.norm.natAbs = b at *
  by_contra! hn
  have ha : 3 ≤ a := by
    by_cases ha : a = 0
    · simp [ha] at h
    omega
  have hb : 3 ≤ b := by
    by_cases hb : b = 0
    · simp [hb] at h
    omega
  have ha' : a ≤ 3 := by have := Nat.mul_le_mul_left a hb; omega
  have hb' : b ≤ 3 := by have := Nat.mul_le_mul_right b ha; omega
  have h1 : a = 3 := by omega
  have h2 : b = 3 := by omega
  simp [h1, h2] at h

theorem lock (p : Zsqrtd 10) (hp : Prime p) : Odd p.re ∧ ¬ (5 : ℤ) ∣ p.re := by
  have hn : p.norm ≠ 0 := by
    apply mt (norm_eq_zero _ p).mp hp.ne_zero
    intro n he
    have : -3 ≤ n ∧ n ≤ 3 := by constructor <;> nlinarith
    nlinarith
  have aux (r : ℤ) (hr : r = 2 ∨ r = 5) (hd : r ∣ p.re) : False := by
    have ht : r ∣ (10 : ℤ) := by rcases hr with rfl | rfl <;> decide
    have hu : ¬ IsUnit (r : Zsqrtd 10) := by
      rw [← norm_eq_one_iff, norm_intCast]
      rcases hr with rfl | rfl <;> decide
    have hpr := dividesInt hp hn hu (show r ∣ p.norm by
      rw [norm_def]
      exact dvd_sub (dvd_mul_of_dvd_left hd _) (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left ht _) _))
    have hs : p ∣ (sqrtd : Zsqrtd 10) := by
      have ht' := hpr.trans ((intCast_dvd_intCast _ _).mpr ht)
      rw [← dmuld] at ht'
      exact (hp.dvd_or_dvd ht').elim id id
    obtain ⟨z, hz⟩ := hs
    have he : p.norm.natAbs * z.norm.natAbs = 10 := by
      rw [← Int.natAbs_mul, ← norm_mul, ← hz]
      decide
    have hzu := (smallProduct p z (.inl he)).resolve_left hp.not_isUnit
    rw [← norm_eq_one_iff] at hzu
    rw [hzu, mul_one] at he
    have hv := Int.natAbs_dvd_natAbs.mpr (normDvd hpr)
    rw [he, norm_intCast] at hv
    rcases hr with rfl | rfl <;> revert hv <;> decide
  exact ⟨Int.odd_iff.mpr (by have hh : ¬ (2 : ℤ) ∣ p.re := aux 2 (.inl rfl); omega), aux 5 (.inr rfl)⟩

end AgfRealZsqrtTenClassTwoNegUnitDuality_aux

open AgfRealZsqrtTenClassTwoNegUnitDuality_aux Zsqrtd

theorem Conjectures.Goldbach.AgfRealZsqrtTenClassTwoNegUnitDuality : (by
  classical
  exact ((⟨3, 1⟩ : Zsqrtd 10).norm = -1 ∧ IsUnit (⟨3, 1⟩ : Zsqrtd 10)) ∧
    (∀ π : Zsqrtd 10, Prime π → Odd π.re ∧ ¬ (5 : ℤ) ∣ π.re) ∧
    (∀ z : Zsqrtd 10, Odd z.re → ¬ ∃ p q : Zsqrtd 10, Prime p ∧ Prime q ∧ p + q = z) ∧
    (Irreducible (⟨4, 1⟩ : Zsqrtd 10) ∧ ¬ Prime (⟨4, 1⟩ : Zsqrtd 10) ∧ 0 < (⟨4, 1⟩ : Zsqrtd 10).norm)) := by
  refine ⟨⟨by decide, norm_eq_one_iff.mp (by decide)⟩, lock, ?_, ?_, ?_, by decide⟩
  · rintro z hz ⟨p, q, hp, hq, rfl⟩
    have h1 := (lock p hp).1
    have h2 := (lock q hq).1
    rw [re_add] at hz
    rw [Int.odd_iff] at h1 h2 hz
    omega
  · constructor
    · rw [← norm_eq_one_iff]
      decide
    · intro a b h
      apply smallProduct
      right
      rw [← Int.natAbs_mul, ← norm_mul, ← h]
      decide
  · intro hp
    have h := (lock _ hp).1
    rw [Int.odd_iff] at h
    exact (by decide : ¬ (4 : ℤ) % 2 = 1) h
