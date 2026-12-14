import Conjectures.Goldbach.Anon16Fermat5p11.Part019
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Algebra.GroupWithZero.Associated
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! An elementary unit descent for ℤ[φ] and a Bézout-based power extractor. -/
namespace F511Golden
open QuadraticAlgebra

private abbrev G := QuadraticAlgebra ℤ 1 1
private abbrev p : G := QuadraticAlgebra.omega

private def Good (x : G) : Prop := ∃ (a : Fin 11) (z : G), x * p^a.val = z^11

private theorem pinv : p * (p-1) = 1 := by
  ext <;> simp [p]

private theorem down {x : G} (h : Good (x*p)) : Good x := by
  obtain ⟨a,z,he⟩ := h
  by_cases hlt : a.val < 10
  · refine ⟨⟨a.val+1,by omega⟩,z,?_⟩
    change x*p^(a.val+1) = z^11
    rw [pow_succ', ← mul_assoc, he]
  · have ha : a.val = 10 := by omega
    rw [ha,mul_assoc,←pow_succ'] at he
    refine ⟨0,z*(p-1),?_⟩
    change x*p^0 = (z*(p-1))^11
    rw [mul_pow, ← he, mul_assoc, ← mul_pow, pinv, one_pow, pow_zero]

private theorem up {x : G} (h : Good (x*(p-1))) : Good x := by
  obtain ⟨a,z,he⟩ := h
  by_cases ha : a.val = 0
  · rw [ha,pow_zero,mul_one] at he
    refine ⟨10,z*p,?_⟩
    change x*p^10 = (z*p)^11
    rw [mul_pow, ← he, pow_succ' p 10, ← mul_assoc, mul_assoc x (p-1) p,
        mul_comm (p-1) p, pinv, mul_one]
  · refine ⟨⟨a.val-1,by omega⟩,z,?_⟩
    change x*p^(a.val-1) = z^11
    rw [← he, show p^a.val = p*p^(a.val-1) by rw [←pow_succ', Nat.sub_add_cancel (by omega)]]
    rw [←mul_assoc, mul_assoc x (p-1) p, mul_comm (p-1) p, pinv, mul_one]

private theorem smaller {a b : ℤ} (ha : a ≠ 0) (hb : b ≠ 0)
    (h : a*a+a*b-b*b=1 ∨ a*a+a*b-b*b= -1) :
    (a+b).natAbs < a.natAbs ∨ (b-a).natAbs < b.natAbs := by
  by_contra! hn
  have hlo : -1 ≤ a*a+a*b-b*b := by omega
  have hhi : a*a+a*b-b*b ≤ 1 := by omega
  rcases lt_or_gt_of_ne ha with ha|ha <;> rcases lt_or_gt_of_ne hb with hb|hb
  · have h : a ≤ 2*b := by omega
    nlinarith [mul_nonneg_of_nonpos_of_nonpos (show a-b ≤ 0 by omega) (show a+b ≤ 0 by omega),
      mul_nonneg_of_nonpos_of_nonpos (show a+2 ≤ 0 by omega) (show b ≤ 0 by omega)]
  · have h : 2*(-a) ≤ b := by omega
    nlinarith [mul_nonneg (show 0 ≤ b+a by omega) (show 0 ≤ b-a by omega),
      mul_nonpos_of_nonpos_of_nonneg (show a ≤ 0 by omega) (show 0 ≤ b-2 by omega)]
  · have h : b ≤ -2*a := by omega
    nlinarith [mul_nonneg_of_nonpos_of_nonpos (show b+a ≤ 0 by omega) (show b-a ≤ 0 by omega),
      mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ a by omega) (show b+2 ≤ 0 by omega)]
  · have h : 2*b ≤ a := by omega
    nlinarith [mul_nonneg (show 0 ≤ a-b by omega) (show 0 ≤ a+b by omega),
      mul_nonneg (show 0 ≤ a-2 by omega) (show 0 ≤ b by omega)]

private theorem good_unit (x : G) (hx : IsUnit x) : Good x := by
  have hp : IsUnit p := isUnit_iff_exists_inv.mpr ⟨_,pinv⟩
  have hi : IsUnit (p-1) := isUnit_iff_exists_inv.mpr ⟨p, mul_comm p _ ▸ pinv⟩
  induction x using WellFounded.induction
    (measure (fun y : G => y.re.natAbs + y.im.natAbs)).wf with
  | h x ih =>
    obtain ⟨a,b⟩ := x
    have h : a*a+a*b-b*b=1 ∨ a*a+a*b-b*b= -1 := by
      simpa only [norm_def, one_mul] using
        Int.isUnit_iff.mp (isUnit_iff_norm_isUnit.mp hx)
    by_cases hb : b = 0
    · subst b
      simp only [mul_zero, add_zero, sub_zero] at h
      have ha : IsUnit a := isUnit_of_mul_isUnit_left (Int.isUnit_iff.mpr h)
      rcases Int.isUnit_iff.mp ha with e|e
      · subst a
        exact ⟨0, 1, by change (1:G)*p^0 = (1:G)^11; simp⟩
      · subst a
        exact ⟨0, -1, by change (-1:G)*p^0 = (-1:G)^11; ring⟩
    by_cases ha : a = 0
    · subst a
      simp only [zero_mul, zero_add, zero_sub] at h
      have hu : IsUnit b := isUnit_of_mul_isUnit_left
        (Int.isUnit_iff.mpr (show b*b=1 ∨ b*b= -1 by omega))
      rcases Int.isUnit_iff.mp hu with e|e
      · subst b
        exact ⟨10, p, by change p*p^10 = p^11; ring⟩
      · subst b
        exact ⟨10, -p, by change (-p)*p^10 = (-p)^11; ring⟩
    rcases smaller ha hb h with hs|hs
    · apply down
      apply ih _ _ (hx.mul hp)
      change ((⟨a,b⟩:G)*p).re.natAbs + ((⟨a,b⟩:G)*p).im.natAbs < a.natAbs+b.natAbs
      simp [p]
      omega
    · apply up
      apply ih _ _ (hx.mul hi)
      change ((⟨a,b⟩:G)*(p-1)).re.natAbs +
        ((⟨a,b⟩:G)*(p-1)).im.natAbs < a.natAbs+b.natAbs
      simp [p]
      omega

theorem eleventh_unit (x : QuadraticAlgebra ℤ 1 1) (hx : IsUnit x) :
    ∃ (a : Fin 11) (z : QuadraticAlgebra ℤ 1 1), x * QuadraticAlgebra.omega^a.val = z^11 :=
  good_unit x hx

theorem extract_bezout {R : Type*} [CommRing R] [IsDomain R] {x y b : R}
    (hc : IsCoprime x y) (he : x*y=b^11)
    (hb : ∃ d : R, d ∣ x ∧ d ∣ b ∧ ∃ m n : R, d = m*x+n*b) :
    ∃ d : R, ∃ u : R, IsUnit u ∧ d^11*u = x := by
  obtain ⟨d,hx,hb,m,n,hd⟩ := hb
  have h1 : d^11 ∣ x := by
    have hp : IsCoprime (d^11) y :=
      (hc.of_isCoprime_of_dvd_left hx).pow_left
    apply hp.dvd_of_dvd_mul_right
    rw [he]
    exact pow_dvd_pow_of_dvd hb 11
  have h2 : x ∣ d^11 := by
    have hm : x ∣ d - n*b := by rw [hd,add_sub_cancel_right]; exact dvd_mul_left _ _
    have hn : x ∣ (n*b)^11 := by rw [mul_pow, ← he]; exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
    exact (dvd_sub_left hn).mp (hm.trans (sub_dvd_pow_sub_pow d (n*b) 11))
  obtain ⟨u,hu⟩ := associated_of_dvd_dvd h1 h2
  exact ⟨d,u,u.isUnit,hu⟩

theorem twist
    (x : QuadraticAlgebra ℤ 1 1) (hc : IsCoprime x (star x))
    (b : ℤ) (hb : x.norm = b^11) :
    ∃ (a : Fin 11) (β : QuadraticAlgebra ℤ 1 1), x * QuadraticAlgebra.omega^a.val = β^11 := by
  have he : x * star x = (algebraMap ℤ (QuadraticAlgebra ℤ 1 1) b)^11 := by
    rw [← algebraMap_norm_eq_mul_star, hb, map_pow]
  obtain ⟨d,u,hu,hdu⟩ := extract_bezout hc he (bezout _ _)
  obtain ⟨a,z,hz⟩ := eleventh_unit u hu
  exact ⟨a,d*z,by rw [←hdu,mul_assoc,hz,mul_pow]⟩

end F511Golden
