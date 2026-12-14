import Conjectures.Goldbach.FixedEvenShortBilinearThreePrimeModuli.TriData

/- TriCorrRows -/
section

/-! Arithmetic of the two congruences in a row correlation. The common
factor q need not be coprime to either prime. -/
namespace Tri
open Finset
noncomputable section

namespace Corr

theorem single_root {A c n : ℕ} (hc : 0 < c) (hn : n.Coprime c) :
    ∃ a : ℕ, Nat.ModEq c (a*n) A := by
  let : NeZero c := ⟨hc.ne'⟩
  refine ⟨((A : ZMod c) * (n : ZMod c)⁻¹).val, ?_⟩
  rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_mul, ZMod.natCast_zmod_val, mul_assoc,
    mul_comm ((n : ZMod c)⁻¹), ZMod.coe_mul_inv_eq_one _ hn, mul_one]

theorem one_iff {A c n a m : ℕ} (hn : n.Coprime c) (ha : Nat.ModEq c (a*n) A) :
    Nat.ModEq c (m*n) A ↔ Nat.ModEq c m a :=
  ⟨fun h => Nat.ModEq.cancel_right_of_coprime hn.symm (h.trans ha.symm),
    fun h => (h.mul_right n).trans ha⟩

theorem two_iff {A q s t n y a m : ℕ} (hst : s.Coprime t)
    (hn : n.Coprime (q*s)) (hy : y.Coprime (q*t))
    (ha : Nat.ModEq (q*s) (a*n) A) (hb : Nat.ModEq (q*t) (a*y) A) :
    Nat.ModEq (q*s) (m*n) A ∧ Nat.ModEq (q*t) (m*y) A ↔ Nat.ModEq (q*s*t) m a := by
  rw [one_iff hn ha, one_iff hy hb, Nat.modEq_and_modEq_iff_modEq_lcm,
    Nat.lcm_mul_left, hst.lcm_eq_mul, Nat.mul_assoc]

theorem same_q {n y q f : ℕ} (he : n = y + q*f) : Nat.ModEq q n y := by
  rw [he]
  simpa only [Nat.add_zero] using
    (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right q f)).add_left y

theorem roots_exist {A q s t n y f : ℕ} (hq : 0 < q) (hs : s.Prime) (ht : t.Prime)
    (hne : s ≠ t) (he : n = y + q*f) (hn : n.Coprime (q*s)) (hy : y.Coprime (q*t)) :
    ∃ m : ℕ, Nat.ModEq (q*s) (m*n) A ∧ Nat.ModEq (q*t) (m*y) A := by
  obtain ⟨a,ha⟩ := single_root (A := A) (Nat.mul_pos hq hs.pos) hn
  obtain ⟨b,hb⟩ := single_root (A := A) (Nat.mul_pos hq ht.pos) hy
  have hab : Nat.ModEq ((q*s).gcd (q*t)) a b := by
    rw [Nat.gcd_mul_left, (Nat.coprime_primes hs ht).mpr hne |>.gcd_eq_one, Nat.mul_one]
    apply Nat.ModEq.cancel_right_of_coprime hy.symm.coprime_mul_right
    exact (((same_q he).mul_left a).symm.trans (ha.of_dvd (dvd_mul_right _ _))).trans
      (hb.of_dvd (dvd_mul_right _ _)).symm
  obtain ⟨m,hm,hm'⟩ := Nat.chineseRemainder' hab
  exact ⟨m,(one_iff hn ha).mpr hm,(one_iff hy hb).mpr hm'⟩

theorem disjoint {A q s n y f m : ℕ} (hq : 0 < q) (hs : s.Coprime A)
    (he : n = y + q*f) (hf : 0 < f) (hfs : f < s) :
    ¬(Nat.ModEq (q*s) (m*n) A ∧ Nat.ModEq (q*s) (m*y) A) := by
  rintro ⟨hm,hm'⟩
  have hmc : s.Coprime m := by
    have h' := (hm.of_dvd (dvd_mul_left _ _)).gcd_eq.trans hs.symm.gcd_eq_one
    exact (Nat.coprime_iff_gcd_eq_one.mpr h').coprime_mul_right.symm
  have hsub : Nat.ModEq (q*s) (m*y + q*(m*f)) (m*y + q*0) := by
    rw [Nat.mul_zero, Nat.add_zero, Nat.mul_left_comm q, ← Nat.mul_add, ← he]
    exact hm.trans hm'.symm
  have hc := Nat.ModEq.mul_left_cancel' hq.ne'
    ((Nat.ModEq.refl _).add_left_cancel hsub)
  rw [← Nat.mul_zero m] at hc
  exact hfs.not_ge (Nat.le_of_dvd hf
    (Nat.modEq_zero_iff_dvd.mp (Nat.ModEq.cancel_left_of_coprime hmc hc)))

def cell (R : ℝ) (c a : ℕ) : ℂ :=
  ∑ m ∈ wide R, Wc ((m:ℝ)/R) * (if Nat.ModEq c m a then 1 else 0)

def side (R : ℝ) (A c n : ℕ) : ℂ :=
  ∑ m ∈ wide R, Wc ((m:ℝ)/R) * hit A c n m

def both (R : ℝ) (A q s t n y : ℕ) : ℂ :=
  ∑ m ∈ wide R, Wc ((m:ℝ)/R) *
    (if Nat.ModEq (q*s) (m*n) A ∧ Nat.ModEq (q*t) (m*y) A then 1 else 0)

theorem both_eq (R : ℝ) {A q s t n y a : ℕ} (hst : s.Coprime t)
    (hn : n.Coprime (q*s)) (hy : y.Coprime (q*t))
    (ha : Nat.ModEq (q*s) (a*n) A) (hb : Nat.ModEq (q*t) (a*y) A) :
    both R A q s t n y = cell R (q*s*t) a := by
  unfold both cell
  exact sum_congr rfl fun m _ => by simp only [two_iff hst hn hy ha hb]

theorem both_zero (R : ℝ) {A q s n y f : ℕ} (hq : 0 < q) (hs : s.Coprime A)
    (he : n = y + q*f) (hf : 0 < f) (hfs : f < s) :
    both R A q s s n y = 0 := by
  refine sum_eq_zero fun m _ => ?_
  rw [ite_eq_right (disjoint hq hs he hf hfs), mul_zero]

theorem side_eq (R : ℝ) {A c n a : ℕ} (hn : n.Coprime c) (ha : Nat.ModEq c (a*n) A) :
    side R A c n = cell R c a := by
  unfold side cell hit
  exact sum_congr rfl fun m _ => by simp only [one_iff hn ha]

private theorem row_eq {A q s t n y f : ℕ} (he : n = y + q*f)
    (hn : n.Coprime (q*s)) (hy : y.Coprime (q*t)) (m : ℕ) (w : ℂ) :
    w * row A q s n m * star (row A q t y m) =
      w * (if Nat.ModEq (q*s) (m*n) A ∧ Nat.ModEq (q*t) (m*y) A then 1 else 0) -
      w * hit A (q*s) n m / (t:ℂ) - w * hit A (q*t) y m / (s:ℂ) +
      w * hit A q n m / ((s:ℂ)*t) := by
  have hh : Nat.ModEq q (m*y) A ↔ Nat.ModEq q (m*n) A :=
    ⟨fun h => ((same_q he).mul_left m).trans h, fun h => ((same_q he).mul_left m).symm.trans h⟩
  simp only [row, ite_eq_left hn, ite_eq_left hy, hit, hh]
  by_cases h : Nat.ModEq q (m*n) A
  · by_cases ha : Nat.ModEq (q*s) (m*n) A <;>
      by_cases hb : Nat.ModEq (q*t) (m*y) A <;>
        simp [ha,hb,h,div_eq_mul_inv] <;> ring
  · have ha : ¬ Nat.ModEq (q*s) (m*n) A := fun ha => h (ha.of_dvd (dvd_mul_right _ _))
    have hb : ¬ Nat.ModEq (q*t) (m*y) A := fun hb => h (hh.mp (hb.of_dvd (dvd_mul_right _ _)))
    simp [ha,hb,h]

theorem expand {x q s t n y f : ℕ} (R : ℝ) (he : n = y + q*f)
    (hn : n.Coprime (q*s)) (hy : y.Coprime (q*t)) :
    corr x q s t n y R = both R (2*x) q s t n y -
      side R (2*x) (q*s) n / (t:ℂ) - side R (2*x) (q*t) y / (s:ℂ) +
      side R (2*x) q n / ((s:ℂ)*t) := by
  simp only [corr, both, side, row_eq he hn hy, sum_add_distrib, sum_sub_distrib, sum_div]

end Corr

open scoped Classical in
def corrRoot (x q s t n y : ℕ) : ℕ :=
  if h : ∃ m : ℕ, Nat.ModEq (q*s) (m*n) (2*x) ∧ Nat.ModEq (q*t) (m*y) (2*x)
  then h.choose else 0

theorem corrRoot_spec {x q s t n y f : ℕ}
    (hq : 0 < q) (hs : s.Prime) (ht : t.Prime) (hne : s ≠ t)
    (he : n = y + q*f) (hn : n.Coprime (q*s)) (hy : y.Coprime (q*t)) :
    Nat.ModEq (q*s) (corrRoot x q s t n y*n) (2*x) ∧
    Nat.ModEq (q*t) (corrRoot x q s t n y*y) (2*x) := by
  have h := Corr.roots_exist (A := 2*x) hq hs ht hne he hn hy
  rw [corrRoot, dite_eq_left h]
  exact h.choose_spec

end
end Tri

end
