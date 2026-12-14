import Conjectures.Goldbach.Ogp12SmallPrimes.Endpoint

namespace Conjectures.Goldbach.Ogp12SmallPrimes_aux.Ellipse

open Finset Filter
open Conjectures.Goldbach.Ogp12DiagonalWeighted_aux (tau unit_square_fiber residual oscillation character_indicator smallCut largeCut leading constantPart divisorWeight)
open Gaussian (typeICode)
noncomputable section

variable {β : ℕ}

lemma root_iff (d ν : ℕ) : ν ∈ roots β d ↔ ν < d ∧ 1 + (β : ZMod d) * (ν : ZMod d) ^ 2 = 0 := by
  rw [roots, mem_filter, mem_range, ← Nat.dvd_iff_mod_eq_zero, ← ZMod.natCast_eq_zero_iff]
  simp [form]

lemma roots_divisor_bound (β : ℕ) {d : ℕ} (hd : 1 ≤ d) : ((roots β d).card : ℝ) ≤ 2 * tau d := by
  have hroot (v : ℕ) (hv : v ∈ roots β d) : (β : ZMod d) * (v : ZMod d) ^ 2 = -1 :=
    eq_neg_of_add_eq_zero_left (by rw [add_comm]; exact ((root_iff _ _).mp hv).2)
  have hunit (v : ℕ) (hv : v ∈ roots β d) : IsUnit ((β : ZMod d) * (v : ZMod d) ^ 2) := by
    rw [hroot v hv]; exact isUnit_one.neg
  unfold tau
  norm_cast
  refine unit_square_fiber _ id hd (fun _ _ _ _ h => h) (fun _ h => ((root_iff _ _).mp h).1) ?_ ?_
  · intro v hv
    apply (ZMod.isUnit_iff_coprime _ _).mp
    have hu := hunit v hv
    rw [sq, ← mul_assoc] at hu
    exact isUnit_of_mul_isUnit_right hu
  · intro v hv w hw
    rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_pow, Nat.cast_pow]
    exact (isUnit_of_mul_isUnit_left (hunit v hv)).mul_left_cancel ((hroot v hv).trans (hroot w hw).symm)

lemma cast_value (d : ℕ) (z : ℕ × ℤ) :
    (value β z : ZMod d) = (z.1 : ZMod d) ^ 2 + (β : ZMod d) * (z.2 : ZMod d) ^ 2 := by
  have he : ((z.2.natAbs : ℤ) : ZMod d) ^ 2 = (z.2 : ZMod d) ^ 2 := by
    rw [← Int.cast_pow, Int.natAbs_sq, Int.cast_pow]
  rw [value_eq, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow]
  simp only [Int.cast_natCast] at he
  rw [he]

lemma typeICode_value {q : ℕ} [NeZero q] (β : ℕ) (z : ℕ × ℤ) :
    form β (typeICode q z).1 (typeICode q z).2 % q = value β z % q := by
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  simp [cast_value, typeICode, form, ZMod.natCast_mod]

lemma root_equation {d ν : ℕ} {z : ℕ × ℤ} (he : residual d ν z = 0) :
    (value β z : ZMod d) = (z.1 : ZMod d) ^ 2 * (1 + (β : ZMod d) * (ν : ZMod d) ^ 2) := by
  rw [cast_value, sub_eq_zero.mp he]; ring

lemma root_dvd {d ν : ℕ} {z : ℕ × ℤ} (hν : ν ∈ roots β d) (he : residual d ν z = 0) :
    d ∣ value β z := by
  rw [← ZMod.natCast_eq_zero_iff, root_equation he, (root_iff _ _).mp hν |>.2, mul_zero]

theorem root_unique {d : ℕ} [NeZero d] {z : ℕ × ℤ} (hp : z.1.Coprime (value β z))
    (hn : d ∣ value β z) : ∃! ν : ℕ, ν ∈ roots β d ∧ residual d ν z = 0 := by
  have hu := (ZMod.isUnit_iff_coprime _ _).mpr (hp.of_dvd_right hn)
  let r := (z.1 : ZMod d)⁻¹ * z.2
  have he : residual d r.val z = 0 := by
    rw [Conjectures.Goldbach.Ogp12DiagonalWeighted_aux.residual, ZMod.natCast_zmod_val]
    unfold r; rw [← mul_assoc, ZMod.mul_inv_of_unit _ hu, one_mul, sub_self]
  have hr : r.val ∈ roots β d := by
    refine (root_iff _ _).mpr ⟨ZMod.val_lt _, (hu.pow 2).mul_left_cancel ?_⟩
    rw [← root_equation (β := β) he, mul_zero]
    exact (ZMod.natCast_eq_zero_iff _ _).mpr hn
  refine ⟨r.val, ⟨hr, he⟩, ?_⟩
  rintro ν ⟨hν, hv⟩
  have heq := hu.mul_left_cancel ((sub_eq_zero.mp hv).symm.trans (sub_eq_zero.mp he))
  exact ((ZMod.natCast_eq_natCast_iff _ _ _).mp heq).eq_of_lt_of_lt
    ((root_iff _ _).mp hν).1 (ZMod.val_lt _)

def modes (β d : ℕ) (z : ℕ × ℤ) : ℝ :=
  if h : d = 0 then 0 else
  letI : NeZero d := ⟨h⟩
  ∑ ν ∈ roots β d, oscillation (residual d ν z)

theorem divisor_modes {d : ℕ} (hd : 1 ≤ d) {z : ℕ × ℤ} (hp : z.1.Coprime (value β z)) :
    (if d ∣ value β z then (1 : ℝ) else 0) = (roots β d).card / (d : ℝ) + modes β d z := by
  have hd' : d ≠ 0 := by omega
  let _ : NeZero d := ⟨hd'⟩
  calc
    _ = ∑ ν ∈ roots β d, if residual d ν z = 0 then (1 : ℝ) else 0 := by
      by_cases hn : d ∣ value β z
      · obtain ⟨r, ⟨hr, he⟩, hu⟩ := root_unique hp hn
        rw [ite_eq_left hn, sum_eq_single_of_mem r hr, ite_eq_left he]
        exact fun ν hν hne => ite_eq_right fun h => hne (hu ν ⟨hν, h⟩)
      · rw [ite_eq_right hn]
        exact (sum_eq_zero fun ν hν => ite_eq_right fun h => hn (root_dvd hν h)).symm
    _ = _ := by
      simp_rw [character_indicator]
      rw [sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_div_assoc, mul_one, modes, dite_eq_right hd']

def mainCoeff (β U V q : ℕ) : ℝ := ∑ d ∈ labels U V q, constantPart U V d * ((roots β d).card / (d : ℝ))

def logCoeff (β U V q : ℕ) : ℝ := ∑ d ∈ labels U V q, leading V d * ((roots β d).card / (d : ℝ))

def highSum (β : ℕ) (X θ : ℝ) (q c : ℕ) :=
  ∑ d ∈ labels (smallCut X θ) (largeCut X) q, ∑ z ∈ primitive β X q c,
    divisorWeight (smallCut X θ) (largeCut X) (value β z) d * modes β d z

def axisSum (β : ℕ) (X : ℝ) (q c : ℕ) : ℝ := ∑ _z ∈ primitive β X q c, (1 : ℝ)

def axisLogSum (β : ℕ) (X : ℝ) (q c : ℕ) := ∑ z ∈ primitive β X q c, Real.log (value β z)

theorem first_modes {X θ : ℝ} (hx : 1 ≤ X) (hθ : θ < 1 / 8) (hb : 1 ≤ β)
    (hbx : (β : ℝ) ≤ X ^ (3 / 8 : ℝ)) {q c : ℕ} (hc : c.Coprime q) :
    first β X θ q c = highSum β X θ q c +
      (axisLogSum β X q c * logCoeff β (smallCut X θ) (largeCut X) q +
       axisSum β X q c * mainCoeff β (smallCut X θ) (largeCut X) q) := by
  have hu : 1 ≤ smallCut X θ := Nat.le_floor (by simpa using Real.one_le_rpow hx (sub_nonneg.mpr hθ.le))
  rw [first, highSum, axisLogSum, axisSum, sum_comm (s := labels _ _ q), sum_mul, sum_mul,
    ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun z hz => ?_
  have hp := primitive_coprime hb hbx hz
  obtain ⟨hz, _, ho⟩ := mem_filter.mp hz
  have hz := (mem_filter.mp hz).1
  have hn := (mem_Icc.mp (box_value hb hz)).1
  have hcop : (value β z).Coprime q := (show Nat.ModEq q (value β z) c from
    ((mem_box hb).mp hz).2.2).gcd_eq.trans hc
  rw [typeI_as_labels hu hn ho hcop, one_mul, logCoeff, mainCoeff, mul_sum,
    ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun d hd => ?_
  rw [divisor_modes (mem_Icc.mp (mem_filter.mp hd).1).1 hp, divisorWeight]
  ring

end
end Conjectures.Goldbach.Ogp12SmallPrimes_aux.Ellipse
