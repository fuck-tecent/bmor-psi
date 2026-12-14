import Conjectures.Goldbach.Ogp12ErdosDistinct.Vaughan

namespace Conjectures.Goldbach.Ogp12ErdosDistinct_fi

open Finset
noncomputable section

def rootSet (d : ℕ) := (range d).filter fun v => form 1 v % d = 0

def residual (d ν : ℕ) (z : ℕ × ℤ) := (z.2 : ZMod d) - (z.1 : ZMod d) * ν

lemma root_iff (d ν : ℕ) : ν ∈ rootSet d ↔ ν < d ∧ 1 + (ν : ZMod d) ^ 2 = 0 := by
  rw [rootSet, mem_filter, mem_range, ← Nat.dvd_iff_mod_eq_zero, ← ZMod.natCast_eq_zero_iff]
  simp [form]

lemma cast_normSq (d : ℕ) (z : ℕ × ℤ) :
    (normSq z : ZMod d) = (z.1 : ZMod d) ^ 2 + (z.2 : ZMod d) ^ 2 := by
  have he : ((z.2.natAbs : ℤ) : ZMod d) ^ 2 = (z.2 : ZMod d) ^ 2 := by
    rw [← Int.cast_pow, Int.natAbs_sq, Int.cast_pow]
  rw [normSq_eq, Nat.cast_add, Nat.cast_pow, Nat.cast_pow]
  simp only [Int.cast_natCast] at he
  rw [he]

lemma root_equation {d ν : ℕ} {z : ℕ × ℤ} (he : residual d ν z = 0) :
    (normSq z : ZMod d) = (z.1 : ZMod d) ^ 2 * (1 + (ν : ZMod d) ^ 2) := by
  rw [cast_normSq, sub_eq_zero.mp he]; ring

lemma root_dvd {d ν : ℕ} {z : ℕ × ℤ} (hν : ν ∈ rootSet d) (he : residual d ν z = 0) :
    d ∣ normSq z := by
  rw [← ZMod.natCast_eq_zero_iff, root_equation he, (root_iff _ _).mp hν |>.2, mul_zero]

lemma axis_unit {d : ℕ} {z : ℕ × ℤ} (hp : z.1.Coprime z.2.natAbs) (hn : d ∣ normSq z) :
    IsUnit (z.1 : ZMod d) := by
  apply (ZMod.isUnit_iff_coprime _ _).mpr
  apply Nat.Coprime.of_dvd_right hn
  rw [normSq_eq, add_comm]
  exact ((Nat.coprime_add_self_right.mpr ((hp.pow_right 2).pow_left 2)).of_dvd_left
    (dvd_pow_self z.1 (by decide : 2 ≠ 0)))

theorem root_unique {d : ℕ} [NeZero d] {z : ℕ × ℤ} (hp : z.1.Coprime z.2.natAbs)
    (hn : d ∣ normSq z) : ∃! ν : ℕ, ν ∈ rootSet d ∧ residual d ν z = 0 := by
  have hu := axis_unit hp hn
  let r := (z.1 : ZMod d)⁻¹ * z.2
  have he : residual d r.val z = 0 := by
    rw [residual, ZMod.natCast_zmod_val]
    unfold r; rw [← mul_assoc, ZMod.mul_inv_of_unit _ hu, one_mul, sub_self]
  have hr : r.val ∈ rootSet d := by
    refine (root_iff _ _).mpr ⟨ZMod.val_lt _, (hu.pow 2).mul_left_cancel ?_⟩
    rw [← root_equation he, mul_zero]
    exact (ZMod.natCast_eq_zero_iff _ _).mpr hn
  refine ⟨r.val, ⟨hr, he⟩, ?_⟩
  rintro ν ⟨hν, hv⟩
  have heq := hu.mul_left_cancel ((sub_eq_zero.mp hv).symm.trans (sub_eq_zero.mp he))
  exact ((ZMod.natCast_eq_natCast_iff _ _ _).mp heq).eq_of_lt_of_lt
    ((root_iff _ _).mp hν).1 (ZMod.val_lt _)

def oscillation {d : ℕ} [NeZero d] (a : ZMod d) : ℝ :=
  (∑ k ∈ (univ : Finset (ZMod d)).erase 0, (ZMod.stdAddChar (k * a)).re) / (d : ℝ)

lemma character_indicator {d : ℕ} [NeZero d] (a : ZMod d) :
    (if a = 0 then (1 : ℝ) else 0) = 1 / d + oscillation a := by
  have hd : 0 < (d : ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
  have hs := congrArg Complex.re (AddChar.sum_mulShift a (ZMod.isPrimitive_stdAddChar d))
  rw [Complex.re_sum, ← Finset.add_sum_erase _ _ (mem_univ (0 : ZMod d)), zero_mul,
    AddChar.map_zero_eq_one, Complex.one_re, ZMod.card] at hs
  rw [oscillation, ← add_div, hs]
  by_cases h : a = 0 <;> simp [h, hd.ne']

def modes (d : ℕ) (z : ℕ × ℤ) : ℝ :=
  if h : d = 0 then 0 else
  letI : NeZero d := ⟨h⟩
  ∑ ν ∈ rootSet d, oscillation (residual d ν z)

theorem divisor_modes {d : ℕ} (hd : 1 ≤ d) {z : ℕ × ℤ} (hp : z.1.Coprime z.2.natAbs) :
    (if d ∣ normSq z then (1 : ℝ) else 0) = roots d / (d : ℝ) + modes d z := by
  have hd' : d ≠ 0 := by omega
  let _ : NeZero d := ⟨hd'⟩
  calc
    _ = ∑ ν ∈ rootSet d, if residual d ν z = 0 then (1 : ℝ) else 0 := by
      by_cases hn : d ∣ normSq z
      · obtain ⟨r, ⟨hr, he⟩, hu⟩ := root_unique hp hn
        rw [ite_eq_left hn, sum_eq_single_of_mem r hr, ite_eq_left he]
        exact fun ν hν hne => ite_eq_right fun h => hne (hu ν ⟨hν, h⟩)
      · rw [ite_eq_right hn]
        exact (sum_eq_zero fun ν hν => ite_eq_right fun h => hn (root_dvd hν h)).symm
    _ = _ := by
      simp_rw [character_indicator]
      rw [sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_div_assoc, mul_one, modes, dite_eq_right hd']
      rfl

end
end Conjectures.Goldbach.Ogp12ErdosDistinct_fi
