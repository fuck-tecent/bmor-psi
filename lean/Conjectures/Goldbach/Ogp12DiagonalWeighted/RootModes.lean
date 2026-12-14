import Conjectures.Goldbach.Ogp12DiagonalWeighted.Vaughan

namespace Conjectures.Goldbach.Ogp12DiagonalWeighted_aux

open Finset
noncomputable section

def rootSet (a b d : ℕ) : Finset ℕ := (range d).filter fun v => form a b 1 v % d = 0

def residual (d ν : ℕ) (z : ℕ × ℤ) : ZMod d := (z.2 : ZMod d) - (z.1 : ZMod d) * ν

lemma root_iff (a b d ν : ℕ) :
    ν ∈ rootSet a b d ↔ ν < d ∧ (a : ZMod d) + (b : ZMod d) * (ν : ZMod d) ^ 2 = 0 := by
  rw [rootSet, mem_filter, mem_range, ← Nat.dvd_iff_mod_eq_zero, ← ZMod.natCast_eq_zero_iff]
  simp [form]

lemma cast_normSq (a b d : ℕ) (z : ℕ × ℤ) :
    (normSq a b z : ZMod d) = (a : ZMod d) * (z.1 : ZMod d) ^ 2 + (b : ZMod d) * (z.2 : ZMod d) ^ 2 := by
  have he : ((z.2.natAbs : ℤ) : ZMod d) ^ 2 = (z.2 : ZMod d) ^ 2 := by
    rw [← Int.cast_pow, Int.natAbs_sq, Int.cast_pow]
  rw [normSq_eq, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow]
  simp only [Int.cast_natCast] at he
  rw [he]

lemma root_equation {a b d ν : ℕ} {z : ℕ × ℤ} (he : residual d ν z = 0) :
    (normSq a b z : ZMod d) =
      (z.1 : ZMod d) ^ 2 * ((a : ZMod d) + (b : ZMod d) * (ν : ZMod d) ^ 2) := by
  rw [cast_normSq, sub_eq_zero.mp he]
  ring

lemma root_dvd {a b d ν : ℕ} {z : ℕ × ℤ}
    (hν : ν ∈ rootSet a b d) (he : residual d ν z = 0) :
    d ∣ normSq a b z := by
  rw [← ZMod.natCast_eq_zero_iff, root_equation he, ((root_iff a b d ν).mp hν).2, mul_zero]

lemma axis_unit {a b d : ℕ} (hdb : d.Coprime b) {z : ℕ × ℤ}
    (hp : z.1.Coprime z.2.natAbs) (hn : d ∣ normSq a b z) :
    IsUnit (z.1 : ZMod d) := by
  apply (ZMod.isUnit_iff_coprime _ _).mpr
  rw [Nat.coprime_iff_gcd_eq_one]
  set g := z.1.gcd d
  have hgu : g ∣ z.1 := Nat.gcd_dvd_left z.1 d
  have hgd : g ∣ d := Nat.gcd_dvd_right z.1 d
  have hgn : g ∣ normSq a b z := hgd.trans hn
  have hga : g ∣ a * z.1 ^ 2 := dvd_mul_of_dvd_right (dvd_pow hgu (by decide : 2 ≠ 0)) a
  have hgbv : g ∣ b * z.2.natAbs ^ 2 := by
    rw [normSq_eq] at hgn
    exact (Nat.dvd_add_right hga).mp hgn
  have hgcop_b : g.Coprime b := hdb.coprime_dvd_left hgd
  have hgcop_v : g.Coprime (z.2.natAbs ^ 2) := (hp.coprime_dvd_left hgu).pow_right 2
  have hgcop : g.Coprime (b * z.2.natAbs ^ 2) := hgcop_b.mul_right hgcop_v
  have hg1 : g ∣ 1 := by
    have := Nat.dvd_gcd (dvd_refl g) hgbv
    rwa [hgcop.gcd_eq_one] at this
  exact Nat.eq_one_of_dvd_one hg1

theorem root_unique {a b d : ℕ} [NeZero d] (hdb : d.Coprime b) {z : ℕ × ℤ}
    (hp : z.1.Coprime z.2.natAbs) (hn : d ∣ normSq a b z) :
    ∃! ν : ℕ, ν ∈ rootSet a b d ∧ residual d ν z = 0 := by
  have hu := axis_unit hdb hp hn
  let r := (z.1 : ZMod d)⁻¹ * z.2
  have he : residual d r.val z = 0 := by
    rw [residual, ZMod.natCast_zmod_val]
    unfold r
    rw [← mul_assoc, ZMod.mul_inv_of_unit _ hu, one_mul, sub_self]
  have hr : r.val ∈ rootSet a b d := by
    refine (root_iff a b d r.val).mpr ⟨ZMod.val_lt _, (hu.pow 2).mul_left_cancel ?_⟩
    rw [← root_equation he, mul_zero]
    exact (ZMod.natCast_eq_zero_iff _ _).mpr hn
  refine ⟨r.val, ⟨hr, he⟩, ?_⟩
  rintro ν ⟨hν, hv⟩
  have heq := hu.mul_left_cancel ((sub_eq_zero.mp hv).symm.trans (sub_eq_zero.mp he))
  exact ((ZMod.natCast_eq_natCast_iff _ _ _).mp heq).eq_of_lt_of_lt
    ((root_iff a b d ν).mp hν).1 (ZMod.val_lt _)

def oscillation {d : ℕ} [NeZero d] (x : ZMod d) : ℝ :=
  (∑ k ∈ (univ : Finset (ZMod d)).erase 0, (ZMod.stdAddChar (k * x)).re) / (d : ℝ)

lemma character_indicator {d : ℕ} [NeZero d] (x : ZMod d) :
    (if x = 0 then (1 : ℝ) else 0) = 1 / d + oscillation x := by
  have hd : 0 < (d : ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
  have hs := congrArg Complex.re (AddChar.sum_mulShift x (ZMod.isPrimitive_stdAddChar d))
  rw [Complex.re_sum, ← Finset.add_sum_erase _ _ (mem_univ (0 : ZMod d)), zero_mul,
    AddChar.map_zero_eq_one, Complex.one_re, ZMod.card] at hs
  rw [oscillation, ← add_div, hs]
  by_cases h : x = 0 <;> simp [h, hd.ne']

def modes (a b d : ℕ) (z : ℕ × ℤ) : ℝ :=
  if h : d = 0 then 0 else
  letI : NeZero d := ⟨h⟩
  ∑ ν ∈ rootSet a b d, oscillation (residual d ν z)

theorem divisor_modes {a b d : ℕ} (hd : 1 ≤ d) (hdb : d.Coprime b) {z : ℕ × ℤ}
    (hp : z.1.Coprime z.2.natAbs) :
    (if d ∣ normSq a b z then (1 : ℝ) else 0) = roots a b d / (d : ℝ) + modes a b d z := by
  have hd' : d ≠ 0 := by omega
  let _ : NeZero d := ⟨hd'⟩
  calc
    _ = ∑ ν ∈ rootSet a b d, if residual d ν z = 0 then (1 : ℝ) else 0 := by
      by_cases hn : d ∣ normSq a b z
      · obtain ⟨r, ⟨hr, he⟩, hu⟩ := root_unique hdb hp hn
        rw [ite_eq_left hn, sum_eq_single_of_mem r hr, ite_eq_left he]
        exact fun ν hν hne => ite_eq_right fun h => hne (hu ν ⟨hν, h⟩)
      · rw [ite_eq_right hn]
        exact (sum_eq_zero fun ν hν => ite_eq_right fun h => hn (root_dvd hν h)).symm
    _ = _ := by
      simp_rw [character_indicator]
      rw [sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_div_assoc, mul_one, modes, dite_eq_right hd']
      rfl

end
end Conjectures.Goldbach.Ogp12DiagonalWeighted_aux
