import Conjectures.Goldbach.AssingBlomerLi2021UniformTitchmarshDivisorAsymptotic.APCrossEntryDefs

/-! The positive-modulus character convention and support reduction. The unit
parametrisation and the Bézout calculation adapt GeomGrid and GeomCrossRam of
Goldbach-Proofs contributors, task 2711 (Apache-2.0). -/
noncomputable section
open Dwork.Tau.Mean.Geom Finset
open scoped Classical

namespace TDAP.Geo

private theorem inverse_repr {R t : ℕ} [NeZero t] (hR : R.Coprime t) (u : (ZMod t)ˣ) :
    (((u : ZMod t).val * R).gcdA t : ZMod t) = (R : ZMod t)⁻¹ * ↑u⁻¹ := by
  have he := Nat.gcd_eq_gcd_ab ((u : ZMod t).val * R) t
  rw [((ZMod.val_coe_unit_coprime u).mul_left hR).gcd_eq_one] at he
  have h := congrArg (fun z : ℤ => (z : ZMod t)) he
  simp only [Nat.cast_one, Int.cast_one, Int.cast_add, Int.cast_mul, Int.cast_natCast,
    Nat.cast_mul, ZMod.natCast_self, zero_mul, add_zero, ZMod.natCast_zmod_val] at h
  refine (u.isUnit.mul ((ZMod.isUnit_iff_coprime R t).mpr hR)).mul_left_cancel
    (h.symm.trans ?_)
  rw [← mul_assoc, mul_assoc (u:ZMod t), ZMod.coe_mul_inv_eq_one R hR, mul_one, Units.mul_inv]

theorem K_nat {R t : ℕ} [NeZero t] (ht : 0 < t) (hR : R.Coprime t) (l n : ℤ) :
    K R l n t = ∑ u : (ZMod t)ˣ,
      ZMod.stdAddChar ((l:ZMod t) * (u:ZMod t) + (n:ZMod t) * (R:ZMod t)⁻¹ * (↑u⁻¹:ZMod t)) := by
  rw [K, Int.natAbs_natCast, Int.cast_natCast]
  symm
  refine sum_bij (fun u _ => (u : ZMod t).val) (fun u _ =>
    mem_filter.mpr ⟨mem_range.mpr (@ZMod.val_lt t ⟨ht.ne'⟩ _), ZMod.val_coe_unit_coprime u⟩)
      ?_ ?_ ?_
  · exact fun _ _ _ _ he => Units.ext (ZMod.val_injective t he)
  · intro d hd
    obtain ⟨hd,hc⟩ := mem_filter.mp hd
    refine ⟨ZMod.unitOfCoprime d hc, mem_univ _, ?_⟩
    rw [ZMod.coe_unitOfCoprime, ZMod.val_natCast_of_lt (mem_range.mp hd)]
  · intro u _
    have he : (l:ZMod t) * (u:ZMod t) + (n:ZMod t) * (R:ZMod t)⁻¹ * (↑u⁻¹:ZMod t) =
        ((l * (u:ZMod t).val + n * ((u:ZMod t).val*R).gcdA t : ℤ) : ZMod t) := by
      rw [Int.cast_add, Int.cast_mul, Int.cast_mul, Int.cast_natCast,
        ZMod.natCast_zmod_val, inverse_repr hR u, mul_assoc (n:ZMod t)]
    rw [he, ZMod.stdAddChar_coe, expo]
    push_cast
    rw [mul_div_assoc]

theorem crossSet_nat {C : ℝ} (hC : 0 < C) (R s H : ℕ) (A : ZMod H → Prop)
    (f : ℤ → ℂ) (hf : ∀ t : ℤ, (t:ℝ) / C ∉ Set.Icc (1/2:ℝ) 3 → f t = 0) :
    ∑ c ∈ crossSet R s H A C, f c =
      ∑ t ∈ (Icc 1 ⌊3*C⌋₊).filter (fun t : ℕ => s ∣ t ∧ R.Coprime t ∧ A (t:ZMod H)), f t := by
  let S := (Icc 1 ⌊3*C⌋₊).filter (fun t : ℕ => s ∣ t ∧ R.Coprime t ∧ A (t:ZMod H))
  change _ = ∑ t ∈ S, f (t:ℤ)
  symm
  rw [← sum_image (f := f) (g := fun t : ℕ => (t:ℤ)) Int.ofNat_injective.injOn]
  refine sum_subset ?_ ?_
  · intro t ht
    obtain ⟨n, hn, rfl⟩ := mem_image.mp ht
    obtain ⟨hn, hd, hr, ha⟩ := mem_filter.mp hn
    obtain ⟨hn,hc⟩ := mem_Icc.mp hn
    have hi : ⌊3*C⌋₊ ≤ ⌊200000*C⌋₊ := Nat.floor_mono (by linarith)
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr (by omega), by omega, ?_⟩,?_,?_⟩
    · simpa only [Int.natAbs_natCast] using hr
    · exact_mod_cast hd
    · simpa only [Int.cast_natCast] using ha
  · intro c hc hn
    apply hf
    rintro ⟨hlo,hhi⟩
    have hp : (0:ℝ) < c := by linarith [(le_div_iff₀ hC).mp hlo]
    have hp' : (0:ℤ) < c := by exact_mod_cast hp
    have he : (c.toNat : ℤ) = c := Int.toNat_of_nonneg hp'.le
    apply hn
    refine mem_image.mpr ⟨c.toNat,?_,he⟩
    obtain ⟨hm, hd, ha⟩ := mem_filter.mp hc
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, Nat.le_floor ?_⟩,?_,?_,?_⟩
    · rw [← Int.cast_natCast (R:=ℝ), he]
      exact (div_le_iff₀ hC).mp hhi
    · exact_mod_cast (show (s:ℤ) ∣ (c.toNat:ℤ) by rwa [he])
    · have hr := (mem_filter.mp hm).2.2
      rwa [show c.toNat = c.natAbs by omega]
    · rwa [← Int.cast_natCast (R:=ZMod H), he]

end TDAP.Geo
