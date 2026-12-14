import Conjectures.Goldbach.AntoMatSltwoEisensteinPrimeDetUniversalConjecture.Spectrum
import Conjectures.Goldbach.AntoMatSltwoEisensteinPrimeDetUniversalConjecture.Profile

/-!
# Dilation deletes exactly the prescribed part of the order
-/
open NumberField CMGold CMGold.MajorMethod Finset
open scoped Classical
noncomputable section
namespace SLEis
variable {Q W n : ℕ} {f : Profile} {r b : Fr K}

lemma order_scale {k : ℕ} (h : k.Coprime (addOrderOf b)) :
    addOrderOf (k • b) = addOrderOf b := by
  apply Nat.dvd_antisymm
  · rw [addOrderOf_dvd_iff_nsmul_eq_zero,smul_comm,
      addOrderOf_nsmul_eq_zero,smul_zero]
  · apply h.symm.dvd_mul_right.mp
    rw [addOrderOf_dvd_iff_nsmul_eq_zero,mul_smul,addOrderOf_nsmul_eq_zero]

lemma scale_kills (hf : f.ready W) (hr : r ∈ tors K f.m) :
    f.scaleFactor • r = 0 := by
  rw [Profile.scaleFactor,sq,mul_smul,mul_smul,(mem_tors hf.1).mp hr,smul_zero,smul_zero]

lemma remote_order (hf : f.ready W) (hw : 2 ≤ W) (hn : 0 < n) (hc : f.m.Coprime n)
    (hr : r ∈ tors K f.m) (hb : b ∈ tors K n) (hb' : b ≠ 0) (hq : r+b ∈ centers K Q) :
    W < addOrderOf b ∧ addOrderOf b ≤ Q ∧
      addOrderOf (f.scaleFactor • (r+b)) = addOrderOf b := by
  have hd := (mem_tors_iff_dvd hn).mp hb
  have he := (mem_tors_iff_dvd hf.1).mp hr
  have hbm := Nat.Coprime.of_dvd (dvd_refl _) hd hc
  have hpos := Nat.pos_of_dvd_of_pos hd hn
  refine ⟨?_,?_,?_⟩
  · by_contra! h
    have hd' := (Nat.dvd_factorial hpos h).trans hf.2.1
    have hh : addOrderOf b ∣ 1 := by
      rw [← hbm.gcd_eq_one]
      exact Nat.dvd_gcd hd' dvd_rfl
    exact hb' (by simpa using addOrderOf_dvd_iff_nsmul_eq_zero.mp hh)
  · have ht := (mem_centers.mp hq).2
    rw [(AddCommute.all r b).addOrderOf_add_eq_mul_addOrderOf_of_coprime
      (Nat.Coprime.of_dvd he hd hc)] at ht
    exact (Nat.le_mul_of_pos_left _ (Nat.pos_of_dvd_of_pos he hf.1)).trans ht
  · have h₂ : 2 ∣ f.m := (Nat.dvd_factorial (by decide) hw).trans hf.2.1
    have ht : Nat.Coprime 2 (addOrderOf b) := Nat.Coprime.of_dvd h₂ hd hc
    rw [smul_add,scale_kills hf hr,zero_add]
    apply order_scale
    rw [Profile.scaleFactor,show (4:ℕ) = 2^2 by decide]
    exact (ht.pow_left _).mul_left (hbm.pow_left _)

end SLEis
end
