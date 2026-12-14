import Conjectures.Goldbach.LogarithmicReflectedThreeTermProgression.DirectionalCS
import Conjectures.Goldbach.LogarithmicReflectedThreeTermProgression.CRTDefs
import Conjectures.Goldbach.LogarithmicReflectedThreeTermProgression.ShortScales

/-! Both directional shifts preserve the residue of the base variable.
An enlarged interval leaves room for every additional shift of size H. -/

namespace ShortAP.Directional
open Finset

theorem short_mul_le {X q : ℕ} (hq : 20*q*W X ≤ H X) {i : ℤ} (hi : |i| ≤ 20*(q:ℤ)) :
    |(W X:ℤ)*i| ≤ H X := by
  rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg _), mul_comm]
  exact (mul_le_mul_of_nonneg_right hi (Int.natCast_nonneg _)).trans (by exact_mod_cast hq)

private theorem strip_size {X : ℕ} (hx : 1 ≤ X) (b : ℤ) (U : Finset ℤ)
    (hU : ∀ x ∈ U, 0 ≤ x ∧ x ≤ 2*(X:ℤ) ∧ x % (W X:ℤ) = b) :
    (U.card : ℝ) ≤ 10 * Z X := by
  have hw : W X ≤ X := by
    by_cases h : L X = 0
    · simpa only [W,D,h,FixedCluster.cut,Nat.cast_zero,Real.log_zero,zero_div,
        Nat.floor_zero,primorial_zero] using hx
    · exact (W_le_L (Nat.one_le_iff_ne_zero.mpr h)).trans (Nat.log_le_self 2 X)
  have hw' : 0 < (W X:ℤ) := by exact_mod_cast W_pos X
  have hs : U.card ≤ (Icc (0:ℕ) (2*X/W X)).card := by
    refine card_le_card_of_injOn (fun y => (y / (W X:ℤ)).toNat) ?_ ?_
    · intro x hx'
      refine mem_Icc.mpr ⟨Nat.zero_le _, ?_⟩
      have h := Int.ediv_le_ediv hw' (hU x hx').2.1
      rw [show 2*(X:ℤ) = ((2*X:ℕ):ℤ) by norm_cast, ← Int.natCast_ediv] at h
      change (x / (W X:ℤ)).toNat ≤ 2 * X / W X
      exact Int.toNat_le.mpr h
    · intro x hx' y hy h
      obtain ⟨h₁, -, hxb⟩ := hU x hx'
      obtain ⟨h₂, -, hyb⟩ := hU y hy
      have hd : x / (W X:ℤ) = y / (W X:ℤ) := by
        simpa only [Int.toNat_of_nonneg (Int.ediv_nonneg h₁ hw'.le),
          Int.toNat_of_nonneg (Int.ediv_nonneg h₂ hw'.le)] using congrArg (Nat.cast : ℕ → ℤ) h
      rw [← Int.emod_add_mul_ediv x (W X), ← Int.emod_add_mul_ediv y (W X),
        hxb, hyb, hd]
  rw [Nat.card_Icc, Nat.sub_zero] at hs
  have hm := Nat.mul_le_mul_right (W X) hs
  rw [Nat.add_mul, one_mul] at hm
  have hc : U.card * W X ≤ 10 * X := by
    have := Nat.div_mul_le_self (2*X) (W X)
    omega
  rw [Z, ← mul_div_assoc, le_div_iff₀ (by exact_mod_cast W_pos X)]
  exact_mod_cast hc

theorem cover_exists {X q : ℕ} {J : Finset ℤ} (hx : 1 ≤ X) (hh : 100 * H X ≤ X)
    (hq : 20*q*W X ≤ H X) (hj : Long X J)
    (hu : ∀ x ∈ J, (X:ℤ) ≤ 4*x ∧ 10*x ≤ 19*(X:ℤ)) :
    ∃ U : Finset ℤ, Long X U ∧
      (∀ x ∈ U, Within X x ∧ ∀ i : ℤ, |i| ≤ 20*(q:ℤ) → Within X (x+(W X:ℤ)*i)) ∧
      ∀ r : ℤ, |r| ≤ 2 → Cover q (W X) r J U := by
  obtain ⟨l, u, b, hJ⟩ := hj.1
  let U := (Ioc ((X:ℤ)/5 + H X) (2*(X:ℤ)-H X)).filter fun x => x % (W X:ℤ) = b
  refine ⟨U, ⟨⟨_,_,_,rfl⟩, strip_size hx b _ ?_⟩, ?_, ?_⟩
  · intro x hx
    obtain ⟨ht, hb⟩ := mem_filter.mp hx
    obtain ⟨hl, hu⟩ := mem_Ioc.mp ht
    exact ⟨by omega, by omega, hb⟩
  · intro x hx
    obtain ⟨hl, hu⟩ := mem_Ioc.mp (mem_filter.mp hx).1
    refine ⟨⟨by omega, by omega⟩, ?_⟩
    intro i hi
    have ht := short_mul_le hq hi
    rw [abs_le] at ht
    exact ⟨by omega, by omega⟩
  · intro r hr a ha x hx
    obtain ⟨ha₁, ha₂⟩ := mem_Ico.mp ha
    have hai : |r*a| ≤ 20*(q:ℤ) := by
      rw [abs_mul, abs_of_nonneg ha₁]
      exact (mul_le_mul_of_nonneg_right hr ha₁).trans (by omega)
    have ht := short_mul_le hq hai
    rw [abs_le] at ht
    obtain ⟨hl, hu⟩ := hu x hx
    refine mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega, by omega⟩, ?_⟩
    rw [Int.add_mul_emod_self_left]
    rw [hJ] at hx
    exact (mem_filter.mp hx).2

end ShortAP.Directional
