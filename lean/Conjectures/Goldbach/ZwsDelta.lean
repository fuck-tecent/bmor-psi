import Mathlib

/- Adapted from Zhe Wei (nabla), SpectralChen/FixedReflection.lean and
   SpectralChen/LargeSieveCharacters.lean, revision 8e970333. -/
open Finset DirichletCharacter
open scoped Classical

private theorem char_delta {r : ℕ} [NeZero r] {a : ZMod r} (ha : IsUnit a) (b : ZMod r) :
    (∑ χ : DirichletCharacter ℂ r, star (χ a) * χ b) =
      if a = b then (r.totient : ℂ) else 0 := by
  have hinv : Ring.inverse a = a⁻¹ := by
    obtain ⟨u, rfl⟩ := ha
    rw [Ring.inverse_unit, ZMod.inv_coe_unit]
  simp_rw [MulChar.star_apply', MulChar.inv_apply, hinv]
  exact sum_char_inv_mul_char_eq ℂ ha b

theorem Conjectures.Goldbach.ZwsDelta : (by
  classical
  exact
    let I := fun N : ℕ => (Finset.range N).filter (fun m : ℕ => N ≤ 4*m ∧ 4*m ≤ 3*N ∧ m.Coprime N)
    ∀ (N : ℕ) [NeZero N], ∀ m ∈ I N, ∀ y ∈ I N,
    (∑ χ : DirichletCharacter ℂ N, χ (-1) * star (χ m) * χ y) =
      if N-m = y then (N.totient : ℂ) else 0) := by
  intro I N _ m hm y hy
  dsimp [I] at hm hy
  obtain ⟨h₁,hm',_,hc⟩ := mem_filter.mp hm
  have hu := (ZMod.isUnit_iff_coprime _ _).mpr hc
  have h₂ := mem_range.mp (mem_filter.mp hy).1
  have h₁' := mem_range.mp h₁
  have h₃ : N-m < N := by omega
  have he : ((m:ZMod N) = (-1)*(y:ZMod N)) ↔ N-m = y := by
    rw [neg_one_mul, ← neg_eq_iff_eq_neg]
    have hs : ((N-m : ℕ):ZMod N) = -(m:ZMod N) := by
      rw [Nat.cast_sub h₁'.le, ZMod.natCast_self, zero_sub]
    rw [← hs]
    constructor
    · intro h
      have hh := congrArg ZMod.val h
      rwa [ZMod.val_natCast_of_lt h₃, ZMod.val_natCast_of_lt h₂] at hh
    · exact fun h => congrArg Nat.cast h
  simp only [← he]
  rw [← char_delta hu]
  refine sum_congr rfl fun χ _ => ?_
  rw [map_mul]
  ring
