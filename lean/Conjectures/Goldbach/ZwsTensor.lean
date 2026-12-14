import Mathlib

/- Adapted from Zhe Wei (nabla), SpectralChen/FixedReflection.lean and
   SpectralChen/LargeSieveCharacters.lean, revision 8e970333. -/
open Finset DirichletCharacter
open scoped Classical

private theorem char_delta {r : ℕ} [NeZero r] {a : ZMod r} (ha : IsUnit a) (b : ZMod r) :
    (∑ χ : DirichletCharacter ℂ r, (starRingEnd ℂ) (χ a) * χ b) =
      if a = b then (r.totient : ℂ) else 0 := by
  have hinv : Ring.inverse a = a⁻¹ := by
    obtain ⟨u, rfl⟩ := ha
    rw [Ring.inverse_unit, ZMod.inv_coe_unit]
  simp_rw [starRingEnd_apply, MulChar.star_apply', MulChar.inv_apply, hinv]
  exact sum_char_inv_mul_char_eq ℂ ha b

namespace DeltaTransform
open scoped ComplexConjugate
noncomputable section
def center (N : ℕ) : Finset ℕ :=
  (Finset.range N).filter (fun m => N ≤ 4 * m ∧ 4 * m ≤ 3 * N ∧ m.Coprime N)

theorem mem_center {N m : ℕ} : m ∈ center N ↔
    m < N ∧ N ≤ 4 * m ∧ 4 * m ≤ 3 * N ∧ m.Coprime N := by
  simp [center]

theorem reflect_center {N m : ℕ} (hm : m ∈ center N) : N - m ∈ center N := by
  obtain ⟨hl, h₁, h₂, hc⟩ := mem_center.mp hm
  exact mem_center.mpr ⟨by omega, by omega, by omega,
    (Nat.coprime_self_sub_left hl.le).mpr hc⟩

variable {N : ℕ} [NeZero N]

def unitTransform (s : Finset ℕ) (J : ℕ → ℝ) (χ : DirichletCharacter ℂ N) :=
  ∑ m ∈ s, (J m : ℂ) * conj (χ m)

def signedTensor (J D : ℕ → ℝ) (χ : DirichletCharacter ℂ N) :=
  χ (-1) * unitTransform (center N) J χ * conj (unitTransform (center N) D χ)

theorem signed_delta {m y : ℕ} (hm : m ∈ center N) (hy : y ∈ center N) :
    (∑ χ : DirichletCharacter ℂ N, χ (-1) * conj (χ m) * χ y) =
    if N-m = y then (N.totient : ℂ) else 0 := by
  have hu := (ZMod.isUnit_iff_coprime _ _).mpr (mem_center.mp hm).2.2.2
  have h₁ := (mem_center.mp hm).1
  have h₂ := (mem_center.mp hy).1
  have h₃ := (mem_center.mp (reflect_center hm)).1
  have he : ((m:ZMod N) = (-1)*(y:ZMod N)) ↔ N-m = y := by
    rw [neg_one_mul, ← neg_eq_iff_eq_neg]
    have hs : ((N-m : ℕ):ZMod N) = -(m:ZMod N) := by
      rw [Nat.cast_sub h₁.le, ZMod.natCast_self, zero_sub]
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

theorem signed_tensor_sum (J D : ℕ → ℝ) :
    (∑ χ : DirichletCharacter ℂ N, signedTensor J D χ) =
      (N.totient : ℂ) * ((∑ m ∈ center N, J m * D (N-m) : ℝ) : ℂ) := by
  have he (χ : DirichletCharacter ℂ N) :
      signedTensor J D χ = ∑ m ∈ center N, ∑ y ∈ center N,
      (χ (-1) * conj (χ m) * χ y) * ((J m : ℂ) * D y) := by
    rw [signedTensor, unitTransform, unitTransform, map_sum, mul_sum _ _ (χ (-1)), sum_mul]
    refine sum_congr rfl fun m _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun y _ => ?_
    rw [map_mul, starRingEnd_self_apply, Complex.conj_ofReal]
    ring
  simp_rw [he]
  rw [sum_comm, Complex.ofReal_sum, mul_sum]
  refine sum_congr rfl fun m hm => ?_
  rw [sum_comm]
  have aux : (∑ y ∈ center N, ∑ χ : DirichletCharacter ℂ N,
      (χ (-1) * conj (χ m) * χ y) * ((J m : ℂ) * D y)) =
      ∑ y ∈ center N, if N-m = y then (N.totient:ℂ) * ((J m : ℂ) * D y) else 0 := by
    refine sum_congr rfl fun y hy => ?_
    rw [← sum_mul, signed_delta hm hy, ite_mul, zero_mul]
  rw [aux]
  simp [reflect_center hm]

end
end DeltaTransform

theorem Conjectures.Goldbach.ZwsTensor : (by
  classical
  exact
    let I := fun N : ℕ => (Finset.range N).filter (fun m : ℕ => N ≤ 4*m ∧ 4*m ≤ 3*N ∧ m.Coprime N)
    ∀ (N : ℕ) [NeZero N], ∀ J D : ℕ → ℝ,
    let W := fun (J : ℕ → ℝ) (χ : DirichletCharacter ℂ N) =>
      ∑ m ∈ I N, (J m : ℂ) * star (χ m)
    (∑ χ : DirichletCharacter ℂ N, χ (-1)*W J χ*star (W D χ)) =
     (N.totient : ℂ)*((∑ m ∈ I N, J m * D (N-m) : ℝ) : ℂ)) := by
  intro I N _ J D W
  exact DeltaTransform.signed_tensor_sum J D
