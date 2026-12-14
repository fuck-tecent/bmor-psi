import Mathlib.NumberTheory.DirichletCharacter.GaussSum
import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Conjectures.Goldbach.ZwsSpectral.ReflectedSumsGroup

-- Adapted and regrouped from Zhe Wei (nabla), Higgsinos/goldbach, commit
-- 8e970333c7954715e4d7825edcc587d08663c950, chen-spectral/lean/SpectralChen.
-- Apache License 2.0. This port uses local options and explicit proof steps.

-- LargeSieveCharacters.lean
section
noncomputable section
namespace SpectralChen.LargeSieve
open scoped ComplexConjugate
open DirichletCharacter
variable {r : ℕ} [NeZero r]

open scoped Classical

def residues (r : ℕ) [NeZero r] : Finset (ZMod r) := Finset.univ.filter IsUnit
def primitiveChars (r : ℕ) : Finset (DirichletCharacter ℂ r) :=
  Finset.univ.filter IsPrimitive

theorem additive_delta (a : ZMod r) :
    (∑ x : ZMod r, ZMod.stdAddChar (x*a) * conj (ZMod.stdAddChar x)) =
      if a = 1 then (r:ℂ) else 0 := by
  have he (x : ZMod r) : ZMod.stdAddChar (x*a) * conj (ZMod.stdAddChar x) =
      ZMod.stdAddChar (x*(a-1)) := by
    rw [← AddChar.map_neg_eq_conj, ← AddChar.map_add_eq_mul, mul_sub, mul_one, sub_eq_add_neg]
  simp_rw [he]
  rw [AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar r)]
  simp [sub_eq_zero, ZMod.card]

omit [NeZero r] in
theorem conj_char (χ : DirichletCharacter ℂ r) (a : ZMod r) :
    conj (χ a) = χ⁻¹ a := MulChar.star_apply' χ a

theorem gauss_norm_sq {χ : DirichletCharacter ℂ r} (hχ : χ.IsPrimitive) :
    ‖gaussSum χ ZMod.stdAddChar‖ ^ 2 = r := by
  let e : AddChar (ZMod r) ℂ := ZMod.stdAddChar
  have aux : (∑ x : ZMod r, gaussSum χ (e.mulShift x) * conj (e x)) = (r:ℂ) := by
    simp only [gaussSum, AddChar.mulShift_apply, Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum]
    simp [e, additive_delta]
  have he (x : ZMod r) : gaussSum χ (e.mulShift x) * conj (e x) =
      gaussSum χ e * conj (χ x * e x) := by
    rw [gaussSum_mulShift_of_isPrimitive e hχ, map_mul, conj_char]
    ring
  simp_rw [he, ← Finset.mul_sum, ← map_sum] at aux
  change gaussSum χ e * conj (gaussSum χ e) = _ at aux
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq] at aux
  exact_mod_cast aux

def charCoeff (f : ZMod r → ℂ) (χ : DirichletCharacter ℂ r) :=
  ∑ a ∈ residues r, conj (χ a) * f a

theorem char_delta {a : ZMod r} (ha : IsUnit a) (b : ZMod r) :
    (∑ χ : DirichletCharacter ℂ r, conj (χ a) * χ b) =
      if a = b then (r.totient : ℂ) else 0 := by
  have hinv : Ring.inverse a = a⁻¹ := by
    obtain ⟨u, rfl⟩ := ha
    rw [Ring.inverse_unit, ZMod.inv_coe_unit]
  simp_rw [conj_char, MulChar.inv_apply, hinv]
  exact sum_char_inv_mul_char_eq ℂ ha b

theorem char_parseval (f : ZMod r → ℂ) :
    (∑ χ : DirichletCharacter ℂ r, ‖charCoeff f χ‖ ^ 2) =
      (r.totient : ℝ) * ∑ a ∈ residues r, ‖f a‖ ^ 2 := by
  have hex (χ : DirichletCharacter ℂ r) :
      ((‖charCoeff f χ‖ ^ 2 : ℝ) : ℂ) =
      ∑ a ∈ residues r, ∑ b ∈ residues r, (conj (χ a) * χ b) * (f a * conj (f b)) := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, charCoeff, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [map_mul, starRingEnd_self_apply]
    ring
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_sum,
    Finset.mul_sum]
  simp_rw [hex]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [Finset.sum_comm]
  have hu := (Finset.mem_filter.mp ha).2
  simp_rw [← Finset.sum_mul, char_delta hu]
  simp [ite_mul, ha, Complex.mul_conj, Complex.normSq_eq_norm_sq]

def additiveImage (r : ℕ) [NeZero r] (s : Finset ℕ) (b : ℕ → ℂ) (a : ZMod r) :=
  ∑ n ∈ s, b n * ZMod.stdAddChar ((n : ZMod r) * a)

def twisted (s : Finset ℕ) (b : ℕ → ℂ) (χ : DirichletCharacter ℂ r) :=
  ∑ n ∈ s, b n * χ n

theorem primitive_transform {χ : DirichletCharacter ℂ r} (hχ : χ.IsPrimitive)
    (s : Finset ℕ) (b : ℕ → ℂ) :
    charCoeff (additiveImage r s b) χ = twisted s b χ * gaussSum χ⁻¹ ZMod.stdAddChar := by
  unfold charCoeff residues
  rw [Finset.sum_filter_of_ne (by
    intro a _ h
    by_contra ha
    exact h (by simp [MulChar.map_nonunit χ ha]))]
  simp only [additiveImage, Finset.mul_sum]
  rw [Finset.sum_comm, twisted, Finset.sum_mul]
  refine Finset.sum_congr rfl fun n _ => ?_
  have he := gaussSum_mulShift_of_isPrimitive ZMod.stdAddChar hχ.inv (n : ZMod r)
  rw [inv_inv] at he
  rw [mul_assoc, ← he, gaussSum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [conj_char, AddChar.mulShift_apply, mul_left_comm]

theorem primitive_bound (s : Finset ℕ) (b : ℕ → ℂ) :
    (r:ℝ) / r.totient * (∑ χ ∈ primitiveChars r, ‖twisted s b χ‖^2) ≤
      ∑ a ∈ residues r, ‖additiveImage r s b a‖ ^ 2 := by
  have ht : 0 < (r.totient:ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr (NeZero.pos r)
  rw [div_mul_eq_mul_div, div_le_iff₀ ht, mul_comm _ (r.totient:ℝ), ← char_parseval,
    Finset.mul_sum]
  apply le_trans _ (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.subset_univ (primitiveChars r)) (fun _ _ _ => sq_nonneg _))
  apply Finset.sum_le_sum
  intro χ h
  have hχ : χ.IsPrimitive := (Finset.mem_filter.mp h).2
  rw [primitive_transform hχ, norm_mul, mul_pow, gauss_norm_sq hχ.inv, mul_comm]

end SpectralChen.LargeSieve
end
end

-- FixedReflection.lean
section
noncomputable section
namespace SpectralChen
open Finset
open scoped ComplexConjugate Classical

namespace LargeSieve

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

theorem signed_mean (J D : ℕ → ℝ) (H : ℝ) :
    (∑ χ : DirichletCharacter ℂ N, signedTensor J D χ) / ((H:ℂ) * N.totient) =
      (pairMean N H (fun m y => J m * D y) : ℂ) := by
  have ht : (N.totient:ℂ) ≠ 0 := by
    exact_mod_cast (Nat.totient_pos.mpr (NeZero.pos N)).ne'
  rw [signed_tensor_sum, pairMean, Complex.ofReal_div, mul_comm (H:ℂ)]
  exact mul_div_mul_left _ _ ht

end LargeSieve

namespace WaveData
open LargeSieve

variable {N : ℕ} [NeZero N]

def longColumn (w : WaveData) (y : ℕ) :=
  if 4 ≤ y.primeFactorsList.length then w.V y ^ 2 else 0

def signedKernel (w : WaveData) (χ : DirichletCharacter ℂ N) :=
  3/20 * signedTensor w.F primeWeight χ -
    signedTensor w.G (fun y => w.U y * w.V y) χ -
    signedTensor w.G₂ (fun y => w.U y ^ 2) χ -
    3/10 * signedTensor (fun m => w.A m ^ 2) w.longColumn χ

theorem longColumn_factor (w : WaveData) (m y : ℕ) :
    w.A m ^ 2 * w.longColumn y = w.highCost m y := by
  unfold longColumn highCost
  split <;> simp

theorem split_short (w : WaveData) (N : ℕ) (H : ℝ) :
    w.shortMoment N H + w.defectMoment N H = w.signedMoment N H +
      pairMean N H (fun m y => w.G₂ m * w.U y ^ 2) := by
  rw [defect_eq, shortMoment, shortG]
  have he : pairMean N H (fun m y => (w.G m + w.G₂ m)*w.U y ^ 2) =
      pairMean N H (fun m y => w.G m*w.U y ^ 2) +
      pairMean N H (fun m y => w.G₂ m*w.U y ^ 2) := by
    simp only [pairMean, add_mul, sum_add_distrib, add_div]
  rw [he]
  ring

theorem signedKernel_sum (w : WaveData) (H : ℝ) :
    (∑ χ : DirichletCharacter ℂ N, w.signedKernel χ) / ((H:ℂ) * N.totient) =
      (w.net N H : ℂ) := by
  simp only [signedKernel, sum_sub_distrib, ← mul_sum, sub_div, mul_div_assoc, signed_mean]
  have he : pairMean N H (fun m y => w.A m ^ 2 * w.longColumn y) = w.longMoment N H := by
    simp only [pairMean, longColumn_factor, longMoment]
  rw [he, net, sub_sub _ (w.shortMoment N H) (w.defectMoment N H), split_short]
  unfold crossPrime signedMoment
  push_cast
  ring

end WaveData
end SpectralChen
end
end
