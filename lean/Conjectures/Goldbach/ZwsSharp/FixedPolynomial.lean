import Conjectures.Goldbach.ZwsSharp.Asymptotic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.NumberTheory.DirichletCharacter.GaussSum
import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
import Mathlib.NumberTheory.Divisors
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/- Adapted from Zhe Wei (nabla), Higgsinos/goldbach 8e970333, Apache-2.0.
   SpectralChen sources: LargeSieveCharacters, FixedReflection, FixedDivisors, FixedPolynomial. Grouped and scoped for this proof. -/
/- LargeSieveCharacters.lean -/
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


/- FixedReflection.lean -/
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


/- FixedDivisors.lean -/
section
noncomputable section
namespace SpectralChen.LargeSieve
open Finset

def tau (n : ℕ) : ℝ := n.divisors.card

theorem tau_nonneg (n : ℕ) : 0 ≤ tau n := by unfold tau; positivity

theorem tau_mul (a b : ℕ) : tau (a*b) ≤ tau a * tau b := by
  have hs : (a*b).divisors ⊆ (a.divisors ×ˢ b.divisors).image (fun p => p.1 * p.2) := by
    intro n hn
    obtain ⟨hd,hnz⟩ := Nat.mem_divisors.mp hn
    obtain ⟨u,v,hu,hv,rfl⟩ := exists_dvd_and_dvd_of_dvd_mul hd
    obtain ⟨ha,hb⟩ := mul_ne_zero_iff.mp hnz
    exact mem_image.mpr ⟨(u,v), mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨hu,ha⟩,
      Nat.mem_divisors.mpr ⟨hv,hb⟩⟩, rfl⟩
  have h := (card_le_card hs).trans card_image_le
  rw [card_product] at h
  unfold tau
  exact_mod_cast h

theorem convolution_bound (H : ℕ) (f : ℕ → ℝ) (hf : ∀ n, 0 ≤ f n) :
    (∑ n ∈ Icc 1 H, ∑ x ∈ n.divisorsAntidiagonal, f x.1 * f x.2) ≤
      (∑ n ∈ Icc 1 H, f n)^2 := by
  have hd : Set.PairwiseDisjoint (↑(Icc 1 H) : Set ℕ) Nat.divisorsAntidiagonal := by
    intro a _ b _ hab
    apply disjoint_left.mpr
    intro x hx hy
    exact hab ((Nat.mem_divisorsAntidiagonal.mp hx).1.symm.trans
      (Nat.mem_divisorsAntidiagonal.mp hy).1)
  have hmem : ∀ {n d : ℕ}, n ∈ Icc 1 H → d ∈ n.divisors → d ∈ Icc 1 H := by
    intro n d hn hd'
    exact mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hd',
      (Nat.le_of_dvd (mem_Icc.mp hn).1 (Nat.dvd_of_mem_divisors hd')).trans
      (mem_Icc.mp hn).2⟩
  rw [← sum_biUnion hd, sq, sum_mul_sum, ← sum_product (f := fun x : ℕ × ℕ => f x.1 * f x.2)]
  apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => mul_nonneg (hf _) (hf _))
  intro x hx
  obtain ⟨n,hn,hd'⟩ := mem_biUnion.mp hx
  exact mem_product.mpr ⟨hmem hn (Nat.fst_mem_divisors_of_mem_antidiagonal hd'),
    hmem hn (Nat.snd_mem_divisors_of_mem_antidiagonal hd')⟩

theorem tau_harmonic (H k : ℕ) :
    (∑ n ∈ Icc 1 H, tau n ^ k / n) ≤ (1 + Real.log H)^(2^k) := by
  induction k with
  | zero =>
    simpa only [pow_zero, pow_one, one_div, harmonic_eq_sum_Icc, Rat.cast_sum,
      Rat.cast_inv, Rat.cast_natCast] using harmonic_le_one_add_log H
  | succ k ih =>
    let f (n : ℕ) := tau n ^ k / n
    have hf (n : ℕ) : 0 ≤ f n := div_nonneg (pow_nonneg (tau_nonneg n) _) (by positivity)
    calc
      _ ≤ ∑ n ∈ Icc 1 H, ∑ x ∈ n.divisorsAntidiagonal, f x.1 * f x.2 := by
        refine sum_le_sum fun n _ => ?_
        rw [Nat.sum_divisorsAntidiagonal (fun a b => f a * f b)]
        calc
          _ = ∑ _ ∈ n.divisors, tau n ^ k / n := by
            rw [sum_const, nsmul_eq_mul, pow_succ, mul_comm _ (tau n), mul_div_assoc]
            rfl
          _ ≤ _ := by
            refine sum_le_sum fun d hd => ?_
            unfold f
            rw [div_mul_div_comm, ← Nat.cast_mul, Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd),
              ← mul_pow]
            exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (tau_nonneg n)
              (by simpa [Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)]
                using tau_mul d (n/d)) k) (by positivity)
      _ ≤ _ := by
        rw [pow_succ 2, pow_mul]
        exact (convolution_bound H f hf).trans
          (pow_le_pow_left₀ (sum_nonneg fun n _ => hf n) ih 2)

theorem tau_moment (H k : ℕ) :
    (∑ n ∈ Icc 1 H, tau n ^ k) ≤ H * (1 + Real.log H)^(2^k) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (tau_harmonic H k) (by positivity))
  rw [mul_sum]
  refine sum_le_sum fun n hn => ?_
  have hp : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n from (mem_Icc.mp hn).1)
  rw [← mul_div_assoc, le_div_iff₀ hp, mul_comm]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast (mem_Icc.mp hn).2)
    (pow_nonneg (tau_nonneg n) _)

end SpectralChen.LargeSieve
end
end


/- FixedPolynomial.lean -/
section
noncomputable section
namespace SpectralChen.LargeSieve
open Finset
open scoped ComplexConjugate Classical

variable {r : ℕ} [NeZero r]

theorem fixed_fiber (M : ℕ) (a : ZMod r) :
    (((Icc 1 M).filter (fun d : ℕ => (d : ZMod r) = a)).card : ℝ) ≤ 1 + (M:ℝ)/r := by
  have hcard : ((Icc 1 M).filter (fun d : ℕ => (d : ZMod r) = a)).card ≤ M/r+1 := by
    rw [← card_range (M/r+1)]
    apply card_le_card_of_injOn (fun d => d/r)
    · intro d hd
      exact mem_range.mpr (Nat.lt_succ_of_le
        (Nat.div_le_div_right (mem_Icc.mp (mem_filter.mp hd).1).2))
    · intro x hx y hy hxy
      have hv := congrArg ZMod.val ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)
      rw [ZMod.val_natCast, ZMod.val_natCast] at hv
      change x/r = y/r at hxy
      calc
        _ = x % r + r*(x/r) := (Nat.mod_add_div _ _).symm
        _ = _ := by rw [hv, hxy, Nat.mod_add_div]
  apply le_trans (Nat.cast_le.mpr hcard)
  rw [Nat.cast_add, Nat.cast_one, add_comm]
  gcongr
  exact (le_div_iff₀ (by exact_mod_cast NeZero.pos r)).mpr (by
    exact_mod_cast Nat.div_mul_le_self M r)

theorem finite_cauchy {α : Type*} (s : Finset α) (b : α → ℂ) :
    ‖∑ i ∈ s, b i‖^2 ≤ s.card * ∑ i ∈ s, ‖b i‖^2 := by
  refine le_trans (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2) ?_
  simpa using sum_mul_sq_le_sq_mul_sq s (fun _ => (1:ℝ)) (fun i => ‖b i‖)

def residueSum (M : ℕ) (b : ℕ → ℂ) (x : ZMod r) :=
  ∑ i ∈ Icc 1 M with (Nat.cast i : ZMod r) = x, conj (b i)

theorem charCoeff_residueSum (M : ℕ) (b : ℕ → ℂ) (χ : DirichletCharacter ℂ r) :
    charCoeff (residueSum M b) χ = conj (twisted (Icc 1 M) b χ) := by
  unfold charCoeff residues
  rw [sum_filter_of_ne (by
    intro a _ h
    by_contra ha
    exact h (by simp [MulChar.map_nonunit χ ha]))]
  rw [twisted, map_sum, ← sum_fiberwise _ (fun i : ℕ => (i : ZMod r))]
  refine sum_congr rfl fun x _ => ?_
  rw [residueSum, mul_sum]
  refine sum_congr rfl fun i hi => ?_
  rw [map_mul, (mem_filter.mp hi).2, mul_comm]

set_option maxHeartbeats 600000 in
theorem fixed_second (r : ℕ) [NeZero r] (M : ℕ) (b : ℕ → ℂ) :
    (∑ χ ∈ primitiveChars r, ‖twisted (Icc 1 M) b χ‖^2) ≤
      ((r:ℝ)+M) * ∑ i ∈ Icc 1 M, ‖b i‖^2 := by
  have hr : 0 < (r:ℝ) := by exact_mod_cast NeZero.pos r
  calc
    _ ≤ ∑ χ : DirichletCharacter ℂ r, ‖twisted (Icc 1 M) b χ‖^2 :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)
    _ = (r.totient:ℝ) * ∑ x ∈ residues r, ‖residueSum M b x‖^2 := by
      simpa only [charCoeff_residueSum, RCLike.norm_conj] using
        char_parseval (r:=r) (residueSum M b)
    _ ≤ (r:ℝ) * ∑ x : ZMod r, ‖residueSum M b x‖^2 := by
      exact mul_le_mul (by exact_mod_cast Nat.totient_le r)
        (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _))
        (by positivity) hr.le
    _ ≤ (r:ℝ) * ((1+M/(r:ℝ)) * ∑ i ∈ Icc 1 M, ‖b i‖^2) := by
      apply mul_le_mul_of_nonneg_left _ hr.le
      rw [← sum_fiberwise _ (fun i : ℕ => (i : ZMod r)), mul_sum]
      refine sum_le_sum fun x _ => ?_
      refine (finite_cauchy _ (fun i => conj (b i))).trans ?_
      simp only [RCLike.norm_conj]
      exact mul_le_mul_of_nonneg_right (fixed_fiber M x) (by positivity)
    _ = _ := by rw [← mul_assoc, mul_add, mul_one, mul_div_cancel₀ _ hr.ne']

def pairsOfProduct (s : Finset ℕ) (n : ℕ) : Finset (ℕ × ℕ) :=
  (s ×ˢ s).filter (fun p => p.1*p.2 = n)

def squareCoeff (s : Finset ℕ) (a : ℕ → ℂ) (n : ℕ) : ℂ :=
  ∑ p ∈ pairsOfProduct s n, a p.1 * a p.2

theorem pairsOfProduct_card (s : Finset ℕ) {n : ℕ} (hn : 0 < n) :
    (pairsOfProduct s n).card ≤ n.divisors.card := by
  apply card_le_card_of_injOn Prod.fst
  · intro p hp
    exact Nat.mem_divisors.mpr ⟨⟨p.2,(mem_filter.mp hp).2.symm⟩,hn.ne'⟩
  · intro p hp q hq he
    have h := (mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm
    have hpos : 0 < p.1 := Nat.pos_of_ne_zero (fun e => hn.ne'
      (by rw [← (mem_filter.mp hp).2, e, zero_mul]))
    rw [← he] at h
    exact Prod.ext he (Nat.eq_of_mul_eq_mul_left hpos h)

theorem squareCoeff_bound (s : Finset ℕ) (a : ℕ → ℂ) {A : ℝ}
    (ha : ∀ i ∈ s, ‖a i‖ ≤ A) {n : ℕ} (hn : 0 < n) :
    ‖squareCoeff s a n‖ ≤ tau n * A^2 := by
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _ ∈ pairsOfProduct s n, A^2 := by
      refine sum_le_sum fun p hp => ?_
      obtain ⟨hu,hv⟩ := mem_product.mp (mem_filter.mp hp).1
      rw [norm_mul, sq]
      exact mul_le_mul (ha _ hu) (ha _ hv) (norm_nonneg _) ((norm_nonneg _).trans (ha _ hu))
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (pairsOfProduct_card s hn)) (sq_nonneg _)

omit [NeZero r] in
theorem twisted_square (s : Finset ℕ) (a : ℕ → ℂ) {X : ℕ} (hs : s ⊆ Icc 1 X)
    (χ : DirichletCharacter ℂ r) :
    twisted s a χ ^ 2 = twisted (Icc 1 (X^2)) (squareCoeff s a) χ := by
  have hm : ∀ p ∈ s ×ˢ s, p.1*p.2 ∈ Icc 1 (X^2) := by
    intro p hp
    obtain ⟨hu,hv⟩ := mem_product.mp hp
    obtain ⟨hu₁,hu₂⟩ := mem_Icc.mp (hs hu)
    obtain ⟨hv₁,hv₂⟩ := mem_Icc.mp (hs hv)
    exact mem_Icc.mpr ⟨Nat.mul_pos hu₁ hv₁, by rw [sq]; exact Nat.mul_le_mul hu₂ hv₂⟩
  rw [twisted, sq, sum_mul_sum,
    ← sum_product (f := fun p : ℕ × ℕ => a p.1 * χ p.1 * (a p.2 * χ p.2)),
    ← sum_fiberwise_of_maps_to (g := fun p => p.1*p.2) hm, twisted]
  refine sum_congr rfl fun n _ => ?_
  rw [squareCoeff, pairsOfProduct, sum_mul]
  refine sum_congr rfl fun p hp => ?_
  rw [← (mem_filter.mp hp).2, Nat.cast_mul, map_mul, mul_mul_mul_comm]

theorem fourpoly (r : ℕ) [NeZero r] (s : Finset ℕ) (a : ℕ → ℂ) {X : ℕ}
    (hs : s ⊆ Icc 1 X) {A : ℝ} (ha : ∀ i ∈ s, ‖a i‖ ≤ A) :
    (∑ χ ∈ primitiveChars r, ‖twisted s a χ‖^4) ≤
    ((r:ℝ)+X^2) * X^2 * (1 + Real.log ((X:ℝ)^2))^4 * A^4 := by
  calc
    _ = ∑ χ ∈ primitiveChars r, ‖twisted (Icc 1 (X^2)) (squareCoeff s a) χ‖^2 := by
      refine sum_congr rfl fun χ _ => ?_
      rw [← twisted_square s a hs, norm_pow, ← pow_mul]
    _ ≤ _ := by
      refine (fixed_second r (X^2) (squareCoeff s a)).trans ?_
      have hv : (∑ n ∈ Icc 1 (X^2), ‖squareCoeff s a n‖^2) ≤
          ((X:ℝ)^2 * (1+Real.log ((X:ℝ)^2))^4)*A^4 := by
        calc
          _ ≤ ∑ n ∈ Icc 1 (X^2), tau n ^ 2 * A^4 := by
            refine sum_le_sum fun n hn => ?_
            refine (pow_le_pow_left₀ (norm_nonneg _) (squareCoeff_bound s a ha
              (mem_Icc.mp hn).1) 2).trans_eq ?_
            ring
          _ ≤ _ := by
            rw [← sum_mul]
            have h := tau_moment (X^2) 2
            push_cast at h
            exact mul_le_mul_of_nonneg_right h (by positivity)
      push_cast
      exact (mul_le_mul_of_nonneg_left hv (by positivity : 0 ≤ (r:ℝ)+X^2)).trans_eq
        (by ring)

end SpectralChen.LargeSieve
end
end
