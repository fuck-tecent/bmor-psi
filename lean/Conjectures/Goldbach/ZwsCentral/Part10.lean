import Conjectures.Goldbach.ZwsCentral.Part07
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.NumberTheory.DirichletCharacter.Bounds
import Mathlib.NumberTheory.DirichletCharacter.GaussSum
import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
import Mathlib.NumberTheory.Divisors
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

-- Adapted and regrouped from Zhe Wei (nabla), Higgsinos/goldbach 8e970333, chen-spectral/lean/SpectralChen.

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

-- FixedDivisors.lean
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

-- FixedPolynomial.lean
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

-- FixedDyadic.lean
section
noncomputable section
namespace SpectralChen.LargeSieve
open Finset Real
open scoped Classical

theorem finite_fourth {α : Type*} (s : Finset α) (b : α → ℂ) :
    ‖∑ i ∈ s, b i‖^4 ≤ (s.card:ℝ)^3 * ∑ i ∈ s, ‖b i‖^4 := by
  have h := sum_mul_sq_le_sq_mul_sq s (fun _ => (1:ℝ)) (fun i => ‖b i‖^2)
  simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one, ← pow_mul] at h
  calc
    _ = (‖∑ i ∈ s, b i‖^2)^2 := by ring
    _ ≤ ((s.card:ℝ) * ∑ i ∈ s, ‖b i‖^2)^2 :=
      pow_le_pow_left₀ (sq_nonneg _) (finite_cauchy s b) 2
    _ ≤ _ := by
      rw [mul_pow, show (s.card:ℝ)^3 = (s.card:ℝ)^2*s.card by ring, mul_assoc]
      exact mul_le_mul_of_nonneg_left h (sq_nonneg _)

theorem fourth_blocks {α β : Type*} (s : Finset α) (t : Finset β)
    (b : α → β → ℂ) {C : ℝ}
    (h : ∀ i ∈ s, (∑ j ∈ t, ‖b i j‖^4) ≤ C) :
    (∑ j ∈ t, ‖∑ i ∈ s, b i j‖^4) ≤ (s.card:ℝ)^4 * C := by
  refine (sum_le_sum (fun j (_ : j ∈ t) => finite_fourth s (fun i => b i j))).trans ?_
  rw [← mul_sum, sum_comm, pow_succ _ 3, mul_assoc]
  exact mul_le_mul_of_nonneg_left ((sum_le_sum h).trans_eq (by rw [sum_const, nsmul_eq_mul]))
    (by positivity)

theorem geometric_scale {r X T : ℝ} (hr : 0 < r) (hX : 0 < X)
    (hT : 0 < T) (hx : r ≤ X^2) :
    (r+(2*T)^2)*(2*T)^2*min X (r/T)^4 ≤ 20 * r^3 * X^2 := by
  let A := min X (r/T)
  have ha : 0 ≤ A := by unfold A; positivity
  have ht : T*A ≤ r := by
    rw [mul_comm]
    exact (le_div_iff₀ hT).mp (min_le_right _ _)
  have hb : T*A^2 ≤ r*X := by
    rw [sq, ← mul_assoc]
    exact mul_le_mul ht (min_le_left _ _) ha hr.le
  calc
    _ = 4*r*(T*A^2)^2 + 16*(T*A)^4 := by unfold A; ring
    _ ≤ 4*r*(r*X)^2 + 16*r^4 := by gcongr
    _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left hx (show 0 ≤ r^3 by positivity)]

def frequencyLoss (r : ℕ) := (1+Real.log ((2*(r:ℝ))^2))^4

theorem dyadic_fourth (r : ℕ) [NeZero r] (s : Finset ℕ) (a : ℕ → ℂ)
    {X : ℝ} (hX : 0 < X) (hx : (r:ℝ) ≤ X^2) {T : ℕ} (hT : 0 < T) (ht : T ≤ r)
    (hs : s ⊆ Ico T (2*T)) (ha : ∀ j ∈ s, ‖a j‖ ≤ X ∧ ‖a j‖ ≤ (r:ℝ)/j) :
    (∑ χ ∈ primitiveChars r, ‖twisted s a χ‖^4) ≤
    20*(r:ℝ)^3*X^2*frequencyLoss r := by
  have hs' : s ⊆ Icc 1 (2*T) := fun j h => mem_Icc.mpr
    ⟨hT.trans_le (mem_Ico.mp (hs h)).1, (mem_Ico.mp (hs h)).2.le⟩
  have ha' : ∀ j ∈ s, ‖a j‖ ≤ min X ((r:ℝ)/T) := by
    intro j hj
    exact le_min (ha _ hj).1 ((ha _ hj).2.trans (div_le_div_of_nonneg_left
      (by positivity) (by positivity) (by exact_mod_cast (mem_Ico.mp (hs hj)).1)))
  have hdiv := fourpoly r s a hs' ha'
  push_cast at hdiv
  have hr : 0 < (r:ℝ) := by exact_mod_cast NeZero.pos r
  have hlog : (1+Real.log ((2*(T:ℝ))^2))^4 ≤ frequencyLoss r := by
    have hu : 1 ≤ (T:ℝ) := by exact_mod_cast hT
    have hp : 0 ≤ Real.log ((2*(T:ℝ))^2) := log_nonneg (one_le_pow₀ (by linarith))
    unfold frequencyLoss
    gcongr
  refine hdiv.trans ?_
  rw [mul_right_comm _ ((1+Real.log ((2*(T:ℝ))^2))^4)]
  exact mul_le_mul (geometric_scale hr hX (by positivity) hx) hlog
    (by positivity) (by positivity)

def dyadicLoss (r : ℕ) := (((Nat.log 2 r : ℕ):ℝ)+1)^4 * frequencyLoss r

theorem four_geometric (r : ℕ) [NeZero r] (s : Finset ℕ) (a : ℕ → ℂ)
    {X : ℝ} (hX : 0 < X) (hx : (r:ℝ) ≤ X^2)
    (hs : s ⊆ Icc 1 r) (ha : ∀ j ∈ s, ‖a j‖ ≤ X ∧ ‖a j‖ ≤ (r:ℝ)/j) :
    (∑ χ ∈ primitiveChars r, ‖twisted s a χ‖^4) ≤
    20*(r:ℝ)^3*X^2*dyadicLoss r := by
  let L := range (Nat.log 2 r + 1)
  let B (k : ℕ) := s.filter (fun j => Nat.log 2 j = k)
  have hm : ∀ j ∈ s, Nat.log 2 j ∈ L := fun j hj =>
    mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right (mem_Icc.mp (hs hj)).2))
  have hp (k : ℕ) (hk : k ∈ L) : 2^k ≤ r :=
    (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_of_lt_succ (mem_range.mp hk))).trans
      (Nat.pow_log_le_self 2 (NeZero.ne r))
  have hB (k : ℕ) : B k ⊆ Ico (2^k) (2*2^k) := by
    intro j hj
    obtain ⟨hj',rfl⟩ := mem_filter.mp hj
    exact mem_Ico.mpr ⟨Nat.pow_log_le_self _ (Nat.ne_of_gt (mem_Icc.mp (hs hj')).1),
      by rw [← pow_succ']; exact Nat.lt_pow_succ_log_self (by decide) _⟩
  have he (χ : DirichletCharacter ℂ r) :
      twisted s a χ = ∑ k ∈ L, twisted (B k) a χ :=
    (sum_fiberwise_of_maps_to (g:=Nat.log 2) hm (fun j => a j * χ j)).symm
  simp_rw [he]
  have h := fourth_blocks L (primitiveChars r) (fun k χ => twisted (B k) a χ)
    (fun k hk => dyadic_fourth r (B k) a hX hx (by positivity) (hp k hk) (hB k)
      (fun j hj => ha j (mem_filter.mp hj).1))
  exact h.trans_eq (by simp only [L, card_range, Nat.cast_add, Nat.cast_one, dyadicLoss]; ring)

end SpectralChen.LargeSieve
end
end

-- CharacterConductor.lean
section
noncomputable section
namespace SpectralChen.LargeSieve
open DirichletCharacter
variable {r q : ℕ} [NeZero q]

omit [NeZero q] in
theorem induced_nat (ξ : DirichletCharacter ℂ r) {l : ℕ} (h : q = r*l)
    (n : ℕ) : changeLevel (show r ∣ q from ⟨l,h⟩) ξ (n : ZMod q) =
      if n.Coprime l then ξ n else 0 := by
  have hd : r ∣ q := ⟨l,h⟩
  by_cases hq : n.Coprime q
  · have hl : n.Coprime l := (Nat.coprime_mul_iff_right.mp (h ▸ hq : n.Coprime (r*l))).2
    have hu : IsUnit (n : ZMod q) := (ZMod.isUnit_iff_coprime _ _).mpr hq
    rw [ite_eq_left hl]
    have he := changeLevel_eq_cast_of_dvd ξ hd hu.unit
    rw [IsUnit.unit_spec, ZMod.cast_natCast hd] at he
    exact he
  · rw [MulChar.map_nonunit _ (mt (ZMod.isUnit_iff_coprime _ _).mp hq)]
    split_ifs with hl
    · have hr : ¬n.Coprime r := fun hr =>
        hq (by rw [h]; exact Nat.coprime_mul_iff_right.mpr ⟨hr, hl⟩)
      exact (MulChar.map_nonunit ξ (mt (ZMod.isUnit_iff_coprime _ _).mp hr)).symm
    · rfl

theorem conductor_decomposition (χ : DirichletCharacter ℂ q) :
    0 < χ.conductor ∧ χ.conductor ∣ q ∧ χ.primitiveCharacter.IsPrimitive ∧
    (χ.primitiveCharacter = 1 ↔ χ = 1) ∧
    ∀ n : ℕ, χ n =
      if n.Coprime (q / χ.conductor) then χ.primitiveCharacter n else 0 := by
  refine ⟨Nat.pos_of_ne_zero χ.conductor_ne_zero, χ.conductor_dvd_level,
    χ.primitiveCharacter_isPrimitive, ?_, ?_⟩
  · rw [← changeLevel_eq_one_iff χ.conductor_dvd_level, changeLevel_primitiveCharacter]
  · intro n
    have he := induced_nat χ.primitiveCharacter (Nat.mul_div_cancel' χ.conductor_dvd_level).symm n
    rwa [changeLevel_primitiveCharacter] at he

theorem induced_conductor (ξ : DirichletCharacter ℂ r) (hξ : ξ.IsPrimitive) (h : r ∣ q) :
    (changeLevel h ξ).conductor = r := by
  rw [conductor_changeLevel]
  exact hξ

theorem conductor_sum {M : Type*} [AddCommMonoid M] (F : DirichletCharacter ℂ q → M) :
    (∑ χ, F χ) = ∑ d ∈ q.divisors.attach, ∑ ξ ∈ primitiveChars d.val,
      F (changeLevel (Nat.dvd_of_mem_divisors d.property) ξ) := by
  classical
  have hc (χ : DirichletCharacter ℂ q) : χ.conductor ∈ q.divisors :=
    Nat.mem_divisors.mpr ⟨χ.conductor_dvd_level, NeZero.ne q⟩
  calc
    _ = ∑ χ, ∑ d ∈ q.divisors.attach,
        if d.val = χ.conductor then F χ else 0 := by
      apply Finset.sum_congr rfl
      intro χ _
      let d : {x // x ∈ q.divisors} := ⟨χ.conductor, hc χ⟩
      have he (k : {x // x ∈ q.divisors}) : k.val = χ.conductor ↔ k = d :=
        ⟨fun e => Subtype.ext e, fun e => congrArg Subtype.val e⟩
      simp [he]
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro d _
      have hd := Nat.dvd_of_mem_divisors d.property
      rw [← Finset.sum_filter]
      symm
      apply Finset.sum_bij (fun ξ _ => changeLevel hd ξ)
      · intro ξ hξ
        have hp : ξ.IsPrimitive := (Finset.mem_filter.mp hξ).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (induced_conductor ξ hp hd).symm⟩
      · exact fun _ _ _ _ he => changeLevel_injective hd he
      · intro χ hχ
        have he := (Finset.mem_filter.mp hχ).2
        obtain ⟨d,hd'⟩ := d
        dsimp only at he
        subst d
        exact ⟨χ.primitiveCharacter, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          χ.primitiveCharacter_isPrimitive⟩, χ.changeLevel_primitiveCharacter⟩
      · exact fun _ _ => rfl

end SpectralChen.LargeSieve
end
end

-- CharacterInterval.lean
section
noncomputable section
namespace SpectralChen.LargeSieve
open Real Finset
open scoped ComplexConjugate
variable {r : ℕ} [NeZero r]

theorem chord_bound {j : ℕ} (hj : j < r) :
    (4:ℝ) * (min j (r-j) : ℕ) / r ≤ ‖ZMod.stdAddChar (j : ZMod r) - 1‖ := by
  have hj' : (j:ℝ) ≤ r := by exact_mod_cast hj.le
  have hr : (0:ℝ) < r := by exact_mod_cast NeZero.pos r
  have hc := ZMod.stdAddChar_coe (N := r) (j:ℤ)
  push_cast at hc
  rw [hc, show 2 * (π:ℂ) * Complex.I * (j:ℂ) / r =
     Complex.I * ((2 * π * j / r : ℝ) : ℂ) by push_cast; ring,
     Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs]
  apply le_trans _ (le_abs_self _)
  rw [Nat.cast_min, Nat.cast_sub hj.le]
  rcases le_total (j:ℝ) (r-j) with h | h
  · rw [min_eq_left h]
    have hs := Real.le_sin_mul (x := 2 * j / r) (by positivity)
      ((div_le_one hr).mpr (by linarith))
    rw [show π / 2 * (2 * j / r) = 2 * π * j / r / 2 by ring] at hs
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hs (by norm_num : (0:ℝ) ≤ 2))
    exact le_of_eq (by ring)
  · rw [min_eq_right h]
    have hs := Real.le_sin_mul (x := 2 * (r - j) / r)
      (div_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hj')) hr.le)
      ((div_le_one hr).mpr (by linarith))
    rw [show π / 2 * (2 * (r - j) / r) = π - 2 * π * j / r / 2 by
      field_simp, Real.sin_pi_sub] at hs
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hs (by norm_num : (0:ℝ) ≤ 2))
    exact le_of_eq (by ring)

def geometricCap (r j : ℕ) : ℝ := (r:ℝ) / (2 * (min j (r-j) : ℕ))

theorem geometric_interval {j : ℕ} (hj : j ∈ Ico 1 r) {m n : ℕ} (hmn : m ≤ n) :
    ‖additiveImage r (Ico m n) (fun _ => 1) j‖ ≤ geometricCap r j := by
  obtain ⟨hj₀,hj₁⟩ := mem_Ico.mp hj
  let z := ZMod.stdAddChar (j : ZMod r)
  have hz : ‖z‖ = 1 := by simp [z, ZMod.stdAddChar_apply]
  have hmin : 0 < min j (r-j) := by omega
  have hr : (0:ℝ) < r := by exact_mod_cast NeZero.pos r
  have hm : (0:ℝ) < (min j (r-j) : ℕ) := by exact_mod_cast hmin
  simp only [additiveImage, one_mul, ← nsmul_eq_mul, AddChar.map_nsmul_eq_pow]
  have hb : ‖∑ i ∈ Ico m n, z^i‖ * (4 * (min j (r-j) : ℕ) / r) ≤ 2 := by
    refine le_trans (mul_le_mul_of_nonneg_left (chord_bound hj₁) (norm_nonneg _)) ?_
    change ‖∑ i ∈ Ico m n, z^i‖ * ‖z-1‖ ≤ _
    rw [← norm_mul, geom_sum_Ico_mul _ hmn]
    refine (norm_sub_le _ _).trans ?_
    simp [norm_pow, hz]
    norm_num
  unfold geometricCap
  apply (le_div_iff₀ (by positivity)).mpr
  rw [← mul_div_assoc, div_le_iff₀ hr] at hb
  change ‖∑ i ∈ Ico m n, z^i‖ * _ ≤ _
  linarith

theorem sum_geometricCap (r : ℕ) :
    ∑ j ∈ Ico 1 r, geometricCap r j ≤ (r:ℝ) * (1 + log r) := by
  have hi : ∑ j ∈ Ico 1 r, ((r-j : ℕ):ℝ)⁻¹ = ∑ j ∈ Ico 1 r, (j:ℝ)⁻¹ := by
    apply sum_bij (fun i _ => r-i)
    · intro i h; simp only [mem_Ico] at h ⊢; omega
    · intro i h j k he; simp only [mem_Ico] at h k; omega
    · intro i h
      refine ⟨r-i, ?_, ?_⟩ <;> simp only [mem_Ico] at h ⊢ <;> omega
    · exact fun _ _ => rfl
  have hh : ∑ j ∈ Ico 1 r, (j:ℝ)⁻¹ ≤ 1 + log r := by
    have h := harmonic_le_one_add_log r
    simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] at h
    exact le_trans (sum_le_sum_of_subset_of_nonneg Ico_subset_Icc_self
      (fun _ _ _ => by positivity)) h
  calc
    _ ≤ ∑ j ∈ Ico 1 r, (r:ℝ)/2 * ((j:ℝ)⁻¹ + ((r-j : ℕ):ℝ)⁻¹) := by
      refine sum_le_sum fun j _ => ?_
      unfold geometricCap
      rw [← div_div, div_eq_mul_inv _ ((min _ _ : ℕ) : ℝ)]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rcases min_choice j (r-j) with h | h <;> rw [h]
      · exact le_add_of_nonneg_right (by positivity)
      · exact le_add_of_nonneg_left (by positivity)
    _ = (r:ℝ) * ∑ j ∈ Ico 1 r, (j:ℝ)⁻¹ := by
      rw [← mul_sum, sum_add_distrib, hi]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hh (by positivity)


theorem primitive_interval_geometric {χ : DirichletCharacter ℂ r}
    (hχ : χ.IsPrimitive) (hne : χ ≠ 1) {m n : ℕ} (hmn : m ≤ n) :
    ‖∑ i ∈ Ico m n, χ i‖ * √(r:ℝ) ≤ ∑ j ∈ Ico 1 r, geometricCap r j := by
  have hr : r ≠ 1 := fun e => hne (DirichletCharacter.level_one' χ e)
  let _ : Nontrivial (ZMod r) := ZMod.nontrivial_iff.mpr hr
  have hg : √(r:ℝ) = ‖gaussSum χ⁻¹ ZMod.stdAddChar‖ := by
    rw [← gauss_norm_sq hχ.inv, Real.sqrt_sq (norm_nonneg _)]
  have ht : (∑ i ∈ Ico m n, χ i) = twisted (Ico m n) (fun _ => 1) χ := by
    simp [twisted]
  rw [hg, ht, ← norm_mul, ← primitive_transform hχ, charCoeff]
  refine (norm_sum_le _ _).trans ?_
  apply sum_le_sum_of_injOn ZMod.val (ZMod.val_injective r).injOn
  · intro j hj
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hj
    have hu := (mem_filter.mp ha).2
    exact mem_Ico.mpr ⟨ZMod.val_pos.mpr hu.ne_zero, a.val_lt⟩
  · intro a ha
    have hu := (mem_filter.mp ha).2
    have he := geometric_interval (r := r) (j := a.val)
      (mem_Ico.mpr ⟨ZMod.val_pos.mpr hu.ne_zero, a.val_lt⟩) hmn
    rw [ZMod.natCast_zmod_val] at he
    rw [norm_mul, RCLike.norm_conj]
    exact (mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one a)).trans he
  · intro j _ _; unfold geometricCap; positivity


theorem primitive_interval {χ : DirichletCharacter ℂ r}
    (hχ : χ.IsPrimitive) (hne : χ ≠ 1) (m n : ℕ) :
    ‖∑ i ∈ Ico m n, χ i‖ ≤ √(r:ℝ) * (1 + log r) := by
  have hr : (0:ℝ) < r := by exact_mod_cast NeZero.pos r
  rcases le_total m n with h | h
  · apply le_of_mul_le_mul_right _ (Real.sqrt_pos.mpr hr)
    rw [mul_right_comm (√(r:ℝ)), Real.mul_self_sqrt hr.le]
    exact (primitive_interval_geometric hχ hne h).trans (sum_geometricCap r)
  · rw [Ico_eq_empty_of_le h, sum_empty, norm_zero]
    have hl : 0 ≤ log r := Real.log_nonneg (by exact_mod_cast (NeZero.one_le : 1 ≤ r))
    positivity

end SpectralChen.LargeSieve
end
end
