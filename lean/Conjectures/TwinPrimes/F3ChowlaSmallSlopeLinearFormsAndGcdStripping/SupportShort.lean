import Conjectures.TwinPrimes.F3ChowlaSmallSlopeLinearFormsAndGcdStripping.SupportProgress
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Conjectures.TwinPrimes.F3ChowlaSmallSlopeLinearFormsAndGcdStripping.SupportMoments
import Conjectures.TwinPrimes.F3ChowlaSmallSlopeLinearFormsAndGcdStripping.SupportVariance
import Mathlib.Algebra.Order.Chebyshev

/- ShortTwist -/
namespace Chowla02
open Polynomial Module

/-- The linear functional in a obtained by fixing the multiplier b. -/
noncomputable def shortTwistMap (m t : ℕ) (χ : AddChar (V3 m) ℂ) :
    V3 (m-t) →ₗ[ZMod 3] (V3 t →ₗ[ZMod 3] ZMod 3) where
  toFun b := (phase χ).comp ((lowPart m).comp
    ((LinearMap.mulRight (ZMod 3) b.val).comp (V3 t).subtype))
  map_add' := by
    intro b c
    apply LinearMap.ext
    intro a
    change phase χ (lowPart m (a.val*(b+c).val)) =
      phase χ (lowPart m (a.val*b.val)) + phase χ (lowPart m (a.val*c.val))
    rw [Submodule.coe_add, mul_add, map_add, map_add]
  map_smul' := by
    intro r b
    apply LinearMap.ext
    intro a
    change phase χ (lowPart m (a.val*(r • b).val)) = r • phase χ (lowPart m (a.val*b.val))
    rw [Submodule.coe_smul, mul_smul_comm, map_smul, map_smul]

/-- The common kernel costs at most t dimensions in the multiplier box. -/
theorem shortTwist_finrank (m t : ℕ) (χ : AddChar (V3 m) ℂ) :
    m-2*t ≤ finrank (ZMod 3) (shortTwistMap m t χ).ker := by
  let _ : Module.Finite (ZMod 3) (V3 (m-t)) :=
    Module.Finite.equiv (degreeLTEquiv (ZMod 3) (m-t)).symm
  let _ : Module.Finite (ZMod 3) (V3 t) :=
    Module.Finite.equiv (degreeLTEquiv (ZMod 3) t).symm
  have h := (shortTwistMap m t χ).finrank_range_add_finrank_ker
  have ht := (shortTwistMap m t χ).range.finrank_le
  rw [Module.finrank_linearMap_self, axis_finrank] at ht
  rw [axis_finrank] at h
  omega

theorem shortTwist_trivial (m t : ℕ) (χ : AddChar (V3 m) ℂ)
    (b : V3 (m-t)) (hb : b ∈ (shortTwistMap m t χ).ker)
    (a : V3 t) (x : V3 m) (hx : x.val = a.val*b.val) : χ x = 1 := by
  have he := DFunLike.congr_fun (LinearMap.mem_ker.mp hb) a
  change phase χ (lowPart m (a.val*b.val)) = 0 at he
  have hp : lowPart m x.val = x := Subtype.ext (lowPart_eq (mem_degreeLT.mp x.property))
  rw [← hx, hp] at he
  exact (phase_zero_iff χ x).mp he

theorem shortTwist (m t : ℕ) (χ : AddChar (V3 m) ℂ) :
    ∃ B₀ : Submodule (ZMod 3) (V3 (m-t)),
      m-2*t ≤ finrank (ZMod 3) B₀ ∧ 3^(m-2*t) ≤ Nat.card B₀ ∧
      ∀ b ∈ B₀, ∀ (a : V3 t) (x : V3 m), x.val = a.val*b.val → χ x = 1 := by
  let _ := boxFintype (m-t)
  let _ : Module.Finite (ZMod 3) (V3 (m-t)) :=
    Module.Finite.equiv (degreeLTEquiv (ZMod 3) (m-t)).symm
  let _ : Fintype (shortTwistMap m t χ).ker := Fintype.ofFinite _
  refine ⟨(shortTwistMap m t χ).ker, shortTwist_finrank m t χ, ?_, shortTwist_trivial m t χ⟩
  rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := ZMod 3), ZMod.card]
  exact Nat.pow_le_pow_right (by decide) (shortTwist_finrank m t χ)

end Chowla02

/- ShortMulti -/
namespace Chowla02
open Polynomial Finset Module
open scoped Classical

/-- Products stay inside the original box, also when t exceeds m and the
multiplier box consists of zero. -/
theorem shortMul_degree (m t : ℕ) (a : V3 t) (b : V3 (m-t)) :
    (a.val*b.val).degree < ↑m := by
  by_cases ha : a.val = 0
  · simp [ha]
  by_cases hb : b.val = 0
  · simp [hb]
  have h₁ := (natDegree_lt_iff_degree_lt ha).mpr (mem_degreeLT.mp a.property)
  have h₂ := (natDegree_lt_iff_degree_lt hb).mpr (mem_degreeLT.mp b.property)
  rw [← natDegree_lt_iff_degree_lt (mul_ne_zero ha hb), natDegree_mul ha hb]
  omega

noncomputable def shortMul (m t : ℕ) (a : V3 t) (b : V3 (m-t)) : V3 m :=
  ⟨a.val*b.val, mem_degreeLT.mpr (shortMul_degree m t a b)⟩

theorem shortMulti_identity (m t : ℕ) [Fintype (V3 m)] [Fintype (V3 t)]
    (χ : AddChar (V3 m) ℂ) (B₀ : Submodule (ZMod 3) (V3 (m-t))) [Fintype B₀]
    (hB : ∀ b ∈ B₀, ∀ (a : V3 t) (x : V3 m), x.val = a.val*b.val → χ x = 1)
    (f : V3 m → ℂ) :
    ((3:ℂ)^t * Fintype.card B₀) * ∑ w : V3 m, χ w * f w =
      ∑ w : V3 m, χ w * ∑ b : B₀, ∑ a : V3 t, f (w + shortMul m t a b.val) := by
  have hs (b : B₀) (a : V3 t) :
      (∑ w : V3 m, χ w * f (w + shortMul m t a b.val)) = ∑ w : V3 m, χ w * f w := by
    have he := hB b.val b.property a (shortMul m t a b.val) rfl
    calc
      _ = ∑ w : V3 m, χ (w + shortMul m t a b.val) * f (w + shortMul m t a b.val) := by
        simp only [χ.map_add_eq_mul, he, mul_one]
      _ = _ := Equiv.sum_comp (Equiv.addRight (shortMul m t a b.val)) (fun w => χ w * f w)
  symm
  calc
    _ = ∑ b : B₀, ∑ a : V3 t, ∑ w : V3 m, χ w * f (w + shortMul m t a b.val) := by
      simp only [mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_comm
    _ = _ := by
      simp only [hs, sum_const, card_univ, degreeLT_card_three, nsmul_eq_mul, Nat.cast_pow,
        Nat.cast_ofNat]
      ring

theorem shortMulti (m t : ℕ) [Fintype (V3 m)] [Fintype (V3 t)] [Fintype (V3 (m-t))]
    (χ : AddChar (V3 m) ℂ) (f : V3 m → ℂ) :
    ∃ B₀ : Submodule (ZMod 3) (V3 (m-t)),
      m-2*t ≤ finrank (ZMod 3) B₀ ∧ 3^(m-2*t) ≤ Fintype.card B₀ ∧
      ((3:ℂ)^t * Fintype.card B₀) * ∑ w : V3 m, χ w * f w =
        ∑ w : V3 m, χ w * ∑ b : B₀, ∑ a : V3 t, f (w + shortMul m t a b.val) := by
  obtain ⟨B₀,hd,hc,hB⟩ := shortTwist m t χ
  rw [Nat.card_eq_fintype_card] at hc
  exact ⟨B₀,hd,hc,shortMulti_identity m t χ B₀ hB f⟩

/-- For an invertible multiplier the short variable is recovered from its
affine residue whenever the modulus degree is at least t. -/
theorem shortMulti_inj {m t : ℕ} {P : R3} (ht : t ≤ P.natDegree)
    (w : V3 m) (b : V3 (m-t)) (hb : IsCoprime P b.val) :
    Function.Injective (fun a : V3 t => AdjoinRoot.mk P (w + shortMul m t a b).val) := by
  intro a a' he
  have hd := AdjoinRoot.mk_eq_mk.mp he
  change P ∣ w.val + a.val*b.val - (w.val + a'.val*b.val) at hd
  rw [add_sub_add_left_eq_sub, ← sub_mul] at hd
  apply Subtype.ext
  apply sub_eq_zero.mp
  by_contra hn
  have hlo := natDegree_le_of_dvd (hb.dvd_of_dvd_mul_right hd) hn
  have hhi : (a.val-a'.val).natDegree < t :=
    (natDegree_lt_iff_degree_lt hn).mpr (mem_degreeLT.mp ((V3 t).sub_mem a.property a'.property))
  omega

theorem shortMulti_image {m t : ℕ} [Fintype (V3 t)] {P : R3} (ht : t ≤ P.natDegree)
    (w : V3 m) (b : V3 (m-t)) (hb : IsCoprime P b.val) :
    (univ.image fun a : V3 t => AdjoinRoot.mk P (w + shortMul m t a b).val).card = 3^t := by
  rw [card_image_of_injective _ (shortMulti_inj ht w b hb), card_univ, degreeLT_card_three]

theorem shortMulti_image_dvd {m t : ℕ} [Fintype (V3 t)] {P : R3}
    (w : V3 m) (b : V3 (m-t)) (hb : P ∣ b.val) :
    (univ.image fun a : V3 t => AdjoinRoot.mk P (w + shortMul m t a b).val).card = 1 := by
  have he (a : V3 t) : AdjoinRoot.mk P (w + shortMul m t a b).val = AdjoinRoot.mk P w.val := by
    apply AdjoinRoot.mk_eq_mk.mpr
    change P ∣ w.val + a.val*b.val - w.val
    rw [add_sub_cancel_left]
    exact dvd_mul_of_dvd_right hb _
  simp only [he, image_const univ_nonempty, card_singleton]

end Chowla02

/- ShortBad -/
namespace Chowla02
open Polynomial Finset
open scoped Classical

noncomputable def shortBad (m t : ℕ) (B₀ : Submodule (ZMod 3) (V3 (m-t)))
    [Fintype B₀] (S : Finset R3) : Finset B₀ :=
  univ.filter fun b : B₀ => ∃ P ∈ S, P ∣ b.val.val

variable {m t j : ℕ} {S : Finset R3}

/-- Each divisor is counted on the full multiplier box before restricting
to the subspace. The zero multiplier is included. -/
theorem shortBad_card (hmt : 2*t ≤ m) (htj : t ≤ j) (hjm : j ≤ m-t)
    (B₀ : Submodule (ZMod 3) (V3 (m-t))) [Fintype B₀]
    (hB : 3^(m-2*t) ≤ Fintype.card B₀) (hS : ∀ P ∈ S, P ≠ 0 ∧ j ≤ P.natDegree) :
    (shortBad m t B₀ S).card * 3^(j-t) ≤ S.card * Fintype.card B₀ := by
  let T (P : R3) := univ.filter fun b : B₀ => P ∣ b.val.val
  have ht (P : R3) (hp : P ∈ S) : (T P).card * 3^(j-t) ≤ Fintype.card B₀ := by
    obtain ⟨hn,hd⟩ := hS P hp
    have hu : (T P).card ≤ 3^(m-t-P.natDegree) := by
      refine le_trans ?_ (countFiber hn (m-t) 0)
      refine card_le_card_of_injOn (fun b : B₀ => b.val.val) ?_ ?_
      · intro b hb
        refine mem_filter.mpr ⟨(basisBox_mem _ _).mpr (mem_degreeLT.mp b.val.property), ?_⟩
        rw [sub_zero]
        exact (mem_filter.mp hb).2
      · exact fun _ _ _ _ he => Subtype.ext (Subtype.ext he)
    refine (Nat.mul_le_mul_right _ hu).trans (le_trans ?_ hB)
    rw [← pow_add]
    apply Nat.pow_le_pow_right (by decide)
    omega
  have hs : shortBad m t B₀ S ⊆ S.biUnion T := by
    intro b hb
    obtain ⟨P,hp,hd⟩ := (mem_filter.mp hb).2
    exact mem_biUnion.mpr ⟨P,hp,mem_filter.mpr ⟨mem_univ _,hd⟩⟩
  refine (Nat.mul_le_mul_right _ ((card_le_card hs).trans card_biUnion_le)).trans ?_
  rw [sum_mul]
  refine (sum_le_sum ht).trans ?_
  rw [sum_const,Nat.nsmul_eq_mul]

theorem shortBad_sum (hmt : 2*t ≤ m) (htj : t ≤ j) (hjm : j ≤ m-t)
    (B₀ : Submodule (ZMod 3) (V3 (m-t))) [Fintype B₀]
    (hB : 3^(m-2*t) ≤ Fintype.card B₀) (hS : ∀ P ∈ S, P ≠ 0 ∧ j ≤ P.natDegree)
    (f : B₀ → ℂ) {C : ℝ} (hC : 0 ≤ C) (hf : ∀ b ∈ shortBad m t B₀ S, ‖f b‖ ≤ C) :
    ‖∑ b ∈ shortBad m t B₀ S, f b‖ * (3:ℝ)^(j-t) ≤ (S.card:ℝ) * Fintype.card B₀ * C := by
  have hc : ((shortBad m t B₀ S).card:ℝ) * 3^(j-t) ≤ (S.card:ℝ) * Fintype.card B₀ := by
    exact_mod_cast shortBad_card hmt htj hjm B₀ hB hS
  have hh := (norm_sum_le _ f).trans (sum_le_card_nsmul _ (fun b => ‖f b‖) _ hf)
  rw [nsmul_eq_mul] at hh
  refine (mul_le_mul_of_nonneg_right hh (by positivity : (0:ℝ) ≤ 3^(j-t))).trans ?_
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_right hc hC

end Chowla02

/- ShortTriangle -/
namespace Chowla02
open Polynomial Finset
open scoped Classical

variable {m t j : ℕ} [Fintype (V3 m)] [Fintype (V3 t)]
    (χ : AddChar (V3 m) ℂ) (B₀ : Submodule (ZMod 3) (V3 (m-t))) [Fintype B₀]
    (hB : ∀ b ∈ B₀, ∀ (a : V3 t) (x : V3 m), x.val = a.val*b.val → χ x = 1)
    (f : V3 m → ℂ) (hf : ∀ w, ‖f w‖ ≤ 1)

include hB hf

/-- Apply the triangle inequality outside the short a-sum. Only multipliers
divisible by a member of S pay the full length of this inner sum. -/
theorem shortTriangle (S : Finset R3) :
    (3:ℝ)^t * Fintype.card B₀ * ‖∑ w : V3 m, χ w*f w‖ ≤
      (∑ w : V3 m, ∑ b ∈ univ \ shortBad m t B₀ S,
        ‖∑ a : V3 t, f (w + shortMul m t a b.val)‖) +
      (3:ℝ)^m * 3^t * (shortBad m t B₀ S).card := by
  let T := shortBad m t B₀ S
  let F (w : V3 m) (b : B₀) := ∑ a : V3 t, f (w + shortMul m t a b.val)
  have hF (w : V3 m) (b : B₀) : ‖F w b‖ ≤ (3:ℝ)^t := by
    unfold F
    refine (norm_sum_le _ _).trans ?_
    refine (sum_le_sum (fun a _ => hf (w + shortMul m t a b.val))).trans ?_
    rw [sum_const, card_univ, degreeLT_card_three, nsmul_eq_mul, mul_one,
      Nat.cast_pow, Nat.cast_ofNat]
  have hw (w : V3 m) : ‖χ w * ∑ b : B₀, F w b‖ ≤
      (∑ b ∈ univ \ T, ‖F w b‖) + T.card * (3:ℝ)^t := by
    rw [norm_mul, χ.norm_apply, one_mul]
    refine (norm_sum_le _ _).trans ?_
    rw [← sum_sdiff (subset_univ T)]
    apply add_le_add le_rfl
    simpa only [sum_const, nsmul_eq_mul] using sum_le_sum (s := T) (fun b _ => hF w b)
  have he := congrArg (fun z : ℂ => ‖z‖) (shortMulti_identity m t χ B₀ hB f)
  simp only [norm_mul, norm_pow, Complex.norm_ofNat, Complex.norm_natCast] at he
  rw [he]
  refine (norm_sum_le _ _).trans ((sum_le_sum (fun w _ => hw w)).trans ?_)
  rw [sum_add_distrib, sum_const, card_univ, degreeLT_card_three, nsmul_eq_mul,
    Nat.cast_pow, Nat.cast_ofNat]
  apply add_le_add le_rfl
  unfold T
  exact le_of_eq (by ring)

/-- Substitution of the divisor count, with no division in the error term. -/
theorem shortTriangle_counted {S : Finset R3}
    (hmt : 2*t ≤ m) (htj : t ≤ j) (hjm : j ≤ m-t)
    (hc : 3^(m-2*t) ≤ Fintype.card B₀) (hS : ∀ P ∈ S, P ≠ 0 ∧ j ≤ P.natDegree) :
    (3:ℝ)^t * Fintype.card B₀ * ‖∑ w : V3 m, χ w*f w‖ ≤
      (∑ w : V3 m, ∑ b ∈ univ \ shortBad m t B₀ S,
        ‖∑ a : V3 t, f (w + shortMul m t a b.val)‖) +
      (3:ℝ)^(m+2*t-j) * S.card * Fintype.card B₀ := by
  have hh : ((shortBad m t B₀ S).card:ℝ) * 3^(j-t) ≤ (S.card:ℝ) * Fintype.card B₀ := by
    exact_mod_cast shortBad_card hmt htj hjm B₀ hc hS
  refine (shortTriangle χ B₀ hB f hf S).trans (add_le_add le_rfl ?_)
  have he : (3:ℝ)^m * 3^t = 3^(m+2*t-j) * 3^(j-t) := by
    rw [← pow_add, ← pow_add, show m+2*t-j+(j-t) = m+t by omega]
  rw [he, mul_assoc, mul_comm ((3:ℝ)^(j-t)), mul_assoc _ (S.card:ℝ)]
  exact mul_le_mul_of_nonneg_left hh (by positivity)

/-- A minimum prime degree of 2t saves one full factor 3^t in the error. -/
theorem shortTriangle_twice {S : Finset R3} (hm : 3*t ≤ m)
    (hc : 3^(m-2*t) ≤ Fintype.card B₀) (hS : ∀ P ∈ S, P ≠ 0 ∧ 2*t ≤ P.natDegree) :
    (3:ℝ)^t * Fintype.card B₀ * ‖∑ w : V3 m, χ w*f w‖ ≤
      (∑ w : V3 m, ∑ b ∈ univ \ shortBad m t B₀ S,
        ‖∑ a : V3 t, f (w + shortMul m t a b.val)‖) +
      (3:ℝ)^m * S.card * Fintype.card B₀ := by
  simpa only [Nat.add_sub_cancel] using
    shortTriangle_counted χ B₀ hB f hf (j := 2*t) (by omega) (by omega) (by omega) hc hS

end Chowla02

/- ShortDrop -/
namespace Chowla02
open Polynomial Finset
open scoped Classical

noncomputable def shortDropSet (S : Finset R3) (b : R3) : Finset R3 :=
  S.filter fun P => P ∣ b

theorem shortDropSet_mem {S : Finset R3} {P b : R3} :
    P ∈ shortDropSet S b ↔ P ∈ S ∧ P ∣ b := mem_filter

variable {m t : ℕ} {S : Finset R3}

/-- The factors at primes dividing b do not depend on the short variable a. -/
theorem shortDrop [Fintype (V3 t)] (φ : R3 → R3 → ℂ)
    (hφ : ∀ P ∈ S, ∀ x y : R3, P ∣ x - y → φ P x = φ P y)
    (w : V3 m) (b : V3 (m-t)) :
    (∑ a : V3 t, ∏ P ∈ S, φ P (w + shortMul m t a b).val) =
      (∏ P ∈ shortDropSet S b.val, φ P w.val) *
        ∑ a : V3 t, ∏ P ∈ S \ shortDropSet S b.val, φ P (w + shortMul m t a b).val := by
  have hsub : shortDropSet S b.val ⊆ S := filter_subset _ _
  rw [mul_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [← prod_sdiff hsub, mul_comm]
  congr 1
  refine prod_congr rfl fun P hp => ?_
  obtain ⟨hP, hd⟩ := shortDropSet_mem.mp hp
  apply hφ P hP
  change P ∣ w.val + a.val*b.val - w.val
  rw [add_sub_cancel_left]
  exact dvd_mul_of_dvd_right hd _

theorem shortDrop_norm [Fintype (V3 t)] (φ : R3 → R3 → ℂ)
    (hφ : ∀ P ∈ S, ∀ x y : R3, P ∣ x - y → φ P x = φ P y)
    (hn : ∀ P ∈ S, ∀ x : R3, ‖φ P x‖ ≤ 1) (w : V3 m) (b : V3 (m-t)) :
    ‖∑ a : V3 t, ∏ P ∈ S, φ P (w + shortMul m t a b).val‖ ≤
      ‖∑ a : V3 t, ∏ P ∈ S \ shortDropSet S b.val, φ P (w + shortMul m t a b).val‖ := by
  rw [shortDrop φ hφ, norm_mul, norm_prod]
  apply mul_le_of_le_one_left (norm_nonneg _)
  exact prod_le_one₀ (fun _ _ => norm_nonneg _) fun P hp =>
    hn P (shortDropSet_mem.mp hp).1 _

theorem shortDrop_coprime (hS : ∀ P ∈ S, Irreducible P) (b : R3) :
    ∀ P ∈ S \ shortDropSet S b, IsCoprime P b := by
  intro P hp
  obtain ⟨hs, hd⟩ := mem_sdiff.mp hp
  exact (hS P hs).coprime_iff_not_dvd.mpr fun hb => hd (shortDropSet_mem.mpr ⟨hs, hb⟩)

theorem shortDrop_prod_coprime (hS : ∀ P ∈ S, Irreducible P) (b : R3) :
    IsCoprime (∏ P ∈ S \ shortDropSet S b, P) b :=
  IsCoprime.prod_left (shortDrop_coprime hS b)

/-- For any prescribed set of dropped primes, first count the multiples
of their product in the ambient box, then restrict to the multiplier subspace. -/
theorem shortDrop_fiber_card (m t : ℕ) (B₀ : Submodule (ZMod 3) (V3 (m-t))) [Fintype B₀]
    (S D : Finset R3) (hD : ∀ P ∈ D, P.Monic ∧ Irreducible P) :
    (univ.filter fun b : B₀ => shortDropSet S b.val.val = D).card ≤
      3^(m-t-(∏ P ∈ D, P).natDegree) := by
  have hne : (∏ P ∈ D, P) ≠ 0 := prod_ne_zero_iff.mpr fun P hp => (hD P hp).1.ne_zero
  refine le_trans ?_ (countFiber hne (m-t) 0)
  refine card_le_card_of_injOn (fun b : B₀ => b.val.val) ?_ ?_
  · intro b hb
    have he := (mem_filter.mp hb).2
    refine mem_filter.mpr ⟨(basisBox_mem _ _).mpr (mem_degreeLT.mp b.val.property), ?_⟩
    rw [sub_zero]
    refine Finset.prod_dvd_of_coprime (fun P hp Q hq hn => ?_) (fun P hp => ?_)
    · apply (hD P hp).2.coprime_iff_not_dvd.mpr
      exact fun hd => hn (eq_of_monic_of_associated (hD P hp).1 (hD Q hq).1
        ((hD P hp).2.associated_of_dvd (hD Q hq).2 hd))
    · rw [← he] at hp
      exact (shortDropSet_mem.mp hp).2
  · exact fun _ _ _ _ he => Subtype.ext (Subtype.ext he)

/-- If all factors drop out, the short sum has at most 3^t terms of
norm one. The multiplier count includes zero and handles oversized moduli. -/
theorem shortDrop_all_sum (m t : ℕ) [Fintype (V3 t)]
    (B₀ : Submodule (ZMod 3) (V3 (m-t))) [Fintype B₀]
    (hS : ∀ P ∈ S, P.Monic ∧ Irreducible P) (φ : R3 → R3 → ℂ)
    (hφ : ∀ P ∈ S, ∀ x y : R3, P ∣ x - y → φ P x = φ P y)
    (hn : ∀ P ∈ S, ∀ x : R3, ‖φ P x‖ ≤ 1) (w : V3 m) :
    ‖∑ b ∈ univ.filter (fun b : B₀ => shortDropSet S b.val.val = S),
      ∑ a : V3 t, ∏ P ∈ S, φ P (w + shortMul m t a b.val).val‖ ≤
      (3 : ℝ)^(m-t-(∏ P ∈ S, P).natDegree) * 3^t := by
  let T := univ.filter (fun b : B₀ => shortDropSet S b.val.val = S)
  have hc : (T.card : ℝ) ≤ (3 : ℝ)^(m-t-(∏ P ∈ S, P).natDegree) := by
    exact_mod_cast shortDrop_fiber_card m t B₀ S S hS
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _b ∈ T, (3 : ℝ)^t := by
      refine sum_le_sum fun b hb => ?_
      have he := (mem_filter.mp hb).2
      simpa only [he, Finset.sdiff_self, prod_empty, sum_const, card_univ, degreeLT_card_three,
        nsmul_eq_mul, mul_one, Nat.cast_pow, Nat.cast_ofNat, norm_pow, Complex.norm_ofNat]
        using shortDrop_norm φ hφ hn w b.val
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hc (by positivity)

end Chowla02

/- ShortHolder -/
namespace Chowla02
open Finset

variable {X Y : Type*} [Fintype Y] [DecidableEq Y]

/-- The multiplicity of a residue among the selected inputs. -/
def shortMult (S : Finset X) (p : X → Y) (y : Y) : ℕ :=
  (S.filter fun x => p x = y).card

theorem shortMult_sum (S : Finset X) (p : X → Y) (F : Y → ℝ) :
    (∑ x ∈ S, F (p x)) = ∑ y, (shortMult S p y : ℝ) * F y := by
  rw [← sum_fiberwise' S p F]
  simp only [sum_const, nsmul_eq_mul, shortMult]

/-- First take the r-th moment on S, then group by the residue and use
Cauchy–Schwarz. No division by the sample size is required. -/
theorem shortHolder (S : Finset X) (p : X → Y) (F : Y → ℝ) (r : ℕ) (hr : 0 < r) :
    (∑ x ∈ S, |F (p x)|)^(2*r) ≤
      (S.card : ℝ)^(2*r-2) * (∑ y, (shortMult S p y : ℝ)^2) *
        ∑ y, |F y|^(2*r) := by
  have hj := pow_sum_le_card_mul_sum_pow
    (s := S) (f := fun x => |F (p x)|) (fun _ _ => abs_nonneg _) (r-1)
  rw [Nat.sub_add_cancel hr] at hj
  have hn : 0 ≤ ∑ x ∈ S, |F (p x)| := sum_nonneg fun _ _ => abs_nonneg _
  have hc := sum_mul_sq_le_sq_mul_sq univ (fun y => (shortMult S p y : ℝ))
    (fun y => |F y|^r)
  rw [Nat.mul_comm 2 r, pow_mul]
  refine (pow_le_pow_left₀ (pow_nonneg hn r) hj 2).trans ?_
  rw [mul_pow, ← pow_mul, show (r-1)*2 = r*2-2 by omega, mul_assoc,
    shortMult_sum S p (fun y => |F y|^r)]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg (Nat.cast_nonneg _) _)
  simpa only [pow_mul] using hc

/-- The second moment of the multiplicities counts ordered collisions. -/
theorem shortMult_collision (S : Finset X) (p : X → Y) :
    (∑ y, (shortMult S p y : ℝ)^2) =
      (((S ×ˢ S).filter fun z => p z.1 = p z.2).card : ℝ) := by
  have he : ∑ x ∈ S, shortMult S p (p x) =
      ((S ×ˢ S).filter fun z => p z.1 = p z.2).card := by
    rw [card_filter, sum_product]
    refine sum_congr rfl fun x _ => ?_
    rw [shortMult, card_filter]
    exact sum_congr rfl fun _ _ => if_congr eq_comm rfl rfl
  rw [← he, Nat.cast_sum, shortMult_sum S p (fun y => (shortMult S p y : ℝ))]
  simp only [sq]

theorem shortHolder_collision (S : Finset X) (p : X → Y) (F : Y → ℝ) (r : ℕ) (hr : 0 < r) :
    (∑ x ∈ S, |F (p x)|)^(2*r) ≤
      (S.card : ℝ)^(2*r-2) * (((S ×ˢ S).filter fun z => p z.1 = p z.2).card : ℝ) *
        ∑ y, |F y|^(2*r) := by
  rw [← shortMult_collision]
  exact shortHolder S p F r hr

end Chowla02

/- Local source credit: Chowla02, Task02Short.lean. The proof text is included here. -/
