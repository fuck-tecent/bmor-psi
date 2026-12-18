import Conjectures.TwinPrimes.F3ChowlaMacroscopic18deAndSingleRowFourBranches.BaseProgress
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Conjectures.TwinPrimes.F3ChowlaMacroscopic18deAndSingleRowFourBranches.BaseWeights
import Conjectures.TwinPrimes.F3ChowlaMacroscopic18deAndSingleRowFourBranches.BaseVariance
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/- Task02Short -/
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

/- Task02Collisions -/
/- ShortCombine -/
namespace Chowla02
open Polynomial Finset
open scoped Classical

/-- Actual polynomial pairs used by the short sum, with bad multipliers removed. -/
noncomputable def shortGoodPairs (m t : ℕ) [Fintype (V3 m)]
    (B₀ : Submodule (ZMod 3) (V3 (m-t))) [Fintype B₀] (S : Finset R3) :
    Finset (R3 × R3) :=
  ((univ : Finset (V3 m)) ×ˢ (univ \ shortBad m t B₀ S)).image
    fun z => (z.1.val,z.2.val.val)

theorem shortGoodPairs_sum (m t : ℕ) [Fintype (V3 m)]
    (B₀ : Submodule (ZMod 3) (V3 (m-t))) [Fintype B₀] (S : Finset R3)
    (G : R3 × R3 → ℝ) :
    (∑ z ∈ shortGoodPairs m t B₀ S, G z) =
      ∑ w : V3 m, ∑ b ∈ univ \ shortBad m t B₀ S, G (w.val,b.val.val) := by
  have hi : Function.Injective (fun z : V3 m × B₀ => (z.1.val,z.2.val.val)) := by
    intro z z' he
    exact Prod.ext (Subtype.ext (congrArg Prod.fst he))
      (Subtype.ext (Subtype.ext (congrArg Prod.snd he)))
  rw [shortGoodPairs, sum_image hi.injOn, sum_product]

theorem shortGoodPairs_card (m t : ℕ) [Fintype (V3 m)]
    (B₀ : Submodule (ZMod 3) (V3 (m-t))) [Fintype B₀] (S : Finset R3) :
    (shortGoodPairs m t B₀ S).card ≤ 3^m * Fintype.card B₀ := by
  refine card_image_le.trans ?_
  rw [card_product, card_univ, degreeLT_card_three]
  exact Nat.mul_le_mul_left _ (card_le_univ _)

variable {m t j : ℕ} [Fintype (V3 m)] [Fintype (V3 t)]
    (χ : AddChar (V3 m) ℂ) (B₀ : Submodule (ZMod 3) (V3 (m-t))) [Fintype B₀]
    (hB : ∀ b ∈ B₀, ∀ (a : V3 t) (x : V3 m), x.val = a.val*b.val → χ x = 1)
    (f : V3 m → ℂ) (hf : ∀ w, ‖f w‖ ≤ 1)
    {S : Finset R3} (hmt : 2*t ≤ m) (htj : t ≤ j) (hjm : j ≤ m-t)
    (hc : 3^(m-2*t) ≤ Fintype.card B₀) (hS : ∀ P ∈ S, P ≠ 0 ∧ j ≤ P.natDegree)
    {Y : Type*} [Fintype Y] [DecidableEq Y] (p : R3 × R3 → Y) (F : Y → ℝ)
    (hF : ∀ (w : V3 m) (b : B₀), b ∉ shortBad m t B₀ S →
      ‖∑ a : V3 t, f (w + shortMul m t a b.val)‖ ≤ |F (p (w.val,b.val.val))|)
    (r : ℕ) (hr : 0 < r)

include hB hf hmt htj hjm hc hS hF hr

/-- The positive part after removing the bad-multiplier error is bounded
by the actual collision count and the complete moment on Y. -/
theorem shortCombine :
    let T := shortGoodPairs m t B₀ S
    (max 0 ((3:ℝ)^t * Fintype.card B₀ * ‖∑ w : V3 m, χ w*f w‖ -
      (3:ℝ)^(m+2*t-j) * S.card * Fintype.card B₀))^(2*r) ≤
      (T.card:ℝ)^(2*r-2) * (((T ×ˢ T).filter fun z => p z.1 = p z.2).card:ℝ) *
        ∑ y, |F y|^(2*r) := by
  intro T
  refine le_trans ?_ (shortHolder_collision T p F r hr)
  apply pow_le_pow_left₀ (le_max_left _ _)
  apply max_le (sum_nonneg fun _ _ => abs_nonneg _)
  apply sub_le_iff_le_add.mpr
  refine (shortTriangle_counted χ B₀ hB f hf hmt htj hjm hc hS).trans (add_le_add ?_ le_rfl)
  unfold T
  rw [shortGoodPairs_sum]
  exact sum_le_sum fun w _ => sum_le_sum fun b hb => hF w b (mem_sdiff.mp hb).2

/-- Insert collision and moment estimates and take the 2r-th root.
The explicit error from discarded multipliers remains outside the root. -/
theorem shortCombine_bound {K M : ℝ}
    (hK : (((shortGoodPairs m t B₀ S ×ˢ shortGoodPairs m t B₀ S).filter
      fun z => p z.1 = p z.2).card : ℝ) ≤ K)
    (hM : (∑ y, |F y|^(2*r)) ≤ M) :
    (3:ℝ)^t * Fintype.card B₀ * ‖∑ w : V3 m, χ w*f w‖ ≤
      (((3:ℝ)^m * Fintype.card B₀)^(2*r-2) * K * M) ^ (((2*r : ℕ) : ℝ)⁻¹) +
        (3:ℝ)^(m+2*t-j) * S.card * Fintype.card B₀ := by
  have ht := shortCombine χ B₀ hB f hf hmt htj hjm hc hS p F hF r hr
  have hn : ((shortGoodPairs m t B₀ S).card:ℝ) ≤ (3:ℝ)^m * Fintype.card B₀ := by
    exact_mod_cast shortGoodPairs_card m t B₀ S
  have hK₀ : 0 ≤ K := (Nat.cast_nonneg _).trans hK
  have hm₀ : 0 ≤ ∑ y, |F y|^(2*r) := sum_nonneg fun _ _ => by positivity
  have hM₀ := hm₀.trans hM
  apply sub_le_iff_le_add.mp
  refine le_trans (le_max_right 0 _) ?_
  apply (Real.le_rpow_inv_iff_of_pos (le_max_left _ _) (by positivity) (by positivity)).mpr
  rw [Real.rpow_natCast]
  refine ht.trans (mul_le_mul ?_ hM hm₀ (by positivity))
  exact mul_le_mul (pow_le_pow_left₀ (by positivity) hn _) hK (by positivity) (by positivity)

end Chowla02

/- ShortRatio -/
namespace Chowla02
open Polynomial Finset
open scoped Classical

variable {ι : Type} [Fintype ι] {b : R3}

section Local
variable {P : R3} [Fact (Irreducible P)] [Fintype (AdjoinRoot P)]
  [DecidableEq (AdjoinRoot P)]

/-- Only the multiplier must be a unit. This identity still holds if a
shifted argument vanishes and its quadratic character is zero. -/
theorem shortRatio_term (hb : AdjoinRoot.mk P b ≠ 0) (w a c : R3) :
    quadraticChar (AdjoinRoot P) (AdjoinRoot.mk P (w + a*b + c)) =
      quadraticChar (AdjoinRoot P) (AdjoinRoot.mk P b) *
        quadraticChar (AdjoinRoot P)
          (AdjoinRoot.mk P (w+c) / AdjoinRoot.mk P b + AdjoinRoot.mk P a) := by
  rw [← map_mul, mul_add, mul_div_cancel₀ _ hb]
  apply congrArg (quadraticChar (AdjoinRoot P))
  rw [map_add, map_add, map_mul, map_add]
  ring

theorem shortRatio_single (hb : AdjoinRoot.mk P b ≠ 0) (c : ι → R3) (w a : R3) :
    (∏ j, quadraticChar (AdjoinRoot P) (AdjoinRoot.mk P (w + a*b + c j))) =
      quadraticChar (AdjoinRoot P) (AdjoinRoot.mk P b) ^ Fintype.card ι *
        ∏ j, quadraticChar (AdjoinRoot P)
          (AdjoinRoot.mk P (w+c j) / AdjoinRoot.mk P b + AdjoinRoot.mk P a) := by
  simp only [shortRatio_term hb w a, prod_mul_distrib, prod_const, card_univ]

theorem shortRatio_single_real (hb : AdjoinRoot.mk P b ≠ 0) (c : ι → R3) (w a : R3) :
    (∏ j, (quadraticChar (AdjoinRoot P) (AdjoinRoot.mk P (w + a*b + c j)) : ℝ)) =
      (quadraticChar (AdjoinRoot P) (AdjoinRoot.mk P b) : ℝ) ^ Fintype.card ι *
        ∏ j, (quadraticChar (AdjoinRoot P)
          (AdjoinRoot.mk P (w+c j) / AdjoinRoot.mk P b + AdjoinRoot.mk P a) : ℝ) := by
  simpa only [Int.cast_prod, Int.cast_mul, Int.cast_pow] using
    congrArg (fun x : ℤ => (x : ℝ)) (shortRatio_single hb c w a)

theorem shortRatio_unit (hb : AdjoinRoot.mk P b ≠ 0) (n : ℕ) :
    |(quadraticChar (AdjoinRoot P) (AdjoinRoot.mk P b) : ℝ) ^ n| = 1 := by
  rw [abs_pow]
  rcases quadraticChar_dichotomy hb with h | h <;> simp [h]

end Local

section Product
variable (S : Finset R3) [∀ P : S, Fact (Irreducible P.val)]
  [∀ P : S, Fintype (AdjoinRoot P.val)] [∀ P : S, DecidableEq (AdjoinRoot P.val)]

/-- The primes are indexed by the subtype of S, so their residue fields
can be used as the dependent family of fields in the moment estimate. -/
theorem shortRatio_prod (hb : ∀ P : S, AdjoinRoot.mk P.val b ≠ 0)
    (c : ι → R3) (w a : R3) :
    (∏ P : S, ∏ j, (quadraticChar (AdjoinRoot P.val)
      (AdjoinRoot.mk P.val (w + a*b + c j)) : ℝ)) =
      (∏ P : S, (quadraticChar (AdjoinRoot P.val) (AdjoinRoot.mk P.val b) : ℝ) ^
        Fintype.card ι) *
      ∏ P : S, ∏ j, (quadraticChar (AdjoinRoot P.val)
        (AdjoinRoot.mk P.val (w+c j) / AdjoinRoot.mk P.val b + AdjoinRoot.mk P.val a) : ℝ) := by
  rw [← prod_mul_distrib]
  exact prod_congr rfl fun P _ => shortRatio_single_real (hb P) c w a

/-- The factor depending on b is independent of every a in the short box
and has absolute value one, even for an empty index or prime set. -/
theorem shortRatio_abs_sum (hb : ∀ P : S, AdjoinRoot.mk P.val b ≠ 0)
    (c : ι → R3) (w : R3) (t : ℕ) :
    |∑ a ∈ basisBox t, ∏ P : S, ∏ j, (quadraticChar (AdjoinRoot P.val)
      (AdjoinRoot.mk P.val (w + a*b + c j)) : ℝ)| =
    |∑ a ∈ basisBox t, ∏ P : S, ∏ j, (quadraticChar (AdjoinRoot P.val)
      (AdjoinRoot.mk P.val (w+c j) / AdjoinRoot.mk P.val b + AdjoinRoot.mk P.val a) : ℝ)| := by
  simp_rw [shortRatio_prod S hb c w]
  rw [← mul_sum, abs_mul, Finset.abs_prod, prod_eq_one (fun P _ => shortRatio_unit (hb P) _),
    one_mul]

/-- Normalized short average in the order x i + (φ a i + s i j) used
by the complete shifted moment bound. -/
theorem shortRatio_moment (hb : ∀ P : S, AdjoinRoot.mk P.val b ≠ 0)
    (c : ι → R3) (w : R3) (t : ℕ) [Fintype (V3 t)] :
    |((3 : ℝ)^t)⁻¹ * ∑ a ∈ basisBox t, ∏ P : S, ∏ j, (quadraticChar (AdjoinRoot P.val)
      (AdjoinRoot.mk P.val (w + a*b + c j)) : ℝ)| =
    |(Fintype.card (V3 t) : ℝ)⁻¹ * ∑ a : V3 t, ∏ P : S, ∏ j, (quadraticChar (AdjoinRoot P.val)
      (AdjoinRoot.mk P.val w / AdjoinRoot.mk P.val b +
        (AdjoinRoot.mk P.val a.val + AdjoinRoot.mk P.val (c j) / AdjoinRoot.mk P.val b)) : ℝ)| := by
  rw [abs_mul, shortRatio_abs_sum S hb c w t, basisBox_sum, abs_mul,
    degreeLT_card_three, Nat.cast_pow, Nat.cast_ofNat]
  congr 2
  refine sum_congr rfl fun a _ => prod_congr rfl fun P _ => prod_congr rfl fun j _ => ?_
  rw [map_add (AdjoinRoot.mk P.val) w (c j), add_div, add_assoc]
  rw [add_comm (_ / _) (AdjoinRoot.mk P.val a.val)]

end Product
end Chowla02

/- ShortCRT -/
namespace Chowla02
open Polynomial Finset
open scoped Classical

variable {S T : Finset R3} {n K : ℕ}

/-- Any consistent tuple of residues cuts out a single class modulo the
whole product. This includes the empty product and a box of length zero. -/
theorem shortCRT_fiber (hS : ∀ P ∈ S, P.Monic ∧ Irreducible P)
    (hT : T ⊆ basisBox n) (a : S → R3) :
    (T.filter fun b => ∀ P : S, P.val ∣ b-a P).card ≤
      3^(n-(∏ P ∈ S, P).natDegree) := by
  let R := ∏ P ∈ S, P
  have hr : R.Monic := monic_prod_of_monic _ _ fun P hp => (hS P hp).1
  rcases (T.filter fun b => ∀ P : S, P.val ∣ b-a P).eq_empty_or_nonempty with he | ⟨x,hx⟩
  · rw [he, card_empty]
    exact Nat.zero_le _
  refine (card_le_card ?_).trans (countFiber hr.ne_zero n x)
  intro b hb
  obtain ⟨hbt,hd⟩ := mem_filter.mp hb
  refine mem_filter.mpr ⟨hT hbt, varShared_prod_dvd hS ?_⟩
  intro P hp
  have hsub := dvd_sub (hd ⟨P,hp⟩) ((mem_filter.mp hx).2 ⟨P,hp⟩)
  rwa [sub_sub_sub_cancel_right] at hsub

/-- The list of residue representatives may vary independently at each prime. -/
theorem shortCRT_finset (hS : ∀ P ∈ S, P.Monic ∧ Irreducible P)
    (hT : T ⊆ basisBox n) (A : R3 → Finset R3) (hA : ∀ P ∈ S, (A P).card ≤ K)
    (ha : ∀ P ∈ S, ∀ b ∈ T, ∃ a ∈ A P, P ∣ b-a) :
    T.card ≤ K^S.card * 3^(n-(∏ P ∈ S, P).natDegree) := by
  let C : Finset (S → R3) := Fintype.piFinset (fun P : S => A P.val)
  let D (a : S → R3) := T.filter fun b => ∀ P : S, P.val ∣ b-a P
  have hsub : T ⊆ C.biUnion D := by
    intro b hb
    have hx (P : S) : ∃ a ∈ A P.val, P.val ∣ b-a := ha P.val P.property b hb
    let a (P : S) := Classical.choose (hx P)
    have he (P : S) : a P ∈ A P.val ∧ P.val ∣ b-a P := Classical.choose_spec (hx P)
    exact mem_biUnion.mpr ⟨a, Fintype.mem_piFinset.mpr (fun P => (he P).1),
      mem_filter.mpr ⟨hb, fun P => (he P).2⟩⟩
  have hc : C.card ≤ K^S.card := by
    unfold C
    rw [Fintype.card_piFinset]
    exact (prod_le_pow_card _ _ K fun P _ => hA P.val P.property).trans_eq
      (by rw [card_univ, Fintype.card_coe])
  exact (card_le_card hsub).trans ((card_biUnion_le_card_mul C D _
    (fun a _ => shortCRT_fiber hS hT a)).trans (Nat.mul_le_mul_right _ hc))

theorem shortCRT {ι : Type*} [Fintype ι] (hS : ∀ P ∈ S, P.Monic ∧ Irreducible P)
    (hT : T ⊆ basisBox n) (a : R3 → ι → R3)
    (ha : ∀ P ∈ S, ∀ b ∈ T, ∃ i : ι, P ∣ b-a P i) :
    T.card ≤ Fintype.card ι ^ S.card * 3^(n-(∏ P ∈ S, P).natDegree) := by
  refine shortCRT_finset hS hT (fun P => univ.image (a P)) (fun P _ => ?_) ?_
  · exact card_image_le.trans_eq card_univ
  intro P hp b hb
  obtain ⟨i,hi⟩ := ha P hp b hb
  exact ⟨a P i, mem_image_of_mem (a P) (mem_univ i), hi⟩

theorem shortCRT_nonzero {R : R3} (hR : R ≠ 0) (n : ℕ) (x : R3) :
    ((basisBox n).filter fun U => U ≠ 0 ∧ R ∣ U-x).card ≤ 3^(n-R.natDegree) := by
  refine (card_le_card ?_).trans (countFiber hR n x)
  intro U hu
  obtain ⟨hm,_,hd⟩ := mem_filter.mp hu
  exact mem_filter.mpr ⟨hm,hd⟩

end Chowla02

/- ShortLock -/
namespace Chowla02
open Polynomial Finset
open scoped Classical

variable {ι : Type*} {P b u v : R3} {t : ℕ}

/-- Reduction is injective on the short box, including the endpoint t = deg P. -/
theorem shortLock_diff (hP : P.Monic) (ht : t ≤ P.natDegree)
    {x y : R3} (hx : x ∈ basisBox t) (hy : y ∈ basisBox t) (hne : x ≠ y) :
    ¬ P ∣ x - y := by
  intro hd
  have hx' : x ∈ V3 t := mem_degreeLT.mpr ((basisBox_mem t x).mp hx)
  have hy' : y ∈ V3 t := mem_degreeLT.mpr ((basisBox_mem t y).mp hy)
  have hn := sub_ne_zero.mpr hne
  have hlo := hP.natDegree_le_of_dvd hn hd
  have hhi : (x-y).natDegree < t :=
    (natDegree_lt_iff_degree_lt hn).mpr (mem_degreeLT.mp ((V3 t).sub_mem hx' hy'))
  omega

/-- Each ordered pair of distinct labels determines exactly one residue
class of multipliers. The table is chosen before the multiplier. -/
theorem shortLock_iff (hP : P.Monic) (hi : Irreducible P) (ht : t ≤ P.natDegree)
    (a : ι → R3) (ha : ∀ i, a i ∈ basisBox t) (u v : R3) :
    ∃ A : ι × ι → R3, ∀ i j, a i ≠ a j → ∀ b : R3,
      P ∣ (a i-a j)*b - (v-u) ↔ P ∣ b - A (i,j) := by
  let _ : Fact (Irreducible P) := ⟨hi⟩
  let φ := AdjoinRoot.mk P
  have hpre (k : ι × ι) : ∃ x : R3, φ x = φ (v-u) / φ (a k.1-a k.2) :=
    AdjoinRoot.mk_surjective _
  choose A hA using hpre
  refine ⟨A, ?_⟩
  intro i j hn b
  have hne : φ (a i-a j) ≠ 0 := fun h =>
    shortLock_diff hP ht (ha i) (ha j) hn (AdjoinRoot.mk_eq_zero.mp h)
  rw [← AdjoinRoot.mk_eq_mk, ← AdjoinRoot.mk_eq_mk]
  change φ ((a i - a j)*b) = φ (v-u) ↔ φ b = φ (A (i,j))
  rw [hA, map_mul, eq_div_iff hne, mul_comm]

theorem shortLock (hP : P.Monic) (hi : Irreducible P) (ht : t ≤ P.natDegree)
    (a : ι → R3) (ha : ∀ i, a i ∈ basisBox t) (u v : R3) :
    ∃ A : ι × ι → R3, ∀ b : R3,
      (∃ i j, a i ≠ a j ∧ P ∣ (a i-a j)*b - (v-u)) → ∃ k, P ∣ b - A k := by
  obtain ⟨A, hA⟩ := shortLock_iff hP hi ht a ha u v
  refine ⟨A, ?_⟩
  rintro b ⟨i, j, hn, hd⟩
  exact ⟨(i,j), (hA i j hn b).mp hd⟩

/-- The two columns of root labels. Negating every label preserves
coincidences, so the signs of the roots are immaterial. -/
noncomputable def shortLockRoot (P b u v : R3) (a : ι → R3) (s : ι × Bool) :
    AdjoinRoot P :=
  AdjoinRoot.mk P (a s.1 * b + if s.2 then v else u)

/-- Without a cross-column collision, the fiber of the first column at i
is the copy of the entire multiplicity class of a i in that column. -/
theorem shortLock_fiber (hP : P.Monic) (hi : Irreducible P) (ht : t ≤ P.natDegree)
    (a : ι → R3) (ha : ∀ i, a i ∈ basisBox t)
    (hb : ¬ P ∣ b) (huv : ¬ P ∣ v-u)
    (hn : ¬ ∃ i j, a i ≠ a j ∧ P ∣ (a i-a j)*b - (v-u)) (i : ι) (s : ι × Bool) :
    shortLockRoot P b u v a s = shortLockRoot P b u v a (i,false) ↔
      a s.1 = a i ∧ s.2 = false := by
  rcases s with ⟨j, _ | _⟩
  · change AdjoinRoot.mk P (a j*b+u) = AdjoinRoot.mk P (a i*b+u) ↔ a j = a i ∧ false = false
    rw [AdjoinRoot.mk_eq_mk, add_sub_add_right_eq_sub, ← sub_mul,
      (hi.coprime_iff_not_dvd.mpr hb).dvd_mul_right_iff, and_iff_left rfl]
    constructor
    · exact fun hd => by_contra fun he => shortLock_diff hP ht (ha j) (ha i) he hd
    · intro he
      rw [he, sub_self]
      exact dvd_zero _
  · constructor
    · intro he
      have hd : P ∣ a i*b+u - (a j*b+v) := AdjoinRoot.mk_eq_mk.mp he.symm
      rw [show a i*b+u - (a j*b+v) = (a i-a j)*b - (v-u) by ring] at hd
      have hne : a i ≠ a j := by
        intro hh
        rw [hh, sub_self, zero_mul, zero_sub, dvd_neg] at hd
        exact huv hd
      exact (hn ⟨i, j, hne, hd⟩).elim
    · exact fun h => Bool.noConfusion h.2

/-- A singleton label forces a cross-column collision if every position
has another position with the same residue. -/
theorem shortLock_unique (hP : P.Monic) (hi : Irreducible P) (ht : t ≤ P.natDegree)
    (a : ι → R3) (ha : ∀ i, a i ∈ basisBox t) (hb : ¬ P ∣ b) (huv : ¬ P ∣ v-u)
    (hu : ∃ i, ∀ j, a i = a j → i = j)
    (hp : ∀ s, ∃ s', s ≠ s' ∧ shortLockRoot P b u v a s = shortLockRoot P b u v a s') :
    ∃ i j, a i ≠ a j ∧ P ∣ (a i-a j)*b - (v-u) := by
  by_contra hn
  obtain ⟨i, hi'⟩ := hu
  obtain ⟨s, hs, he⟩ := hp (i,false)
  obtain ⟨h₁, h₂⟩ := (shortLock_fiber hP hi ht a ha hb huv hn i s).mp he.symm
  exact hs (Prod.ext (hi' s.1 h₁.symm) h₂.symm)

/-- Under the even multiplicities from the complete moment, a single odd
multiplicity in the input tuple suffices. -/
theorem shortLock_odd [Fintype ι] (hP : P.Monic) (hi : Irreducible P)
    (ht : t ≤ P.natDegree) (a : ι → R3) (ha : ∀ i, a i ∈ basisBox t)
    (hb : ¬ P ∣ b) (huv : ¬ P ∣ v-u)
    (ho : ∃ i, Odd ((univ.filter fun j => a j = a i).card))
    (hp : ∀ y : AdjoinRoot P, Even ((univ.filter fun s => shortLockRoot P b u v a s = y).card)) :
    ∃ i j, a i ≠ a j ∧ P ∣ (a i-a j)*b - (v-u) := by
  by_contra hn
  obtain ⟨i, hodd⟩ := ho
  have he : (univ.filter fun j => a j = a i).card =
      (univ.filter fun s => shortLockRoot P b u v a s = shortLockRoot P b u v a (i,false)).card := by
    refine card_bij (fun j _ => (j,false)) ?_ ?_ ?_
    · intro j hj
      exact mem_filter.mpr ⟨mem_univ _, (shortLock_fiber hP hi ht a ha hb huv hn i _).mpr
        ⟨(mem_filter.mp hj).2, rfl⟩⟩
    · exact fun _ _ _ _ heq => congrArg Prod.fst heq
    · intro s hs
      obtain ⟨h₁, h₂⟩ := (shortLock_fiber hP hi ht a ha hb huv hn i s).mp (mem_filter.mp hs).2
      exact ⟨s.1, mem_filter.mpr ⟨mem_univ _,h₁⟩, Prod.ext rfl h₂.symm⟩
  rw [he] at hodd
  obtain ⟨k, hk⟩ := hodd
  obtain ⟨l, hl⟩ := hp (shortLockRoot P b u v a (i,false))
  omega

/-- A single table of at most |ι|² classes covers all multipliers for which
the normalized two-shift grid in the moment calculation has even fibers. -/
theorem shortLock_ratio [Fintype ι] [Fact (Irreducible P)]
    (hP : P.Monic) (ht : t ≤ P.natDegree) (a : ι → R3) (ha : ∀ i, a i ∈ basisBox t)
    (u v : R3) (huv : ¬ P ∣ v-u)
    (ho : ∃ i, Odd ((univ.filter fun j => a j = a i).card)) :
    ∃ A : ι × ι → R3, ∀ b : R3, ¬ P ∣ b →
      (∀ y : AdjoinRoot P, Even ((univ.filter fun s : ι × Bool =>
        AdjoinRoot.mk P (a s.1) + AdjoinRoot.mk P (if s.2 then v else u) /
          AdjoinRoot.mk P b = y).card)) →
      ∃ k, P ∣ b - A k := by
  have hi : Irreducible P := Fact.out
  obtain ⟨A, hA⟩ := shortLock hP hi ht a ha u v
  refine ⟨A, ?_⟩
  intro b hb hp
  apply hA b
  apply shortLock_odd hP hi ht a ha hb huv ho
  intro y
  have hn : AdjoinRoot.mk P b ≠ 0 := fun h => hb (AdjoinRoot.mk_eq_zero.mp h)
  have he (s : ι × Bool) : AdjoinRoot.mk P (a s.1) +
      AdjoinRoot.mk P (if s.2 then v else u) / AdjoinRoot.mk P b = y / AdjoinRoot.mk P b ↔
      shortLockRoot P b u v a s = y := by
    rw [eq_div_iff hn, add_mul, div_mul_cancel₀ _ hn, shortLockRoot, map_add, map_mul]
  simpa only [he] using hp (y / AdjoinRoot.mk P b)

end Chowla02

/- ShortAnchor -/
namespace Chowla02
open Polynomial Finset
open scoped Classical

variable {ι : Type*} [Fintype ι] {P b u v : R3} {t : ℕ}

/-- With no restriction on the shift difference, the first column at the
chosen odd label must meet the second column at least once. -/
theorem shortAnchor_cross (hP : P.Monic) (hi : Irreducible P)
    (ht : t ≤ P.natDegree) (a : ι → R3) (ha : ∀ i, a i ∈ basisBox t)
    (hb : ¬ P ∣ b) (i : ι) (ho : Odd ((univ.filter fun j => a j = a i).card))
    (hp : ∀ y : AdjoinRoot P, Even ((univ.filter fun s => shortLockRoot P b u v a s = y).card)) :
    ∃ j, P ∣ (a i-a j)*b - (v-u) := by
  by_contra hn
  let y := shortLockRoot P b u v a (i,false)
  have he : (univ.filter fun j => a j = a i).card =
      (univ.filter fun s => shortLockRoot P b u v a s = y).card := by
    refine card_bij (fun j _ => (j,false)) ?_ ?_ ?_
    · intro j hj
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      change AdjoinRoot.mk P (a j*b+u) = AdjoinRoot.mk P (a i*b+u)
      rw [(mem_filter.mp hj).2]
    · exact fun _ _ _ _ heq => congrArg Prod.fst heq
    · rintro ⟨j, _ | _⟩ hs
      · have hd : P ∣ a j*b+u - (a i*b+u) := AdjoinRoot.mk_eq_mk.mp (mem_filter.mp hs).2
        rw [add_sub_add_right_eq_sub, ← sub_mul,
          (hi.coprime_iff_not_dvd.mpr hb).dvd_mul_right_iff] at hd
        have hji : a j = a i := by_contra fun he => shortLock_diff hP ht (ha j) (ha i) he hd
        exact ⟨j, mem_filter.mpr ⟨mem_univ _, hji⟩, rfl⟩
      · have hd : P ∣ a i*b+u - (a j*b+v) := AdjoinRoot.mk_eq_mk.mp (mem_filter.mp hs).2.symm
        rw [show a i*b+u - (a j*b+v) = (a i-a j)*b - (v-u) by ring] at hd
        exact (hn ⟨j,hd⟩).elim
  obtain ⟨k,hk⟩ := ho
  obtain ⟨l,hl⟩ := hp y
  omega

/-- Fix the same odd label i at every prime. Separation of the shifts
rules out every j carrying the label a i, in particular j = i. -/
theorem shortAnchor_odd (hP : P.Monic) (hi : Irreducible P)
    (ht : t ≤ P.natDegree) (a : ι → R3) (ha : ∀ i, a i ∈ basisBox t)
    (hb : ¬ P ∣ b) (huv : ¬ P ∣ v-u) (i : ι)
    (ho : Odd ((univ.filter fun j => a j = a i).card))
    (hp : ∀ y : AdjoinRoot P, Even ((univ.filter fun s => shortLockRoot P b u v a s = y).card)) :
    ∃ j, a i ≠ a j ∧ P ∣ (a i-a j)*b - (v-u) := by
  obtain ⟨j, hd⟩ := shortAnchor_cross hP hi ht a ha hb i ho hp
  refine ⟨j, ?_, hd⟩
  intro he
  rw [he, sub_self, zero_mul, zero_sub, dvd_neg] at hd
  exact huv hd

/-- Only the other indices are needed in the local table. -/
theorem shortAnchor_classes (hP : P.Monic) (hi : Irreducible P)
    (ht : t ≤ P.natDegree) (a : ι → R3) (ha : ∀ i, a i ∈ basisBox t)
    (u v : R3) (huv : ¬ P ∣ v-u) (i : ι)
    (ho : Odd ((univ.filter fun j => a j = a i).card)) :
    ∃ C : Finset R3, C.card ≤ Fintype.card ι - 1 ∧ ∀ b : R3, ¬ P ∣ b →
      (∀ y : AdjoinRoot P, Even ((univ.filter fun s => shortLockRoot P b u v a s = y).card)) →
      ∃ c ∈ C, P ∣ b-c := by
  obtain ⟨A, hA⟩ := shortLock_iff hP hi ht a ha u v
  refine ⟨(univ.erase i).image (fun j => A (i,j)), ?_, ?_⟩
  · exact card_image_le.trans (by rw [card_erase_of_mem (mem_univ i), card_univ])
  · intro b hb hp
    obtain ⟨j, hn, hd⟩ := shortAnchor_odd hP hi ht a ha hb huv i ho hp
    have hji : j ≠ i := fun h => hn (congrArg a h.symm)
    exact ⟨A (i,j), mem_image.mpr ⟨j,mem_erase.mpr ⟨hji,mem_univ _⟩,rfl⟩, (hA i j hn b).mp hd⟩

end Chowla02

/- ShortCost -/
namespace Chowla02
open Finset Polynomial
open scoped Classical

variable {n d t K B A : ℕ}

theorem shortCRT_small (h : A ≤ K * 3^(n-d)) (hB : 3^(n-t) ≤ B)
    (ht : 2*t ≤ d) (hd : d ≤ n) :
    A^2 * 3^d ≤ K^2 * B^2 := by
  refine (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h 2)).trans ?_
  rw [mul_pow, mul_assoc, ← pow_mul, ← pow_add]
  apply Nat.mul_le_mul_left
  refine le_trans ?_ (Nat.pow_le_pow_left hB 2)
  rw [← pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  omega

theorem shortCRT_large (h : A ≤ K * 3^(n-d)) (hB : 3^(n-t) ≤ B) (hd : n ≤ d) :
    A * 3^(n-t) ≤ K * B := by
  rw [Nat.sub_eq_zero_of_le hd, pow_zero, mul_one] at h
  exact Nat.mul_le_mul h hB

/-- This tail estimate is for one fixed tuple of labels. -/
theorem shortCRT_tail {S T : Finset R3} (bad : R3 → Finset R3)
    (h : ∀ b ∈ T, bad b ⊆ S)
    (hc : ∀ J ⊆ S, (T.filter fun b => J ⊆ bad b).card ≤
      K^J.card * 3^(n-(∏ P ∈ J,P).natDegree)) :
    (T.filter fun b => n ≤ (∏ P ∈ bad b,P).natDegree).card ≤
      (1+K)^S.card := by
  let C (J : Finset R3) := T.filter fun b => J ⊆ bad b
  let U := S.powerset.filter fun J => n ≤ (∏ P ∈ J,P).natDegree
  have hs : T.filter (fun b => n ≤ (∏ P ∈ bad b,P).natDegree) ⊆ U.biUnion C := by
    intro b hb
    obtain ⟨hb,hd⟩ := mem_filter.mp hb
    exact mem_biUnion.mpr ⟨bad b, mem_filter.mpr ⟨mem_powerset.mpr (h b hb),hd⟩,
      mem_filter.mpr ⟨hb,Subset.rfl⟩⟩
  have hh (J : Finset R3) (hJ : J ∈ U) : (C J).card ≤ K^J.card := by
    obtain ⟨hJ,hd⟩ := mem_filter.mp hJ
    have hl := hc J (mem_powerset.mp hJ)
    rwa [Nat.sub_eq_zero_of_le hd, pow_zero, mul_one] at hl
  refine (card_le_card hs).trans (card_biUnion_le.trans ((sum_le_sum hh).trans ?_))
  refine (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (by intros; omega)).trans_eq ?_
  simpa only [prod_const] using (Finset.prod_one_add (f := fun _ => K) S).symm

end Chowla02

/- ShortPaired -/
namespace Chowla02
open Finset Polynomial
open scoped Classical

variable {ι : Type*} [Fintype ι] {S T J : Finset R3} {t n : ℕ}

noncomputable def shortPaired (S : Finset R3) (a : ι → R3) (u v : R3 → R3)
    (b : R3) : Finset R3 :=
  S.filter fun P => ∀ y : AdjoinRoot P, Even
    ((univ.filter fun s => shortLockRoot P b (u P) (v P) a s = y).card)

variable (hS : ∀ P ∈ S, P.Monic ∧ Irreducible P ∧ t ≤ P.natDegree)
  (hT : T ⊆ basisBox n) (hb : ∀ b ∈ T, ∀ P ∈ S, ¬P ∣ b)
  (a : ι → R3) (ha : ∀ i, a i ∈ basisBox t)
  (u v : R3 → R3) (huv : ∀ P ∈ S, ¬ P ∣ v P-u P)
  (ho : ∃ i, Odd ((univ.filter fun j => a j = a i).card))
include hS hT hb ha huv ho

theorem shortPaired_bound (hj : J ⊆ S) :
    (T.filter fun b => J ⊆ shortPaired S a u v b).card ≤
      (Fintype.card ι - 1)^J.card * 3^(n-(∏ P ∈ J,P).natDegree) := by
  obtain ⟨i,hi⟩ := ho
  have ht (P : R3) (hp : P ∈ J) :=
    shortAnchor_classes (hS P (hj hp)).1 (hS P (hj hp)).2.1 (hS P (hj hp)).2.2
      a ha (u P) (v P) (huv P (hj hp)) i hi
  choose! A hA hB using ht
  refine shortCRT_finset (fun P hp => ⟨(hS P (hj hp)).1,(hS P (hj hp)).2.1⟩)
    ((filter_subset _ _).trans hT) A hA ?_
  intro P hp b h
  obtain ⟨hbt,hb'⟩ := mem_filter.mp h
  exact hB P hp b (hb b hbt P (hj hp)) (mem_filter.mp (hb' hp)).2

theorem shortPaired_tail :
    (T.filter fun b => n ≤ (∏ P ∈ shortPaired S a u v b,P).natDegree).card ≤
      (Fintype.card ι)^S.card := by
  have hr := shortCRT_tail (shortPaired S a u v) (fun _ _ => filter_subset _ _)
    (fun _ hj => shortPaired_bound hS hT hb a ha u v huv ho hj)
  have hp : 0 < Fintype.card ι := Fintype.card_pos_iff.mpr ⟨ho.choose⟩
  rwa [show 1 + (Fintype.card ι - 1) = Fintype.card ι by omega] at hr

theorem shortPaired_small {B : ℕ} (hj : J ⊆ S) (hB : 3^(n-t) ≤ B)
    (hd : 2*t ≤ (∏ P ∈ J,P).natDegree) (hl : (∏ P ∈ J,P).natDegree ≤ n) :
    (T.filter fun b => J ⊆ shortPaired S a u v b).card^2 * 3^(∏ P ∈ J,P).natDegree ≤
      ((Fintype.card ι - 1)^J.card)^2 * B^2 :=
  shortCRT_small (shortPaired_bound hS hT hb a ha u v huv ho hj) hB hd hl

end Chowla02

/- ShortInject -/
namespace Chowla02
open Finset Polynomial
open scoped Classical

noncomputable def shortCollisions (R c : R3) (T : Finset (R3 × R3)) :=
  (T ×ˢ T).filter fun z =>
    R ∣ z.1.2*(z.2.1-z.1.1) - (z.2.2-z.1.2)*(z.1.1+c)

noncomputable def shortReps (R c : R3) (m n : ℕ) (w v : R3) : Finset R3 :=
  (basisBox (m+n)).filter fun U => U ≠ 0 ∧ R ∣ U - v*(w+c)

noncomputable def shortDivs (n : ℕ) (U : R3) : Finset R3 :=
  (basisBox n).filter fun b => b ∣ U

variable {m n H D : ℕ} {R c : R3} {T : Finset (R3 × R3)} {B : Finset R3}

/-- Record the first base point, multiplier difference, nonzero product
and first multiplier. The last two recover the difference of base points. -/
noncomputable def shortCode (z : (R3 × R3) × (R3 × R3)) :=
  ((z.1.1,z.2.2-z.1.2),(z.1.2*(z.2.1-z.1.1),z.1.2))

theorem shortCode_injOn (R c : R3) (T : Finset (R3 × R3)) :
    Set.InjOn shortCode
      ↑((shortCollisions R c T).filter fun z => z.1.2*(z.2.1-z.1.1) ≠ 0) := by
  rintro ⟨⟨w,b⟩,z,d⟩ hx ⟨⟨w',b'⟩,z',d'⟩ _ he
  have hb : b ≠ 0 := left_ne_zero_of_mul (mem_filter.mp hx).2
  simp only [shortCode, Prod.mk.injEq] at he
  obtain ⟨⟨rfl,hd⟩,hz,rfl⟩ := he
  have he₁ := sub_left_inj.mp hd
  have he₂ := sub_left_inj.mp (mul_left_cancel₀ hb hz)
  rw [he₁,he₂]

theorem shortReps_mem {w z b d : R3} (hw : w ∈ V3 m) (hz : z ∈ V3 m)
    (hb : b ∈ V3 n) (he : R ∣ b*(z-w) - (d-b)*(w+c)) (hne : b*(z-w) ≠ 0) :
    b*(z-w) ∈ shortReps R c m n w (d-b) := by
  refine mem_filter.mpr ⟨(basisBox_mem _ _).mpr ?_,hne,he⟩
  have hb' := (natDegree_lt_iff_degree_lt (left_ne_zero_of_mul hne)).mpr (mem_degreeLT.mp hb)
  have hz' := (natDegree_lt_iff_degree_lt (right_ne_zero_of_mul hne)).mpr
    (mem_degreeLT.mp ((V3 m).sub_mem hz hw))
  exact (natDegree_lt_iff_degree_lt hne).mp (natDegree_mul_le.trans_lt (by omega))

/-- Count the nonzero-product part of the collision set by independently
bounding residue representatives and their admissible polynomial factors. -/
theorem shortInject (hT : ∀ p ∈ T, p.1 ∈ V3 m ∧ p.2 ∈ V3 n)
    (hB : ∀ p ∈ T, ∀ q ∈ T, q.2-p.2 ∈ B)
    (hH : ∀ w ∈ basisBox m, ∀ v ∈ B, (shortReps R c m n w v).card ≤ H)
    (hD : ∀ U ∈ basisBox (m+n), U ≠ 0 → (shortDivs n U).card ≤ D) :
    ((shortCollisions R c T).filter fun z => z.1.2*(z.2.1-z.1.1) ≠ 0).card ≤
      3^m * B.card * H * D := by
  let A := basisBox m ×ˢ B
  let L (s : R3 × R3) := (shortReps R c m n s.1 s.2).biUnion fun U =>
    ({U} : Finset R3) ×ˢ shortDivs n U
  let C := A.biUnion fun s => ({s} : Finset (R3 × R3)) ×ˢ L s
  have hL (s : R3 × R3) (hs : s ∈ A) : (L s).card ≤ H * D := by
    obtain ⟨hw,hv⟩ := mem_product.mp hs
    refine card_biUnion_le.trans ?_
    calc
      _ ≤ ∑ _U ∈ shortReps R c m n s.1 s.2, D := by
        refine sum_le_sum fun U hU => ?_
        obtain ⟨hm,hn,_⟩ := mem_filter.mp hU
        rw [card_product, card_singleton, one_mul]
        exact hD U hm hn
      _ ≤ _ := by
        rw [sum_const, Nat.nsmul_eq_mul]
        exact Nat.mul_le_mul_right D (hH s.1 hw s.2 hv)
  have hC : C.card ≤ 3^m * B.card * H * D := by
    refine card_biUnion_le.trans ?_
    calc
      _ ≤ ∑ _s ∈ A, H * D := by
        refine sum_le_sum fun s hs => ?_
        rw [card_product, card_singleton, one_mul]
        exact hL s hs
      _ = _ := by
        rw [sum_const, Nat.nsmul_eq_mul, show A = basisBox m ×ˢ B by rfl,
          card_product, basisBox_card, mul_assoc _ H D]
  refine le_trans (card_le_card_of_injOn shortCode ?_ (shortCode_injOn R c T)) hC
  rintro ⟨⟨w,b⟩,z,d⟩ hx
  obtain ⟨ht,hne⟩ := mem_filter.mp hx
  obtain ⟨hp,he⟩ := mem_filter.mp ht
  obtain ⟨hp₁,hp₂⟩ := mem_product.mp hp
  obtain ⟨hw,hb⟩ := hT _ hp₁
  have hz := (hT _ hp₂).1
  have hv := hB _ hp₁ _ hp₂
  have hU : b*(z-w) ∈ shortReps R c m n w (d-b) :=
    shortReps_mem (d := d) hw hz hb he hne
  have ha : (w,d-b) ∈ A := mem_product.mpr ⟨(basisBox_mem _ _).mpr (mem_degreeLT.mp hw),hv⟩
  have hu : b ∈ shortDivs n (b*(z-w)) :=
    mem_filter.mpr ⟨(basisBox_mem _ _).mpr (mem_degreeLT.mp hb),dvd_mul_right _ _⟩
  exact mem_biUnion.mpr ⟨(w,d-b),ha,mem_product.mpr
    ⟨mem_singleton_self _,mem_biUnion.mpr
      ⟨b*(z-w),hU,mem_product.mpr ⟨mem_singleton_self _,hu⟩⟩⟩⟩

end Chowla02

/- ShortZero -/
namespace Chowla02
open Finset Polynomial
open scoped Classical

variable {S : Finset R3} {m n : ℕ}

theorem shortZero_pairs (hS : ∀ P ∈ S, P.Monic ∧ Irreducible P)
    (hn : n ≤ m) (c : R3) :
    (((basisBox m) ×ˢ (basisBox n)).filter fun z =>
      (∏ P ∈ S, P) ∣ z.2*(z.1+c)).card ≤
      2^S.card * 3^(m + (n-(∏ P ∈ S, P).natDegree)) := by
  let D (J : Finset R3) := ∏ P ∈ J, P
  let C (J : Finset R3) :=
    ((basisBox m).filter fun w => D (S \ J) ∣ w - (-c)) ×ˢ
      ((basisBox n).filter fun v => D J ∣ v - 0)
  have hsub : (((basisBox m) ×ˢ (basisBox n)).filter fun z =>
      (∏ P ∈ S, P) ∣ z.2*(z.1+c)) ⊆ S.powerset.biUnion C := by
    intro z hz
    obtain ⟨hz,hd⟩ := mem_filter.mp hz
    obtain ⟨hw,hv⟩ := mem_product.mp hz
    let J := S.filter fun P => P ∣ z.2
    have hj : J ⊆ S := filter_subset _ _
    refine mem_biUnion.mpr ⟨J,mem_powerset.mpr hj,mem_product.mpr
      ⟨mem_filter.mpr ⟨hw,?_⟩,mem_filter.mpr ⟨hv,?_⟩⟩⟩
    · rw [sub_neg_eq_add]
      apply varShared_prod_dvd (fun P hp => hS P (mem_sdiff.mp hp).1)
      intro P hp
      obtain ⟨hP,hJ⟩ := mem_sdiff.mp hp
      have ha := (hS P hP).2.prime.dvd_or_dvd ((dvd_prod_of_mem (fun Q => Q) hP).trans hd)
      exact ha.resolve_left fun hh => hJ (mem_filter.mpr ⟨hP,hh⟩)
    · rw [sub_zero]
      exact varShared_prod_dvd (fun P hp => hS P (hj hp)) (fun _ hp => (mem_filter.mp hp).2)
  refine (card_le_card hsub).trans ?_
  rw [← card_powerset]
  refine card_biUnion_le_card_mul _ C _ ?_
  intro J hJ
  have hj := mem_powerset.mp hJ
  have hnz (I : Finset R3) (hi : I ⊆ S) : D I ≠ 0 :=
    (monic_prod_of_monic I (fun P => P) (fun P hp => (hS P (hi hp)).1)).ne_zero
  have hj' : S \ J ⊆ S := sdiff_subset
  have he : (∏ P ∈ S,P).natDegree = (D (S \ J)).natDegree + (D J).natDegree := by
    rw [← natDegree_mul (hnz _ hj') (hnz _ hj)]
    exact congrArg natDegree (prod_sdiff hj).symm
  unfold C
  rw [card_product]
  refine (Nat.mul_le_mul (countFiber (hnz _ hj') m (-c)) (countFiber (hnz _ hj) n 0)).trans ?_
  rw [← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  omega

end Chowla02

/- ShortCollision -/
namespace Chowla02
open Polynomial Finset
open scoped Classical

variable {m n D : ℕ} {S B : Finset R3} {T : Finset (R3 × R3)}

/-- For a zero product the base points agree because the first multiplier
is nonzero. The multiplier difference and first multiplier recover the other. -/
theorem shortCollision_zero (hS : ∀ P ∈ S, P.Monic ∧ Irreducible P)
    (hn : n ≤ m) (c : R3)
    (hT : ∀ p ∈ T, p.1 ∈ V3 m ∧ p.2 ∈ V3 n)
    (hb : ∀ p ∈ T, p.2 ∈ B ∧ p.2 ≠ 0) :
    ((shortCollisions (∏ P ∈ S, P) c T).filter fun z =>
      z.1.2*(z.2.1-z.1.1) = 0).card ≤
      2^S.card * 3^(m + (n-(∏ P ∈ S, P).natDegree)) * B.card := by
  let R := ∏ P ∈ S, P
  let Z := (shortCollisions R c T).filter fun z => z.1.2*(z.2.1-z.1.1) = 0
  let U := (basisBox m ×ˢ basisBox n).filter fun s => R ∣ s.2*(s.1+c)
  let code (z : (R3 × R3) × (R3 × R3)) := ((z.1.1,z.2.2-z.1.2),z.1.2)
  have he (z) (hz : z ∈ Z) : z.2.1 = z.1.1 := by
    obtain ⟨hp,hz'⟩ := mem_filter.mp hz
    have ht := (mem_product.mp (mem_filter.mp hp).1).1
    exact sub_eq_zero.mp ((mul_eq_zero.mp hz').resolve_left (hb z.1 ht).2)
  have hi : Set.InjOn code (↑Z : Set ((R3 × R3) × (R3 × R3))) := by
    intro u hu v hv heq
    simp only [code, Prod.mk.injEq] at heq
    obtain ⟨⟨hw,hd⟩,hb'⟩ := heq
    rw [hb'] at hd
    exact Prod.ext (Prod.ext hw hb')
      (Prod.ext ((he u hu).trans (hw.trans (he v hv).symm)) (sub_left_inj.mp hd))
  have hm : ∀ z ∈ Z, code z ∈ U ×ˢ B := by
    intro z hz
    obtain ⟨hp,hz'⟩ := mem_filter.mp hz
    obtain ⟨ht,hd⟩ := mem_filter.mp hp
    obtain ⟨hu,hv⟩ := mem_product.mp ht
    rw [hz',zero_sub,dvd_neg] at hd
    obtain ⟨hw,hb'⟩ := hT _ hu
    have hdiff := (V3 n).sub_mem (hT _ hv).2 hb'
    exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_product.mpr
      ⟨(basisBox_mem _ _).mpr (mem_degreeLT.mp hw),
        (basisBox_mem _ _).mpr (mem_degreeLT.mp hdiff)⟩,hd⟩,(hb _ hu).1⟩
  refine (card_le_card_of_injOn code hm hi).trans ?_
  rw [card_product]
  exact Nat.mul_le_mul_right _ (shortZero_pairs hS hn c)

/-- Add the zero-product bound to the representative and divisor count. -/
theorem shortCollision (hS : ∀ P ∈ S, P.Monic ∧ Irreducible P)
    (hn : n ≤ m) (c : R3)
    (hT : ∀ p ∈ T, p.1 ∈ V3 m ∧ p.2 ∈ V3 n)
    (hb : ∀ p ∈ T, p.2 ∈ B ∧ p.2 ≠ 0)
    (hB : ∀ p ∈ T, ∀ q ∈ T, q.2-p.2 ∈ B)
    (hD : ∀ U ∈ basisBox (m+n), U ≠ 0 → (shortDivs n U).card ≤ D) :
    (shortCollisions (∏ P ∈ S, P) c T).card ≤
      2^S.card * 3^(m + (n-(∏ P ∈ S, P).natDegree)) * B.card +
      3^m * B.card * 3^(m+n-(∏ P ∈ S, P).natDegree) * D := by
  let R := ∏ P ∈ S, P
  have hR : R ≠ 0 := prod_ne_zero_iff.mpr fun P hp => (hS P hp).1.ne_zero
  have hH : ∀ w ∈ basisBox m, ∀ v ∈ B,
      (shortReps R c m n w v).card ≤ 3^(m+n-R.natDegree) :=
    fun w _ v _ => shortCRT_nonzero hR (m+n) (v*(w+c))
  rw [← card_filter_add_card_filter_not
    (s := shortCollisions R c T) (fun z => z.1.2*(z.2.1-z.1.1) = 0)]
  exact Nat.add_le_add (shortCollision_zero hS hn c hT hb) (shortInject hT hB hH hD)

end Chowla02

/- Task02ShortBound -/
/- ShortDirect -/
namespace Chowla02
open Finset Polynomial
open scoped Classical

variable {m n D : ℕ} {R c w z v : R3} {T : Finset (R3 × R3)} {B : Finset R3}

/-- A scalar difference of two solutions is too short to contain R.
The modulus can be reducible and need not be squarefree. -/
theorem shortDirect_unique (hd : m+n ≤ R.natDegree)
    (hw : w ∈ V3 m) (hz : z ∈ V3 m) (hv : v ∈ V3 n) (hn : v ≠ 0)
    (hc : R ∣ v*(w+c)) (hc' : R ∣ v*(z+c)) : w = z := by
  have he := dvd_sub hc hc'
  rw [← mul_sub, add_sub_add_right_eq_sub] at he
  by_contra h
  have hs := sub_ne_zero.mpr h
  have hh := natDegree_le_of_dvd he (mul_ne_zero hn hs)
  have hx := (natDegree_lt_iff_degree_lt hs).mpr (mem_degreeLT.mp ((V3 m).sub_mem hw hz))
  have hy := (natDegree_lt_iff_degree_lt hn).mpr (mem_degreeLT.mp hv)
  rw [natDegree_mul hn hs] at hh
  omega

theorem shortDirect_zero (hd : m+n ≤ R.natDegree) (c : R3)
    (hT : ∀ p ∈ T, p.1 ∈ V3 m ∧ p.2 ∈ V3 n)
    (hb : ∀ p ∈ T, p.2 ∈ B ∧ p.2 ≠ 0) :
    ((shortCollisions R c T).filter fun z => z.1.2*(z.2.1-z.1.1) = 0).card ≤
      T.card + B.card^2 := by
  let U := (shortCollisions R c T).filter fun z => z.1.2*(z.2.1-z.1.1) = 0
  have hu (z) (hz : z ∈ U) : z.1 ∈ T ∧ z.2 ∈ T ∧ z.2.1 = z.1.1 ∧
      R ∣ (z.2.2-z.1.2)*(z.1.1+c) := by
    obtain ⟨hz,he⟩ := mem_filter.mp hz
    obtain ⟨hz,hc⟩ := mem_filter.mp hz
    obtain ⟨h₁,h₂⟩ := mem_product.mp hz
    rw [he,zero_sub,dvd_neg] at hc
    exact ⟨h₁,h₂,sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left (hb _ h₁).2),hc⟩
  rw [← card_filter_add_card_filter_not (s := U) (fun z => z.2.2 = z.1.2)]
  apply Nat.add_le_add
  · refine card_le_card_of_injOn Prod.fst (fun z hz => (hu z (mem_filter.mp hz).1).1) ?_
    intro x hx y hy h
    obtain ⟨hx,hex⟩ := mem_filter.mp hx
    obtain ⟨hy,hey⟩ := mem_filter.mp hy
    change x.1 = y.1 at h
    exact Prod.ext h (Prod.ext (by rw [(hu x hx).2.2.1, (hu y hy).2.2.1, h])
      (by rw [hex,hey,h]))
  · rw [sq, ← card_product]
    refine card_le_card_of_injOn (fun z => (z.1.2,z.2.2)) ?_ ?_
    · intro z hz
      obtain ⟨h₁,h₂,_⟩ := hu z (mem_filter.mp hz).1
      exact mem_product.mpr ⟨(hb _ h₁).1,(hb _ h₂).1⟩
    · intro x hx y hy h
      obtain ⟨hx,hn⟩ := mem_filter.mp hx
      obtain ⟨hx₁,hx₂,hex,hdx⟩ := hu x hx
      obtain ⟨hy₁,_,hey,hdy⟩ := hu y (mem_filter.mp hy).1
      obtain ⟨h₁,h₂⟩ := Prod.mk.inj h
      rw [← h₁,← h₂] at hdy
      have hw := shortDirect_unique hd (hT _ hx₁).1 (hT _ hy₁).1
        ((V3 n).sub_mem (hT _ hx₂).2 (hT _ hx₁).2) (sub_ne_zero.mpr hn) hdx hdy
      exact Prod.ext (Prod.ext hw h₁) (Prod.ext (by rw [hex,hey,hw]) h₂)

theorem shortDirect (hR : R ≠ 0) (hd : m+n ≤ R.natDegree) (c : R3)
    (hT : ∀ p ∈ T, p.1 ∈ V3 m ∧ p.2 ∈ V3 n)
    (hb : ∀ p ∈ T, p.2 ∈ B ∧ p.2 ≠ 0)
    (hB : ∀ p ∈ T, ∀ q ∈ T, q.2-p.2 ∈ B)
    (hD : ∀ U ∈ basisBox (m+n), U ≠ 0 → (shortDivs n U).card ≤ D) :
    (shortCollisions R c T).card ≤ T.card + B.card^2 + 3^m * B.card * D := by
  have hH (w : R3) (_ : w ∈ basisBox m) (v : R3) (_ : v ∈ B) :
      (shortReps R c m n w v).card ≤ 1 := by
    simpa only [shortReps, Nat.sub_eq_zero_of_le hd, pow_zero] using shortCRT_nonzero hR (m+n) (v*(w+c))
  rw [← card_filter_add_card_filter_not (s := shortCollisions R c T)
    (fun z => z.1.2*(z.2.1-z.1.1) = 0)]
  refine Nat.add_le_add (shortDirect_zero hd c hT hb) ?_
  simpa only [mul_one] using shortInject hT hB hH hD

end Chowla02

/- ShortGood -/
namespace Chowla02
open Polynomial Finset
open scoped Classical

variable {m t D : ℕ} [Fintype (V3 m)] {B₀ : Submodule (ZMod 3) (V3 (m-t))}
    [Fintype B₀] {S : Finset R3}

/-- Every good multiplier is nonzero modulo every retained prime. -/
theorem shortGood_unit (p : R3 × R3) (hp : p ∈ shortGoodPairs m t B₀ S)
    (P : R3) (hP : P ∈ S) : ¬ P ∣ p.2 := by
  obtain ⟨⟨w,b⟩,ht,rfl⟩ := mem_image.mp hp
  have hb : b ∉ shortBad m t B₀ S := (mem_sdiff.mp (mem_product.mp ht).2).2
  exact fun hd => hb (mem_filter.mpr ⟨mem_univ _,P,hP,hd⟩)

theorem shortGood_coprime (hS : ∀ P ∈ S, Irreducible P)
    (p : R3 × R3) (hp : p ∈ shortGoodPairs m t B₀ S) :
    IsCoprime (∏ P ∈ S, P) p.2 :=
  IsCoprime.prod_left fun P hP =>
    (hS P hP).coprime_iff_not_dvd.mpr (shortGood_unit p hp P hP)

/-- Forgetting the subtype keeps the subspace cardinality. Its polynomial
image still contains all differences of good multipliers. -/
theorem shortGood_data (m t : ℕ) [Fintype (V3 m)]
    (B₀ : Submodule (ZMod 3) (V3 (m-t))) [Fintype B₀] (hne : S.Nonempty) :
    let T := shortGoodPairs m t B₀ S
    ∃ B : Finset R3, B.card = Fintype.card B₀ ∧
      (∀ p ∈ T, p.2 ∈ B ∧ p.2 ≠ 0) ∧ (∀ p ∈ T, ∀ q ∈ T, q.2-p.2 ∈ B) := by
  let B := univ.image (fun b : B₀ => b.val.val)
  have hc : B.card = Fintype.card B₀ := by
    have hi : Function.Injective (fun b : B₀ => b.val.val) :=
      fun _ _ h => Subtype.ext (Subtype.ext h)
    unfold B
    rw [card_image_of_injective _ hi, card_univ]
  have hb (p : R3 × R3) (hp : p ∈ shortGoodPairs m t B₀ S) :
      p.2 ∈ B ∧ p.2 ≠ 0 := by
    obtain ⟨P,hP⟩ := hne
    have hh := shortGood_unit p hp P hP
    refine ⟨?_,fun he => hh (by rw [he]; exact dvd_zero _)⟩
    obtain ⟨⟨w,b⟩,_,rfl⟩ := mem_image.mp hp
    exact mem_image.mpr ⟨b,mem_univ _,rfl⟩
  have hB (p : R3 × R3) (hp : p ∈ shortGoodPairs m t B₀ S)
      (q : R3 × R3) (hq : q ∈ shortGoodPairs m t B₀ S) : q.2-p.2 ∈ B := by
    obtain ⟨b,_,eb⟩ := mem_image.mp (hb p hp).1
    obtain ⟨d,_,ed⟩ := mem_image.mp (hb q hq).1
    rw [← eb, ← ed]
    exact mem_image.mpr ⟨d-b,mem_univ _,rfl⟩
  exact ⟨B,hc,hb,hB⟩

theorem shortGood_collision (m t : ℕ) [Fintype (V3 m)]
    (B₀ : Submodule (ZMod 3) (V3 (m-t))) [Fintype B₀]
    (hS : ∀ P ∈ S, P.Monic ∧ Irreducible P) (hne : S.Nonempty) (c : R3)
    (hD : ∀ U ∈ basisBox (m+(m-t)), U ≠ 0 → (shortDivs (m-t) U).card ≤ D) :
    (shortCollisions (∏ P ∈ S, P) c (shortGoodPairs m t B₀ S)).card ≤
      2^S.card * 3^(m + (m-t-(∏ P ∈ S, P).natDegree)) * Fintype.card B₀ +
      3^m * Fintype.card B₀ * 3^(m+(m-t)-(∏ P ∈ S, P).natDegree) * D := by
  obtain ⟨B,hc,hb,hB⟩ := shortGood_data m t B₀ hne
  have hT (p : R3 × R3) (hp : p ∈ shortGoodPairs m t B₀ S) :
      p.1 ∈ V3 m ∧ p.2 ∈ V3 (m-t) := by
    obtain ⟨⟨w,b⟩,_,rfl⟩ := mem_image.mp hp
    exact ⟨w.property,b.val.property⟩
  rw [← hc]
  exact shortCollision hS (Nat.sub_le _ _) c hT hb hB hD

theorem shortGood_direct (m t n : ℕ) [Fintype (V3 m)]
    (B₀ : Submodule (ZMod 3) (V3 (m-t))) [Fintype B₀]
    (hcut : ∀ b ∈ B₀, b.val ∈ V3 n)
    (hne : S.Nonempty) (c : R3) (hR : (∏ P ∈ S,P) ≠ 0)
    (hd : m+n ≤ (∏ P ∈ S,P).natDegree)
    (hD : ∀ U ∈ basisBox (m+n), U ≠ 0 → (shortDivs n U).card ≤ D) :
    (shortCollisions (∏ P ∈ S, P) c (shortGoodPairs m t B₀ S)).card ≤
      3^m * Fintype.card B₀ + (Fintype.card B₀)^2 + 3^m * Fintype.card B₀ * D := by
  obtain ⟨B,hc,hb,hB⟩ := shortGood_data m t B₀ hne
  have hT (p : R3 × R3) (hp : p ∈ shortGoodPairs m t B₀ S) :
      p.1 ∈ V3 m ∧ p.2 ∈ V3 n := by
    obtain ⟨⟨w,b⟩,_,rfl⟩ := mem_image.mp hp
    exact ⟨w.property,hcut b.val b.property⟩
  refine (shortDirect hR hd c hT hb hB hD).trans ?_
  rw [hc]
  exact Nat.add_le_add_right (Nat.add_le_add_right (shortGoodPairs_card m t B₀ S) _) _

end Chowla02

/- ShortResidue -/
namespace Chowla02
open Polynomial Finset
open scoped Classical

/-- The common shifted ratio at every active prime. -/
noncomputable def shortResidue (S : Finset R3) [∀ P : S, Fact (Irreducible P.val)]
    (c : R3) (p : R3 × R3) : (P : S) → AdjoinRoot P.val :=
  fun P => AdjoinRoot.mk P.val (p.1+c) / AdjoinRoot.mk P.val p.2

theorem shortResidue_local {P : R3} [Fact (Irreducible P)] {p q : R3 × R3}
    (hp : ¬ P ∣ p.2) (hq : ¬ P ∣ q.2) (c : R3) :
    AdjoinRoot.mk P (p.1+c) / AdjoinRoot.mk P p.2 =
      AdjoinRoot.mk P (q.1+c) / AdjoinRoot.mk P q.2 ↔
    P ∣ p.2*(q.1-p.1) - (q.2-p.2)*(p.1+c) := by
  have hp' : AdjoinRoot.mk P p.2 ≠ 0 := fun h => hp (AdjoinRoot.mk_eq_zero.mp h)
  have hq' : AdjoinRoot.mk P q.2 ≠ 0 := fun h => hq (AdjoinRoot.mk_eq_zero.mp h)
  rw [show p.2*(q.1-p.1) - (q.2-p.2)*(p.1+c) =
        (q.1+c)*p.2 - (p.1+c)*q.2 by ring,
    ← AdjoinRoot.mk_eq_zero, map_sub, map_mul, map_mul, sub_eq_zero, div_eq_div_iff hp' hq']
  exact eq_comm

variable {S : Finset R3} [∀ P : S, Fact (Irreducible P.val)]

theorem shortResidue_eq_iff {p q : R3 × R3}
    (hS : ∀ P ∈ S, P.Monic ∧ Irreducible P)
    (hp : ∀ P ∈ S, ¬ P ∣ p.2) (hq : ∀ P ∈ S, ¬ P ∣ q.2) (c : R3) :
    shortResidue S c p = shortResidue S c q ↔
      (∏ P ∈ S, P) ∣ p.2*(q.1-p.1) - (q.2-p.2)*(p.1+c) := by
  have he (P : S) : shortResidue S c p P = shortResidue S c q P ↔
      P.val ∣ p.2*(q.1-p.1) - (q.2-p.2)*(p.1+c) :=
    shortResidue_local (p := p) (q := q) (hp P.val P.property) (hq P.val P.property) c
  constructor
  · intro h
    exact varShared_prod_dvd hS fun P hP => (he ⟨P,hP⟩).mp (congrFun h ⟨P,hP⟩)
  · intro h
    exact funext fun P => (he P).mpr ((dvd_prod_of_mem (fun Q => Q) P.property).trans h)

theorem shortResidue_collisions [∀ P : S, DecidableEq (AdjoinRoot P.val)] {T : Finset (R3 × R3)}
    (hS : ∀ P ∈ S, P.Monic ∧ Irreducible P)
    (hb : ∀ p ∈ T, ∀ P ∈ S, ¬ P ∣ p.2) (c : R3) :
    ((T ×ˢ T).filter fun z => shortResidue S c z.1 = shortResidue S c z.2) =
      shortCollisions (∏ P ∈ S, P) c T := by
  ext z
  rw [shortCollisions, mem_filter, mem_filter]
  apply and_congr_right
  intro hz
  exact shortResidue_eq_iff hS (hb _ (mem_product.mp hz).1) (hb _ (mem_product.mp hz).2) c

end Chowla02

/- ShortCut -/
namespace Chowla02
open Polynomial Module

/-- Restrict the multiplier box before taking the kernel. The t linear
conditions leave at least n − t free dimensions inside this shorter box. -/
theorem shortCut {m t n : ℕ} (hn : n ≤ m-t) (χ : AddChar (V3 m) ℂ) :
    ∃ B₀ : Submodule (ZMod 3) (V3 (m-t)),
      3^(n-t) ≤ Nat.card B₀ ∧ (∀ b ∈ B₀, b.val ∈ V3 n) ∧
      ∀ b ∈ B₀, ∀ (a : V3 t) (x : V3 m), x.val = a.val*b.val → χ x = 1 := by
  have hsub : V3 n ≤ V3 (m-t) :=
    fun _ hu => mem_degreeLT.mpr ((mem_degreeLT.mp hu).trans_le (Nat.cast_le.mpr hn))
  let ι := Submodule.inclusion hsub
  have hi : Function.Injective ι := Submodule.inclusion_injective hsub
  let F := (shortTwistMap m t χ).comp ι
  let _ := boxFintype n
  let _ : Module.Finite (ZMod 3) (V3 n) :=
    Module.Finite.equiv (degreeLTEquiv (ZMod 3) n).symm
  let _ : Module.Finite (ZMod 3) (V3 t) :=
    Module.Finite.equiv (degreeLTEquiv (ZMod 3) t).symm
  let _ : Fintype F.ker := Fintype.ofFinite _
  refine ⟨F.ker.map ι, ?_, ?_, ?_⟩
  · have hdim := F.finrank_range_add_finrank_ker
    have ht := F.range.finrank_le
    rw [Module.finrank_linearMap_self, axis_finrank] at ht
    rw [axis_finrank] at hdim
    rw [← Nat.card_congr (Submodule.equivMapOfInjective ι hi F.ker).toEquiv,
      Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := ZMod 3), ZMod.card]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  · intro b hb
    obtain ⟨u,_,rfl⟩ := Submodule.mem_map.mp hb
    exact u.property
  · intro b hb
    obtain ⟨u,hu,rfl⟩ := Submodule.mem_map.mp hb
    exact shortTwist_trivial m t χ (ι u) (LinearMap.mem_ker.mpr (LinearMap.mem_ker.mp hu))

end Chowla02

/- ShortCutBad -/
namespace Chowla02
open Polynomial Finset
open scoped Classical

variable {m n t : ℕ} {S : Finset R3}

/-- The degree cutoff is applied before counting the bad multipliers. -/
theorem shortBad_cut (B₀ : Submodule (ZMod 3) (V3 (m-t))) [Fintype B₀]
    (hcut : ∀ b ∈ B₀, b.val ∈ V3 n) (hB : 3^(n-t) ≤ Fintype.card B₀)
    (htn : 2*t ≤ n) (hS : ∀ P ∈ S, P ≠ 0 ∧ 2*t ≤ P.natDegree) :
    (shortBad m t B₀ S).card * 3^t ≤ S.card * Fintype.card B₀ := by
  let T (P : R3) := univ.filter fun b : B₀ => P ∣ b.val.val
  have ht (P : R3) (hp : P ∈ S) : (T P).card * 3^t ≤ Fintype.card B₀ := by
    obtain ⟨hn,hd⟩ := hS P hp
    have hu : (T P).card ≤ 3^(n-P.natDegree) := by
      refine le_trans ?_ (countFiber hn n 0)
      refine card_le_card_of_injOn (fun b : B₀ => b.val.val) ?_ ?_
      · intro b hb
        refine mem_filter.mpr ⟨(basisBox_mem _ _).mpr (mem_degreeLT.mp (hcut b.val b.property)), ?_⟩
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

end Chowla02

/- ShortOneMoment -/
namespace Chowla02
open Polynomial Finset
open scoped Classical

/-- The product of the residue-field sizes is determined by the degree
of the product modulus. This includes the empty product. -/
theorem shortOne_volume (S : Finset R3) [∀ P : S, Fintype (AdjoinRoot P.val)]
    (hS : ∀ P ∈ S, P.Monic) :
    (∏ P : S, (Fintype.card (AdjoinRoot P.val) : ℝ)) = 3^(∏ P ∈ S, P).natDegree := by
  rw [natDegree_prod S _ (fun P hp => (hS P hp).ne_zero),
    ← sum_coe_sort S (fun P => P.natDegree), ← prod_pow_eq_pow_sum]
  refine prod_congr rfl fun P _ => ?_
  rw [Fintype.card_congr (AdjoinRoot.powerBasisAux' (hS P.val P.property)).equivFun.toEquiv,
    Fintype.card_fun, ZMod.card, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]

variable (S : Finset R3) [∀ P : S, Fact (Irreducible P.val)]
  [∀ P : S, Fintype (AdjoinRoot P.val)] [∀ P : S, DecidableEq (AdjoinRoot P.val)]

noncomputable def shortOne (t : ℕ) [Fintype (V3 t)]
    (x : (P : S) → AdjoinRoot P.val) : ℝ :=
  ∑ a : V3 t, ∏ P : S, (quadraticChar (AdjoinRoot P.val)
    (x P + AdjoinRoot.mk P.val a.val) : ℝ)

/-- For a single shift take the trivial additive subgroup and one label.
Each local projection of the short box has fibers of size at most one. -/
theorem shortOne_normalized (t r : ℕ) [Fintype (V3 t)] (hS : ∀ P ∈ S, P.Monic)
    (ht : ∀ P ∈ S, t ≤ P.natDegree) (hdeg : (∏ P ∈ S, P).natDegree ≤ 2*r*t) :
    (∑ x, |((3 : ℝ)^t)⁻¹ * shortOne S t x|^(2*r)) ≤
      ((S.card : ℝ) * (r : ℝ)^(2*r) + (33 * (r : ℝ))^S.card) *
        Real.sqrt ((3 : ℝ)^(∏ P ∈ S, P).natDegree) := by
  have hchar (P : S) : ringChar (AdjoinRoot P.val) = 3 := by
    let _ : CharP (AdjoinRoot P.val) 3 :=
      charP_of_injective_algebraMap (algebraMap (ZMod 3) (AdjoinRoot P.val)).injective 3
    exact ringChar.eq (AdjoinRoot P.val) 3
  let φ (a : V3 t) (P : S) := AdjoinRoot.mk P.val a.val
  have hf (P : S) (y : AdjoinRoot P.val) :
      (univ.filter fun a => φ a P = y).card ≤ 1 := by
    apply card_le_one.mpr
    intro a ha b hb
    have hd : P.val ∣ a.val - b.val :=
      AdjoinRoot.mk_eq_mk.mp ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm)
    apply Subtype.ext
    apply sub_eq_zero.mp
    by_contra hn
    have hlo := (hS P.val P.property).natDegree_le_of_dvd hn hd
    have hhi : (a.val - b.val).natDegree < t :=
      (natDegree_lt_iff_degree_lt hn).mpr (mem_degreeLT.mp ((V3 t).sub_mem a.property b.property))
    exact hhi.not_ge ((ht P.val P.property).trans hlo)
  have ha (P : S) : (univ.image fun a => φ a P).card * 1 ≤ Fintype.card (V3 t) := by
    rw [mul_one, ← card_univ]
    exact card_image_le
  have hq : (∏ P : S, (Fintype.card (AdjoinRoot P.val) : ℝ)) ≤ ((3^t : ℕ) : ℝ)^(2*r) := by
    rw [shortOne_volume S hS, Nat.cast_pow, Nat.cast_ofNat, ← pow_mul, mul_comm t]
    exact pow_le_pow_right₀ (by norm_num) hdeg
  have h := shifted_sqrt_moment (I := ↥S) (X := V3 t) (ι := Unit)
    (F := fun P => AdjoinRoot P.val) r hchar φ (fun _ => 1) hf
    (fun P => (⊥ : AddSubgroup (AdjoinRoot P.val))) (fun _ _ => 0)
    (fun _ _ _ _ => Subsingleton.elim _ _) (fun _ _ => AddSubgroup.zero_mem _)
    1 (3^t) ha (fun _ => by rw [mul_one, degreeLT_card_three])
    (fun _ => by rw [Fintype.card_unique]) hq
  rw [shortOne_volume S hS] at h
  simpa only [φ, shortOne, Fintype.prod_unique, add_zero, Fintype.card_unit,
    Fintype.card_coe, degreeLT_card_three, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one, mul_one]
    using h

/-- Unnormalized complete moment for the one-shift short sum. -/
theorem shortOneMoment (t r : ℕ) [Fintype (V3 t)] (hS : ∀ P ∈ S, P.Monic)
    (ht : ∀ P ∈ S, t ≤ P.natDegree) (hdeg : (∏ P ∈ S, P).natDegree ≤ 2*r*t) :
    (∑ x, |shortOne S t x|^(2*r)) ≤
      (3 : ℝ)^(t*(2*r)) * ((S.card : ℝ) * (r : ℝ)^(2*r) + (33 * (r : ℝ))^S.card) *
        Real.sqrt ((3 : ℝ)^(∏ P ∈ S, P).natDegree) := by
  have h := shortOne_normalized S t r hS ht hdeg
  have he (x : (P : S) → AdjoinRoot P.val) :
      |shortOne S t x|^(2*r) = (3 : ℝ)^(t*(2*r)) * |((3 : ℝ)^t)⁻¹ * shortOne S t x|^(2*r) := by
    rw [pow_mul (3 : ℝ) t (2*r), abs_mul, abs_inv, abs_of_pos (by positivity : (0 : ℝ) < 3^t),
      mul_pow, inv_pow, mul_inv_cancel_left₀ (by positivity)]
  simp_rw [he]
  rw [← mul_sum, mul_assoc]
  exact mul_le_mul_of_nonneg_left h (by positivity)

end Chowla02

/- ShortSingle -/
namespace Chowla02
open Finset Polynomial
open scoped Classical

variable (S : Finset R3) [∀ P : S, Fact (Irreducible P.val)]
  [∀ P : S, Fintype (AdjoinRoot P.val)] [∀ P : S, DecidableEq (AdjoinRoot P.val)]

noncomputable def shortSingle (c : R3) {m : ℕ} (w : V3 m) : ℂ :=
  ((∏ P : S, (quadraticChar (AdjoinRoot P.val) (AdjoinRoot.mk P.val (w.val+c)) : ℝ)) : ℝ)

theorem shortSingle_bound (c : R3) {m : ℕ} (w : V3 m) :
    ‖shortSingle S c w‖ ≤ 1 := by
  rw [shortSingle, Complex.norm_real, Real.norm_eq_abs, Finset.abs_prod]
  refine prod_le_one₀ (fun _ _ => abs_nonneg _) fun P _ => ?_
  by_cases he : AdjoinRoot.mk P.val (w.val+c) = 0
  · simp [he]
  · exact le_of_eq (by simpa only [pow_one] using shortRatio_unit he 1)

theorem shortSingle_inner (c : R3) {m t : ℕ} [Fintype (V3 t)] (w : V3 m)
    (b : V3 (m-t)) (hb : ∀ P ∈ S, ¬P ∣ b.val) :
    ‖∑ a : V3 t, shortSingle S c (w+shortMul m t a b)‖ =
      |shortOne S t (shortResidue S c (w.val,b.val))| := by
  have h (P : S) : AdjoinRoot.mk P.val b.val ≠ 0 :=
    fun he => hb P.val P.property (AdjoinRoot.mk_eq_zero.mp he)
  simp only [shortSingle, Submodule.coe_add, shortMul, ← Complex.ofReal_sum,
    Complex.norm_real, Real.norm_eq_abs]
  simp_rw [fun (a : V3 t) (P : S) => shortRatio_term (h P) w.val a.val c,
    Int.cast_mul, prod_mul_distrib]
  rw [← mul_sum, abs_mul, Finset.abs_prod,
    prod_eq_one (fun P _ => by simpa only [pow_one] using shortRatio_unit (h P) 1),one_mul]
  rfl

end Chowla02

/- ShortSingleCut -/
namespace Chowla02
open Finset Polynomial
open scoped Classical

variable (S : Finset R3) [∀ P : S, Fact (Irreducible P.val)]
  [∀ P : S, Fintype (AdjoinRoot P.val)] [∀ P : S, DecidableEq (AdjoinRoot P.val)]
  {m t n r D : ℕ} [Fintype (V3 m)] [Fintype (V3 t)]

/-- Arbitrary additive twist, one common shift. The order is 2r.
The estimate records the positive excess over the exceptional multipliers. -/
theorem shortSingle_cut
    (hS : ∀ P ∈ S, P.Monic ∧ Irreducible P ∧ 2*t ≤ P.natDegree)
    (hne : S.Nonempty) (c : R3) (χ : AddChar (V3 m) ℂ)
    (B₀ : Submodule (ZMod 3) (V3 (m-t))) [Fintype B₀]
    (hc : 3^(n-t) ≤ Fintype.card B₀) (hcut : ∀ b ∈ B₀, b.val ∈ V3 n)
    (hB : ∀ b ∈ B₀, ∀ (a : V3 t) (x : V3 m), x.val = a.val*b.val → χ x = 1)
    (ht : 2*t ≤ n) (hr : 0 < r) (hd : m+n ≤ (∏ P ∈ S,P).natDegree)
    (hm : (∏ P ∈ S,P).natDegree ≤ 2*r*t)
    (hD : ∀ U ∈ basisBox (m+n), U ≠ 0 → (shortDivs n U).card ≤ D) :
    let N := (3:ℝ)^m * Fintype.card B₀
    let M := (3 : ℝ)^(t*(2*r)) * ((S.card : ℝ) * (r : ℝ)^(2*r) + (33 * (r : ℝ))^S.card) *
        Real.sqrt ((3 : ℝ)^(∏ P ∈ S, P).natDegree)
    (max 0 ((3:ℝ)^t * Fintype.card B₀ * ‖∑ w : V3 m, χ w*shortSingle S c w‖ -
      N * S.card))^(2*r) ≤ N^(2*r-2) * (N + (Fintype.card B₀:ℝ)^2 + N*D) * M := by
  intro N M
  let T := shortGoodPairs m t B₀ S
  let p := shortResidue S c
  let F := shortOne S t
  have hbad : ((shortBad m t B₀ S).card:ℝ) * 3^t ≤ (S.card:ℝ) * Fintype.card B₀ := by
    exact_mod_cast shortBad_cut B₀ hcut hc ht (fun P hp => ⟨(hS P hp).1.ne_zero,(hS P hp).2.2⟩)
  have hsum : max 0 ((3:ℝ)^t * Fintype.card B₀ * ‖∑ w : V3 m, χ w*shortSingle S c w‖ -
      N * S.card) ≤ ∑ z ∈ T, |F (p z)| := by
    apply max_le (sum_nonneg fun _ _ => abs_nonneg _)
    apply sub_le_iff_le_add.mpr
    refine (shortTriangle χ B₀ hB _ (shortSingle_bound S c) S).trans (add_le_add ?_ ?_)
    · unfold T
      rw [shortGoodPairs_sum]
      exact sum_le_sum fun w _ => sum_le_sum fun b hb =>
        (shortSingle_inner S c w b.val (fun P hp hv => (mem_sdiff.mp hb).2
          (mem_filter.mpr ⟨mem_univ _,P,hp,hv⟩))).le
    · unfold N
      rw [mul_assoc, mul_comm ((3:ℝ)^t), mul_assoc _ (Fintype.card B₀:ℝ), mul_comm (Fintype.card B₀:ℝ)]
      exact mul_le_mul_of_nonneg_left hbad (by positivity)
  have hcN : (T.card : ℝ) ≤ N := by
    unfold N T
    exact_mod_cast shortGoodPairs_card m t B₀ S
  have hmod : (∏ P ∈ S,P) ≠ 0 := prod_ne_zero_iff.mpr (fun P hp => (hS P hp).1.ne_zero)
  have hK : (((T ×ˢ T).filter fun z => p z.1 = p z.2).card : ℝ) ≤
      N + (Fintype.card B₀:ℝ)^2 + N*D := by
    unfold p T N
    have he : ((T ×ˢ T).filter fun z => shortResidue S c z.1 = shortResidue S c z.2) =
        shortCollisions (∏ P ∈ S,P) c T := by
      exact shortResidue_collisions (T := T) (fun P hp => ⟨(hS P hp).1,(hS P hp).2.1⟩)
        shortGood_unit c
    rw [he]
    exact_mod_cast shortGood_direct m t n B₀ hcut hne c hmod hd hD
  have hM : (∑ x, |F x|^(2*r)) ≤ M :=
    shortOneMoment S t r (fun P hp => (hS P hp).1) (fun P hp => by
      have := (hS P hp).2.2
      omega) hm
  refine (pow_le_pow_left₀ (le_max_left _ _) hsum _).trans
    ((shortHolder_collision T p F r hr).trans ?_)
  exact mul_le_mul (mul_le_mul (pow_le_pow_left₀ (by positivity) hcN _) hK
    (by positivity) (by unfold N; positivity)) hM
    (sum_nonneg fun _ _ => by positivity) (by unfold N; positivity)

end Chowla02

/- ShortCancel -/
namespace Chowla02
open Polynomial Finset
open scoped Classical

theorem shortSingle_cancel {A B C L U M d s : ℝ} {r : ℕ}
    (ha : 0 < A) (hb : 0 < B) (hx : B ≤ A) (hl : L ≤ B)
    (hm : 0 ≤ M) (hr : 0 < r)
    (h : (max 0 (C * B * U - A * B * s))^(2*r) ≤
      (A*B)^(2*r-2) * (A*B+B^2+A*B*d) * M) :
    L * (max 0 (C * U - A * s))^(2*r) ≤ A^(2*r-1)*(2+d)*M := by
  let x := max 0 (C * U - A * s)
  have he : max 0 (C * B * U - A * B * s) = x * B := by
    unfold x
    rw [max_mul_of_nonneg _ _ hb.le, zero_mul, sub_mul]
    congr 1
    ring
  rw [he,mul_pow] at h
  apply (mul_le_mul_iff_left₀ (pow_pos hb (2*r-1))).mp
  calc
    _ ≤ B * x^(2*r) * B^(2*r-1) := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hl (by unfold x; positivity)) (by positivity)
    _ = x^(2*r) * B^(2*r) := by rw [mul_comm B, mul_assoc, ← pow_succ', Nat.sub_add_cancel (by omega)]
    _ ≤ _ := h
    _ ≤ (A*B)^(2*r-2) * (A*B*(2+d)) * M := by
      apply mul_le_mul_of_nonneg_right _ hm
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      nlinarith [mul_le_mul_of_nonneg_right hx hb.le]
    _ = _ := by
      rw [← mul_assoc ((A*B)^(2*r-2)), ← pow_succ, show 2*r-2+1 = 2*r-1 by omega, mul_pow]
      ring

end Chowla02

/- ShortClose -/
namespace Chowla02
open Polynomial Finset
open scoped Classical

variable (S : Finset R3) [∀ P : S, Fact (Irreducible P.val)]
  [∀ P : S, Fintype (AdjoinRoot P.val)] [∀ P : S, DecidableEq (AdjoinRoot P.val)]
  {m t n r D : ℕ} [Fintype (V3 m)] [Fintype (V3 t)]

/-- A single common shift, with no constraint on the additive twist.
The remaining divisor cost is explicit, and the multiplier space no longer
occurs in the bound. -/
theorem shortSingle_bound_cut
    (hS : ∀ P ∈ S, P.Monic ∧ Irreducible P ∧ 2*t ≤ P.natDegree)
    (hne : S.Nonempty) (c : R3) (χ : AddChar (V3 m) ℂ)
    (hn : n ≤ m-t) (ht : 2*t ≤ n) (hr : 0 < r)
    (hd : m+n ≤ (∏ P ∈ S,P).natDegree) (hm : (∏ P ∈ S,P).natDegree ≤ 2*r*t)
    (hD : ∀ U ∈ basisBox (m+n), U ≠ 0 → (shortDivs n U).card ≤ D) :
    (3:ℝ)^(n-t) * (max 0 (3^t * ‖∑ w : V3 m, χ w*shortSingle S c w‖ -
        3^m * (S.card:ℝ)))^(2*r) ≤ ((3:ℝ)^m)^(2*r-1) * (2+D) *
      ((3:ℝ)^(t*(2*r)) * ((S.card:ℝ)*(r:ℝ)^(2*r) + (33*(r:ℝ))^S.card) *
        Real.sqrt ((3:ℝ)^(∏ P ∈ S,P).natDegree)) := by
  obtain ⟨B₀,hc,hcut,hB⟩ := shortCut hn χ
  let _ := boxFintype (m-t)
  let _ : Fintype B₀ := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card] at hc
  have hb : Fintype.card B₀ ≤ 3^m := by
    refine (Fintype.card_le_of_injective (fun b : B₀ => b.val) Subtype.val_injective).trans ?_
    rw [degreeLT_card_three]
    exact Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _)
  have h := shortSingle_cut S hS hne c χ B₀ hc hcut hB ht hr hd hm hD
  exact shortSingle_cancel (by positivity) (by positivity) (by exact_mod_cast hb)
    (by exact_mod_cast hc) (by positivity) hr h

end Chowla02

/- Task02Divisors -/
/- DivCode -/
namespace Chowla02
open Polynomial Finset UniqueFactorizationMonoid
open scoped Classical

/-- The leading coefficient restores the unit lost by normalization. -/
theorem divCode_injective :
    Function.Injective (fun b : R3 => (b.leadingCoeff, normalizedFactors b)) := by
  intro b d he
  obtain ⟨hl,hf⟩ := Prod.mk.inj he
  calc
    b = C b.leadingCoeff * (normalizedFactors b).prod :=
      (leadingCoeff_mul_prod_normalizedFactors b).symm
    _ = C d.leadingCoeff * (normalizedFactors d).prod := by rw [hl,hf]
    _ = d := leadingCoeff_mul_prod_normalizedFactors d

variable {U : R3}

/-- The submultisets of the normalized factorization encode every divisor
up to its leading coefficient, with multiplicities retained. -/
theorem divCode_finset (hU : U ≠ 0) {A : Finset R3} (hA : ∀ b ∈ A, b ∣ U) :
    A.card ≤ 3 * (normalizedFactors U).powerset.toFinset.card := by
  let T := (univ : Finset (ZMod 3)) ×ˢ (normalizedFactors U).powerset.toFinset
  have hc : T.card = 3 * (normalizedFactors U).powerset.toFinset.card := by
    unfold T
    rw [card_product, card_univ, ZMod.card]
  rw [← hc]
  refine card_le_card_of_injOn _ ?_ divCode_injective.injOn
  intro b hb
  have hd := hA b hb
  have hn : b ≠ 0 := ne_zero_of_dvd_ne_zero hU hd
  exact mem_product.mpr ⟨mem_univ _, Multiset.mem_toFinset.mpr (Multiset.mem_powerset.mpr
    ((dvd_iff_normalizedFactors_le_normalizedFactors hn hU).mp hd))⟩

theorem divCode (hU : U ≠ 0) (n : ℕ) :
    (shortDivs n U).card ≤ 3 * (normalizedFactors U).powerset.toFinset.card :=
  divCode_finset hU (fun _ hb => (mem_filter.mp hb).2)

end Chowla02

/- DivDegree -/
namespace Chowla02
open Polynomial UniqueFactorizationMonoid
open scoped Classical

/-- The leading unit of a nonmonic polynomial contributes zero degrees.
Repeated normalized factors occur with their full multiplicities. -/
theorem divDegree_sum (U : R3) :
    ((normalizedFactors U).map natDegree).sum = U.natDegree :=
  Polynomial.sum_natDegree_normalizedFactors U

/-- Charge one degree for each occurrence and k-1 additional degrees for
each occurrence outside the short box. -/
theorem divDegree_multiset (L : Multiset R3) (k : ℕ) (hL : ∀ P ∈ L, Irreducible P) :
    L.card + (L.filter fun P => P ∉ basisBox k).card * (k-1) ≤
      (L.map natDegree).sum := by
  induction L using Multiset.induction_on with
  | empty => simp
  | cons P L ih =>
    have hp := hL P (Multiset.mem_cons_self _ _)
    have hd := hp.natDegree_pos
    have ht := ih (fun Q hQ => hL Q (Multiset.mem_cons.mpr (Or.inr hQ)))
    rw [Multiset.card_cons, Multiset.map_cons, Multiset.sum_cons]
    by_cases hm : P ∉ basisBox k
    · have hk : k ≤ P.natDegree := by
        apply le_of_not_gt
        exact fun h => hm ((basisBox_mem k P).mpr ((natDegree_lt_iff_degree_lt hp.ne_zero).mp h))
      rw [Multiset.filter_cons_of_pos (p := fun Q : R3 => Q ∉ basisBox k) (a := P) L hm,
        Multiset.card_cons, Nat.add_mul, one_mul]
      omega
    · rw [Multiset.filter_cons_of_neg (p := fun Q : R3 => Q ∉ basisBox k) (a := P) L hm]
      omega

theorem divDegree_budget {U : R3} (hU : U ≠ 0) (k : ℕ) :
    let L := normalizedFactors U
    L.card + (L.filter fun P => P ∉ basisBox k).card * (k-1) ≤ U.natDegree := by
  have hi : ∀ P ∈ normalizedFactors U, Irreducible P :=
    fun _ hP => ((Polynomial.mem_normalizedFactors_iff hU).mp hP).1
  exact (divDegree_multiset _ k hi).trans_eq (divDegree_sum U)

theorem divDegree {U : R3} (hU : U ≠ 0) (k : ℕ) (hk : 0 < k) :
    let L := normalizedFactors U
    L.card ≤ U.natDegree ∧ (L.filter fun P => ¬ P ∈ basisBox k).card ≤ U.natDegree / k := by
  let L := normalizedFactors U
  let E := L.filter fun P => P ∉ basisBox k
  have hc : E.card ≤ L.card := Multiset.card_le_card (Multiset.filter_le _ _)
  have hd : L.card + E.card * (k-1) ≤ U.natDegree := divDegree_budget hU k
  change L.card ≤ U.natDegree ∧ E.card ≤ U.natDegree / k
  refine ⟨(Nat.le_add_right _ _).trans hd, (Nat.le_div_iff_mul_le hk).mpr ?_⟩
  calc
    E.card * k = E.card * ((k-1) + 1) := by rw [Nat.sub_add_cancel hk]
    _ = E.card + E.card * (k-1) := by rw [Nat.mul_add, mul_one, add_comm]
    _ ≤ U.natDegree := (Nat.add_le_add_right hc _).trans hd

end Chowla02

/- DivSmall -/
namespace Chowla02
open scoped Classical

/-- A submultiset supported on S is determined by its multiplicities there.
Repeated equal factors do not create additional choices of representatives. -/
theorem divSmall (L : Multiset R3) (S : Finset R3) :
    (L.filter (fun P => P ∈ S)).powerset.toFinset.card ≤ (L.card+1)^S.card := by
  let T := (L.filter (fun P => P ∈ S)).powerset.toFinset
  have hsub (t : T) : t.val ≤ L.filter (fun P => P ∈ S) :=
    Multiset.mem_powerset.mp (Multiset.mem_toFinset.mp t.property)
  have hle (t : T) : t.val ≤ L := (hsub t).trans (Multiset.filter_le _ _)
  let code (t : T) (P : S) : Fin (L.card+1) :=
    ⟨t.val.count P.val, Nat.lt_succ_of_le
      ((Multiset.count_le_of_le P.val (hle t)).trans (Multiset.count_le_card P.val L))⟩
  have hout (t : T) (P : R3) (hp : P ∉ S) : t.val.count P = 0 := by
    apply Multiset.count_eq_zero_of_notMem
    intro h
    exact hp (Multiset.mem_filter.mp (Multiset.mem_of_le (hsub t) h)).2
  have hinj : Function.Injective code := by
    intro t u he
    apply Subtype.ext
    apply Multiset.ext.mpr
    intro P
    by_cases hp : P ∈ S
    · exact congrArg Fin.val (congrFun he ⟨P,hp⟩)
    rw [hout t P hp, hout u P hp]
  have hc := Fintype.card_le_of_injective code hinj
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe, Fintype.card_coe] at hc
  exact hc

end Chowla02

/- DivSplit -/
namespace Chowla02
open Finset Polynomial
open scoped Classical

theorem divSplit (L : Multiset R3) (S : Finset R3) :
    L.powerset.toFinset.card ≤
      (L.filter (fun P => P ∈ S)).powerset.toFinset.card *
        2^(L.filter (fun P => ¬P ∈ S)).card := by
  let p (P : R3) := P ∈ S
  let q (P : R3) := ¬P ∈ S
  let A := (L.filter p).powerset.toFinset
  let B := (L.filter q).powerset.toFinset
  have hb : B.card ≤ 2^(L.filter q).card :=
    (Multiset.toFinset_card_le _).trans_eq (Multiset.card_powerset _)
  refine le_trans ?_ (Nat.mul_le_mul_left A.card hb)
  rw [← card_product]
  refine card_le_card_of_injOn (fun M : Multiset R3 => (M.filter p,M.filter q)) ?_ ?_
  · intro M hm
    have h := Multiset.mem_powerset.mp (Multiset.mem_toFinset.mp hm)
    exact mem_product.mpr ⟨Multiset.mem_toFinset.mpr
      (Multiset.mem_powerset.mpr (Multiset.filter_le_filter p h)),
      Multiset.mem_toFinset.mpr (Multiset.mem_powerset.mpr (Multiset.filter_le_filter q h))⟩
  · intro M _ N _ he
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj he
    have hx (U : Multiset R3) : U.filter p + U.filter q = U := Multiset.filter_add_not p U
    exact (hx M).symm.trans ((congrArg₂ (· + ·) h₁ h₂).trans (hx N))

end Chowla02

/- DivPoly -/
namespace Chowla02
open Polynomial Finset

/-- A fixed polynomial cost fits under any prescribed positive
exponential rate, with an explicit threshold. -/
theorem divPoly (C j k n : ℕ) (hk : 0 < k)
    (hn : (C+2*(k*(j+1)))*(k*(j+1)) ≤ n) :
    C*(n+1)^j ≤ 3^(n/k) := by
  let L := k*(j+1)
  let w := n/L
  have hl : 0 < L := by unfold L; positivity
  have hw : C+2*L ≤ w := (Nat.le_div_iff_mul_le hl).mpr hn
  have hn' : n+1 ≤ (w+1)*L := by
    have h : n < (w+1)*L := (Nat.div_lt_iff_lt_mul hl).mp (Nat.lt_succ_self w)
    omega
  have hv : n+1 ≤ w*w := by
    refine hn'.trans ?_
    have h₁ : w+1 ≤ 2*w := by omega
    have h₂ : 2*L ≤ w := by omega
    refine (Nat.mul_le_mul_right L h₁).trans ?_
    rw [Nat.mul_comm 2 w, Nat.mul_assoc]
    exact Nat.mul_le_mul_left w h₂
  have hx : n+1 ≤ 3^w := hv.trans (var_square_le_three_pow (by omega))
  have hc : C ≤ 3^w := by
    have h₁ : w ≤ w*w := Nat.le_mul_of_pos_right w (by omega)
    exact (show C ≤ w by omega).trans (h₁.trans (var_square_le_three_pow (by omega)))
  refine (Nat.mul_le_mul hc (Nat.pow_le_pow_left hx j)).trans ?_
  rw [← pow_mul, ← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  apply (Nat.le_div_iff_mul_le hk).mpr
  rw [show (w+w*j)*k = w*L by unfold L; ring]
  exact Nat.div_mul_le_self n L

end Chowla02

/- DivUniform -/
namespace Chowla02
open Finset Polynomial UniqueFactorizationMonoid
open scoped Classical

theorem divCount {U : R3} (hU : U ≠ 0) {A : Finset R3} (hA : ∀ b ∈ A, b ∣ U)
    (k : ℕ) (hk : 0 < k) :
    A.card ≤ 3 * ((U.natDegree+1)^(3^k) * 2^(U.natDegree/k)) := by
  let L := normalizedFactors U
  refine (divCode_finset hU hA).trans (Nat.mul_le_mul_left 3 ?_)
  refine (divSplit L (basisBox k)).trans (Nat.mul_le_mul ?_ ?_)
  · refine (divSmall L (basisBox k)).trans ?_
    rw [basisBox_card]
    exact Nat.pow_le_pow_left (Nat.add_le_add_right (divDegree hU k hk).1 _) _
  · exact Nat.pow_le_pow_right (by decide) (divDegree hU k hk).2

def divThreshold (C k : ℕ) : ℕ :=
  let j := 3^(2*k*C)
  let L := (2*k)*(j+1)
  (3*(C+1)^j+2*L)*L

/-- The finite divisor set may include all leading coefficients. -/
theorem divUniform {C k n : ℕ} (hC : 0 < C) (hk : 0 < k)
    (hn : divThreshold C k ≤ n)
    {U : R3} (hU : U ≠ 0) (hd : U.natDegree ≤ C*n)
    {A : Finset R3} (hA : ∀ b ∈ A, b ∣ U) :
    A.card ≤ 3^(n/k) := by
  let K := 2*k*C
  let j := 3^K
  have hK : 0 < K := by unfold K; positivity
  have h₁ : 3*(U.natDegree+1)^j ≤ 3^(n/(2*k)) := by
    have ht := divPoly (3*(C+1)^j) j (2*k) n (by omega) hn
    rw [mul_assoc, ← mul_pow] at ht
    exact (Nat.mul_le_mul_left 3 (Nat.pow_le_pow_left (show
        U.natDegree+1 ≤ (C+1)*(n+1) by nlinarith) j)).trans ht
  have hu : U.natDegree/K ≤ n/(2*k) := by
    refine (Nat.div_le_div_right hd).trans_eq ?_
    rw [show K = C*(2*k) by unfold K; ring, Nat.mul_div_mul_left _ _ hC]
  have h₂ : 2^(U.natDegree/K) ≤ 3^(n/(2*k)) :=
    (Nat.pow_le_pow_left (by decide : 2 ≤ 3) _).trans (Nat.pow_le_pow_right (by decide) hu)
  refine (divCount hU hA K hK).trans ?_
  rw [← mul_assoc]
  refine (Nat.mul_le_mul h₁ h₂).trans ?_
  rw [← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  apply (Nat.le_div_iff_mul_le hk).mpr
  rw [← two_mul, mul_right_comm, mul_comm (2*k)]
  exact Nat.div_mul_le_self n (2*k)

end Chowla02

/- Task02ShortPower -/
/- ShortAbsorb -/
namespace Chowla02
open Finset Polynomial

/-- Cancel all lengths in a power inequality before extracting a root. -/
theorem shortAbsorb {A B L Z U C E : ℝ} {p : ℕ}
    (ha : 0 < A) (hb : 0 < B) (hl : 0 < L) (hz : 0 ≤ Z) (hc : 0 ≤ C) (hp : 0 < p)
    (hs : Z ≤ B) (he : Z^p*E ≤ A*L)
    (h : L * (max 0 (B*U-A*C))^p ≤ A^(p-1) * B^p * E) :
    U*Z ≤ (C+1)*A := by
  have hx : max 0 (B*U-A*C)*Z ≤ A*B := by
    apply le_of_pow_le_pow_left₀ (by omega : p ≠ 0) (by positivity)
    apply (mul_le_mul_iff_right₀ hl).mp
    rw [mul_pow, ← mul_assoc]
    refine (mul_le_mul_of_nonneg_right h (pow_nonneg hz p)).trans ?_
    rw [mul_assoc, mul_comm E]
    refine (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ A^(p-1)*B^p)).trans_eq ?_
    rw [mul_pow, show A^p = A^(p-1)*A by rw [← pow_succ, Nat.sub_add_cancel hp]]
    ring
  apply (mul_le_mul_iff_right₀ hb).mp
  have h₁ := (mul_le_mul_of_nonneg_right (le_max_right 0 (B*U-A*C)) hz).trans hx
  have h₂ := mul_le_mul_of_nonneg_left hs (show 0 ≤ A*C by positivity)
  linarith only [h₁,h₂]

theorem shortSqrt {d a : ℕ} (h : d ≤ 2*a) :
    Real.sqrt ((3:ℝ)^d) ≤ 3^a := by
  apply (Real.sqrt_le_iff).mpr
  rw [← pow_mul, mul_comm a 2]
  exact ⟨by positivity,pow_le_pow_right₀ (by norm_num) h⟩

end Chowla02

/- ShortBudget -/
namespace Chowla02
open Finset Polynomial

variable {m t d r s : ℕ}

theorem shortDegreeBudget (hl : 6*t ≤ d) (hu : d+8*t ≤ 4*m) :
    t + (m+(m-t)-d) + (t/2+t/2) + (d+1)/2 ≤ m + (m-2*t) := by
  omega

theorem shortCost (hr : 0 < r) (hm : m ≤ r*t) (hl : 6*t ≤ d) (hu : d+8*t ≤ 4*m)
    {K : ℝ} (hk : 0 ≤ K) (hc : ((2:ℝ)^s+1)*K ≤ 3^(t/2)) :
    ((3:ℝ)^(t/(2*r)))^(2*r) *
      (3^(m+(m-t)-d) * (2^s+3^(m/(2*r))) * K * Real.sqrt (3^d)) ≤
      3^m * 3^(m-2*t) := by
  have he : m/(2*r) ≤ t/2 := by
    apply (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr
    apply (Nat.mul_le_mul_right_iff hr).mp
    rw [Nat.mul_assoc]
    exact (Nat.div_mul_le_self m (2*r)).trans (hm.trans_eq (Nat.mul_comm _ _))
  have hd : ((2:ℝ)^s+3^(m/(2*r))) * K ≤ 3^(t/2+t/2) := by
    have hi : (1:ℝ) ≤ 3^(t/2) := one_le_pow₀ (by norm_num)
    calc
      _ ≤ ((2:ℝ)^s*3^(t/2)+3^(t/2)) * K := mul_le_mul_of_nonneg_right
        (add_le_add (le_mul_of_one_le_right (by positivity) hi)
          (pow_le_pow_right₀ (by norm_num) he)) hk
      _ = ((2:ℝ)^s+1)*K * 3^(t/2) := by ring
      _ ≤ _ := by rw [pow_add]; exact mul_le_mul_of_nonneg_right hc (by positivity)
  have h₁ : ((3:ℝ)^(t/(2*r)))^(2*r) ≤ 3^t := by
    rw [← pow_mul]
    exact pow_le_pow_right₀ (by norm_num) (Nat.div_mul_le_self t (2*r))
  have h₂ := shortSqrt (d := d) (a := (d+1)/2) (by omega)
  rw [mul_assoc (3^(m+(m-t)-d) : ℝ) (2^s+3^(m/(2*r)))]
  refine (mul_le_mul h₁ (mul_le_mul (mul_le_mul_of_nonneg_left hd (by positivity))
    h₂ (by positivity) (by positivity)) (by positivity) (by positivity)).trans ?_
  simp only [← pow_add]
  exact pow_le_pow_right₀ (by norm_num) (by have := shortDegreeBudget hl hu; omega)

end Chowla02

/- ShortMod -/
namespace Chowla02
open Polynomial Finset
open scoped Classical

variable {m t r : ℕ} {S : Finset R3} [Fintype (V3 m)]

theorem shortMod_collision (hS : ∀ P ∈ S, P.Monic ∧ Irreducible P)
    (hne : S.Nonempty) (hr : 0 < r) (hn : divThreshold 2 (2*r) ≤ m)
    (B₀ : Submodule (ZMod 3) (V3 (m-t))) [Fintype B₀] (c : R3) :
    ((shortCollisions (∏ P ∈ S,P) c (shortGoodPairs m t B₀ S)).card : ℝ) ≤
      (3:ℝ)^m * Fintype.card B₀ * (3^(m+(m-t)-(∏ P ∈ S,P).natDegree) *
        (2^S.card+3^(m/(2*r)))) := by
  have hD (U : R3) (hu : U ∈ basisBox (m+(m-t))) (hz : U ≠ 0) :
      (shortDivs (m-t) U).card ≤ 3^(m/(2*r)) := by
    have hd := (natDegree_lt_iff_degree_lt hz).mpr ((basisBox_mem _ _).mp hu)
    exact divUniform (by decide) (by omega) hn hz (by omega) (fun _ hb => (mem_filter.mp hb).2)
  have he := shortGood_collision m t B₀ hS hne c hD
  norm_cast
  refine he.trans ?_
  let d := (∏ P ∈ S,P).natDegree
  rw [mul_add (3^(m+(m-t)-d) : ℕ), mul_add ((3:ℕ)^m * Fintype.card B₀)]
  apply Nat.add_le_add
  · rw [pow_add]
    have hx : (3:ℕ)^(m-t-d) ≤ 3^(m+(m-t)-d) := Nat.pow_le_pow_right (by decide) (by omega)
    refine (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hx))).trans_eq ?_
    ring
  · exact le_of_eq (by ring)

end Chowla02

/- ShortPower -/
namespace Chowla02
open Polynomial Finset
open scoped Classical

variable (S : Finset R3) [∀ P : S, Fact (Irreducible P.val)]
  [∀ P : S, Fintype (AdjoinRoot P.val)] [∀ P : S, DecidableEq (AdjoinRoot P.val)]
  {m t r : ℕ} [Fintype (V3 m)] [Fintype (V3 t)]

theorem shortPower
    (hS : ∀ P ∈ S, P.Monic ∧ Irreducible P ∧ 2*t ≤ P.natDegree)
    (hne : S.Nonempty) (c : R3) (χ : AddChar (V3 m) ℂ)
    (hr : 0 < r) (hn : divThreshold 2 (2*r) ≤ m)
    (hm : 2*m ≤ r*t) (hl : 6*t ≤ (∏ P ∈ S,P).natDegree)
    (hu : (∏ P ∈ S,P).natDegree + 8*t ≤ 4*m)
    (hc : ((2:ℝ)^S.card+1)*(S.card * (r:ℝ)^(2*r)+(33*(r:ℝ))^S.card) ≤ 3^(t/2)) :
    ‖∑ w : V3 m, χ w * shortSingle S c w‖ * 3^(t/(2*r)) ≤ (S.card+1:ℝ) * 3^m := by
  obtain ⟨B,_,hb,hB⟩ := shortTwist m t χ
  let _ := boxFintype (m-t)
  let _ : Fintype B := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card] at hb
  let N := (3:ℝ)^m * Fintype.card B
  let T := shortGoodPairs m t B S
  let d := (∏ P ∈ S,P).natDegree
  let K := (S.card:ℝ) * (r:ℝ)^(2*r)+(33*(r:ℝ))^S.card
  let J := (3:ℝ)^(m+(m-t)-d) * (2^S.card+3^(m/(2*r)))
  let U := ‖∑ w : V3 m, χ w * shortSingle S c w‖
  have hn0 : 0 < N := by unfold N; positivity
  have hK : 0 ≤ K := by unfold K; positivity
  have hJ : 0 ≤ J := by unfold J; positivity
  have hT : (T.card:ℝ) ≤ N := by
    unfold T N
    exact_mod_cast shortGoodPairs_card m t B S
  have hf (P : R3) (hp : P ∈ S) : P.Monic ∧ Irreducible P :=
    ⟨(hS P hp).1,(hS P hp).2.1⟩
  have ha := shortCombine χ B hB (shortSingle S c) (shortSingle_bound S c)
    (show 2*t ≤ m by omega) (show t ≤ 2*t by omega) (by omega) hb
    (S := S) (fun P hp => ⟨(hf P hp).1.ne_zero,(hS P hp).2.2⟩)
    (shortResidue S c) (shortOne S t) (fun w b h =>
      (shortSingle_inner S c w b.val (fun P hp hv => h
        (mem_filter.mpr ⟨mem_univ _,P,hp,hv⟩))).le) r hr
  have hmo : (∑ x, |shortOne S t x|^(2*r)) ≤
      (3:ℝ)^(t*(2*r))*K*Real.sqrt (3^d) :=
    shortOneMoment S t r (fun P hp => (hf P hp).1)
      (fun P hp => by have := (hS P hp).2.2; omega) (by rw [mul_assoc]; omega)
  have hco : (((T ×ˢ T).filter fun z =>
      shortResidue S c z.1 = shortResidue S c z.2).card:ℝ) ≤ N * J := by
    rw [shortResidue_collisions (T := T) hf shortGood_unit c]
    exact shortMod_collision hf hne hr hn B c
  have hE : ((3:ℝ)^(t/(2*r)))^(2*r) * (J*K*Real.sqrt (3^d)) ≤ N*1 := by
    rw [mul_one]
    refine (shortCost hr (by omega : m ≤ r*t) hl hu hK hc).trans ?_
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hb) (by positivity)
  have hpow : 1 * (max 0 ((3:ℝ)^t * (U * Fintype.card B) - N * S.card))^(2*r) ≤
      N^(2*r-1)*((3:ℝ)^t)^(2*r)*(J*K*Real.sqrt (3^d)) := by
    simp only [Nat.add_sub_cancel] at ha
    rw [one_mul, show (3:ℝ)^t * (U * Fintype.card B) = 3^t * Fintype.card B * U by ring,
      show N * S.card = (3:ℝ)^m * S.card * Fintype.card B by unfold N; ring]
    refine ha.trans ((mul_le_mul (mul_le_mul (pow_le_pow_left₀ (by positivity) hT _) hco
      (by positivity) (by positivity)) hmo (sum_nonneg fun _ _ => by positivity)
        (by positivity)).trans_eq ?_)
    rw [← mul_assoc (N^(2*r-2)), ← pow_succ, show 2*r-2+1 = 2*r-1 by omega, pow_mul]
    ring
  have hres := shortAbsorb hn0 (by positivity) (by norm_num) (by positivity) (by positivity)
    (by omega) (pow_le_pow_right₀ (by norm_num) (Nat.div_le_self _ _)) hE hpow
  apply (mul_le_mul_iff_left₀ (by positivity : (0:ℝ) < Fintype.card B)).mp
  rw [mul_right_comm, mul_assoc ((S.card:ℝ)+1)]
  exact hres

end Chowla02

/- ShortFixed -/
namespace Chowla02
open Polynomial Finset
open scoped Classical

/-- Uniform upper bound for the moment cost when there are at most r factors. -/
def shortFixedCost (r : ℕ) : ℕ :=
  (2^r + 1) * (r * r^(2*r) + (33*r)^r)

noncomputable def shortFixedConst (r : ℕ) : ℝ :=
  (r : ℝ) + 1 + 3 ^ (max (divThreshold 2 (2*r)) (shortFixedCost r))

theorem shortFixedConst_pos (r : ℕ) : 0 < shortFixedConst r := by
  unfold shortFixedConst
  positivity

theorem shortFixedExponent {m t r : ℕ} (hr : 0 < r) (hm : 2*m ≤ r*t) :
    m/(r*r) ≤ t/(2*r) ∧ t/(2*r) ≤ t/2 := by
  constructor
  · apply (Nat.le_div_iff_mul_le (by positivity : 0 < 2*r)).mpr
    apply (Nat.mul_le_mul_right_iff hr).mp
    calc
      _ = 2 * (m/(r*r) * (r*r)) := by ring
      _ ≤ 2*m := Nat.mul_le_mul_left 2 (Nat.div_mul_le_self _ _)
      _ ≤ t*r := hm.trans_eq (Nat.mul_comm _ _)
  · apply (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr
    exact (Nat.mul_le_mul_left _ (show 2 ≤ 2*r by omega)).trans
      (Nat.div_mul_le_self _ _)

theorem shortFixedCard {S : Finset R3} {m t r : ℕ}
    (hS : ∀ P ∈ S, P.Monic ∧ Irreducible P ∧ 2*t ≤ P.natDegree)
    (ht : 0 < t) (hm : 2*m ≤ r*t) (hu : (∏ P ∈ S,P).natDegree + 8*t ≤ 4*m) :
    S.card ≤ r := by
  apply (Nat.mul_le_mul_right_iff (by omega : 0 < 2*t)).mp
  calc
    _ = ∑ _P ∈ S, 2*t := by rw [sum_const, smul_eq_mul]
    _ ≤ ∑ P ∈ S, P.natDegree := sum_le_sum fun P hp => (hS P hp).2.2
    _ = (∏ P ∈ S, P).natDegree :=
      (natDegree_prod S (fun P => P) (fun P hp => (hS P hp).1.ne_zero)).symm
    _ ≤ 2*(r*t) := by omega
    _ = r*(2*t) := by ring

theorem shortFixedCost_le {r s t : ℕ} (hr : 0 < r) (hs : s ≤ r)
    (ht : shortFixedCost r ≤ t/2) :
    ((2:ℝ)^s+1)*(s * (r:ℝ)^(2*r)+(33*(r:ℝ))^s) ≤ 3^(t/2) := by
  have h : (2^s+1)*(s*r^(2*r)+(33*r)^s) ≤ (3:ℕ)^(t/2) := by
    refine le_trans ?_ (ht.trans (Nat.lt_pow_self (by decide : 1 < 3)).le)
    exact Nat.mul_le_mul (Nat.add_le_add_right (Nat.pow_le_pow_right (by decide) hs) _)
      (Nat.add_le_add (Nat.mul_le_mul_right _ hs) (Nat.pow_le_pow_right (by omega) hs))
  exact_mod_cast h

section
variable (S : Finset R3) [∀ P : S, Fact (Irreducible P.val)]
  [∀ P : S, Fintype (AdjoinRoot P.val)] [∀ P : S, DecidableEq (AdjoinRoot P.val)]
  {m t r : ℕ} [Fintype (V3 m)]

theorem shortFixedTrivial (c : R3) (χ : AddChar (V3 m) ℂ) :
    ‖∑ w : V3 m, χ w * shortSingle S c w‖ ≤ (3:ℝ)^m := by
  refine (norm_sum_le _ _).trans ?_
  simp only [norm_mul, χ.norm_apply, one_mul]
  refine (sum_le_sum (fun w _ => shortSingle_bound S c w)).trans ?_
  rw [sum_const, card_univ, degreeLT_card_three, nsmul_eq_mul, mul_one,
    Nat.cast_pow, Nat.cast_ofNat]

/-- A fixed moment order gives a uniform power saving, including the finite
initial range and the degenerate case t = 0. -/
theorem shortFixedBound
    (hS : ∀ P ∈ S, P.Monic ∧ Irreducible P ∧ 2*t ≤ P.natDegree)
    (hne : S.Nonempty) (c : R3) (χ : AddChar (V3 m) ℂ)
    (hr : 0 < r) (hm : 2*m ≤ r*t) (hl : 6*t ≤ (∏ P ∈ S,P).natDegree)
    (hu : (∏ P ∈ S,P).natDegree + 8*t ≤ 4*m) :
    ‖∑ w : V3 m, χ w * shortSingle S c w‖ * 3^(m/(r*r)) ≤ shortFixedConst r * 3^m := by
  let n := max (divThreshold 2 (2*r)) (shortFixedCost r)
  by_cases h : m/(r*r) ≤ n
  · rw [mul_comm (shortFixedConst r)]
    refine mul_le_mul (shortFixedTrivial S c χ) ?_ (by positivity) (by positivity)
    exact (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 3) h).trans
      (le_add_of_nonneg_left (by positivity))
  obtain ⟨he,he'⟩ := shortFixedExponent hr hm
  have hn : divThreshold 2 (2*r) ≤ m :=
    (le_max_left _ _).trans ((le_of_not_ge h).trans (Nat.div_le_self _ _))
  have ht : shortFixedCost r < t/2 :=
    lt_of_le_of_lt (le_max_right _ _) ((lt_of_not_ge h).trans_le (he.trans he'))
  have hs := shortFixedCard hS (by omega) hm hu
  let _ := boxFintype t
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 3) he)
    (norm_nonneg _)).trans ?_
  refine (shortPower S hS hne c χ hr hn hm hl hu (shortFixedCost_le hr hs ht.le)).trans ?_
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact (add_le_add_left (show (S.card : ℝ) ≤ r by exact_mod_cast hs) 1).trans
    (le_add_of_nonneg_right (by positivity))

end

theorem shortFixed {r : ℕ} (hr : 0 < r) :
    ∃ Cr : ℝ, 0 < Cr ∧ ∀ {m t : ℕ} [Fintype (V3 m)] (S : Finset R3)
      [∀ P : S, Fact (Irreducible P.val)] [∀ P : S, Fintype (AdjoinRoot P.val)]
      [∀ P : S, DecidableEq (AdjoinRoot P.val)],
      (∀ P ∈ S, P.Monic ∧ Irreducible P ∧ 2*t ≤ P.natDegree) → S.Nonempty →
      ∀ (c : R3) (χ : AddChar (V3 m) ℂ), 2*m ≤ r*t →
        6*t ≤ (∏ P ∈ S,P).natDegree → (∏ P ∈ S,P).natDegree + 8*t ≤ 4*m →
        ‖∑ w : V3 m, χ w * shortSingle S c w‖ * 3^(m/(r*r)) ≤ Cr * 3^m := by
  refine ⟨shortFixedConst r, shortFixedConst_pos r, ?_⟩
  intro m t _ S _ _ _ hS hne c χ hm hl hu
  exact shortFixedBound S hS hne c χ hr hm hl hu

end Chowla02
