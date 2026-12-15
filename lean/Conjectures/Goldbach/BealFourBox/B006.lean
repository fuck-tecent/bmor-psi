import Mathlib
import Conjectures.Goldbach.BealFourBox.F000
import Conjectures.Goldbach.BealFourBox.F001
import Conjectures.Goldbach.OaiDec12B05ExtendedRiemannHypothesis.ArithPlace

/-
SPDX-License-Identifier: Apache-2.0
OpenAI/math, d8a83e95f2784780115951f4e26343f0de305676.
Adapted for v4.36.0 by cyanseek; files listed below combined,
scopes and dependencies adjusted, explicit proofs and data.
See https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/LICENSE
-/

-- OAI.NumberTheory.Beal.ScaledModel.ProfileRealization
section
section
noncomputable section
namespace OAI.NumberTheory.Beal.ScaledModel
open NumberField OAI.NumberTheory.Transcendence.Arith Cone ProbeCalculus Profile
variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ} (L : ScaledModel v κ)
structure RealizesProfile (W : World L.series) (c : Cut) (f : ℝ → ℝ)
    (x : W.Val (fun _ => 𝓞 K)) : Prop where
  typed : W.Typed c.I x
  floor : W.At 0 x
  has : W.Has (L.view c Shape.id 0 f) (fun j ω => L.glob j (x j ω))
end OAI.NumberTheory.Beal.ScaledModel
end
end
end

-- OAI.NumberTheory.Beal.Residue
section
section
noncomputable section
namespace OAI.NumberTheory.Beal
open NumberField
def ModO (K : Type*) [Field K] (n : ℕ) := 𝓞 K ⧸ Ideal.span {(n : 𝓞 K)}
deriving CommRing
variable {K : Type*} [Field K] {n : ℕ}
def modO (n : ℕ) : 𝓞 K →+* ModO K n := Ideal.Quotient.mk _
theorem modO_surjective : Function.Surjective (modO (K := K) n) := Ideal.Quotient.mk_surjective
theorem modO_eq_zero {x : 𝓞 K} : modO n x = 0 ↔ (n : 𝓞 K) ∣ x :=
  Ideal.Quotient.eq_zero_iff_mem.trans Ideal.mem_span_singleton
@[simp] theorem ModO.cast_self (n : ℕ) : (n : ModO K n) = 0 := by
  rw [← map_natCast (modO n), modO_eq_zero]
namespace ModO
@[simp] theorem smul_self (x : ModO K n) : n • x = 0 := by simp [nsmul_eq_mul]
def liftAdd {G : Type*} [AddGroup G] (f : 𝓞 K →+ G) (h : ∀ x : G, n • x = 0) :
    ModO K n →+ G :=
  (modO n).toAddMonoidHom.liftOfSurjective modO_surjective ⟨f, by
    intro x hx
    obtain ⟨y, rfl⟩ := modO_eq_zero.mp hx
    rw [← nsmul_eq_mul, AddMonoidHom.mem_ker, map_nsmul, h]⟩
@[simp] theorem liftAdd_modO {G : Type*} [AddGroup G] (f : 𝓞 K →+ G)
    (h : ∀ x : G, n • x = 0) (x : 𝓞 K) :
    liftAdd f h (modO n x) = f x :=
  AddMonoidHom.liftOfRightInverse_comp_apply ..
def lift {R : Type*} [Ring R] (f : 𝓞 K →+* R) (h : (n : R) = 0) :
    ModO K n →+* R :=
  Ideal.Quotient.lift _ f fun _ hx => by
    obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton.mp hx
    rw [map_mul, map_natCast, h, zero_mul]
@[simp] theorem lift_modO {R : Type*} [Ring R] (f : 𝓞 K →+* R)
    (h : (n : R) = 0) (x : 𝓞 K) :
    lift f h (modO n x) = f x := Eq.refl _
variable {ι : Type*} [Finite ι]
private def coords (b : Module.Basis ι ℤ (𝓞 K)) (n : ℕ) : ModO K n →+ (ι → ZMod n) :=
  liftAdd (AddMonoidHom.pi fun i => (Int.castAddHom _).comp (b.coord i).toAddMonoidHom)
    (fun _ => funext fun _ => by simp [nsmul_eq_mul])
private theorem coords_modO (b : Module.Basis ι ℤ (𝓞 K)) (n : ℕ) (x : 𝓞 K) (i : ι) :
    coords b n (modO n x) i = b.equivFun x i := by
  rw [coords, liftAdd_modO]
  rfl
def equiv (b : Module.Basis ι ℤ (𝓞 K)) (n : ℕ) : ModO K n ≃+ (ι → ZMod n) :=
  AddEquiv.ofBijective (coords b n) (by
    constructor
    · rw [injective_iff_map_eq_zero]
      intro x h
      obtain ⟨x, rfl⟩ := modO_surjective x
      have hd (i : ι) : (n : ℤ) ∣ b.equivFun x i :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp (by rw [← coords_modO, h]; rfl)
      choose y hy using hd
      rw [modO_eq_zero]
      refine ⟨b.equivFun.symm y, b.equivFun.injective ?_⟩
      rw [← nsmul_eq_mul, map_nsmul, b.equivFun.apply_symm_apply]
      exact funext fun i => by simp [hy]
    · intro z
      refine ⟨modO n (b.equivFun.symm fun i => ZMod.cast (z i)), ?_⟩
      funext i
      rw [coords_modO, b.equivFun.apply_symm_apply, ZMod.intCast_zmod_cast])
@[simp] theorem equiv_modO (b : Module.Basis ι ℤ (𝓞 K)) (n : ℕ) (x : 𝓞 K) (i : ι) :
    equiv b n (modO n x) i = b.equivFun x i :=
  coords_modO ..
instance [NumberField K] [NeZero n] : Finite (ModO K n) :=
  Finite.of_equiv _ (equiv (RingOfIntegers.basis K) n).symm.toEquiv
theorem card (K : Type*) [Field K] [NumberField K] (n : ℕ) :
    Nat.card (ModO K n) = n ^ Module.finrank ℚ K := by
  rw [Nat.card_congr (equiv (RingOfIntegers.basis K) n).toEquiv, Nat.card_fun,
    Nat.card_zmod, ← RingOfIntegers.rank, Module.finrank_eq_card_basis (RingOfIntegers.basis K),
    Nat.card_eq_fintype_card]
def rep (b : Module.Basis ι ℤ (𝓞 K)) (x : ModO K n) : 𝓞 K :=
  b.equivFun.symm fun i => ZMod.cast (equiv b n x i)
@[simp] theorem modO_rep (b : Module.Basis ι ℤ (𝓞 K)) (x : ModO K n) :
    modO n (rep b x) = x :=
  (equiv b n).injective (funext fun i => by
    rw [equiv_modO, rep, b.equivFun.apply_symm_apply, ZMod.intCast_zmod_cast])
theorem rep_bound (b : Module.Basis ι ℤ (𝓞 K)) [NeZero n] (x : ModO K n) (i : ι) :
    b.equivFun (rep b x) i ∈ Set.Ico 0 (n : ℤ) := by
  rw [rep, b.equivFun.apply_symm_apply, ZMod.cast_eq_val]
  exact ⟨Int.natCast_nonneg _, Int.ofNat_lt.mpr (ZMod.val_lt _)⟩
end ModO
end OAI.NumberTheory.Beal
end
end
end

-- OAI.NumberTheory.Beal.Frobenius
section
section
noncomputable section
open NumberField OAI.NumberTheory.Transcendence.Arith
namespace OAI.NumberTheory.Beal
variable {K : Type*} [Field K] [NumberField K] (v : FinPlace K)
def frob : Gal(K/ℚ) := Classical.epsilon fun σ =>
  ∀ x : 𝓞 K, v.abv (σ x - (x : K) ^ v.resPrime.val) < 1
theorem frob_spec [IsGalois ℚ K] : ∀ x : 𝓞 K,
    v.abv (frob v x - (x : K) ^ v.resPrime.val) < 1 := by
  have : Finite (𝓞 K ⧸ v.asIdeal) := by
    apply Nat.finite_of_card_ne_zero
    rw [← Submodule.cardQuot_apply, ← Ideal.absNorm_apply, v.absNorm_eq]
    exact pow_ne_zero _ v.resPrime.property.ne_zero
  let invariant := Algebra.isInvariant_of_isGalois ℤ ℚ K (𝓞 K)
  have : Algebra.IsInvariant ℤ (𝓞 K) Gal(K/ℚ) := ⟨fun b hb =>
    invariant.1 b fun g => by
      apply RingOfIntegers.coe_injective
      exact (algebraMap_galRestrict_apply ℤ g b).trans
        (congrArg (fun z : 𝓞 K => (z : K)) (hb g))⟩
  obtain ⟨σ,hσ⟩ := IsArithFrobAt.exists_of_isInvariant ℤ Gal(K/ℚ) v.asIdeal
  suffices ∃ σ : Gal(K/ℚ), ∀ x : 𝓞 K, v.abv (σ x - (x : K) ^ v.resPrime.val) < 1 from
    Classical.epsilon_spec this
  refine ⟨σ, fun x => ?_⟩
  have hcard : Nat.card (ℤ ⧸ v.asIdeal.under ℤ) = v.resPrime.val := by
    rw [← Submodule.cardQuot_apply, ← Ideal.absNorm_apply]
    rfl
  have hx := hσ x
  rw [hcard] at hx
  exact (v.abv_lt_one_iff (σ • x - x ^ v.resPrime.val)).mpr hx
end OAI.NumberTheory.Beal
end
end
end
