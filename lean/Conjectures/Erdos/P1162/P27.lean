import Conjectures.Erdos.P1162.P01
import Conjectures.Erdos.P1162.P05
import Conjectures.Erdos.P1162.P06
import Conjectures.Erdos.P1162.P08
import Conjectures.Erdos.P1162.P09
import Conjectures.Erdos.P1162.P11
import Conjectures.Erdos.P1162.P12
import Conjectures.Erdos.P1162.P14
import Conjectures.Erdos.P1162.P16
import Conjectures.Erdos.P1162.P17
import Conjectures.Erdos.P1162.P23
import Conjectures.Erdos.P1162.P24
import Conjectures.Erdos.P1162.P25
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.GroupWithZero.Units.Fintype
import Mathlib.Algebra.Module.ZMod
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finite.Perm
import Mathlib.Data.SetLike.Fintype
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finiteness
import Mathlib.GroupTheory.GroupAction.Jordan
import Mathlib.GroupTheory.IsPerfect
import Mathlib.GroupTheory.SpecificGroups.Alternating
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup
import Mathlib.GroupTheory.Sylow
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-
Adapted from plasma-ai/erdos-1162 (Apache-2.0 License).
-/

section M825
open Equiv MulAction
open scoped Pointwise

namespace Erdos1162

open WreathProduct

variable {w : ℕ} (U : Subgroup (Perm (Fin w))) [IsPretransitive U (Fin w)]
  {x : Fin w} {B : Set (Fin w)} (hB : IsMinimalBlock U x B) (hsize : Nat.card B = 4)

noncomputable abbrev quartetTranslationKernel :=
  ((WreathProduct.map (quartetPairing (inducedGroup (stabilizer U B) B) hsize).rangeRestrict).comp
    (hB.canonicalLabelling.imprimitiveEmbedding (Classical.arbitrary _))).ker

noncomputable def quartetTranslationCoordinates :
    quartetTranslationKernel U hB hsize →* Multiplicative (blockSystem U B → QuartetBinaryPlane) := by
  let : IsPreprimitive (inducedGroup (stabilizer U B) B) B := hB.isPreprimitive_inducedGroup
  let ρ := hB.canonicalLabelling.imprimitiveEmbedding (Classical.arbitrary _)
  let φ := (quartetPairing (inducedGroup (stabilizer U B) B) hsize).rangeRestrict
  let ψ := quartetPairingKernelBinaryEquiv (inducedGroup (stabilizer U B) B) hsize
  let c (i : blockSystem U B) := ψ.toMonoidHom.comp (WreathProduct.kernelCoordinate ρ φ i)
  exact {
    toFun k := Multiplicative.ofAdd (fun i => (c i k).toAdd)
    map_one' := by
      apply Multiplicative.toAdd.injective
      funext i
      change (c i 1).toAdd = 0
      exact congrArg Multiplicative.toAdd (map_one (c i))
    map_mul' k l := by
      apply Multiplicative.toAdd.injective
      funext i
      change (c i (k*l)).toAdd = (c i k).toAdd + (c i l).toAdd
      exact congrArg Multiplicative.toAdd (map_mul (c i) k l) }

theorem quartetTranslationCoordinates_injective :
    Function.Injective (quartetTranslationCoordinates U hB hsize) := by
  let : IsPreprimitive (inducedGroup (stabilizer U B) B) B := hB.isPreprimitive_inducedGroup
  let φ := (quartetPairing (inducedGroup (stabilizer U B) B) hsize).rangeRestrict
  intro a b h
  apply WreathProduct.pi_kernelCoordinate_injective
    (hB.canonicalLabelling.imprimitiveEmbedding_injective (Classical.arbitrary _)) φ
  funext i
  apply (quartetPairingKernelBinaryEquiv (inducedGroup (stabilizer U B) B) hsize).injective
  apply Multiplicative.toAdd.injective
  exact congrFun (congrArg Multiplicative.toAdd h) i

noncomputable abbrev quartetPairingCoordinateRepresentation :=
  wreathCoordinateRepresentation (quartetPairingWreath U hB hsize)
    (quartetPairingRepresentation.comp
      (quartetPairing (inducedGroup (stabilizer U B) B) hsize).range.subtype)

noncomputable def quartetTranslationSubrepresentation :
    Subrepresentation (quartetPairingCoordinateRepresentation U hB hsize) := by
  let : IsPreprimitive (inducedGroup (stabilizer U B) B) B := hB.isPreprimitive_inducedGroup
  let e := quartetTranslationCoordinates U hB hsize
  let S : AddSubgroup (blockSystem U B → QuartetBinaryPlane) := e.range.toAddSubgroup
  refine ⟨AddSubgroup.toZModSubmodule 2 S,?_⟩
  intro g v hv
  change Multiplicative.ofAdd v ∈ e.range at hv
  obtain ⟨k,hk⟩ := hv
  have hkv : (e k).toAdd = v := congrArg Multiplicative.toAdd hk
  obtain ⟨a,ha⟩ := QuotientGroup.mk'_surjective _ g
  change Multiplicative.ofAdd (quartetPairingCoordinateRepresentation U hB hsize g v) ∈ e.range
  refine ⟨MulAut.conjNormal a k,?_⟩
  apply Multiplicative.toAdd.injective
  funext i
  change (e (MulAut.conjNormal a k)).toAdd i = quartetPairingCoordinateRepresentation U hB hsize g v i
  rw [← ha, ← hkv, wreathCoordinateRepresentation_apply]
  exact quartet_original_kernel_coordinate_conj U hB hsize a i k

noncomputable def quartetTranslationKernelEquiv :
    quartetTranslationKernel U hB hsize ≃*
      Multiplicative (quartetTranslationSubrepresentation U hB hsize).toSubmodule := by
  let e := quartetTranslationCoordinates U hB hsize
  let S := quartetTranslationSubrepresentation U hB hsize
  let f : quartetTranslationKernel U hB hsize →* Multiplicative S.toSubmodule := {
    toFun k := Multiplicative.ofAdd ⟨(e k).toAdd,⟨k,rfl⟩⟩
    map_one' := by
      apply Multiplicative.toAdd.injective
      exact Subtype.ext (congrArg Multiplicative.toAdd (map_one e))
    map_mul' k l := by
      apply Multiplicative.toAdd.injective
      exact Subtype.ext (congrArg Multiplicative.toAdd (map_mul e k l)) }
  refine MulEquiv.ofBijective f ⟨?_,?_⟩
  · intro a b h
    apply quartetTranslationCoordinates_injective U hB hsize
    apply Multiplicative.toAdd.injective
    exact congrArg Subtype.val (congrArg Multiplicative.toAdd h)
  · intro v
    have hmem := v.toAdd.property
    change Multiplicative.ofAdd v.toAdd.val ∈ e.range at hmem
    obtain ⟨k,hk⟩ := hmem
    refine ⟨k,?_⟩
    apply Multiplicative.toAdd.injective
    exact Subtype.ext (congrArg Multiplicative.toAdd hk)

noncomputable def quartetTranslationDualRestriction :
    (quartetPairingCoordinateRepresentation U hB hsize).dual.IntertwiningMap
      (quartetTranslationSubrepresentation U hB hsize).toRepresentation.dual where
  toLinearMap := (quartetTranslationSubrepresentation U hB hsize).toSubmodule.subtype.dualMap
  isIntertwining' g := by
    apply LinearMap.ext
    intro f
    apply LinearMap.ext
    intro v
    rfl

theorem quartetTranslationDualRestriction_surjective :
    Function.Surjective (quartetTranslationDualRestriction U hB hsize) :=
  LinearMap.dualMap_surjective_of_injective Subtype.val_injective

noncomputable def quartetTranslationDualProjection [Fintype (blockSystem U B)]
    [DecidableEq (blockSystem U B)] :
    (wreathCoordinateRepresentation (quartetPairingWreath U hB hsize)
        (Representation.dual (quartetPairingRepresentation.comp
          (quartetPairing (inducedGroup (stabilizer U B) B) hsize).range.subtype))).IntertwiningMap
      (quartetTranslationSubrepresentation U hB hsize).toRepresentation.dual :=
  (quartetTranslationDualRestriction U hB hsize).comp
    (wreathCoordinateDualEquiv (quartetPairingWreath U hB hsize)
      (quartetPairingRepresentation.comp (quartetPairing (inducedGroup (stabilizer U B) B) hsize).range.subtype)).symm.toIntertwiningMap

theorem quartetTranslationDualProjection_surjective [Fintype (blockSystem U B)]
    [DecidableEq (blockSystem U B)] :
    Function.Surjective (quartetTranslationDualProjection U hB hsize) :=
  (quartetTranslationDualRestriction_surjective U hB hsize).comp
    ((wreathCoordinateDualEquiv (quartetPairingWreath U hB hsize)
      (quartetPairingRepresentation.comp (quartetPairing (inducedGroup (stabilizer U B) B) hsize).range.subtype)).symm.toLinearEquiv.surjective)

end Erdos1162
end M825

section M859
namespace Erdos1162

def IsGeneratedOverLargePrimeWith {n : ℕ} (d : ℕ) (H : Subgroup (Equiv.Perm (Fin n))) : Prop :=
  ∃ P, IsLargePrimeSubgroup P ∧ ∃ x : Fin d → Equiv.Perm (Fin n),
    H = P ⊔ Subgroup.closure (Set.range x)

theorem generatedOverLargePrimeCount_le (n d : ℕ) :
    Nat.card {H : Subgroup (Equiv.Perm (Fin n)) // IsGeneratedOverLargePrimeWith d H} ≤
      largePrimeSubgroupCount n * n.factorial ^ d := by
  let G := Equiv.Perm (Fin n)
  let A := {P : Subgroup G // IsLargePrimeSubgroup P}
  let B := {H : Subgroup G // IsGeneratedOverLargePrimeWith d H}
  let f (c : A × (Fin d → G)) : B :=
    ⟨c.1.val ⊔ Subgroup.closure (Set.range c.2), c.1.val, c.1.property, c.2, rfl⟩
  have hsurj : Function.Surjective f := by
    rintro ⟨H, P, hP, x, rfl⟩
    exact ⟨(⟨P, hP⟩, x), rfl⟩
  simpa only [largePrimeSubgroupCount, G, A, B, Nat.card_prod, Nat.card_fun, Nat.card_fin,
    Nat.card_perm] using Nat.card_le_card_of_surjective f hsurj

theorem isGeneratedOverLargePrime_of_isLargePrime {n : ℕ} (d : ℕ)
    {H : Subgroup (Equiv.Perm (Fin n))} (hH : IsLargePrimeSubgroup H) :
    IsGeneratedOverLargePrimeWith d H := by
  refine ⟨H, hH, fun _ => 1, (sup_eq_left.mpr ?_).symm⟩
  apply (Subgroup.closure_le H).mpr
  rintro _ ⟨_, rfl⟩
  exact H.one_mem

end Erdos1162
end M859

section M888
open Equiv

namespace Erdos1162

open NormalEpimorphismCoordinates

private abbrev p888_S4 := Perm (Fin 4)
private abbrev K4 := quartetPairingOnFour.ker

private noncomputable def kleinCoordinates : K4 ≃* Multiplicative (Fin 2 → ZMod 2) :=
  (MulEquiv.subgroupCongr quartetPairingOnFour_ker).trans kleinBlockBinaryEquiv

local instance kleinCommGroup : CommGroup ↥quartetPairingOnFour.ker :=
  { (inferInstance : Group ↥quartetPairingOnFour.ker) with
    mul_comm := fun x y => by
      let e := (MulEquiv.subgroupCongr quartetPairingOnFour_ker).trans kleinBlockBinaryEquiv
      apply e.injective
      simp only [map_mul]
      exact mul_comm _ _ }

private theorem card_klein_pairing_ker : Nat.card K4 = 4 := by
  change Nat.card ↥quartetPairingOnFour.ker = 4
  rw [quartetPairingOnFour_ker,card_kleinBlock]

private theorem klein_minimal_normal (N : Subgroup p888_S4) (hN : N.Normal) (h : N ≤ K4) :
    N = ⊥ ∨ N = K4 := by
  by_cases hbot : N = ⊥
  · exact Or.inl hbot
  · exact Or.inr (le_antisymm h (quartetPairingOnFour_ker_le_of_ne_bot N hN hbot))

private abbrev distinguishedSwap : p888_S4 := swap 0 1
private abbrev distinguishedInvolution : p888_S4 := distinguishedSwap * swap 2 3

private theorem distinguished_fixed_points :
    ∀ x : p888_S4, (∀ i : Fin 3, quartetPairFun x i = i) →
      distinguishedSwap*x*distinguishedSwap⁻¹ = x →
      x = 1 ∨ x = distinguishedInvolution := by decide

private theorem distinguished_conjugates :
    ∀ x : p888_S4, (∀ i : Fin 3, quartetPairFun x i = i) →
      x = 1 ∨ ∃ s : p888_S4, s*distinguishedInvolution*s⁻¹ = x := by decide

private theorem klein_conjugation_centralizer (e : K4 ≃* K4)
    (he : ∀ s : p888_S4, ∀ k : K4, e (MulAut.conjNormal s k) = MulAut.conjNormal s (e k)) :
    e = MulEquiv.refl K4 := by
  let k : K4 := ⟨distinguishedInvolution,MonoidHom.mem_ker.mpr (by decide)⟩
  have hkn : k ≠ 1 := fun h => (by decide : distinguishedInvolution ≠ 1) (congrArg Subtype.val h)
  have hfix : MulAut.conjNormal distinguishedSwap k = k := Subtype.ext (by decide)
  have hfix' : distinguishedSwap*(e k).val*distinguishedSwap⁻¹ = (e k).val := by
    have h := he distinguishedSwap k
    rw [hfix] at h
    exact congrArg Subtype.val h.symm
  have hpair (x : K4) (i : Fin 3) : quartetPairFun x.val i = i :=
    congrArg (fun p : Perm (Fin 3) => p i) (MonoidHom.mem_ker.mp x.property)
  have hek : e k = k := by
    rcases distinguished_fixed_points (e k).val (hpair (e k)) hfix' with h | h
    · exact False.elim (hkn (e.map_eq_one_iff.mp (Subtype.ext h)))
    · exact Subtype.ext h
  apply MulEquiv.ext
  intro x
  rcases distinguished_conjugates x.val (hpair x) with h | ⟨s,hs⟩
  · have hx : x = 1 := Subtype.ext h
    rw [hx,map_one,map_one]
  · have hx : MulAut.conjNormal s k = x := Subtype.ext hs
    rw [← hx,he,hek]
    rfl

variable {J : Type*} [Group J]

private abbrev FourEpi (J : Type*) [Group J] := {f : J →* p888_S4 // Function.Surjective f}

private theorem secondDerived_image (f : FourEpi J) :
    (Subgroup.derivedSeries J 2).map f.val = K4 :=
  (map_derivedSeries_eq f.property 2).trans symmetric_four_secondDerived_eq_pairing_ker

private abbrev restrictFour (f : FourEpi J) : Subgroup.derivedSeries J 2 →* K4 :=
  restrict (Subgroup.derivedSeries J 2) K4 secondDerived_image f

private abbrev fourCoordinates {n : ℕ} (f : Fin n → FourEpi J) :
    Subgroup.derivedSeries J 2 →* (Fin n → K4) :=
  coordinates (Subgroup.derivedSeries J 2) K4 secondDerived_image f

private abbrev onCoordinate {n : ℕ} (q : (Fin n → K4) →* K4) (i : Fin n) : K4 →* K4 :=
  q.comp (MonoidHom.mulSingle (fun _ : Fin n => K4) i)

private theorem four_factor_equivariance {n : ℕ} {f : Fin n → FourEpi J}
    (hs : Function.Surjective (fourCoordinates f)) (g : FourEpi J)
    (q : (Fin n → K4) →* K4) (hq : q.comp (fourCoordinates f) = restrictFour g)
    (a : J) (x : Fin n → K4) :
    q (fun i => MulAut.conjNormal ((f i).val a) (x i)) = MulAut.conjNormal (g.val a) (q x) := by
  obtain ⟨y,rfl⟩ := hs x
  let z := MulAut.conjNormal a y
  have hz : (fun i => MulAut.conjNormal ((f i).val a) (fourCoordinates f y i)) =
      fourCoordinates f z := by
    funext i
    apply Subtype.ext
    simp only [coordinates_apply,MulAut.conjNormal_apply]
    change (f i).val a * (f i).val y.val * ((f i).val a)⁻¹ =
      (f i).val (a*y.val*a⁻¹)
    rw [map_mul,map_mul,map_inv]
  rw [hz]
  have ha (x : Subgroup.derivedSeries J 2) : q (fourCoordinates f x) = restrictFour g x :=
    DFunLike.congr_fun hq x
  rw [ha,ha]
  apply Subtype.ext
  change g.val (a*y.val*a⁻¹) = g.val a * g.val y.val * (g.val a)⁻¹
  rw [map_mul,map_mul,map_inv]

private theorem four_coordinate_equivariance {n : ℕ} {f : Fin n → FourEpi J}
    (hs : Function.Surjective (fourCoordinates f)) (g : FourEpi J)
    (q : (Fin n → K4) →* K4) (hq : q.comp (fourCoordinates f) = restrictFour g)
    (i : Fin n) (a : J) (x : K4) :
    onCoordinate q i (MulAut.conjNormal ((f i).val a) x) =
      MulAut.conjNormal (g.val a) (onCoordinate q i x) := by
  have h := four_factor_equivariance hs g q hq a (Pi.mulSingle i x)
  have he : (fun j => MulAut.conjNormal ((f j).val a) (Pi.mulSingle (M := fun _ : Fin n => K4) i x j)) =
      Pi.mulSingle i (MulAut.conjNormal ((f i).val a) x) := by
    funext j
    by_cases hij : j = i
    · subst j
      simp
    · simp [hij]
  rw [he] at h
  exact h

private theorem four_coordinate_bijective {f g : FourEpi J} (p : K4 →* K4)
    (h : ∀ a : J, ∀ x : K4,
      p (MulAut.conjNormal (f.val a) x) = MulAut.conjNormal (g.val a) (p x))
    (hp : p ≠ 1) : Function.Bijective p := by
  let L := p.ker.map K4.subtype
  have hLn : L.Normal := by
    constructor
    rintro _ ⟨x,hx,rfl⟩ s
    obtain ⟨a,rfl⟩ := f.property s
    refine ⟨MulAut.conjNormal (f.val a) x,?_ ,rfl⟩
    change p (MulAut.conjNormal (f.val a) x) = 1
    rw [h,MonoidHom.mem_ker.mp hx,map_one]
  have hLK : L ≤ K4 := by
    rintro _ ⟨x,_,rfl⟩
    exact x.property
  have hL : L = ⊥ := by
    rcases klein_minimal_normal L hLn hLK with hb | ht
    · exact hb
    · exfalso
      apply hp
      apply MonoidHom.ext
      intro x
      have hx : x.val ∈ L := by rw [ht]; exact x.property
      obtain ⟨y,hy,he⟩ := hx
      have hxy : y = x := Subtype.ext he
      exact MonoidHom.mem_ker.mp (hxy ▸ hy)
  have hi : Function.Injective p := (MonoidHom.ker_eq_bot_iff p).mp (by
    apply eq_bot_iff.mpr
    intro x hx
    have hm : x.val ∈ L := ⟨x,hx,rfl⟩
    rw [hL] at hm
    exact Subgroup.mem_bot.mpr (Subtype.ext (Subgroup.mem_bot.mp hm)))
  exact ⟨hi,Finite.surjective_of_injective hi⟩

private theorem four_equivariant_iso_unique {f g : FourEpi J} (a b : K4 ≃* K4)
    (ha : ∀ x : J, ∀ v : K4, a (MulAut.conjNormal (f.val x) v) = MulAut.conjNormal (g.val x) (a v))
    (hb : ∀ x : J, ∀ v : K4, b (MulAut.conjNormal (f.val x) v) = MulAut.conjNormal (g.val x) (b v)) :
    a = b := by
  let c := a.trans b.symm
  have hc : c = MulEquiv.refl K4 := by
    apply klein_conjugation_centralizer
    intro s v
    obtain ⟨x,rfl⟩ := f.property s
    apply b.injective
    change b (b.symm (a (MulAut.conjNormal (f.val x) v))) =
      b (MulAut.conjNormal (f.val x) (b.symm (a v)))
    rw [b.apply_symm_apply,hb,b.apply_symm_apply,ha]
  apply MulEquiv.ext
  intro v
  have hv : b.symm (a v) = v := DFunLike.congr_fun hc v
  simpa using congrArg b hv

private theorem four_equal_coordinate_support {n : ℕ} {f : Fin n → FourEpi J}
    (hs : Function.Surjective (fourCoordinates f)) (g h : FourEpi J)
    (p q : (Fin n → K4) →* K4) (hp : p.comp (fourCoordinates f) = restrictFour g)
    (hq : q.comp (fourCoordinates f) = restrictFour h)
    (hsupp : ∀ i : Fin n, onCoordinate p i ≠ 1 ↔ onCoordinate q i ≠ 1) :
    (restrictFour g).ker = (restrictFour h).ker := by
  have ep (i : Fin n) := four_coordinate_equivariance hs g p hp i
  have eq (i : Fin n) := four_coordinate_equivariance hs h q hq i
  by_cases hn : ∃ i : Fin n, onCoordinate p i ≠ 1
  · obtain ⟨i,hi⟩ := hn
    let a := MulEquiv.ofBijective (onCoordinate p i) (four_coordinate_bijective _ (ep i) hi)
    let b := MulEquiv.ofBijective (onCoordinate q i)
      (four_coordinate_bijective _ (eq i) ((hsupp i).mp hi))
    have ha (x : J) (v : K4) :
        a.symm (MulAut.conjNormal (g.val x) v) =
          MulAut.conjNormal ((f i).val x) (a.symm v) := by
      apply a.injective
      have he := ep i x (a.symm v)
      change a (MulAut.conjNormal ((f i).val x) (a.symm v)) =
        MulAut.conjNormal (g.val x) (a (a.symm v)) at he
      rw [a.apply_symm_apply,he,a.apply_symm_apply]
    have hb (x : J) (v : K4) :
        b.symm (MulAut.conjNormal (h.val x) v) =
          MulAut.conjNormal ((f i).val x) (b.symm v) := by
      apply b.injective
      have he := eq i x (b.symm v)
      change b (MulAut.conjNormal ((f i).val x) (b.symm v)) =
        MulAut.conjNormal (h.val x) (b (b.symm v)) at he
      rw [b.apply_symm_apply,he,b.apply_symm_apply]
    have he : a.symm.toMonoidHom.comp p = b.symm.toMonoidHom.comp q := by
      apply MonoidHom.functions_ext' (M := fun _ : Fin n => K4) K4 _ _
      intro j
      change a.symm.toMonoidHom.comp (onCoordinate p j) =
        b.symm.toMonoidHom.comp (onCoordinate q j)
      by_cases hj : onCoordinate p j = 1
      · have hj' : onCoordinate q j = 1 := by
          by_contra hne
          exact ((hsupp j).mpr hne) hj
        rw [hj,hj']
        apply MonoidHom.ext
        intro x
        simp
      · let c := MulEquiv.ofBijective (onCoordinate p j) (four_coordinate_bijective _ (ep j) hj)
        let d := MulEquiv.ofBijective (onCoordinate q j)
          (four_coordinate_bijective _ (eq j) ((hsupp j).mp hj))
        have hcd : c.trans a.symm = d.trans b.symm :=
          four_equivariant_iso_unique (f := f j) (g := f i) _ _
            (fun x v => by
              change a.symm (onCoordinate p j (MulAut.conjNormal ((f j).val x) v)) = _
              rw [ep j,ha]
              rfl)
            (fun x v => by
              change b.symm (onCoordinate q j (MulAut.conjNormal ((f j).val x) v)) = _
              rw [eq j,hb]
              rfl)
        exact congrArg MulEquiv.toMonoidHom hcd
    ext x
    simp only [MonoidHom.mem_ker]
    have hx := DFunLike.congr_fun he (fourCoordinates f x)
    change a.symm (p (fourCoordinates f x)) = b.symm (q (fourCoordinates f x)) at hx
    rw [show p (fourCoordinates f x) = restrictFour g x from DFunLike.congr_fun hp x,
      show q (fourCoordinates f x) = restrictFour h x from DFunLike.congr_fun hq x] at hx
    rw [← a.symm.map_eq_one_iff, hx, b.symm.map_eq_one_iff]
  · have he : p = q := by
      apply MonoidHom.functions_ext' (M := fun _ : Fin n => K4) K4 _ _
      intro i
      change onCoordinate p i = onCoordinate q i
      have hi : onCoordinate p i = 1 := by
        by_contra hne
        exact hn ⟨i,hne⟩
      have hi' : onCoordinate q i = 1 := by
        by_contra hne
        exact ((hsupp i).mpr hne) hi
      rw [hi,hi']
    rw [← hp, ← hq, he]

theorem natural_four_epimorphism_card_le {b : ℕ} (J : Subgroup (Perm (Fin b))) :
    Nat.card {f : J →* Perm (Fin 4) // Function.Surjective f} ≤
      2^(b/4) * Nat.card (Perm (Fin 4) ≃* Perm (Fin 4)) := by
  classical
  have hk : 1 < Nat.card K4 := by rw [card_klein_pairing_ker]; decide
  obtain ⟨n,f,hf,hfactor⟩ := exists_surjective_coordinates (Subgroup.derivedSeries J 2) K4
    secondDerived_image hk klein_minimal_normal
  choose q hq using hfactor
  let label (g : FourEpi J) (i : Fin n) := decide (onCoordinate (q g) i ≠ 1)
  have hlabel (g h : FourEpi J) (he : label g = label h) : g.val.ker = h.val.ker := by
    apply symmetric_four_ker_eq_of_secondDerivedMap_ker_eq g.val h.val g.property h.property
    apply four_equal_coordinate_support hf g h (q g) (q h) (hq g) (hq h)
    intro i
    have he' := congrFun he i
    change decide (onCoordinate (q g) i ≠ 1) = decide (onCoordinate (q h) i ≠ 1) at he'
    exact decide_eq_decide.mp he'
  have hc := card_surjective_le_card_mul_card_mulAut label hlabel
  rw [Nat.card_fun,Nat.card_fin,show Nat.card Bool = 2 by simp] at hc
  let Bin := Multiplicative (Fin 2 → ZMod 2)
  let e := MulEquiv.piCongrRight (fun _ : Fin n => kleinCoordinates)
  let π : Subgroup.derivedSeries J 2 →* (Fin n → Bin) := e.toMonoidHom.comp (fourCoordinates f)
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hbin : Nat.card Bin = 2^2 := by
    change Nat.card (Fin 2 → ZMod 2) = _
    simp
  have hp : IsPGroup 2 (Fin n → Bin) := IsPGroup.of_card (n := 2*n) (by
    rw [Nat.card_fun,Nat.card_fin,hbin,pow_mul])
  have hsize := card_le_pow_of_surjective_of_isPGroup (Y := Fin b) π (e.surjective.comp hf) hp
  rw [Nat.card_fun,Nat.card_fin,Nat.card_fin,hbin,← pow_mul] at hsize
  have hn : 2*n ≤ b/2 := (Nat.pow_le_pow_iff_right (by decide : 1 < (2:ℕ))).mp hsize
  exact hc.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega)))

theorem natural_four_quotient_maps_real_le {b : ℕ} (J : Subgroup (Perm (Fin b))) :
    (Nat.card (OrbitQuotientMap J (Perm (Fin 4))) : ℝ) ≤
      Nat.card (OrbitQuotientMap J (Perm (Fin 3))) +
        Nat.card (Perm (Fin 4) ≃* Perm (Fin 4)) * (2:ℝ)^((1/4:ℝ)*b) := by
  have h := (card_orbitQuotientMap_perm_four_le J).trans
    (Nat.add_le_add_left (natural_four_epimorphism_card_le J) _)
  apply (Nat.cast_le.mpr h).trans
  push_cast
  rw [mul_comm ((2:ℝ)^(b/4 : ℕ)),← Real.rpow_natCast]
  apply add_le_add_right
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  have hb : ((b/4:ℕ):ℝ) ≤ (b:ℝ)/4 := Nat.cast_div_le
  simpa only [div_eq_inv_mul,one_div,mul_one] using hb

end Erdos1162
end M888

section M964
open Equiv
open scoped BigOperators

namespace Erdos1162

open WreathProduct

private theorem card_three_cases {G : Type} [Group G] [Finite G]
    (hG : Nat.card G = 3) (a : G) (ha : a ≠ 1) (x : G) :
    x = 1 ∨ x = a ∨ x = a⁻¹ := by
  classical
  let : Fintype G := Fintype.ofFinite G
  have ha₃ : a ^ 3 = 1 := by simpa only [hG] using (pow_card_eq_one' (x := a))
  have hinv : a⁻¹ ≠ a := by
    intro he
    apply ha
    have h₂ : a ^ 2 = 1 := by
      calc
        _ = a⁻¹*a := by rw [pow_two,he]
        _ = 1 := inv_mul_cancel _
    rw [show (3 : ℕ) = 2+1 by decide,pow_succ,h₂,one_mul] at ha₃
    exact ha₃
  have hne : (1 : G) ∉ ({a,a⁻¹} : Finset G) := by
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or]
    exact ⟨ha.symm,fun he => ha (inv_eq_one.mp he.symm)⟩
  have hcard : ({1,a,a⁻¹} : Finset G).card = Fintype.card G := by
    rw [← Nat.card_eq_fintype_card,hG,Finset.card_insert_of_notMem hne,
      Finset.card_insert_of_notMem (by simpa only [Finset.mem_singleton] using hinv.symm),
      Finset.card_singleton]
  have hx : x ∈ ({1,a,a⁻¹} : Finset G) :=
    (Finset.eq_univ_of_card _ hcard).symm ▸ Finset.mem_univ x
  simpa only [Finset.mem_insert,Finset.mem_singleton] using hx

def twoTripleDiagonalSigns : (ℤˣ × Perm (Fin 2)) →* TwoTripleSignedWreath where
  toFun p := ⟨fun _ => p.1,p.2⟩
  map_one' := rfl
  map_mul' _ _ := rfl

theorem twoTripleDiagonalSigns_injective : Function.Injective twoTripleDiagonalSigns := by
  intro x y h
  exact Prod.ext
    (congrArg (fun w : TwoTripleSignedWreath => w.left 0) h)
    (congrArg (fun w : TwoTripleSignedWreath => w.right) h)

theorem card_twoTripleDiagonalSigns_range : Nat.card twoTripleDiagonalSigns.range = 4 := by
  rw [← Nat.card_congr (MonoidHom.ofInjective twoTripleDiagonalSigns_injective).toEquiv,
    Nat.card_prod,Nat.card_perm,Nat.card_fin,Nat.card_eq_fintype_card (α := ℤˣ),Fintype.card_units_int]
  decide

private def conjugatedRotationPair (c v : Fin 2 → Perm (Fin 3)) (σ : Perm (Fin 2)) :
    Fin 2 → Perm (Fin 3) :=
  fun i => c i * v (σ⁻¹ • i) * (c i)⁻¹

private theorem same_sign_of_line_test :
    ∀ (v c : Fin 2 → Perm (Fin 3)) (σ : Perm (Fin 2)),
      (∀ i, v i ≠ 1 ∧ Equiv.Perm.sign (v i) = 1) →
      (conjugatedRotationPair c v σ = v ∨
        conjugatedRotationPair c v σ = fun i => (v i)⁻¹) →
      Equiv.Perm.sign (c 0) = Equiv.Perm.sign (c 1) := by decide

namespace TwoTripleWreathChart

variable {U : Subgroup (Perm (Fin 6))} (B : TwoTripleWreathChart U)

private theorem line_conjugation_cases (N : Subgroup U) [N.Normal]
    (hN : N ≤ B.rotations) (h3 : Nat.card N = 3) (a : N) (ha : a ≠ 1) (g : U) :
    let k := Subgroup.inclusion hN a
    MulAut.conjNormal g k = k ∨ MulAut.conjNormal g k = k⁻¹ := by
  have hne : MulAut.conjNormal g a ≠ 1 :=
    fun he => ha ((MulAut.conjNormal g).injective (he.trans ((MulAut.conjNormal g).map_one).symm))
  rcases (card_three_cases h3 a ha (MulAut.conjNormal g a)).resolve_left hne with h | h
  · left
    exact congrArg (Subgroup.inclusion hN) h
  · right
    exact congrArg (Subgroup.inclusion hN) h

theorem coordinates_nontrivial_of_invariant_line (N : Subgroup U) [N.Normal]
    (hN : N ≤ B.rotations) (h3 : Nat.card N = 3) (a : N) (ha : a ≠ 1) (i : Fin 2) :
    B.rotationCoordinates (Subgroup.inclusion hN a) i ≠ 1 := by
  intro hi
  let k := Subgroup.inclusion hN a
  obtain ⟨g,hg⟩ := B.swap_realized
  have h := B.rotationCoordinates_conj_val g k i
  have hc : B.rotationCoordinates (MulAut.conjNormal g k) i = 1 := by
    rcases B.line_conjugation_cases N hN h3 a ha g with h' | h'
    · rw [h']
      exact hi
    · rw [h',map_inv]
      change (B.rotationCoordinates k i)⁻¹ = 1
      rw [hi,inv_one]
  let j := (B.ρ g).right⁻¹ • i
  have hj : j ≠ i := by
    rw [show j = (Equiv.swap (0 : Fin 2) 1)⁻¹ • i by rw [← hg]]
    fin_cases i <;> decide
  have hk : B.rotationCoordinates k j = 1 := by
    rw [hc, Subgroup.coe_one] at h
    change (1 : Perm (Fin 3)) =
      (B.ρ g).left i * (B.rotationCoordinates k j).val * ((B.ρ g).left i)⁻¹ at h
    apply Subtype.ext
    have he := congrArg (fun x => ((B.ρ g).left i)⁻¹ * x * (B.ρ g).left i) h.symm
    simpa only [Subgroup.coe_one,mul_assoc,inv_mul_cancel_left,inv_mul_cancel,mul_one,one_mul] using he
  have hin : Subgroup.inclusion hN a = 1 := by
    apply B.rotationCoordinates_injective
    rw [map_one]
    funext t
    change B.rotationCoordinates k t = 1
    have htwo : ∀ i j t : Fin 2, i ≠ j → t = i ∨ t = j := by decide
    have ht := htwo i j t hj.symm
    exact ht.elim (fun h => h ▸ hi) (fun h => h ▸ hk)
  exact ha (Subgroup.inclusion_injective hN (hin.trans ((Subgroup.inclusion hN).map_one).symm))

theorem signed_range_le_diagonal_of_invariant_line (N : Subgroup U) [N.Normal]
    (hN : N ≤ B.rotations) (h3 : Nat.card N = 3) :
    B.signed.range ≤ twoTripleDiagonalSigns.range := by
  let : Nontrivial N := Finite.one_lt_card_iff_nontrivial.mp (by rw [h3]; decide)
  obtain ⟨a,ha⟩ := exists_ne (1 : N)
  let k := Subgroup.inclusion hN a
  rintro _ ⟨g,rfl⟩
  let v : Fin 2 → Perm (Fin 3) := fun i => (B.rotationCoordinates k i).val
  let c := (B.ρ g).left
  have hv (i : Fin 2) : v i ≠ 1 ∧ Equiv.Perm.sign (v i) = 1 :=
    ⟨fun h => B.coordinates_nontrivial_of_invariant_line N hN h3 a ha i (Subtype.ext h),
      (B.rotationCoordinates k i).property⟩
  have hc : conjugatedRotationPair c v (B.ρ g).right = v ∨
      conjugatedRotationPair c v (B.ρ g).right = fun i => (v i)⁻¹ := by
    rcases B.line_conjugation_cases N hN h3 a ha g with h | h
    · left
      funext i
      have hi := B.rotationCoordinates_conj_val g k i
      change (B.rotationCoordinates (MulAut.conjNormal g k) i).val =
        conjugatedRotationPair c v (B.ρ g).right i at hi
      rw [show MulAut.conjNormal g k = k from h] at hi
      exact hi.symm
    · right
      funext i
      have hi := B.rotationCoordinates_conj_val g k i
      change (B.rotationCoordinates (MulAut.conjNormal g k) i).val =
        conjugatedRotationPair c v (B.ρ g).right i at hi
      rw [show MulAut.conjNormal g k = k⁻¹ from h,map_inv] at hi
      exact hi.symm
  have hsign := same_sign_of_line_test v c (B.ρ g).right hv hc
  refine ⟨(Equiv.Perm.sign (c 0),(B.ρ g).right),?_⟩
  apply SemidirectProduct.ext
  · funext i
    change Equiv.Perm.sign (c 0) = Equiv.Perm.sign (c i)
    fin_cases i
    · rfl
    · exact hsign
  · rfl

theorem card_signed_range_le_four_of_invariant_line (N : Subgroup U) [N.Normal]
    (hN : N ≤ B.rotations) (h3 : Nat.card N = 3) :
    Nat.card B.signed.range ≤ 4 := by
  rw [← card_twoTripleDiagonalSigns_range]
  exact Nat.card_le_card_of_injective (Subgroup.inclusion (B.signed_range_le_diagonal_of_invariant_line N hN h3))
    (Subgroup.inclusion_injective _)

theorem signed_range_square_eq_one_of_invariant_line (N : Subgroup U) [N.Normal]
    (hN : N ≤ B.rotations) (h3 : Nat.card N = 3) (q : B.signed.range) : q ^ 2 = 1 := by
  obtain ⟨p,hp⟩ := B.signed_range_le_diagonal_of_invariant_line N hN h3 q.property
  have hpow : p ^ 2 = 1 := by
    apply Prod.ext
    · change p.1 ^ 2 = 1
      simpa only [Nat.card_eq_fintype_card,Fintype.card_units_int] using (pow_card_eq_one' (x := p.1))
    · change p.2 ^ 2 = 1
      simpa only [Nat.card_perm,Nat.card_fin,show (2 : ℕ).factorial = 2 by decide] using
        (pow_card_eq_one' (x := p.2))
  apply Subtype.ext
  rw [Subgroup.coe_pow,Subgroup.coe_one,← hp,← map_pow,hpow,map_one]

private theorem odd_conjugation_inverts_rotation :
    ∀ a b : Perm (Fin 3), Equiv.Perm.sign a = -1 → Equiv.Perm.sign b = 1 →
      a*b*a⁻¹ = b⁻¹ := by decide

theorem exists_inverting_element_of_invariant_line (N : Subgroup U) [N.Normal]
    (hN : N ≤ B.rotations) (h3 : Nat.card N = 3) (h4 : Nat.card B.signed.range = 4) :
    ∃ g : U, ∀ a : B.rotations, MulAut.conjNormal g a = a⁻¹ := by
  have hle := B.signed_range_le_diagonal_of_invariant_line N hN h3
  have he : B.signed.range = twoTripleDiagonalSigns.range :=
    Subgroup.eq_of_le_of_card_ge hle
      (by rw [h4,card_twoTripleDiagonalSigns_range])
  have hm : twoTripleDiagonalSigns (-1,1) ∈ B.signed.range :=
    he.symm ▸ ⟨(-1,1),rfl⟩
  obtain ⟨g,hg⟩ := hm
  have hright : (B.ρ g).right = 1 :=
    congrArg (fun p : TwoTripleSignedWreath => p.right) hg
  have hleft (i : Fin 2) : Equiv.Perm.sign ((B.ρ g).left i) = -1 :=
    congrArg (fun p : TwoTripleSignedWreath => p.left i) hg
  refine ⟨g,fun a => B.rotationCoordinates_injective (funext fun i => ?_)⟩
  apply Subtype.ext
  rw [B.rotationCoordinates_conj_val g a i,hright,inv_one,one_smul,map_inv]
  exact odd_conjugation_inverts_rotation _ _ (hleft i) (B.rotationCoordinates a i).property

end TwoTripleWreathChart
end Erdos1162
end M964

section M981
open Equiv

namespace Erdos1162

abbrev FourPairSigns := Fin 4 → Multiplicative (ZMod 2)

namespace FourPairSigns

private def allFlip : FourPairSigns := fun _ => Multiplicative.ofAdd 1

private def firstFlip : FourPairSigns := Pi.mulSingle 0 (Multiplicative.ofAdd 1)

private def frontFlip : FourPairSigns :=
  fun i => if i.val < 2 then Multiplicative.ofAdd 1 else 1

private def p981_parity : FourPairSigns →* Multiplicative (ZMod 2) where
  toFun v := v 0 * v 1 * v 2 * v 3
  map_one' := by simp
  map_mul' v w := by
    simp only [Pi.mul_apply]
    ac_rfl

private def frontChar : FourPairSigns →* Multiplicative (ZMod 2) :=
  Pi.evalMonoidHom (fun _ : Fin 4 => Multiplicative (ZMod 2)) 0 *
    Pi.evalMonoidHom (fun _ : Fin 4 => Multiplicative (ZMod 2)) 1

private theorem sign_cases :
    ∀ c : Multiplicative (ZMod 2), c = 1 ∨ c = Multiplicative.ofAdd 1 := by
  decide

private theorem odd_translates_mul_eq_firstFlip : ∀ v : FourPairSigns, p981_parity v ≠ 1 →
    ∃ a : Perm (Fin 4), a.sign = 1 ∧ ∃ b : Perm (Fin 4), b.sign = 1 ∧
      ∃ c : Perm (Fin 4), c.sign = 1 ∧ (v ∘ a) * (v ∘ b) * (v ∘ c) = firstFlip := by
  decide +kernel

private theorem firstFlip_translate_eq_mulSingle : ∀ i : Fin 4,
    ∃ p : Perm (Fin 4), p.sign = 1 ∧
      firstFlip ∘ p = Pi.mulSingle i (Multiplicative.ofAdd 1) := by
  decide +kernel

private theorem even_translate_eq_frontFlip : ∀ v : FourPairSigns, p981_parity v = 1 → v ≠ 1 →
    v ≠ allFlip → ∃ p : Perm (Fin 4), p.sign = 1 ∧ v ∘ p = frontFlip := by
  decide +kernel

private theorem even_eq_mul_frontFlip_translates : ∀ w : FourPairSigns, p981_parity w = 1 →
    ∃ a : Perm (Fin 4), a.sign = 1 ∧ ∃ b : Perm (Fin 4), b.sign = 1 ∧
      w = (frontFlip ∘ a) * (frontFlip ∘ b) := by
  decide +kernel

private theorem frontChar_cut : ∀ w : FourPairSigns,
    (∀ p : Perm (Fin 4), p.sign = 1 → frontChar (w ∘ p) = 1) → w = 1 ∨ w = allFlip := by
  decide +kernel

private theorem firstSign_cut : ∀ w : FourPairSigns,
    (∀ p : Perm (Fin 4), p.sign = 1 →
      Pi.evalMonoidHom (fun _ : Fin 4 => Multiplicative (ZMod 2)) 0 (w ∘ p) = 1) → w = 1 := by
  decide +kernel

theorem exists_character_cutting_out (K : Subgroup FourPairSigns)
    (hK : ∀ v ∈ K, ∀ p : Perm (Fin 4), p.sign = 1 → v ∘ p ∈ K) :
    ∃ χ : FourPairSigns →* Multiplicative (ZMod 2), K ≤ χ.ker ∧
      ∀ w : FourPairSigns, (∀ p : Perm (Fin 4), p.sign = 1 → χ (w ∘ p) = 1) → w ∈ K := by
  by_cases hodd : ∃ v ∈ K, p981_parity v ≠ 1
  · 
    obtain ⟨v, hv, hpar⟩ := hodd
    obtain ⟨a, ha, b, hb, c, hc, habc⟩ := odd_translates_mul_eq_firstFlip v hpar
    have hfirst : firstFlip ∈ K :=
      habc ▸ K.mul_mem (K.mul_mem (hK v hv a ha) (hK v hv b hb)) (hK v hv c hc)
    have hall : ∀ w, w ∈ K := by
      intro w
      rw [← Finset.univ_prod_mulSingle w]
      refine K.prod_mem fun i _ => ?_
      rcases sign_cases (w i) with h | h
      · rw [h, Pi.mulSingle_one]
        exact K.one_mem
      · obtain ⟨p, hp, hpe⟩ := firstFlip_translate_eq_mulSingle i
        rw [h, ← hpe]
        exact hK _ hfirst p hp
    exact ⟨1, fun v _ => MonoidHom.mem_ker.mpr rfl, fun w _ => hall w⟩
  push Not at hodd
  by_cases hmid : ∃ v ∈ K, v ≠ 1 ∧ v ≠ allFlip
  · 
    obtain ⟨v, hv, hv1, hvall⟩ := hmid
    obtain ⟨a, ha, hva⟩ := even_translate_eq_frontFlip v (hodd v hv) hv1 hvall
    have hfront : frontFlip ∈ K := hva ▸ hK v hv a ha
    refine ⟨p981_parity, fun u hu => hodd u hu, fun w hw => ?_⟩
    obtain ⟨b, hb, c, hc, hbc⟩ := even_eq_mul_frontFlip_translates w (hw 1 (Perm.sign_one))
    rw [hbc]
    exact K.mul_mem (hK _ hfront b hb) (hK _ hfront c hc)
  push Not at hmid
  by_cases hflip : allFlip ∈ K
  · 
    refine ⟨frontChar, fun u hu => ?_, fun w hw => ?_⟩
    · by_cases hu1 : u = 1
      · rw [hu1]
        exact one_mem _
      · rw [hmid u hu hu1]
        exact MonoidHom.mem_ker.mpr (by decide)
    · rcases frontChar_cut w hw with h | h
      · rw [h]
        exact K.one_mem
      · rw [h]
        exact hflip
  · 
    refine ⟨Pi.evalMonoidHom (fun _ : Fin 4 => Multiplicative (ZMod 2)) 0, fun u hu => ?_,
      fun w hw => ?_⟩
    · by_cases hu1 : u = 1
      · rw [hu1]
        exact one_mem _
      · exact absurd (hmid u hu hu1 ▸ hu) hflip
    · rw [firstSign_cut w hw]
      exact K.one_mem

end FourPairSigns
end Erdos1162
end M981

section M998
open scoped BigOperators

namespace Erdos1162

theorem primeGridMiddleWidth_le_tail (p j : ℕ) : Grid.middleLevelNumber p (j+1) ≤ p^j := by
  classical
  let S := (Finset.univ.filter (fun x : Grid p (j+1) =>
    Grid.digitSum x = ((j+1)*(p-1))/2))
  let tail (x : ↥S) : Grid p j := Fin.tail x.val
  have hi : Function.Injective tail := by
    intro x y h
    change Fin.tail x.val = Fin.tail y.val at h
    have hx := (Finset.mem_filter.mp x.property).2
    have hy := (Finset.mem_filter.mp y.property).2
    rw [Grid.digitSum_eq_add_digitSum_tail] at hx hy
    rw [h] at hx
    have h0 : x.val 0 = y.val 0 := Fin.ext (Nat.add_right_cancel (hx.trans hy.symm))
    apply Subtype.ext
    rw [← Fin.cons_self_tail x.val, ← Fin.cons_self_tail y.val, h0, h]
  change S.card ≤ p^j
  rw [← Fintype.card_coe, ← Grid.card p j]
  exact Fintype.card_le_of_injective tail hi

set_option maxHeartbeats 400000 in

theorem induced_primary_sylow_uniform_with_width {p : ℕ} [Fact p.Prime]
    {G V : Type} [Group G] [Finite G] [AddCommGroup V] [Module (ZMod p) V]
    [FiniteDimensional (ZMod p) V] (H : Subgroup G) (ρ : Representation (ZMod p) H V)
    {a numerator denominator : ℕ} (hVal : a ≤ H.index.factorization p)
    (hWidth : ∀ j, a ≤ j → denominator * Grid.middleLevelNumber p j ≤ numerator * p^j) :
    ∃ B : ℕ, SubrepresentationsGeneratedByAtMost (Representation.ind H.subtype ρ) B ∧
      denominator * B ≤ numerator * (Module.finrank (ZMod p) V * H.index) := by
  classical
  let S : Sylow p G := Classical.choice inferInstance
  let P : Subgroup G := S
  let O := DoubleCoset.Quotient (H : Set G) (P : Set G)
  let : Finite O := finite_doubleCoset_quotient H P
  let : Fintype O := Fintype.ofFinite _
  choose j hj hv using fun q : O => exists_index_intersectionSubgroup_eq_pow S H q.out
  let d := Module.finrank (ZMod p) V
  let c (q : O) := d * Grid.middleLevelNumber p (j q)
  refine ⟨∑ q : O,c q,?_ ,?_⟩
  · have hC := uniformBound_coind_of_mackey_widths P S.isPGroup' H ρ j hj
    let E := Rep.indCoindIso (Rep.of ρ)
    exact hC.of_surjective_intertwining E.inv.hom (Rep.epi_iff_surjective E.inv |>.mp inferInstance)
  · have hSum : (∑ q : O,p^(j q)) = H.index := by
      calc
        _ = ∑ q : O,(intersectionSubgroup H P q.out).index := Finset.sum_congr rfl fun q _ => (hj q).symm
        _ = _ := sum_index_intersectionSubgroup H P (x := fun q => q.out)
          (fun q => DoubleCoset.out_eq' q)
    rw [Finset.mul_sum]
    calc
      _ ≤ ∑ q : O,d*(numerator*p^(j q)) := by
        apply Finset.sum_le_sum
        intro q _
        dsimp only [c]
        rw [mul_left_comm denominator d]
        exact Nat.mul_le_mul_left _ (hWidth _ (hVal.trans (hv q)))
      _ = _ := by
        rw [← Finset.mul_sum, ← Finset.mul_sum, hSum]
        dsimp only [d]
        ac_rfl

theorem induced_primary_sylow_uniform_of_dvd {p : ℕ} [Fact p.Prime]
    {G V : Type} [Group G] [Finite G] [AddCommGroup V] [Module (ZMod p) V]
    [FiniteDimensional (ZMod p) V] (H : Subgroup G) (ρ : Representation (ZMod p) H V)
    (hdiv : p ∣ H.index) :
    ∃ B : ℕ, SubrepresentationsGeneratedByAtMost (Representation.ind H.subtype ρ) B ∧
      p * B ≤ Module.finrank (ZMod p) V * H.index := by
  have hp : p.Prime := Fact.out
  have hVal : 1 ≤ H.index.factorization p := (hp.pow_dvd_iff_le_factorization H.index_ne_zero_of_finite).mp
    (by simpa only [pow_one] using hdiv)
  obtain ⟨B,hB,hcount⟩ := induced_primary_sylow_uniform_with_width H ρ hVal
    (numerator := 1) (denominator := p) (fun j hj => by
      cases j with
      | zero => omega
      | succ k =>
        rw [one_mul,pow_succ,mul_comm (p^k) p]
        exact Nat.mul_le_mul_left _ (primeGridMiddleWidth_le_tail p k))
  exact ⟨B,hB,by simpa only [one_mul] using hcount⟩

end Erdos1162
end M998

section M1005
open scoped BigOperators

namespace Erdos1162.CenterlessQuotientEpimorphisms

variable {J U Q : Type*} [Group J] [Group U] [Group Q]

abbrev Epi (J U : Type*) [Group J] [Group U] :=
  {f : J →* U // Function.Surjective f}

abbrev Lift (π : U →* Q) (ψ : J →* Q) :=
  {f : Epi J U // π.comp f.val = ψ}

def kernelRestriction (π : U →* Q) (ψ : J →* Q) (f : Lift π ψ) : ψ.ker →* π.ker :=
  (f.val.val.comp ψ.ker.subtype).codRestrict π.ker (fun x => by
    apply MonoidHom.mem_ker.mpr
    change π (f.val.val x.val) = 1
    have hx := DFunLike.congr_fun f.property x.val
    exact hx.trans (MonoidHom.mem_ker.mp x.property))

theorem kernelRestriction_surjective (π : U →* Q) (ψ : J →* Q) (f : Lift π ψ) :
    Function.Surjective (kernelRestriction π ψ f) := by
  intro a
  obtain ⟨x,hx⟩ := f.val.property a.val
  have h := DFunLike.congr_fun f.property x
  change π (f.val.val x) = ψ x at h
  rw [hx,MonoidHom.mem_ker.mp a.property] at h
  exact ⟨⟨x,MonoidHom.mem_ker.mpr h.symm⟩,Subtype.ext hx⟩

def commutatorRestriction (π : U →* Q) (ψ : J →* Q) (f : Lift π ψ) :
    commutator ψ.ker →* π.ker :=
  (kernelRestriction π ψ f).comp (commutator ψ.ker).subtype

private theorem map_kernelRestriction_ker (π : U →* Q) (ψ : J →* Q) (f : Lift π ψ) :
    (kernelRestriction π ψ f).ker.map ψ.ker.subtype = f.val.val.ker := by
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact MonoidHom.mem_ker.mpr (congrArg Subtype.val (MonoidHom.mem_ker.mp hy))
  · intro hx
    have h := DFunLike.congr_fun f.property x
    change π (f.val.val x) = ψ x at h
    rw [MonoidHom.mem_ker.mp hx,map_one] at h
    let y : ψ.ker := ⟨x,MonoidHom.mem_ker.mpr h.symm⟩
    exact ⟨y,MonoidHom.mem_ker.mpr (Subtype.ext (MonoidHom.mem_ker.mp hx)),rfl⟩

theorem ker_eq_of_commutatorRestriction_eq (π : U →* Q) (ψ : J →* Q)
    (hcenter : ∀ a : π.ker, (∀ b : π.ker, Commute a b) → a = 1)
    {f g : Lift π ψ} (h : commutatorRestriction π ψ f = commutatorRestriction π ψ g) :
    f.val.val.ker = g.val.val.ker := by
  let a := kernelRestriction π ψ f
  let b := kernelRestriction π ψ g
  have hD (x : ψ.ker) (hx : x ∈ commutator ψ.ker) : a x = b x :=
    DFunLike.congr_fun h (⟨x,hx⟩ : commutator ψ.ker)
  have he : a.ker = b.ker :=
    le_antisymm
      (ker_le_of_eq_on_commutator hcenter a b (kernelRestriction_surjective π ψ g) hD)
      (ker_le_of_eq_on_commutator hcenter b a (kernelRestriction_surjective π ψ f)
        (fun x hx => (hD x hx).symm))
  rw [← map_kernelRestriction_ker π ψ f, ← map_kernelRestriction_ker π ψ g]
  exact congrArg (Subgroup.map ψ.ker.subtype) he

local instance finiteMonoidHoms {G T : Type*} [Group G] [Group T] [Finite G] [Finite T] :
    Finite (G →* T) :=
  Finite.of_injective (fun f : G →* T => (f : G → T)) DFunLike.coe_injective

theorem card_lifts_le_commutator_signatures [Finite J] [Finite U]
    (π : U →* Q) (ψ : J →* Q)
    (hcenter : ∀ a : π.ker, (∀ b : π.ker, Commute a b) → a = 1)
    {L : Type*} [Finite L] (signature : Lift π ψ → L)
    (hsep : ∀ f g, signature f = signature g →
      commutatorRestriction π ψ f = commutatorRestriction π ψ g) :
    Nat.card (Lift π ψ) ≤ Nat.card L * Nat.card (MulAut U) := by
  classical
  let : Fintype L := Fintype.ofFinite L
  have hbound (l : L) : Nat.card {f // signature f = l} ≤ Nat.card (MulAut U) := by
    let S := {f // signature f = l}
    by_cases hs : Nonempty S
    · obtain ⟨f⟩ := hs
      let T := {g : Epi J U // g.val.ker = f.val.val.val.ker}
      let encode (g : S) : T :=
        ⟨g.val.val,ker_eq_of_commutatorRestriction_eq π ψ hcenter
          (hsep g.val f.val (g.property.trans f.property.symm))⟩
      apply (Nat.card_le_card_of_injective encode ?_).trans_eq
        (card_kernelClass f.val.val)
      intro g z hz
      exact Subtype.ext (Subtype.ext (congrArg (fun t : T => t.val) hz))
    · let : IsEmpty S := ⟨fun f => hs ⟨f⟩⟩
      change Nat.card S ≤ _
      simp
  rw [← Nat.card_congr (Equiv.sigmaFiberEquiv signature),Nat.card_sigma]
  apply (Finset.sum_le_sum (fun l _ => hbound l)).trans_eq
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← Nat.card_eq_fintype_card]
  rfl

theorem card_epimorphisms_le_quotient_commutator_signatures
    [Finite J] [Finite U] [Finite Q]
    (π : U →* Q) (hπ : Function.Surjective π)
    (hcenter : ∀ a : π.ker, (∀ b : π.ker, Commute a b) → a = 1) (M : ℕ)
    (hsign : ∀ ψ : Epi J Q, ∃ (L : Type) (_ : Finite L) (signature : Lift π ψ.val → L),
      Nat.card L ≤ M ∧ (∀ f g, signature f = signature g →
        commutatorRestriction π ψ.val f = commutatorRestriction π ψ.val g)) :
    Nat.card (Epi J U) ≤ Nat.card (Epi J Q) * M * Nat.card (MulAut U) := by
  classical
  let top (f : Epi J U) : Epi J Q := ⟨π.comp f.val,hπ.comp f.property⟩
  let : Fintype (Epi J Q) := Fintype.ofFinite _
  have hbound (ψ : Epi J Q) : Nat.card {f // top f = ψ} ≤ M * Nat.card (MulAut U) := by
    obtain ⟨L,hL,signature,hcard,hsep⟩ := hsign ψ
    let : Finite L := hL
    let encode (f : {f // top f = ψ}) : Lift π ψ.val :=
      ⟨f.val,congrArg (fun g : Epi J Q => g.val) f.property⟩
    refine (Nat.card_le_card_of_injective encode ?_).trans
      ((card_lifts_le_commutator_signatures π ψ.val hcenter signature hsep).trans
        (Nat.mul_le_mul_right _ hcard))
    intro f g h
    exact Subtype.ext (congrArg (fun z : Lift π ψ.val => z.val) h)
  rw [← Nat.card_congr (Equiv.sigmaFiberEquiv top),Nat.card_sigma]
  apply (Finset.sum_le_sum (fun ψ _ => hbound ψ)).trans_eq
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← Nat.card_eq_fintype_card,mul_assoc]
  rfl

end Erdos1162.CenterlessQuotientEpimorphisms
end M1005

section M1035
open Equiv MulAction

namespace Erdos1162

theorem perfect_transitive_nine_isPreprimitive
    (G : Type) [Group G] [Finite G] [Group.IsPerfect G]
    [MulAction G (Fin 9)] [IsPretransitive G (Fin 9)] :
    IsPreprimitive G (Fin 9) := by
  classical
  by_contra h
  obtain ⟨K,hK,hKt⟩ := exists_covBy_stabilizer h (0 : Fin 9)
  have hB := isMinimalBlock_orbit hK hKt
  have hF := hB.two_le_card
  have hQ := hB.two_le_card_blockSystem
  have hprod := hB.card_mul_card_blockSystem
  rw [card_blockSystem_orbit hK.le] at hQ hprod
  change 2 ≤ Nat.card (G ⧸ K) at hQ
  change _ * Nat.card (G ⧸ K) = _ at hprod
  rw [Nat.card_fin] at hprod
  have hQle : Nat.card (G ⧸ K) ≤ 4 := by
    have he := (Nat.mul_le_mul_right (Nat.card (G ⧸ K)) hF).trans_eq hprod
    omega
  have hcard : Nat.card (G ⧸ K) = 3 := by
    interval_cases h : Nat.card (G ⧸ K) <;> omega
  let e := Finite.equivFinOfCardEq hcard
  let f := e.permCongrHom.toMonoidHom.comp (toPermHom G (G ⧸ K))
  let : Group.IsPerfect f.range := Group.IsPerfect.range f
  let : Group.IsSolvable (Perm (Fin 3)) := ⟨⟨2,symmetric_three_secondDerived_eq_bot⟩⟩
  have hsub : Subsingleton f.range := not_nontrivial_iff_subsingleton.mp (fun ht => by
    let := ht
    exact Group.IsPerfect.not_isSolvable f.range inferInstance)
  obtain ⟨g,hg⟩ := exists_smul_eq G (e.symm (0 : Fin 3)) (e.symm (1 : Fin 3))
  have hf : f g = 1 := congrArg Subtype.val (hsub.elim (f.rangeRestrict g) 1)
  have hg' : f g 0 = 1 := by
    change e (g • e.symm (0 : Fin 3)) = 1
    rw [hg,e.apply_symm_apply]
  rw [hf] at hg'
  exact (by decide : (0 : Fin 3) ≠ 1) hg'

theorem perfect_nine_le_alternating
    (M : Subgroup (Perm (Fin 9))) [Group.IsPerfect M] :
    M ≤ alternatingGroup (Fin 9) := by
  let f := Perm.sign.comp M.subtype
  let : Group.IsPerfect f.range := Group.IsPerfect.range f
  intro g hg
  apply Perm.mem_alternatingGroup.mpr
  have hsub : Subsingleton f.range := not_nontrivial_iff_subsingleton.mp (fun ht => by
    let := ht
    exact Group.IsPerfect.not_isSolvable f.range inferInstance)
  exact congrArg Subtype.val (hsub.elim (f.rangeRestrict ⟨g,hg⟩) 1)

theorem perfect_transitive_nine_cycle_exclusions
    (M : Subgroup (Perm (Fin 9))) [Group.IsPerfect M] [IsPretransitive M (Fin 9)]
    (hfive : ¬ 5 ∣ Nat.card M) :
    (∀ g ∈ M, ¬ g.IsThreeCycle) ∧ (∀ g ∈ M, orderOf g ≠ 5) := by
  constructor
  · intro g hg h3
    have hA := Perm.alternatingGroup_le_of_isPreprimitive_of_isThreeCycle_mem
      (perfect_transitive_nine_isPreprimitive M) h3 hg
    apply hfive
    have hd : 5 ∣ Nat.card (alternatingGroup (Fin 9)) := by
      rw [nat_card_alternatingGroup,Nat.card_fin]
      decide
    exact hd.trans (Subgroup.card_dvd_of_le hA)
  · intro g hg ho
    apply hfive
    have hd := orderOf_dvd_natCard (⟨g,hg⟩ : M)
    have horder : orderOf (⟨g,hg⟩ : M) = 5 := (Subgroup.orderOf_coe _).symm.trans ho
    rwa [horder] at hd

end Erdos1162
end M1035

section M1036
open Equiv MulAction

namespace Erdos1162

theorem symmetric_four_solvable : Group.IsSolvable (Perm (Fin 4)) := by
  have he := (MulEquiv.subgroupCongr quartetPairingOnFour_ker).trans kleinBlockBinaryEquiv
  have hc : IsMulCommutative quartetPairingOnFour.ker := IsMulCommutative.of_comm (fun x y =>
    he.injective (by rw [map_mul,map_mul,mul_comm]))
  refine ⟨⟨3,?_⟩⟩
  rw [Subgroup.derivedSeries_succ,symmetric_four_secondDerived_eq_pairing_ker]
  exact Subgroup.commutator_self_eq_bot_iff.mpr hc

theorem primitive_nine_affine_solvable
    (U : Subgroup (Perm (Fin 9))) (hU : IsPreprimitive U (Fin 9))
    (N : Subgroup U) [N.Normal] [IsMulCommutative N] (hne : N ≠ ⊥)
    (hmin : ∀ K : Subgroup U, K.Normal → K ≤ N → K = ⊥ ∨ K = N) :
    Group.IsSolvable U := by
  obtain ⟨P,π,_,hcent,_⟩ := primitive_nine_affine_projective_quotient U hU N hne hmin
  let : Group.IsSolvable (Perm (Fin 4)) := symmetric_four_solvable
  let : IsMulCommutative π.ker := IsMulCommutative.of_comm (fun x y =>
    Subtype.ext (Subgroup.mem_center_iff.mp (hcent y.property) x.val))
  let : Group.IsSolvable (U ⧸ N) := Group.isSolvable_of_ker_le_range π.ker.subtype π (by simp)
  exact Group.isSolvable_of_subgroup_quotient N

private theorem binary_times_projective_has_six_label_action (P : Subgroup (Perm (Fin 4))) :
    ∃ f : P × Multiplicative (ZMod 2) →* Perm (Fin 6), Function.Injective f := by
  let C := Multiplicative (ZMod 2)
  have hC : Nat.card C = 2 := (Nat.card_congr Multiplicative.toAdd).trans (Nat.card_zmod 2)
  have hn : Nat.card (Fin 4 ⊕ C) = 6 := by rw [Nat.card_sum,Nat.card_fin,hC]
  let e := Finite.equivFinOfCardEq hn
  let g := (Perm.sumCongrHom (Fin 4) C).comp (P.subtype.prodMap (toPermHom C C))
  exact ⟨e.permCongrHom.toMonoidHom.comp g,e.permCongrHom.injective.comp
    (Perm.sumCongrHom_injective.comp (P.subtype_injective.prodMap toPerm_injective))⟩

theorem primitive_nine_affine_quotient_maps_le
    (U : Subgroup (Perm (Fin 9))) (hU : IsPreprimitive U (Fin 9))
    (N : Subgroup U) [N.Normal] [IsMulCommutative N] (hne : N ≠ ⊥)
    (hmin : ∀ K : Subgroup U, K.Normal → K ≤ N → K = ⊥ ∨ K = N) :
    ∃ (V : Subgroup (Perm (Fin 6))) (D : ℕ), ∀ (b : ℕ) (J : Subgroup (Perm (Fin b))),
      Nat.card (OrbitQuotientMap J U) ≤
        Nat.card {f : J →* U // Function.Surjective f} + D*Nat.card (OrbitQuotientMap J V) := by
  obtain ⟨P,π,hπ,hcent,hK⟩ := primitive_nine_affine_projective_quotient U hU N hne hmin
  obtain ⟨f,hf⟩ := binary_times_projective_has_six_label_action P
  let Q := U ⧸ N
  let D := Nat.card {M : Subgroup Q // M.Normal}*(1+2^Nat.card P)
  refine ⟨f.range,D,fun b J => ?_⟩
  let q := QuotientGroup.mk' N
  have hproper (M : Subgroup U) (hM : M.Normal) (hMbot : M ≠ ⊥) : q.ker ≤ M := by
    let := hM
    rw [QuotientGroup.ker_mk' N]
    exact primitive_commutative_minimal_normal_le_nontrivial_normal hU (0 : Fin 9) N hne hmin M hMbot
  have hsplit := card_orbitQuotientMap_le_of_ker_le J q
    (QuotientGroup.mk'_surjective N) hproper
  have hproj := card_orbitQuotientMap_le_of_ker_le_center hπ hcent hK J
  rw [orbit_quotient_maps_congr J (MonoidHom.ofInjective hf)] at hproj
  exact hsplit.trans ((Nat.add_le_add_right hproj _).trans_eq (Nat.add_comm ..))

end Erdos1162
end M1036

section M1040
open Equiv MulAction

namespace Erdos1162

private theorem simple_p_group_commutative {p : ℕ} [Fact p.Prime]
    {S : Type*} [Group S] [Finite S] [IsSimpleGroup S] (hS : IsPGroup p S) :
    IsMulCommutative S := by
  have hc := hS.isSimpleGroup_iff_card_eq.mp (inferInstance : IsSimpleGroup S)
  exact (isCyclic_of_prime_card hc).isMulCommutative

private theorem symmetric_four_solvable_for_sylow : Group.IsSolvable (Perm (Fin 4)) := by
  have e := (MulEquiv.subgroupCongr quartetPairingOnFour_ker).trans kleinBlockBinaryEquiv
  have hc : IsMulCommutative quartetPairingOnFour.ker := IsMulCommutative.of_comm (fun x y =>
    e.injective (by rw [map_mul,map_mul,mul_comm]))
  refine ⟨⟨3,?_⟩⟩
  rw [Subgroup.derivedSeries_succ,symmetric_four_secondDerived_eq_pairing_ker]
  exact Subgroup.commutator_self_eq_bot_iff.mpr hc

theorem nonabelianSimple_not_card_dvd_eight_mul_three_pow {S : Type*}
    [Group S] [Finite S] [IsSimpleGroup S] (hnc : ¬ IsMulCommutative S) (b : ℕ) :
    ¬ Nat.card S ∣ 8 * 3^b := by
  intro hd
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨P⟩ : Nonempty (Sylow 3 S) := inferInstance
  have hcard : Nat.card (Sylow 3 S) ∣ 8 := by
    have h := (P.card_dvd_index.trans ((P : Subgroup S).index_dvd_card)).trans hd
    exact ((Nat.prime_three.coprime_iff_not_dvd.mpr
      (not_dvd_card_sylow 3 S)).symm.pow_right b).dvd_of_dvd_mul_right h
  have hcases : Nat.card (Sylow 3 S) = 1 ∨ Nat.card (Sylow 3 S) = 4 := by
    let i : Fin 9 := ⟨Nat.card (Sylow 3 S),Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) hcard)⟩
    have ht : ∀ i : Fin 9, i.val ∣ 8 → i.val % 3 = 1 → i.val = 1 ∨ i.val = 4 := by decide
    exact ht i hcard (card_sylow_modEq_one 3 S)
  rcases hcases with h₁ | h₄
  · let : Subsingleton (Sylow 3 S) := (Nat.card_eq_one_iff_unique.mp h₁).1
    let : (P : Subgroup S).Normal := P.normal_of_subsingleton
    rcases Subgroup.Normal.eq_bot_or_eq_top (P : Subgroup S) with hP | hP
    · have hnot : ¬ 3 ∣ Nat.card S := by
        have h := P.not_dvd_index
        change ¬ 3 ∣ (P : Subgroup S).index at h
        rwa [hP,Subgroup.index_bot] at h
      have h₈ : Nat.card S ∣ 8 :=
        ((Nat.prime_three.coprime_iff_not_dvd.mpr hnot).symm.pow_right b).dvd_of_dvd_mul_right hd
      exact hnc (simple_p_group_commutative (IsPGroup.of_card_dvd_pow (p := 2) (n := 3) h₈))
    · have htop : IsPGroup 3 (⊤ : Subgroup S) := hP ▸ P.isPGroup'
      exact hnc (simple_p_group_commutative (htop.of_equiv Subgroup.topEquiv))
  · let e : Sylow 3 S ≃ Fin 4 := Finite.equivFinOfCardEq h₄
    let f := e.permCongrHom.toMonoidHom.comp (MulAction.toPermHom S (Sylow 3 S))
    have hker : f.ker ≠ ⊤ := by
      intro htop
      obtain ⟨g,hg⟩ := exists_smul_eq S (e.symm 0) (e.symm 1)
      have h : f g = 1 := MonoidHom.mem_ker.mp (htop.symm ▸ Subgroup.mem_top g)
      have h' := Equiv.congr_fun h (0 : Fin 4)
      change e (g • e.symm 0) = 0 at h'
      rw [hg,e.apply_symm_apply] at h'
      exact (by decide : (1 : Fin 4) ≠ 0) h'
    have hb : f.ker = ⊥ := (Subgroup.Normal.eq_bot_or_eq_top f.ker).resolve_right hker
    let : Group.IsSolvable (Perm (Fin 4)) := symmetric_four_solvable_for_sylow
    have hsolv : Group.IsSolvable S :=
      Group.isSolvable_of_isSolvable_injective ((MonoidHom.ker_eq_bot_iff f).mp hb)
    exact hnc (isMulCommutative_iff.mpr (IsSimpleGroup.comm_iff_isSolvable.mpr hsolv))

end Erdos1162
end M1040

noncomputable section M1075
open Equiv

namespace Erdos1162

private abbrev p1075_C2 := Multiplicative (ZMod 2)

private def p1075_pairActionEquiv : p1075_C2 ≃ Fin 2 :=
  Multiplicative.toAdd.trans (ZMod.finEquiv 2).symm.toEquiv

private def p1075_pairAction : p1075_C2 →* Perm (Fin 2) :=
  p1075_pairActionEquiv.permCongrHom.toMonoidHom.comp (MulAction.toPermHom p1075_C2 p1075_C2)

private def productAction {v : ℕ} (P : Subgroup (Perm (Fin v))) :
    P × p1075_C2 →* Perm (Fin (v+2)) :=
  (finSumFinEquiv (m := v) (n := 2)).permCongrHom.toMonoidHom.comp
    ((Perm.sumCongrHom (Fin v) (Fin 2)).comp
      ((P.subtype.comp (MonoidHom.fst _ _)).prod (p1075_pairAction.comp (MonoidHom.snd _ _))))

private theorem productAction_injective {v : ℕ} (P : Subgroup (Perm (Fin v))) :
    Function.Injective (productAction P) := by
  intro x y h
  have he := Perm.sumCongrHom_injective
    ((finSumFinEquiv (m := v) (n := 2)).permCongrHom.injective h)
  apply Prod.ext
  · exact Subtype.val_injective (congrArg (fun z : Perm (Fin v) × Perm (Fin 2) => z.1) he)
  · exact MulAction.toPerm_injective
      (p1075_pairActionEquiv.permCongrHom.injective (congrArg Prod.snd he))

private theorem p1075_small_normal_subgroup_central {G : Type*} [Group G] [Finite G]
    (K : Subgroup G) [K.Normal] (hK : Nat.card K ≤ 2) :
    ∀ z ∈ K, ∀ x : G, z*x = x*z := by
  by_cases hs : Nat.card K ≤ 1
  · have hbot := K.card_le_one_iff_eq_bot.mp hs
    intro z hz x
    have he : z = 1 := Subgroup.mem_bot.mp (hbot ▸ hz)
    simp [he]
  have hcard : Nat.card K = 2 := le_antisymm hK (Nat.succ_le_of_lt (Nat.lt_of_not_ge hs))
  obtain ⟨a,_,hunique⟩ := (Nat.card_eq_two_iff' (1 : K)).mp hcard
  intro z hz x
  by_cases h : z = 1
  · simp [h]
  let k : K := ⟨z,hz⟩
  let c := MulAut.conjNormal (H := K) x
  have hk : k ≠ 1 := fun he => h (congrArg Subtype.val he)
  have hc : c k ≠ 1 := fun he => hk (c.injective (he.trans (map_one c).symm))
  have he := congrArg Subtype.val ((hunique (c k) hc).trans (hunique k hk).symm)
  change x*z*x⁻¹ = z at he
  simpa only [mul_assoc,inv_mul_cancel,mul_one] using (congrArg (·*x) he).symm

theorem exists_binary_kernel_orbit_quotient_comparator {v : ℕ} {R : Type*} [Group R] [Finite R]
    (P : Subgroup (Perm (Fin v))) (π : R →* P) (hπ : Function.Surjective π)
    (hK : Nat.card π.ker ≤ 2) :
    ∃ Q : Subgroup (Perm (Fin (v+2))), ∃ C : ℕ, ∀ (b : ℕ) (J : Subgroup (Perm (Fin b))),
      Nat.card (OrbitQuotientMap J R) ≤ C * Nat.card (OrbitQuotientMap J Q) := by
  let Q := (productAction P).range
  let e := (MonoidHom.ofInjective (productAction_injective P)).symm
  let C := Nat.card {N : Subgroup R // N.Normal} * (1+2^Nat.card P)
  refine ⟨Q,C,fun b J => ?_⟩
  apply (card_orbitQuotientMap_le_of_ker_le_center hπ (fun z hz => Subgroup.mem_center_iff.mpr
    fun r => (p1075_small_normal_subgroup_central π.ker hK z hz r).symm) hK J).trans
  exact Nat.mul_le_mul_left C (orbitQuotientMap_card_le_of_surjective J e.toMonoidHom e.surjective)

end Erdos1162
end M1075

section M1079
open Equiv MulAction

namespace Erdos1162

open WreathProduct

section

variable {G D Q I k V : Type} [Group G] [Group D] [Group Q] [MulAction Q I]
  [Field k] [AddCommGroup V] [Module k V]
  (ρ : G →* WreathProduct D Q I) (ℓ : Representation k D V) (i : I)

def wreathCoordinateStabilizerRepresentation :
    Representation k (compressionCoordinateStabilizer ρ i) V :=
  ℓ.comp (compressionStabilizerComponent ρ i)

private def wreathCoordinateToCoind :
    (wreathCoordinateRepresentation ρ ℓ).IntertwiningMap
      (Representation.coind (compressionCoordinateStabilizer ρ i).subtype
        (wreathCoordinateStabilizerRepresentation ρ ℓ i)) := by
  let μ := wreathCoordinateRepresentation ρ ℓ
  refine
    { toFun := fun v => ⟨fun a => μ a v i, ?_⟩
      map_add' := ?_
      map_smul' := ?_
      isIntertwining' := ?_ }
  · intro b a
    change μ (b.val*a) v i = wreathCoordinateStabilizerRepresentation ρ ℓ i b (μ a v i)
    rw [map_mul,Module.End.mul_apply,wreathCoordinateRepresentation_apply]
    have hb : (ρ b.val).right⁻¹ • i = i :=
      inv_smul_eq_iff.mpr (compressionCoordinateStabilizer_fixed ρ i b).symm
    rw [hb]
    rfl
  · intro v w
    apply Subtype.ext
    funext a
    change (μ a (v+w)) i = (μ a v) i+(μ a w) i
    rw [map_add]
    rfl
  · intro s v
    apply Subtype.ext
    funext a
    change (μ a (s • v)) i = s • (μ a v) i
    rw [map_smul]
    rfl
  · intro a
    apply LinearMap.ext
    intro v
    apply Subtype.ext
    funext b
    change (μ b (μ a v)) i = (μ (b*a) v) i
    rw [map_mul,Module.End.mul_apply]

private theorem wreathCoordinateToCoind_injective [IsPretransitive Q I]
    (hTop : Function.Surjective (wreathTopHom ρ)) :
    Function.Injective (wreathCoordinateToCoind ρ ℓ i) := by
  intro v w h
  funext j
  obtain ⟨q,hq⟩ := exists_smul_eq Q j i
  obtain ⟨a,ha⟩ := hTop q
  have haj : (ρ a).right⁻¹ • i = j := inv_smul_eq_iff.mpr (ha.symm ▸ hq).symm
  have hf := congrArg (fun f => f.val a) h
  change wreathCoordinateRepresentation ρ ℓ a v i = wreathCoordinateRepresentation ρ ℓ a w i at hf
  rw [wreathCoordinateRepresentation_apply,wreathCoordinateRepresentation_apply,haj] at hf
  let d := (ρ a).left i
  have cancel (x : V) : ℓ d⁻¹ (ℓ d x) = x := by
    rw [← Module.End.mul_apply,← map_mul,inv_mul_cancel,map_one]
    rfl
  have he := congrArg (fun x => ℓ d⁻¹ x) hf
  change ℓ d⁻¹ (ℓ d (v j)) = ℓ d⁻¹ (ℓ d (w j)) at he
  rwa [cancel,cancel] at he

theorem wreath_coordinate_dual_uniform_of_induced [Finite G] [IsPretransitive Q I]
    (hTop : Function.Surjective (wreathTopHom ρ)) {t : ℕ}
    (hgen : SubrepresentationsGeneratedByAtMost
      (Representation.ind (compressionCoordinateStabilizer ρ i).subtype
        (wreathCoordinateStabilizerRepresentation ρ ℓ i).dual) t) :
    SubrepresentationsGeneratedByAtMost (wreathCoordinateRepresentation ρ ℓ).dual t := by
  let H := compressionCoordinateStabilizer ρ i
  let σ := wreathCoordinateStabilizerRepresentation ρ ℓ i
  let f := wreathCoordinateToCoind ρ ℓ i
  have hf : Function.Injective f.toLinearMap :=
    wreathCoordinateToCoind_injective ρ ℓ i hTop
  apply (hgen.of_surjective_intertwining (inducedDualToCoinducedDual H σ)
    (inducedDualToCoinducedDual_surjective H σ)).of_surjective_intertwining (intertwiningTranspose f)
  exact LinearMap.dualMap_surjective_of_injective hf

end

end Erdos1162
end M1079

section M65
open Filter

namespace Erdos1162

abbrev DegreeConfiguration (n : ℕ) := LabelledConfiguration (n / 2) (decide (n % 2 = 1))

noncomputable def configurationEmbedding (n : ℕ) :
    {x : DegreeConfiguration n // ConfigurationFull x} ↪ Subgroup (Equiv.Perm (Fin n)) :=
  (⟨fun x => realizeProfileConfiguration profileBlock x.val,
    realizeProfileConfiguration_injective_on_full profileBlock⟩ :
      {x : DegreeConfiguration n // ConfigurationFull x} ↪ _).trans
    (subgroupDegreeEquiv (degree_from_rank_parity n)).toEmbedding

theorem canonical_subgroups_nonempty (n : ℕ) : (Set.range (configurationEmbedding n)).Nonempty := by
  obtain ⟨p, l, _⟩ := Classical.choice (inferInstance : Nonempty (DegreeConfiguration n))
  let x : DegreeConfiguration n := ⟨p, l, ⊤⟩
  have hx : ConfigurationFull x := by
    intro i
    change Submodule.map (configurationProjection p i) ⊤ = ⊤
    rw [Submodule.map_top, LinearMap.range_eq_top]
    exact configurationProjection_surjective p i
  exact ⟨configurationEmbedding n ⟨x, hx⟩, ⟨x, hx⟩, rfl⟩

theorem card_configurationEmbedding (n : ℕ) (x : {x : DegreeConfiguration n // ConfigurationFull x}) :
    Nat.card (configurationEmbedding n x) =
      2 ^ (Module.finrank (ZMod 2) x.val.2.2 + x.val.1.val.1.1.1.1 + x.val.1.val.1.2) *
      3 ^ x.val.1.val.2.toNat := by
  change Nat.card (subgroupDegreeEquiv _ _) = _
  rw [card_subgroupDegreeEquiv]
  exact card_realizeProfileConfiguration profileBlock x.val

theorem subgroup_count_lower (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ n in atTop, (1 - δ) * Nat.card (DegreeConfiguration n) ≤
      (Nat.card (Subgroup (Equiv.Perm (Fin n))) : ℝ) :=
  eventual_card_lower_of_partial_embedding (fun _ => ConfigurationFull) configurationEmbedding
    configurationFull_failure_tendsto_degree δ hδ

theorem canonical_subgroup_order_event_limit (event : ℕ → ℕ → Prop) {L : ℝ}
    (hmodel : Tendsto (fun n => uniformFraction (fun x : DegreeConfiguration n =>
      event n (2 ^ (Module.finrank (ZMod 2) x.2.2 + x.1.val.1.1.1.1 + x.1.val.1.2) *
        3 ^ x.1.val.2.toNat))) atTop (nhds L)) :
    Tendsto (fun n => uniformFraction (fun H : Set.range (configurationEmbedding n) =>
      event n (Nat.card H.val))) atTop (nhds L) :=
  image_event_limit_of_partial_embedding (fun _ => ConfigurationFull) configurationEmbedding
    _ (fun n H => event n (Nat.card H))
    (fun n x => (congrArg (event n) (card_configurationEmbedding n x).symm).to_iff)
    configurationFull_failure_tendsto_degree hmodel

end Erdos1162
end M65

section M112
open Equiv

namespace Erdos1162

private theorem elementary_character_card_le {K V : Type} [Group K] [Finite K]
    [AddCommGroup V] (p : ℕ) [Fact p.Prime] [Module (ZMod p) V] [Module.Finite (ZMod p) V]
    (e : K ≃* Multiplicative V) :
    Nat.card (K →* Multiplicative (ZMod p)) ≤ Nat.card K := by
  let : Finite V := Finite.of_injective (fun v => e.symm (Multiplicative.ofAdd v))
    (e.symm.injective.comp Multiplicative.ofAdd.injective)
  let : Finite (Module.Dual (ZMod p) V) := Finite.of_injective
    (fun f : Module.Dual (ZMod p) V => (f : V → ZMod p)) DFunLike.coe_injective
  let asAdd (χ : K →* Multiplicative (ZMod p)) : V →+ ZMod p :=
    { toFun := fun v => (χ (e.symm (Multiplicative.ofAdd v))).toAdd
      map_zero' := by simp
      map_add' := fun x y => by
        change (χ (e.symm (Multiplicative.ofAdd x * Multiplicative.ofAdd y))).toAdd = _
        rw [map_mul,map_mul]
        rfl }
  let f (χ : K →* Multiplicative (ZMod p)) : Module.Dual (ZMod p) V :=
    (asAdd χ).toZModLinearMap p
  have hf : Function.Injective f := by
    intro χ ψ h
    apply MonoidHom.ext
    intro k
    have he := LinearMap.congr_fun h (e k).toAdd
    change (χ (e.symm (Multiplicative.ofAdd (e k).toAdd))).toAdd =
      (ψ (e.symm (Multiplicative.ofAdd (e k).toAdd))).toAdd at he
    apply Multiplicative.toAdd.injective
    simpa only [ofAdd_toAdd,e.symm_apply_apply] using he
  apply (Nat.card_le_card_of_injective f hf).trans_eq
  rw [Nat.card_congr e.toEquiv, Nat.card_congr Multiplicative.toAdd,
    Module.natCard_eq_pow_finrank (K := ZMod p) (V := Module.Dual (ZMod p) V),
    Module.natCard_eq_pow_finrank (K := ZMod p) (V := V), Subspace.dual_finrank_eq]

theorem elementary_kernel_quotient_maps_le {b t : ℕ} {U Q V : Type}
    [Group U] [Finite U] [Group Q] [Finite Q] [AddCommGroup V]
    (p : ℕ) [Fact p.Prime] [Module (ZMod p) V] [Module.Finite (ZMod p) V]
    (π : U →* Q) (hπ : Function.Surjective π) (e : π.ker ≃* Multiplicative V)
    (hsep : OrbitFibre.SeparatesKernelQuotients π (Multiplicative (ZMod p)) t)
    (J : Subgroup (Perm (Fin b))) :
    Nat.card (OrbitQuotientMap J U) ≤
      Nat.card π.ker^(t+Group.rank Q) * p^((b+1)*t) * Nat.card (OrbitQuotientMap J Q) := by
  classical
  let : IsMulCommutative π.ker := isMulCommutative_iff.mpr fun x y =>
    e.injective (by simp only [map_mul,mul_comm])
  let : Fintype (OrbitFibre J Q) := Fintype.ofFinite _
  rw [card_orbitQuotientMap_eq_fibre,card_orbitQuotientMap_eq_fibre]
  let f := OrbitFibre.quotientImage (J := J) π hπ
  rw [← Nat.card_congr (Equiv.sigmaFiberEquiv f),Nat.card_sigma]
  have hi : Nat.card (OrbitFibre.InvariantKernelSubgroups π) ≤ Nat.card π.ker^t :=
    (OrbitFibre.card_invariants_le_characters π t hsep).trans
      (Nat.pow_le_pow_left (elementary_character_card_le p e) t)
  have hp : p.Prime := Fact.out
  have hcard : Nat.card (Multiplicative (ZMod p)) = p := by
    rw [Nat.card_congr Multiplicative.toAdd,Nat.card_eq_fintype_card,ZMod.card]
  have each (T : OrbitFibre J Q) : Nat.card {S : OrbitFibre J U // f S = T} ≤
      Nat.card π.ker^(t+Group.rank Q) * p^((b+1)*t) := by
    have hh : Nat.card (T.exteriorKernel →* Multiplicative (ZMod p)) ≤ p^(b+1) := by
      simpa [hcard,hp.primeFactors,Nat.add_comm] using
        card_permutation_subgroup_hom_le T.exteriorKernel (Multiplicative (ZMod p))
    apply (OrbitFibre.card_quotientImage_fibre_le_range π hπ T).trans
    apply ((Nat.mul_le_mul_right _ (OrbitFibre.card_restrictions_le_characters π hπ T t hsep))).trans
    rw [pow_add,pow_mul,mul_right_comm (Nat.card π.ker^t)]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul hi (Nat.pow_le_pow_left hh t))
  exact (Finset.sum_le_sum (fun T _ => each T)).trans_eq
    (by simp [← Nat.card_eq_fintype_card,mul_comm])

end Erdos1162
end M112

section M136
open Equiv Filter
open scoped BigOperators

namespace Erdos1162

def BinaryCharacterHotExterior (d : ℕ) {b : ℕ} (J : Subgroup (Perm (Fin b))) : Prop :=
  ∃ F : Subgroup (Perm (Fin b)), F ≤ J ∧ F.relIndex J ≤ d ∧
    (2:ℝ)^((51/200:ℝ)*b) < (Nat.card (F →* Multiplicative (ZMod 2)):ℝ)

private abbrev BinaryLocal := (⊤ : Subgroup (Perm (Fin 2)))

private theorem card_binaryLocal : Nat.card BinaryLocal = 2 := by
  rw [Subgroup.card_top, Nat.card_perm, Nat.card_fin]
  decide

theorem binary_character_card_le_quotient_maps {b : ℕ} (J : Subgroup (Perm (Fin b))) :
    Nat.card (J →* Multiplicative (ZMod 2)) ≤ Nat.card (OrbitQuotientMap J BinaryLocal) := by
  classical
  let : Fact (Nat.Prime 2) := ⟨by decide⟩
  let : Fact (Nat.card BinaryLocal).Prime := ⟨by rw [card_binaryLocal]; decide⟩
  let : IsCyclic BinaryLocal := isCyclic_of_prime_card card_binaryLocal
  let e : Multiplicative (ZMod 2) ≃* BinaryLocal := mulEquivOfCyclicCardEq (by
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod, card_binaryLocal])
  rw [Nat.card_congr e.monoidHomCongrRightEquiv]
  let one : J →* (BinaryLocal ⧸ (⊤ : Subgroup BinaryLocal)) := 1
  have hone : Function.Surjective one := by
    let : Subsingleton (BinaryLocal ⧸ (⊤ : Subgroup BinaryLocal)) := QuotientGroup.subsingleton_quotient_top
    exact fun x => ⟨1,Subsingleton.elim _ _⟩
  let : Nontrivial BinaryLocal := Finite.one_lt_card_iff_nontrivial.mp (by rw [card_binaryLocal]; decide)
  let encode (f : J →* BinaryLocal) : OrbitQuotientMap J BinaryLocal :=
    if hf : Function.Surjective f then
      ⟨⟨⊥,inferInstance⟩, ⟨(QuotientGroup.mk' ⊥).comp f,(QuotientGroup.mk'_surjective ⊥).comp hf⟩⟩
    else ⟨⟨⊤,inferInstance⟩,⟨one,hone⟩⟩
  have htrivial (f : J →* BinaryLocal) (hf : ¬ Function.Surjective f) : f = 1 := by
    rw [← MonoidHom.range_eq_top] at hf
    have hr := f.range.eq_bot_or_eq_top_of_prime_card.resolve_right hf
    apply MonoidHom.ext
    intro x
    have hx : f x ∈ f.range := ⟨x,rfl⟩
    simpa only [hr,Subgroup.mem_bot,MonoidHom.one_apply] using hx
  have hi : Function.Injective encode := by
    intro f g hfg
    by_cases hf : Function.Surjective f <;> by_cases hg : Function.Surjective g
    · simp only [encode,hf,hg,dite_eq_left] at hfg
      have he := eq_of_heq (Sigma.mk.inj_iff.mp hfg).2
      apply MonoidHom.ext
      intro x
      apply (QuotientGroup.quotientBot (G := BinaryLocal)).symm.injective
      exact congrArg (fun m : {q : J →* (BinaryLocal ⧸ (⊥ : Subgroup BinaryLocal)) //
        Function.Surjective q} => m.val x) he
    · exfalso
      simpa [encode,hf,hg] using congrArg (fun x : OrbitQuotientMap J BinaryLocal => x.1.val) hfg
    · exfalso
      simpa [encode,hf,hg] using congrArg (fun x : OrbitQuotientMap J BinaryLocal => x.1.val) hfg
    · exact (htrivial f hf).trans (htrivial g hg).symm
  let : Finite (OrbitQuotientMap J BinaryLocal) :=
    Finite.of_injective (quotientFibreEmbedding J) (quotientFibreEmbedding J).injective
  exact Nat.card_le_card_of_injective encode hi

private theorem card_bounded_index_overgroups {G : Type} [Group G] [Finite G]
    (F : Subgroup G) (d : ℕ) :
    Nat.card {J : Subgroup G // F ≤ J ∧ F.relIndex J ≤ d} ≤ Nat.card G^d := by
  classical
  let A := {J : Subgroup G // F ≤ J ∧ F.relIndex J ≤ d}
  let H (J : A) := F.subgroupOf J.val
  let e (J : A) : (J.val ⧸ H J) ↪ Fin d :=
    (Finite.equivFin _).toEmbedding.trans (Fin.castLEEmb J.property.2)
  let r (J : A) : Fin d → (J.val ⧸ H J) :=
    Function.extend (e J) id (fun _ => QuotientGroup.mk (1 : J.val))
  let s (J : A) (i : Fin d) : G := (r J i).out.val
  have hs (J : A) : Subgroup.closure ((F : Set G) ∪ Set.range (s J)) = J.val := by
    apply le_antisymm
    · apply (Subgroup.closure_le _).mpr
      rintro x (hx | ⟨i,rfl⟩)
      · exact J.property.1 hx
      · exact (r J i).out.property
    · intro x hx
      let j : J.val := ⟨x,hx⟩
      let q : J.val ⧸ H J := QuotientGroup.mk j
      let i := e J q
      have hr : r J i = q := (e J).injective.extend_apply _ _ _
      have hout : QuotientGroup.mk (s := H J) (r J i).out = r J i :=
        Quotient.out_eq (r J i)
      have he : QuotientGroup.mk (s := H J) (r J i).out = QuotientGroup.mk j :=
        hout.trans hr
      have hf : (s J i)⁻¹ * x ∈ F := by
        have hm := QuotientGroup.eq.mp he
        exact hm
      have hsi : s J i ∈ Subgroup.closure ((F : Set G) ∪ Set.range (s J)) :=
        Subgroup.subset_closure (Or.inr ⟨i,rfl⟩)
      have hfi : (s J i)⁻¹ * x ∈ Subgroup.closure ((F : Set G) ∪ Set.range (s J)) :=
        Subgroup.subset_closure (Or.inl hf)
      simpa only [← mul_assoc,mul_inv_cancel,one_mul] using
        (Subgroup.closure _).mul_mem hsi hfi
  have hi : Function.Injective s := fun x y he => by
    apply Subtype.ext
    rw [← hs x, ← hs y, he]
  simpa only [Nat.card_fun,Nat.card_fin] using Nat.card_le_card_of_injective s hi

private theorem hot_exterior_card_le (b d : ℕ) :
    Nat.card {J : Subgroup (Perm (Fin b)) // BinaryCharacterHotExterior d J} ≤
      Nat.card {F : Subgroup (Perm (Fin b)) //
        (2:ℝ)^((51/200:ℝ)*b) < (Nat.card (F →* Multiplicative (ZMod 2)):ℝ)} * b.factorial^d := by
  classical
  let G := Perm (Fin b)
  let Hot := {F : Subgroup G // (2:ℝ)^((51/200:ℝ)*b) < (Nat.card (F →* Multiplicative (ZMod 2)):ℝ)}
  let Over (F : Hot) := {J : Subgroup G // F.val ≤ J ∧ F.val.relIndex J ≤ d}
  let A := {J : Subgroup G // BinaryCharacterHotExterior d J}
  let f (J : A) : Σ F : Hot, Over F :=
    ⟨⟨J.property.choose,J.property.choose_spec.2.2⟩,
      ⟨J.val,J.property.choose_spec.1,J.property.choose_spec.2.1⟩⟩
  have hi : Function.Injective f := fun _ _ h => Subtype.ext
    (congrArg (fun x : Σ F : Hot, Over F => x.2.val) h)
  have hc := Nat.card_le_card_of_injective f hi
  rw [Nat.card_sigma] at hc
  apply hc.trans
  calc
    _ ≤ ∑ F : Hot, b.factorial^d := by
      apply Finset.sum_le_sum
      intro F _
      simpa only [G,Nat.card_perm,Nat.card_fin] using card_bounded_index_overgroups F.val d
    _ = _ := by
      rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← Nat.card_eq_fintype_card]
      rfl

private theorem hot_character_card_le_moment (b : ℕ) :
    (Nat.card {F : Subgroup (Perm (Fin b)) //
      (2:ℝ)^((51/200:ℝ)*b) < (Nat.card (F →* Multiplicative (ZMod 2)):ℝ)}:ℝ) ≤
      ∑ J : Subgroup (Perm (Fin b)),
        if (2:ℝ)^((51/200:ℝ)*b) ≤ (Nat.card (OrbitQuotientMap J BinaryLocal):ℝ) then
          (Nat.card (OrbitQuotientMap J BinaryLocal):ℝ) else 0 := by
  classical
  let Exterior := Subgroup (Perm (Fin b))
  let Hot := {F : Exterior // (2:ℝ)^((51/200:ℝ)*b) < (Nat.card (F →* Multiplicative (ZMod 2)):ℝ)}
  let e : Hot ↪ Exterior := ⟨Subtype.val,Subtype.val_injective⟩
  let weight (J : Exterior) : ℝ := Nat.card (OrbitQuotientMap J BinaryLocal)
  let contribution (J : Exterior) : ℝ := if (2:ℝ)^((51/200:ℝ)*b) ≤ weight J then weight J else 0
  change (Nat.card Hot:ℝ) ≤ ∑ J : Exterior, contribution J
  calc
    _ = ∑ _F : Hot, (1:ℝ) := by
      rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one,Nat.card_eq_fintype_card]
    _ ≤ ∑ F : Hot, contribution F.val := by
      apply Finset.sum_le_sum
      intro F _
      have hm : (Nat.card (F.val →* Multiplicative (ZMod 2)):ℝ) ≤ weight F.val := by
        dsimp only [weight]
        exact_mod_cast binary_character_card_le_quotient_maps F.val
      have hweight := F.property.le.trans hm
      rw [show contribution F.val = weight F.val by dsimp only [contribution]; rw [ite_eq_left hweight]]
      exact (Real.one_le_rpow (by norm_num) (by positivity)).trans hweight
    _ = ∑ J ∈ (Finset.univ : Finset Hot).map e, contribution J := by rw [Finset.sum_map]; rfl
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (by
      intro J _ _
      dsimp only [contribution,weight]
      split_ifs <;> positivity)

private theorem eventually_factorial_power_le (d : ℕ) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ b : ℕ in atTop, (b.factorial:ℝ)^d ≤ (2:ℝ)^(η*(b:ℝ)^2) := by
  let c := η/((d:ℝ)+1)
  have hc : 0 < c := by dsimp [c]; positivity
  have hcd : c*(d:ℝ) ≤ η := by
    have h := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one : (d:ℝ) ≤ d+1) hc.le
    rwa [show c*((d:ℝ)+1) = η by dsimp [c]; exact div_mul_cancel₀ _ (by positivity)] at h
  filter_upwards [eventually_shifted_pow_le_mul_two_rpow 0 1 hc] with b hb
  replace hb : ((b+0:ℕ):ℝ)^1*(2:ℝ)^(-c*b) ≤ ((0+1:ℕ):ℝ)^1*(2:ℝ)^(-(c/2)*b) := by
    have h := mul_le_mul_of_nonneg_right hb (by positivity : (0:ℝ) ≤ (2:ℝ)^(-c*b))
    rwa [mul_assoc,← Real.rpow_add (by norm_num),show c*b/2+-c*b = -(c/2)*b by ring] at h
  have hbase : (b:ℝ) ≤ (2:ℝ)^(c*b) := by
    have h1 : (2:ℝ)^(-(c/2)*b) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
        (mul_nonpos_of_nonpos_of_nonneg (by linarith) (Nat.cast_nonneg b))
    have hp : (b:ℝ)*(2:ℝ)^(-c*b) ≤ 1 :=
      (by simpa only [Nat.add_zero,pow_one,Nat.zero_add,Nat.cast_one,one_mul] using hb :
        (b:ℝ)*(2:ℝ)^(-c*b) ≤ (2:ℝ)^(-(c/2)*b)).trans h1
    calc
      (b:ℝ) = ((b:ℝ)*(2:ℝ)^(-c*b))*(2:ℝ)^(c*b) := by
        rw [mul_assoc,← Real.rpow_add (by norm_num : (0:ℝ) < 2),neg_mul,neg_add_cancel,
          Real.rpow_zero,mul_one]
      _ ≤ _ := by simpa only [one_mul] using mul_le_mul_of_nonneg_right hp (by positivity : 0 ≤ (2:ℝ)^(c*b))
  calc
    _ ≤ ((b:ℝ)^b)^d := pow_le_pow_left₀ (by positivity) (by exact_mod_cast Nat.factorial_le_pow b) _
    _ = (b:ℝ)^(b*d) := by rw [pow_mul]
    _ ≤ ((2:ℝ)^(c*b))^(b*d) := pow_le_pow_left₀ (Nat.cast_nonneg _) hbase _
    _ = (2:ℝ)^((c*d)*(b:ℝ)^2) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2)]
      congr 1
      push_cast
      ring
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (mul_le_mul_of_nonneg_right hcd (sq_nonneg _))

theorem binary_character_hot_exterior_card_eventually (d : ℕ)
    (hcoarse : ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop,
      (Nat.card (Subgroup (Perm (Fin n))):ℝ) ≤ (2:ℝ)^((1/16+δ)*(n:ℝ)^2)) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ b : ℕ in atTop,
      (Nat.card {J : Subgroup (Perm (Fin b)) // BinaryCharacterHotExterior d J}:ℝ) ≤
        (2:ℝ)^((1/16-ε)*(b:ℝ)^2) := by
  obtain ⟨ε,hε,hhot⟩ := exists_eventually_sum_card_orbitQuotientMap_le hcoarse 2 BinaryLocal
    (σ := 51/200) (by norm_num)
  refine ⟨ε/2,by positivity,?_⟩
  filter_upwards [hhot,eventually_factorial_power_le d (show 0 < ε/2 by positivity)]
    with b hmoment hfactorial
  rw [Nat.cast_sum,Finset.sum_filter] at hmoment
  have hcount := (Nat.cast_le (α := ℝ)).mpr (hot_exterior_card_le b d)
  push_cast at hcount
  apply hcount.trans
  calc
    _ ≤ (2:ℝ)^((1/16-ε)*(b:ℝ)^2)*(2:ℝ)^((ε/2)*(b:ℝ)^2) :=
      mul_le_mul ((hot_character_card_le_moment b).trans hmoment) hfactorial (by positivity) (by positivity)
    _ = _ := by rw [← Real.rpow_add (by norm_num)]; congr 1; ring

end Erdos1162
end M136

section M170
open Equiv

namespace Erdos1162.TreeSylowEight

theorem normalGen_le_three_or_conj_finBlock_of_census
    (complete : ∀ H : Subgroup Element, ∃ m ∈ fastMasks, IndexTwoCensus.members H = maskRow m)
    (classified : ∀ {G : Subgroup Element} (P : Subgroup G) [P.Normal],
      ReachesAllLeaves G → ∀ {gm nm : Mask},
        maskRow gm = IndexTwoCensus.members G →
        maskRow nm = IndexTwoCensus.members (P.map G.subtype) →
        gm ∈ fastMasks → nm ∈ fastMasks →
        normalGenerationNumber P ≤ 3 ∨ (gm = exceptionalSectionMask ∧ nm = exceptionalSectionMask))
    (K : Subgroup (Perm (Fin 8))) (hK : IsPGroup 2 K)
    [MulAction.IsPretransitive K (Fin 8)] (N : Subgroup K) [N.Normal] :
    normalGenerationNumber N ≤ 3 ∨ N = ⊤ ∧ ∃ p : Perm (Fin 8),
      K.map (MulAut.conj p).toMonoidHom = ExtraspecialBlock.finBlock := by
  obtain ⟨p,G,e,he,hG⟩ := transport_ambient K hK
  let P := N.map e.toMonoidHom
  let : P.Normal := Subgroup.Normal.map inferInstance _ e.surjective
  obtain ⟨gm,hgm,hmG⟩ := complete G
  obtain ⟨nm,hnm,hmN⟩ := complete (P.map G.subtype)
  rcases classified P hG hmG.symm hmN.symm hgm hnm with h | ⟨rfl,rfl⟩
  · exact Or.inl ((normalGenerationNumber_map_equiv e N) ▸ h)
  · have ht : P = ⊤ := normal_eq_top_of_same_mask P hmG.symm hmN.symm
    have ht' : N = ⊤ := Subgroup.map_injective e.injective
      (ht.trans (Subgroup.map_top_of_surjective _ e.surjective).symm)
    exact Or.inr ⟨ht',p,(map_eq_conj_of_transport e he).symm.trans
      (finBlock_of_exceptional_mask hmG.symm)⟩

end Erdos1162.TreeSylowEight
end M170
