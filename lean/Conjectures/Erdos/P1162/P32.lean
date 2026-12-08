import Conjectures.Erdos.P1162.P01
import Conjectures.Erdos.P1162.P02
import Conjectures.Erdos.P1162.P05
import Conjectures.Erdos.P1162.P06
import Conjectures.Erdos.P1162.P07
import Conjectures.Erdos.P1162.P09
import Conjectures.Erdos.P1162.P10
import Conjectures.Erdos.P1162.P11
import Conjectures.Erdos.P1162.P12
import Conjectures.Erdos.P1162.P14
import Conjectures.Erdos.P1162.P15
import Conjectures.Erdos.P1162.P16
import Conjectures.Erdos.P1162.P17
import Conjectures.Erdos.P1162.P23
import Conjectures.Erdos.P1162.P24
import Conjectures.Erdos.P1162.P25
import Conjectures.Erdos.P1162.P26
import Conjectures.Erdos.P1162.P27
import Conjectures.Erdos.P1162.P29
import Conjectures.Erdos.P1162.P30
import Conjectures.Erdos.P1162.P31
import Mathlib.Algebra.Module.ZMod
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.BitVec
import Mathlib.Data.Nat.Log
import Mathlib.FieldTheory.Finiteness
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.GroupTheory.Schreier
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Tactic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-
Adapted from plasma-ai/erdos-1162 (Apache-2.0 License).
-/

section M992
open Equiv MulAction
open scoped IsMulCommutative Pointwise

namespace Erdos1162

open WreathProduct

private theorem elementary_normal_finrank_eq_of_card {G : Type} [Group G] [Finite G]
    (N : Subgroup G) [IsMulCommutative N] {p d : ℕ} [Fact p.Prime]
    (hpow : ∀ a : N, a^p = 1) (hcard : Nat.card N = p^d) :
    let := zmodModule hpow
    Module.finrank (ZMod p) (Additive N) = d := by
  let := zmodModule hpow
  let : Module.Finite (ZMod p) (Additive N) := Module.Finite.of_finite
  have h := Module.natCard_eq_pow_finrank (K := ZMod p) (V := Additive N)
  have hA : Nat.card (Additive N) = p^d := (Nat.card_congr Additive.toMul).trans hcard
  rw [hA,Nat.card_zmod] at h
  exact (Nat.pow_right_injective (Fact.out : p.Prime).two_le h).symm

private theorem elementary_normal_finrank_le_one_of_card {G : Type} [Group G] [Finite G]
    (N : Subgroup G) [IsMulCommutative N] [Fact (Nat.Prime 2)]
    (hpow : ∀ a : N, a^2 = 1) (hcard : Nat.card N ≤ 2) :
    let := zmodModule hpow
    Module.finrank (ZMod 2) (Additive N) ≤ 1 := by
  let := zmodModule hpow
  let : Module.Finite (ZMod 2) (Additive N) := Module.Finite.of_finite
  have h := Module.natCard_eq_pow_finrank (K := ZMod 2) (V := Additive N)
  rw [Nat.card_congr Additive.toMul,Nat.card_zmod] at h
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  rw [← h]
  exact hcard

private theorem elementary_wreath_quotient_separator
    {A D Q I : Type} [Group A] [Finite A] [Group D] [Finite D] [Group Q] [MulAction Q I] [Fintype I]
    (ρ : A →* WreathProduct D Q I) (hρ : Function.Injective ρ)
    (N : Subgroup D) [N.Normal] [IsMulCommutative N] {p : ℕ} [Fact p.Prime]
    (hpow : ∀ a : N, a^p = 1) (hTop : ∀ i j : I, ∃ a : A, (ρ a).right • i = j)
    (hI : 2 ≤ Nat.card I) :
    let := zmodModule hpow
    let K := ((WreathProduct.map (QuotientGroup.mk' N)).comp ρ).ker
    IsMulCommutative (QuotientGroup.mk' K).ker ∧
      OrbitFibre.SeparatesKernelQuotients (QuotientGroup.mk' K) (Multiplicative (ZMod p))
        (Module.finrank (ZMod p) (Additive N) * (Nat.card I/2)) := by
  let := zmodModule hpow
  let : Module.Finite (ZMod p) (Additive N) := Module.Finite.of_finite
  let φ := QuotientGroup.mk' N
  let ρ' := QuotientGroup.kerLift ((WreathProduct.map φ).comp ρ)
  let τ := elementaryNormalQuotientRepresentation N hpow
  let E : φ.ker ≃* Multiplicative (Additive N) := MulEquiv.subgroupCongr (QuotientGroup.ker_mk' N)
  have hτ := elementaryNormalQuotientRepresentation_chart N hpow
  have hTop' := wreath_quotient_top_pretransitive ρ φ hTop
  have hgen := wreath_coordinate_dual_of_pretransitive ρ' τ hTop' hI
  have hsep := elementary_wreath_separates_of_ambient_dual ρ φ E τ hτ hρ hgen
  let K := ((WreathProduct.map φ).comp ρ).ker
  let e := (MulEquiv.subgroupCongr (QuotientGroup.ker_mk' K)).trans
    (elementaryWreathKernelEquiv ρ φ E τ hτ hρ)
  exact ⟨isMulCommutative_iff.mpr (fun x y => e.injective (by rw [map_mul,map_mul,mul_comm])),hsep⟩

private theorem odd_affine_degree_bound {p d : ℕ} (hp : p.Prime) (hpo : Odd p)
    (hr : 5 ≤ p^d) : 64*d+7 ≤ 15*p^d := by
  have hp3 : 3 ≤ p := by
    have htwo := hp.two_le
    have hne : p ≠ 2 := by
      intro h
      subst p
      exact (show ¬Odd (2:ℕ) by decide) hpo
    omega
  cases d with
  | zero => norm_num at hr
  | succ d =>
    cases d with
    | zero => simp only [zero_add,pow_one] at hr ⊢; omega
    | succ k =>
      change 64*(k+2)+7 ≤ 15*p^(k+2)
      clear hr

      induction k with
      | zero =>
        have h := Nat.pow_le_pow_left hp3 2
        norm_num at h ⊢
        omega
      | succ k ih =>
        change 64*(k+2)+7 ≤ 15*p^(k+2) at ih

        change 64*(k.succ+2)+7 ≤ 15*p^(k.succ+2)
        have hmul := Nat.mul_le_mul_left (15*p^(k+2)) hp3
        have hnext : 15*p^(k.succ+2) = (15*p^(k+2))*p := by
          rw [show k.succ+2 = (k+2)+1 by omega,pow_succ,mul_assoc]
        rw [hnext]
        omega

private theorem odd_affine_block_gap {p d s w : ℕ} (hp : p.Prime) (hpo : Odd p)
    (hr : 5 ≤ p^d) (hs : 2 ≤ s) (hw : p^d * s = w) :
    (11/60:ℝ) ≤ ((w/2:ℕ):ℝ)/4-(8/15:ℝ)*(d*(s/2):ℕ)-(((p^d-1)/2)*s:ℕ)/8 := by
  obtain ⟨a,ha⟩ := hpo.pow (n := d)
  have hdeg : p^d = 2*a+1 := by simpa [two_mul] using ha
  have hv : (p^d-1)/2 = a := by omega
  have hw' : w = s + 2*(a*s) := by rw [← hw,hdeg,add_mul,one_mul,mul_assoc,add_comm]
  have hdiv : w/2 = s/2 + a*s := by rw [hw',Nat.add_mul_div_left s (a*s) (by decide)]
  have hb := odd_affine_degree_bound hp hpo hr
  rw [hdeg] at hb
  have hbR : (64:ℝ)*d + 7 ≤ 15*(2*(a:ℝ)+1) := by exact_mod_cast hb
  have hcoef : (11/60:ℝ) ≤ ((a:ℝ)+1)/4 - 8/15*d := by linarith only [hbR]
  have hq : (1:ℝ) ≤ ((s/2:ℕ):ℝ) := by exact_mod_cast (show 1 ≤ s/2 from by omega)
  have hm : (2:ℝ)*(a:ℝ)*((s/2:ℕ):ℝ) ≤ ((a*s:ℕ):ℝ) := by
    exact_mod_cast (show 2*a*(s/2) ≤ a*s from by
      rw [mul_comm 2 a,mul_assoc]
      exact Nat.mul_le_mul_left a (by omega))
  calc
    (11/60:ℝ) ≤ (11/60)*((s/2:ℕ):ℝ) := by linarith only [hq]
    _ ≤ (((a:ℝ)+1)/4 - 8/15*d)*((s/2:ℕ):ℝ) :=
      mul_le_mul_of_nonneg_right hcoef (Nat.cast_nonneg _)
    _ ≤ _ := by
      rw [hv,hdiv]
      push_cast at hm ⊢
      nlinarith only [hm]

set_option maxHeartbeats 500000 in

set_option synthInstance.maxHeartbeats 80000 in
theorem odd_affine_block_comparison {w : ℕ}
    (U : Subgroup (Perm (Fin w))) [IsPretransitive U (Fin w)] {x : Fin w}
    {B : Set (Fin w)} (hB : IsMinimalBlock U x B) (hOdd : Odd (Nat.card B))
    (hr : 5 ≤ Nat.card B)
    (N : Subgroup (inducedGroup (stabilizer U B) B)) [N.Normal] [IsMulCommutative N]
    (hN : N ≠ ⊥) :
    ∃ (v : ℕ) (L : Subgroup (Perm (Fin v))) (D η : ℝ), 0 ≤ D ∧
      (3/32:ℝ) ≤ ((w/2:ℕ):ℝ)/4-η-(v:ℝ)/8 ∧
      ∀ b (J : Subgroup (Perm (Fin b))),
        (Nat.card (OrbitQuotientMap J U):ℝ) ≤ D*(2:ℝ)^(η*b)*Nat.card (OrbitQuotientMap J L) := by
  classical
  let x₀ : B := ⟨x,hB.mem⟩
  obtain ⟨p,d,hp,hSize⟩ := primitive_commutative_minimal_normal_degree_prime_power
    hB.isPreprimitive_inducedGroup x₀ N hN
    (primitive_commutative_normal_is_minimal hB.isPreprimitive_inducedGroup x₀ N)
  have hR : 5 ≤ p^d := hSize ▸ hr
  have hd : 1 ≤ d := by
    by_contra! h
    have he : d = 0 := by omega
    norm_num [he] at hR
  have hpo : Odd p := (Nat.odd_pow_iff (by omega : d ≠ 0)).mp (hSize ▸ hOdd)
  have hp2 : p.Coprime 2 := hpo.coprime_two_right
  let s := Nat.card (blockSystem U B)
  have hs : 2 ≤ s := hB.two_le_card_blockSystem
  let : Fintype (blockSystem U B) := Fintype.ofFinite _
  let : Fact p.Prime := ⟨hp⟩
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hNpow := primitive_commutative_normal_pow_eq_one_of_prime_power
    hB.isPreprimitive_inducedGroup x₀ N hN hp hSize
  let := zmodModule hNpow
  have hNcard := (Nat.card_congr
    (primitive_commutative_normal_eval_equiv hB.isPreprimitive_inducedGroup x₀ N hN)).trans hSize
  have hNdim := elementary_normal_finrank_eq_of_card N hNpow hNcard
  let ρ : U →* WreathProduct (inducedGroup (stabilizer U B) B) (inducedGroup U (blockSystem U B))
      (blockSystem U B) :=
    hB.canonicalLabelling.imprimitiveEmbedding (Classical.arbitrary _)
  have hρ : Function.Injective ρ := hB.canonicalLabelling.imprimitiveEmbedding_injective _
  have hTop (i j : blockSystem U B) : ∃ a : U, (ρ a).right • i = j := MulAction.exists_smul_eq U i j
  let φ := QuotientGroup.mk' N
  let K := ((WreathProduct.map φ).comp ρ).ker
  let π := QuotientGroup.mk' K
  let ρ' := QuotientGroup.kerLift ((WreathProduct.map φ).comp ρ)
  have hρ' : Function.Injective ρ' :=
    QuotientGroup.kerLift_injective ((WreathProduct.map φ).comp ρ)
  obtain ⟨hComm,hsep⟩ := elementary_wreath_quotient_separator ρ hρ N hNpow hTop hs
  let : IsMulCommutative π.ker := hComm
  have hsep' : OrbitFibre.SeparatesKernelQuotients π (Multiplicative (ZMod p)) (d*(s/2)) := by
    simpa only [hNdim] using hsep
  obtain ⟨a,ha⟩ :=
    primitive_affine_inverse_pair_compression hB.isPreprimitive_inducedGroup x₀ N hN hOdd
  let T := a.ker
  obtain ⟨hTComm,hTpow⟩ := commutative_exponent_two_of_card_le_two T ha
  let : IsMulCommutative T := hTComm
  let := zmodModule hTpow
  have hTdim := elementary_normal_finrank_le_one_of_card T hTpow ha
  let ψ := QuotientGroup.mk' T
  let R := ((WreathProduct.map ψ).comp ρ').ker
  let q := QuotientGroup.mk' R
  let ρ'' := QuotientGroup.kerLift ((WreathProduct.map ψ).comp ρ')
  have hρ'' : Function.Injective ρ'' :=
    QuotientGroup.kerLift_injective ((WreathProduct.map ψ).comp ρ')
  have hTop' := wreath_quotient_top_pretransitive ρ φ hTop
  obtain ⟨hComm',hsep''⟩ := elementary_wreath_quotient_separator ρ' hρ' T hTpow hTop' hs
  let : IsMulCommutative q.ker := hComm'
  have ht : Module.finrank (ZMod 2) (Additive T) * (s/2) ≤ d*(s/2) :=
    Nat.mul_le_mul_right _ (hTdim.trans hd)
  obtain ⟨D,hCount⟩ := quotient_maps_le_of_joint_coprime_character_bounds π
    (QuotientGroup.mk'_surjective K) q (QuotientGroup.mk'_surjective R) hp.pos Nat.prime_two.pos
    hp2 hsep' hsep'' (le_refl (d*(s/2))) ht
  let u := QuotientGroup.lift T a le_rfl
  have hu : Function.Injective u := (QuotientGroup.injective_lift_iff T a le_rfl).mpr rfl
  have hV : 0 < (Nat.card B-1)/2 := by omega
  let : NeZero ((Nat.card B-1)/2) := ⟨Nat.ne_of_gt hV⟩
  obtain ⟨g,hg⟩ := wreath_faithful_comparator ρ'' hρ'' u hu
  let η : ℝ := (8/15:ℝ)*(d*(s/2):ℕ)
  refine ⟨_,g.range,D,η,by positivity,?_,?_⟩
  · have hw : p^d * s = w := by simpa only [hSize,Nat.card_fin] using hB.card_mul_card_blockSystem
    simpa only [η,hSize,Fintype.card_eq_nat_card] using (show (3/32:ℝ) ≤ _ from (by norm_num : (3/32:ℝ) ≤ 11/60).trans
      (odd_affine_block_gap hp hpo hR hs hw))
  · intro b J
    have h := hCount b J
    rw [orbit_quotient_maps_congr J (MonoidHom.ofInjective hg)] at h
    exact h

end Erdos1162
end M992

section M1013
namespace Erdos1162

theorem separates_of_dual_generators_on_lifts {U Q L V : Type} [Group U] [Group Q] [Group L]
    [AddCommGroup V] (p : ℕ) [Fact p.Prime] [Module (ZMod p) V]
    (π : U →* Q) (e : π.ker ≃* Multiplicative V) (ρ : Representation (ZMod p) L V) (lift : L → U)
    (hact : ∀ g k, (e (MulAut.conjNormal (lift g) k)).toAdd = ρ g (e k).toAdd)
    {t : ℕ} (hgen : SubrepresentationsGeneratedByAtMost ρ.dual t) :
    ∀ I : OrbitFibre.InvariantKernelSubgroups π,
      ∃ χ : Fin t → (π.ker →* Multiplicative (ZMod p)), (∀ j, I.val ≤ (χ j).ker) ∧
        ∀ k : π.ker, (∀ (g : L) (j : Fin t), χ j (MulAut.conjNormal (lift g) k) = 1) →
          k ∈ I.val := by
  classical
  intro I
  let A := AddSubgroup.toZModSubmodule p (I.val.map e.toMonoidHom).toAddSubgroup'
  have mem (k : π.ker) : (e k).toAdd ∈ A ↔ k ∈ I.val := by
    change e k ∈ I.val.map e.toMonoidHom ↔ _
    constructor
    · rintro ⟨x,hx,he⟩
      exact e.injective he ▸ hx
    · exact fun h => ⟨k,h,rfl⟩
  have inv (g : L) (v : V) (hv : v ∈ A) : ρ g v ∈ A := by
    let k := e.symm (Multiplicative.ofAdd v)
    have he : (e k).toAdd = v := congrArg Multiplicative.toAdd (e.apply_symm_apply _)
    rw [← he,← hact]
    exact (mem _).mpr (I.property (lift g) k ((mem k).mp (he ▸ hv)))
  let W : Subrepresentation ρ.dual :=
    { toSubmodule := A.dualAnnihilator
      apply_mem_toSubmodule := by
        intro g f hf
        apply (A.mem_dualAnnihilator _).mpr
        intro x hx
        exact (A.mem_dualAnnihilator f).mp hf _ (inv g⁻¹ x hx) }
  obtain ⟨a,ha⟩ := hgen W
  let χ (j : Fin t) : π.ker →* Multiplicative (ZMod p) :=
    (a j).val.toAddMonoidHom.toMultiplicative.comp e.toMonoidHom
  refine ⟨χ,?_,?_⟩
  · intro j k hk
    exact (A.mem_dualAnnihilator _).mp (a j).property _ ((mem k).mpr hk)
  · intro k hk
    let v := (e k).toAdd
    let Z : Subrepresentation W.toRepresentation :=
      { toSubmodule :=
          { carrier := {f | ∀ g : L, f.val (ρ g v) = 0}
            zero_mem' := fun _ => rfl
            toAddSubmonoid.add_mem' := fun hx hy g => by
              change _ + _ = (0 : ZMod p)
              rw [hx g,hy g,add_zero]
            smul_mem' := fun c _ hx g => by
              change c * _ = 0
              rw [hx g,mul_zero] }
        apply_mem_toSubmodule := by
          intro g f hf u
          change f.val (ρ g⁻¹ (ρ u v)) = 0
          simpa only [map_mul,Module.End.mul_apply] using hf (g⁻¹*u) }
    have hZ : (⊤ : Submodule _ W.toRepresentation.asModule) ≤ Z.asSubmodule := by
      rw [← ha]
      apply Submodule.span_le.mpr
      rintro _ ⟨j,rfl⟩ g
      have hh := hk g j
      change (a j).val (e (MulAut.conjNormal (lift g) k)).toAdd = 0 at hh
      rwa [hact] at hh
    apply (mem k).mp
    apply (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff A v).mp
    intro f hf
    have h := hZ (show (⟨f,hf⟩ : W.toRepresentation.asModule) ∈ ⊤ from trivial)
    simpa only [map_one,Module.End.one_apply] using h (1 : L)

open WreathProduct

theorem elementary_wreath_separates_on_lifts
    {A D Q I L V H : Type} [Group A] [Group D] [Group Q] [MulAction Q I]
    [Group L] [Group H] [AddCommGroup V] {p : ℕ} [Fact p.Prime] [Module (ZMod p) V]
    (ρ : A →* WreathProduct D Q I) (φ : D →* L)
    (E : φ.ker ≃* Multiplicative V) (τ : Representation (ZMod p) L V)
    (hτ : ∀ d : D, ∀ k : φ.ker, (E (MulAut.conjNormal d k)).toAdd = τ (φ d) (E k).toAdd)
    (hρ : Function.Injective ρ)
    (f : H →* A ⧸ ((WreathProduct.map φ).comp ρ).ker)
    (lift : H → A) (hlift : ∀ g, QuotientGroup.mk' ((WreathProduct.map φ).comp ρ).ker (lift g) = f g)
    {t : ℕ} (hgen : SubrepresentationsGeneratedByAtMost
      (wreathCoordinateRepresentation
        ((QuotientGroup.kerLift ((WreathProduct.map φ).comp ρ)).comp f) τ).dual t) :
    let π := QuotientGroup.mk' ((WreathProduct.map φ).comp ρ).ker
    ∀ I : OrbitFibre.InvariantKernelSubgroups π,
      ∃ χ : Fin t → (π.ker →* Multiplicative (ZMod p)), (∀ j, I.val ≤ (χ j).ker) ∧
        ∀ k : π.ker, (∀ (g : H) (j : Fin t), χ j (MulAut.conjNormal (lift g) k) = 1) →
          k ∈ I.val := by
  classical
  let R := A ⧸ ((WreathProduct.map φ).comp ρ).ker
  let π : A →* R := QuotientGroup.mk' _
  let σ :=
    wreathCoordinateRepresentation ((QuotientGroup.kerLift ((WreathProduct.map φ).comp ρ)).comp f) τ
  let S := elementaryWreathSubrepresentation ρ φ E τ hτ
  let σS : Representation (ZMod p) H S.toSubmodule := S.toRepresentation.comp f
  let d : σ.dual.IntertwiningMap σS.dual := {
    toLinearMap := S.toSubmodule.subtype.dualMap
    isIntertwining' _ := rfl }
  have hd : Function.Surjective d := LinearMap.dualMap_surjective_of_injective Subtype.val_injective
  let e := (MulEquiv.subgroupCongr (QuotientGroup.ker_mk' ((WreathProduct.map φ).comp ρ).ker)).trans
    (elementaryWreathKernelEquiv ρ φ E τ hτ hρ)
  apply separates_of_dual_generators_on_lifts p π e σS lift _
    (SubrepresentationsGeneratedByAtMost.of_surjective_intertwining hgen d hd)
  intro g k
  apply Subtype.ext
  let k' : ((WreathProduct.map φ).comp ρ).ker := (MulEquiv.subgroupCongr (QuotientGroup.ker_mk' ((WreathProduct.map φ).comp ρ).ker)) k
  have h := vectorKernelCoordinates_conj ρ φ E τ hτ (lift g) k'
  change (vectorKernelCoordinates ρ φ E (MulAut.conjNormal (lift g) k')).toAdd =
    wreathCoordinateRepresentation (QuotientGroup.kerLift ((WreathProduct.map φ).comp ρ)) τ (π (lift g))
      (vectorKernelCoordinates ρ φ E k').toAdd at h
  rw [hlift g] at h
  exact h

theorem elementary_wreath_quotient_character_of_cyclic_lift
    {A D Q I L : Type} [Group A] [Group D] [Group Q] [MulAction Q I]
    [Group L] [Fintype I] [DecidableEq I] {p : ℕ} [Fact p.Prime]
    (ρ : A →* WreathProduct D Q I) (φ : D →* L)
    (E : φ.ker ≃* Multiplicative (ZMod p)) (τ : Representation (ZMod p) L (ZMod p))
    (hτ : ∀ d : D, ∀ k : φ.ker, (E (MulAut.conjNormal d k)).toAdd = τ (φ d) (E k).toAdd)
    (hρ : Function.Injective ρ)
    (a : A) (i₀ : I) (hcycle : ∀ i, ∃ n : ℕ, (ρ a).right^n • i₀ = i)
    (N : Subgroup A) [N.Normal] :
    let q := QuotientGroup.mk' N
    let K := ((WreathProduct.map φ).comp ρ).ker
    let W := K.map q
    letI : W.Normal := (inferInstance : K.Normal).map q (QuotientGroup.mk'_surjective N)
    ∃ χ : W →* Multiplicative (ZMod p), ∀ v : W,
      (∀ n : ℤ, χ (MulAut.conjNormal (q a ^ n) v) = 1) → v = 1 := by
  classical
  let q := QuotientGroup.mk' N
  let K := ((WreathProduct.map φ).comp ρ).ker
  let W := K.map q
  let : W.Normal := (inferInstance : K.Normal).map q (QuotientGroup.mk'_surjective N)
  let π := QuotientGroup.mk' K
  let f := zpowersHom (A ⧸ K) (π a)
  let lift (g : Multiplicative ℤ) := a^g.toAdd
  have hlift (g : Multiplicative ℤ) : π (lift g) = f g := map_zpow π a g.toAdd
  let h := Multiplicative.ofAdd (1 : ℤ)
  have hright :
      (((QuotientGroup.kerLift ((WreathProduct.map φ).comp ρ)).comp f) h).right = (ρ a).right := by
    change (QuotientGroup.kerLift ((WreathProduct.map φ).comp ρ) ((π a)^((1:ℤ)))).right = _
    rw [zpow_one]
    rfl
  have hgen := (cyclic_wreath_scalar_uniform
    ((QuotientGroup.kerLift ((WreathProduct.map φ).comp ρ)).comp f) τ h i₀
    (by simpa only [hright] using hcycle)).2
  let e : π.ker ≃* K := MulEquiv.subgroupCongr (QuotientGroup.ker_mk' K)
  let m : π.ker →* W := (q.subgroupMap K).comp e.toMonoidHom
  have hm : Function.Surjective m := (q.subgroupMap_surjective K).comp e.surjective
  have hc (u : A) (k : π.ker) :
      m (MulAut.conjNormal u k) = MulAut.conjNormal (q u) (m k) := by
    apply Subtype.ext
    change q (u*k.val*u⁻¹) = q u*q k.val*(q u)⁻¹
    simp only [map_mul,map_inv]
  let S : OrbitFibre.InvariantKernelSubgroups π := ⟨m.ker,fun u k hk => by
    rw [MonoidHom.mem_ker,hc,MonoidHom.mem_ker.mp hk,map_one]⟩
  obtain ⟨c,hc₁,hc₂⟩ := elementary_wreath_separates_on_lifts ρ φ E τ hτ hρ f lift hlift hgen S
  let χ := m.liftOfSurjective hm ⟨c 0,hc₁ 0⟩
  have he (k : π.ker) : χ (m k) = c 0 k :=
    m.liftOfRightInverse_comp_apply (Function.surjInv hm) (Function.rightInverse_surjInv hm) ⟨c 0,hc₁ 0⟩ k
  refine ⟨χ,?_⟩
  intro v hv
  obtain ⟨k,rfl⟩ := hm v
  apply MonoidHom.mem_ker.mp
  apply hc₂ k
  intro g j
  have hj : j = 0 := Subsingleton.elim _ _
  rw [hj,← he,hc,show q (lift g) = q a ^ g.toAdd from map_zpow q a g.toAdd]
  exact hv g.toAdd

end Erdos1162
end M1013

section M1044
open Equiv MulAction
open scoped IsMulCommutative Pointwise

namespace Erdos1162

open WreathProduct

private abbrev p1044_C2 := Multiplicative (ZMod 2)
private abbrev P2 := Perm (Fin 2)
private abbrev PairTrivialGroup := PUnit.{1}

private def binaryToCyclicFour : p1044_C2 →* MulZMod4 where
  toFun x := if x = 1 then 1 else Multiplicative.ofAdd (2 : ZMod 4)
  map_one' := by decide +kernel
  map_mul' := by decide +kernel

private theorem binaryToCyclicFour_injective : Function.Injective binaryToCyclicFour := by
  decide +kernel

private theorem binary_exterior_characters_le {b : ℕ} (J : Subgroup (Perm (Fin b))) :
    Nat.card (J →* p1044_C2) ≤ 2^(b/2) := by
  let : Finite (J →* MulZMod4) := Finite.of_injective
    (fun f : J →* MulZMod4 => (f : J → MulZMod4)) DFunLike.coe_injective
  apply (Nat.card_le_card_of_injective (fun f : J →* p1044_C2 => binaryToCyclicFour.comp f) ?_).trans
    (card_hom_mulZMod4_le J)
  intro f g h
  ext x
  exact binaryToCyclicFour_injective (DFunLike.congr_fun h x)

private def pairTrivial : P2 →* PairTrivialGroup := 1

private noncomputable def pairKernelEquiv : pairTrivial.ker ≃* p1044_C2 := by
  have hker : pairTrivial.ker = ⊤ := by ext; simp [pairTrivial]
  let e : pairTrivial.ker ≃* P2 :=
    (MulEquiv.subgroupCongr hker).trans Subgroup.topEquiv
  have hc : Nat.card P2 = 2 := by rw [Nat.card_perm,Nat.card_fin]; decide
  let : IsCyclic pairTrivial.ker := isCyclic_of_prime_card (by
    rw [Nat.card_congr e.toEquiv,hc])
  apply mulEquivOfCyclicCardEq
  rw [Nat.card_congr e.toEquiv,hc,Nat.card_congr Multiplicative.toAdd,Nat.card_zmod]

private theorem pairKernelEquiv_conj (d : P2) (k : pairTrivial.ker) :
    (pairKernelEquiv (MulAut.conjNormal d k)).toAdd =
      (1 : Representation (ZMod 2) PairTrivialGroup (ZMod 2)) (pairTrivial d) (pairKernelEquiv k).toAdd := by
  have hc : ∀ a b : P2, a*b = b*a := by decide +kernel
  have hk : MulAut.conjNormal d k = k := by
    apply Subtype.ext
    simp only [MulAut.conjNormal_apply]
    rw [hc d k.val,mul_assoc,mul_inv_cancel,mul_one]
  rw [hk]
  rfl

private theorem five_point_has_transitive_cycle {I : Type} [Fintype I]
    (T : Subgroup (Perm I)) [IsPretransitive T I] (hI : Nat.card I = 5) (i₀ : I) :
    ∃ q : T, ∀ i, ∃ n : ℕ, q^n • i₀ = i := by
  classical
  have hd : 5 ∣ Nat.card T := by
    have h := Subgroup.index_dvd_card (stabilizer T i₀)
    rwa [index_stabilizer_of_transitive,hI] at h
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  obtain ⟨g,hg⟩ := exists_prime_orderOf_dvd_card' 5 hd
  have hg' : orderOf (g : Perm I) = Fintype.card I := by
    simpa only [Subgroup.orderOf_coe,← Nat.card_eq_fintype_card,hI] using hg
  have hp : (Fintype.card I).Prime := by
    rw [← Nat.card_eq_fintype_card,hI]
    exact Fact.out
  have hcyc : (g : Perm I).IsCycle := Perm.isCycle_of_prime_order'' hp hg'
  have hall : (g : Perm I).support = Finset.univ :=
    Finset.eq_univ_of_card _ (hcyc.orderOf.symm.trans hg')
  have hmove (x : I) : (g : Perm I) x ≠ x := by
    apply Perm.mem_support.mp
    rw [hall]
    exact Finset.mem_univ _
  refine ⟨g,fun i => ?_⟩
  obtain ⟨m,hm⟩ := hcyc.exists_pow_eq (hmove i₀) (hmove i)
  exact ⟨m,hm⟩

private theorem five_pair_wreath_quotient_maps_le {A I : Type} [Group A] [Finite A]
    [Fintype I] [Nonempty I] (T : Subgroup (Perm I)) [IsPretransitive T I]
    (hI : Nat.card I = 5) (ρ : A →* WreathProduct P2 T I)
    (hρ : Function.Injective ρ) (hTop : Function.Surjective (wreathTopHom ρ)) :
    ∃ D : ℕ, ∀ (b : ℕ) (J : Subgroup (Perm (Fin b))),
      Nat.card (OrbitQuotientMap J A) ≤ D*2^(b/2)*Nat.card (OrbitQuotientMap J T) := by
  classical
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let K := ((WreathProduct.map pairTrivial).comp ρ).ker
  let R := A ⧸ K
  let π : A →* R := QuotientGroup.mk' K
  let φ := QuotientGroup.kerLift ((WreathProduct.map pairTrivial).comp ρ)
  let τ : Representation (ZMod 2) PairTrivialGroup (ZMod 2) := 1
  let q := wreathTopHom φ
  have hright (a : A) : q (π a) = wreathTopHom ρ a := rfl
  have hq : Function.Surjective q := by
    intro t
    obtain ⟨a,ha⟩ := hTop t
    exact ⟨π a,(hright a).trans ha⟩
  have hi : Function.Injective q := by
    intro a b he
    apply QuotientGroup.kerLift_injective ((WreathProduct.map pairTrivial).comp ρ)
    apply SemidirectProduct.ext
    · funext i
      exact Subsingleton.elim _ _
    · exact he
  let e := MulEquiv.ofBijective q ⟨hi,hq⟩
  let i₀ : I := Classical.choice inferInstance
  obtain ⟨t,ht⟩ := five_point_has_transitive_cycle T hI i₀
  obtain ⟨r,hr⟩ := hq t
  have hgen := (cyclic_wreath_scalar_uniform φ τ r i₀ (by
    intro i
    change ∃ n : ℕ, q r^n • i₀ = i
    rw [hr]
    exact ht i)).2
  have hsep := elementary_wreath_separates_of_ambient_dual ρ pairTrivial pairKernelEquiv τ
    pairKernelEquiv_conj hρ hgen
  let eK₀ : K ≃* Multiplicative
      (elementaryWreathSubrepresentation ρ pairTrivial pairKernelEquiv τ pairKernelEquiv_conj).toSubmodule :=
    elementaryWreathKernelEquiv ρ pairTrivial pairKernelEquiv τ pairKernelEquiv_conj hρ
  let j : π.ker ≃* K := MulEquiv.subgroupCongr (QuotientGroup.ker_mk' K)
  let eK := j.trans eK₀
  let : IsMulCommutative π.ker := isMulCommutative_iff.mpr (fun x y =>
    eK.injective (by rw [map_mul,map_mul,mul_comm]))
  refine ⟨Nat.card (OrbitFibre.InvariantKernelSubgroups π) * Nat.card π.ker ^ Group.rank R,?_⟩
  intro b J
  rw [← orbit_quotient_maps_congr J e]
  simpa only [pow_one] using quotient_maps_le_of_exterior_character_bound π
    (QuotientGroup.mk'_surjective K) J hsep (fun F => binary_exterior_characters_le F.exteriorKernel)

theorem five_pair_ten_quotient_maps_le (U : Subgroup (Perm (Fin 10)))
    [IsPretransitive U (Fin 10)] {x : Fin 10} {B : Set (Fin 10)} (hB : IsMinimalBlock U x B)
    (hsize : Nat.card B = 2) :
    ∃ (T : Subgroup (Perm (Fin 5))) (D : ℕ), ∀ (b : ℕ) (J : Subgroup (Perm (Fin b))),
      Nat.card (OrbitQuotientMap J U) ≤ D*2^(b/2)*Nat.card (OrbitQuotientMap J T) := by
  classical
  let F := hB.canonicalLabelling.imprimitiveEmbedding (Classical.arbitrary _)
  let e := Finite.equivFinOfCardEq hsize
  let f : inducedGroup (stabilizer U B) B →* P2 :=
    e.permCongrHom.toMonoidHom.comp (inducedGroup (stabilizer U B) B).subtype
  have hf : Function.Injective f :=
    e.permCongrHom.injective.comp (inducedGroup (stabilizer U B) B).subtype_injective
  let T := inducedGroup U (blockSystem U B)
  let ρ := (WreathProduct.map (Q := T) (I := blockSystem U B) f).comp F
  have hρ : Function.Injective ρ := by
    intro a b he
    apply hB.canonicalLabelling.imprimitiveEmbedding_injective (Classical.arbitrary _)
    apply SemidirectProduct.ext
    · funext i
      apply hf
      exact congrArg (fun z : WreathProduct P2 T (blockSystem U B) => z.left i) he
    · exact congrArg (fun z : WreathProduct P2 T (blockSystem U B) => z.right) he
  let : Fintype (blockSystem U B) := Fintype.ofFinite _
  have hs : Nat.card (blockSystem U B) = 5 := by
    have h := hB.card_mul_card_blockSystem
    rw [hsize,Nat.card_fin] at h
    omega
  have htop : Function.Surjective (wreathTopHom ρ) := toInducedGroup_surjective
  obtain ⟨D,hD⟩ := five_pair_wreath_quotient_maps_le T hs ρ hρ htop
  let t := numberedGroupEquiv T (Finite.equivFinOfCardEq hs)
  refine ⟨numberedGroup T (Finite.equivFinOfCardEq hs),D,fun b J => ?_⟩
  rw [← orbit_quotient_maps_congr J t]
  exact hD b J

end Erdos1162
end M1044

section M1046
open Equiv MulAction
open scoped BigOperators

namespace Erdos1162

abbrev TwoBlockOnto (G Q : Type) [Group G] [Group Q] :=
  {f : G →* Q // Function.Surjective f}

private noncomputable def ontoCongrSource {G H Q : Type} [Group G] [Group H] [Group Q]
    (e : G ≃* H) : TwoBlockOnto G Q ≃ TwoBlockOnto H Q where
  toFun f := ⟨f.val.comp e.symm.toMonoidHom,f.property.comp e.symm.surjective⟩
  invFun f := ⟨f.val.comp e.toMonoidHom,f.property.comp e.surjective⟩
  left_inv f := by ext x; change f.val (e.symm (e x)) = f.val x; rw [e.symm_apply_apply]
  right_inv f := by ext x; change f.val (e (e.symm x)) = f.val x; rw [e.apply_symm_apply]

private local instance finiteTwoBlockHom {G Q : Type} [Group G] [Group Q] [Finite G] [Finite Q] :
    Finite (G →* Q) := Finite.of_injective (fun f : G →* Q => (f : G → Q)) DFunLike.coe_injective

abbrev TwoBlockTop := Perm (Fin 2)

abbrev TwoBlockWreath (D : Type) [Group D] := WreathProduct D TwoBlockTop (Fin 2)

def two_block_subgroup_top {U D : Type} [Group U] [Group D]
    (ρ : U →* TwoBlockWreath D) : U →* TwoBlockTop :=
  WreathProduct.blockProjection.comp ρ

def two_block_subgroup_coordinate {U D : Type} [Group U] [Group D]
    (ρ : U →* TwoBlockWreath D) : (two_block_subgroup_top ρ).ker →* D where
  toFun u := (ρ u.val).left 0
  map_one' := by simp
  map_mul' u v := by
    change (ρ (u.val*v.val)).left 0 = _
    rw [map_mul,WreathProduct.mul_left_apply,
      show (ρ u.val).right = 1 from u.property]
    rfl

theorem two_block_subgroup_epimorphism_le {J U D : Type} [Group J] [Finite J]
    [Group U] [Finite U] [Group D] [Finite D]
    (ρ : U →* TwoBlockWreath D) (hρ : Function.Injective ρ)
    (htop : Function.Surjective (two_block_subgroup_top ρ)) (A : ℕ)
    (hA : ∀ F : Subgroup J, Nat.card (TwoBlockOnto F (two_block_subgroup_coordinate ρ).range) ≤ A) :
    Nat.card (TwoBlockOnto J U) ≤
      Nat.card U^Nat.card TwoBlockTop * A * Nat.card (TwoBlockOnto J TwoBlockTop) := by
  classical
  let W := TwoBlockWreath D
  let top := two_block_subgroup_top ρ
  let C := (two_block_subgroup_coordinate ρ).range
  let map (φ : TwoBlockOnto J U) : TwoBlockOnto J TwoBlockTop :=
    ⟨top.comp φ.val,htop.comp φ.property⟩
  let : Fintype (TwoBlockOnto J TwoBlockTop) := Fintype.ofFinite _
  rw [← Nat.card_congr (Equiv.sigmaFiberEquiv map),Nat.card_sigma]
  have hfibre (θ : TwoBlockOnto J TwoBlockTop) :
      Nat.card {φ // map φ = θ} ≤ Nat.card U^Nat.card TwoBlockTop * A := by
    choose s hs using θ.property
    let F := θ.val.ker
    let L := {φ // map φ = θ}
    let w (φ : L) := ρ.comp φ.val.val
    have projection (φ : L) (g : J) : (w φ g).right = θ.val g :=
      DFunLike.congr_fun (congrArg Subtype.val φ.property) g
    have projects_one (φ : L) (k : F) : (w φ k.val).right = 1 :=
      (projection φ k.val).trans k.property
    let lift (φ : L) : F →* top.ker := (φ.val.val.comp F.subtype).codRestrict top.ker (projects_one φ)
    have hlift (φ : L) : Function.Surjective (lift φ) := by
      intro u
      obtain ⟨g,hg⟩ := φ.val.property u.val
      have hm : g ∈ F := (projection φ g).symm.trans (by rw [show w φ g = ρ u.val from congrArg ρ hg]; exact u.property)
      exact ⟨⟨g,hm⟩,Subtype.ext hg⟩
    let coord (φ : L) := (two_block_subgroup_coordinate ρ).rangeRestrict.comp (lift φ)
    have hcoord (φ : L) : Function.Surjective (coord φ) :=
      (two_block_subgroup_coordinate ρ).rangeRestrict_surjective.comp (hlift φ)
    let enc (φ : L) : (TwoBlockTop → U) × TwoBlockOnto F C :=
      (fun t => φ.val.val (s t),⟨coord φ,hcoord φ⟩)
    have hi : Function.Injective enc := by
      intro φ χ h
      have hev : ∀ t, φ.val.val (s t) = χ.val.val (s t) := congrFun (congrArg Prod.fst h)
      have hevρ (t : TwoBlockTop) : w φ (s t) = w χ (s t) := congrArg ρ (hev t)
      have hleft (k : F) : (w φ k.val).left 0 = (w χ k.val).left 0 := by
        have hcoord := congrArg (fun z : (TwoBlockTop → U) × TwoBlockOnto F C => (z.2.val k).val) h
        exact hcoord
      let τ : TwoBlockTop := Equiv.swap 0 1
      let x := s τ
      have hτ : τ⁻¹ • (0 : Fin 2) = 1 := by decide
      have hright : (w φ x).right = τ := (projection φ x).trans (hs τ)
      have hres (g : F) : φ.val.val g.val = χ.val.val g.val := by
        apply hρ
        change w φ g.val = w χ g.val
        apply SemidirectProduct.ext
        · funext i
          fin_cases i
          · exact hleft g
          · have hm : x*g.val*x⁻¹ ∈ F := by
              change θ.val (x*g.val*x⁻¹) = 1
              simp [show θ.val g.val = 1 from g.property]
            have hh := hleft ⟨x*g.val*x⁻¹,hm⟩
            change (w φ (x*g.val*x⁻¹)).left 0 = (w χ (x*g.val*x⁻¹)).left 0 at hh
            rw [map_mul,map_mul,map_inv,map_mul,map_mul,map_inv,
              WreathProduct.conj_eq_inl _ (projects_one φ g),
              WreathProduct.conj_eq_inl _ (projects_one χ g)] at hh
            simp only [SemidirectProduct.left_inl] at hh
            rw [← hevρ τ,hright,hτ] at hh
            exact mul_left_cancel (mul_right_cancel hh)
        · exact (projects_one φ g).trans (projects_one χ g).symm
      apply Subtype.ext
      apply Subtype.ext
      apply MonoidHom.ext
      intro g
      let t := θ.val g
      have hm : (s t)⁻¹*g ∈ F := by
        change θ.val ((s t)⁻¹*g) = 1
        rw [map_mul,map_inv,hs]
        exact inv_mul_cancel t
      have hh := hres ⟨(s t)⁻¹*g,hm⟩
      change φ.val.val ((s t)⁻¹*g) = χ.val.val ((s t)⁻¹*g) at hh
      rw [map_mul,map_inv,map_mul,map_inv,hev] at hh
      exact mul_left_cancel hh
    exact (Nat.card_le_card_of_injective enc hi).trans (by
      rw [Nat.card_prod,Nat.card_fun]
      exact Nat.mul_le_mul_left _ (hA F))
  refine (Finset.sum_le_sum (fun θ _ => hfibre θ)).trans_eq ?_
  simp [Nat.card_eq_fintype_card,mul_comm]

private theorem pair_top_epi_card_le {b : ℕ} (J : Subgroup (Perm (Fin b))) :
    Nat.card (TwoBlockOnto J TwoBlockTop) ≤ 2^(b/2) := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let B := Multiplicative (ZMod 2)
  let e : TwoBlockTop ≃* B := mulEquivOfPrimeCardEq (p := 2) (by rw [Nat.card_perm,Nat.card_fin]; decide)
    (by rw [Nat.card_congr Multiplicative.toAdd,Nat.card_zmod])
  let f (φ : TwoBlockOnto J TwoBlockTop) : J →* B := e.toMonoidHom.comp φ.val
  let : Finite (J →* B) := Finite.of_injective (fun f : J →* B => (f : J → B)) DFunLike.coe_injective
  have hf : Function.Injective f := fun _ _ h => Subtype.ext (MonoidHom.ext fun j =>
    e.injective (DFunLike.congr_fun h j))
  apply (Nat.card_le_card_of_injective f hf).trans
  exact permutation_prime_character_card_le Nat.prime_two J

theorem two_block_subgroup_epimorphism_le_general {U D : Type} [Group U] [Finite U] [Group D] [Finite D]
    (ρ : U →* TwoBlockWreath D) (hρ : Function.Injective ρ)
    (htop : Function.Surjective (two_block_subgroup_top ρ)) (C p : ℕ)
    (hC : ∀ (b : ℕ) (J : Subgroup (Perm (Fin b))),
      Nat.card (TwoBlockOnto J (two_block_subgroup_coordinate ρ).range) ≤ C*p^(b/p))
    (b : ℕ) (J : Subgroup (Perm (Fin b))) :
    Nat.card (TwoBlockOnto J U) ≤ (Nat.card U^Nat.card TwoBlockTop*C) * (2^(b/2)*p^(b/p)) := by
  have ha (F : Subgroup J) : Nat.card (TwoBlockOnto F (two_block_subgroup_coordinate ρ).range) ≤ C*p^(b/p) := by
    let e := F.equivMapOfInjective J.subtype Subtype.val_injective
    refine (le_of_eq (Nat.card_congr (ontoCongrSource e))).trans ?_
    exact hC b (F.map J.subtype)
  apply (two_block_subgroup_epimorphism_le ρ hρ htop (C*p^(b/p)) ha).trans
  exact (Nat.mul_le_mul_left _ (pair_top_epi_card_le J)).trans_eq (by ring)

end Erdos1162
end M1046

section M1066
open Equiv MulAction
open scoped Pointwise

namespace Erdos1162

open WreathProduct

variable (U : Subgroup (Perm (Fin 8))) [IsPretransitive U (Fin 8)]
    {x : Fin 8} {B : Set (Fin 8)} (hB : IsMinimalBlock U x B)

theorem two_quartet_pairing_has_faithful_six_label_action
    (hsize : Nat.card B = 4) (hblocks : Nat.card (blockSystem U B) = 2) :
    ∃ f : (U ⧸ quartetTranslationKernel U hB hsize) →* Perm (Fin 6), Function.Injective f := by
  let D := (quartetPairing (inducedGroup (stabilizer U B) B) hsize).range
  let T := inducedGroup U (blockSystem U B)
  let ρ := quartetPairingWreath U hB hsize
  have hn : Nat.card (Fin 3 × (blockSystem U B)) = 6 := by
    rw [Nat.card_prod,Nat.card_fin,hblocks]
  let e := Finite.equivFinOfCardEq hn
  let f := WreathProduct.toPerm D T (blockSystem U B) (Fin 3)
  exact ⟨e.permCongrHom.toMonoidHom.comp (f.comp ρ),e.permCongrHom.injective.comp
    (WreathProduct.toPerm_injective.comp (quartetPairingWreath_injective U hB hsize))⟩

include hB in

theorem two_quartet_action_solvable
    (hsize : Nat.card B = 4) (hblocks : Nat.card (blockSystem U B) = 2) :
    Group.IsSolvable U := by
  let D := (inducedGroup (stabilizer U B) B)
  let T := inducedGroup U (blockSystem U B)
  let ρ := hB.canonicalLabelling.imprimitiveEmbedding (Classical.arbitrary _)
  let τ := wreathTopHom ρ
  have hρ := hB.canonicalLabelling.imprimitiveEmbedding_injective (Classical.arbitrary _)
  let e := Finite.equivFinOfCardEq hblocks
  let q := Finite.equivFinOfCardEq hsize
  let : Group.IsSolvable (Perm (Fin 4)) := symmetric_four_solvable
  let : Group.IsSolvable D :=
    Group.isSolvable_of_isSolvable_injective
      (f := q.permCongrHom.toMonoidHom.comp D.subtype)
      (q.permCongrHom.injective.comp D.subtype_injective)
  have h2 : Nat.card (Perm (Fin 2)) = 2 := by rw [Nat.card_perm,Nat.card_fin]; decide
  let : IsCyclic (Perm (Fin 2)) := isCyclic_of_prime_card h2
  let : IsMulCommutative (Perm (Fin 2)) := (inferInstance : IsCyclic (Perm (Fin 2))).isMulCommutative
  let : Group.IsSolvable T :=
    Group.isSolvable_of_isSolvable_injective
      (f := e.permCongrHom.toMonoidHom.comp T.subtype)
      (e.permCongrHom.injective.comp T.subtype_injective)
  let g : τ.ker →* D × D := {
    toFun a := ((ρ a.val).left (e.symm 0),(ρ a.val).left (e.symm 1))
    map_one' := by
      change ((ρ (1 : U)).left (e.symm 0),(ρ (1 : U)).left (e.symm 1)) = 1
      simp only [ρ.map_one,one_left_apply]
      rfl
    map_mul' a b := by
      have h : (ρ a.val).right = 1 := a.property
      change ((ρ (a.val*b.val)).left (e.symm 0),(ρ (a.val*b.val)).left (e.symm 1)) = _
      simp only [map_mul,mul_left_apply,h,inv_one,one_smul]
      rfl }
  have hg : Function.Injective g := by
    intro a b he
    apply Subtype.ext
    apply hρ
    apply WreathProduct.ext
    · intro i
      obtain ⟨j,rfl⟩ := e.symm.surjective i
      fin_cases j
      · exact congrArg Prod.fst he
      · exact congrArg Prod.snd he
    · exact (show (ρ a.val).right = 1 from a.property).trans b.property.symm
  let : Group.IsSolvable τ.ker := Group.isSolvable_of_isSolvable_injective (f := g) hg
  exact Group.isSolvable_of_ker_le_range τ.ker.subtype τ (by simp)

theorem two_quartet_independent_quotient_maps_le
    (hsize : Nat.card B = 4) (hblocks : Nat.card (blockSystem U B) = 2)
    (hfull : Function.Surjective (quartetTranslationCoordinates U hB hsize))
    (hmin : ∀ N : Subgroup U, N.Normal → N ≤ quartetTranslationKernel U hB hsize →
      N = ⊥ ∨ N = quartetTranslationKernel U hB hsize)
    (hself : Subgroup.centralizer (quartetTranslationKernel U hB hsize : Set U) ≤
      quartetTranslationKernel U hB hsize) :
    ∃ V : Subgroup (Perm (Fin 6)), ∀ (b : ℕ) (J : Subgroup (Perm (Fin b))),
      Nat.card (OrbitQuotientMap J U) ≤
        Nat.card (U ≃* U)*2^(b/2)+Nat.card (OrbitQuotientMap J V) := by
  let E := quartetTranslationKernel U hB hsize
  let τ := quartetTranslationCoordinates U hB hsize
  let P := Multiplicative (ZMod 2)
  let η : E →* P :=
    (Pi.evalMonoidHom (fun _ : Fin 2 => P) 0).comp
      ((Pi.evalMonoidHom (fun _ : (blockSystem U B) => Multiplicative QuartetBinaryPlane) (blockSystem.baseBlock U B)).comp τ)
  have hη : ∃ x : E, η x ≠ 1 := by
    let v : Multiplicative ((blockSystem U B) → QuartetBinaryPlane) := Multiplicative.ofAdd (fun _ _ => 1)
    obtain ⟨z,hz⟩ := hfull v
    refine ⟨z,?_⟩
    change (τ z).toAdd (blockSystem.baseBlock U B) 0 ≠ 0
    rw [hz]
    change (1:ZMod 2) ≠ 0
    decide
  have hne : E ≠ ⊥ := by
    obtain ⟨z,hz⟩ := hη
    intro h
    have he : z.val = 1 := Subgroup.mem_bot.mp (h ▸ z.property)
    exact hz (by rw [show z = 1 from Subtype.ext he,map_one])
  let : Group.IsSolvable U := two_quartet_action_solvable U hB hsize hblocks
  obtain ⟨f,hf⟩ := two_quartet_pairing_has_faithful_six_label_action U hB hsize hblocks
  refine ⟨f.range,fun b J => ?_⟩
  let q := QuotientGroup.mk' E
  have hker (N : Subgroup U) (hN : N.Normal) (hn : N ≠ ⊥) : q.ker ≤ N := by
    let := hN
    rw [QuotientGroup.ker_mk' E]
    exact minimal_self_centralizing_le_nontrivial_normal E hmin hself N hN hn
  have ht := card_orbitQuotientMap_le_of_ker_le J q
    (QuotientGroup.mk'_surjective E) hker
  rw [orbit_quotient_maps_congr J (MonoidHom.ofInjective hf),add_comm] at ht
  exact ht.trans (Nat.add_le_add_right
    (solvable_minimal_self_centralizing_epimorphisms_le_prime_characters
      E hne hmin hself Nat.prime_two J η hη) _)

end Erdos1162
end M1066

section M1069
open Equiv MulAction
open scoped Pointwise

namespace Erdos1162

open WreathProduct

private theorem quartet_binary_primal_orbit_of_card_three {G : Type} [Group G] [Finite G]
    (ρ : Representation (ZMod 2) G QuartetBinaryPlane) (hG : Nat.card G = 3)
    (hρ : Function.Injective ρ) :
    ∀ v z : QuartetBinaryPlane, v ≠ 0 → z ≠ 0 → ∃ g : G, ρ g v = z := by
  classical
  let X := {v : QuartetBinaryPlane // v ≠ 0}
  let : MulAction G X := {
    smul := fun g v => ⟨ρ g v.val, by
      intro h
      apply v.property
      have hh := congrArg (ρ g⁻¹) h
      rw [map_zero] at hh
      change (ρ g⁻¹ * ρ g) v.val = 0 at hh
      rw [← map_mul, inv_mul_cancel, map_one] at hh
      exact hh⟩
    one_smul := fun v => Subtype.ext (by
      change ρ 1 v.val = v.val
      rw [map_one]
      rfl)
    mul_smul := fun g h v => Subtype.ext (by
      change ρ (g*h) v.val = ρ g (ρ h v.val)
      rw [map_mul]
      rfl) }
  have hX : Nat.card X = 3 := by
    change Nat.card {v : QuartetBinaryPlane // ¬ v = 0} = 3
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype_compl,
      ← Nat.card_eq_fintype_card, Nat.card_fun, Nat.card_zmod, Nat.card_fin,
      Fintype.card_subtype_eq]
    decide
  let : Nontrivial G := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨g,hg⟩ := exists_ne (1 : G)
  obtain ⟨x,hx⟩ : ∃ x : X, g • x ≠ x := by
    by_contra h
    apply hg
    apply hρ
    apply LinearMap.ext
    intro v
    by_cases hv : v = 0
    · rw [hv, map_zero, map_zero]
    · have hh : g • (⟨v,hv⟩ : X) = ⟨v,hv⟩ := not_ne_iff.mp fun hz => h ⟨⟨v,hv⟩,hz⟩
      rw [map_one]
      exact congrArg Subtype.val hh
  let O := orbit G x
  let x₀ : O := ⟨x,mem_orbit_self x⟩
  let x₁ : O := ⟨g • x,⟨g,rfl⟩⟩
  let : Nontrivial O := ⟨⟨x₁,x₀,fun h => hx (congrArg Subtype.val h)⟩⟩
  have hdvd : Nat.card O ∣ 3 := by
    have h := Nat.card_congr (orbitProdStabilizerEquivGroup G x)
    rw [Nat.card_prod, hG] at h
    exact ⟨_,h.symm⟩
  have hcard : Nat.card O = 3 := ((Nat.dvd_prime Nat.prime_three).mp hdvd).resolve_left
    (Nat.ne_of_gt Finite.one_lt_card)
  let : Fintype O := Fintype.ofFinite _
  let : Fintype X := Fintype.ofFinite _
  have hs : Function.Surjective (Subtype.val : O → X) :=
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨Subtype.val_injective,by
      rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hcard, hX]⟩).2
  have horbit (y : X) : ∃ a : G, a • x = y := by
    obtain ⟨z,hz⟩ := hs y
    exact mem_orbit_iff.mp (hz ▸ z.property)
  intro v z hv hz
  obtain ⟨a,ha⟩ := horbit ⟨v,hv⟩
  obtain ⟨b,hb⟩ := horbit ⟨z,hz⟩
  refine ⟨b*a⁻¹,?_⟩
  have h : (b*a⁻¹) • (⟨v,hv⟩ : X) = ⟨z,hz⟩ := by
    rw [← ha, mul_smul, inv_smul_smul, hb]
  exact congrArg Subtype.val h

private theorem third_of_two_points (i j k : Fin 2) :
    i ≠ j → k ≠ i → k = j := by
  revert i j k
  decide

variable {w : ℕ} (U : Subgroup (Perm (Fin w))) [IsPretransitive U (Fin w)]
  {x : Fin w} {B : Set (Fin w)} (hB : IsMinimalBlock U x B) (hsize : Nat.card B = 4)

def TwoQuartetIndependentCubic : Prop :=
  let ρ := quartetPairingWreath U hB hsize
  let f := (quartetPairing (inducedGroup (stabilizer U B) B) hsize).range.subtype
  ∃ i j : blockSystem U B, (quartetCubicCoordinate ρ f i).ker ≠ (quartetCubicCoordinate ρ f j).ker

theorem two_quartet_localized_cubic_mover (hblocks : Nat.card (blockSystem U B) = 2)
    (hind : TwoQuartetIndependentCubic U hB hsize) (i : blockSystem U B)
    (v z : QuartetBinaryPlane) (hv : v ≠ 0) (hz : z ≠ 0) :
    ∃ a : U,
      (∀ k : quartetTranslationKernel U hB hsize,
        (quartetTranslationCoordinates U hB hsize k).toAdd i = v →
        (quartetTranslationCoordinates U hB hsize (MulAut.conjNormal a k)).toAdd i = z) ∧
      ∀ j : blockSystem U B, j ≠ i → ∀ k : quartetTranslationKernel U hB hsize,
        (quartetTranslationCoordinates U hB hsize (MulAut.conjNormal a k)).toAdd j =
          (quartetTranslationCoordinates U hB hsize k).toAdd j := by
  classical

  let ρ₀ : U →* WreathProduct (inducedGroup (stabilizer U B) B) (inducedGroup U (blockSystem U B))
      (blockSystem U B) :=
    hB.canonicalLabelling.imprimitiveEmbedding (Classical.arbitrary _)
  let φ := (quartetPairing (inducedGroup (stabilizer U B) B) hsize).rangeRestrict
  let f := (quartetPairing (inducedGroup (stabilizer U B) B) hsize).range.subtype
  let ρ := quartetPairingWreath U hB hsize
  let N := quartetCubicCore ρ f
  let c (j : blockSystem U B) := quartetCubicCoordinate ρ f j
  let e : blockSystem U B ≃ Fin 2 := Finite.equivFinOfCardEq hblocks
  obtain ⟨i₀,i₁,hker⟩ := hind
  have hne : i₀ ≠ i₁ := fun h => hker (by rw [h])
  have hthird (a b d : blockSystem U B) (hab : a ≠ b) (hda : d ≠ a) : d = b :=
    e.injective (third_of_two_points _ _ _ (e.injective.ne hab) (e.injective.ne hda))
  obtain ⟨j,hji,hkern⟩ : ∃ j : blockSystem U B, j ≠ i ∧ (c j).ker ≠ (c i).ker := by
    by_cases hi : i = i₀
    · subst i
      exact ⟨i₁,hne.symm,hker.symm⟩
    · have hi' := hthird i₀ i₁ i hne hi
      subst i
      exact ⟨i₀,hne,hker⟩
  have hN : N ≠ ⊥ := by
    intro h
    apply hkern
    ext n
    have hn : n = 1 := Subtype.ext (Subgroup.mem_bot.mp (h ▸ n.property))
    rw [hn]
    exact iff_of_true (one_mem _) (one_mem _)
  have hcard (d : blockSystem U B) : Nat.card (c d).range = 3 :=
    quartet_cubic_coordinate_card ρ f (quartetPairingWreath_injective U hB hsize)
      Subtype.val_injective (quartetPairingWreath_top_transitive U hB hsize) hN d
  let σ := quartetPairingRepresentation.comp (f.comp (c i).range.subtype)
  have hσ : Function.Injective σ :=
    quartetPairingRepresentation_injective.comp (Subtype.val_injective.comp Subtype.val_injective)
  obtain ⟨u,hu⟩ := quartet_binary_primal_orbit_of_card_three σ (hcard i) hσ v z hv hz
  obtain ⟨g,hg⟩ := u.property
  obtain ⟨n,hn⟩ := distinct_kernels_cover_cubic_coordinate (c j) (c i)
    (hcard j) (hcard i) hkern g
  obtain ⟨a,ha⟩ := QuotientGroup.mk'_surjective (quartetTranslationKernel U hB hsize) n.val.val
  have hw : WreathProduct.map φ (ρ₀ a) = ρ n.val.val := by
    change ρ (QuotientGroup.mk' _ a) = ρ n.val.val
    rw [ha]
  have ht : (ρ₀ a).right = 1 :=
    (congrArg SemidirectProduct.right hw).trans (quartet_cubic_core_top ρ f n.val)
  have hl (d : blockSystem U B) : φ ((ρ₀ a).left d) = c d n.val :=
    congrArg (fun W => W.left d) hw
  have hfix : c j n.val = 1 := n.property
  have hrotate : quartetPairingRepresentation (f (c i n.val)) v = z := by
    rw [hn,hg]
    exact hu
  have hconj (k : quartetTranslationKernel U hB hsize) (d : blockSystem U B) :
      (quartetTranslationCoordinates U hB hsize (MulAut.conjNormal a k)).toAdd d =
        quartetPairingRepresentation (f (c d n.val))
          ((quartetTranslationCoordinates U hB hsize k).toAdd d) := by
    have h := quartet_original_kernel_coordinate_conj U hB hsize a d k
    change (quartetTranslationCoordinates U hB hsize (MulAut.conjNormal a k)).toAdd d =
      quartetPairingRepresentation (f (φ ((ρ₀ a).left d)))
      ((quartetTranslationCoordinates U hB hsize k).toAdd ((ρ₀ a).right⁻¹ • d)) at h
    simpa only [ht, inv_one, one_smul, hl] using h
  refine ⟨a,fun k hk => ?_,fun d hd k => ?_⟩
  · exact (hconj k i).trans
      ((congrArg (fun y => quartetPairingRepresentation (f (c i n.val)) y) hk).trans hrotate)
  · have hdj := hthird i j d hji.symm hd
    rw [hdj,hconj,hfix,map_one,map_one]
    rfl

end Erdos1162
end M1069

section M1074
open Equiv MulAction
open scoped IsMulCommutative

namespace Erdos1162

theorem primitive_odd_affine_inverse_pair_cover {w : ℕ} (hw : Odd w)
    (U : Subgroup (Perm (Fin w))) (hU : IsPreprimitive U (Fin w)) (x : Fin w)
    (N : Subgroup U) [N.Normal] [IsMulCommutative N] (hne : N ≠ ⊥) :
    ∃ (P : Subgroup (Perm (Fin ((w-1)/2)))) (π : (U ⧸ N) →* P),
      Function.Surjective π ∧ Nat.card π.ker ≤ 2 := by
  let f := MulAut.conjNormal (H := N)
  have hker : f.ker = N := by
    apply Eq.trans _ (primitive_commutative_normal_centralizer_eq hU x N hne)
    ext g
    constructor
    · intro hg
      apply Subgroup.mem_centralizer_iff.mpr
      intro y hy
      have he := congrArg Subtype.val (DFunLike.congr_fun (MonoidHom.mem_ker.mp hg) (⟨y,hy⟩ : N))
      change g*y*g⁻¹ = y at he
      have hh := congrArg (fun z : U => z*g) he
      simpa [mul_assoc] using hh.symm
    · intro hg
      apply MonoidHom.mem_ker.mpr
      apply MulEquiv.ext
      intro y
      apply Subtype.ext
      change g*y.val*g⁻¹ = y.val
      rw [←Subgroup.mem_centralizer_iff.mp hg y.val y.property]
      simp [mul_assoc]
  let lift := QuotientGroup.lift N f hker.ge
  have hlift := (QuotientGroup.injective_lift_iff N f hker.ge).mpr hker.symm
  have hNCard := (Nat.card_congr (primitive_commutative_normal_eval_equiv hU x N hne)).trans (Nat.card_fin w)
  have h := InversePairComparison.exists_comparison lift hlift (hNCard.symm ▸ hw)
  rw [hNCard] at h
  obtain ⟨g,hg⟩ := h
  exact ⟨g.range,g.rangeRestrict,g.rangeRestrict_surjective,(MonoidHom.ker_rangeRestrict g).symm ▸ hg⟩

theorem primitive_affine_epimorphisms_le_two_pow {w b : ℕ}
    (U : Subgroup (Perm (Fin w))) (hU : IsPreprimitive U (Fin w)) (x : Fin w)
    (N : Subgroup U) [N.Normal] [IsMulCommutative N] (hne : N ≠ ⊥)
    (hmin : ∀ K : Subgroup U, K.Normal → K ≤ N → K = ⊥ ∨ K = N)
    (J : Subgroup (Perm (Fin b))) :
    Nat.card {f : J →* U // Function.Surjective f} ≤ Nat.card (U ≃* U)*2^b := by
  obtain ⟨p,hp,_,hpow⟩ := exists_prime_forall_pow_eq_one_of_minimal N hne hmin
  replace hpow : ∀ a : N, a^p = 1 := fun a => Subtype.ext (by simpa using hpow a a.2)
  let : Fact p.Prime := ⟨hp⟩
  let : Module (ZMod p) (Additive N) := zmodModule hpow
  obtain ⟨z,hz⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp hne
  obtain ⟨χ,hχ⟩ := Module.Projective.exists_dual_ne_zero (ZMod p)
    (show Additive.ofMul z ≠ 0 from hz)
  have hproper (M : Subgroup U) (hM : M.Normal) (hMbot : M ≠ ⊥) : N ≤ M := by
    let : M.Normal := hM
    exact primitive_commutative_minimal_normal_le_nontrivial_normal hU x N hne hmin M hMbot
  have hCent := (primitive_commutative_normal_centralizer_eq hU x N hne).le
  have hc := affine_fixed_source_epimorphisms_le_prime_characters N hne hproper hCent hp J
    χ.toAddMonoidHom.toMultiplicative ⟨z,hχ⟩
  apply hc.trans
  apply Nat.mul_le_mul_left
  calc
    p^(b/p) ≤ (2^p)^(b/p) := Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
    _ = 2^(p*(b/p)) := (pow_mul _ _ _).symm
    _ ≤ 2^b := Nat.pow_le_pow_right (by decide) (by simpa only [Nat.mul_comm] using Nat.div_mul_le_self b p)

end Erdos1162
end M1074

section M67
open Equiv Filter
open scoped BigOperators Topology

namespace Erdos1162

theorem strict_width_quotient_comparison_recurrence_additive
    (w v d : ℕ) (U : Subgroup (Perm (Fin w))) (L₀ : Subgroup (Perm (Fin v)))
    (D η A γ : ℝ) (hD : 0 ≤ D) (hA : 0 ≤ A) (hγ : γ < ((w/2:ℕ):ℝ)/4) (hgap : η+(v:ℝ)/8 < ((w/2:ℕ):ℝ)/4)
    (hweight : ∀ᶠ b : ℕ in atTop, ∀ J : Subgroup (Perm (Fin b)),
      (Nat.card (OrbitQuotientMap J U):ℝ) ≤
        D*((b+1:ℕ):ℝ)^d*(2:ℝ)^(η*b)*Nat.card (OrbitQuotientMap J L₀) + A*(2:ℝ)^(γ*b))
    (hcoarse : ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop,
      ((fun n : ℕ => Nat.card (Subgroup (Perm (Fin n)))) n:ℝ) ≤ (2:ℝ)^((1/16+δ)*(n:ℝ)^2)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ b : ℕ in atTop,
      subgroupFamilyRatio (b+w) (fun H => ∃ u, InducesLocalAction H u U) ≤
        K*(2:ℝ)^(-(min ((((w/2:ℕ):ℝ)/4-η-(v:ℝ)/8)/6) ((((w/2:ℕ):ℝ)/4-γ)/2))*b)*(fun n : ℕ => (Nat.card (Subgroup (Perm (Fin n))) : ℝ) / subgroupCountBenchmark n) b := by
  classical
  let σ := (((w/2:ℕ):ℝ)/4-η-(v:ℝ)/8)/3
  let a := (v:ℝ)/8+σ
  let z := η+a+σ
  let M := max z γ
  let c := (((w/2:ℕ):ℝ)/4-M)/2
  let E := D*((2:ℝ)^d)
  have hσ : 0 < σ := by dsimp [σ]; linarith
  have ha : (v:ℝ)/8 < a := lt_add_of_pos_right _ hσ
  have hz : z < ((w/2:ℕ):ℝ)/4 := by dsimp [z,a,σ]; linarith
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have hM : M < ((w/2:ℕ):ℝ)/4 := max_lt hz hγ
  have hc : 0 < c := by dsimp only [c]; linarith
  obtain ⟨K,hK,hcold⟩ := strict_width_cold_budget w (E+A) M (add_nonneg hE hA) hM
  obtain ⟨ε,hε,hhot⟩ := exists_eventually_sum_card_orbitQuotientMap_le hcoarse v L₀ ha
  let e := min (ε/4) (1/64)
  have he : 0 < e := lt_min (by positivity) (by norm_num)
  have he₁ : e ≤ ε/4 := min_le_left _ _
  have he₂ : e ≤ 1/64 := min_le_right _ _
  have hshift : Tendsto (fun b : ℕ => b+w) atTop atTop :=
    tendsto_atTop_atTop.mpr (fun n => ⟨n,fun b hb => hb.trans (Nat.le_add_right _ _)⟩)
  have hlo : ∀ᶠ b : ℕ in atTop, (1/2:ℝ) ≤ (fun n : ℕ => (Nat.card (Subgroup (Perm (Fin n))) : ℝ) / subgroupCountBenchmark n) b := by
    filter_upwards [subgroup_count_lower (1/2) (by norm_num)] with b hb
    apply (le_div_iff₀ (subgroupCountBenchmark_pos b)).mpr
    rw [← card_configuration_eq_benchmark]
    simpa only [show (1-1/2:ℝ)=1/2 by norm_num] using hb
  have hrate : min ((((w/2:ℕ):ℝ)/4-η-(v:ℝ)/8)/6) ((((w/2:ℕ):ℝ)/4-γ)/2) = c := by
    dsimp only [c,M,z,a,σ]
    by_cases h : z ≤ γ
    · rw [max_eq_right (by dsimp [z,a,σ] at h; exact h), min_eq_right (by dsimp [z,a,σ] at h; linarith)]
    · rw [max_eq_left (by dsimp [z,a,σ] at h; linarith), min_eq_left (by dsimp [z,a,σ] at h; linarith)]
      ring
  rw [hrate]
  refine ⟨K+2,by positivity,?_⟩
  filter_upwards [hweight,hcold,hhot,strict_width_quadratic_expense w d D η e hD he,
    eventually_shifted_pow_le_mul_two_rpow 1 d hσ,
    hshift.eventually (subgroupCountBenchmark_eventually_ge_quadratic he),
    hlo,eventually_ge_atTop ⌈c/e⌉₊] with b hweight hcold hhot hbudget hpoly hbench hlo hb
  rw [Nat.cast_sum,Finset.sum_filter] at hhot
  replace hpoly : ((b+1:ℕ):ℝ)^d*(2:ℝ)^(-σ*b) ≤ ((1+1:ℕ):ℝ)^d*(2:ℝ)^(-(σ/2)*b) := by
    have h := mul_le_mul_of_nonneg_right hpoly (by positivity : (0:ℝ) ≤ (2:ℝ)^(-σ*b))
    rwa [mul_assoc,← Real.rpow_add (by norm_num),show σ*b/2+-σ*b = -(σ/2)*b by ring] at h
  let W := D*((b+1:ℕ):ℝ)^d*(2:ℝ)^(η*b)
  let t := (2:ℝ)^(a*b)
  let Exterior := Subgroup (Perm (Fin b))
  let weight (J : Exterior) : ℝ := Nat.card (OrbitQuotientMap J L₀)
  let hot (J : Exterior) : ℝ := if t ≤ weight J then weight J else 0
  let S := ∑ J : Exterior, hot J
  let L := ((b+w).descFactorial w:ℝ)
  have hW : 0 ≤ W := by dsimp [W]; positivity
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hcount : (∑ J : Exterior, (Nat.card (OrbitQuotientMap J U):ℝ)) ≤
      (W*t+A*(2:ℝ)^(γ*b))*(fun n : ℕ => Nat.card (Subgroup (Perm (Fin n)))) b + W*S := by
    calc
      _ ≤ ∑ J : Exterior, (W*(t+hot J)+A*(2:ℝ)^(γ*b)) := by
        apply Finset.sum_le_sum
        intro J _
        apply (hweight J).trans
        apply add_le_add _ (le_refl _)
        apply mul_le_mul_of_nonneg_left _ hW
        change weight J ≤ t+hot J
        dsimp only [hot]
        split_ifs with h
        · exact le_add_of_nonneg_left ht
        · exact le_trans (le_of_not_ge h) (by rw [add_zero])
      _ = _ := by
        rw [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_const,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,nsmul_eq_mul,
          ← Nat.card_eq_fintype_card]
        change W*(((fun n : ℕ => Nat.card (Subgroup (Perm (Fin n)))) b:ℝ)*t+S) + ((fun n : ℕ => Nat.card (Subgroup (Perm (Fin n)))) b:ℝ)*(A*(2:ℝ)^(γ*b)) = _
        ring
  have hmark : (Nat.card {H : Subgroup (Perm (Fin (b+w))) // ∃ u, InducesLocalAction H u U}:ℝ) ≤
      L*((W*t+A*(2:ℝ)^(γ*b))*(fun n : ℕ => Nat.card (Subgroup (Perm (Fin n)))) b + W*S) := by
    apply (Nat.cast_le.mpr (card_subgroups_with_local_action_le_sum b w U)).trans
    push_cast
    have hlabels : @Finset.univ Exterior SetLike.instFintype = Finset.univ := by
      ext J
      simp
    change L*(∑ J ∈ @Finset.univ Exterior SetLike.instFintype,
      (Nat.card (OrbitQuotientMap J U):ℝ)) ≤ _
    rw [hlabels]
    exact mul_le_mul_of_nonneg_left hcount hL
  have hcost : W*t ≤ E*(2:ℝ)^(z*b) := by
    have hδpow : (2:ℝ)^(-(σ/2)*b) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
        (mul_nonpos_of_nonpos_of_nonneg (by linarith) (Nat.cast_nonneg b))
    have hpoly' : ((b+1:ℕ):ℝ)^d*(2:ℝ)^(-σ*b) ≤ (2:ℝ)^d := by
      apply hpoly.trans
      simpa only [Nat.reduceAdd,Nat.cast_ofNat] using
        mul_le_of_le_one_right (show (0:ℝ) ≤ ((1+1:ℕ):ℝ)^d by positivity) hδpow
    have hpow : (2:ℝ)^(η*b)*(2:ℝ)^(a*b) = (2:ℝ)^(-σ*b)*(2:ℝ)^(z*b) := by
      rw [← Real.rpow_add (by norm_num),← Real.rpow_add (by norm_num)]
      congr 1
      dsimp [z]
      ring
    calc
      _ = D*(((b+1:ℕ):ℝ)^d*((2:ℝ)^(η*b)*(2:ℝ)^(a*b))) := by dsimp [W,t]; ring
      _ = D*(((b+1:ℕ):ℝ)^d*(2:ℝ)^(-σ*b))*(2:ℝ)^(z*b) := by rw [hpow]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpoly' hD) (by positivity)
  have hlow : L*((W*t+A*(2:ℝ)^(γ*b))*(fun n : ℕ => Nat.card (Subgroup (Perm (Fin n)))) b)/subgroupCountBenchmark (b+w) ≤
      K*(2:ℝ)^(-c*b)*(fun n : ℕ => (Nat.card (Subgroup (Perm (Fin n))) : ℝ) / subgroupCountBenchmark n) b := by
    have hx (r : ℝ) (hr : r ≤ M) : (2:ℝ)^(r*b) ≤ (2:ℝ)^(M*b) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (mul_le_mul_of_nonneg_right hr (Nat.cast_nonneg b))
    have htotal : W*t+A*(2:ℝ)^(γ*b) ≤ (E+A)*(2:ℝ)^(M*b) := by
      rw [add_mul]
      exact add_le_add (hcost.trans (mul_le_mul_of_nonneg_left (hx z (le_max_left ..)) hE))
        (mul_le_mul_of_nonneg_left (hx γ (le_max_right ..)) hA)
    have hm : L*((W*t+A*(2:ℝ)^(γ*b))*(fun n : ℕ => Nat.card (Subgroup (Perm (Fin n)))) b) ≤ L*((E+A)*(2:ℝ)^(M*b)*(fun n : ℕ => Nat.card (Subgroup (Perm (Fin n)))) b) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right htotal (by positivity)) hL
    exact (div_le_div_of_nonneg_right hm (subgroupCountBenchmark_pos _).le).trans
      (by simpa only [L,mul_assoc] using hcold)
  have hhigh : L*(W*S)/subgroupCountBenchmark (b+w) ≤ (2:ℝ)^(-e*(b:ℝ)^2) := by
    have hh : S ≤ (2:ℝ)^((1/16-ε)*(b:ℝ)^2) := hhot
    have hexpense : L*W ≤ (2:ℝ)^(e*(b:ℝ)^2) := by simpa only [L,W,mul_assoc] using hbudget
    have heDegree : (b:ℝ)^2 ≤ ((b+w:ℕ):ℝ)^2 :=
      pow_le_pow_left₀ (by positivity) (by exact_mod_cast Nat.le_add_right b w) 2
    have heScale : (1/16-e)*(b:ℝ)^2 ≤ (1/16-e)*((b+w:ℕ):ℝ)^2 :=
      mul_le_mul_of_nonneg_left heDegree (by linarith only [he₂])
    have hεScale : (4*e)*(b:ℝ)^2 ≤ ε*(b:ℝ)^2 :=
      mul_le_mul_of_nonneg_right (by linarith only [he₁]) (by positivity)
    apply (div_le_iff₀ (subgroupCountBenchmark_pos _)).mpr
    calc
      _ ≤ (2:ℝ)^(e*(b:ℝ)^2)*(2:ℝ)^((1/16-ε)*(b:ℝ)^2) := by
        rw [← mul_assoc]
        exact mul_le_mul hexpense hh (by dsimp [S]; positivity) (by positivity)
      _ ≤ (2:ℝ)^(-e*(b:ℝ)^2)*(2:ℝ)^((1/16-e)*((b+w:ℕ):ℝ)^2) := by
        rw [← Real.rpow_add (by norm_num),← Real.rpow_add (by norm_num)]
        apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
        nlinarith only [heScale,hεScale,mul_nonneg he.le (sq_nonneg (b:ℝ))]
      _ ≤ _ := mul_le_mul_of_nonneg_left hbench (by positivity)
  have hh' : (2:ℝ)^(-e*(b:ℝ)^2) ≤ 2*(2:ℝ)^(-c*b)*(fun n : ℕ => (Nat.card (Subgroup (Perm (Fin n))) : ℝ) / subgroupCountBenchmark n) b := by
    have hcmp : c/e ≤ (b:ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hb)
    have hlin : c ≤ (b:ℝ)*e := (div_le_iff₀ he).mp hcmp
    have hpow : (2:ℝ)^(-e*(b:ℝ)^2) ≤ (2:ℝ)^(-c*b) := by
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      nlinarith only [mul_le_mul_of_nonneg_right hlin (Nat.cast_nonneg (α := ℝ) b)]
    have h := mul_le_mul_of_nonneg_left hlo (by positivity : 0 ≤ 2*(2:ℝ)^(-c*b))
    exact hpow.trans (by nlinarith only [h])
  have hsum : L*((W*t+A*(2:ℝ)^(γ*b))*(fun n : ℕ => Nat.card (Subgroup (Perm (Fin n)))) b + W*S)/subgroupCountBenchmark (b+w) ≤
      (K+2)*(2:ℝ)^(-c*b)*(fun n : ℕ => (Nat.card (Subgroup (Perm (Fin n))) : ℝ) / subgroupCountBenchmark n) b := by
    rw [mul_add,add_div]
    calc
      _ ≤ K*(2:ℝ)^(-c*b)*(fun n : ℕ => (Nat.card (Subgroup (Perm (Fin n))) : ℝ) / subgroupCountBenchmark n) b + 2*(2:ℝ)^(-c*b)*(fun n : ℕ => (Nat.card (Subgroup (Perm (Fin n))) : ℝ) / subgroupCountBenchmark n) b := add_le_add hlow (hhigh.trans hh')
      _ = _ := by ring
  rw [subgroupFamilyRatio]
  exact (div_le_div_of_nonneg_right hmark (subgroupCountBenchmark_pos _).le).trans hsum

theorem strict_width_quotient_comparison_recurrence
    (w v d : ℕ) (U : Subgroup (Perm (Fin w))) (L₀ : Subgroup (Perm (Fin v)))
    (D η : ℝ) (hD : 0 ≤ D) (hgap : η+(v:ℝ)/8 < ((w/2:ℕ):ℝ)/4)
    (hweight : ∀ᶠ b : ℕ in atTop, ∀ J : Subgroup (Perm (Fin b)),
      (Nat.card (OrbitQuotientMap J U):ℝ) ≤
        D*((b+1:ℕ):ℝ)^d*(2:ℝ)^(η*b)*Nat.card (OrbitQuotientMap J L₀))
    (hcoarse : ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop,
      ((fun n : ℕ => Nat.card (Subgroup (Perm (Fin n)))) n:ℝ) ≤ (2:ℝ)^((1/16+δ)*(n:ℝ)^2)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ b : ℕ in atTop,
      subgroupFamilyRatio (b+w) (fun H => ∃ u, InducesLocalAction H u U) ≤
        K*(2:ℝ)^(-((((w/2:ℕ):ℝ)/4-η-(v:ℝ)/8)/6)*b)*(fun n : ℕ => (Nat.card (Subgroup (Perm (Fin n))) : ℝ) / subgroupCountBenchmark n) b := by
  have hγ : η+(v:ℝ)/8 < ((w/2:ℕ):ℝ)/4 := hgap
  have h := strict_width_quotient_comparison_recurrence_additive w v d U L₀ D η 0
    (η+(v:ℝ)/8) hD le_rfl hγ hgap (by simpa only [zero_mul,add_zero] using hweight) hcoarse
  have hmin : ((((w/2:ℕ):ℝ)/4-η-(v:ℝ)/8)/6) ≤ (((w/2:ℕ):ℝ)/4-(η+(v:ℝ)/8))/2 := by linarith
  simpa only [min_eq_left hmin] using h

end Erdos1162
end M67

section M101
open Equiv Filter
open scoped BigOperators

namespace Erdos1162

private theorem eventually_placement_log_le :
    ∀ᶠ n : ℕ in atTop, Real.logb 2 (2*((n:ℝ)+1)) ≤ (n:ℝ)/1024 := by
  have hshift : Tendsto (fun n : ℕ => 2*((n:ℝ)+1)) atTop atTop := by
    refine tendsto_atTop.2 fun z => ?_
    exact (tendsto_atTop.1 tendsto_natCast_atTop_atTop z).mono fun n hn => by
      linarith [Nat.cast_nonneg (α := ℝ) n]
  have hlog := hshift.eventually ((Real.isLittleO_logb_id_atTop (b := 2)).def
    (show (0:ℝ) < 1/4096 by norm_num))
  filter_upwards [hlog,eventually_ge_atTop 1] with n hn hpos
  have hp : (1:ℝ) ≤ n := by exact_mod_cast hpos
  have hc : Real.logb 2 (2*((n:ℝ)+1)) ≤ (1/4096:ℝ)*(2*((n:ℝ)+1)) := by
    simpa only [Function.comp_apply,id_eq,Real.norm_eq_abs,
      abs_of_pos (show 0 < 2*((n:ℝ)+1) by positivity)]
      using (le_abs_self _).trans hn
  linarith

private theorem benchmark_eq_factorial_subspaces_weights (n : ℕ) :
    subgroupCountBenchmark n =
      (n.factorial : ℝ) * Nat.card (Submodule (ZMod 2) (Fin (n/2) → ZMod 2)) *
        ∑ p ∈ profileFiber (n/2) (decide (n %2=1)), profileWeight p := by
  have hp : (decide (n %2=1)).toNat = n %2 := by
    have h := degree_from_rank_parity n
    omega
  unfold subgroupCountBenchmark
  dsimp only
  conv_lhs => rw [← hp,coeff_profile_series]

private theorem quadratic_le_subspace_count (r : ℕ) :
    (2:ℝ)^((r:ℝ)^2/4-1/4) ≤ Nat.card (Submodule (ZMod 2) (Fin r → ZMod 2)) := by
  let k := r/2
  have hk : k ≤ r := Nat.div_le_self ..
  have he : (r:ℝ)^2/4-1/4 ≤ (((r-k)*k:ℕ):ℝ) := by
    have hr : r = 2*k ∨ r = 2*k+1 := by dsimp [k]; omega
    rw [Nat.cast_mul,Nat.cast_sub hk]
    rcases hr with h | h <;> push_cast [h] <;> ring_nf <;> norm_num
  calc
    _ ≤ (2:ℝ)^((((r-k)*k:ℕ):ℝ)) := Real.rpow_le_rpow_of_exponent_le (by norm_num) he
    _ ≤ (binaryRankCount r k : ℝ) := by
      rw [Real.rpow_natCast]
      exact_mod_cast pow_le_binaryRankCount r k hk
    _ ≤ _ := by exact_mod_cast (Finite.card_subtype_le _)

theorem benchmark_large_width_pointing :
    ∀ᶠ w : ℕ in atTop, ∀ b : ℕ,
      ((b+w).descFactorial w:ℝ)*subgroupCountBenchmark b / subgroupCountBenchmark (b+w) ≤
        (2:ℝ)^(-(w:ℝ)*(b+w)/64) := by
  obtain ⟨T,hT⟩ := eventually_atTop.mp eventually_placement_log_le
  filter_upwards [eventually_ge_atTop (max T 16)] with w hw
  intro b
  let n := b+w
  let r := b/2
  let R := n/2
  let G (s : ℕ) : ℝ := Nat.card (Submodule (ZMod 2) (Fin s → ZMod 2))
  let A (m s : ℕ) : ℝ := ∑ p ∈ profileFiber s (decide (m %2=1)), profileWeight p
  let t := 2*((n:ℝ)+1)
  have hrR : r ≤ R := by dsimp [r,R,n]; omega
  have hRw : R-r ≤ w := by dsimp [R,r,n]; omega
  have hrn : r ≤ n := hrR.trans (Nat.div_le_self ..)
  have hR : (n:ℝ) ≤ 3*(R:ℝ) := by
    exact_mod_cast (show n ≤ 3*R by dsimp [R,n]; omega)
  have hdiff : (w:ℝ) ≤ 3*((R:ℝ)-(r:ℝ)) := by
    rw [← Nat.cast_sub hrR]
    exact_mod_cast (show w ≤ 3*(R-r) by dsimp [R,r,n]; omega)
  have ht : 2 ≤ t := by dsimp [t]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hA : A b r ≤ (2*t^(w+1))*A n R := by
    have h := profileWeight_sum_le_shifted r (R-r) (decide (b %2=1)) (decide (n %2=1))
    rw [Nat.add_sub_of_le hrR] at h
    apply h.trans
    apply mul_le_mul_of_nonneg_right _ (profileWeight_sum_pos _ _).le
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    exact (pow_le_pow_left₀ (by positivity)
      (by dsimp [t]; linarith [show (R:ℝ) ≤ n by exact_mod_cast Nat.div_le_self n 2]) _).trans
      (pow_le_pow_right₀ (by linarith) (Nat.succ_le_succ hRw))
  have hG : G r ≤ 4*((n:ℝ)+1)*(2:ℝ)^((r:ℝ)^2/4) := by
    apply (card_binarySubspace_le_quadratic r).trans
    gcongr
  have hG' : (2:ℝ)^((R:ℝ)^2/4-1/4) ≤ G R := quadratic_le_subspace_count R
  have hdesc : (n.descFactorial w:ℝ)*(b.factorial:ℝ) = n.factorial := by
    have h := Nat.factorial_mul_descFactorial (n := n) (k := w) (by dsimp [n]; omega)
    rw [show n-w = b by dsimp [n]; omega,mul_comm] at h
    exact_mod_cast h
  have hB : subgroupCountBenchmark b = (b.factorial:ℝ)*G r*A b r :=
    benchmark_eq_factorial_subspaces_weights b
  have hN : subgroupCountBenchmark n = (n.factorial:ℝ)*G R*A n R :=
    benchmark_eq_factorial_subspaces_weights n
  have hpoly : 4*((n:ℝ)+1)*(2*t^(w+1)) ≤ t^(w+4) := by
    calc
      _ = 4*t*t^(w+1) := by dsimp [t]; ring
      _ ≤ t^2*t*t^(w+1) := by
        gcongr
        nlinarith only [mul_self_le_mul_self (show 0 ≤ (2:ℝ) by norm_num) ht]
      _ = _ := by rw [← pow_succ,← pow_add]; congr 1; omega
  have hlog := hT n (by dsimp [n]; omega)
  change Real.logb 2 t ≤ (n:ℝ)/1024 at hlog
  have hpow : t^(w+4) ≤ (2:ℝ)^(((w:ℝ)+4)*n/1024) := by
    rw [← Real.rpow_natCast, ← Real.rpow_logb (by norm_num : 0 < (2:ℝ))
      (by norm_num : (2:ℝ) ≠ 1) (show 0 < t by linarith), ← Real.rpow_mul (by norm_num)]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    push_cast
    nlinarith only [mul_le_mul_of_nonneg_right hlog (show 0 ≤ (w:ℝ)+4 by positivity)]
  have hn : (16:ℝ) ≤ n := by exact_mod_cast (show 16 ≤ n by dsimp [n]; omega)
  have hw' : (16:ℝ) ≤ w := by exact_mod_cast (show 16 ≤ w by omega)
  have hquad : (r:ℝ)^2/4+((w:ℝ)+4)*n/1024 ≤
      -(w:ℝ)*n/64+((R:ℝ)^2/4-1/4) := by
    have hsum : (n:ℝ) ≤ 3*((R:ℝ)+(r:ℝ)) := by linarith [Nat.cast_nonneg (α := ℝ) r]
    have hmul := mul_le_mul hdiff hsum (Nat.cast_nonneg (α := ℝ) n)
      (show 0 ≤ 3*((R:ℝ)-(r:ℝ)) by linarith [show (r:ℝ) ≤ R by exact_mod_cast hrR])
    have hlin := mul_le_mul_of_nonneg_right (show (w:ℝ)+4 ≤ 2*w by linarith)
      (Nat.cast_nonneg (α := ℝ) n)
    have hconst := mul_le_mul hw' hn (show (0:ℝ) ≤ 16 by norm_num)
      (Nat.cast_nonneg (α := ℝ) w)
    nlinarith only [hmul,hlin,hconst]
  apply (div_le_iff₀ (subgroupCountBenchmark_pos n)).mpr
  rw [← Nat.cast_add]
  change (n.descFactorial w:ℝ)*subgroupCountBenchmark b ≤
    (2:ℝ)^(-(w:ℝ)*n/64)*subgroupCountBenchmark n
  rw [hB,hN,← mul_assoc _ _ (A b r),← mul_assoc _ (b.factorial:ℝ) (G r),hdesc]
  calc
    _ ≤ (n.factorial:ℝ)*((4*((n:ℝ)+1)*(2:ℝ)^((r:ℝ)^2/4))*((2*t^(w+1))*A n R)) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul hG hA (profileWeight_sum_pos _ _).le (by positivity))
        (Nat.cast_nonneg _)
    _ = (n.factorial:ℝ)*A n R*((4*((n:ℝ)+1)*(2*t^(w+1)))*(2:ℝ)^((r:ℝ)^2/4)) := by ring
    _ ≤ (n.factorial:ℝ)*A n R*((2:ℝ)^(((w:ℝ)+4)*n/1024)*(2:ℝ)^((r:ℝ)^2/4)) := by
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hpoly.trans hpow) (by positivity))
        (mul_nonneg (Nat.cast_nonneg _) (profileWeight_sum_pos _ _).le)
    _ ≤ (n.factorial:ℝ)*A n R*((2:ℝ)^(-(w:ℝ)*n/64)*(2:ℝ)^((R:ℝ)^2/4-1/4)) := by
      rw [← Real.rpow_add (by norm_num),← Real.rpow_add (by norm_num)]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [hquad]))
        (mul_nonneg (Nat.cast_nonneg _) (profileWeight_sum_pos _ _).le)
    _ ≤ (n.factorial:ℝ)*A n R*((2:ℝ)^(-(w:ℝ)*n/64)*G R) := by
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hG' (by positivity))
        (mul_nonneg (Nat.cast_nonneg _) (profileWeight_sum_pos _ _).le)
    _ = _ := by ring

theorem large_width_marked_count_ratio :
    ∀ᶠ w : ℕ in atTop, ∀ (b v D : ℕ) (S : Type) [Finite S], 2*v ≤ w →
      (D:ℝ) ≤ (2:ℝ)^((w:ℝ)*(b+w)/512) →
      Nat.card S ≤ (b+w).descFactorial w*D*Nat.card (Subgroup (Perm (Fin (b+v)))) →
      (Nat.card S:ℝ)/subgroupCountBenchmark (b+w) ≤
        (2:ℝ)^(-(w:ℝ)*(b+w)/256)*subgroupFamilyRatio (b+v) (fun _ => True) := by
  obtain ⟨W,hW⟩ := eventually_atTop.mp benchmark_large_width_pointing
  obtain ⟨T,hT⟩ := eventually_atTop.mp eventually_placement_log_le
  filter_upwards [eventually_ge_atTop (max (2*W) T)] with w hw
  intro b v D S _ hv hcost hraw
  let n := b+w
  let m := b+v
  let r := w-v
  have hr : 2*r ≥ w := by dsimp [r]; omega
  have he : m+r = n := by dsimp [m,r,n]; omega
  have hdesc : n.descFactorial w = m.descFactorial v*n.descFactorial r := by
    have h := Nat.descFactorial_mul_descFactorial (n := n) (show r ≤ w from Nat.sub_le ..)
    rw [show n-r = m by omega, show w-r = v by dsimp [r]; omega] at h
    exact h.symm
  have hp := hW r (by omega) m
  rw [he,show (m:ℝ)+(r:ℝ) = n by exact_mod_cast he] at hp
  let t := 2*((n:ℝ)+1)
  have hlog := hT n (by dsimp [n]; omega)
  change Real.logb 2 t ≤ (n:ℝ)/1024 at hlog
  have ht : 2 ≤ t := by dsimp [t]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hlabels : (m.descFactorial v:ℝ) ≤ (2:ℝ)^((w:ℝ)*n/1024) := by
    calc
      _ ≤ (m:ℝ)^v := by exact_mod_cast Nat.descFactorial_le_pow m v
      _ ≤ t^v := pow_le_pow_left₀ (Nat.cast_nonneg _) (by
        dsimp [t]
        linarith [show (m:ℝ) ≤ n by exact_mod_cast (show m ≤ n by omega)]) _
      _ ≤ _ := by
        rw [← Real.rpow_natCast, ← Real.rpow_logb (by norm_num : 0 < (2:ℝ))
          (by norm_num : (2:ℝ) ≠ 1) (show 0 < t by linarith), ← Real.rpow_mul (by norm_num)]
        apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
        have h₁ := mul_le_mul_of_nonneg_right hlog (Nat.cast_nonneg (α := ℝ) v)
        have h₂ := mul_le_mul_of_nonneg_left (show (v:ℝ) ≤ w by exact_mod_cast (show v ≤ w by omega))
          (show 0 ≤ (n:ℝ)/1024 by positivity)
        linarith only [h₁,h₂]
  have hbudget : (n.descFactorial w:ℝ)*D*subgroupCountBenchmark m/subgroupCountBenchmark n ≤
      (2:ℝ)^(-(w:ℝ)*n/256) := by
    calc
      _ = ((n.descFactorial r:ℝ)*subgroupCountBenchmark m/subgroupCountBenchmark n) *
          (m.descFactorial v:ℝ)*D := by rw [hdesc,Nat.cast_mul]; ring
      _ ≤ (2:ℝ)^(-(r:ℝ)*n/64)*(2:ℝ)^((w:ℝ)*n/1024)*(2:ℝ)^((w:ℝ)*n/512) := by
        apply mul_le_mul _ (show (D:ℝ) ≤ (2:ℝ)^((w:ℝ)*n/512) by simpa [n] using hcost)
          (Nat.cast_nonneg _) (by positivity)
        exact mul_le_mul hp hlabels (Nat.cast_nonneg _) (by positivity)
      _ ≤ _ := by
        rw [← Real.rpow_add (by norm_num),← Real.rpow_add (by norm_num)]
        apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
        nlinarith only [mul_le_mul_of_nonneg_right (show (w:ℝ) ≤ 2*(r:ℝ) by exact_mod_cast hr)
          (Nat.cast_nonneg (α := ℝ) n),mul_nonneg (Nat.cast_nonneg (α := ℝ) w) (Nat.cast_nonneg n)]
  have htotal : subgroupFamilyRatio m (fun _ => True) =
      (Nat.card (Subgroup (Perm (Fin m))):ℝ)/subgroupCountBenchmark m := by
    let e : {H : Subgroup (Perm (Fin m)) // True} ≃ Subgroup (Perm (Fin m)) :=
      ⟨Subtype.val,fun H => ⟨H,trivial⟩,fun _ => rfl,fun _ => rfl⟩
    rw [subgroupFamilyRatio,Nat.card_congr e]
  calc
    _ ≤ (n.descFactorial w:ℝ)*D*Nat.card (Subgroup (Perm (Fin m)))/subgroupCountBenchmark n := by
      exact div_le_div_of_nonneg_right (by exact_mod_cast hraw) (subgroupCountBenchmark_pos _).le
    _ = ((n.descFactorial w:ℝ)*D*subgroupCountBenchmark m/subgroupCountBenchmark n) *
          subgroupFamilyRatio m (fun _ => True) := by
      rw [htotal]
      field_simp [(subgroupCountBenchmark_pos m).ne', (subgroupCountBenchmark_pos n).ne']
    _ ≤ _ := by simpa only [n,m,Nat.cast_add] using
      mul_le_mul_of_nonneg_right hbudget (familyRatio_nonneg ..)

end Erdos1162
end M101

section M114
open scoped IsMulCommutative

namespace Erdos1162

theorem conjRepresentation_separates_kernel_quotients {U Q : Type}
    [Group U] [Group Q] (π : U →* Q) [IsMulCommutative π.ker]
    (p : ℕ) [Fact p.Prime] (hpow : ∀ k : π.ker, k^p = 1) {t : ℕ}
    (hgen : letI := zmodModule hpow
      SubrepresentationsGeneratedByAtMost (conjRepresentation π.ker p).dual t) :
    OrbitFibre.SeparatesKernelQuotients π (Multiplicative (ZMod p)) t := by
  let := zmodModule hpow
  let e : π.ker ≃* Multiplicative (Additive π.ker) := MulEquiv.refl π.ker
  exact separates_of_dual_generators p π e (conjRepresentation π.ker p) id
    (fun g k => by rw [conjRepresentation_apply_eq_ofMul]; rfl) hgen

theorem conjRepresentation_quotient_maps_budget (P a m : ℕ) (hm : 0 < m) :
    ∃ M : ℕ, 0 < M ∧ ∀ {p : ℕ} [Fact p.Prime], p ≤ P →
      ∀ {s b t : ℕ} {U Q : Type} [Group U] [Finite U] [Group Q] [Finite Q]
      (π : U →* Q) [IsMulCommutative π.ker],
      Function.Surjective π →
      ∀ (hpow : ∀ k : π.ker, k^p = 1),
      (letI := zmodModule hpow;
        SubrepresentationsGeneratedByAtMost (conjRepresentation π.ker p).dual t) →
      Nat.card π.ker ≤ p^(a*s) → M*t ≤ s → M*Group.rank Q ≤ s →
      ∀ J : Subgroup (Equiv.Perm (Fin b)),
        Nat.card (OrbitQuotientMap J U) ≤ 2^(s*(s+b)/m) * Nat.card (OrbitQuotientMap J Q) := by
  obtain ⟨M,hM,hbudget⟩ := elementary_kernel_lift_budget P a m hm
  refine ⟨M,hM,?_⟩
  intro p _ hp s b t U Q _ _ _ _ π _ hπ hpow hgen hcard ht hr J
  let := zmodModule hpow
  let : Finite (Additive π.ker) := inferInstanceAs (Finite π.ker)
  let : Module.Finite (ZMod p) (Additive π.ker) := Module.Finite.of_finite
  let e : π.ker ≃* Multiplicative (Additive π.ker) := MulEquiv.refl π.ker
  have hsep := conjRepresentation_separates_kernel_quotients π p hpow hgen
  apply (elementary_kernel_quotient_maps_le (V := Additive π.ker) p π hπ e hsep J).trans
  apply Nat.mul_le_mul_right
  calc
    _ ≤ (p^(a*s))^(t+Group.rank Q)*p^((b+1)*t) :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hcard _)
    _ = p^(a*s*(t+Group.rank Q)+(b+1)*t) := by rw [← pow_mul, ← pow_add]
    _ ≤ P^(a*s*(t+Group.rank Q)+(b+1)*t) := Nat.pow_le_pow_left hp _
    _ ≤ _ := hbudget s b t (Group.rank Q) ht hr

end Erdos1162
end M114

section M134
open Equiv Filter
open scoped BigOperators

namespace Erdos1162

def FourQuartetCharacterComparison (U : Subgroup (Perm (Fin 16))) : Prop :=
  ∃ (v t₂ t₃ : ℕ) (V : Subgroup (Perm (Fin v))) (D : ℕ),
    ((v = 4 ∧ t₂ = 4 ∧ t₃ = 0) ∨ (v = 6 ∧ t₂ = 3 ∧ t₃ = 1) ∨
      (v = 8 ∧ t₂ = 2 ∧ t₃ = 1)) ∧
    ∀ (b M₂ M₃ : ℕ) (J : Subgroup (Perm (Fin b))),
      (∀ F : Subgroup (Perm (Fin b)), F ≤ J → F.relIndex J ≤ Nat.card U →
        Nat.card (F →* Multiplicative (ZMod 2)) ≤ M₂ ∧
          Nat.card (F →* Multiplicative (ZMod 3)) ≤ M₃) →
      Nat.card (OrbitQuotientMap J U) ≤ D*M₂^t₂*M₃^t₃*Nat.card (OrbitQuotientMap J V)

def FourQuartetColdExterior (d : ℕ) {b : ℕ} (J : Subgroup (Perm (Fin b))) : Prop :=
  ∀ F : Subgroup (Perm (Fin b)), F ≤ J → F.relIndex J ≤ d →
    (Nat.card (F →* Multiplicative (ZMod 2)):ℝ) ≤ (2:ℝ)^((51/200:ℝ)*b)

noncomputable def fourQuartetColdSlope (t₂ t₃ : ℕ) : ℝ :=
  (51/200:ℝ)*((t₂-t₃:ℕ):ℝ)+(8/15:ℝ)*t₃

private theorem four_quartet_cold_exterior_weight {v t₂ t₃ D : ℕ}
    (U : Subgroup (Perm (Fin 16))) (V : Subgroup (Perm (Fin v))) (ht : t₃ ≤ t₂)
    (hcomp : ∀ (b M₂ M₃ : ℕ) (J : Subgroup (Perm (Fin b))),
      (∀ F : Subgroup (Perm (Fin b)), F ≤ J → F.relIndex J ≤ Nat.card U →
        Nat.card (F →* Multiplicative (ZMod 2)) ≤ M₂ ∧
          Nat.card (F →* Multiplicative (ZMod 3)) ≤ M₃) →
      Nat.card (OrbitQuotientMap J U) ≤ D*M₂^t₂*M₃^t₃*Nat.card (OrbitQuotientMap J V)) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (b : ℕ) (J : Subgroup (Perm (Fin b))),
      FourQuartetColdExterior (Nat.card U) J →
      (Nat.card (OrbitQuotientMap J U):ℝ) ≤
        A*(2:ℝ)^(fourQuartetColdSlope t₂ t₃*b)*Nat.card (OrbitQuotientMap J V) := by
  let d := Nat.card U
  let C : ℕ := 2^d*3^d
  let k := t₂-t₃
  have hk : t₂ = k+t₃ := (Nat.sub_add_cancel ht).symm
  refine ⟨(D:ℝ)*(C:ℝ)^t₃,by positivity,fun b J hCold => ?_⟩
  obtain ⟨M₂,M₃,A₂,A₃,hchar,hM₂,hM₃,_,_,hjoint⟩ :=
    exists_bounded_index_joint_character_budget J d Nat.card_pos
  let q : ℝ := (2:ℝ)^((51/200:ℝ)*b)
  let L := min M₂ ⌊q⌋₊
  have hcap (F : Subgroup (Perm (Fin b))) (hF : F ≤ J) (hi : F.relIndex J ≤ d) :
      Nat.card (F →* Multiplicative (ZMod 2)) ≤ L ∧
        Nat.card (F →* Multiplicative (ZMod 3)) ≤ M₃ :=
    ⟨le_min (hchar F hF hi).1 (Nat.le_floor (hCold F hF hi)),(hchar F hF hi).2⟩
  have hL₀ : (L:ℝ) ≤ (⌊q⌋₊:ℝ) := by exact_mod_cast min_le_right M₂ ⌊q⌋₊
  have hL : (L:ℝ) ≤ q := hL₀.trans (Nat.floor_le (by positivity))
  have hpair₀ : L*M₃ ≤ C*(A₂*A₃) := by
    apply (Nat.mul_le_mul ((min_le_left _ _).trans hM₂) hM₃).trans_eq
    dsimp only [C]
    ring
  have hpair : (L:ℝ)*M₃ ≤ (C:ℝ)*(2:ℝ)^((8/15:ℝ)*b) := by
    have hh : (L:ℝ)*M₃ ≤ (C:ℝ)*((A₂*A₃:ℕ):ℝ) := by exact_mod_cast hpair₀
    exact hh.trans (mul_le_mul_of_nonneg_left
      (natCast_le_two_rpow_eight_fifteenths_mul_of_pow_three_le hjoint) (by positivity))
  have hcost : (L:ℝ)^t₂*(M₃:ℝ)^t₃ ≤ (C:ℝ)^t₃*(2:ℝ)^(fourQuartetColdSlope t₂ t₃*b) := by
    calc
      _ = (L:ℝ)^k*((L:ℝ)*(M₃:ℝ))^t₃ := by
        rw [hk,pow_add,mul_pow,mul_assoc]
      _ ≤ q^k*((C:ℝ)*(2:ℝ)^((8/15:ℝ)*b))^t₃ :=
        mul_le_mul (pow_le_pow_left₀ (by positivity) hL k)
          (pow_le_pow_left₀ (by positivity) hpair t₃) (by positivity) (by positivity)
      _ = _ := by
        dsimp only [q]
        rw [mul_pow,mul_left_comm,← Real.rpow_mul_natCast (by norm_num),
          ← Real.rpow_mul_natCast (by norm_num),← Real.rpow_add (by norm_num)]
        congr 2
        dsimp only [fourQuartetColdSlope,k]
        ring
  have hreal : (Nat.card (OrbitQuotientMap J U):ℝ) ≤
      (D:ℝ)*(L:ℝ)^t₂*(M₃:ℝ)^t₃*Nat.card (OrbitQuotientMap J V) := by
    exact_mod_cast hcomp b L M₃ J hcap
  rw [mul_assoc (D:ℝ) ((L:ℝ)^t₂) ((M₃:ℝ)^t₃)] at hreal
  apply hreal.trans
  simpa only [mul_assoc] using (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hcost (Nat.cast_nonneg D))
    (Nat.cast_nonneg (Nat.card (OrbitQuotientMap J V))))

private theorem four_quartet_extra_placement_le (v : ℕ) (hv : v ≤ 16) (η : ℝ) (hη : 0 ≤ η) :
    ∀ᶠ b : ℕ in atTop,
      ((b+16).descFactorial 16:ℝ)*(2:ℝ)^(η*b) ≤
        ((b+16).descFactorial (16-v):ℝ)*(17:ℝ)^v*(2:ℝ)^((η+1/16)*((b+v:ℕ):ℝ)) := by
  filter_upwards [eventually_shifted_pow_le_mul_two_rpow 16 v
    (c := 1/16) (by norm_num)] with b hpoly
  replace hpoly : ((b+16:ℕ):ℝ)^v*(2:ℝ)^(-(1/16:ℝ)*b) ≤
      ((16+1:ℕ):ℝ)^v*(2:ℝ)^(-((1/16:ℝ)/2)*b) := by
    have h := mul_le_mul_of_nonneg_right hpoly (by positivity : (0:ℝ) ≤ (2:ℝ)^(-(1/16:ℝ)*b))
    rwa [mul_assoc,← Real.rpow_add (by norm_num),
      show (1/16:ℝ)*b/2+-(1/16)*b = -((1/16)/2)*b by ring] at h
  have hdesc : ((b+v).descFactorial v:ℝ) ≤ ((b+16:ℕ):ℝ)^v := by
    exact_mod_cast (Nat.descFactorial_le_pow (b+v) v).trans
      (Nat.pow_le_pow_left (Nat.add_le_add_left hv b) v)
  have hscale : (2:ℝ)^(-((1/16:ℝ)/2)*b) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
      (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (Nat.cast_nonneg b))
  have hplacement : ((b+v).descFactorial v:ℝ)*(2:ℝ)^(-(1/16:ℝ)*b) ≤ (17:ℝ)^v := by
    apply (mul_le_mul_of_nonneg_right hdesc (by positivity)).trans
    rw [show (((16+1:ℕ):ℝ)) = 17 by norm_num] at hpoly
    apply hpoly.trans
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hscale (by positivity : 0 ≤ (17:ℝ)^v)
  have hfactor := Nat.descFactorial_mul_descFactorial (n := b+16) (Nat.sub_le 16 v)
  rw [show b+16-(16-v) = b+v by omega, show 16-(16-v) = v by omega] at hfactor
  have hshift : (2:ℝ)^((η+1/16)*b) ≤ (2:ℝ)^((η+1/16)*((b+v:ℕ):ℝ)) := by
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.le_add_right b v) (by positivity)
  have hsplit : (2:ℝ)^(η*b) = (2:ℝ)^(-(1/16:ℝ)*b)*(2:ℝ)^((η+1/16)*b) := by
    rw [← Real.rpow_add (by norm_num : (0:ℝ) < 2)]
    congr 1
    ring
  calc
    _ = ((b+16).descFactorial (16-v):ℝ)*
        (((b+v).descFactorial v:ℝ)*(2:ℝ)^(-(1/16:ℝ)*b))*(2:ℝ)^((η+1/16)*b) := by
      rw [← hfactor,Nat.cast_mul,hsplit]
      ac_rfl
    _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left hplacement (by positivity))
      hshift (by positivity) (by positivity)

theorem four_quartet_cold_marked_comparison (U : Subgroup (Perm (Fin 16)))
    (hU : FourQuartetCharacterComparison U) :
    ∃ v : ℕ, v < 16 ∧ ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ b : ℕ in atTop,
      subgroupFamilyRatio (b+16) (fun H => ∃ u, ∃ hu : InducesLocalAction H u U,
        FourQuartetColdExterior (Nat.card U) (inducedExterior u U ⟨H,hu⟩)) ≤
        K*(2:ℝ)^(-(1/64:ℝ)*b)*(fun n : ℕ => (Nat.card (Subgroup (Perm (Fin n))):ℝ) / subgroupCountBenchmark n) (b+v) := by
  classical
  obtain ⟨v,t₂,t₃,V,D,hcase,hcomp⟩ := hU
  let η := fourQuartetColdSlope t₂ t₃
  have hη : 0 ≤ η := by dsimp [η,fourQuartetColdSlope]; positivity
  have hv : v < 16 := by rcases hcase with ⟨rfl,_,_⟩ | ⟨rfl,_,_⟩ | ⟨rfl,_,_⟩ <;> decide
  have ht : t₃ ≤ t₂ := by rcases hcase with ⟨_,rfl,rfl⟩ | ⟨_,rfl,rfl⟩ | ⟨_,rfl,rfl⟩ <;> decide
  have hgap : η+1/16+1/8 ≤ ((((16-v)/2:ℕ):ℝ)/4) := by
    rcases hcase with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ <;>
      norm_num [η,fourQuartetColdSlope]
  obtain ⟨A,hA,hweight⟩ := four_quartet_cold_exterior_weight U V ht hcomp
  obtain ⟨K,hK,hbudget⟩ := strict_width_cold_budget (16-v) (A*(17:ℝ)^v) (η+1/16)
    (by positivity) (by linarith only [hgap])
  refine ⟨v,hv,K,hK,?_⟩
  filter_upwards [four_quartet_extra_placement_le v hv.le η hη,
    (tendsto_add_atTop_nat v).eventually hbudget] with b hplacement hbudget
  let Cold := {J : Subgroup (Perm (Fin b)) // FourQuartetColdExterior (Nat.card U) J}
  let : Fintype Cold := Fintype.ofFinite _
  let : Fintype (Subgroup (Perm (Fin b))) := SetLike.instFintype
  have htail : (∑ J : Cold, (Nat.card (OrbitQuotientMap J.val V):ℝ)) ≤
      Nat.card (Subgroup (Perm (Fin (b+v)))) := by
    let e : Cold ↪ Subgroup (Perm (Fin b)) := ⟨Subtype.val,Subtype.val_injective⟩
    have hall : (∑ J : Subgroup (Perm (Fin b)), (Nat.card (OrbitQuotientMap J V):ℝ)) ≤
        Nat.card (Subgroup (Perm (Fin (b+v)))) := by
      have h : (∑ J : Subgroup (Perm (Fin b)), Nat.card (OrbitQuotientMap J V)) ≤
          Nat.card (Subgroup (Perm (Fin (b+v)))) := by
        have hm := orbitQuotientMap_tail_le b v 0 0 V
        rw [show b+(0+1)*v = b+v by omega] at hm
        simpa only [pow_zero,zero_le,ite_true,one_mul] using hm
      exact_mod_cast h
    calc
      _ = ∑ J ∈ (Finset.univ : Finset Cold).map e, (Nat.card (OrbitQuotientMap J V):ℝ) := by
        rw [Finset.sum_map]
        rfl
      _ ≤ _ := (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun _ _ _ => by positivity)).trans hall
  have htotal : (∑ J : Cold, (Nat.card (OrbitQuotientMap J.val U):ℝ)) ≤
      A*(2:ℝ)^(η*b)*Nat.card (Subgroup (Perm (Fin (b+v)))) := by
    calc
      _ ≤ ∑ J : Cold, A*(2:ℝ)^(η*b)*Nat.card (OrbitQuotientMap J.val V) :=
        Finset.sum_le_sum (fun J _ => hweight b J.val J.property)
      _ = A*(2:ℝ)^(η*b)*∑ J : Cold, (Nat.card (OrbitQuotientMap J.val V):ℝ) := by rw [Finset.mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left htail (by positivity)
  have hmark : (Nat.card {H : Subgroup (Perm (Fin (b+16))) // ∃ u, ∃ hu : InducesLocalAction H u U,
        FourQuartetColdExterior (Nat.card U) (inducedExterior u U ⟨H,hu⟩)}:ℝ) ≤
      ((b+16).descFactorial 16:ℝ)*(A*(2:ℝ)^(η*b)*Nat.card (Subgroup (Perm (Fin (b+v))))) := by
    have hpointed : (Nat.card {H : Subgroup (Perm (Fin (b+16))) // ∃ u, ∃ hu : InducesLocalAction H u U,
          FourQuartetColdExterior (Nat.card U) (inducedExterior u U ⟨H,hu⟩)}:ℝ) ≤
        ((b+16).descFactorial 16:ℝ)*∑ J : Cold, (Nat.card (OrbitQuotientMap J.val U):ℝ) := by
      exact_mod_cast card_subgroups_with_local_action_over_le_sum b 16 U (FourQuartetColdExterior (Nat.card U))
    exact hpointed.trans (mul_le_mul_of_nonneg_left htotal (by positivity))
  have hn := subgroupCountBenchmark_pos (b+16)
  have hexp : (2:ℝ)^(-(((((16-v)/2:ℕ):ℝ)/4-(η+1/16))/2)*((b+v:ℕ):ℝ)) ≤
      (2:ℝ)^(-(1/64:ℝ)*b) := by
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    have hd : (1/16:ℝ) ≤ (((((16-v)/2:ℕ):ℝ)/4-(η+1/16))/2) := by linarith only [hgap]
    have hb : (b:ℝ) ≤ ((b+v:ℕ):ℝ) := by exact_mod_cast Nat.le_add_right b v
    linarith only [mul_le_mul_of_nonneg_right hd (Nat.cast_nonneg (α := ℝ) (b+v)),hb,Nat.cast_nonneg (α := ℝ) b]
  rw [subgroupFamilyRatio]
  apply (div_le_div_of_nonneg_right hmark hn.le).trans
  calc
    _ = ((((b+16).descFactorial 16:ℝ)*(2:ℝ)^(η*b))*A)*
        Nat.card (Subgroup (Perm (Fin (b+v)))) / subgroupCountBenchmark (b+16) := by ring
    _ ≤ ((((b+16).descFactorial (16-v):ℝ)*(17:ℝ)^v*(2:ℝ)^((η+1/16)*((b+v:ℕ):ℝ)))*A)*
        Nat.card (Subgroup (Perm (Fin (b+v)))) / subgroupCountBenchmark (b+16) :=
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hplacement hA) (by positivity)) hn.le
    _ = ((b+16).descFactorial (16-v):ℝ)*(A*(17:ℝ)^v*(2:ℝ)^((η+1/16)*((b+v:ℕ):ℝ)))*
        Nat.card (Subgroup (Perm (Fin (b+v)))) / subgroupCountBenchmark (b+16) := by ring
    _ ≤ _ := by
      rw [show b+v+(16-v) = b+16 by omega] at hbudget
      exact hbudget.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp hK)
        (div_nonneg (Nat.cast_nonneg _) (subgroupCountBenchmark_pos _).le))

end Erdos1162
end M134

section M137
open Equiv Filter
open scoped BigOperators

namespace Erdos1162

def MarkedLocalActionOver {b w : ℕ} (U : Subgroup (Perm (Fin w)))
    (P : Subgroup (Perm (Fin b)) → Prop) (H : Subgroup (Perm (Fin (b+w)))) : Prop :=
  ∃ u, ∃ hu : InducesLocalAction H u U, P (inducedExterior u U ⟨H,hu⟩)

private theorem p137_marked_hot_count_le {w : ℕ} (b : ℕ) (U : Subgroup (Perm (Fin w)))
    (P : Subgroup (Perm (Fin b)) → Prop) :
    Nat.card {H : Subgroup (Perm (Fin (b+w))) // MarkedLocalActionOver U P H} ≤
      (b+w).descFactorial w*(2^(Nat.card U*(b+2*Nat.card U))*
        Nat.card {J : Subgroup (Perm (Fin b)) // P J}) := by
  classical
  let d := Nat.card U
  let Hot := {J : Subgroup (Perm (Fin b)) // P J}
  let : Fintype Hot := Fintype.ofFinite _
  have hU : Nat.card U ≤ 2^d := (show d < 2^d from Nat.lt_two_pow_self).le
  have hsum : (∑ J : Hot, Nat.card (OrbitQuotientMap J.val U)) ≤
      2^(d*(b+2*d))*Nat.card Hot := by
    calc
      _ ≤ ∑ _ : Hot, 2^(d*(b+2*d)) :=
        Finset.sum_le_sum (fun J _ => small_orbit_quotient_maps_le J.val U hU)
      _ = _ := by
        rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← Nat.card_eq_fintype_card]
        simp only [Nat.cast_id,mul_comm]
  exact (card_subgroups_with_local_action_over_le_sum b w U P).trans
    (Nat.mul_le_mul_left _ hsum)

theorem marked_hot_ratio_eventually {w : ℕ} (U : Subgroup (Perm (Fin w)))
    (P : (b : ℕ) → Subgroup (Perm (Fin b)) → Prop)
    (htail : ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ b : ℕ in atTop,
      (Nat.card {J : Subgroup (Perm (Fin b)) // P b J}:ℝ) ≤ (2:ℝ)^((1/16-ε)*(b:ℝ)^2)) :
    ∀ᶠ b : ℕ in atTop, subgroupFamilyRatio (b+w) (MarkedLocalActionOver U (P b)) ≤
      2*(2:ℝ)^(-(1/64:ℝ)*b)*(fun n : ℕ => (Nat.card (Subgroup (Perm (Fin n))):ℝ) / subgroupCountBenchmark n) b := by
  let d := Nat.card U
  obtain ⟨ε,hε,hhot⟩ := htail
  let e := min (ε/4) (1/64)
  have he : 0 < e := lt_min (by positivity) (by norm_num)
  have he₁ : e ≤ ε/4 := min_le_left _ _
  have he₂ : e ≤ 1/64 := min_le_right _ _
  have hlo : ∀ᶠ b : ℕ in atTop, (1/2:ℝ) ≤ (fun n : ℕ => (Nat.card (Subgroup (Perm (Fin n))):ℝ) / subgroupCountBenchmark n) b := by
    filter_upwards [subgroup_count_lower (1/2) (by norm_num)] with b hb
    apply (le_div_iff₀ (subgroupCountBenchmark_pos b)).mpr
    rw [← card_configuration_eq_benchmark]
    simpa only [show (1-1/2:ℝ)=1/2 by norm_num] using hb
  filter_upwards [hhot,strict_width_quadratic_expense w 0 ((2:ℝ)^(2*d*d)) d e (by positivity) he,
    (tendsto_add_atTop_nat w).eventually (subgroupCountBenchmark_eventually_ge_quadratic he),
    hlo,eventually_ge_atTop ⌈(1/64:ℝ)/e⌉₊] with b hhot hbudget hbench hlo hb
  let Hot := {J : Subgroup (Perm (Fin b)) // P b J}
  have hpow : (2:ℝ)^(d*(b+2*d)) = (2:ℝ)^(2*d*d)*(2:ℝ)^((d:ℝ)*b) := by
    rw [show d*(b+2*d) = 2*d*d+d*b by ring,pow_add]
    congr 1
    rw [← Real.rpow_natCast,Nat.cast_mul]
  have hmark : (Nat.card {H : Subgroup (Perm (Fin (b+w))) // MarkedLocalActionOver U (P b) H}:ℝ) ≤
      ((b+w).descFactorial w:ℝ)*(2:ℝ)^(d*(b+2*d))*Nat.card Hot := by
    have hh := (Nat.cast_le.mpr (p137_marked_hot_count_le b U (P b)) :
      (Nat.card {H : Subgroup (Perm (Fin (b+w))) // MarkedLocalActionOver U (P b) H}:ℝ) ≤
      (((b+w).descFactorial w*(2^(d*(b+2*d))*Nat.card Hot):ℕ):ℝ))
    push_cast at hh
    simpa only [mul_assoc] using hh
  have hexpense : ((b+w).descFactorial w:ℝ)*(2:ℝ)^(d*(b+2*d)) ≤ (2:ℝ)^(e*(b:ℝ)^2) := by
    rw [hpow]
    simpa only [pow_zero,mul_one,mul_assoc] using hbudget
  have hdegree : (b:ℝ)^2 ≤ ((b+w:ℕ):ℝ)^2 :=
    pow_le_pow_left₀ (by positivity) (by exact_mod_cast Nat.le_add_right b w) 2
  have hscale : (1/16-e)*(b:ℝ)^2 ≤ (1/16-e)*((b+w:ℕ):ℝ)^2 :=
    mul_le_mul_of_nonneg_left hdegree (by linarith only [he₂])
  have hres : (4*e)*(b:ℝ)^2 ≤ ε*(b:ℝ)^2 :=
    mul_le_mul_of_nonneg_right (by linarith only [he₁]) (by positivity)
  have hquad : subgroupFamilyRatio (b+w) (MarkedLocalActionOver U (P b)) ≤ (2:ℝ)^(-e*(b:ℝ)^2) := by
    rw [subgroupFamilyRatio]
    apply (div_le_iff₀ (subgroupCountBenchmark_pos _)).mpr
    calc
      _ ≤ (2:ℝ)^(e*(b:ℝ)^2)*(2:ℝ)^((1/16-ε)*(b:ℝ)^2) := hmark.trans
        (mul_le_mul hexpense hhot (by positivity) (by positivity))
      _ ≤ (2:ℝ)^(-e*(b:ℝ)^2)*(2:ℝ)^((1/16-e)*((b+w:ℕ):ℝ)^2) := by
        rw [← Real.rpow_add (by norm_num),← Real.rpow_add (by norm_num)]
        apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
        nlinarith only [hscale,hres,mul_nonneg he.le (sq_nonneg (b:ℝ))]
      _ ≤ _ := mul_le_mul_of_nonneg_left hbench (by positivity)
  have hcmp : (1/64:ℝ)/e ≤ (b:ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hb)
  have hlin := (div_le_iff₀ he).mp hcmp
  have hexp : (2:ℝ)^(-e*(b:ℝ)^2) ≤ (2:ℝ)^(-(1/64:ℝ)*b) := by
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    nlinarith only [mul_le_mul_of_nonneg_right hlin (Nat.cast_nonneg (α := ℝ) b)]
  have h := mul_le_mul_of_nonneg_left hlo (by positivity : 0 ≤ 2*(2:ℝ)^(-(1/64:ℝ)*b))
  exact (hquad.trans hexp).trans (by nlinarith only [h])

theorem local_action_forward_row_of_cold_hot {w v : ℕ} (hv : v < w)
    (U : Subgroup (Perm (Fin w))) (Hot : (b : ℕ) → Subgroup (Perm (Fin b)) → Prop)
    (htail : ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ b : ℕ in atTop,
      (Nat.card {J : Subgroup (Perm (Fin b)) // Hot b J}:ℝ) ≤ (2:ℝ)^((1/16-ε)*(b:ℝ)^2))
    (hcold : ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ b : ℕ in atTop,
      subgroupFamilyRatio (b+w) (MarkedLocalActionOver U (fun J => ¬ Hot b J)) ≤
        K*(2:ℝ)^(-(1/64:ℝ)*b)*(fun n : ℕ => (Nat.card (Subgroup (Perm (Fin n))):ℝ) / subgroupCountBenchmark n) (b+v)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop,
      subgroupFamilyRatio n (fun H => ∃ u, InducesLocalAction H u U) ≤
        K*(2:ℝ)^(-(1/256:ℝ)*n)/n * ∑ m ∈ Finset.range n, (fun n : ℕ => subgroupFamilyRatio n (fun _ => True)) m := by
  obtain ⟨K,hK,hcold⟩ := hcold
  have hhot := marked_hot_ratio_eventually U Hot htail
  refine ⟨K+2,by positivity,?_⟩
  filter_upwards [(tendsto_sub_atTop_nat w).eventually hcold, (tendsto_sub_atTop_nat w).eventually hhot,
    eventually_ge_atTop (2*w),
    eventually_shifted_pow_le_mul_two_rpow 0 1 (show (0 : ℝ) < 1/128 by norm_num)]
    with n hcold hhot hn hdecay
  replace hdecay : ((n+0:ℕ):ℝ)^1*(2:ℝ)^(-(1/128:ℝ)*n) ≤
      ((0+1:ℕ):ℝ)^1*(2:ℝ)^(-((1/128:ℝ)/2)*n) := by
    have h := mul_le_mul_of_nonneg_right hdecay (by positivity : (0:ℝ) ≤ (2:ℝ)^(-(1/128:ℝ)*n))
    rwa [mul_assoc,← Real.rpow_add (by norm_num),
      show (1/128:ℝ)*n/2+-(1/128)*n = -((1/128)/2)*n by ring] at h
  let b := n-w
  let P (H : Subgroup (Perm (Fin (b+w)))) := ∃ u, InducesLocalAction H u U
  let Cold := MarkedLocalActionOver U (fun J => ¬ Hot b J)
  have hcount : subgroupFamilyRatio (b+w) P ≤
      K*(2:ℝ)^(-(1/64:ℝ)*b)*(fun n : ℕ => (Nat.card (Subgroup (Perm (Fin n))):ℝ) / subgroupCountBenchmark n) (b+v)+2*(2:ℝ)^(-(1/64:ℝ)*b)*(fun n : ℕ => (Nat.card (Subgroup (Perm (Fin n))):ℝ) / subgroupCountBenchmark n) b := by
    have hcover (H : Subgroup (Perm (Fin (b+w)))) : P H ∧ ¬ Cold H → MarkedLocalActionOver U (Hot b) H := by
      rintro ⟨⟨u,hu⟩,hnot⟩
      refine ⟨u,hu,?_⟩
      by_contra hh
      exact hnot ⟨u,hu,hh⟩
    rw [← familyRatio_split (b+w) P Cold]
    exact add_le_add ((familyRatio_mono _ (fun _ h => h.2)).trans hcold)
      ((familyRatio_mono _ hcover).trans hhot)
  have hnb : b+w = n := by dsimp [b]; omega
  have hbn : b < n := by omega
  have hvn : b+v < n := by omega
  have hb : n ≤ 2*b := by omega
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hsum (m : ℕ) (hm : m < n) : (fun n : ℕ => (Nat.card (Subgroup (Perm (Fin n))):ℝ) / subgroupCountBenchmark n) m ≤ ∑ i ∈ Finset.range n, (fun n : ℕ => subgroupFamilyRatio n (fun _ => True)) i := by
    have he : (fun n : ℕ => (Nat.card (Subgroup (Perm (Fin n))):ℝ) / subgroupCountBenchmark n) m = (fun n : ℕ => subgroupFamilyRatio n (fun _ => True)) m := by simp [subgroupFamilyRatio]
    rw [he]
    exact Finset.single_le_sum (f := (fun n : ℕ => subgroupFamilyRatio n (fun _ => True))) (fun i _ => familyRatio_nonneg i _)
      (Finset.mem_range.mpr hm)
  have hexp : (2:ℝ)^(-(1/64:ℝ)*b) ≤ (2:ℝ)^(-(1/128:ℝ)*n) := by
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    linarith only [show (n:ℝ) ≤ 2*(b:ℝ) by exact_mod_cast hb]
  have hrate : (2:ℝ)^(-(1/128:ℝ)*n) ≤ (2:ℝ)^(-(1/256:ℝ)*n)/n := by
    apply (le_div_iff₀ hnpos).mpr
    rw [mul_comm]
    norm_num at hdecay ⊢
    exact hdecay
  have hbound (C : ℝ) (hC : 0 ≤ C) (m : ℕ) (hm : m < n) :
      C*(2:ℝ)^(-(1/64:ℝ)*b)*(fun n : ℕ => (Nat.card (Subgroup (Perm (Fin n))):ℝ) / subgroupCountBenchmark n) m ≤
        C*((2:ℝ)^(-(1/256:ℝ)*n)/n)*∑ i ∈ Finset.range n, (fun n : ℕ => subgroupFamilyRatio n (fun _ => True)) i :=
    mul_le_mul (mul_le_mul_of_nonneg_left (hexp.trans hrate) hC) (hsum m hm)
      (div_nonneg (Nat.cast_nonneg _) (subgroupCountBenchmark_pos _).le) (by positivity)
  unfold P at hcount
  rw [hnb] at hcount
  apply hcount.trans
  calc
    _ ≤ _ := add_le_add (hbound K hK (b+v) hvn) (hbound 2 (by norm_num) b hbn)
    _ = _ := by ring

end Erdos1162
end M137

section M189
open Equiv

namespace Erdos1162

theorem normalGenerationNumber_top_eq_rank {G : Type*} [Group G] [Finite G]
    [Group.IsNilpotent G] : normalGenerationNumber (⊤ : Subgroup G) = Group.rank G := by
  apply le_antisymm
  · obtain ⟨S,hcard,hS⟩ := Group.rank_spec G
    rw [← hcard]
    apply normalGenerationNumber_le_card
    rw [← Subgroup.normalClosure_closure_eq_normalClosure,hS]
    exact Subgroup.normalClosure_eq_self ⊤
  · obtain ⟨S,-,hS,hcard⟩ := exists_finset_card_eq_normalGenerationNumber (⊤ : Subgroup G)
    rw [← hcard]
    apply Group.rank_le
    by_contra h
    apply normalClosure_ne_top_of_ne_top h
    rwa [Subgroup.normalClosure_closure_eq_normalClosure]

theorem ExtraspecialBlock.rank_finBlock : Group.rank finBlock = 4 := by
  have hP : IsPGroup 2 finBlock := by
    apply IsPGroup.of_card (n := 5)
    rw [← Nat.card_congr relabel.toEquiv,card_block]
    decide +kernel
  let : Group.IsNilpotent finBlock := hP.isNilpotent
  apply le_antisymm
  · rw [← normalGenerationNumber_top_eq_rank]
    apply normalGen_le_of_relativeBurnside_relIndex hP
    rw [defectClosure_top_relIndex_eq_sixteen]
    decide +kernel
  · let A := Multiplicative (Fin 4 → Bit)
    have hsq (a : A) : a^2 = 1 := by
      apply Multiplicative.toAdd.injective
      funext i
      rw [pow_two]
      change a.toAdd i + a.toAdd i = 0
      have h : ∀ x : Bit, x+x = 0 := by decide +kernel
      exact h _
    have hcard : Nat.card A = 2^4 := by
      change Nat.card (Fin 4 → Bit) = _
      rw [Nat.card_eq_fintype_card]
      decide +kernel
    have hdvd := card_dvd_exponent_pow_rank' A hsq
    rw [hcard] at hdvd
    have hlo : 4 ≤ Group.rank A :=
      (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (Nat.le_of_dvd (by positivity) hdvd)
    exact hlo.trans (Group.rank_le_of_surjective finQuotient finQuotient_surjective)

theorem degreeEight_four_le_rank_conj_finBlock
    (G : Subgroup (Perm (Fin 8))) (hG : IsPGroup 2 G) [MulAction.IsPretransitive G (Fin 8)]
    (hfour : 4 ≤ Group.rank G) :
    ∃ p : Perm (Fin 8), G.map (MulAut.conj p).toMonoidHom = ExtraspecialBlock.finBlock := by
  let : Group.IsNilpotent G := hG.isNilpotent
  have ht : 4 ≤ normalGenerationNumber (⊤ : Subgroup G) := by
    rwa [normalGenerationNumber_top_eq_rank]
  exact ((degreeEight_normalGen_le_three_or_conj_finBlock G hG (⊤ : Subgroup G)).resolve_left
    (by omega)).2

theorem degreeEight_rank_le_four
    (G : Subgroup (Perm (Fin 8))) (hG : IsPGroup 2 G) [MulAction.IsPretransitive G (Fin 8)] :
    Group.rank G ≤ 4 := by
  by_cases hfour : 4 ≤ Group.rank G
  · obtain ⟨p,hp⟩ := degreeEight_four_le_rank_conj_finBlock G hG hfour
    let e := ((MulAut.conj p).subgroupMap G).trans (MulEquiv.subgroupCongr hp)
    exact ((Group.rank_congr e).trans ExtraspecialBlock.rank_finBlock).le
  · omega

end Erdos1162
end M189

section M209
open Equiv

namespace Erdos1162

theorem degreeEight_quotient_center_commutator_card_two
    (K : Subgroup (Perm (Fin 8))) (hK : IsPGroup 2 K)
    [MulAction.IsPretransitive K (Fin 8)] (N Q : Subgroup K) [N.Normal] [Q.Normal]
    (hrank : 4 ≤ normalGenerationNumber N) (hnonabelian : ¬ IsMulCommutative (K ⧸ Q)) :
    Q = ⊥ ∧ Nat.card (Subgroup.center (K ⧸ Q)) = 2 ∧ Nat.card (commutator (K ⧸ Q)) = 2 := by
  obtain ⟨_,p,hp⟩ := (degreeEight_normalGen_le_three_or_conj_finBlock K hK N).resolve_left (by omega)
  let e := ((MulAut.conj p).subgroupMap K).trans (MulEquiv.subgroupCongr hp)
  exact quotient_eq_bot_and_card_center_eq_two e
    ExtraspecialBlock.commutator_finBlock_eq_center
    (ExtraspecialBlock.commutator_finBlock_eq_center.symm ▸ ExtraspecialBlock.card_center_finBlock)
    Q hnonabelian

end Erdos1162
end M209

section M235
namespace Erdos1162.ElementaryEightModule

local instance centerCapacityFintypeBitVec (n : ℕ) : Fintype (BitVec n) :=
  Fintype.ofEquiv (Fin (2 ^ n)) BitVec.equivFin.toEquiv.symm

def centerActors (B L : Submodule K V) : Set (BitVec 3) :=
  {a | ∀ v ∈ B, (fun x => v (a ^^^ x) + v x) ∈ L}

def centerFixed (B L : Submodule K V) : Set V :=
  {v | v ∈ B ∧ ∀ a : BitVec 3, (fun x => v (a ^^^ x) + v x) ∈ L}

def actorFinset (m l : Mask) : Finset (BitVec 3) :=
  Finset.univ.filter fun a => ∀ w ∈ maskFinset m, maskHas l (displacement a w)

def fixedFinset (m l : Mask) : Finset Word :=
  (maskFinset m).filter fun w => ∀ a : BitVec 3, maskHas l (displacement a w)

theorem actor_card_eq {m l : Mask} {B L : Submodule K V}
    (hB : ∀ w, maskHas m w ↔ decode w ∈ B) (hL : ∀ w, maskHas l w ↔ decode w ∈ L) :
    (actorFinset m l).card = Nat.card (centerActors B L) := by
  have hset : (↑(actorFinset m l) : Set (BitVec 3)) = centerActors B L := by
    ext a
    simp only [Finset.mem_coe,actorFinset,Finset.mem_filter,Finset.mem_univ,true_and,
      mem_maskFinset,hB,hL,decode_displacement,centerActors,Set.mem_ofPred_eq]
    constructor
    · intro ha v hv
      simpa only [decode_encode] using ha (encode v) (by simpa only [decode_encode] using hv)
    · exact fun ha w hw => ha (decode w) hw
  rw [← hset]
  change (actorFinset m l).card = Nat.card ↥(actorFinset m l)
  rw [Nat.card_eq_fintype_card,Fintype.card_coe]

theorem fixed_card_eq {m l : Mask} {B L : Submodule K V}
    (hB : ∀ w, maskHas m w ↔ decode w ∈ B) (hL : ∀ w, maskHas l w ↔ decode w ∈ L) :
    (fixedFinset m l).card = Nat.card (centerFixed B L) := by
  have hmatch (w : Word) : w ∈ fixedFinset m l ↔ decode w ∈ centerFixed B L := by
    simp only [fixedFinset,Finset.mem_filter,mem_maskFinset,hB,hL,decode_displacement,
      centerFixed,Set.mem_ofPred_eq]
  let f : ↥(fixedFinset m l) → centerFixed B L := fun w => ⟨decode w.val,(hmatch _).mp w.property⟩
  have hf : Function.Bijective f := by
    refine ⟨fun a b h => Subtype.ext (decode_injective (congrArg Subtype.val h)),?_⟩
    intro v
    refine ⟨⟨encode v.val,(hmatch _).mpr ?_⟩,Subtype.ext (decode_encode _)⟩
    simpa only [decode_encode] using v.property
  rw [← Nat.card_eq_of_bijective f hf,Nat.card_eq_fintype_card,Fintype.card_coe]

private theorem p235_maskLe_complete {m n : Mask} (h : ∀ w, maskHas m w → maskHas n w) :
    maskLe m n = true := by
  apply beq_iff_eq.mpr
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  let w := BitVec.ofNat 8 i
  have hw : w.toNat = i := by simp [w,Nat.mod_eq_of_lt hi]
  rw [← hw,BitVec.getLsbD_and]
  change (maskHas m w && maskHas n w) = maskHas m w
  by_cases hm : maskHas m w
  · simp [hm,h _ hm]
  · simp [hm]

theorem regular_row27_mask_card : (maskFinset (regularRows 27).mask).card = 16 := by decide +kernel

theorem regular_row45_mask_card : (maskFinset (regularRows 45).mask).card = 128 := by decide +kernel

private def row45Displacements : List (BitVec 3 × Word) := [(1,5),(1,17),(2,17),(1,85)]

private theorem row45Displacements_checked :
    row45Displacements.all (fun q => maskHas (regularRows 45).mask q.2) = true ∧
    lowerAugMask row45Displacements = (regularRows 27).mask := by
  decide +kernel

theorem regular_row45_augmentation_matches_row27 {B : Submodule K V}
    (hB : ∀ w, maskHas (regularRows 45).mask w ↔ decode w ∈ B)
    (hhead : Nat.card B = 8 * Nat.card (augmentation B)) :
    ∀ w, maskHas (regularRows 27).mask w ↔ decode w ∈ augmentation B := by
  have hlower (w : Word) (hw : maskHas (regularRows 27).mask w) : decode w ∈ augmentation B := by
    rw [← row45Displacements_checked.2,lowerAugMask,maskHas_pack] at hw
    apply xorSums_sound _ _ w hw
    intro u hu
    obtain ⟨⟨a,v⟩,hv,rfl⟩ := List.mem_map.mp hu
    have hvB := (hB _).mp (List.all_eq_true.mp row45Displacements_checked.1 (a,v) hv)
    rw [decode_displacement]
    exact Submodule.subset_span (Set.mem_range_self (a,(⟨decode v,hvB⟩ : B)))
  let S := maskFinset (regularRows 27).mask
  let f : S → augmentation B := fun w => ⟨decode w.val,hlower _ (mem_maskFinset _ _ |>.mp w.property)⟩
  have hcard : Nat.card (augmentation B) ≤ Nat.card S := by
    have hc := card_mask_matches hB
    rw [regular_row45_mask_card] at hc
    rw [Nat.card_eq_fintype_card (α := ↥S),Fintype.card_coe]
    change Nat.card (augmentation B) ≤ (maskFinset (regularRows 27).mask).card
    rw [regular_row27_mask_card]
    omega
  let : Finite V := Finite.of_injective encode (Function.LeftInverse.injective decode_encode)
  have hfinj : Function.Injective f :=
    fun a b hab => Subtype.ext (decode_injective (congrArg Subtype.val hab))
  have hfsurj := (hfinj.bijective_of_nat_card_le hcard).2
  intro w
  refine ⟨hlower w,?_⟩
  intro hw
  obtain ⟨u,hu⟩ := hfsurj ⟨decode w,hw⟩
  have hw' : u.val = w := decode_injective (congrArg Subtype.val hu)
  exact hw' ▸ (mem_maskFinset _ _ |>.mp u.property)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem proper_row27_capacity_checked : ∀ i : Fin 47,
    maskLe (regularRows i).mask (regularRows 27).mask = true →
    (regularRows i).mask ≠ (regularRows 27).mask →
    (actorFinset (regularRows 45).mask (regularRows i).mask).card *
      (fixedFinset (regularRows 45).mask (regularRows i).mask).card ≤
        8 * (maskFinset (regularRows i).mask).card := by
  decide +kernel

theorem regular_row45_center_capacity {B L : Submodule K V}
    (hB : ∀ w, maskHas (regularRows 45).mask w ↔ decode w ∈ B)
    (hhead : Nat.card B = 8 * Nat.card (augmentation B))
    (hL : Stable L) (hLA : L ≤ augmentation B) (hproper : L ≠ augmentation B) :
    Nat.card (centerActors B L) * Nat.card (centerFixed B L) ≤ 8 * Nat.card L := by
  obtain ⟨i,hi⟩ := regular_submodule_row L hL
  have hAug := regular_row45_augmentation_matches_row27 hB hhead
  have hmask := p235_maskLe_complete (fun w hw => (hAug w).mpr (hLA ((hi w).mp hw)))
  have hne : (regularRows i).mask ≠ (regularRows 27).mask := by
    intro he
    apply hproper
    ext v
    have h := (hi (encode v)).symm.trans (he.symm ▸ hAug (encode v))
    simpa only [decode_encode] using h
  have hc := proper_row27_capacity_checked i hmask hne
  rwa [actor_card_eq hB hi,fixed_card_eq hB hi,card_mask_matches hi] at hc

end Erdos1162.ElementaryEightModule
end M235

noncomputable section M478
open scoped Classical BigOperators commutatorElement

namespace Erdos1162.BinaryPositiveEpimorphism

def epiCountConstant (k : ℕ) : ℕ :=
  (2 ^ k) ^ k * (2 ^ k) ^ (((2 ^ k) ^ k * 2 ^ k) ^ 2 ^ k)

def surjCountFactor (k B : ℕ) : ℝ := (epiCountConstant k : ℝ) * ((B : ℝ) + 1) ^ k

private theorem epiCountConstant_pos (k : ℕ) : 0 < epiCountConstant k := by
  unfold epiCountConstant
  positivity

theorem one_le_surjCountFactor (k B : ℕ) : 1 ≤ surjCountFactor k B := by
  have hU : (1 : ℝ) ≤ epiCountConstant k := by exact_mod_cast epiCountConstant_pos k
  have hB : (1 : ℝ) ≤ ((B : ℝ) + 1) ^ k := one_le_pow₀ (by linarith [B.cast_nonneg (α := ℝ)])
  simpa only [surjCountFactor, one_mul] using mul_le_mul hU hB zero_le_one (by linarith)

def surjCountExponent (k : ℕ) : ℕ := Nat.log 2 (epiCountConstant k) + 1 + k

theorem surjCountFactor_le_rpow (k B : ℕ) :
    surjCountFactor k B ≤ ((B : ℝ) + 2) ^ (surjCountExponent k : ℝ) := by
  have hbase : (2 : ℝ) ≤ (B : ℝ) + 2 := by linarith [B.cast_nonneg (α := ℝ)]
  have hconst :
      (epiCountConstant k : ℝ) ≤ ((B : ℝ) + 2) ^ (Nat.log 2 (epiCountConstant k) + 1) := by
    have hlt := Nat.lt_pow_succ_log_self one_lt_two (epiCountConstant k)
    calc (epiCountConstant k : ℝ) ≤ (2 : ℝ) ^ (Nat.log 2 (epiCountConstant k) + 1) := by
          exact_mod_cast hlt.le
      _ ≤ _ := pow_le_pow_left₀ zero_le_two hbase _
  have hpow : ((B : ℝ) + 1) ^ k ≤ ((B : ℝ) + 2) ^ k :=
    pow_le_pow_left₀ (by positivity) (by linarith) k
  rw [Real.rpow_natCast, surjCountExponent, pow_add, surjCountFactor]
  exact mul_le_mul hconst hpow (by positivity) (by positivity)

private theorem natCard_pow_eq_rpow_logb (V : Type*) [Finite V] [Nonempty V] (d : ℕ) :
    (Nat.card V : ℝ) ^ d = (2 : ℝ) ^ (Real.logb 2 (Nat.card V) * d) := by
  rw [Real.rpow_mul_natCast zero_le_two,
    Real.rpow_logb zero_lt_two one_lt_two.ne' (Nat.cast_pos.mpr Nat.card_pos)]

section Product

variable {G Q I : Type} [Group G] [Finite G] [Group Q] [Finite Q] [Fintype I]
  (P : I → Type) [∀ i, Group (P i)] [∀ i, Finite (P i)] (π : G →* ∀ i, P i)

theorem card_surjective_le_uniform (hG : IsPGroup 2 G) (hQ : IsPGroup 2 Q)
    (hπ : Function.Surjective π) (F : Subgroup Q) [F.Normal] (k B d : ℕ)
    (hGcard : Nat.card G ≤ 2 ^ B) (hQcard : Nat.card Q ≤ 2 ^ k)
    (hPcard : ∀ i, Nat.card (P i) ≤ 2 ^ k)
    (hd : ∀ U : Subgroup G, U.Normal → U ≤ commutator G ⊓ π.ker → normalGenerationNumber U ≤ d) :
    Nat.card {f : G →* Q // Function.Surjective f} ≤
      epiCountConstant k * (B + 1) ^ k *
        (Nat.card (Subgroup.centralizer (F : Set Q))) ^ Group.rank G *
        (Nat.card (⁅F, (⊤ : Subgroup Q)⁆ : Subgroup Q)) ^ d := by
  let m : ℕ := 2 ^ k
  let ℓ := Nat.log 2 (Nat.card Q)
  let c := Nat.card (⁅F, (⊤ : Subgroup Q)⁆ : Subgroup Q)
  let z := Nat.card (Subgroup.centralizer (F : Set Q))
  let count (b q j γ a : ℕ) :=
    (b + 1) ^ j * q ^ j * c ^ d * q ^ ((m ^ j * γ) ^ a) * z ^ Group.rank G
  have hm : 1 ≤ m := Nat.succ_le_of_lt (pow_pos two_pos _)
  have hmono {b b' q q' j j' γ γ' a a' : ℕ}
      (hb : b ≤ b') (hq : q ≤ q') (hj : j ≤ j') (hγ : γ ≤ γ') (ha : a ≤ a')
      (hq' : 1 ≤ q') (hγ' : 1 ≤ γ') : count b q j γ a ≤ count b' q' j' γ' a' := by
    have hbase : 1 ≤ m ^ j' * γ' := Nat.mul_pos (pow_pos hm _) hγ'
    dsimp only [count]
    refine Nat.mul_le_mul_right _ (Nat.mul_le_mul ?_ ?_)
    · exact Nat.mul_le_mul_right _
        (Nat.mul_le_mul (pow_le_pow (Nat.add_le_add_right hb 1) (Nat.succ_pos _) hj)
          (pow_le_pow hq hq' hj))
    · exact pow_le_pow hq hq' (pow_le_pow
        (Nat.mul_le_mul (Nat.pow_le_pow_right hm hj) hγ) hbase ha)
  have hlogG : Nat.log 2 (Nat.card G) ≤ B :=
    (Nat.log_mono_right hGcard).trans_eq (Nat.log_pow (by decide +kernel) _)
  have hℓ : ℓ ≤ k :=
    (Nat.log_mono_right hQcard).trans_eq (Nat.log_pow (by decide +kernel) _)
  have hc : c ≤ m := (Subgroup.card_le_card_group _).trans hQcard
  have hF : Nat.card F ≤ m := (Subgroup.card_le_card_group F).trans hQcard
  calc
    _ ≤ count (Nat.log 2 (Nat.card G)) (Nat.card Q) ℓ c (Nat.card F) :=
      card_surjective_le_mul_card_centralizer_pow hG hQ π hπ F hm hPcard hd
    _ ≤ count B m k m m := hmono hlogG hQcard hℓ hc hF hm hm
    _ = _ := by
      unfold epiCountConstant
      dsimp [count, m, c, z]
      ac_rfl

theorem card_surjective_le_reserve (hG : IsPGroup 2 G) (hQ : IsPGroup 2 Q)
    (hπ : Function.Surjective π) (F : Subgroup Q) [F.Normal] (k B d : ℕ)
    (hGcard : Nat.card G ≤ 2 ^ B) (hQcard : Nat.card Q ≤ 2 ^ k)
    (hPcard : ∀ i, Nat.card (P i) ≤ 2 ^ k)
    (hd : ∀ U : Subgroup G, U.Normal → U ≤ commutator G ⊓ π.ker → normalGenerationNumber U ≤ d)
    {e b w b₃ b₄ : ℝ} (hb₃ : 0 ≤ b₃) (hb₄ : 0 ≤ b₄) (hwidth : b₃ + b₄ = b - w)
    (hexcess : e * centralizerLog F + commutatorLog F ≤ w / 2)
    (hzcap : centralizerLog F ≤ w / 4)
    (hsource : (Group.rank G : ℝ) ≤ e * b₃ / 4 + b₄ / 2) (hnormal : (d : ℝ) ≤ b₃ / 4) :
    (Nat.card {f : G →* Q // Function.Surjective f} : ℝ) ≤
      surjCountFactor k B * (2 : ℝ) ^ (b ^ 2 / 16 - (b - w) ^ 2 / 16) := by
  have hcount := card_surjective_le_uniform P π hG hQ hπ F k B d hGcard hQcard hPcard hd
  set z := centralizerLog F
  set γ := commutatorLog F
  set r := Group.rank G
  have hz : 0 ≤ z := centralizerLog_nonneg F
  have hγ : 0 ≤ γ := commutatorLog_nonneg F
  have hgain : z * r + γ * d ≤ b ^ 2 / 16 - (b - w) ^ 2 / 16 := by
    have h₁ := mul_le_mul_of_nonneg_left hsource hz
    have h₂ := mul_le_mul_of_nonneg_left hnormal hγ
    have h₃ := mul_le_mul_of_nonneg_left hexcess hb₃
    have h₄ := mul_le_mul_of_nonneg_left hzcap hb₄
    have hb : b = b₃ + b₄ + w := by linarith
    subst hb
    nlinarith [sq_nonneg w]
  have hfactor : 0 ≤ surjCountFactor k B := zero_le_one.trans (one_le_surjCountFactor k B)
  calc (Nat.card {f : G →* Q // Function.Surjective f} : ℝ)
      ≤ surjCountFactor k B * ((Nat.card (Subgroup.centralizer (F : Set Q)) : ℝ) ^ r *
          (Nat.card (⁅F, (⊤ : Subgroup Q)⁆ : Subgroup Q) : ℝ) ^ d) := by
        rw [surjCountFactor, ← mul_assoc]
        exact_mod_cast hcount
    _ = surjCountFactor k B * (2 : ℝ) ^ (z * r + γ * d) := by
        rw [natCard_pow_eq_rpow_logb, natCard_pow_eq_rpow_logb, ← Real.rpow_add zero_lt_two]
        rfl
    _ ≤ surjCountFactor k B * (2 : ℝ) ^ (b ^ 2 / 16 - (b - w) ^ 2 / 16) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le one_le_two hgain) hfactor

end Product

section LiteralWord

variable {I : Type} [Fintype I] (V : I → Type) [∀ i, Group (V i)] [∀ i, Finite (V i)]

def finsetRestrictHom (A : Subgroup (∀ i, V i)) (T : Finset I) : A →* ∀ i : T, V i.val where
  toFun x j := (x : ∀ i, V i) j.1
  map_one' := rfl
  map_mul' _ _ := rfl

theorem card_surjective_subgroup_le_reserve (n : I → ℕ) (hV : ∀ i, IsPGroup 2 (V i))
    (horder : ∀ i, Nat.card (V i) ≤ 2 ^ n i)
    (A : Subgroup (∀ i, V i)) (T : Finset I) (hT : Function.Surjective (finsetRestrictHom V A T))
    {Q : Type} [Group Q] [Finite Q] (hQ : IsPGroup 2 Q) (F : Subgroup Q) [F.Normal]
    (k B d : ℕ) (hB : (∑ i, n i) ≤ B) (hcut : ∀ i, n i ≤ k) (hQcard : Nat.card Q ≤ 2 ^ k)
    (hd : ∀ U : Subgroup A, U.Normal →
      U ≤ commutator A ⊓ (finsetRestrictHom V A T).ker → normalGenerationNumber U ≤ d)
    {e w b₃ b₄ : ℝ} (hb₃ : 0 ≤ b₃) (hb₄ : 0 ≤ b₄)
    (hwidth : b₃ + b₄ = ∑ i, (n i : ℝ))
    (hexcess : e * centralizerLog F + commutatorLog F ≤ w / 2)
    (hzcap : centralizerLog F ≤ w / 4)
    (hsource : (Group.rank A : ℝ) ≤ e * b₃ / 4 + b₄ / 2) (hnormal : (d : ℝ) ≤ b₃ / 4) :
    (Nat.card {f : A →* Q // Function.Surjective f} : ℝ) ≤
      surjCountFactor k B *
        (2 : ℝ) ^ (((∑ i, (n i : ℝ)) + w) ^ 2 / 16 - (∑ i, (n i : ℝ)) ^ 2 / 16) := by
  have hA : IsPGroup 2 A := (AbelianQuotientWord.isPGroup_two_pi V hV).to_subgroup A
  have hAcard : Nat.card A ≤ 2 ^ B :=
    calc Nat.card A ≤ Nat.card (∀ i, V i) := Subgroup.card_le_card_group A
      _ = ∏ i, Nat.card (V i) := Nat.card_pi
      _ ≤ ∏ i, 2 ^ n i := Finset.prod_le_prod fun i _ => horder i
      _ = 2 ^ ∑ i, n i := Finset.prod_pow_eq_pow_sum _ _ _
      _ ≤ 2 ^ B := Nat.pow_le_pow_right two_pos hB
  have hpieces (i : T) : Nat.card (V i.1) ≤ 2 ^ k :=
    (horder i.1).trans (Nat.pow_le_pow_right two_pos (hcut i.1))
  have hbound := card_surjective_le_reserve (fun i : T => V i.1) (finsetRestrictHom V A T) hA hQ
    hT F k B d hAcard hQcard hpieces hd (b := (∑ i, (n i : ℝ)) + w) hb₃ hb₄
    (by rw [hwidth, add_sub_cancel_right]) hexcess hzcap hsource hnormal
  rwa [add_sub_cancel_right] at hbound

end LiteralWord
end Erdos1162.BinaryPositiveEpimorphism
end M478

section M494
open scoped commutatorElement

namespace Erdos1162.TreeSylowEight

structure PacketBlueprint where
  ambient : Mask
  focus : Mask
  defect : Mask
  ambientGenerators : List Element
  focusGenerators : List Element

def PacketBlueprint.check (b : PacketBlueprint) : Bool :=
  maskSubgroupCheck b.defect && maskLe b.defect b.ambient &&
  packetGenerationCheck b.ambient b.ambientGenerators &&
  packetGenerationCheck b.focus b.focusGenerators && packetNormalCheck b.ambient b.defect &&
  packetGenComms b.focusGenerators b.ambientGenerators b.defect

theorem PacketBlueprint.mixed_bound (b : PacketBlueprint) (hb : b.check = true)
    {G F : Subgroup Element} (hg : Matches b.ambient G) (hf : Matches b.focus F) (hFG : F ≤ G) :
    ∃ D : Subgroup Element, Matches b.defect D ∧ D ≤ G ∧
      ⁅F.comap G.subtype,(⊤ : Subgroup G)⁆ ≤ D.comap G.subtype := by
  simp only [PacketBlueprint.check,Bool.and_eq_true,and_assoc] at hb
  obtain ⟨hd,hDG,hggen,hfgen,hn,hcheck⟩ := hb
  let D := maskSubgroup b.defect hd
  have hm : Matches b.defect D := maskSubgroup_matches _ _
  exact ⟨D,hm,maskLe_matches hm hg hDG,packet_mixed_le hg hf hm hFG hggen hfgen hn hcheck⟩

theorem PacketBlueprint.focus_checked (b : PacketBlueprint) (hb : b.check = true) :
    packetGenerationCheck b.focus b.focusGenerators = true := by
  simp only [PacketBlueprint.check,Bool.and_eq_true,and_assoc] at hb
  exact hb.2.2.2.1

structure ProperPacket where
  blueprint : PacketBlueprint
  denominator : Mask
  center : Mask

def ProperPacket.check (p : ProperPacket) : Bool :=
  p.blueprint.check && maskSubgroupCheck p.blueprint.focus &&
    maskLe p.blueprint.focus p.blueprint.ambient &&
    packetNormalCheck p.blueprint.ambient p.blueprint.focus &&
    centralUpperCheck p.blueprint.ambient p.denominator p.center p.blueprint.focusGenerators &&
    quotientBoundsCheck p.blueprint.defect p.denominator p.center

theorem ProperPacket.sound (p : ProperPacket) (hp : p.check = true)
    {G : Subgroup Element} (N : Subgroup G) [N.Normal]
    (hg : Matches p.blueprint.ambient G) (hn : Matches p.denominator (N.map G.subtype)) :
    ∃ F : Subgroup (G ⧸ N), F.Normal ∧ commutatorLog F + centralizerLog F ≤ 4 ∧ centralizerLog F ≤ 2 := by
  simp only [ProperPacket.check,Bool.and_eq_true,and_assoc] at hp
  obtain ⟨hblue,hF,hFG,hFn,hC,hnum⟩ := hp
  let F := maskSubgroup p.blueprint.focus hF
  have hf : Matches p.blueprint.focus F := maskSubgroup_matches _ _
  have hFG' : F ≤ G := maskLe_matches hf hg hFG
  obtain ⟨D,hd,hDG,hcomm⟩ := p.blueprint.mixed_bound hblue hg hf hFG'
  exact quotient_packet_of_masks N hg hf hd hn hFG' hDG (packetNormalCheck_sound hg hf hFn)
    hcomm (p.blueprint.focus_checked hblue) hC hnum

inductive DegreeEightQuotientOutcome where
  | nonnormal (g n : Element)
  | top (center : Mask)
  | proper

def DegreeEightQuotientOutcome.check (b : PacketBlueprint) (p : ProperPacket) (nm : Mask) :
    DegreeEightQuotientOutcome → Bool
  | .nonnormal g n => maskHas b.ambient g && maskHas nm n && !(maskHas nm (g*n*g⁻¹))
  | .top c => centralUpperCheck b.ambient nm c b.focusGenerators && quotientBoundsCheck b.defect nm c
  | .proper => (b.ambient == p.blueprint.ambient) && (nm == p.denominator)

structure DegreeEightQuotientBlock where
  blueprint : PacketBlueprint
  outcomes : List (Mask × DegreeEightQuotientOutcome)

def DegreeEightQuotientBlock.check (p : ProperPacket) (b : DegreeEightQuotientBlock) : Bool :=
  (b.blueprint.focus == b.blueprint.ambient) && b.blueprint.check &&
    b.outcomes.all (fun c => c.2.check b.blueprint p c.1) &&
    fastMasks.all (fun nm => !maskLe nm b.blueprint.ambient || maskLe b.blueprint.defect nm ||
      b.outcomes.any fun c => c.1 == nm)

theorem DegreeEightQuotientBlock.sound (p : ProperPacket) (hp : p.check = true)
    (b : DegreeEightQuotientBlock) (hb : b.check p = true)
    {G : Subgroup Element} (N : Subgroup G) [N.Normal]
    (hg : Matches b.blueprint.ambient G) {nm : Mask} (hn : Matches nm (N.map G.subtype))
    (hnm : nm ∈ fastMasks) (hsub : maskLe nm b.blueprint.ambient = true)
    (hnonab : ¬ IsMulCommutative (G ⧸ N)) :
    ∃ F : Subgroup (G ⧸ N), F.Normal ∧ commutatorLog F + centralizerLog F ≤ 4 ∧ centralizerLog F ≤ 2 := by
  simp only [DegreeEightQuotientBlock.check,Bool.and_eq_true,beq_iff_eq,and_assoc] at hb
  obtain ⟨hf,hblue,hloc,hcov⟩ := hb
  have hfocus : Matches b.blueprint.focus G := hf.symm ▸ hg
  obtain ⟨D,hd,hDG,hcomm⟩ := b.blueprint.mixed_bound hblue hg hfocus le_rfl
  have hGtop : G.comap G.subtype = ⊤ := G.subgroupOf_self
  have hC := List.all_eq_true.mp hcov nm hnm
  simp only [hsub,Bool.not_true,Bool.false_or,Bool.or_eq_true] at hC
  rcases hC with hab | hC
  · have hDN := maskLe_matches hd hn hab
    have h' : D.comap G.subtype ≤ N := by
      intro x hx
      exact (Subgroup.mem_map_iff_mem G.subtype_injective).mp (hDN hx)
    rw [hGtop,← commutator_def] at hcomm
    exact (hnonab (Subgroup.Normal.quotient_commutative_iff_commutator_le.mpr (hcomm.trans h'))).elim
  · obtain ⟨⟨m,o⟩,ho,he⟩ := List.any_eq_true.mp hC
    have he' : m = nm := beq_iff_eq.mp he
    subst m
    have hc := List.all_eq_true.mp hloc _ ho
    cases o with
    | nonnormal g y =>
      simp only [DegreeEightQuotientOutcome.check,Bool.and_eq_true,and_assoc] at hc
      obtain ⟨hg',hy,hr⟩ := hc
      obtain ⟨z,hz,he⟩ := (hn y).mp hy
      subst y
      let g' : G := ⟨g,(hg _).mp hg'⟩
      have hmem : g*z.val*g⁻¹ ∈ N.map G.subtype :=
        ⟨g'*z*g'⁻¹,Subgroup.Normal.conj_mem z hz g',rfl⟩
      have h := (hn _).mpr hmem
      simp [h] at hr
    | top cm =>
      simp only [DegreeEightQuotientOutcome.check,Bool.and_eq_true] at hc
      exact quotient_packet_of_masks N hg hfocus hd hn le_rfl hDG
        (hGtop.symm ▸ inferInstanceAs (⊤ : Subgroup G).Normal) hcomm
        (b.blueprint.focus_checked hblue) hc.1 hc.2
    | proper =>
      simp only [DegreeEightQuotientOutcome.check,Bool.and_eq_true,beq_iff_eq] at hc
      exact p.sound hp N (hc.1 ▸ hg) (hc.2 ▸ hn)

end Erdos1162.TreeSylowEight
end M494

section M515
open scoped BigOperators

namespace Erdos1162.ActualNormalWordHistory

variable {t : ℕ} (F : Fin (t+1) → Type) [∀ i, Group (F i)]

abbrev TailFactors := fun j : Fin t => F j.succ

def tailProjection : (∀ i, F i) →* (∀ j, TailFactors F j) :=
  (MonoidHom.fst (∀ j, TailFactors F j) (F 0)).comp (wordTailHead F).toMonoidHom

@[simp] theorem tailProjection_apply (a : ∀ i, F i) (j : Fin t) :
    tailProjection F a j = a j.succ := wordTailHead_fst_apply F a j

def tail (H : SubdirectFamily F) : SubdirectFamily (TailFactors F) := by
  refine ⟨H.val.map (tailProjection F), fun j y => ?_⟩
  obtain ⟨a,ha⟩ := H.property j.succ y
  refine ⟨⟨tailProjection F a.val, Subgroup.mem_map_of_mem _ a.property⟩, ?_⟩
  exact (tailProjection_apply F a.val j).trans ha

private theorem laterLabels_succ_succ (m : ℕ) (j : Fin t) :
    j.succ ∈ laterLabels (1 : Equiv.Perm (Fin (t+1))) (m+1) ↔
      j ∈ laterLabels (1 : Equiv.Perm (Fin t)) m := by
  rw [mem_laterLabels,mem_laterLabels]
  change m+1 ≤ j.val+1 ↔ m ≤ j.val
  omega

theorem isolated_tail (H : SubdirectFamily F) (m : ℕ) (i : Fin t) :
    isolated (TailFactors F) (tail F H) (laterLabels 1 m) i =
      isolated F H (laterLabels 1 (m+1)) i.succ := by
  ext x
  rw [mem_isolated,mem_isolated]
  constructor
  · rintro ⟨a,ha,hzero⟩
    obtain ⟨b,hb,hb'⟩ := Subgroup.mem_map.mp a.property
    refine ⟨⟨b,hb⟩,?_ ,?_⟩
    · simpa only [tailProjection_apply] using (congrFun hb' i).trans ha
    · intro j hj hji
      cases j using Fin.cases with
      | zero =>
        rw [mem_laterLabels] at hj
        change m+1 ≤ 0 at hj
        omega
      | succ j =>
        simpa only [tailProjection_apply] using (congrFun hb' j).trans
          (hzero j ((laterLabels_succ_succ m j).mp hj) (fun h => hji (congrArg Fin.succ h)))
  · rintro ⟨b,hb,hzero⟩
    refine ⟨⟨tailProjection F b.val,Subgroup.mem_map_of_mem _ b.property⟩,
      (tailProjection_apply F b.val i).trans hb,?_⟩
    intro j hj hji
    exact (tailProjection_apply F b.val j).trans
      (hzero j.succ ((laterLabels_succ_succ m j).mpr hj) (fun h => hji (Fin.succ_injective _ h)))

variable [∀ i, Finite (F i)]

def suffixChainSystem (R : ChainSystem F) : ChainSystem (TailFactors F) :=
  ⟨fun i m => R.chain i.succ m.succ,
    fun i _ _ h => R.monotone_chain i.succ (Fin.succ_le_succ_iff.mpr h)⟩

omit [∀ i, Finite (F i)] in
theorem historyChainSystem_tail (H : SubdirectFamily F) :
    historyChainSystem (TailFactors F) (tail F H) 1 =
      suffixChainSystem F (historyChainSystem F H 1) := by
  apply ChainSystem.ext
  intro i m
  exact isolated_tail F H m.val i

omit [∀ i, Finite (F i)] in

theorem mem_isolated_full (H : SubdirectFamily F) (i : Fin (t+1)) (x : F i) :
    x ∈ isolated F H (laterLabels 1 0) i ↔ Pi.mulSingle i x ∈ H.val := by
  rw [mem_isolated]
  constructor
  · rintro ⟨a,ha,hzero⟩
    have he : a.val = Pi.mulSingle i x := by
      funext j
      by_cases hji : j = i
      · subst j
        simpa only [Pi.mulSingle_eq_same] using ha
      · rw [Pi.mulSingle_eq_of_ne hji]
        exact hzero j (by simp) hji
    exact he ▸ a.property
  · intro hx
    refine ⟨⟨Pi.mulSingle i x,hx⟩,Pi.mulSingle_eq_same _ _ ,?_⟩
    intro j _ hji
    exact Pi.mulSingle_eq_of_ne hji _

omit [∀ i, Finite (F i)] in

theorem head_denominator (H : SubdirectFamily F) :
    (H.val.map (wordTailHead F).toMonoidHom).goursatSnd = (historyChainSystem F H 1).chain 0 0 := by
  ext x
  rw [Subgroup.mem_goursatSnd]
  change (1,x) ∈ H.val.map (wordTailHead F).toMonoidHom ↔
    x ∈ isolated F H (laterLabels 1 0) 0
  rw [mem_isolated_full]
  have hm : wordTailHead F (Pi.mulSingle (0 : Fin (t+1)) x) = (1,x) := by
    apply Prod.ext
    · funext i
      rw [wordTailHead_fst_apply]
      exact Pi.mulSingle_eq_of_ne i.succ_ne_zero x
    · rw [wordTailHead_snd,Pi.mulSingle_eq_same]
  rw [← hm]
  exact Subgroup.mem_map_iff_mem (wordTailHead F).injective

omit [∀ i, Finite (F i)] in

theorem tail_denominator_lift (H : SubdirectFamily F) (i : Fin t) (x : TailFactors F i)
    (hx : x ∈ (historyChainSystem F H 1).chain i.succ 0) :
    (Pi.mulSingle i x,1) ∈ H.val.map (wordTailHead F).toMonoidHom := by
  have hx' := (mem_isolated_full F H i.succ x).mp hx
  refine Subgroup.mem_map.mpr ⟨_,hx',?_⟩
  apply Prod.ext
  · funext j
    change (wordTailHead F (Pi.mulSingle i.succ x)).1 j = _
    rw [wordTailHead_fst_apply]
    change Pi.mulSingle i.succ x j.succ = Pi.mulSingle i x j
    by_cases hji : j = i
    · subst j
      simp
    · rw [Pi.mulSingle_eq_of_ne (fun h => hji (Fin.succ_injective _ h)),Pi.mulSingle_eq_of_ne hji]
  · change (wordTailHead F (Pi.mulSingle i.succ x)).2 = _
    rw [wordTailHead_snd]
    exact Pi.mulSingle_eq_of_ne i.succ_ne_zero.symm x

end Erdos1162.ActualNormalWordHistory
end M515

noncomputable section M518
open scoped Classical BigOperators

namespace Erdos1162.AbelianQuotientWord

variable {t : ℕ} (F : Fin t → Type) [∀ i, Group (F i)]

abbrev NonabelianWord := SubdirectFamily (fun i : NonabelianIndex F => F i.val)

def nonabelianDegree (n : Fin t → ℕ) : ℕ := ∑ i : NonabelianIndex F, n i.val

private def hallCode (H : SplitFamily F) : Σ P : NonabelianWord F,
    AbelianHallFibre P.val (AbelianBlock F) := by
  let f := MonoidHom.fst (∀ i : NonabelianIndex F, F i.val) (AbelianBlock F)
  refine ⟨⟨H.val.map f, ?_⟩, ⟨H.val, rfl⟩⟩
  intro i a
  obtain ⟨h, hh⟩ := H.property i a
  exact ⟨⟨f h.val, Subgroup.mem_map_of_mem f h.property⟩, hh⟩

private theorem hallCode_injective : Function.Injective (hallCode F) := by
  intro H J h
  apply Subtype.ext
  exact congrArg (fun x : Σ P : NonabelianWord F, AbelianHallFibre P.val (AbelianBlock F) =>
    x.2.val) h

variable [∀ i, Finite (F i)]

theorem card_subdirect_le_abelian_fibres {d : ℕ}
    (hd : ∀ P : NonabelianWord F, normalGenerationNumber (⊤ : Subgroup P.val) ≤ d) :
    Nat.card (SubdirectFamily F) ≤ Nat.card (NonabelianWord F) *
      (Nat.card (Subgroup (AbelianBlock F)) * (Nat.card (AbelianBlock F)) ^ d) := by
  let : Fintype (NonabelianWord F) := Fintype.ofFinite _
  apply (card_subdirect_le_split F).trans
  apply (Nat.card_le_card_of_injective (hallCode F) (hallCode_injective F)).trans
  rw [Nat.card_sigma]
  calc
    _ ≤ ∑ _ : NonabelianWord F,
        Nat.card (Subgroup (AbelianBlock F)) * (Nat.card (AbelianBlock F)) ^ d :=
      Finset.sum_le_sum fun P _ => card_abelianHallFibre_le P.val (hd P)
    _ = _ := by simp [Nat.card_eq_fintype_card]

theorem card_subdirect_le_of_nonabelian_count (n : Fin t → ℕ)
    (U : ∀ i, Subgroup (Equiv.Perm (Fin (n i)))) (hU : ∀ i, IsPGroup 2 (U i))
    (q : ∀ i, U i →* F i) (hq : ∀ i, Function.Surjective (q i))
    (hquarter : ∀ (i : NonabelianIndex F) (N : Subgroup (F i.val)), N.Normal →
      (normalGenerationNumber N : ℝ) ≤ (n i.val : ℝ) / 4)
    {ε : ℝ}
    (hphysical : (Nat.card (NonabelianWord F) : ℝ) ≤
      (2 : ℝ) ^ ((nonabelianDegree F n : ℝ) ^ 2 / 16 + ε)) :
    (Nat.card (SubdirectFamily F) : ℝ) ≤
      (2 : ℝ) ^ ((∑ i, (n i : ℝ)) ^ 2 / 16 + ε + (abelianDegree F n : ℝ) + 1) := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let a := abelianDegree F n
  let k := nonabelianDegree F n
  let A := AbelianBlock F
  have hd (P : NonabelianWord F) : normalGenerationNumber (⊤ : Subgroup P.val) ≤ k / 4 := by
    have h := SubdirectNormalGenQuarter.normalGen_top_le_quarter
      (fun i : NonabelianIndex F => F i.val) P (fun i => n i.val) hquarter
    have htotal : (∑ i : NonabelianIndex F, (n i.val : ℝ)) = (k : ℝ) := by simp [k, nonabelianDegree]
    rw [htotal] at h
    have hm := (le_div_iff₀ (by norm_num : (0 : ℝ) < 4)).mp h
    exact (Nat.le_div_iff_mul_le (by decide : 0 < 4)).mpr (by exact_mod_cast hm)
  have hcount : (Nat.card (SubdirectFamily F) : ℝ) ≤ (Nat.card (NonabelianWord F) : ℝ) *
      ((Nat.card (Subgroup A) : ℝ) * (Nat.card A : ℝ) ^ (k / 4)) := by
    exact_mod_cast card_subdirect_le_abelian_fibres F hd
  have hAbinary : IsPGroup 2 A := abelianBlock_is_binary F fun i =>
    (hU i).of_surjective (q i) (hq i)
  have hAcard : Nat.card A ≤ 2 ^ (a / 2) := card_abelianBlock_le F n U hU q hq
  have hAcap := card_abelianBlock_le_rpow F n U hU q hq
  have hAsub : (Nat.card (Subgroup A) : ℝ) ≤ (2 : ℝ) ^ ((a : ℝ) ^ 2 / 16 + a + 1) := by
    have hs := card_subgroups_pGroup_le_of_card_le 2 (a / 2) hAbinary hAcard
    exact (show (Nat.card (Subgroup A) : ℝ) ≤ _ by exact_mod_cast hs).trans
      (half_order_subgroup_budget_le a)
  have hcross : (Nat.card A : ℝ) ^ (k / 4) ≤ (2 : ℝ) ^ ((a : ℝ) * k / 8) := by
    have hk : ((k / 4 : ℕ) : ℝ) ≤ (k : ℝ) / 4 := Nat.cast_div_le
    calc
      _ ≤ ((2 : ℝ) ^ ((a : ℝ) / 2)) ^ (k / 4) := pow_le_pow_left₀ (by positivity) hAcap _
      _ = (2 : ℝ) ^ ((a : ℝ) / 2 * ((k / 4 : ℕ) : ℝ)) := by
        rw [Real.rpow_mul (by norm_num), Real.rpow_natCast]
      _ ≤ _ := by
        apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
        have h := mul_le_mul_of_nonneg_left hk (by positivity : 0 ≤ (a : ℝ) / 2)
        nlinarith only [h]
  have hsum : (a : ℝ) + k = ∑ i, (n i : ℝ) := by
    exact_mod_cast abelianDegree_add_nonabelianDegree F n
  apply hcount.trans
  calc
    _ ≤ (2 : ℝ) ^ ((k : ℝ) ^ 2 / 16 + ε) *
        ((2 : ℝ) ^ ((a : ℝ) ^ 2 / 16 + a + 1) * (2 : ℝ) ^ ((a : ℝ) * k / 8)) := by
      exact mul_le_mul hphysical (mul_le_mul hAsub hcross (by positivity) (by positivity))
        (by positivity) (by positivity)
    _ = _ := by
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
        ← Real.rpow_add (by norm_num : (0 : ℝ) < 2), ← hsum]
      congr 1
      ring

end Erdos1162.AbelianQuotientWord
end M518

noncomputable section M527
namespace Erdos1162.ActualNormalWordHistory

variable {t : ℕ} (F : Fin t → Type) [∀ i, Group (F i)]
  (e : Equiv.Perm (Fin t))

def reorder (H : SubdirectFamily F) : SubdirectFamily (fun i => F (e i)) :=
  ⟨reorderedCopy e H.val, isSubdirect_reorderedCopy H.property e⟩

theorem reorder_injective : Function.Injective (reorder F e) := by
  intro H K h
  exact Subtype.ext (reorderedCopy_injective e (congrArg Subtype.val h))

theorem isolated_reorder (H : SubdirectFamily F) (m : ℕ) (i : Fin t) :
    isolated (fun k => F (e k)) (reorder F e H) (laterLabels 1 m) i =
      isolated F H (laterLabels e m) (e i) := by
  have hU : e ⁻¹' {j | j ∉ laterLabels e m ∨ j = e i} = {j | j ∉ laterLabels 1 m ∨ j = i} := by
    ext j
    simp only [Set.mem_preimage,Set.mem_ofPred_eq,mem_laterLabels,Equiv.Perm.inv_def,
      Equiv.symm_apply_apply,inv_one,Equiv.Perm.one_apply,e.injective.eq_iff]
  rw [isolated,isolated,← imageOver_reorderedCopy e H.val i,hU]
  rfl

theorem historyChainSystem_reorder (H : SubdirectFamily F) :
    historyChainSystem (fun i => F (e i)) (reorder F e H) 1 =
      ⟨fun i => (historyChainSystem F H e).chain (e i),
        fun i => (historyChainSystem F H e).monotone_chain (e i)⟩ := by
  apply ChainSystem.ext
  intro i m
  exact isolated_reorder F e H m.val i

def reorderHistoryFibre (score : ∀ i, {N : Subgroup (F i) // N.Normal} → ℕ)
    (q : Key F) (H : {H : SubdirectFamily F // chosenKey F score H = q}) :
    {J : SubdirectFamily (fun i => F (q.1 i)) //
      historyChainSystem (fun i => F (q.1 i)) J 1 =
        ⟨fun i => q.2.chain (q.1 i), fun i => q.2.monotone_chain (q.1 i)⟩} :=
  ⟨reorder F q.1 H.val, by
    have he : chosenOrder F score H.val = q.1 := congrArg Prod.fst H.property
    have hr : historyChainSystem F H.val q.1 = q.2 := by
      have hr := congrArg Prod.snd H.property
      change historyChainSystem F H.val (chosenOrder F score H.val) = q.2 at hr
      rwa [he] at hr
    rw [historyChainSystem_reorder,hr]⟩

theorem reorderHistoryFibre_injective (score : ∀ i, {N : Subgroup (F i) // N.Normal} → ℕ)
    (q : Key F) : Function.Injective (reorderHistoryFibre F score q) := by
  intro H K h
  apply Subtype.ext
  exact reorder_injective F q.1 (congrArg Subtype.val h)

end Erdos1162.ActualNormalWordHistory
end M527

noncomputable section M560
namespace Erdos1162.CyclicBlockCoordinates

open AlgebraicNormalForm BinaryMaximalLeadingWidth BinaryPermutationGeneration
open BinaryQuadraticRigidity (attainableLabels mem_attainableLabels)
open BinaryHeadThreeTopPaths (HeadRaises topWeight topRel_refl topRel_trans topRel_weight_lt)
open BinaryHeadFourChainCertificate (exists_generic_pair_path_of_same_colour_rank_le)

variable {X I : Type} {U : Subgroup (Equiv.Perm X)} (F : CyclicBlockCoordinates U 2 I)

private theorem headRaises_iff_delete_or_shear :
    ∀ a b : Fin 16, HeadRaises a b ↔ Below b a ∨
      (a.val % 2 = 1 ∧ a.val < 8 ∧ Below b (shearTarget a)) := by
  decide +kernel

theorem exists_leading_translate_of_headRaises (e : I ≃ Fin 16)
    (htranslations : ∀ i : Fin 4, ∃ u : U, ∀ j,
      F.blockPerm u⁻¹ (e.symm j) = e.symm (translate j i))
    (hshear : ∃ u : U, ∀ j, F.blockPerm u⁻¹ (e.symm j) = e.symm (shear j))
    (v : I → ZMod 2) {a b : Fin 16} (hab : HeadRaises a b)
    (ha : IsLeadingCoordinate (ungradedCoordinates e) v a) :
    let : MulAction U I := MulAction.compHom I F.blockPerm
    ∃ w ∈ translateSpan U v, IsLeadingCoordinate (ungradedCoordinates e) w b := by
  let : MulAction U I := MulAction.compHom I F.blockPerm
  have htrans : ∀ i : Fin 4, ∃ u : U, ∀ j : Fin 16,
      u⁻¹ • e.symm j = e.symm (translate j i) := htranslations
  rcases (headRaises_iff_delete_or_shear a b).mp hab with hbelow | ⟨hodd, hsmall, hbelow⟩
  · exact exists_leading_translate_of_below e htrans v a b hbelow ha
  · obtain ⟨u, hu⟩ := hshear
    let w := shift u v - v
    have hw : w ∈ translateSpan U v := shift_sub_mem_translateSpan U v u (mem_translateSpan_self U v)
    have hlead := F.top_hasLeading_shift_sub_extra e u hu v a ha hodd hsmall
    obtain ⟨w', hw', hlead'⟩ := exists_leading_translate_of_below e htrans w _ b hbelow hlead
    have hspan : translateSpan U w ≤ translateSpan U v := by
      apply Submodule.span_le.mpr
      rintro _ ⟨g, rfl⟩
      have hd := shift_sub_mem_translateSpan U v g hw
      change shift g w ∈ translateSpan U v
      simpa only [sub_add_cancel] using (translateSpan U v).add_mem hd hw
    exact ⟨w', hspan hw', hlead'⟩

private theorem exists_unrelatedTriple_of_not_generated_two {G Y : Type*}
    [Group G] [MulAction G Y]
    (W : Submodule (ZMod 2) (Y → ZMod 2)) (hW : Stable G W)
    (C : (Y → ZMod 2) →ₗ[ZMod 2] (Fin 16 → ZMod 2)) (hC : Function.Injective C)
    (hstep : ∀ (v : W) (a b : Fin 16), HeadRaises a b → IsLeadingCoordinate C v.val a →
      ∃ w ∈ translateSpan G v.val, IsLeadingCoordinate C w b)
    (hgen : ¬ Generated G W 2) :
    ∃ t : Fin 36, ∀ k, ∃ v : W, IsLeadingCoordinate C v.val (unrelatedTriple t k) := by
  classical
  let s := attainableLabels C W
  let covers (v : W) (a : Fin 16) :=
    ∃ w ∈ translateSpan G v.val, IsLeadingCoordinate C w a
  let remaining (v w : W) := s.filter fun a => ¬ covers v a ∧ ¬ covers w a

  have hremaining (v w : W) : (remaining v w).Nonempty := by
    by_contra hempty
    apply hgen
    apply generated_of_leading_seeds G W hW C hC (![v, w] : Fin 2 → W)
    intro z hz a ha
    by_cases hv : covers v a
    · exact ⟨0, hv⟩
    by_cases hw : covers w a
    · exact ⟨1, hw⟩
    have hs : a ∈ s := (mem_attainableLabels C W a).mpr ⟨⟨z, hz⟩, ha⟩
    exact (hempty ⟨a, Finset.mem_filter.mpr ⟨hs, hv, hw⟩⟩).elim
  have hincomp {a b : Fin 16} {v : W} (hv : IsLeadingCoordinate C v.val a)
      (hb : ¬ covers v b) (hweight : topWeight b ≤ topWeight a) :
      IncompRel HeadRaises a b := by
    have hab : ¬ HeadRaises a b := fun h => hb (hstep v a b h hv)
    have hne : a ≠ b := fun h => hab (h ▸ topRel_refl a)
    exact ⟨hab, fun h => (not_lt_of_ge hweight) (topRel_weight_lt b a h hne)⟩

  obtain ⟨a₀, ha₀⟩ := hremaining 0 0
  have hs : s.Nonempty := ⟨a₀, (Finset.mem_filter.mp ha₀).1⟩
  obtain ⟨a, ha, hamax⟩ := s.exists_max_image topWeight hs
  obtain ⟨v, hv⟩ := (mem_attainableLabels C W a).mp ha
  obtain ⟨b, hb, hbmax⟩ := (remaining v v).exists_max_image topWeight (hremaining v v)
  obtain ⟨hbs, hbv, _⟩ := Finset.mem_filter.mp hb
  obtain ⟨w, hw⟩ := (mem_attainableLabels C W b).mp hbs
  obtain ⟨c, hc⟩ := hremaining v w
  obtain ⟨hcs, hcv, hcw⟩ := Finset.mem_filter.mp hc
  have hab := hincomp hv hbv (hamax b hbs)
  have hac := hincomp hv hcv (hamax c hcs)
  have hbc := hincomp hw hcw (hbmax c (Finset.mem_filter.mpr ⟨hcs, hcv, hcv⟩))
  have hne {x y : Fin 16} (h : IncompRel HeadRaises x y) : x ≠ y :=
    fun he => h.1 (he ▸ topRel_refl x)
  let labels : Finset (Fin 16) := {a, b, c}
  have hcard : 3 ≤ labels.card := by
    simp [labels, hne hab, hne hac, hne hbc]
  have hanti : IsAntichain HeadRaises (labels : Set (Fin 16)) := by
    intro x hx y hy hxy
    simp only [Finset.mem_coe, labels, Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
    all_goals
      first
      | exact (hxy rfl).elim
      | exact hab.1
      | exact hab.2
      | exact hac.1
      | exact hac.2
      | exact hbc.1
      | exact hbc.2
  obtain ⟨t, ht⟩ := exists_unrelatedTriple_mem hcard hanti
  refine ⟨t, fun k => (mem_attainableLabels C W _).mp ?_⟩
  have hk := ht k
  simp only [labels, Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with h | h | h <;> rw [h]
  exacts [ha, hbs, hcs]

theorem generated_seven_of_kernel_normalGen_ge_three [Fact (Nat.Prime 2)]
    (e : I ≃ Fin 16)
    (htranslations : ∀ i : Fin 4, ∃ u : U, ∀ j,
      F.blockPerm u⁻¹ (e.symm j) = e.symm (translate j i))
    (hshear : ∃ u : U, ∀ j, F.blockPerm u⁻¹ (e.symm j) = e.symm (shear j))
    (N : Subgroup U) [N.Normal] (hN : N ≤ F.blockKernel)
    (hgen : 3 ≤ normalGenerationNumber N)
    (M : Submodule (ZMod 2) (X → ZMod 2)) (hM : Stable U M) : Generated U M 7 := by
  let : MulAction U I := MulAction.compHom I F.blockPerm
  have htwo : ¬ Generated U (F.normalSpace N hN) 2 := by
    intro h
    have hle := F.normalGen_le_of_binary_generated N hN 2 h
    omega
  obtain ⟨t, ht⟩ := exists_unrelatedTriple_of_not_generated_two (F.normalSpace N hN)
    (F.binary_normalSpace_stable N hN) (ungradedCoordinates e) (ungradedCoordinates_injective e)
    (fun v a b hab hv => F.exists_leading_translate_of_headRaises e htranslations hshear v.val hab hv)
    htwo
  have hlifts (k : Fin 3) : ∃ u : F.blockKernel,
      IsLeadingPosition (ungradedCoordinates e (F.displacement u)) (unrelatedTriple t k) := by
    obtain ⟨⟨v, hv⟩, hlead⟩ := ht k
    change ∃ u : N, F.displacement (⟨u.val, hN u.property⟩ : F.blockKernel) = v at hv
    obtain ⟨u, rfl⟩ := hv
    exact ⟨⟨u.val, hN u.property⟩, hlead⟩
  exact F.generated_of_ranked_pair_words e (unrelatedTriple t) (chainColour t) (chainRank t)
    (fun a b hrank hcolour => exists_generic_pair_path_of_same_colour_rank_le t a b hcolour hrank)
    htranslations hshear hlifts M hM

end Erdos1162.CyclicBlockCoordinates
end M560

section M576
namespace Erdos1162

theorem bounded_nilpotent_card_of_bounded_binary
    (hBinary : ∀ T : ℕ, ∃ A : ℝ, 0 ≤ A ∧ ∀ b : ℕ,
      (Nat.card (BoundedBinaryFamily T b):ℝ) ≤
        (2:ℝ)^((b:ℝ)^2/16+A*b*Real.logb 2 (b+2))) :
    ∀ T : ℕ, ∃ A : ℝ, 0 ≤ A ∧ ∀ b : ℕ,
      (Nat.card (BoundedNilpotentFamily T b):ℝ) ≤
        (2:ℝ)^((b:ℝ)^2/16+A*b*Real.logb 2 (b+2)) := by
  intro T
  obtain ⟨A,hA,hBin⟩ := hBinary T
  obtain ⟨B,hB,hOdd⟩ := exists_card_boundedOddNilpotentFamily_le T
  exact ⟨A+B+5,by positivity,bounded_nilpotent_card_of_binary_and_odd hA hB hBin hOdd⟩

end Erdos1162
end M576

section M605
namespace Erdos1162.BoundedOrbitCount

theorem coarse_of_labelled_nilpotent_count (C : ℕ) (A : ℝ) (hA : 0 ≤ A)
    (hNil : ∀ b : ℕ, (Nat.card (NilpotentOrbitFamily C b) : ℝ) ≤
      (2 : ℝ)^((b : ℝ)^2/16 + A*b*Real.logb 2 (b+2))) (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ b : ℕ in Filter.atTop, (Nat.card (Family C b) : ℝ) ≤ (2 : ℝ)^((1/16+δ)*(b : ℝ)^2) :=
  coarse_of_nilpotent_core C _ (nilpotentGeneration C) A hA hNil δ hδ

end Erdos1162.BoundedOrbitCount
end M605
