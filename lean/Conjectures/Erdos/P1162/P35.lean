import Conjectures.Erdos.P1162.P01
import Conjectures.Erdos.P1162.P02
import Conjectures.Erdos.P1162.P04
import Conjectures.Erdos.P1162.P05
import Conjectures.Erdos.P1162.P06
import Conjectures.Erdos.P1162.P08
import Conjectures.Erdos.P1162.P09
import Conjectures.Erdos.P1162.P10
import Conjectures.Erdos.P1162.P11
import Conjectures.Erdos.P1162.P12
import Conjectures.Erdos.P1162.P13
import Conjectures.Erdos.P1162.P14
import Conjectures.Erdos.P1162.P16
import Conjectures.Erdos.P1162.P17
import Conjectures.Erdos.P1162.P22
import Conjectures.Erdos.P1162.P23
import Conjectures.Erdos.P1162.P24
import Conjectures.Erdos.P1162.P25
import Conjectures.Erdos.P1162.P27
import Conjectures.Erdos.P1162.P29
import Conjectures.Erdos.P1162.P30
import Conjectures.Erdos.P1162.P31
import Conjectures.Erdos.P1162.P32
import Conjectures.Erdos.P1162.P33
import Mathlib.Algebra.Module.ZMod
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.SetLike.Fintype
import Mathlib.FieldTheory.Finiteness
import Mathlib.GroupTheory.GroupAction.Defs
import Mathlib.GroupTheory.GroupAction.Primitive
import Mathlib.GroupTheory.Nilpotent
import Mathlib.GroupTheory.PGroup
import Mathlib.GroupTheory.QuotientGroup.Defs
import Mathlib.GroupTheory.Rank
import Mathlib.GroupTheory.Schreier
import Mathlib.Tactic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-
Adapted from plasma-ai/erdos-1162 (Apache-2.0 License).
-/

section M1080
open Equiv MulAction
open scoped Pointwise

namespace Erdos1162

open WreathProduct

local instance tripleBlockLineComparisonPrimeTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
local instance tripleBlockLineComparisonPrimeThree : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

private noncomputable def binaryScalarKernelEquiv :
    (1 : ℤˣ →* PUnit.{1}).ker ≃* Multiplicative (ZMod 2) := by
  have hcard : Nat.card (1 : ℤˣ →* PUnit.{1}).ker = 2 := by
    rw [show (1 : ℤˣ →* PUnit.{1}).ker = ⊤ by ext; simp, Subgroup.card_top,
      Nat.card_eq_fintype_card, Fintype.card_units_int]
  let : IsCyclic (1 : ℤˣ →* PUnit.{1}).ker := isCyclic_of_prime_card hcard
  exact mulEquivOfCyclicCardEq (by rw [hcard,Nat.card_congr Multiplicative.toAdd,Nat.card_zmod])

private theorem binaryScalarKernelEquiv_conj (g : ℤˣ) (k : (1 : ℤˣ →* PUnit.{1}).ker) :
    (binaryScalarKernelEquiv (MulAut.conjNormal g k)).toAdd =
      (Representation.trivial (ZMod 2) PUnit.{1} (ZMod 2)) ((1 : ℤˣ →* PUnit.{1}) g)
        (binaryScalarKernelEquiv k).toAdd := by
  have hk : MulAut.conjNormal g k = k := by
    apply Subtype.ext
    change g*k.val*g⁻¹ = k.val
    rw [mul_comm g,mul_assoc,mul_inv_cancel,mul_one]
  rw [hk]
  rfl

def TripleBlockLineCapacity (p : ℕ) [Fact p.Prime] (v t : ℕ) : Prop :=
  ∀ {A V : Type} [Group A] [Finite A] [AddCommGroup V] [Module (ZMod p) V]
    [FiniteDimensional (ZMod p) V] (H : Subgroup A) (σ : Representation (ZMod p) H V),
    H.index = v → Module.finrank (ZMod p) V ≤ 1 →
      SubrepresentationsGeneratedByAtMost (Representation.ind H.subtype σ) t

private theorem wreath_line_dual_of_index_capacity {p v t : ℕ} [Fact p.Prime]
    {A D Q I : Type} [Group A] [Finite A] [Group D] [Group Q] [MulAction Q I]
    [IsPretransitive Q I] (ρ : A →* WreathProduct D Q I)
    (τ : Representation (ZMod p) D (ZMod p)) (i : I) (htop : Function.Surjective (wreathTopHom ρ))
    (hsize : Nat.card I = v) (hcap : TripleBlockLineCapacity p v t) :
    SubrepresentationsGeneratedByAtMost (wreathCoordinateRepresentation ρ τ).dual t := by
  let H := compressionCoordinateStabilizer ρ i
  let σ := wreathCoordinateStabilizerRepresentation ρ τ i
  have hindex : H.index = v := (compressionCoordinateStabilizer_index ρ htop i).trans hsize
  have hdim : Module.finrank (ZMod p) (Module.Dual (ZMod p) (ZMod p)) ≤ 1 := by
    simpa only [Subspace.dual_finrank_eq,CommSemiring.finrank_self] using Nat.le_refl 1
  have hgen : SubrepresentationsGeneratedByAtMost (Representation.ind H.subtype σ.dual) t :=
    hcap H σ.dual hindex hdim
  exact wreath_coordinate_dual_uniform_of_induced ρ τ i htop hgen

set_option maxHeartbeats 1600000 in

theorem triple_block_quotient_maps_le_of_line_capacity {w v t₂ t₃ : ℕ}
    (U : Subgroup (Perm (Fin w))) [IsPretransitive U (Fin w)]
    {x : Fin w} {B : Set (Fin w)} (hB : IsMinimalBlock U x B)
    (hsize : Nat.card B = 3) (hblocks : Nat.card (blockSystem U B) = v)
    (hcap₂ : TripleBlockLineCapacity 2 v t₂) (hcap₃ : TripleBlockLineCapacity 3 v t₃) :
    ∃ (V : Subgroup (Perm (Fin v))) (D : ℕ), ∀ (b M₂ M₃ : ℕ) (J : Subgroup (Perm (Fin b))),
      (∀ F : Subgroup (Perm (Fin b)), F ≤ J → F.relIndex J ≤ Nat.card U →
        Nat.card (F →* Multiplicative (ZMod 2)) ≤ M₂ ∧ Nat.card (F →* Multiplicative (ZMod 3)) ≤ M₃) →
      Nat.card (OrbitQuotientMap J U) ≤ D*M₂^t₂*M₃^t₃*Nat.card (OrbitQuotientMap J V) := by
  classical
  let : Fintype (blockSystem U B) := Fintype.ofFinite _
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : IsPreprimitive (inducedGroup (stabilizer U B) B) B := hB.isPreprimitive_inducedGroup
  let e := Finite.equivFinOfCardEq hsize
  let f := e.permCongrHom.toMonoidHom.comp (inducedGroup (stabilizer U B) B).subtype
  let L := f.range
  have hf : Function.Injective f := e.permCongrHom.injective.comp Subtype.val_injective
  let φ := f.rangeRestrict
  have hφ : Function.Injective φ := fun a b h => hf (congrArg Subtype.val h)
  have hL : 3 ∣ Nat.card L := by
    rw [← Nat.card_congr (MonoidHom.ofInjective hf).toEquiv, ← hsize,
      ← index_stabilizer_of_transitive (inducedGroup (stabilizer U B) B) (⟨x,hB.mem⟩ : B)]
    exact (stabilizer (inducedGroup (stabilizer U B) B) (⟨x,hB.mem⟩ : B)).index_dvd_card
  let ρ₀ := hB.canonicalLabelling.imprimitiveEmbedding (Classical.arbitrary _)
  let ρ := (WreathProduct.map φ).comp ρ₀
  have hρ : Function.Injective ρ := by
    intro a b h
    apply hB.canonicalLabelling.imprimitiveEmbedding_injective (Classical.arbitrary _)
    apply SemidirectProduct.ext
    · funext i
      exact hφ (congrArg (fun z => z.left i) h)
    · have hright := congrArg (fun z => z.right) h
      exact hright
  let σ := Perm.sign.comp L.subtype
  let ψ : ℤˣ →* PUnit.{1} := 1
  let K₃ := ((WreathProduct.map σ).comp ρ).ker
  let R := U ⧸ K₃
  let ρ₁ := QuotientGroup.kerLift ((WreathProduct.map σ).comp ρ)
  let π₃ : U →* R := QuotientGroup.mk' K₃
  let K₂ := ((WreathProduct.map ψ).comp ρ₁).ker
  let T := R ⧸ K₂
  let π₂ : R →* T := QuotientGroup.mk' K₂
  let ρ₂ := QuotientGroup.kerLift ((WreathProduct.map ψ).comp ρ₁)
  let τ := Representation.trivial (ZMod 2) PUnit.{1} (ZMod 2)
  have htop₃ : Function.Surjective (wreathTopHom ρ₁) := by
    intro k
    obtain ⟨g,hg⟩ := toInducedGroup_surjective k
    exact ⟨π₃ g,hg⟩
  have htop₂ : Function.Surjective (wreathTopHom ρ₂) := by
    intro k
    obtain ⟨g,hg⟩ := toInducedGroup_surjective k
    exact ⟨π₂ (π₃ g),hg⟩
  have hgen₃ := wreath_line_dual_of_index_capacity ρ₁ quartetTernaryRepresentation
    (blockSystem.baseBlock U B) htop₃ hblocks hcap₃
  have hgen₂ := wreath_line_dual_of_index_capacity ρ₂ τ (blockSystem.baseBlock U B) htop₂ hblocks hcap₂
  let e₃ := (MulEquiv.subgroupCongr (QuotientGroup.ker_mk' K₃)).trans
    (elementaryWreathKernelEquiv ρ σ (quartetTernaryKernelEquiv L hL)
      quartetTernaryRepresentation (quartetTernaryKernelEquiv_conj L hL) hρ)
  let e₂ := (MulEquiv.subgroupCongr (QuotientGroup.ker_mk' K₂)).trans
    (elementaryWreathKernelEquiv ρ₁ ψ binaryScalarKernelEquiv τ
      binaryScalarKernelEquiv_conj (QuotientGroup.kerLift_injective ((WreathProduct.map σ).comp ρ)))
  let : IsMulCommutative π₃.ker := isMulCommutative_iff.mpr fun a b =>
    e₃.injective ((map_mul e₃ a b).trans ((mul_comm _ _).trans (map_mul e₃ b a).symm))
  let : IsMulCommutative π₂.ker := isMulCommutative_iff.mpr fun a b =>
    e₂.injective ((map_mul e₂ a b).trans ((mul_comm _ _).trans (map_mul e₂ b a).symm))
  have hsep₃ := elementary_wreath_separates_of_ambient_dual ρ σ (quartetTernaryKernelEquiv L hL)
    quartetTernaryRepresentation (quartetTernaryKernelEquiv_conj L hL) hρ hgen₃
  have hsep₂ := elementary_wreath_separates_of_ambient_dual ρ₁ ψ binaryScalarKernelEquiv τ
    binaryScalarKernelEquiv_conj (QuotientGroup.kerLift_injective ((WreathProduct.map σ).comp ρ))
    hgen₂
  let eTop := Finite.equivFinOfCardEq hblocks
  let l := eTop.permCongrHom.toMonoidHom.comp
    ((inducedGroup U (blockSystem U B)).subtype.comp (wreathTopHom ρ₂))
  have hl : Function.Injective l := by
    intro a b h
    apply QuotientGroup.kerLift_injective ((WreathProduct.map ψ).comp ρ₁)
    apply SemidirectProduct.ext
    · funext i
      exact Subsingleton.elim _ _
    · apply Subtype.ext
      exact eTop.permCongrHom.injective h
  let D₃ := Nat.card (OrbitFibre.InvariantKernelSubgroups π₃) * Nat.card π₃.ker ^ Group.rank R
  let D₂ := Nat.card (OrbitFibre.InvariantKernelSubgroups π₂) * Nat.card π₂.ker ^ Group.rank T
  let d := Nat.card U
  refine ⟨l.range,D₃*D₂,fun b M₂ M₃ J hcap => ?_⟩
  have hR : Nat.card R ≤ d :=
    Nat.card_le_card_of_surjective π₃ (QuotientGroup.mk'_surjective K₃)
  have hT : Nat.card T ≤ d :=
    (Nat.card_le_card_of_surjective π₂ (QuotientGroup.mk'_surjective K₂)).trans hR
  have h₃ := quotient_maps_le_of_exterior_character_bound π₃ (QuotientGroup.mk'_surjective K₃)
    J hsep₃ (M := M₃) (fun F => by
      obtain ⟨hle,hi⟩ := exteriorKernel_index_le F
      exact (hcap _ hle (hi.trans hR)).2)
  have h₂ := quotient_maps_le_of_exterior_character_bound π₂ (QuotientGroup.mk'_surjective K₂)
    J hsep₂ (M := M₂) (fun F => by
      obtain ⟨hle,hi⟩ := exteriorKernel_index_le F
      exact (hcap _ hle (hi.trans hT)).1)
  rw [orbit_quotient_maps_congr J (MonoidHom.ofInjective hl)] at h₂
  change _ ≤ D₃*M₃^t₃*Nat.card (OrbitQuotientMap J R) at h₃
  change _ ≤ D₂*M₂^t₂*Nat.card (OrbitQuotientMap J l.range) at h₂
  exact (h₃.trans (Nat.mul_le_mul_left _ h₂)).trans_eq (by ac_rfl)

theorem triple_block_joint_character_weight {w v t₂ t₃ D : ℕ}
    (U : Subgroup (Perm (Fin w))) (V : Subgroup (Perm (Fin v)))
    (ht : t₃ ≤ t₂) (β : ℝ)
    (hcomp : ∀ (b M₂ M₃ : ℕ) (J : Subgroup (Perm (Fin b))),
      (∀ F : Subgroup (Perm (Fin b)), F ≤ J → F.relIndex J ≤ Nat.card U →
        Nat.card (F →* Multiplicative (ZMod 2)) ≤ M₂ ∧ Nat.card (F →* Multiplicative (ZMod 3)) ≤ M₃) →
      Nat.card (OrbitQuotientMap J U) ≤ D*M₂^t₂*M₃^t₃*Nat.card (OrbitQuotientMap J V)) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (b : ℕ) (J : Subgroup (Perm (Fin b))),
      (∀ F : Subgroup (Perm (Fin b)), F ≤ J → F.relIndex J ≤ Nat.card U →
        (Nat.card (F →* Multiplicative (ZMod 2)):ℝ) ≤ (2:ℝ)^(β*b)) →
      (Nat.card (OrbitQuotientMap J U):ℝ) ≤
        A*(2:ℝ)^((β*((t₂-t₃:ℕ):ℝ)+(8/15:ℝ)*t₃)*b)*Nat.card (OrbitQuotientMap J V) := by
  let d := Nat.card U
  let C : ℕ := 2^d*3^d
  let k := t₂-t₃
  have hk : t₂ = k+t₃ := (Nat.sub_add_cancel ht).symm
  refine ⟨(D:ℝ)*(C:ℝ)^t₃,by positivity,fun b J hCold => ?_⟩
  obtain ⟨M₂,M₃,A₂,A₃,hchar,hM₂,hM₃,_,_,hjoint⟩ :=
    exists_bounded_index_joint_character_budget J d Nat.card_pos
  let q : ℝ := (2:ℝ)^(β*b)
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
  have hcost : (L:ℝ)^t₂*(M₃:ℝ)^t₃ ≤ (C:ℝ)^t₃*
      (2:ℝ)^((β*((t₂-t₃:ℕ):ℝ)+(8/15:ℝ)*t₃)*b) := by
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
        dsimp only [k]
        ring
  have hreal : (Nat.card (OrbitQuotientMap J U):ℝ) ≤
      (D:ℝ)*(L:ℝ)^t₂*(M₃:ℝ)^t₃*Nat.card (OrbitQuotientMap J V) := by
    exact_mod_cast hcomp b L M₃ J hcap
  rw [mul_assoc (D:ℝ) ((L:ℝ)^t₂) ((M₃:ℝ)^t₃)] at hreal
  have hscaled := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcost (Nat.cast_nonneg D))
    (Nat.cast_nonneg (Nat.card (OrbitQuotientMap J V)) : 0 ≤ (Nat.card (OrbitQuotientMap J V):ℝ))
  exact hreal.trans (by simpa only [mul_assoc] using hscaled)

theorem permutation_binary_character_slope {b : ℕ} (F : Subgroup (Perm (Fin b))) :
    (Nat.card (F →* Multiplicative (ZMod 2)):ℝ) ≤ (2:ℝ)^((1/2:ℝ)*b) := by
  have hh := permutation_prime_character_card_le (by decide : Nat.Prime 2) F
  apply (show _ ≤ (2:ℝ)^(b/2:ℕ) by exact_mod_cast hh).trans
  rw [← Real.rpow_natCast]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  have hb : 2*(b/2) ≤ b := by omega
  have hr : (2:ℝ)*((b/2:ℕ):ℝ) ≤ b := by exact_mod_cast hb
  linarith only [hr]

end Erdos1162
end M1080

section M69
open Equiv Filter MulAction

namespace Erdos1162

theorem semisimple_cover_strict_recurrence
    {w v : ℕ} (U : Subgroup (Perm (Fin w))) (M : Subgroup U) [M.Normal]
    (D : DirectPowerDecomposition M) (C : Subgroup (Perm (Fin v)))
    (p : C →* U ⧸ M) (hp : Function.Surjective p) (hv : v < 2*(w/2))
    (hcoarse : ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop,
      (Nat.card (Subgroup (Perm (Fin n))):ℝ) ≤ (2:ℝ)^((1/16+δ)*(n:ℝ)^2)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ b : ℕ in atTop,
      subgroupFamilyRatio (b+w) (fun H => ∃ u, InducesLocalAction H u U) ≤
        K*(2:ℝ)^(-(1/64:ℝ)*b)*
          ((Nat.card (Subgroup (Perm (Fin b))):ℝ)/subgroupCountBenchmark b) := by
  let B := semisimpleCoverWeight (U ⧸ M) D 0
  have hgap : (0:ℝ)+(v:ℝ)/8 < ((w/2:ℕ):ℝ)/4 := by
    have h : (v:ℝ) < 2*((w/2:ℕ):ℝ) := by exact_mod_cast hv
    linarith
  have hmargin : (1/64:ℝ) ≤ (((w/2:ℕ):ℝ)/4-0-(v:ℝ)/8)/6 := by
    have h : (v:ℝ)+1 ≤ 2*((w/2:ℕ):ℝ) := by exact_mod_cast hv
    linarith
  have hweight : ∀ b : ℕ, ∀ J : Subgroup (Perm (Fin b)),
      (Nat.card (OrbitQuotientMap J U):ℝ) ≤
        (B:ℝ)*((b+1:ℕ):ℝ)^(2*D.n)*(2:ℝ)^((0:ℝ)*b)*
          Nat.card (OrbitQuotientMap J C) := by
    intro b J
    have h := orbitQuotientMap_le_semisimple_cover J M D C p hp
    rw [zero_mul,Real.rpow_zero,mul_one]
    exact_mod_cast (by
      simpa only [B,semisimpleCoverWeight,Nat.zero_add,one_pow,mul_one] using h :
      Nat.card (OrbitQuotientMap J U) ≤ B*(b+1)^(2*D.n)*Nat.card (OrbitQuotientMap J C))
  obtain ⟨K,hK,hrow⟩ := strict_width_quotient_comparison_recurrence w v (2*D.n) U C
    B 0 (by positivity) hgap (Eventually.of_forall hweight) hcoarse
  refine ⟨K,hK,hrow.mono fun b hb => hb.trans ?_⟩
  apply mul_le_mul_of_nonneg_right _
    (div_nonneg (Nat.cast_nonneg _) (subgroupCountBenchmark_pos b).le)
  apply mul_le_mul_of_nonneg_left _ hK
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  linarith only [mul_le_mul_of_nonneg_right hmargin (Nat.cast_nonneg (α := ℝ) b)]

theorem even_primitive_nonabelian_minimal_normal_recurrence
    {w : ℕ} (hw : 0 < w) (he : Even w) (U : Subgroup (Perm (Fin w)))
    (hU : IsPreprimitive U (Fin w)) (M : Subgroup U) [M.Normal]
    (hmin : ∀ K : Subgroup U, K.Normal → K ≤ M → K = ⊥ ∨ K = M)
    (hnc : ¬ IsMulCommutative M)
    (hcoarse : ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop,
      (Nat.card (Subgroup (Perm (Fin n))):ℝ) ≤ (2:ℝ)^((1/16+δ)*(n:ℝ)^2)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ b : ℕ in atTop,
      subgroupFamilyRatio (b+w) (fun H => ∃ u, InducesLocalAction H u U) ≤
        K*(2:ℝ)^(-(1/64:ℝ)*b)*
          ((Nat.card (Subgroup (Perm (Fin b))):ℝ)/subgroupCountBenchmark b) := by
  obtain ⟨D,C,p,hp,_⟩ := primitive_nonabelian_minimal_normal_cover hw U hU M hmin hnc
  obtain ⟨k,hk⟩ := he
  exact semisimple_cover_strict_recurrence U M D C p hp (by omega) hcoarse

theorem two_transitive_minimal_normal_recurrence
    {w : ℕ} (hw : 2 ≤ w) (U : Subgroup (Perm (Fin w))) (M : Subgroup U) [M.Normal]
    (hmin : ∀ K : Subgroup U, K.Normal → K ≤ M → K = ⊥ ∨ K = M)
    (hnc : ¬ IsMulCommutative M) (hM : IsMultiplyPretransitive M (Fin w) 2)
    (hcoarse : ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop,
      (Nat.card (Subgroup (Perm (Fin n))):ℝ) ≤ (2:ℝ)^((1/16+δ)*(n:ℝ)^2)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ b : ℕ in atTop,
      subgroupFamilyRatio (b+w) (fun H => ∃ u, InducesLocalAction H u U) ≤
        K*(2:ℝ)^(-(1/64:ℝ)*b)*
          ((Nat.card (Subgroup (Perm (Fin b))):ℝ)/subgroupCountBenchmark b) := by
  obtain ⟨D⟩ := nonempty_directPowerDecomposition_of_minimal M hnc hmin
  obtain ⟨C,p,hp⟩ := quotient_has_two_transitive_comparator hw U M hM
  exact semisimple_cover_strict_recurrence U M D C p hp (by omega) hcoarse

theorem primitive_minimal_normal_sylow_pair_recurrence
    {w p : ℕ} (hw : 2 ≤ w) (hp : p.Prime)
    (U : Subgroup (Perm (Fin w))) (M : Subgroup U) [M.Normal]
    (hU : IsPreprimitive U (Fin w)) (hproper : U ≠ ⊤)
    (hmin : ∀ K : Subgroup U, K.Normal → K ≤ M → K = ⊥ ∨ K = M)
    (hnc : ¬ IsMulCommutative M) (hQ : IsPGroup p (U ⧸ M)) (hpair : ¬ p ∣ w.choose 2)
    (hcoarse : ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop,
      (Nat.card (Subgroup (Perm (Fin n))):ℝ) ≤ (2:ℝ)^((1/16+δ)*(n:ℝ)^2)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ b : ℕ in atTop,
      subgroupFamilyRatio (b+w) (fun H => ∃ u, InducesLocalAction H u U) ≤
        K*(2:ℝ)^(-(1/64:ℝ)*b)*
          ((Nat.card (Subgroup (Perm (Fin b))):ℝ)/subgroupCountBenchmark b) := by
  obtain ⟨D⟩ := nonempty_directPowerDecomposition_of_minimal M hnc hmin
  obtain ⟨C,f,hf⟩ := quotient_has_sylow_pair_comparator hp U M hU hproper hQ hpair
  exact semisimple_cover_strict_recurrence U M D C f hf (by omega) hcoarse

end Erdos1162
end M69

section M102
open Equiv Filter
open scoped BigOperators Topology

namespace Erdos1162

def HasTransitiveOrbitWith {n : ℕ} (w : ℕ) (P : Subgroup (Perm (Fin w)) → Prop)
    (H : Subgroup (Perm (Fin n))) : Prop :=
  ∃ U : Subgroup (Perm (Fin w)), (MulAction.IsPretransitive U (Fin w) ∧ P U) ∧
    ∃ u, InducesLocalAction H u U

theorem large_width_recurrence
    (P : (n w : ℕ) → Subgroup (Perm (Fin n)) → Prop) (v : ℕ → ℕ) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ᶠ w : ℕ in atTop, v w < w ∧ ∀ b : ℕ,
      subgroupFamilyRatio (b+w) (P (b+w) w) ≤
        C*(2:ℝ)^(-(w:ℝ)*(b+w)/256)*subgroupFamilyRatio (b+v w) (fun _ => True)) :
    ∃ W : ℕ, ∀ᶠ n : ℕ in atTop, subgroupFamilyRatio n (fun H => ∃ w ∈ Finset.Icc W n, P n w H) ≤
      C*(2:ℝ)^(-(n:ℝ)/256)/n * ∑ m ∈ Finset.range n, subgroupFamilyRatio m (fun _ => True) := by
  classical
  obtain ⟨W₀,h₀⟩ := eventually_atTop.mp h
  let W := max W₀ 2
  have hW : 2 ≤ W := le_max_right ..
  have hlim : Tendsto (fun n : ℕ => (n:ℝ)^2*(2:ℝ)^(-(n:ℝ)/256)) atTop (𝓝 0) := by
    have ht := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 2
      (Real.log 2/256) (by positivity)).comp tendsto_natCast_atTop_atTop
    convert ht using 1
    funext n
    simp only [Function.comp_apply,Real.rpow_two]
    rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2)]
    congr 2
    ring
  refine ⟨W, ?_⟩
  filter_upwards [hlim.eventually_lt_const (by norm_num : (0:ℝ)<1),
    eventually_ge_atTop 1] with n hdec hpos
  let X := {H : Subgroup (Perm (Fin n)) // ∃ w ∈ Finset.Icc W n, P n w H}
  let A (b : Fin n) := {H : Subgroup (Perm (Fin n)) // W ≤ n-b.val ∧ P n (n-b.val) H}
  let mark (H : X) : Σ b : Fin n, A b := by
    let w := H.property.choose
    have hw : w ∈ Finset.Icc W n := H.property.choose_spec.1
    have hl := (Finset.mem_Icc.mp hw).1
    have hu := (Finset.mem_Icc.mp hw).2
    have hp : P n w H.val := H.property.choose_spec.2
    exact ⟨⟨n-w,by omega⟩,H.val,by simpa only [Nat.sub_sub_self hu] using And.intro hl hp⟩
  have hi : Function.Injective mark := fun _ _ h =>
    Subtype.ext (congrArg (fun x : Σ b : Fin n, A b => x.2.val) h)
  have hcard : (Nat.card X:ℝ) ≤ ∑ b : Fin n, (Nat.card (A b):ℝ) := by
    have ht := Nat.card_le_card_of_injective mark hi
    rw [Nat.card_sigma] at ht
    exact_mod_cast ht
  let S := ∑ m ∈ Finset.range n, subgroupFamilyRatio m (fun _ => True)
  have hS : 0 ≤ S := Finset.sum_nonneg (fun _ _ => familyRatio_nonneg ..)
  let coeff := C*(2:ℝ)^(-(n:ℝ)/256)/(n:ℝ)^2
  have hcoeff : 0 ≤ coeff := by dsimp [coeff]; positivity
  have hn : (0:ℝ) < n := by exact_mod_cast (show 0<n by omega)
  have hrow (b : Fin n) : (Nat.card (A b):ℝ)/subgroupCountBenchmark n ≤ coeff*S := by
    let w := n-b.val
    have he : b.val+w = n := Nat.add_sub_of_le b.isLt.le
    by_cases hw : W ≤ w
    · have htwo := hW.trans hw
      obtain ⟨hv,hb⟩ := h₀ w ((le_max_left ..).trans hw)
      have hm : b.val+v w < n := by omega
      have hsum : subgroupFamilyRatio (b.val+v w) (fun _ => True) ≤ S :=
        Finset.single_le_sum (f := fun m => subgroupFamilyRatio m (fun _ => True))
          (fun i _ => familyRatio_nonneg i _) (Finset.mem_range.mpr hm)
      have hexp : (2:ℝ)^(-(w:ℝ)*n/256) ≤ (2:ℝ)^(-(n:ℝ)/256)/(n:ℝ)^2 := by
        have htwo' : (2:ℝ) ≤ w := by exact_mod_cast htwo
        have hdec' : (2:ℝ)^(-(n:ℝ)/256) ≤ 1/(n:ℝ)^2 := by
          apply (le_div_iff₀ (by positivity)).mpr
          rw [mul_comm]
          exact hdec.le
        calc
          _ ≤ (2:ℝ)^(-(n:ℝ)/256+ -(n:ℝ)/256) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num)
              (by nlinarith only [mul_le_mul_of_nonneg_right htwo' hn.le])
          _ ≤ _ := by
            rw [Real.rpow_add (by norm_num : (0:ℝ)<2)]
            have h := mul_le_mul_of_nonneg_left hdec'
              (show (0:ℝ) ≤ (2:ℝ)^(-(n:ℝ)/256) by positivity)
            simpa only [← mul_div_assoc,mul_one] using h
      have hcoef' : C*(2:ℝ)^(-(w:ℝ)*n/256) ≤ coeff := by
        simpa only [coeff,mul_div_assoc] using mul_le_mul_of_nonneg_left hexp hC
      have hbase := hb b.val
      rw [he,show (b.val:ℝ)+w = n by exact_mod_cast he] at hbase
      change subgroupFamilyRatio n (fun H => W ≤ w ∧ P n w H) ≤ _
      exact (familyRatio_mono n (fun _ h => h.2)).trans
        (hbase.trans (mul_le_mul hcoef' hsum (familyRatio_nonneg ..) hcoeff))
    · let : IsEmpty (A b) := ⟨fun x => hw x.property.1⟩
      rw [Nat.card_of_isEmpty,Nat.cast_zero,zero_div]
      exact mul_nonneg hcoeff hS
  rw [subgroupFamilyRatio]
  apply (div_le_div_of_nonneg_right hcard (subgroupCountBenchmark_pos _).le).trans
  rw [Finset.sum_div]
  apply (Finset.sum_le_sum (fun b _ => hrow b)).trans_eq
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  dsimp only [coeff,S]
  field_simp

def LargeTransitiveComparisonFor (P : (w : ℕ) → Subgroup (Perm (Fin w)) → Prop) : Prop :=
  ∀ᶠ w : ℕ in atTop, ∀ (b : ℕ) (U : Subgroup (Perm (Fin w))),
    MulAction.IsPretransitive U (Fin w) → P w U →
    ∃ L : Subgroup (Perm (Fin (w/2))), ∀ J : Subgroup (Perm (Fin b)),
      Nat.card (OrbitQuotientMap J U) ≤ 2^(w*(b+w)/1024) * Nat.card (OrbitQuotientMap J L)

theorem transitive_orbit_recurrence_for (P : (w : ℕ) → Subgroup (Perm (Fin w)) → Prop)
    (hcount : HasSubquadraticExponent (fun w =>
      Nat.card {U : Subgroup (Perm (Fin w)) // MulAction.IsPretransitive U (Fin w) ∧ P w U}))
    (hcomp : LargeTransitiveComparisonFor P) :
    ∃ W : ℕ, ∀ᶠ n : ℕ in atTop,
      subgroupFamilyRatio n (fun H => ∃ w ∈ Finset.Icc W n, HasTransitiveOrbitWith w (P w) H) ≤
        (2:ℝ)^(-(n:ℝ)/256)/n * ∑ m ∈ Finset.range n, subgroupFamilyRatio m (fun _ => True) := by
  classical
  obtain ⟨B,_,hB⟩ := hcount (1/2048) (by norm_num)
  obtain ⟨k,hk⟩ := exists_nat_ge B
  simpa only [one_mul] using large_width_recurrence
    (fun _ w => HasTransitiveOrbitWith w (P w)) (fun w => w/2) (C := 1) (by norm_num) (by
      filter_upwards [large_width_marked_count_ratio,hcomp,eventually_ge_atTop (2048*(k+1))] with w hrow hc hw
      refine ⟨by omega,fun b => ?_⟩
      let A := Finset.univ.filter
        (fun U : Subgroup (Perm (Fin w)) => MulAction.IsPretransitive U (Fin w) ∧ P w U)
      let D := 2^(w*(b+w)/1024)
      have ha : A.card = Nat.card {U : Subgroup (Perm (Fin w)) //
          MulAction.IsPretransitive U (Fin w) ∧ P w U} := by
        rw [Nat.card_eq_fintype_card,Fintype.card_subtype]
      have hB' : B ≤ (2:ℝ)^((w:ℝ)^2/2048) := by
        have hpow : (k:ℝ) ≤ (2:ℝ)^k := by exact_mod_cast k.lt_two_pow_self.le
        apply (hk.trans hpow).trans
        rw [← Real.rpow_natCast]
        apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
        have hl : (2048:ℝ)*(k+1) ≤ w := by exact_mod_cast hw
        have hw' : 1 ≤ (w:ℝ) := by exact_mod_cast (show 1 ≤ w by omega)
        nlinarith only [hl,mul_le_mul_of_nonneg_left hw' (Nat.cast_nonneg (α := ℝ) w)]
      have hA : (A.card:ℝ) ≤ (2:ℝ)^((w:ℝ)*(b+w)/1024) := by
        rw [ha]
        apply (hB w).trans ((mul_le_mul_of_nonneg_right hB' (by positivity)).trans ?_)
        rw [← Real.rpow_add (by norm_num : (0:ℝ)<2)]
        apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
        nlinarith only [mul_nonneg (Nat.cast_nonneg (α := ℝ) b) (Nat.cast_nonneg (α := ℝ) w)]
      have hD : (D:ℝ) ≤ (2:ℝ)^((w:ℝ)*(b+w)/1024) := by
        dsimp only [D]
        rw [Nat.cast_pow,Nat.cast_ofNat,← Real.rpow_natCast (2:ℝ) (w*(b+w)/1024)]
        apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
        apply (le_div_iff₀ (by norm_num : (0:ℝ)<1024)).mpr
        exact_mod_cast Nat.div_mul_le_self (w*(b+w)) 1024
      have hcost : ((A.card*D : ℕ):ℝ) ≤ (2:ℝ)^((w:ℝ)*(b+w)/512) := by
        rw [Nat.cast_mul]
        apply (mul_le_mul hA hD (Nat.cast_nonneg _) (by positivity)).trans_eq
        rw [← Real.rpow_add (by norm_num : (0:ℝ)<2)]
        congr 1
        ring
      have hcompare (U : Subgroup (Perm (Fin w))) (hU : U ∈ A) := by
        have hu := (Finset.mem_filter.mp hU).2
        exact hc b U hu.1 hu.2
      have hr := hrow b (w/2) (A.card*D)
        {H : Subgroup (Perm (Fin (b+w))) // HasLocalActionIn A H}
        (by omega) hcost (card_compared_local_actions_le A hcompare)
      simpa only [one_mul,subgroupFamilyRatio,HasTransitiveOrbitWith,HasLocalActionIn,
        A,Finset.mem_filter,Finset.mem_univ,true_and] using hr)

theorem transitive_orbit_recurrence_of_comparison
    (hcount : HasSubquadraticExponent (fun w => Nat.card (transitiveSubgroups w)))
    (hcomp : LargeTransitiveComparisonFor (fun _ _ => True)) :
    ∃ W : ℕ, ∀ᶠ n : ℕ in atTop,
      subgroupFamilyRatio n (fun H => ∃ w ∈ Finset.Icc W n, HasTransitiveOrbit w H) ≤
        (2:ℝ)^(-(n:ℝ)/256)/n * ∑ m ∈ Finset.range n, subgroupFamilyRatio m (fun _ => True) := by
  simpa only [HasTransitiveOrbitWith,HasTransitiveOrbit,and_true] using
    transitive_orbit_recurrence_for (fun _ _ => True)
      (by simpa only [transitiveSubgroups,Set.coe_ofPred,and_true] using hcount) hcomp

theorem transitive_orbit_recurrence_of_primitive_and_imprimitive
    (Wp Wi : ℕ) (Cp Ci : ℝ)
    (hp : ∀ᶠ n : ℕ in atTop, subgroupFamilyRatio n (fun H => ∃ w ∈ Finset.Icc Wp n,
      HasTransitiveOrbitWith w (fun U => MulAction.IsPreprimitive U (Fin w)) H) ≤
        Cp*(2:ℝ)^(-(n:ℝ)/256)/n * ∑ m ∈ Finset.range n, subgroupFamilyRatio m (fun _ => True))
    (hi : ∀ᶠ n : ℕ in atTop, subgroupFamilyRatio n (fun H => ∃ w ∈ Finset.Icc Wi n,
      HasTransitiveOrbitWith w (fun U => ¬MulAction.IsPreprimitive U (Fin w)) H) ≤
        Ci*(2:ℝ)^(-(n:ℝ)/256)/n * ∑ m ∈ Finset.range n, subgroupFamilyRatio m (fun _ => True)) :
    ∀ᶠ n : ℕ in atTop,
      subgroupFamilyRatio n (fun H => ∃ w ∈ Finset.Icc (max Wp Wi) n, HasTransitiveOrbit w H) ≤
        (Cp+Ci)*(2:ℝ)^(-(n:ℝ)/256)/n * ∑ m ∈ Finset.range n, subgroupFamilyRatio m (fun _ => True) := by
  classical
  filter_upwards [hp,hi] with n hpn hin
  let P (H : Subgroup (Perm (Fin n))) : Prop := ∃ w ∈ Finset.Icc Wp n,
    HasTransitiveOrbitWith w (fun U => MulAction.IsPreprimitive U (Fin w)) H
  let Q (H : Subgroup (Perm (Fin n))) : Prop := ∃ w ∈ Finset.Icc Wi n,
    HasTransitiveOrbitWith w (fun U => ¬MulAction.IsPreprimitive U (Fin w)) H
  have hle : subgroupFamilyRatio n (fun H => ∃ w ∈ Finset.Icc (max Wp Wi) n,
      HasTransitiveOrbit w H) ≤ subgroupFamilyRatio n (fun H => P H ∨ Q H) := by
    apply familyRatio_mono
    rintro H ⟨w,hw,U,ht,u,hu⟩
    obtain ⟨hlo,hhi⟩ := Finset.mem_Icc.mp hw
    by_cases ha : MulAction.IsPreprimitive U (Fin w)
    · exact Or.inl ⟨w,Finset.mem_Icc.mpr ⟨(le_max_left ..).trans hlo,hhi⟩,U,⟨ht,ha⟩,u,hu⟩
    · exact Or.inr ⟨w,Finset.mem_Icc.mpr ⟨(le_max_right ..).trans hlo,hhi⟩,U,⟨ht,ha⟩,u,hu⟩
  apply hle.trans
  rw [← familyRatio_split n (fun H => P H ∨ Q H) P]
  apply (add_le_add ((familyRatio_mono n (fun _ h => h.2)).trans hpn)
    ((familyRatio_mono n (fun _ h => h.1.resolve_left h.2)).trans hin)).trans_eq
  ring

end Erdos1162
end M102

section M135
open Equiv Filter
open scoped BigOperators

namespace Erdos1162

private theorem comparison_extra_placement_le {w v : ℕ} (hv : v ≤ w) (η : ℝ) (hη : 0 ≤ η) :
    ∀ᶠ b : ℕ in atTop,
      ((b+w).descFactorial w:ℝ)*(2:ℝ)^(η*b) ≤
        ((b+w).descFactorial (w-v):ℝ)*((w+1:ℕ):ℝ)^v*(2:ℝ)^((η+1/32)*((b+v:ℕ):ℝ)) := by
  filter_upwards [eventually_shifted_pow_le_mul_two_rpow w v
    (c := 1/32) (by norm_num)] with b hpoly
  replace hpoly : ((b+w:ℕ):ℝ)^v*(2:ℝ)^(-(1/32:ℝ)*b) ≤
      ((w+1:ℕ):ℝ)^v*(2:ℝ)^(-((1/32:ℝ)/2)*b) := by
    have h := mul_le_mul_of_nonneg_right hpoly (by positivity : (0:ℝ) ≤ (2:ℝ)^(-(1/32:ℝ)*b))
    rwa [mul_assoc,← Real.rpow_add (by norm_num),
      show (1/32:ℝ)*b/2+-(1/32)*b = -((1/32)/2)*b by ring] at h
  have hdesc : ((b+v).descFactorial v:ℝ) ≤ ((b+w:ℕ):ℝ)^v := by
    exact_mod_cast (Nat.descFactorial_le_pow (b+v) v).trans
      (Nat.pow_le_pow_left (Nat.add_le_add_left hv b) v)
  have hscale : (2:ℝ)^(-((1/32:ℝ)/2)*b) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
      (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (Nat.cast_nonneg b))
  have hplacement : ((b+v).descFactorial v:ℝ)*(2:ℝ)^(-(1/32:ℝ)*b) ≤ ((w+1:ℕ):ℝ)^v := by
    apply (mul_le_mul_of_nonneg_right hdesc (by positivity)).trans
    apply hpoly.trans
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hscale (by positivity : 0 ≤ ((w+1:ℕ):ℝ)^v)
  have hfactor := Nat.descFactorial_mul_descFactorial (n := b+w) (Nat.sub_le w v)
  rw [show b+w-(w-v) = b+v by omega, show w-(w-v) = v by omega] at hfactor
  have hshift : (2:ℝ)^((η+1/32)*b) ≤ (2:ℝ)^((η+1/32)*((b+v:ℕ):ℝ)) := by
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.le_add_right b v) (by positivity)
  have hsplit : (2:ℝ)^(η*b) = (2:ℝ)^(-(1/32:ℝ)*b)*(2:ℝ)^((η+1/32)*b) := by
    rw [← Real.rpow_add (by norm_num : (0:ℝ) < 2)]
    congr 1
    ring
  calc
    _ = ((b+w).descFactorial (w-v):ℝ)*
        (((b+v).descFactorial v:ℝ)*(2:ℝ)^(-(1/32:ℝ)*b))*(2:ℝ)^((η+1/32)*b) := by
      rw [← hfactor,Nat.cast_mul,hsplit]
      ac_rfl
    _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left hplacement (by positivity))
      hshift (by positivity) (by positivity)

theorem binary_character_cold_marked_row {w v : ℕ}
    (U : Subgroup (Perm (Fin w))) (V : Subgroup (Perm (Fin v))) (hv : v < w)
    (A η : ℝ) (hA : 0 ≤ A) (hη : 0 ≤ η)
    (hgap : η+1/32+1/8 ≤ ((((w-v)/2:ℕ):ℝ)/4))
    (hweight : ∀ (b : ℕ) (J : Subgroup (Perm (Fin b))), FourQuartetColdExterior (Nat.card U) J →
      (Nat.card (OrbitQuotientMap J U):ℝ) ≤ A*(2:ℝ)^(η*b)*Nat.card (OrbitQuotientMap J V)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ b : ℕ in atTop,
      subgroupFamilyRatio (b+w) (fun H => ∃ u, ∃ hu : InducesLocalAction H u U,
        FourQuartetColdExterior (Nat.card U) (inducedExterior u U ⟨H,hu⟩)) ≤
        K*(2:ℝ)^(-(1/64:ℝ)*b)*(fun n : ℕ => (Nat.card (Subgroup (Perm (Fin n))):ℝ) / subgroupCountBenchmark n) (b+v) := by
  classical
  obtain ⟨K,hK,hbudget⟩ := strict_width_cold_budget (w-v) (A*((w+1:ℕ):ℝ)^v) (η+1/32)
    (by positivity) (by linarith only [hgap])
  refine ⟨K,hK,?_⟩
  filter_upwards [comparison_extra_placement_le hv.le η hη,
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
  have hmark : (Nat.card {H : Subgroup (Perm (Fin (b+w))) // ∃ u, ∃ hu : InducesLocalAction H u U,
        FourQuartetColdExterior (Nat.card U) (inducedExterior u U ⟨H,hu⟩)}:ℝ) ≤
      ((b+w).descFactorial w:ℝ)*(A*(2:ℝ)^(η*b)*Nat.card (Subgroup (Perm (Fin (b+v))))) := by
    have hpointed : (Nat.card {H : Subgroup (Perm (Fin (b+w))) // ∃ u, ∃ hu : InducesLocalAction H u U,
          FourQuartetColdExterior (Nat.card U) (inducedExterior u U ⟨H,hu⟩)}:ℝ) ≤
        ((b+w).descFactorial w:ℝ)*∑ J : Cold, (Nat.card (OrbitQuotientMap J.val U):ℝ) := by
      exact_mod_cast card_subgroups_with_local_action_over_le_sum b w U (FourQuartetColdExterior (Nat.card U))
    exact hpointed.trans (mul_le_mul_of_nonneg_left htotal (by positivity))
  have hn := subgroupCountBenchmark_pos (b+w)
  have hexp : (2:ℝ)^(-(((((w-v)/2:ℕ):ℝ)/4-(η+1/32))/2)*((b+v:ℕ):ℝ)) ≤
      (2:ℝ)^(-(1/64:ℝ)*b) := by
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    have hd : (1/16:ℝ) ≤ (((((w-v)/2:ℕ):ℝ)/4-(η+1/32))/2) := by linarith only [hgap]
    have hb : (b:ℝ) ≤ ((b+v:ℕ):ℝ) := by exact_mod_cast Nat.le_add_right b v
    linarith only [mul_le_mul_of_nonneg_right hd (Nat.cast_nonneg (α := ℝ) (b+v)),hb,Nat.cast_nonneg (α := ℝ) b]
  rw [subgroupFamilyRatio]
  apply (div_le_div_of_nonneg_right hmark hn.le).trans
  calc
    _ = ((((b+w).descFactorial w:ℝ)*(2:ℝ)^(η*b))*A)*
        Nat.card (Subgroup (Perm (Fin (b+v)))) / subgroupCountBenchmark (b+w) := by congr 1; ac_rfl
    _ ≤ ((((b+w).descFactorial (w-v):ℝ)*((w+1:ℕ):ℝ)^v*(2:ℝ)^((η+1/32)*((b+v:ℕ):ℝ)))*A)*
        Nat.card (Subgroup (Perm (Fin (b+v)))) / subgroupCountBenchmark (b+w) :=
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hplacement hA) (by positivity)) hn.le
    _ = ((b+w).descFactorial (w-v):ℝ)*(A*((w+1:ℕ):ℝ)^v*(2:ℝ)^((η+1/32)*((b+v:ℕ):ℝ)))*
        Nat.card (Subgroup (Perm (Fin (b+v)))) / subgroupCountBenchmark (b+w) := by congr 1; ac_rfl
    _ ≤ _ := by
      rw [show b+v+(w-v) = b+w by omega] at hbudget
      exact hbudget.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp hK)
        (div_nonneg (Nat.cast_nonneg _) (subgroupCountBenchmark_pos _).le))

end Erdos1162
end M135

section M190
open Equiv MulAction
open scoped commutatorElement

namespace Erdos1162

theorem normalGen_add_one_le_top_of_binary_elementary_supplement
    {G : Type} [Group G] [Finite G] (hG : IsPGroup 2 G)
    (E N : Subgroup G) [N.Normal] (hsup : E ⊔ N = ⊤) [IsMulCommutative E]
    (hexp : ∀ e : E, e^2 = 1) (hproper : N ≠ ⊤) :
    normalGenerationNumber N + 1 ≤ normalGenerationNumber (⊤ : Subgroup G) := by
  let D := Subgroup.normalClosure (relativeBurnsideDefects N)
  let Q := G ⧸ D
  let q : G →* Q := QuotientGroup.mk' D
  have hD : D ≤ N := Subgroup.normalClosure_le_normal (relativeBurnsideDefects_subset N)
  have hsplit (g : G) : ∃ e ∈ E, ∃ n ∈ N, e*n = g :=
    Subgroup.mem_sup_of_normal_right.mp (hsup ▸ Subgroup.mem_top g)
  have hcomm (g n : G) (hn : n ∈ N) : Commute (q g) (q n) := by
    rw [← commutatorElement_eq_one_iff_commute,← map_commutatorElement]
    change ((⁅g,n⁆ : G) : Q) = 1
    rw [QuotientGroup.eq_one_iff]
    exact Subgroup.subset_normalClosure (Or.inl ⟨⟨g,⟨n,hn⟩⟩,rfl⟩)
  have hqcomm (x y : Q) : x*y = y*x := by
    obtain ⟨a,rfl⟩ := QuotientGroup.mk'_surjective D x
    obtain ⟨b,rfl⟩ := QuotientGroup.mk'_surjective D y
    obtain ⟨e,he,n,hn,rfl⟩ := hsplit a
    obtain ⟨e',he',n',hn',rfl⟩ := hsplit b
    change Commute (q (e*n)) (q (e'*n'))
    rw [map_mul,map_mul]
    have hEE : Commute e e' := congrArg Subtype.val (mul_comm' (⟨e,he⟩ : E) ⟨e',he'⟩)
    exact ((hEE.map q).mul_right (hcomm e n' hn')).mul_left
      ((hcomm e' n hn).symm.mul_right (hcomm n n' hn'))
  have hsq (x : Q) : x^2 = 1 := by
    obtain ⟨g,rfl⟩ := QuotientGroup.mk'_surjective D x
    obtain ⟨e,he,n,hn,rfl⟩ := hsplit g
    have he2 : e^2 = 1 := congrArg Subtype.val (hexp ⟨e,he⟩)
    have hn2 : (q n)^2 = 1 := by
      rw [← map_pow]
      change ((n^2 : G) : Q) = 1
      rw [QuotientGroup.eq_one_iff]
      exact Subgroup.subset_normalClosure (Or.inr ⟨⟨n,hn⟩,rfl⟩)
    change (q (e*n))^2 = 1
    rw [map_mul,(hcomm e n hn).mul_pow,← map_pow,he2,map_one,hn2,one_mul]
  let qGroup : Group Q := inferInstance
  let : CommGroup Q := { qGroup with mul_comm := hqcomm }
  have hqcard : Nat.card Q ≤ 2^Group.rank Q :=
    Nat.le_of_dvd (by positivity) (card_dvd_exponent_pow_rank' Q hsq)
  have hGcard : D.index ≤ 2^Group.rank G :=
    hqcard.trans (Nat.pow_le_pow_right (by decide) (Group.rank_le_of_surjective q
      (QuotientGroup.mk'_surjective D)))
  have hNidx : 2 ≤ N.index := N.one_lt_index_of_ne_top hproper
  have hidx : 2 ≤ D.index := hNidx.trans
    (Nat.le_of_dvd (Nat.card_pos (α := Q)) (Subgroup.index_dvd_of_le hD))
  have hpos : 0 < Group.rank G := by
    by_contra! hr
    rw [Nat.eq_zero_of_le_zero hr,pow_zero] at hGcard
    omega
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
  have hle := Nat.mul_le_mul_left (D.relIndex N) hNidx
  rw [D.relIndex_mul_index hD] at hle
  have hprod := hle.trans hGcard
  rw [hk,pow_succ] at hprod
  have hi : D.relIndex N ≤ 2^k := Nat.le_of_mul_le_mul_right hprod (by decide)
  let : Group.IsNilpotent G := hG.isNilpotent
  rw [normalGenerationNumber_top_eq_rank,hk]
  exact Nat.add_le_add_right (normalGen_le_of_relativeBurnside_relIndex hG N hi) 1

theorem CyclicBlockCoordinates.normalGen_le_quarter_add_top_of_nontrivial_square
    {X I : Type} [Finite X] [Finite I] {U : Subgroup (Perm X)}
    (F : CyclicBlockCoordinates U 2 I) [IsPretransitive F.blockPerm.range I]
    (hU : IsPGroup 2 U) (hsq : ¬ ∀ g : U, (F.blockPerm g)^2 = 1)
    (N : Subgroup U) [N.Normal] :
    normalGenerationNumber N ≤ Nat.card I / 4 + normalGenerationNumber (N.map F.blockPerm.rangeRestrict) := by
  let f := F.blockPerm.rangeRestrict
  have hker : normalGenerationNumber (N ⊓ f.ker) ≤ Nat.card I/4 := by
    rw [show f.ker = F.blockKernel from MonoidHom.ker_rangeRestrict _]
    exact F.normalGenerationNumber_le_card_div_four (N := N ⊓ F.blockKernel) hU inferInstance hsq
      inf_le_right
  exact normalGenerationNumber_le_add_of_le f F.blockPerm.rangeRestrict_surjective N hker le_rfl

theorem CyclicBlockCoordinates.normalGenerationNumber_add_one_le_top_of_map_eq_top
    {X I : Type} [Finite X] {U : Subgroup (Perm X)} (F : CyclicBlockCoordinates U 2 I)
    (hU : IsPGroup 2 U) (N : Subgroup U) [N.Normal]
    (hfull : N.map F.blockPerm.rangeRestrict = ⊤) (hproper : N ≠ ⊤) :
    normalGenerationNumber N + 1 ≤ normalGenerationNumber (⊤ : Subgroup U) := by
  have hsup : F.blockKernel ⊔ N = ⊤ := by
    rw [sup_comm,show F.blockKernel = F.blockPerm.rangeRestrict.ker from
      (MonoidHom.ker_rangeRestrict _).symm,← Subgroup.comap_map_eq,hfull,Subgroup.comap_top]
  exact normalGen_add_one_le_top_of_binary_elementary_supplement hU F.blockKernel N hsup
    (fun k => Subtype.ext (F.pow_eq_one_of_mem_blockKernel k.property)) hproper

end Erdos1162
end M190

section M205
namespace Erdos1162

open Subgroup
open scoped commutatorElement

private theorem card_center_le_card {G X : Type*} [Group G] [MulAction G X] [FaithfulSMul G X]
    [MulAction.IsPretransitive G X] [Finite X] (x₀ : X) :
    Nat.card (center G) ≤ Nat.card X := by
  have : Nonempty X := ⟨x₀⟩
  set H := MulAction.stabilizer G x₀

  have hcore : H.normalCore = ⊥ := by
    rw [eq_bot_iff]
    intro n hn
    rw [mem_bot]
    apply eq_of_smul_eq_smul (α := X)
    intro x
    obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq G x₀ x
    have hg : g⁻¹ * n * g⁻¹⁻¹ ∈ H := hn g⁻¹
    rw [inv_inv, MulAction.mem_stabilizer_iff] at hg
    rw [one_smul]
    calc n • g • x₀ = g • (g⁻¹ * n * g) • x₀ := by
          rw [smul_smul, smul_smul]
          congr 1
          group
      _ = g • x₀ := by rw [hg]

  have hZH : H ⊓ center G = ⊥ := by
    have : (H ⊓ center G).Normal := normal_of_le_center inf_le_right
    exact eq_bot_iff.mpr ((normal_le_normalCore.mpr inf_le_left).trans hcore.le)

  have hindex : H.index = Nat.card X := MulAction.index_stabilizer_of_transitive G x₀
  have hpos : H.relIndex ⊤ ≠ 0 := by
    rw [relIndex_top_right, hindex]
    exact Nat.card_pos.ne'
  calc Nat.card (center G) = H.relIndex (center G) := by
        rw [← inf_relIndex_right, hZH, relIndex_bot_left]
    _ ≤ H.relIndex ⊤ := relIndex_le_of_le_right le_top hpos
    _ = Nat.card X := by rw [relIndex_top_right, hindex]

theorem card_commutator_le_four_and_card_center_le_sixteen {G : Type} {X : Type*} [Group G]
    [Finite G] [MulAction G X] [FaithfulSMul G X] [MulAction.IsPretransitive G X]
    (hX : Nat.card X = 16) (hG : IsPGroup 2 G) (hG128 : Nat.card G ≤ 128)
    (hrk : 5 ≤ Group.rank G) (N : Subgroup G) [N.Normal] (hQ : ¬IsMulCommutative (G ⧸ N)) :
    Nat.card (commutator (G ⧸ N)) ≤ 4 ∧ Nat.card (center (G ⧸ N)) ≤ 16 := by
  have : Group.IsNilpotent G := hG.isNilpotent
  have : Finite X := Nat.finite_of_card_ne_zero (by rw [hX]; norm_num)

  have hcomm : Nat.card (commutator G) ≤ 4 := by
    by_contra hlt
    push Not at hlt
    set D := relativeBurnsideDenominator (⊤ : Subgroup G)
    have hGD : commutator G ≤ D := by
      rw [commutator_def]
      exact commutator_le_relativeBurnsideDenominator ⊤ ⊤
    have hD8 : 8 ≤ Nat.card D := by
      obtain ⟨m, hm⟩ := IsPGroup.iff_card.mp (hG.to_subgroup D)
      have hle : 2 ^ 2 < 2 ^ m := by
        rw [← hm]
        exact hlt.trans_le (card_le_of_le hGD)
      rw [hm]
      calc 8 = 2 ^ 3 := by norm_num
        _ ≤ 2 ^ m :=
          Nat.pow_le_pow_right (by norm_num) ((Nat.pow_lt_pow_iff_right (by norm_num)).mp hle)
    have hd : normalGenerationNumber (⊤ : Subgroup G) ≤ 4 := by
      apply normalGen_le_of_relativeBurnside_relIndex hG ⊤ (k := 4)
      change D.relIndex ⊤ ≤ 2 ^ 4
      rw [relIndex_top_right]
      have hmul := D.card_mul_index
      nlinarith
    rw [normalGenerationNumber_top_eq_rank] at hd
    omega
  refine ⟨?_, ?_⟩
  · 
    rw [← map_commutator_of_surjective (QuotientGroup.mk'_surjective N)]
    exact (Nat.card_le_card_of_surjective _
      ((QuotientGroup.mk' N).subgroupMap_surjective (commutator G))).trans hcomm
  · by_cases hN : N = ⊥
    · 
      subst hN
      have : Nonempty X := (Nat.card_pos_iff.mp (by rw [hX]; norm_num)).1
      let q : G ⧸ (⊥ : Subgroup G) ≃* G := QuotientGroup.quotientBot
      rw [Nat.card_congr (centerCongr q).toEquiv, ← hX]
      exact card_center_le_card (Classical.arbitrary X)
    · 
      have hN2 : 2 ≤ Nat.card N := (one_lt_card_iff_ne_bot N).mpr hN
      have hcard := card_eq_card_quotient_mul_card_subgroup N
      have h4 := Nat.mul_le_mul_left (Nat.card (center (G ⧸ N)))
        (four_le_index_center_of_not_isMulCommutative hQ)
      have hZi := (center (G ⧸ N)).card_mul_index
      have : Nat.card (G ⧸ N) ≤ 64 := by nlinarith
      omega

theorem exists_commutatorLog_add_mul_centralizerLog_le {G : Type} {X : Type*} [Group G]
    [Finite G] [MulAction G X] [FaithfulSMul G X] [MulAction.IsPretransitive G X]
    (hX : Nat.card X = 16) (hG : IsPGroup 2 G) (hG128 : Nat.card G ≤ 128)
    (hrk : 5 ≤ Group.rank G) (N : Subgroup G) [N.Normal] (hQ : ¬IsMulCommutative (G ⧸ N))
    {e : ℝ} (he : e ≤ 5 / 4) :
    ∃ F : Subgroup (G ⧸ N), F.Normal ∧ commutatorLog F + e * centralizerLog F ≤ 8 ∧
      centralizerLog F ≤ 4 := by
  obtain ⟨hC, hZ⟩ :=
    card_commutator_le_four_and_card_center_le_sixteen hX hG hG128 hrk N hQ
  have hz : centralizerLog (⊤ : Subgroup (G ⧸ N)) ≤ (4 : ℕ) := by
    rw [centralizerLog_le_iff, coe_top, centralizer_univ]
    exact hZ
  have hg : commutatorLog (⊤ : Subgroup (G ⧸ N)) ≤ (2 : ℕ) := by
    rw [commutatorLog_le_iff, ← commutator_def]
    exact hC
  have hz0 := centralizerLog_nonneg (⊤ : Subgroup (G ⧸ N))
  rw [Nat.cast_ofNat] at hz hg
  refine ⟨⊤, inferInstance, ?_, hz⟩
  nlinarith [mul_le_mul_of_nonneg_right he hz0]

end Erdos1162
end M205

section M210
namespace Erdos1162

open Subgroup

def HasExcess (G : Type*) [Group G] (n i : ℕ) : Prop :=
  (∃ V : Subgroup G, V.Normal ∧ (normalGenerationNumber V : ℝ) = n / 4 + i) ∧
    ∀ V : Subgroup G, V.Normal → (normalGenerationNumber V : ℝ) ≤ n / 4 + i

theorem HasExcess.unique {G : Type*} [Group G] {n i j : ℕ} (hi : HasExcess G n i)
    (hj : HasExcess G n j) : i = j := by
  obtain ⟨⟨V, hV, hVi⟩, hi⟩ := hi
  obtain ⟨⟨W, hW, hWj⟩, hj⟩ := hj
  have h₁ := hj V hV
  have h₂ := hi W hW
  rw [hVi] at h₁
  rw [hWj] at h₂
  exact_mod_cast le_antisymm (le_of_add_le_add_left h₁) (le_of_add_le_add_left h₂)

theorem rank_eq_of_hasExcess_one {G Q : Type*} [Group G] [Group Q] [Finite G] [Finite Q]
    [Group.IsNilpotent G] (f : G →* Q) (hf : Function.Surjective f) {n : ℕ}
    (hG : HasExcess G n 1)
    (hU : ∀ U : Subgroup G, U.Normal → (n / 4 : ℝ) < normalGenerationNumber U → U = ⊤)
    (hW : ∃ W : Subgroup Q, W.Normal ∧ (n / 4 : ℝ) < normalGenerationNumber W) :
    Group.rank Q = Group.rank G := by
  obtain ⟨W, hWn, hW⟩ := hW
  have : Group.IsNilpotent Q := Group.nilpotent_of_surjective f hf
  rw [← normalGenerationNumber_top_eq_rank (G := Q), ← normalGenerationNumber_top_eq_rank (G := G)]

  have hle : normalGenerationNumber (⊤ : Subgroup Q) ≤ normalGenerationNumber (⊤ : Subgroup G) := by
    have h := normalGenerationNumber_map_le f hf (⊤ : Subgroup G)
    rwa [← MonoidHom.range_eq_map, MonoidHom.range_eq_top.mpr hf] at h

  refine le_antisymm hle (not_lt.mp fun hlt => absurd hW (not_lt.mpr ?_))
  by_cases hWt : W = ⊤
  · subst hWt
    have hG1 := hG.2 ⊤ inferInstance
    have hlt' : (normalGenerationNumber (⊤ : Subgroup Q) : ℝ) + 1 ≤
        normalGenerationNumber (⊤ : Subgroup G) := by exact_mod_cast hlt
    push_cast at hG1
    linarith
  · 
    have hWc : W.comap f ≠ ⊤ := fun h => hWt (by
      rw [← map_comap_eq_self_of_surjective hf W, h, ← MonoidHom.range_eq_map,
        MonoidHom.range_eq_top.mpr hf])
    have hWn' := hWn.comap f
    have hpre : (normalGenerationNumber (W.comap f) : ℝ) ≤ n / 4 :=
      not_lt.mp fun h => hWc (hU _ hWn' h)
    refine le_trans (Nat.cast_le.mpr ?_) hpre
    calc normalGenerationNumber W = normalGenerationNumber ((W.comap f).map f) := by
          rw [map_comap_eq_self_of_surjective hf]
      _ ≤ normalGenerationNumber (W.comap f) := normalGenerationNumber_map_le f hf (W.comap f)

end Erdos1162
end M210

section M236
namespace Erdos1162.ElementaryEightModule

private def rowCard (i : Fin 47) : ℕ := 2^(regularRows i).basis.length

set_option maxRecDepth 15000 in
private theorem regular_mask_card : ∀ i : Fin 47, (maskFinset (regularRows i).mask).card = rowCard i := by
  decide +kernel

private theorem rowCard_cases : ∀ i : Fin 47,
    rowCard i ≤ 16 ∨ rowCard i = 32 ∨ rowCard i = 64 ∨ rowCard i = 128 ∨ i = 46 := by
  decide +kernel

set_option maxRecDepth 10000 in
private theorem last_row_contains : ∀ w : Word, maskHas (regularRows 46).mask w := by
  decide +kernel

theorem regular_kernel_card_cases {B : Submodule K V} (hB : Stable B) :
    Nat.card B ≤ 16 ∨ Nat.card B = 32 ∨ Nat.card B = 64 ∨ Nat.card B = 128 ∨ B = ⊤ := by
  obtain ⟨i,hi⟩ := regular_submodule_row B hB
  have hcard := (card_mask_matches hi).symm.trans (regular_mask_card i)
  rcases rowCard_cases i with h | h | h | h | h
  · exact Or.inl (hcard.trans_le h)
  · exact Or.inr (Or.inl (hcard.trans h))
  · exact Or.inr (Or.inr (Or.inl (hcard.trans h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (hcard.trans h))))
  · subst i
    refine Or.inr (Or.inr (Or.inr (Or.inr (top_unique ?_))))
    intro v _
    rw [← decode_encode v]
    exact (hi (encode v)).mp (last_row_contains _)

private def rankFiveCapacityBudget (size : ℕ) : ℕ :=
  if size = 128 then 8 else 16

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem rank_five_capacity_checked : ∀ i j : Fin 47,
    (rowCard i = 32 ∨ rowCard i = 64 ∨ rowCard i = 128) →
    8 * rowCard j < rowCard i →
    (actorFinset (regularRows i).mask (regularRows j).mask).card *
      (fixedFinset (regularRows i).mask (regularRows j).mask).card ≤
        rankFiveCapacityBudget (rowCard i) * rowCard j := by
  decide +kernel

theorem regular_rank_five_center_capacity {B L : Submodule K V}
    (hB : Stable B) (hL : Stable L)
    (hcard : Nat.card B = 32 ∨ Nat.card B = 64 ∨ Nat.card B = 128)
    (hsmall : 8 * Nat.card L < Nat.card B) :
    Nat.card (centerActors B L) * Nat.card (centerFixed B L) ≤
      (if Nat.card B = 128 then 8 else 16) * Nat.card L := by
  obtain ⟨i,hi⟩ := regular_submodule_row B hB
  obtain ⟨j,hj⟩ := regular_submodule_row L hL
  have hcB := (regular_mask_card i).symm.trans (card_mask_matches hi)
  have hcL := (regular_mask_card j).symm.trans (card_mask_matches hj)
  have h := rank_five_capacity_checked i j (by rwa [hcB]) (by rwa [hcB,hcL])
  rwa [actor_card_eq hi hj,fixed_card_eq hi hj,rankFiveCapacityBudget,hcB,hcL] at h

end Erdos1162.ElementaryEightModule
end M236

noncomputable section M479
open scoped Classical BigOperators

namespace Erdos1162.BinaryPositiveEpimorphism

private theorem derived_normalGen_quotient_le_quarter {n : ℕ}
    (G : Subgroup (Equiv.Perm (Fin n))) [MulAction.IsPretransitive G (Fin n)]
    (hG : IsPGroup 2 G) {Q : Type} [Group Q] [Finite Q]
    (q : G →* Q) (hq : Function.Surjective q) (D : Subgroup Q) [D.Normal]
    (hD : D ≤ commutator Q) : normalGenerationNumber D ≤ n / 4 := by
  let K := D.comap q ⊓ commutator G
  let : (D.comap q).Normal := (inferInstance : D.Normal).comap q
  let : K.Normal := inferInstance
  have hK : K.map q = D := by
    apply le_antisymm
    · exact Subgroup.map_le_iff_le_comap.mpr inf_le_left
    · intro x hx
      have h : x ∈ (commutator G).map q :=
        (map_commutator_of_surjective hq).symm ▸ hD hx
      obtain ⟨y, hy, hxy⟩ := h
      have hy' : q y ∈ D := hxy.symm ▸ hx
      exact ⟨y, ⟨hy', hy⟩, hxy⟩
  rw [← hK]
  apply (normalGenerationNumber_map_le q hq K).trans
  simpa only [Nat.card_fin] using
    normalGenerationNumber_le_card_div_four_of_le_commutator
      (U := G) inferInstance hG (N := K) inf_le_right

variable {t : ℕ} (V : Fin t → Type) [∀ i, Group (V i)]

def dependentWeight (n : Fin t → ℕ) (T : Finset (Fin t)) (i : Fin t) : ℕ :=
  if i ∈ T ∨ AbelianQuotientWord.IsAbelian V i then 0 else n i

def dependentWidth (n : Fin t → ℕ) (T : Finset (Fin t)) : ℕ := ∑ i, dependentWeight V n T i

theorem dependentWidth_le_total (n : Fin t → ℕ) (T : Finset (Fin t)) :
    dependentWidth V n T ≤ ∑ i, n i := by
  unfold dependentWidth
  apply Finset.sum_le_sum
  intro i _
  unfold dependentWeight
  split_ifs <;> omega

variable [∀ i, Finite (V i)]

theorem normalGen_le_sum_prefix_images (A : Subgroup (∀ i, V i))
    (hA : ∀ i, Function.Surjective (fun a : A => a.val i))
    (N : Subgroup A) [N.Normal] :
    normalGenerationNumber N ≤ ∑ i, normalGenerationNumber ((N ⊓ supportFiltration A (i.val + 1)).map (coordinateProjection A i)) := by
  let K (m : ℕ) := N ⊓ supportFiltration A m
  let (m : ℕ) : (K m).Normal := inferInstance
  let w (i : Fin t) := normalGenerationNumber ((K (i.val + 1)).map (coordinateProjection A i))
  have hstep (i : Fin t) : normalGenerationNumber (K (i.val + 1)) ≤ normalGenerationNumber (K i.val) + w i := by
    let f := coordinateProjection A i
    have hf : Function.Surjective f := hA i
    have hker : K (i.val + 1) ⊓ f.ker = K i.val := by
      change (N ⊓ supportFiltration A (i.val + 1)) ⊓ (coordinateProjection A i).ker =
        N ⊓ supportFiltration A i.val
      rw [inf_assoc, supportFiltration_succ_inf_ker]
    exact normalGenerationNumber_le_add_of_le f hf (K (i.val + 1))
      (hker ▸ le_rfl) le_rfl
  have hprefix (m : ℕ) (hm : m ≤ t) :
      normalGenerationNumber (K m) ≤ ∑ j ∈ Finset.range m, if hj : j < t then w ⟨j, hj⟩ else 0 := by
    induction m with
    | zero => simp [K, supportFiltration_zero, normalGenerationNumber_bot]
    | succ m ih =>
      have hmt : m < t := Nat.lt_of_succ_le hm
      rw [Finset.sum_range_succ, dite_eq_left hmt]
      exact (hstep ⟨m, hmt⟩).trans (Nat.add_le_add_right (ih hmt.le) _)
  have hcount := hprefix t le_rfl
  rw [show K t = N by simp [K, supportFiltration_eq_top_of_le A le_rfl], ← Finset.sum_fin_eq_sum_range] at hcount
  exact hcount

theorem derived_tail_normalGen_le_quarter (n : Fin t → ℕ)
    (G : ∀ i, Subgroup (Equiv.Perm (Fin (n i)))) (hG : ∀ i, IsPGroup 2 (G i))
    (htrans : ∀ i, MulAction.IsPretransitive (G i) (Fin (n i)))
    (q : ∀ i, G i →* V i) (hq : ∀ i, Function.Surjective (q i))
    (A : Subgroup (∀ i, V i)) (hA : ∀ i, Function.Surjective (fun a : A => a.val i))
    (T : Finset (Fin t)) (N : Subgroup A) [N.Normal]
    (hN : N ≤ commutator A ⊓ (finsetRestrictHom V A T).ker) :
    normalGenerationNumber N ≤ dependentWidth V n T / 4 := by
  let K (m : ℕ) := N ⊓ supportFiltration A m
  let (m : ℕ) : (K m).Normal := inferInstance
  let weight := dependentWeight V n T
  have hcost (i : Fin t) : normalGenerationNumber ((K (i.val + 1)).map (coordinateProjection A i)) ≤ weight i / 4 := by
    let f := coordinateProjection A i
    have hf : Function.Surjective f := hA i
    change normalGenerationNumber ((K (i.val + 1)).map f) ≤ _
    have hmap : (K (i.val + 1)).map f ≤ commutator (V i) := by
      have hle : K (i.val + 1) ≤ commutator A := inf_le_left.trans (hN.trans inf_le_left)
      exact (Subgroup.map_mono hle).trans_eq (map_commutator_of_surjective hf)
    have : ((K (i.val + 1)).map f).Normal := Subgroup.Normal.map inferInstance f hf
    by_cases hi : i ∈ T
    · have hbot : (K (i.val + 1)).map f = ⊥ := by
        apply (Subgroup.map_eq_bot_iff _).mpr
        intro x hx
        have ht : finsetRestrictHom V A T x = 1 := (hN hx.1).2
        exact congrFun ht ⟨i, hi⟩
      simp only [hbot, normalGenerationNumber_bot, Nat.zero_le]
    · by_cases hab : AbelianQuotientWord.IsAbelian V i
      · have hcomm : IsMulCommutative (V i) := IsMulCommutative.of_comm hab
        have hbot : (K (i.val + 1)).map f = ⊥ :=
          bot_unique (hmap.trans_eq ((commutator_eq_bot_iff _).mpr hcomm))
        simp only [hbot, normalGenerationNumber_bot, Nat.zero_le]
      · let : MulAction.IsPretransitive (G i) (Fin (n i)) := htrans i
        simpa only [weight, dependentWeight, hi, hab, or_self, ite_false] using
          derived_normalGen_quotient_le_quarter (G i) (hG i) (q i) (hq i) _ hmap
  apply (normalGen_le_sum_prefix_images V A hA N).trans
  apply (Finset.sum_le_sum fun i _ => hcost i).trans
  change (∑ i, weight i / 4) ≤ (∑ i, weight i) / 4
  apply (Nat.le_div_iff_mul_le (by decide : 0 < 4)).mpr
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun _ _ => Nat.div_mul_le_self _ _

end Erdos1162.BinaryPositiveEpimorphism
end M479

section M480
namespace Erdos1162

open BinaryPositiveEpimorphism

variable {t : ℕ} {V : Fin t → Type} [∀ i, Group (V i)]
variable (A : Subgroup (∀ i, V i))

def IsIndependentNonabelian (T : Finset (Fin t)) : Prop :=
  (∀ i ∈ T, ¬ AbelianQuotientWord.IsAbelian V i) ∧ Function.Surjective (finsetRestrictHom V A T)

def IsMaximalIndependentNonabelian (T : Finset (Fin t)) : Prop :=
  IsIndependentNonabelian A T ∧
    ∀ S : Finset (Fin t), IsIndependentNonabelian A S → S.card ≤ T.card

theorem exists_isMaximalIndependentNonabelian :
    ∃ T : Finset (Fin t), IsMaximalIndependentNonabelian A T := by
  classical
  let P := Finset.univ.filter (IsIndependentNonabelian A)
  have h₀ : (∅ : Finset (Fin t)) ∈ P := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    refine ⟨by simp, fun w => ⟨1, ?_⟩⟩
    funext i
    exact (Finset.notMem_empty i.val i.property).elim
  obtain ⟨T, hT, hmax⟩ := P.exists_max_image Finset.card ⟨∅, h₀⟩
  exact ⟨T, (Finset.mem_filter.mp hT).2,
    fun S hS => hmax S (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS⟩)⟩

theorem map_coordinateProjection_ne_top_of_isMaximalIndependentNonabelian
    {T : Finset (Fin t)} (hT : IsMaximalIndependentNonabelian A T) {i : Fin t} (hi : i ∉ T)
    (hVi : ¬ AbelianQuotientWord.IsAbelian V i) (M : Subgroup A) (hM : M ≤ (finsetRestrictHom V A T).ker) :
    M.map (coordinateProjection A i) ≠ ⊤ := by
  classical
  intro h
  have hS : IsIndependentNonabelian A (insert i T) := by
    constructor
    · intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact hVi
      · exact hT.1.1 j hj
    · intro w
      let i' : (↑(insert i T) : Set (Fin t)) := ⟨i, Finset.mem_insert_self _ _⟩
      obtain ⟨a, ha⟩ := hT.1.2
        (fun j : T => w ⟨j.val, Finset.mem_insert_of_mem j.property⟩)
      have hw : w i' * (coordinateProjection A i a)⁻¹ ∈ M.map (coordinateProjection A i) := by
        rw [h]
        exact Subgroup.mem_top _
      obtain ⟨y, hy, hyi⟩ := hw
      have hyT := MonoidHom.mem_ker.mp (hM hy)
      refine ⟨y * a, ?_⟩
      funext j
      rcases j with ⟨j, hj⟩
      rcases Finset.mem_insert.mp hj with rfl | hjT
      · change coordinateProjection A _ (y * a) = w i'
        rw [map_mul, hyi, inv_mul_cancel_right]
      · have hya : coordinateProjection A j y = 1 := congrFun hyT ⟨j, hjT⟩
        have haa : coordinateProjection A j a = w ⟨j, hj⟩ := congrFun ha ⟨j, hjT⟩
        change coordinateProjection A j (y * a) = w ⟨j, hj⟩
        rw [map_mul, hya, one_mul, haa]
  have hcard := hT.2 _ hS
  rw [Finset.card_insert_of_notMem hi] at hcard
  omega

end Erdos1162
end M480

section M495
namespace Erdos1162.TreeSylowEight

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 10000 in
def sylowProperPacket : ProperPacket :=
  ⟨⟨340282366920938463463374607431768211455, 86399824875928982298044107264706478145, 1329228075013078387168144653841072129, [⟨8⟩, ⟨40⟩, ⟨24⟩, ⟨120⟩, ⟨2⟩, ⟨6⟩, ⟨1⟩], [⟨40⟩, ⟨96⟩, ⟨24⟩, ⟨6⟩]⟩, 1, 1329228075013078387168144653841072129⟩

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 10000 in
theorem sylowProperPacket_checked : sylowProperPacket.check = true := by
  decide +kernel

end Erdos1162.TreeSylowEight
end M495

noncomputable section M516
open scoped BigOperators

namespace Erdos1162.ActualNormalWordHistory

section Fibre

variable {t : ℕ} (F : Fin t → Type) [∀ i, Group (F i)] [∀ i, Finite (F i)]

def canonicalFibre (R : ChainSystem F) : Set (Subgroup (∀ i, F i)) :=
  {J | ∃ h : ∀ i, Function.Surjective (fun s : J => s.val i), historyChainSystem F ⟨J,h⟩ 1 = R}

def canonicalFibreEquiv (R : ChainSystem F) :
    {J : SubdirectFamily F // historyChainSystem F J 1 = R} ≃ canonicalFibre F R where
  toFun J := ⟨J.val.val,⟨J.val.property,J.property⟩⟩
  invFun J := ⟨⟨J.val,J.property.choose⟩,J.property.choose_spec⟩
  left_inv _ := rfl
  right_inv _ := rfl

end Fibre

variable {t : ℕ} (F : Fin (t+1) → Type) [∀ i, Group (F i)] [∀ i, Finite (F i)]

def currentTailNormals (R : ChainSystem F) (hR : ∀ i, (R.chain i 0).Normal) :
    ∀ i : Fin t, {N : Subgroup (TailFactors F i) // N.Normal} :=
  fun i => ⟨R.chain i.succ 0,hR i.succ⟩

theorem card_history_step (R : ChainSystem F) (hR : ∀ i, (R.chain i 0).Normal) :
    let S := canonicalFibre (TailFactors F) (suffixChainSystem F R)
    let : Fintype S := Fintype.ofFinite _
    let : (R.chain 0 0).Normal := hR 0
    let Ns := currentTailNormals F R hR
    let : ∀ i, (Ns i).val.Normal := fun i => (Ns i).property
    Nat.card (canonicalFibre F R) ≤
      ∑ J : S, Nat.card
        {f : J.val.map (coordinateQuotientHom Ns) →* F 0 ⧸ R.chain 0 0 // Function.Surjective f} := by
  classical
  let S := canonicalFibre (TailFactors F) (suffixChainSystem F R)
  let : Fintype S := Fintype.ofFinite _
  let N := R.chain 0 0
  let : N.Normal := hR 0
  let Ns := currentTailNormals F R hR
  let : ∀ i, (Ns i).val.Normal := fun i => (Ns i).property
  let stage (J : canonicalFibre F R) : CanonicalBinaryNormalStage F S N := by
    let H : SubdirectFamily F := ⟨J.val,J.property.choose⟩
    have hH : historyChainSystem F H 1 = R := J.property.choose_spec
    refine ⟨H,?_ ,?_⟩
    · rw [Subgroup.map_map]
      change (tail F H).val ∈ S
      exact ⟨(tail F H).property,(historyChainSystem_tail F H).trans (congrArg (suffixChainSystem F) hH)⟩
    · exact (head_denominator F H).trans (congrArg (fun h : ChainSystem F => h.chain 0 0) hH)
  let packet (J : canonicalFibre F R) :
      {S' : CanonicalBinaryNormalStage F S N //
        ∀ i (x : F i.succ), x ∈ (Ns i).val →
          (Pi.mulSingle i x,1) ∈ (canonicalNormalStageToWordStep F S').val} := by
    refine ⟨stage J,?_⟩
    intro i x hx
    let H : SubdirectFamily F := ⟨J.val,J.property.choose⟩
    have hH : historyChainSystem F H 1 = R := J.property.choose_spec
    have hx' : x ∈ (historyChainSystem F H 1).chain i.succ 0 := by rwa [hH]
    rw [canonicalNormalStageToWordStep_val]
    exact tail_denominator_lift F H i x hx'
  have hp : Function.Injective packet := by
    intro J K h
    exact Subtype.ext (congrArg (fun P => P.val.val.val) h)
  exact (Nat.card_le_card_of_injective packet hp).trans
    (card_canonicalBinaryNormalStage_quotient_images F S Ns N)

end Erdos1162.ActualNormalWordHistory
end M516

noncomputable section M521
open scoped Classical BigOperators

namespace Erdos1162.AbelianQuotientWord

private theorem card_binary_perm_group_le {n : ℕ} (U : Subgroup (Equiv.Perm (Fin n)))
    (hU : IsPGroup 2 U) : Nat.card U ≤ 2 ^ n := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨P, hP⟩ := hU.exists_le_sylow
  exact (Subgroup.card_le_of_le hP).trans (card_permutation_sylow_le_two_pow n 2 P)

private theorem menu_cost_le (s b K : ℕ) (hsb : s ≤ b) :
    ((s.factorial * (s + 1) ^ ((2 ^ K) * s) : ℕ) : ℝ) ≤
      (2 : ℝ) ^ ((1 + 2 ^ K : ℕ) * (b : ℝ) * Real.logb 2 ((b : ℝ) + 2)) := by
  have hNat : s.factorial * (s + 1) ^ ((2 ^ K) * s) ≤ (b + 2) ^ ((1 + 2 ^ K) * b) := by
    calc
      _ ≤ (b + 2) ^ s * (b + 2) ^ ((2 ^ K) * s) := Nat.mul_le_mul
        (s.factorial_le_pow.trans (Nat.pow_le_pow_left (by omega) _))
        (Nat.pow_le_pow_left (by omega) _)
      _ = (b + 2) ^ ((1 + 2 ^ K) * s) := by rw [add_mul, one_mul, pow_add]
      _ ≤ _ := Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left _ hsb)
  apply (show ((s.factorial * (s + 1) ^ ((2 ^ K) * s) : ℕ) : ℝ) ≤
    ((b : ℝ) + 2) ^ ((1 + 2 ^ K) * b : ℕ) by exact_mod_cast hNat).trans_eq
  have hlog : (2 : ℝ) ^ Real.logb 2 ((b : ℝ) + 2) = (b : ℝ) + 2 :=
    Real.rpow_logb (by norm_num) (by norm_num) (by positivity)
  calc
    _ = ((2 : ℝ) ^ Real.logb 2 ((b : ℝ) + 2)) ^ ((1 + 2 ^ K) * b : ℕ) := by rw [hlog]
    _ = _ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      congr 1
      push_cast
      ring

variable {t : ℕ} (F : Fin t → Type) [∀ i, Group (F i)] [∀ i, Finite (F i)]

theorem card_subdirect_caseI (n : Fin t → ℕ) (C : ℕ)
    (U : ∀ i, Subgroup (Equiv.Perm (Fin (n i)))) (hU : ∀ i, IsPGroup 2 (U i))
    (q : ∀ i, U i →* F i) (hq : ∀ i, Function.Surjective (q i))
    (hpos : ∀ i, 0 < n i) (hcut : ∀ i, n i ≤ C)
    (hquarter : ∀ (i : NonabelianIndex F) (N : Subgroup (F i.val)), N.Normal →
      (normalGenerationNumber N : ℝ) ≤ (n i.val : ℝ) / 4)
    {b : ℕ} (hb : 1 ≤ b) (hdeg : (∑ i, n i) = b) :
    (Nat.card (SubdirectFamily F) : ℝ) ≤
      (2 : ℝ) ^ ((b : ℝ) ^ 2 / 16 + ((3 + 2 ^ (2 ^ C) + C ^ 2 : ℕ) : ℝ) * b *
        Real.logb 2 ((b : ℝ) + 2)) := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let a := abelianDegree F n
  let k := nonabelianDegree F n
  let L := Real.logb 2 ((b : ℝ) + 2)
  let I := NonabelianIndex F
  let s := Fintype.card I
  let e : Fin s ≃ I := (Fintype.equivFin I).symm
  let V (j : Fin s) := F (e j).val
  let m (j : Fin s) := n (e j).val
  let E : (∀ i : I, F i.val) ≃* (∀ j : Fin s, V j) :=
    reordering (fun i : I => F i.val) e
  let reindex (P : NonabelianWord F) : SubdirectFamily V := by
    refine ⟨P.val.map E.toMonoidHom, ?_⟩
    intro j y
    obtain ⟨x, hx⟩ := P.property (e j) y
    exact ⟨⟨E x.val, Subgroup.mem_map_of_mem E.toMonoidHom x.property⟩, hx⟩
  have hinj : Function.Injective reindex := by
    intro P Q h
    exact Subtype.ext (Subgroup.map_injective (f := E.toMonoidHom) E.injective (congrArg Subtype.val h))
  have hok (j : Fin s) : Nat.card (V j) ≤ 2 ^ m j :=
    (Nat.card_le_card_of_surjective (q (e j).val) (hq (e j).val)).trans
      (card_binary_perm_group_le (U (e j).val) (hU (e j).val))
  have hK (j : Fin s) : Nat.card (V j) ≤ 2 ^ C :=
    (hok j).trans (Nat.pow_le_pow_right (by decide) (hcut (e j).val))
  have hlog (j : Fin s) : Real.logb 2 (Nat.card (V j)) ≤ (C : ℝ) := by
    apply (Real.logb_le_iff_le_rpow (by norm_num : (1 : ℝ) < 2) ?_).mpr
    · rw [Real.rpow_natCast]
      exact_mod_cast hK j
    · exact_mod_cast (Nat.card_pos (α := V j))
  let (j : Fin s) : Group.IsNilpotent (V j) :=
    ((hU (e j).val).of_surjective (q (e j).val) (hq (e j).val)).isNilpotent
  have htab := QuarterTableauSubdirectCount.card_subdirectFamily_le_quarter V m (C : ℝ) (2 ^ C)
    (fun j => hpos (e j).val) hok hlog hK (fun j => hquarter (e j))
  have hsum : (∑ j : Fin s, m j) = k := Fintype.sum_equiv e _ _ (fun _ => rfl)
  have hsumR : (∑ j : Fin s, (m j : ℝ)) = (k : ℝ) := by exact_mod_cast hsum
  rw [hsumR] at htab
  have hAK : a + k = b := (abelianDegree_add_nonabelianDegree F n).trans hdeg
  have hsk : s ≤ k := by
    rw [← hsum]
    calc
      s = ∑ _ : Fin s, (1 : ℕ) := by simp
      _ ≤ ∑ j : Fin s, m j := Finset.sum_le_sum fun j _ => hpos (e j).val
  have hsb : s ≤ b := hsk.trans (by omega)
  have hsbR : (s : ℝ) ≤ b := by exact_mod_cast hsb
  have hdiag := mul_le_mul_of_nonneg_right hsbR (sq_nonneg (C : ℝ))
  let ε : ℝ := (1 + 2 ^ (2 ^ C) : ℕ) * (b : ℝ) * L + (b : ℝ) * (C : ℝ) ^ 2
  have hphysical : (Nat.card (NonabelianWord F) : ℝ) ≤ (2 : ℝ) ^ ((k : ℝ) ^ 2 / 16 + ε) := by
    apply (show (Nat.card (NonabelianWord F) : ℝ) ≤ Nat.card (SubdirectFamily V) by
      exact_mod_cast Nat.card_le_card_of_injective reindex hinj).trans
    apply htab.trans
    apply (mul_le_mul_of_nonneg_right (menu_cost_le s b (2 ^ C) hsb) (by positivity)).trans
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    dsimp [ε, L]
    linarith only [hdiag]
  have h := card_subdirect_le_of_nonabelian_count F n U hU q hq hquarter hphysical
  have hbR : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have haR : (a : ℝ) ≤ b := by exact_mod_cast (show a ≤ b by omega)
  have hL : 1 ≤ L := by
    dsimp [L]
    rw [Real.le_logb_iff_rpow_le (by norm_num : (1 : ℝ) < 2) (by positivity), Real.rpow_one]
    linarith
  have hBL : (b : ℝ) ≤ (b : ℝ) * L := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hL (Nat.cast_nonneg b)
  have hcost := mul_le_mul_of_nonneg_right hBL (sq_nonneg (C : ℝ))
  have hsumAll : (∑ i, (n i : ℝ)) = (b : ℝ) := by exact_mod_cast hdeg
  rw [hsumAll] at h
  apply h.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_)
  change (b : ℝ) ^ 2 / 16 + ε + (a : ℝ) + 1 ≤
    (b : ℝ) ^ 2 / 16 + ((3 + 2 ^ (2 ^ C) + C ^ 2 : ℕ) : ℝ) * b * L
  dsimp [ε]
  push_cast
  nlinarith only [hcost, hBL, haR, hbR]

end Erdos1162.AbelianQuotientWord
end M521

noncomputable section M528
namespace Erdos1162.ActualNormalWordHistory

open scoped Classical

variable {t : ℕ} (F : Fin t → Type) [∀ i, Group (F i)]

structure ChosenHistoryChainSystem (score : ∀ i, {N : Subgroup (F i) // N.Normal} → ℕ) (R : ChainSystem F) : Prop where
  normal : ∀ i m, (R.chain i m).Normal
  maximal : ∀ m i : Fin t, m ≤ i →
    score i ⟨R.chain i m,normal i m⟩ ≤ score m ⟨R.chain m m,normal m m⟩

theorem chosen_historyChainSystem (score : ∀ i, {N : Subgroup (F i) // N.Normal} → ℕ)
    (H : SubdirectFamily F) :
    let q := chosenKey F score H
    ChosenHistoryChainSystem (fun i => F (q.1 i)) (fun i => score (q.1 i))
      ⟨fun i => q.2.chain (q.1 i), fun i => q.2.monotone_chain (q.1 i)⟩ := by
  let e := chosenOrder F score H
  refine ⟨fun i m => historyChainSystem_chain_normal F H e (e i) m,?_⟩
  intro m i hmi
  have hi : e i ∈ laterLabels e m.val := (mem_laterLabels e m.val (e i)).mpr (by simpa using hmi)
  have hp := chosenOrder_maximum F score H m hi
  unfold priority at hp
  exact_mod_cast hp

theorem card_le_of_chosen_histories [∀ i, Finite (F i)]
    (score : ∀ i, {N : Subgroup (F i) // N.Normal} → ℕ) (K : ℕ) (B : ℝ) (hB₀ : 0 ≤ B)
    (hK : ∀ i, Nat.card (F i) ≤ K)
    (hB : ∀ (e : Equiv.Perm (Fin t)) (R : ChainSystem (fun i => F (e i))),
      ChosenHistoryChainSystem (fun i => F (e i)) (fun i => score (e i)) R →
      (Nat.card {J : SubdirectFamily (fun i => F (e i)) //
        historyChainSystem (fun i => F (e i)) J 1 = R} : ℝ) ≤ B) :
    (Nat.card (SubdirectFamily F) : ℝ) ≤ (t.factorial*(t+1)^((2^K)*t) : ℕ)*B := by
  apply card_le_of_history_fibres F (chosenKey F score) K B hB₀ hK
  intro q
  by_cases h : Nonempty {H : SubdirectFamily F // chosenKey F score H = q}
  · obtain ⟨H⟩ := h
    have hq := chosen_historyChainSystem F score H.val
    change ChosenHistoryChainSystem (fun i => F ((chosenKey F score H.val).1 i))
      (fun i => score ((chosenKey F score H.val).1 i))
      ⟨fun i => (chosenKey F score H.val).2.chain ((chosenKey F score H.val).1 i),
        fun i => (chosenKey F score H.val).2.monotone_chain ((chosenKey F score H.val).1 i)⟩ at hq
    rw [H.property] at hq
    exact (show (Nat.card {H : SubdirectFamily F // chosenKey F score H = q} : ℝ) ≤
      Nat.card {J : SubdirectFamily (fun i => F (q.1 i)) //
        historyChainSystem (fun i => F (q.1 i)) J 1 =
          ⟨fun i => q.2.chain (q.1 i), fun i => q.2.monotone_chain (q.1 i)⟩} by
      exact_mod_cast Nat.card_le_card_of_injective _ (reorderHistoryFibre_injective F score q)).trans
        (hB q.1 ⟨fun i => q.2.chain (q.1 i), fun i => q.2.monotone_chain (q.1 i)⟩ hq)
  · let : IsEmpty {H : SubdirectFamily F // chosenKey F score H = q} := not_nonempty_iff.mp h
    simpa using hB₀

theorem history_menu_le_log (K t b : ℕ) (ht : t ≤ b) :
    ((t.factorial*(t+1)^((2^K)*t) : ℕ) : ℝ) ≤
      (2:ℝ)^(((2^K : ℕ)+1)*(b:ℝ)*Real.logb 2 ((b:ℝ)+2)) := by
  have hmenu : t.factorial*(t+1)^((2^K)*t) ≤ (b+2)^((2^K+1)*b) := by
    calc
      _ ≤ (t+1)^t*(t+1)^((2^K)*t) := Nat.mul_le_mul_right _
        (t.factorial_le_pow.trans (Nat.pow_le_pow_left (Nat.le_succ _) _))
      _ = (t+1)^((2^K+1)*t) := by rw [← pow_add]; congr 1; ring
      _ ≤ (b+2)^((2^K+1)*t) := Nat.pow_le_pow_left (by omega) _
      _ ≤ _ := Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left _ ht)
  apply (show _ ≤ (((b+2)^((2^K+1)*b) : ℕ) : ℝ) by exact_mod_cast hmenu).trans_eq
  calc
    _ = ((b:ℝ)+2)^((2^K+1)*b : ℕ) := by push_cast; rfl
    _ = (2:ℝ)^(((2^K : ℕ)+1)*(b:ℝ)*Real.logb 2 ((b:ℝ)+2)) := by
      rw [show (((2^K : ℕ)+1)*(b:ℝ)*Real.logb 2 ((b:ℝ)+2)) =
          Real.logb 2 ((b:ℝ)+2) * ↑((2^K+1)*b : ℕ) by push_cast; ring]
      rw [Real.rpow_mul (by norm_num),Real.rpow_logb (by norm_num) (by norm_num) (by positivity),
        Real.rpow_natCast]

end Erdos1162.ActualNormalWordHistory
end M528

noncomputable section M547
namespace Erdos1162.CyclicBlockCoordinates

open BinaryMaximalLeadingWidth (maximalMasks ungradedCoordinates
  generated_of_maximal_boolean_masks exists_leading_translate_of_below)
open BinaryQuadraticRigidity (attainableLabels mem_attainableLabels)
open AlgebraicNormalForm (digitSet)
open BinaryRankNineQuadraticCoverage (exists_allowed_below_of_five_le_card)
open BinaryPermutationGeneration

local instance : Fact (Nat.Prime 2) := ⟨by decide⟩

variable {X I : Type} [Finite I] {U : Subgroup (Equiv.Perm X)} (F : CyclicBlockCoordinates U 2 I)
variable [MulAction.IsPretransitive F.blockPerm.range I]

theorem generated_le_six_of_elementary_sixteen_kernel_rank_five (h16 : Nat.card I = 16)
    (helem : ∀ u : U, (F.blockPerm u)^2 = 1) (N : Subgroup U) [N.Normal]
    (hN : N ≤ F.blockKernel) (hker : 5 ≤ normalGenerationNumber N)
    (M : Submodule (ZMod 2) (X → ZMod 2)) (hM : Stable U M) : Generated U M 6 := by
  obtain ⟨e, htrans⟩ := F.exists_elementary_sixteen_translations h16 helem
  let : MulAction U I := MulAction.compHom I F.blockPerm
  let W := F.normalSpace N hN
  let s := attainableLabels (ungradedCoordinates e) W
  let maxima := maximalMasks s
  have hW : Stable U W := F.binary_normalSpace_stable N hN
  have hgen : Generated U W maxima.card :=
    generated_of_maximal_boolean_masks e htrans W hW
  have hmax : 5 ≤ maxima.card := hker.trans (F.normalGen_le_of_binary_generated N hN _ hgen)
  have hanti : IsAntichain (fun a b => digitSet a ⊆ digitSet b) (maxima : Set (Fin 16)) := by
    intro a ha b hb hne hab
    obtain ⟨_, h⟩ := Finset.mem_filter.mp (show a ∈ maximalMasks s from ha)
    exact hne ((h b (Finset.mem_filter.mp (show b ∈ maximalMasks s from hb)).1 hab).symm)
  obtain ⟨Q, hQ, hcoverage⟩ := exists_allowed_below_of_five_le_card maxima hanti hmax
  apply F.generated_six_of_leading_shears_except e Q hQ htrans _ M hM
  intro b hb
  obtain ⟨a, ha, hab⟩ := hcoverage b hb
  have has : a ∈ s := (Finset.mem_filter.mp (show a ∈ maximalMasks s from ha)).1
  obtain ⟨v, hv⟩ := (mem_attainableLabels (ungradedCoordinates e) W a).mp has
  obtain ⟨w, hw, hlead⟩ := exists_leading_translate_of_below e htrans v.val a b hab hv
  have hspan : translateSpan U v.val ≤ W := by
    apply Submodule.span_le.mpr
    rintro _ ⟨u, rfl⟩
    exact hW u _ v.property
  have hwW := hspan hw
  change ∃ n : N, F.displacement (⟨n.val, hN n.property⟩ : F.blockKernel) = w at hwW
  obtain ⟨n, rfl⟩ := hwW
  exact ⟨⟨n.val, hN n.property⟩, hlead⟩

theorem generated_le_six_of_normal_rank_nine_elementary_top [Finite X]
    (h16 : Nat.card I = 16) (helem : ∀ u : U, (F.blockPerm u)^2 = 1)
    (D : Subgroup U) [D.Normal] (hD : 9 ≤ normalGenerationNumber D)
    (M : Submodule (ZMod 2) (X → ZMod 2)) (hM : Stable U M) : Generated U M 6 := by
  let f := F.blockPerm.rangeRestrict
  let i := Classical.choice (Nat.card_pos_iff.mp (show 0 < Nat.card I by omega)).1
  have htop : normalGenerationNumber (D.map f) ≤ 4 :=
    F.normalGen_image_le_log_of_elementary_top i helem D 4 h16
  have hsum := normalGenerationNumber_le_add_of_le f F.blockPerm.rangeRestrict_surjective D
    le_rfl htop
  have hker : f.ker = F.blockKernel := MonoidHom.ker_rangeRestrict F.blockPerm
  rw [hker] at hsum
  exact F.generated_le_six_of_elementary_sixteen_kernel_rank_five h16 helem
    (D ⊓ F.blockKernel) inf_le_right (by omega) M hM

theorem generated_le_six_of_rank_nine_elementary_top [Finite X]
    (hU : IsPGroup 2 U) (h16 : Nat.card I = 16) (hhigh : 9 ≤ Group.rank U)
    (helem : ∀ u : U, (F.blockPerm u)^2 = 1)
    (M : Submodule (ZMod 2) (X → ZMod 2)) (hM : Stable U M) : Generated U M 6 := by
  let : Group.IsNilpotent U := hU.isNilpotent
  exact F.generated_le_six_of_normal_rank_nine_elementary_top h16 helem ⊤
    (by rwa [normalGenerationNumber_top_eq_rank]) M hM

end Erdos1162.CyclicBlockCoordinates
end M547

noncomputable section M562
namespace Erdos1162.CyclicBlockCoordinates

open AlgebraicNormalForm
open BinaryHeadThreeTopPaths (HeadRaises topWeight topRel_refl topRel_trans topRel_weight_lt)
open BinaryHeadFourChainCertificate
open BinaryMaximalLeadingWidth BinaryPermutationGeneration
open BinaryQuadraticRigidity (attainableLabels mem_attainableLabels)

variable {X I : Type} {U : Subgroup (Equiv.Perm X)} (F : CyclicBlockCoordinates U 2 I)

theorem generated_le_six_of_rank_four_common_top
    (e : I ≃ Fin 16)
    (htranslations : ∀ i : Fin 4, ∃ u : U, ∀ j, F.blockPerm u⁻¹ (e.symm j) = e.symm (translate j i))
    (hextra : ∃ u : U, ∀ j, F.blockPerm u⁻¹ (e.symm j) = e.symm (shear j))
    [Fact (Nat.Prime 2)]
    (K : Subgroup U) [K.Normal] (hK : K ≤ F.blockKernel) (hRank : 4 ≤ normalGenerationNumber K)
    (M : Submodule (ZMod 2) (X → ZMod 2)) (hM : Stable U M) : Generated U M 6 := by
  classical
  let : MulAction U I := MulAction.compHom I F.blockPerm
  let N := F.normalSpace K hK
  let C := ungradedCoordinates e
  let A := attainableLabels C N
  let Covers (s : Finset (Fin 16)) := ∀ a ∈ A, ∃ b ∈ s, HeadRaises b a
  have hexists : ∃ n : ℕ, ∃ s : Finset (Fin 16), s ⊆ A ∧ s.card = n ∧ Covers s :=
    ⟨A.card, A, fun _ ha => ha, rfl, fun a ha => ⟨a, ha, topRel_refl a⟩⟩
  obtain ⟨s, hs, hsize, hcover⟩ := Nat.find_spec hexists

  have hanti : IsAntichain HeadRaises (s : Set (Fin 16)) := by
    intro a ha b hb hne hab
    have herase : Covers (s.erase b) := by
      intro c hc
      obtain ⟨d, hd, hdc⟩ := hcover c hc
      rcases eq_or_ne d b with rfl | hdb
      · exact ⟨a, Finset.mem_erase.mpr ⟨hne, ha⟩, topRel_trans _ _ _ hab hdc⟩
      · exact ⟨d, Finset.mem_erase.mpr ⟨hdb, hd⟩, hdc⟩
    have hmin : Nat.find hexists ≤ (s.erase b).card :=
      Nat.find_min' hexists ⟨s.erase b, (Finset.erase_subset _ _).trans hs, rfl, herase⟩
    exact (not_le_of_gt (Finset.card_erase_lt_of_mem hb)) (hsize.trans_le hmin)
  have hgen : Generated U N s.card := by
    let index : Fin s.card ≃ ↥s := s.equivFin.symm
    have hseed (j : Fin s.card) : ∃ v : N, IsLeadingCoordinate C v.val (index j).val :=
      (mem_attainableLabels C N _).mp (hs (index j).property)
    let seed (j : Fin s.card) : N := (hseed j).choose
    apply generated_of_leading_seeds U N (F.binary_normalSpace_stable K hK) C
      (ungradedCoordinates_injective e) seed
    intro v hv a ha
    obtain ⟨b, hb, hba⟩ := hcover a ((mem_attainableLabels C N a).mpr ⟨⟨v, hv⟩, ha⟩)
    obtain ⟨j, hj⟩ := index.surjective ⟨b, hb⟩
    have hlead : IsLeadingCoordinate C (seed j).val (index j).val := (hseed j).choose_spec
    rw [hj] at hlead
    exact ⟨j, F.exists_leading_translate_of_headRaises e htranslations hextra (seed j).val hba hlead⟩
  have hcard : 4 ≤ s.card := hRank.trans (F.normalGen_le_of_binary_generated K hK s.card hgen)
  obtain ⟨c, hc⟩ := antichain_contains_labels s hanti hcard
  have hlift (j : Fin 4) : ∃ u : F.blockKernel,
      IsLeadingPosition (ungradedCoordinates e (F.displacement u)) (labels c j) := by
    obtain ⟨⟨v, hv⟩, hlead⟩ := (mem_attainableLabels C N _).mp (hs (hc j))
    change ∃ u : K, F.displacement (⟨u.val, hK u.property⟩ : F.blockKernel) = v at hv
    obtain ⟨u, rfl⟩ := hv
    exact ⟨⟨u.val, hK u.property⟩, hlead⟩
  exact F.generated_of_ranked_pair_words e (labels c) (colour c) (rank c)
    (fun a b hrank hcolour => exists_pair_path_of_same_colour_rank_le c a b hcolour hrank)
    htranslations hextra hlift M hM

end Erdos1162.CyclicBlockCoordinates
end M562

section M606
open Equiv Filter

namespace Erdos1162

theorem bounded_coarse_count_of_canonical_binary_words (T : ℕ)
    (hword : ∃ A : ℝ, 0 ≤ A ∧ CanonicalBinaryFixedWordBound T A) (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, (Nat.card (BoundedOrbitCount.Family T n):ℝ) ≤
      (2:ℝ)^((1/16+δ)*(n:ℝ)^2) := by
  obtain ⟨A,hA,hword⟩ := hword
  obtain ⟨B,hB,hBin⟩ := bounded_binary_card_of_fixed_word_count
    ⟨A,hA,BinaryFixedWordBound.of_canonical hword⟩
  obtain ⟨D,hD,hOdd⟩ := exists_card_boundedOddNilpotentFamily_le T
  have hNil := bounded_nilpotent_card_of_binary_and_odd hB hD hBin hOdd
  exact BoundedOrbitCount.coarse_of_labelled_nilpotent_count T (B+D+5) (by positivity) hNil δ hδ

end Erdos1162
end M606

section M682
open Equiv

namespace Erdos1162

abbrev ProfileActionProduct {R : ℕ} {ε : Bool} (p : ↥(profileFiber R ε)) :=
  (i : ProfileBlock ε p.val) → (profileBlock i.1).group

noncomputable def profileProductQuotient {R : ℕ} {ε : Bool} (p : ↥(profileFiber R ε)) :
    ProfileActionProduct p →*
      ((i : ProfileBlock ε p.val) → Multiplicative (Fin (profileOrbitRank i.1) → ZMod 2)) :=
  blockMap (fun i : ProfileBlock ε p.val => (profileBlock i.1).quotient)

noncomputable def profileProductRealization {R : ℕ} {ε : Bool} (p : ↥(profileFiber R ε))
    (l : ProfileLayout ε p.val) (J : Subgroup (ProfileActionProduct p)) :
    Subgroup (Perm (Fin (2*R+ε.toNat))) :=
  J.map ((labelledPermHom (profilePointLabel p l)).comp
    (blockMap (fun i : ProfileBlock ε p.val => (profileBlock i.1).group.subtype)))

def HasFullProfileProductProjections {R : ℕ} {ε : Bool} (p : ↥(profileFiber R ε))
    (J : Subgroup (ProfileActionProduct p)) : Prop :=
  ∀ i : ProfileBlock ε p.val, Function.Surjective (fun x : J => x.val i)

def HasRealizedCriticalProfile (n : ℕ) (H : Subgroup (Perm (Fin n))) : Prop :=
  ∃ (p : ↥(profileFiber (n/2) (decide (n %2=1)))) (l : ProfileLayout (decide (n %2=1)) p.val)
    (J : Subgroup (ProfileActionProduct p)), HasFullProfileProductProjections p J ∧
      subgroupDegreeEquiv (degree_from_rank_parity n) (profileProductRealization p l J) = H

theorem configurationQuotientSubgroup_surjective {R : ℕ} {ε : Bool}
    (p : ↥(profileFiber R ε)) : Function.Surjective (configurationQuotientSubgroup p) := by
  intro T
  let q := (configurationQuotientEquiv p).toMonoidHom
  let A := AddSubgroup.toSubgroup.symm (T.comap q)
  let U := AddSubgroup.toZModSubmodule 2 A
  refine ⟨U, ?_⟩
  change U.toAddSubgroup.toSubgroup.map q = T
  have hU : U.toAddSubgroup.toSubgroup = T.comap q := by
    change (AddSubgroup.toZModSubmodule 2 A).toAddSubgroup.toSubgroup = T.comap q
    rw [AddSubgroup.toZModSubmodule_toAddSubgroup]
    exact AddSubgroup.toSubgroup.apply_symm_apply _
  rw [hU, Subgroup.map_comap_eq_self_of_surjective (configurationQuotientEquiv p).surjective]

theorem profileProductRealization_eq_canonical_of_kernel_le {R : ℕ} {ε : Bool}
    (p : ↥(profileFiber R ε)) (l : ProfileLayout ε p.val)
    (J : Subgroup (ProfileActionProduct p)) (hJ : HasFullProfileProductProjections p J)
    (hker : (profileProductQuotient p).ker ≤ J) :
    ∃ (U : Submodule (ZMod 2) (Fin R → ZMod 2)) (_hU : ConfigurationFull (⟨p,l,U⟩ : LabelledConfiguration R ε)),
      realizeProfileConfiguration profileBlock ⟨p,l,U⟩ = profileProductRealization p l J := by
  let q := profileProductQuotient p
  obtain ⟨U,hU⟩ := configurationQuotientSubgroup_surjective p (J.map q)
  have hfull : ConfigurationFull (⟨p,l,U⟩ : LabelledConfiguration R ε) := by
    intro i
    apply (configurationQuotientSubgroup_full_iff p U i).mp
    rw [hU]
    intro v
    obtain ⟨x,hx⟩ := (profileBlock i.1).quotient_surjective v
    obtain ⟨g,hg⟩ := hJ i x
    exact ⟨⟨q g.val,⟨g.val,g.property,rfl⟩⟩, (congrArg (profileBlock i.1).quotient hg).trans hx⟩
  refine ⟨U,hfull,?_⟩
  unfold realizeProfileConfiguration realizeBlockLift profileProductRealization
  change ((configurationQuotientSubgroup p U).comap q).map _ = J.map _
  rw [hU,Subgroup.comap_map_eq_self hker]

abbrev NoncanonicalProfileProduct {R : ℕ} {ε : Bool} (p : ↥(profileFiber R ε)) :=
  {J : Subgroup (ProfileActionProduct p) //
    HasFullProfileProductProjections p J ∧ ¬ (profileProductQuotient p).ker ≤ J}

theorem card_realized_critical_outside_le (n : ℕ) :
    Nat.card {H : Subgroup (Perm (Fin n)) //
      HasRealizedCriticalProfile n H ∧ H ∉ Set.range (configurationEmbedding n)} ≤
      Nat.card (Σ p : ↥(profileFiber (n/2) (decide (n %2=1))),
        ProfileLayout (decide (n %2=1)) p.val × NoncanonicalProfileProduct p) := by
  classical
  let A := {H : Subgroup (Perm (Fin n)) //
    HasRealizedCriticalProfile n H ∧ H ∉ Set.range (configurationEmbedding n)}
  let B := Σ p : ↥(profileFiber (n/2) (decide (n %2=1))),
    ProfileLayout (decide (n %2=1)) p.val × NoncanonicalProfileProduct p
  let realize (x : B) := subgroupDegreeEquiv (degree_from_rank_parity n)
    (profileProductRealization x.1 x.2.1 x.2.2.val)
  have hmark (H : A) : ∃ x : B, realize x = H.val := by
    obtain ⟨p,l,J,hJ,hr⟩ := H.property.1
    have hker : ¬ (profileProductQuotient p).ker ≤ J := by
      intro hk
      obtain ⟨U,hU,hphys⟩ := profileProductRealization_eq_canonical_of_kernel_le p l J hJ hk
      apply H.property.2
      refine ⟨⟨⟨p,l,U⟩,hU⟩,?_⟩
      change subgroupDegreeEquiv (degree_from_rank_parity n)
          (realizeProfileConfiguration profileBlock ⟨p,l,U⟩) = H.val
      rw [hphys]
      exact hr
    exact ⟨⟨p,l,J,hJ,hker⟩,hr⟩
  let encode (H : A) := (hmark H).choose
  exact Nat.card_le_card_of_injective encode
    (fun H K h => Subtype.ext ((hmark H).choose_spec.symm.trans
      ((congrArg realize h).trans (hmark K).choose_spec)))

end Erdos1162
end M682

section M715
namespace Erdos1162

theorem jointProjectionDeficientRealizedRatio_le (n w : ℕ) :
    subgroupFamilyRatio n (fun H => ∃ x : DegreeConfiguration n,
      ¬ ConfigurationJointFull w x ∧ configurationRealization n x = H) ≤
      10*(2:ℝ)^(4*w)*(w+1)*((n:ℝ)+1)^w*(2:ℝ)^(-(n:ℝ)/8) := by
  let A := {x : DegreeConfiguration n // ¬ ConfigurationJointFull w x}
  let B := {H : Subgroup (Equiv.Perm (Fin n)) // ∃ x : DegreeConfiguration n,
    ¬ ConfigurationJointFull w x ∧ configurationRealization n x = H}
  let f (x : A) : B := ⟨configurationRealization n x.val,x.val,x.property,rfl⟩
  have hf : Function.Surjective f := by
    intro H
    obtain ⟨x,hx,hH⟩ := H.property
    exact ⟨⟨x,hx⟩,Subtype.ext hH⟩
  have hc : (Nat.card B:ℝ) ≤ Nat.card A := by
    exact_mod_cast Nat.card_le_card_of_surjective f hf
  rw [subgroupFamilyRatio,← card_configuration_eq_benchmark]
  apply (div_le_div_of_nonneg_right hc (by positivity)).trans
  exact configurationJointFull_failure_le_degree n w (decide (n % 2 = 1))

end Erdos1162
end M715

section M737
open Equiv Filter MulAction
open scoped BigOperators

namespace Erdos1162

theorem even_ambient_row_of_predecessor
    (a q : ℕ → ℝ) (ha : ∀ m, 0 ≤ a m)
    (p : ℕ) (D : ℝ) (hD : 0 ≤ D)
    (hrow : ∀ᶠ n : ℕ in atTop,
      q n ≤
        D*((n+1:ℕ):ℝ)^p*(2:ℝ)^(-(((n-1)%2:ℕ):ℝ)/4*((n-1:ℕ):ℝ)) *
          a (n-1)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop, Even n →
      q n ≤
        K*(2:ℝ)^(-(1/16:ℝ)*n)/n *
          ∑ m ∈ Finset.range n, a m := by
  refine ⟨D*(2:ℝ)^(p+1),by positivity,?_⟩
  filter_upwards [hrow, eventually_ge_atTop 2,
    eventually_shifted_pow_le_mul_two_rpow 1 (p+1) (show (0:ℝ) < 1/8 by norm_num)]
    with n hn h₂ hpoly heven
  have hp : (n-1)%2 = 1 := by
    obtain ⟨k,hk⟩ := heven
    omega
  have hnpos : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hsum : a (n-1) ≤
      ∑ m ∈ Finset.range n, a m :=
    Finset.single_le_sum (f := a) (fun m _ => ha m)
      (Finset.mem_range.mpr (by omega))
  have he : (2:ℝ)^(-(((n-1)%2:ℕ):ℝ)/4*((n-1:ℕ):ℝ)) ≤
      (2:ℝ)^(-(1/8:ℝ)*n) := by
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    rw [hp,Nat.cast_one,Nat.cast_sub (by omega : 1 ≤ n),Nat.cast_one]
    linarith [show (2:ℝ) ≤ n by exact_mod_cast h₂]
  have hpow : ((n+1:ℕ):ℝ)^p*(2:ℝ)^(-(1/8:ℝ)*n) ≤
      (2:ℝ)^(p+1)*(2:ℝ)^(-(1/16:ℝ)*n)/n := by
    apply (le_div_iff₀ hnpos).mpr
    calc
      _ = ((((n+1:ℕ):ℝ)^p)*(n:ℝ))*(2:ℝ)^(-(1/8:ℝ)*n) := by ring
      _ ≤ ((n+1:ℕ):ℝ)^(p+1)*(2:ℝ)^(-(1/8:ℝ)*n) := by
        rw [pow_succ]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.le_succ n) (by positivity))
          (by positivity)
      _ ≤ _ := by
        have h := mul_le_mul_of_nonneg_right hpoly
          (by positivity : (0:ℝ) ≤ (2:ℝ)^(-(1/8:ℝ)*n))
        rw [mul_assoc,← Real.rpow_add (by norm_num),
          show (1/8:ℝ)*n/2+-(1/8:ℝ)*n = -(1/16:ℝ)*n by ring] at h
        simpa only [Nat.reduceAdd, Nat.cast_ofNat] using h
  calc
    _ ≤ (D*(((n+1:ℕ):ℝ)^p*(2:ℝ)^(-(((n-1)%2:ℕ):ℝ)/4*((n-1:ℕ):ℝ)))) *
          a (n-1) := by
      simpa only [mul_assoc] using hn
    _ ≤ (D*((2:ℝ)^(p+1)*(2:ℝ)^(-(1/16:ℝ)*n)/n)) *
          ∑ m ∈ Finset.range n, a m := by
      refine mul_le_mul (mul_le_mul_of_nonneg_left ?_ hD) hsum (ha (n-1))
        (by positivity)
      exact (mul_le_mul_of_nonneg_left he (by positivity)).trans hpow
    _ = _ := by ring

theorem primitive_nonabelian_minimal_normal_even_ambient_row
    {w : ℕ} (U : Subgroup (Perm (Fin w))) (hU : IsPreprimitive U (Fin w)) (x : Fin w)
    (M : Subgroup U) [M.Normal]
    (hmin : ∀ K : Subgroup U, K.Normal → K ≤ M → K = ⊥ ∨ K = M)
    (hnc : ¬ IsMulCommutative M) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop, Even n →
      subgroupFamilyRatio n (fun H => ∃ u, InducesLocalAction H u U) ≤
        K*(2:ℝ)^(-(1/16:ℝ)*n)/n *
          ∑ m ∈ Finset.range n, subgroupFamilyRatio m (fun _ => True) := by
  let : IsPretransitive M (Fin w) := primitive_nonabelian_normal_isPretransitive U hU M hnc
  obtain ⟨D⟩ := nonempty_directPowerDecomposition_of_minimal M hnc hmin
  let L : Subgroup (Perm (Fin (w-1))) := pointStabilizerComparator U x
  obtain ⟨f,hf⟩ := quotient_has_point_stabilizer_comparator U x M
  let A := semisimpleCoverWeight (U ⧸ M) D 0
  let d := 2*D.n
  have hcomp (b : ℕ) (J : Subgroup (Perm (Fin b))) :
      Nat.card (OrbitQuotientMap J U) ≤ (A*(b+1)^d)*Nat.card (OrbitQuotientMap J L) := by
    simpa only [A,d,semisimpleCoverWeight,Nat.zero_add,one_pow,mul_one] using
      orbitQuotientMap_le_semisimple_cover J M D L f hf
  have hw : 0 < w := Nat.zero_lt_of_lt x.isLt
  have hrow := subgroupFamilyRatio_le_marked_predecessor_parity (D := A) (d := d)
    hw U L (fun _ _ => True) (fun _ _ _ => trivial) hcomp
  exact even_ambient_row_of_predecessor (fun n => subgroupFamilyRatio n (fun _ => True))
    (fun n => subgroupFamilyRatio n (fun H => ∃ u, InducesLocalAction H u U))
    (fun m => familyRatio_nonneg m _) (w+d+3) (64*(A:ℝ)) (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) hrow

end Erdos1162
end M737

section M747
open Filter

namespace Erdos1162

theorem eventually_cyclicFour_small_profile_overhead_le (k : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ a : ℕ, a < 64*(Nat.log 2 n+1) →
      ((n:ℝ)+1)^3 * (2*((n:ℝ)+1))^(2*a+1) *
          (Nat.card (Submodule (ZMod 2) (Fin a → ZMod 2)):ℝ) * (2:ℝ)^(92-(n:ℝ)/4) ≤
        1/((n+1:ℕ):ℝ)^k := by
  filter_upwards [eventually_mixed_packet_log_square (4*(k+1450))] with n hn
  intro a ha
  let l := Nat.log 2 n+1
  let x : ℝ := (n:ℝ)+1
  let G : ℝ := Nat.card (Submodule (ZMod 2) (Fin a → ZMod 2))
  have hlog : (4:ℝ)*((k:ℝ)+1450)*(l:ℝ)^2 ≤ n := by exact_mod_cast hn
  have ha' : (a:ℝ) ≤ 64*(l:ℝ) := by exact_mod_cast ha.le
  have hl : (1:ℝ) ≤ l := by exact_mod_cast (Nat.succ_pos (Nat.log 2 n))
  have hlsq : (l:ℝ) ≤ (l:ℝ)^2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hl) (Nat.cast_nonneg (α := ℝ) l)]
  have hx : x ≤ (2:ℝ)^l := by
    have h : n+1 ≤ 2^l := Nat.succ_le_of_lt (Nat.lt_pow_succ_log_self (by decide) n)
    dsimp only [x]
    exact_mod_cast h
  have h2x : 2*x ≤ (2:ℝ)^(l+1) := by
    rw [pow_succ']
    exact mul_le_mul_of_nonneg_left hx (by norm_num)
  have hpow : x^(k+3) ≤ (2:ℝ)^((l:ℝ)*((k:ℝ)+3)) := by
    have h := pow_le_pow_left₀ (show 0 ≤ x by dsimp [x]; positivity) hx (k+3)
    have hcast : ((k+3:ℕ):ℝ) = (k:ℝ)+3 := by norm_num
    rw [← pow_mul, ← Real.rpow_natCast (2:ℝ) (l*(k+3)), Nat.cast_mul, hcast] at h
    exact h
  have h2pow : (2*x)^(2*a+1) ≤ (2:ℝ)^(((l:ℝ)+1)*(2*(a:ℝ)+1)) := by
    have h := pow_le_pow_left₀ (show 0 ≤ 2*x by dsimp [x]; positivity) h2x (2*a+1)
    rw [← pow_mul, ← Real.rpow_natCast (2:ℝ) ((l+1)*(2*a+1)), Nat.cast_mul] at h
    push_cast at h
    exact h
  have hG : G ≤ (2:ℝ)^((a:ℝ)+2+(a:ℝ)^2/4) := by
    have ha2 : (a:ℝ)+1 ≤ (2:ℝ)^a := by exact_mod_cast Nat.succ_le_of_lt a.lt_two_pow_self
    apply (card_binarySubspace_le_quadratic a).trans
    rw [Real.rpow_add (by norm_num : (0:ℝ)<2)]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    rw [Real.rpow_add (by norm_num : (0:ℝ)<2), Real.rpow_natCast,
      show (2:ℝ)^(2:ℝ) = 4 by norm_num, mul_comm ((2:ℝ)^a) 4]
    exact mul_le_mul_of_nonneg_left ha2 (by norm_num)
  let E : ℝ := (l:ℝ)*((k:ℝ)+3)+((l:ℝ)+1)*(2*(a:ℝ)+1)+
    ((a:ℝ)+2+(a:ℝ)^2/4)+(92-(n:ℝ)/4)
  have hE : E ≤ 0 := by
    have hk := mul_le_mul_of_nonneg_right hlsq (show 0 ≤ (k:ℝ)+3 by positivity)
    have hm : ((l:ℝ)+1)*(2*(a:ℝ)+1) ≤ 258*(l:ℝ)^2 := by
      calc
        _ ≤ (2*(l:ℝ))*(129*(l:ℝ)) :=
          mul_le_mul (by linarith only [hl]) (by linarith only [hl,ha'])
            (by positivity) (by positivity)
        _ = _ := by ring
    have hasq := pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) a) ha' 2
    have hc : (a:ℝ)+94 ≤ 158*(l:ℝ)^2 := by linarith only [ha',hl,hlsq]
    dsimp only [E]
    nlinarith only [hlog,hk,hm,hasq,hc,sq_nonneg (l:ℝ)]
  rw [Nat.cast_succ]
  apply (le_div_iff₀ (by positivity : 0 < x^k)).mpr
  change x^3*(2*x)^(2*a+1)*G*(2:ℝ)^(92-(n:ℝ)/4)*x^k ≤ 1
  calc
    _ = x^(k+3)*(2*x)^(2*a+1)*G*(2:ℝ)^(92-(n:ℝ)/4) := by
      rw [pow_add]
      ring
    _ ≤ (2:ℝ)^((l:ℝ)*((k:ℝ)+3)) * (2:ℝ)^(((l:ℝ)+1)*(2*(a:ℝ)+1)) *
        (2:ℝ)^((a:ℝ)+2+(a:ℝ)^2/4) * (2:ℝ)^(92-(n:ℝ)/4) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact mul_le_mul (mul_le_mul hpow h2pow (by dsimp [x]; positivity) (by positivity)) hG
        (by dsimp [G]; positivity) (by positivity)
    _ = (2:ℝ)^E := by
      rw [← Real.rpow_add (by norm_num : (0:ℝ)<2), ← Real.rpow_add (by norm_num : (0:ℝ)<2),
        ← Real.rpow_add (by norm_num : (0:ℝ)<2)]
    _ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) hE

end Erdos1162
end M747

section M800
open Equiv
open scoped IsMulCommutative MonoidAlgebra

namespace Erdos1162

open WreathProduct

theorem SubrepresentationsGeneratedByAtMost.of_finrank_le {k G V : Type*} [Field k] [Group G]
    [AddCommGroup V] [Module k V] [FiniteDimensional k V] (ρ : Representation k G V) {t : ℕ}
    (h : Module.finrank k V ≤ t) : SubrepresentationsGeneratedByAtMost ρ t := by
  intro W
  let b := Module.finBasis k W.toSubmodule
  have hW : Module.finrank k W.toSubmodule ≤ t := (Submodule.finrank_le _).trans h
  refine GeneratedByAtMost.iff_forall_subrepresentation.mpr
    ⟨fun j => if hj : (j : ℕ) < Module.finrank k W.toSubmodule then b ⟨j,hj⟩ else 0,
      fun W' hW' v => ?_⟩
  have hspan : Submodule.span k (Set.range b) ≤ W'.toSubmodule := by
    rw [Submodule.span_le]
    rintro _ ⟨j,rfl⟩
    have hj := hW' ⟨j,j.isLt.trans_le hW⟩
    beta_reduce at hj
    rwa [dite_eq_left j.isLt] at hj
  rw [b.span_eq] at hspan
  exact hspan Submodule.mem_top

theorem elementary_prime_quotient_maps_le {U Q : Type} [Group U] [Finite U] [Group Q] [Finite Q]
    (π : U →* Q) (hπ : Function.Surjective π) [IsMulCommutative π.ker]
    (p : ℕ) [Fact p.Prime] (hpow : ∀ k : π.ker, k^p = 1) (t : ℕ)
    (hcard : Nat.card π.ker ≤ p^t) :
    ∃ D : ℕ, ∀ (b : ℕ) (J : Subgroup (Perm (Fin b))),
      Nat.card (OrbitQuotientMap J U) ≤ D*p^((b/p)*t)*Nat.card (OrbitQuotientMap J Q) := by
  let := zmodModule hpow
  let : Finite (Additive π.ker) := inferInstanceAs (Finite π.ker)
  let : Module.Finite (ZMod p) (Additive π.ker) := Module.Finite.of_finite
  have hp : p.Prime := Fact.out
  have hsize : Nat.card π.ker = p ^ Module.finrank (ZMod p) (Additive π.ker) := by
    rw [← Nat.card_congr (α := Additive π.ker) Additive.toMul,
      Module.natCard_eq_pow_finrank (K := ZMod p),Nat.card_zmod]
  have hdim : Module.finrank (ZMod p) (Additive π.ker) ≤ t := by
    apply (Nat.pow_le_pow_iff_right hp.one_lt).mp
    rw [← hsize]
    exact hcard
  have hgen : SubrepresentationsGeneratedByAtMost (conjRepresentation π.ker p).dual t :=
    SubrepresentationsGeneratedByAtMost.of_finrank_le _ (by rwa [Subspace.dual_finrank_eq])
  have hsep := conjRepresentation_separates_kernel_quotients π p hpow hgen
  let D := Nat.card (OrbitFibre.InvariantKernelSubgroups π) * Nat.card π.ker ^ Group.rank Q
  refine ⟨D,fun b J => ?_⟩
  have hchar (T : OrbitFibre J Q) := permutation_prime_character_card_le hp T.exteriorKernel
  have h := quotient_maps_le_of_exterior_character_bound π hπ J hsep hchar
  simpa only [D,pow_mul] using h

theorem elementary_wreath_prime_comparison {A D D' Q I : Type}
    [Group A] [Finite A] [Group D] [Finite D] [Group D'] [Group Q] [MulAction Q I] [Finite I]
    (ρ : A →* WreathProduct D Q I) (hρ : Function.Injective ρ)
    (φ : D →* D') [IsMulCommutative φ.ker] (p : ℕ) [Fact p.Prime]
    (hpow : ∀ k : φ.ker, k^p = 1) (d : ℕ) (hcard : Nat.card φ.ker ≤ p^d) :
    ∃ C : ℕ, ∀ (b : ℕ) (J : Subgroup (Perm (Fin b))),
      Nat.card (OrbitQuotientMap J A) ≤
        C*p^((b/p)*(d*Nat.card I))*
          Nat.card (OrbitQuotientMap J (A ⧸ ((WreathProduct.map φ).comp ρ).ker)) := by
  let K := ((WreathProduct.map φ).comp ρ).ker
  let π := QuotientGroup.mk' K
  have hπ : π.ker = K := QuotientGroup.ker_mk' K
  obtain ⟨hComm,hPower⟩ := elementary_compression_kernel_properties ρ φ hρ hpow
  let : IsMulCommutative π.ker := by rw [hπ]; exact hComm
  have hpow' : ∀ k : π.ker, k^p=1 := by rw [hπ]; exact hPower
  have hcard' : Nat.card π.ker ≤ p^(d*Nat.card I) := by
    rw [hπ]
    have h := Nat.card_le_card_of_injective (fun k i => WreathProduct.kernelCoordinate ρ φ i k)
      (WreathProduct.pi_kernelCoordinate_injective hρ φ)
    rw [Nat.card_fun] at h
    exact h.trans ((Nat.pow_le_pow_left hcard _).trans_eq (pow_mul p d (Nat.card I)).symm)
  exact elementary_prime_quotient_maps_le π (QuotientGroup.mk'_surjective K) p hpow' _ hcard'

end Erdos1162
end M800

section M805
open Equiv
open scoped IsMulCommutative

namespace Erdos1162

theorem elementary_prime_quotient_maps_le_of_normal_dual_capacity {U : Type}
    [Group U] [Finite U] (K : Subgroup U) [K.Normal]
    [IsMulCommutative K] (p : ℕ) [Fact p.Prime] (hpow : ∀ k : K, k^p = 1) (t : ℕ)
    (hgen : letI := zmodModule hpow
      SubrepresentationsGeneratedByAtMost (conjRepresentation K p).dual t) :
    ∃ D : ℕ, ∀ (b : ℕ) (J : Subgroup (Perm (Fin b))),
      Nat.card (OrbitQuotientMap J U) ≤ D*p^((b/p)*t)*Nat.card (OrbitQuotientMap J (U ⧸ K)) := by
  let π := QuotientGroup.mk' K
  have hk : π.ker = K := QuotientGroup.ker_mk' K
  let := zmodModule hpow
  let : IsMulCommutative π.ker := by rw [hk]; infer_instance
  let e : π.ker ≃* Multiplicative (Additive K) := MulEquiv.subgroupCongr hk
  have hsep := separates_of_dual_generators p π e (conjRepresentation K p) id
    (fun g x => by rw [conjRepresentation_apply_eq_ofMul]; rfl) hgen
  let D := Nat.card (OrbitFibre.InvariantKernelSubgroups π) * Nat.card π.ker ^ Group.rank (U ⧸ K)
  refine ⟨D,fun b J => ?_⟩
  have hchar (T : OrbitFibre J (U ⧸ K)) := permutation_prime_character_card_le (Fact.out : p.Prime) T.exteriorKernel
  have h := quotient_maps_le_of_exterior_character_bound π (QuotientGroup.mk'_surjective K) J hsep hchar
  simpa only [D,pow_mul] using h

end Erdos1162
end M805

section M828
open scoped BigOperators

namespace Erdos1162

def tripleCoordinateCharacter {b t : ℕ} (B : Subgroup (TripleSignProduct b t))
    (i : Fin t) (g : B) : ZMod 3 :=
  tripleSignScalar (g.val.2 i)

theorem tripleCoordinateCharacter_eq_iff {b t : ℕ} (B : Subgroup (TripleSignProduct b t))
    (i j : Fin t) :
    tripleCoordinateCharacter B i = tripleCoordinateCharacter B j ↔ SameTripleSign B i j := by
  constructor
  · intro h x
    exact tripleSignScalar_injective (congrFun h x)
  · intro h
    exact funext fun x => congrArg tripleSignScalar (h x)

private noncomputable def tripleKernelSubmodule (b t : ℕ) :
    Subgroup (tripleSignMap b t).ker → Submodule (ZMod 3) (Fin t → ZMod 3) :=
  fun K => AddSubgroup.toZModSubmodule 3 (AddSubgroup.toSubgroup.symm
    (K.map (ternaryTripleKernelEquiv b t).toMonoidHom))

private theorem tripleKernelSubmodule_injective (b t : ℕ) :
    Function.Injective (tripleKernelSubmodule b t) :=
  (AddSubgroup.toZModSubmodule 3).injective.comp (AddSubgroup.toSubgroup.symm.injective.comp
    (Subgroup.map_injective (ternaryTripleKernelEquiv b t).injective))

private theorem tripleKernelSubmodule_stable {b t : ℕ} (H : Subgroup (SymmetricTripleProduct b t)) :
    ∀ (g : H.map (tripleSignMap b t)) (v : Fin t → ZMod 3),
      v ∈ tripleKernelSubmodule b t (H.subgroupOf (tripleSignMap b t).ker) →
      (fun i => tripleCoordinateCharacter (H.map (tripleSignMap b t)) i g * v i) ∈
        tripleKernelSubmodule b t (H.subgroupOf (tripleSignMap b t).ker) := by
  intro g v hv
  obtain ⟨x, hx, hxg⟩ := g.property
  let e := ternaryTripleKernelEquiv b t
  change Multiplicative.ofAdd v ∈ (H.subgroupOf (tripleSignMap b t).ker).map e.toMonoidHom at hv
  obtain ⟨y, hy, hey⟩ := hv
  change Multiplicative.ofAdd
    (fun i => tripleCoordinateCharacter (H.map (tripleSignMap b t)) i g * v i) ∈
      (H.subgroupOf (tripleSignMap b t).ker).map e.toMonoidHom
  refine ⟨MulAut.conjNormal x y, H.mul_mem (H.mul_mem hx hy) (H.inv_mem hx), ?_⟩
  apply Multiplicative.toAdd.injective
  funext i
  change (e (MulAut.conjNormal x y)).toAdd i =
    tripleSignScalar (g.val.2 i) * v i
  rw [ternaryTripleKernelEquiv_conj, hxg]
  exact congrArg (fun z : Multiplicative (Fin t → ZMod 3) =>
    tripleSignScalar (g.val.2 i) * z.toAdd i) hey

private theorem card_ternary_submodules_le (ι : Type*) [Finite ι] :
    Nat.card (Submodule (ZMod 3) (ι → ZMod 3)) ≤
      (Nat.card ι + 1) * 3 ^ ((Nat.card ι + 1)^2/4) := by
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have e : Submodule (ZMod 3) (ι → ZMod 3) ≃o
      Subgroup (Multiplicative (ι → ZMod 3)) :=
    (AddSubgroup.toZModSubmodule 3).symm.trans AddSubgroup.toSubgroup
  rw [Nat.card_congr e.toEquiv]
  exact card_subgroups_pGroup_le 3 (Nat.card ι) (by
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_fun, Nat.card_zmod])

theorem card_fixed_tripleSignImage_le_product {b t d : ℕ}
    (B : Subgroup (TripleSignProduct b t)) (hB : IsPGroup 2 B)
    {r : Fin t → Fin d} (hr : IsTripleSignChart B r) :
    Nat.card {H : Subgroup (SymmetricTripleProduct b t) // H.map (tripleSignMap b t) = B} ≤
      (∏ j : Fin d, (Nat.card {i // r i = j} + 1) *
        3 ^ ((Nat.card {i // r i = j} + 1)^2/4)) * 3^t := by
  classical
  let P (K : Subgroup (tripleSignMap b t).ker) : Prop :=
    ∀ (g : B) (v : Fin t → ZMod 3), v ∈ tripleKernelSubmodule b t K →
      (fun i => tripleCoordinateCharacter B i g * v i) ∈ tripleKernelSubmodule b t K
  have hP (H : Subgroup (SymmetricTripleProduct b t)) (hH : H.map (tripleSignMap b t) = B) :
      P (H.subgroupOf (tripleSignMap b t).ker) := by
    subst B
    exact tripleKernelSubmodule_stable H
  let enc (H : {H : Subgroup (SymmetricTripleProduct b t) // H.map (tripleSignMap b t) = B}) :
      {H : Subgroup (SymmetricTripleProduct b t) //
        H.map (tripleSignMap b t) = B ∧ P (H.subgroupOf (tripleSignMap b t).ker)} :=
    ⟨H.val, H.property, hP H.val H.property⟩
  have henc : Function.Injective enc := by
    intro H J h
    apply Subtype.ext
    exact congrArg (fun z : {H : Subgroup (SymmetricTripleProduct b t) //
      H.map (tripleSignMap b t) = B ∧ P (H.subgroupOf (tripleSignMap b t).ker)} => z.val) h
  have hodd : Odd (Nat.card (tripleSignMap b t).ker) := by
    rw [card_tripleSignMap_ker]
    exact (by decide : Odd (3 : ℕ)).pow
  have hfibre := card_fixed_image_subgroups_with_kernel_le_of_odd_ker (tripleSignMap b t)
    (tripleSignMap_surjective b t) hodd B hB P
  rw [card_tripleSignMap_ker] at hfibre
  let φ (K : {K // P K}) : signStableSubspaces (tripleCoordinateCharacter B) :=
    ⟨tripleKernelSubmodule b t K.val, K.property⟩
  have hφ : Function.Injective φ := by
    intro K L h
    exact Subtype.ext (tripleKernelSubmodule_injective b t (congrArg Subtype.val h))
  have hχ (i : Fin t) (g : B) :
      tripleCoordinateCharacter B i g = 1 ∨ tripleCoordinateCharacter B i g = -1 :=
    tripleSignScalar_eq_one_or_neg_one _
  have hchart (i j : Fin t) :
      r i = r j ↔ tripleCoordinateCharacter B i = tripleCoordinateCharacter B j :=
    (hr.2 i j).trans (tripleCoordinateCharacter_eq_iff B i j).symm
  have hcomponents := natCard_signStableSubspaces_le hχ r hchart
  apply (Nat.card_le_card_of_injective enc henc).trans (hfibre.trans ?_)
  apply Nat.mul_le_mul_right (3^t)
  exact (Nat.card_le_card_of_injective φ hφ).trans (hcomponents.trans
    (Finset.prod_le_prod (fun j _ => card_ternary_submodules_le {i // r i = j})))

theorem card_fixed_tripleSignImage_le_full {b t : ℕ}
    (B : Subgroup (TripleSignProduct b t)) (hB : IsPGroup 2 B) :
    Nat.card {H : Subgroup (SymmetricTripleProduct b t) // H.map (tripleSignMap b t) = B} ≤
      ((t+1)*3^((t+1)^2/4))*3^t := by
  let P : Subgroup (tripleSignMap b t).ker → Prop := fun _ => True
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hodd : Odd (Nat.card (tripleSignMap b t).ker) := by
    rw [card_tripleSignMap_ker]
    exact (by decide : Odd (3 : ℕ)).pow
  have h := card_fixed_image_subgroups_with_kernel_le_of_odd_ker (tripleSignMap b t)
    (tripleSignMap_surjective b t) hodd B hB P
  simpa only [P, and_true, Nat.card_subtype_true, card_tripleSignMap_ker] using h.trans
    (Nat.mul_le_mul_right _ (show Nat.card {K // P K} ≤ _ from
      (Nat.card_le_card_of_injective Subtype.val Subtype.val_injective).trans
        (card_subgroups_pGroup_le 3 t (card_tripleSignMap_ker b t))))

end Erdos1162
end M828

section M862
open Filter
open scoped Topology

namespace Erdos1162

def negligibleSubgroupCases (n : ℕ) (H : Subgroup (Equiv.Perm (Fin n))) : Prop :=
  Group.rank H ≤ lowRankCutoff n ∨ IsGeneratedOverLargePrime n H ∨ IsBoundedRankBiprime n H ∨
    (Odd (Nat.card H) ∧ AbelianOrbit.RegularOrbitImages H) ∨ IsMulCommutative H ∨
    H.index ≤ lowIndexCutoff n

theorem negligibleSubgroupCases_div_benchmark_tendsto :
    Tendsto (fun n => subgroupFamilyRatio n (negligibleSubgroupCases n)) atTop (𝓝 0) :=
  subgroupFamilyRatio_union_tendsto lowRankSubgroupCount_div_benchmark_tendsto <|
    subgroupFamilyRatio_union_tendsto generatedOverLargePrimeCount_div_benchmark_tendsto <|
      subgroupFamilyRatio_union_tendsto boundedRankBiprimeCount_div_benchmark_tendsto <|
        subgroupFamilyRatio_union_tendsto regularOddSubgroupCount_div_benchmark_tendsto <|
          subgroupFamilyRatio_union_tendsto abelianSubgroupCount_div_benchmark_tendsto
            lowIndex_subgroupFamilyRatio_tendsto_zero

theorem fraction_negligibleSubgroupCases_tendsto :
    Tendsto (fun n => fraction n (negligibleSubgroupCases n)) atTop (𝓝 0) :=
  fraction_tendsto_zero_of_subgroupFamilyRatio _ negligibleSubgroupCases_div_benchmark_tendsto

def RemainingSubgroupsNegligible : Prop :=
  Tendsto (fun n => subgroupFamilyRatio n (fun H =>
    H ∉ Set.range (configurationRealization n) ∧ ¬negligibleSubgroupCases n H)) atTop (𝓝 0)

theorem subgroupCountingAsymptotic_iff_remaining :
    SubgroupCountingAsymptotic ↔ RemainingSubgroupsNegligible :=
  subgroupCountingAsymptotic_iff_outside_realizations _ negligibleSubgroupCases_div_benchmark_tendsto

end Erdos1162
end M862

section M875
open Filter

namespace Erdos1162

theorem odd_uniform_marker_comparison_budget :
    ∀ᶠ n : ℕ in atTop, ∀ b t d : ℕ, n = b+3*t → 3 ≤ t → Odd t → 1 ≤ d → d ≤ t →
      let q : ℝ := (if 5*d ≤ 4*t then (2/5 : ℝ) else 2/125) * (t:ℝ)^2 + 5*t
      (((n:ℝ)^(3*t) * (t:ℝ)^t * (3:ℝ)^t * (2:ℝ)^q) *
        (subgroupCountBenchmark (b+2*d) / subgroupCountBenchmark n)) ≤
          24576 * (2:ℝ)^(-(t:ℝ)*n/7200) := by
  filter_upwards [marker_comparison_eventually_le 12,
    eventually_shifted_pow_le_mul_two_rpow 1 7 (c := 1/7200) (by norm_num)] with n hEven hdec
  intro b t d hn ht hOdd hd₁ hd
  let p := t-1
  let e := d-1
  let m := b+2*d
  let C : ℝ := ((n+1:ℕ):ℝ)
  let q : ℝ := (if 5*d ≤ 4*t then (2/5 : ℝ) else 2/125) * (t:ℝ)^2 + 5*t
  let q' : ℝ := q+p
  let V : ℝ := (n:ℝ)^(3*t) * (t:ℝ)^t * (3:ℝ)^t * (2:ℝ)^q
  let W : ℝ := (n:ℝ)^(3*p) * (p:ℝ)^p * (3:ℝ)^p * (2:ℝ)^q'
  change V * (subgroupCountBenchmark m / subgroupCountBenchmark n) ≤ _
  have hp : 2 ≤ p := by dsimp [p]; omega
  have htp : t = p+1 := by dsimp [p]; omega
  have htp' : (t:ℝ) = (p:ℝ)+1 := by exact_mod_cast htp
  have hp' : (2:ℝ) ≤ p := by exact_mod_cast hp
  have hdp : e ≤ p := by dsimp [p, e]; omega
  have hparity : Even p := by
    obtain ⟨j,hj⟩ := hOdd
    exact ⟨j,by dsimp [p]; omega⟩
  have hdeg : n = (b+3)+3*p := by dsimp [p]; omega
  have hm : (b+3)+2*e = m+1 := by dsimp [e, m]; omega
  have hcoeff : (if 5*d ≤ 4*t then (2/5 : ℝ) else 2/125) ≤
      (if 5*e ≤ 4*p then (2/5 : ℝ) else 2/125) := by
    by_cases h : 5*d ≤ 4*t
    · have h' : 5*e ≤ 4*p := by dsimp [e,p]; omega
      simp only [ite_eq_left h, ite_eq_left h', le_refl]
    · simp only [ite_eq_right h]
      split_ifs <;> norm_num
  have hq₀ : q' ≤ (if 5*d ≤ 4*t then (2/5 : ℝ) else 2/125) * (p:ℝ)^2 + 12*p := by
    dsimp only [q', q]
    rw [htp']
    split_ifs <;> nlinarith only [hp']
  have hq' : q' ≤ (if 5*e ≤ 4*p then (2/5 : ℝ) else 2/125) * (p:ℝ)^2 + 12*p :=
    hq₀.trans (add_le_add
      (mul_le_mul_of_nonneg_right hcoeff (sq_nonneg (p:ℝ))) le_rfl)
  have hbudget := hEven (b+3) p e q' hdeg hp hparity hdp hq'
  rw [hm] at hbudget
  have hW : W * (subgroupCountBenchmark (m+1) / subgroupCountBenchmark n) ≤
      (2:ℝ)^(-(p:ℝ)*n/2400) := hbudget
  have hpowT : (t:ℝ)^t ≤ (t:ℝ) * ((p:ℝ)^p * (2:ℝ)^p) := by
    have hbase : (t:ℝ) ≤ (p:ℝ)*2 := by exact_mod_cast (show t ≤ p*2 by omega)
    calc
      _ = (t:ℝ)*(t:ℝ)^p := by
        calc
          _ = (t:ℝ)^(p+1) := congrArg (fun k : ℕ => (t:ℝ)^k) htp
          _ = _ := pow_succ' _ _
      _ ≤ (t:ℝ)*(((p:ℝ)*2)^p) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hbase _) (by positivity)
      _ = _ := by rw [mul_pow]
  have hpowN : (n:ℝ)^(3*t) = (n:ℝ)^(3*p)*(n:ℝ)^3 := by
    rw [show 3*t = 3*p+3 by omega, pow_add]
  have hpow3 : (3:ℝ)^t = (3:ℝ)^p*3 := by
    calc
      _ = (3:ℝ)^(p+1) := congrArg (fun k : ℕ => (3:ℝ)^k) htp
      _ = _ := pow_succ _ _
  have hV : V ≤ (3*(n:ℝ)^3*t)*W := by
    calc
      _ = ((n:ℝ)^(3*p)*(n:ℝ)^3) * (t:ℝ)^t * ((3:ℝ)^p*3) * (2:ℝ)^q := by
        dsimp only [V]
        rw [hpowN, hpow3]
      _ ≤ ((n:ℝ)^(3*p)*(n:ℝ)^3) * ((t:ℝ)*((p:ℝ)^p*(2:ℝ)^p)) *
          ((3:ℝ)^p*3) * (2:ℝ)^q :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hpowT (by positivity)) (by positivity)) (by positivity)
      _ = _ := by
        dsimp only [W]
        rw [show (2:ℝ)^q' = (2:ℝ)^q*(2:ℝ)^p by
          dsimp only [q']
          rw [Real.rpow_add (by norm_num : (0:ℝ)<2), Real.rpow_natCast]]
        ring
  have hmC : (m:ℝ)+2 ≤ C := by
    change (m:ℝ)+2 ≤ ((n+1:ℕ):ℝ)
    exact_mod_cast (show m+2 ≤ n+1 by dsimp [m]; omega)
  have hpred : subgroupCountBenchmark m / subgroupCountBenchmark (m+1) ≤ 64*C^3 := by
    have hexp : (2:ℝ)^(-((m %2:ℕ):ℝ)/4*m) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
        (mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg
          (neg_nonpos.mpr (Nat.cast_nonneg _)) (by norm_num)) (Nat.cast_nonneg _))
    calc
      _ ≤ 64*((m:ℝ)+2)^3*(2:ℝ)^(-((m %2:ℕ):ℝ)/4*m) :=
        benchmark_predecessor_div_le_parity m
      _ ≤ 64*((m:ℝ)+2)^3 := mul_le_of_le_one_right (by positivity) hexp
      _ ≤ 64*C^3 := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) hmC 3) (by norm_num)
  have hratio : subgroupCountBenchmark m / subgroupCountBenchmark n =
      (subgroupCountBenchmark m / subgroupCountBenchmark (m+1)) *
        (subgroupCountBenchmark (m+1) / subgroupCountBenchmark n) := by
    field_simp [(subgroupCountBenchmark_pos (m+1)).ne', (subgroupCountBenchmark_pos n).ne']
  have hpoly : (3*(n:ℝ)^3*t)*(64*C^3) ≤ 192*C^7 := by
    have hnC : (n:ℝ) ≤ C := by
      change (n:ℝ) ≤ ((n+1:ℕ):ℝ)
      exact_mod_cast Nat.le_succ n
    have htC : (t:ℝ) ≤ C :=
      (show (t:ℝ) ≤ n by exact_mod_cast (show t ≤ n by omega)).trans hnC
    calc
      _ ≤ (3*C^3*C)*(64*C^3) := by
        have hpN := pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) n) hnC 3
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul (mul_le_mul_of_nonneg_left hpN (by norm_num)) htC
            (Nat.cast_nonneg _) (by positivity)) (by positivity)
      _ = _ := by ring
  have hRpos : 0 ≤ subgroupCountBenchmark m / subgroupCountBenchmark (m+1) :=
    div_nonneg (subgroupCountBenchmark_pos _).le (subgroupCountBenchmark_pos _).le
  have hQpos : 0 ≤ subgroupCountBenchmark (m+1) / subgroupCountBenchmark n :=
    div_nonneg (subgroupCountBenchmark_pos _).le (subgroupCountBenchmark_pos _).le
  have hWpos : 0 ≤ W := by dsimp [W]; positivity
  have hsmall : V * (subgroupCountBenchmark m / subgroupCountBenchmark n) ≤
      (192*C^7)*(2:ℝ)^(-(p:ℝ)*n/2400) := by
    rw [hratio]
    calc
      _ ≤ ((3*(n:ℝ)^3*t)*W)*(64*C^3*(subgroupCountBenchmark (m+1) / subgroupCountBenchmark n)) :=
        mul_le_mul hV (mul_le_mul_of_nonneg_right hpred hQpos) (mul_nonneg hRpos hQpos)
          (mul_nonneg (by positivity) hWpos)
      _ = ((3*(n:ℝ)^3*t)*(64*C^3)) *
          (W*(subgroupCountBenchmark (m+1) / subgroupCountBenchmark n)) := by ring
      _ ≤ (192*C^7)*(2:ℝ)^(-(p:ℝ)*n/2400) :=
        mul_le_mul hpoly hW (mul_nonneg hWpos hQpos) (by positivity)
  have hrate : (2:ℝ)^(-(p:ℝ)*n/2400) ≤
      (2:ℝ)^(-(1/7200:ℝ)*n)*(2:ℝ)^(-(t:ℝ)*n/7200) := by
    rw [← Real.rpow_add (by norm_num : (0:ℝ)<2)]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    have hp₀ : (t:ℝ)+1 ≤ 3*(p:ℝ) := by linarith only [htp', hp']
    nlinarith only [mul_le_mul_of_nonneg_right hp₀ (Nat.cast_nonneg (α := ℝ) n)]
  have hdec' : C^7*(2:ℝ)^(-(1/7200:ℝ)*n) ≤ 128 := by
    have hE : (2:ℝ)^(-((1/7200:ℝ)/2)*n) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
        (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (Nat.cast_nonneg _))
    have hmul : ((n+1:ℕ):ℝ)^7*(2:ℝ)^(-(1/7200:ℝ)*n) ≤
        ((1+1:ℕ):ℝ)^7*(2:ℝ)^(-((1/7200:ℝ)/2)*n) := by
      have h := mul_le_mul_of_nonneg_right hdec (by positivity : (0:ℝ) ≤ (2:ℝ)^(-(1/7200:ℝ)*n))
      rwa [mul_assoc,← Real.rpow_add (by norm_num),
        show (1/7200:ℝ)*n/2+-(1/7200:ℝ)*n = -((1/7200:ℝ)/2)*n by ring] at h
    calc
      _ ≤ ((1+1:ℕ):ℝ)^7*(2:ℝ)^(-((1/7200:ℝ)/2)*n) := hmul
      _ ≤ 128 := by
        have he := mul_le_of_le_one_right (by positivity : (0:ℝ) ≤ ((1+1:ℕ):ℝ)^7) hE
        norm_num at he ⊢
        exact he
  calc
    _ ≤ (192*C^7)*(2:ℝ)^(-(p:ℝ)*n/2400) := hsmall
    _ ≤ (192*C^7)*((2:ℝ)^(-(1/7200:ℝ)*n)*(2:ℝ)^(-(t:ℝ)*n/7200)) :=
      mul_le_mul_of_nonneg_left hrate (by positivity)
    _ = 192*(C^7*(2:ℝ)^(-(1/7200:ℝ)*n))*(2:ℝ)^(-(t:ℝ)*n/7200) := by ring
    _ ≤ 24576*(2:ℝ)^(-(t:ℝ)*n/7200) := by
      have h := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hdec' (by norm_num : (0:ℝ) ≤ 192))
        (by positivity : (0:ℝ) ≤ (2:ℝ)^(-(t:ℝ)*n/7200))
      norm_num at h ⊢
      exact h

end Erdos1162
end M875

section M890
open Equiv Filter MulAction
open scoped BigOperators

namespace Erdos1162

private theorem p890_marked_hot_count_le (b : ℕ) (U : Subgroup (Perm (Fin 16))) :
    Nat.card {H : Subgroup (Perm (Fin (b+16))) // ∃ u, ∃ hu : InducesLocalAction H u U,
      BinaryCharacterHotExterior (Nat.card U) (inducedExterior u U ⟨H,hu⟩)} ≤
      (b+16).descFactorial 16*(2^(Nat.card U*(b+2*Nat.card U))*
        Nat.card {J : Subgroup (Perm (Fin b)) // BinaryCharacterHotExterior (Nat.card U) J}) := by
  classical
  let d := Nat.card U
  let Hot := {J : Subgroup (Perm (Fin b)) // BinaryCharacterHotExterior d J}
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
  exact (card_subgroups_with_local_action_over_le_sum b 16 U (BinaryCharacterHotExterior d)).trans
    (Nat.mul_le_mul_left _ hsum)

private theorem p890_marked_hot_ratio_eventually (U : Subgroup (Perm (Fin 16)))
    (hcoarse : ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop,
      (Nat.card (Subgroup (Perm (Fin n))):ℝ) ≤ (2:ℝ)^((1/16+δ)*(n:ℝ)^2)) :
    ∀ᶠ b : ℕ in atTop, subgroupFamilyRatio (b+16) (fun H => ∃ u, ∃ hu : InducesLocalAction H u U,
      BinaryCharacterHotExterior (Nat.card U) (inducedExterior u U ⟨H,hu⟩)) ≤
      2*(2:ℝ)^(-(1/64:ℝ)*b)*(fun n : ℕ => (Nat.card (Subgroup (Perm (Fin n))):ℝ) / subgroupCountBenchmark n) b := by
  let d := Nat.card U
  obtain ⟨ε,hε,hhot⟩ := binary_character_hot_exterior_card_eventually d hcoarse
  let e := min (ε/4) (1/64)
  have he : 0 < e := lt_min (by positivity) (by norm_num)
  have he₁ : e ≤ ε/4 := min_le_left _ _
  have he₂ : e ≤ 1/64 := min_le_right _ _
  have hlo : ∀ᶠ b : ℕ in atTop, (1/2:ℝ) ≤ (fun n : ℕ => (Nat.card (Subgroup (Perm (Fin n))):ℝ) / subgroupCountBenchmark n) b := by
    filter_upwards [subgroup_count_lower (1/2) (by norm_num)] with b hb
    apply (le_div_iff₀ (subgroupCountBenchmark_pos b)).mpr
    rw [← card_configuration_eq_benchmark]
    simpa only [show (1-1/2:ℝ)=1/2 by norm_num] using hb
  filter_upwards [hhot,strict_width_quadratic_expense 16 0 ((2:ℝ)^(2*d*d)) d e (by positivity) he,
    (tendsto_add_atTop_nat 16).eventually (subgroupCountBenchmark_eventually_ge_quadratic he),
    hlo,eventually_ge_atTop ⌈(1/64:ℝ)/e⌉₊] with b hhot hbudget hbench hlo hb
  let Hot := {J : Subgroup (Perm (Fin b)) // BinaryCharacterHotExterior d J}
  have hpow : (2:ℝ)^(d*(b+2*d)) = (2:ℝ)^(2*d*d)*(2:ℝ)^((d:ℝ)*b) := by
    rw [show d*(b+2*d) = 2*d*d+d*b by ring,pow_add]
    congr 1
    rw [← Real.rpow_natCast,Nat.cast_mul]
  have hmark : (Nat.card {H : Subgroup (Perm (Fin (b+16))) // ∃ u, ∃ hu : InducesLocalAction H u U,
        BinaryCharacterHotExterior d (inducedExterior u U ⟨H,hu⟩)}:ℝ) ≤
      ((b+16).descFactorial 16:ℝ)*(2:ℝ)^(d*(b+2*d))*Nat.card Hot := by
    have hh := (Nat.cast_le.mpr (p890_marked_hot_count_le b U) :
      (Nat.card {H : Subgroup (Perm (Fin (b+16))) // ∃ u, ∃ hu : InducesLocalAction H u U,
        BinaryCharacterHotExterior d (inducedExterior u U ⟨H,hu⟩)}:ℝ) ≤
      (((b+16).descFactorial 16*(2^(d*(b+2*d))*Nat.card Hot):ℕ):ℝ))
    push_cast at hh
    simpa only [mul_assoc] using hh
  have hexpense : ((b+16).descFactorial 16:ℝ)*(2:ℝ)^(d*(b+2*d)) ≤ (2:ℝ)^(e*(b:ℝ)^2) := by
    rw [hpow]
    simpa only [pow_zero,mul_one,mul_assoc] using hbudget
  have hdegree : (b:ℝ)^2 ≤ ((b+16:ℕ):ℝ)^2 :=
    pow_le_pow_left₀ (by positivity) (by exact_mod_cast Nat.le_add_right b 16) 2
  have hscale : (1/16-e)*(b:ℝ)^2 ≤ (1/16-e)*((b+16:ℕ):ℝ)^2 :=
    mul_le_mul_of_nonneg_left hdegree (by linarith only [he₂])
  have hres : (4*e)*(b:ℝ)^2 ≤ ε*(b:ℝ)^2 :=
    mul_le_mul_of_nonneg_right (by linarith only [he₁]) (by positivity)
  have hquad : subgroupFamilyRatio (b+16) (fun H => ∃ u, ∃ hu : InducesLocalAction H u U,
      BinaryCharacterHotExterior d (inducedExterior u U ⟨H,hu⟩)) ≤ (2:ℝ)^(-e*(b:ℝ)^2) := by
    rw [subgroupFamilyRatio]
    apply (div_le_iff₀ (subgroupCountBenchmark_pos _)).mpr
    calc
      _ ≤ (2:ℝ)^(e*(b:ℝ)^2)*(2:ℝ)^((1/16-ε)*(b:ℝ)^2) := hmark.trans
        (mul_le_mul hexpense hhot (by positivity) (by positivity))
      _ ≤ (2:ℝ)^(-e*(b:ℝ)^2)*(2:ℝ)^((1/16-e)*((b+16:ℕ):ℝ)^2) := by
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

def FourQuartetLocalAction (U : Subgroup (Perm (Fin 16))) : Prop :=
  ∃ (h : IsPretransitive U (Fin 16)) (x : Fin 16),
    letI := h
    ∃ B : Set (Fin 16), IsMinimalBlock U x B ∧ Nat.card B = 4 ∧ Nat.card (blockSystem U B) = 4

def HasFourQuartetOrbit {n : ℕ} (H : Subgroup (Perm (Fin n))) : Prop :=
  ∃ U, FourQuartetLocalAction U ∧ ∃ u, InducesLocalAction H u U

theorem four_quartet_forward_row_of_comparison (U : Subgroup (Perm (Fin 16)))
    (hcomp : FourQuartetCharacterComparison U)
    (hcoarse : ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop,
      (Nat.card (Subgroup (Perm (Fin n))):ℝ) ≤ (2:ℝ)^((1/16+δ)*(n:ℝ)^2)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop,
      subgroupFamilyRatio n (fun H => ∃ u, InducesLocalAction H u U) ≤
        K*(2:ℝ)^(-(1/256:ℝ)*n)/n * ∑ m ∈ Finset.range n, (fun n : ℕ => subgroupFamilyRatio n (fun _ => True)) m := by
  obtain ⟨v,hv,K,hK,hcold⟩ := four_quartet_cold_marked_comparison U hcomp
  have hhot := p890_marked_hot_ratio_eventually U hcoarse
  refine ⟨K+2,by positivity,?_⟩
  filter_upwards [(tendsto_sub_atTop_nat 16).eventually hcold, (tendsto_sub_atTop_nat 16).eventually hhot,
    eventually_ge_atTop 32,
    eventually_shifted_pow_le_mul_two_rpow 0 1 (show (0 : ℝ) < 1/128 by norm_num)]
    with n hcold hhot hn hdecay
  replace hdecay : ((n+0:ℕ):ℝ)^1*(2:ℝ)^(-(1/128:ℝ)*n) ≤
      ((0+1:ℕ):ℝ)^1*(2:ℝ)^(-((1/128:ℝ)/2)*n) := by
    have h := mul_le_mul_of_nonneg_right hdecay (by positivity : (0:ℝ) ≤ (2:ℝ)^(-(1/128:ℝ)*n))
    rwa [mul_assoc,← Real.rpow_add (by norm_num),
      show (1/128:ℝ)*n/2+-(1/128)*n = -((1/128)/2)*n by ring] at h
  let b := n-16
  let P (H : Subgroup (Perm (Fin (b+16)))) := ∃ u, InducesLocalAction H u U
  let Cold (H : Subgroup (Perm (Fin (b+16)))) := ∃ u, ∃ hu : InducesLocalAction H u U,
    FourQuartetColdExterior (Nat.card U) (inducedExterior u U ⟨H,hu⟩)
  let Hot (H : Subgroup (Perm (Fin (b+16)))) := ∃ u, ∃ hu : InducesLocalAction H u U,
    BinaryCharacterHotExterior (Nat.card U) (inducedExterior u U ⟨H,hu⟩)
  have hcount : subgroupFamilyRatio (b+16) P ≤
      K*(2:ℝ)^(-(1/64:ℝ)*b)*(fun n : ℕ => (Nat.card (Subgroup (Perm (Fin n))):ℝ) / subgroupCountBenchmark n) (b+v)+2*(2:ℝ)^(-(1/64:ℝ)*b)*(fun n : ℕ => (Nat.card (Subgroup (Perm (Fin n))):ℝ) / subgroupCountBenchmark n) b := by
    have hcover (H : Subgroup (Perm (Fin (b+16)))) : P H ∧ ¬ Cold H → Hot H := by
      rintro ⟨⟨u,hu⟩,hnot⟩
      refine ⟨u,hu,?_⟩
      rw [BinaryCharacterHotExterior]
      by_contra hh
      refine hnot ⟨u,hu,?_⟩
      rw [FourQuartetColdExterior]
      exact fun F hF hi => not_lt.mp fun hx => hh ⟨F,hF,hi,hx⟩
    rw [← familyRatio_split (b+16) P Cold]
    exact add_le_add ((familyRatio_mono _ (fun _ h => h.2)).trans hcold)
      ((familyRatio_mono _ hcover).trans hhot)
  have hnb : b+16 = n := by dsimp [b]; omega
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

theorem four_quartet_recurrence_of_comparison
    (hcomp : ∀ U : Subgroup (Perm (Fin 16)), FourQuartetLocalAction U → FourQuartetCharacterComparison U)
    (hcoarse : ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop,
      (Nat.card (Subgroup (Perm (Fin n))):ℝ) ≤ (2:ℝ)^((1/16+δ)*(n:ℝ)^2)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop, subgroupFamilyRatio n HasFourQuartetOrbit ≤
      K*(2:ℝ)^(-(1/256:ℝ)*n)/n * ∑ m ∈ Finset.range n, (fun n : ℕ => subgroupFamilyRatio n (fun _ => True)) m := by
  classical
  let T := {U : Subgroup (Perm (Fin 16)) // FourQuartetLocalAction U}
  let : Fintype T := Fintype.ofFinite _
  let P (t : T) {n : ℕ} (H : Subgroup (Perm (Fin n))) := ∃ u, InducesLocalAction H u t.val
  choose K hK hrow using fun t : T => four_quartet_forward_row_of_comparison t.val (hcomp t.val t.property) hcoarse
  refine ⟨∑ t, K t,Finset.sum_nonneg (fun t _ => hK t),?_⟩
  filter_upwards [Filter.eventually_all.mpr hrow] with n hn
  let Src := {H : Subgroup (Perm (Fin n)) // HasFourQuartetOrbit H}
  let Rows (t : T) := {H : Subgroup (Perm (Fin n)) // P t H}
  have hmark (H : Src) : ∃ t : T, P t H.val := by
    obtain ⟨U,hU,u,hu⟩ := H.property
    exact ⟨⟨U,hU⟩,u,hu⟩
  let mark (H : Src) : Σ t : T, Rows t := ⟨(hmark H).choose,H.val,(hmark H).choose_spec⟩
  have hi : Function.Injective mark := fun _ _ he =>
    Subtype.ext (congrArg (fun x : Σ t : T, Rows t => x.2.val) he)
  have hcount := Nat.card_le_card_of_injective mark hi
  rw [Nat.card_sigma] at hcount
  have hreal : (Nat.card Src:ℝ) ≤ ∑ t, (Nat.card (Rows t):ℝ) := by exact_mod_cast hcount
  rw [subgroupFamilyRatio]
  apply (div_le_div_of_nonneg_right hreal (subgroupCountBenchmark_pos _).le).trans
  rw [Finset.sum_div]
  simp only [subgroupFamilyRatio] at hn
  apply (Finset.sum_le_sum (fun t _ => hn t)).trans_eq
  rw [← Finset.sum_mul,← Finset.sum_div,← Finset.sum_mul]
  rfl

end Erdos1162
end M890
