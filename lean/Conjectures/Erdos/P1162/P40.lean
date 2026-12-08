import Conjectures.Erdos.P1162.P01
import Conjectures.Erdos.P1162.P02
import Conjectures.Erdos.P1162.P04
import Conjectures.Erdos.P1162.P06
import Conjectures.Erdos.P1162.P07
import Conjectures.Erdos.P1162.P09
import Conjectures.Erdos.P1162.P11
import Conjectures.Erdos.P1162.P12
import Conjectures.Erdos.P1162.P13
import Conjectures.Erdos.P1162.P15
import Conjectures.Erdos.P1162.P16
import Conjectures.Erdos.P1162.P17
import Conjectures.Erdos.P1162.P21
import Conjectures.Erdos.P1162.P24
import Conjectures.Erdos.P1162.P26
import Conjectures.Erdos.P1162.P27
import Conjectures.Erdos.P1162.P29
import Conjectures.Erdos.P1162.P30
import Conjectures.Erdos.P1162.P31
import Conjectures.Erdos.P1162.P32
import Conjectures.Erdos.P1162.P33
import Conjectures.Erdos.P1162.P34
import Conjectures.Erdos.P1162.P35
import Conjectures.Erdos.P1162.P36
import Conjectures.Erdos.P1162.P37
import Conjectures.Erdos.P1162.P38
import Conjectures.Erdos.P1162.P39
import Mathlib.Algebra.Group.End
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Sqrt
import Mathlib.FieldTheory.Finiteness
import Mathlib.GroupTheory.Abelianization.Defs
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.PGroup
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.GroupTheory.QuotientGroup.Defs
import Mathlib.GroupTheory.Schreier
import Mathlib.GroupTheory.Subgroup.Center
import Mathlib.GroupTheory.Sylow
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-
Adapted from plasma-ai/erdos-1162 (Apache-2.0 License).
-/

section M695
open Equiv Filter
open scoped BigOperators

namespace Erdos1162

def EvenCriticalPhysicalIncidenceBound : Prop :=
  ∃ A : ℝ, 0 ≤ A ∧ ∀ (R : ℕ) (p : ↥(profileFiber R false)),
    (Nat.card (NoncanonicalProfileProduct p):ℝ) ≤
      A*exceptionalIncidenceSum R (p.val.1.1.1.1+p.val.1.2)

private theorem even_critical_gap_eq_loss {R : ℕ} (p : ↥(profileFiber R false)) :
    (R:ℝ)/2-((p.val.1.1.1.1+p.val.1.2 : ℕ):ℝ) = evenCriticalCentralLoss p.val := by
  obtain ⟨hm,hr⟩ := mem_profileFiber.mp p.property
  have hmark : p.val.2 = false := by
    cases h : p.val.2 with
    | false => rfl
    | true => cases (hm h)
  simp only [profileRank,lightDegree,hmark,Bool.toNat_false,Nat.add_zero] at hr
  have hreal : (p.val.1.1.2:ℝ) + 2*(p.val.1.1.1.1:ℝ) + 2*(p.val.1.1.1.2:ℝ) +
      4*(p.val.1.2:ℝ) = R := by exact_mod_cast (show
      p.val.1.1.2 + 2*p.val.1.1.1.1 + 2*p.val.1.1.1.2 + 4*p.val.1.2 = R by omega)
  unfold evenCriticalCentralLoss
  push_cast
  linarith only [hreal]

theorem even_realized_critical_noncanonical_tail
    (hphysical : EvenCriticalPhysicalIncidenceBound) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ R : ℕ in atTop,
      subgroupFamilyRatio (2*R) (fun H => HasRealizedCriticalProfile (2*R) H ∧
        H ∉ Set.range (configurationEmbedding (2*R))) ≤ K*(2:ℝ)^(-(1/64:ℝ)*R) := by
  classical
  obtain ⟨A,hA,hphysical⟩ := hphysical
  let C : ℝ := A*16*2^97
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨4*C,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop 768,
    eventually_shifted_pow_le_mul_two_rpow 1 1 (by norm_num : (0:ℝ)<1/32)] with R hR hdec
  replace hdec : ((R+1:ℕ):ℝ)^1*(2:ℝ)^(-(1/32:ℝ)*R) ≤ ((1+1:ℕ):ℝ)^1*(2:ℝ)^(-((1/32:ℝ)/2)*R) := by
    have h := mul_le_mul_of_nonneg_right hdec (by positivity : (0:ℝ) ≤ (2:ℝ)^(-(1/32:ℝ)*R))
    rwa [mul_assoc,← Real.rpow_add (by norm_num),
      show (1/32:ℝ)*R/2+-(1/32)*R = -((1/32)/2)*R by ring] at h
  let n := 2*R
  let G : ℝ := Nat.card (Submodule (ZMod 2) (Fin R → ZMod 2))
  let W := ∑ p ∈ profileFiber R false, profileWeight p
  let W' := ∑ p ∈ profileFiber R false, profileWeight p * (2:ℝ)^(-evenCriticalCentralLoss p)
  have hweight : W' ≤ 2*(2:ℝ)^(-(R:ℝ)/32)*W := evenProfileWeight_loss_sum_le hR
  have hR' : n/2 = R := by dsimp [n]; omega
  have hnMod : n %2=0 := by dsimp [n]; omega
  have hε : decide (n %2=1) = false := by simp [hnMod]
  have hbenchmark : subgroupCountBenchmark n = (n.factorial:ℝ)*G*W := by
    rw [← card_configuration_eq_benchmark, hR',hε]
    change (Nat.card (Σ p : ↥(profileFiber R false),
      ProfileLayout false p.val × Submodule (ZMod 2) (Fin R → ZMod 2)) : ℝ) = _
    rw [Nat.card_sigma,Nat.cast_sum]
    simp only [Nat.card_prod,Nat.cast_mul]
    simp_rw [card_profileLayout (R := R) (ε := false) (hp := Subtype.property _)]
    change (∑ p : ↥(profileFiber R false), (n.factorial:ℝ)*profileWeight p.val*G) = _
    simp_rw [mul_assoc,← Finset.mul_sum]
    rw [← Finset.sum_mul, Finset.sum_coe_sort]
    change (n.factorial:ℝ)*(W*G) = _
    ring
  have hprof (p : ↥(profileFiber R false)) :
      (Nat.card (NoncanonicalProfileProduct p):ℝ) ≤
        (C*((R:ℝ)+1)*G)*(2:ℝ)^(-evenCriticalCentralLoss p.val) := by
    have hg : 0 ≤ (R:ℝ)/2-((p.val.1.1.1.1+p.val.1.2 : ℕ):ℝ) := by
      rw [even_critical_gap_eq_loss p]
      unfold evenCriticalCentralLoss
      positivity
    have hb := criticalExceptionalRankSum_le R (p.val.1.1.1.1+p.val.1.2) hg
    rw [even_critical_gap_eq_loss p] at hb
    apply ((hphysical R p).trans (mul_le_mul_of_nonneg_left hb hA)).trans_eq
    dsimp only [C,G]
    ring
  let P (H : Subgroup (Perm (Fin n))) := HasRealizedCriticalProfile n H ∧
    H ∉ Set.range (configurationEmbedding n)
  have hraw := card_realized_critical_outside_le n
  have hcastRight : Nat.card (Σ p : ↥(profileFiber (n/2) (decide (n %2=1))),
      ProfileLayout (decide (n %2=1)) p.val × NoncanonicalProfileProduct p) =
      Nat.card (Σ p : ↥(profileFiber R false), ProfileLayout false p.val × NoncanonicalProfileProduct p) := by
    rw [hR',hε]
  rw [hcastRight] at hraw
  have hcount : (Nat.card {H // P H}:ℝ) ≤
      (n.factorial:ℝ)*(C*((R:ℝ)+1)*G)*W' := by
    have hcast : (Nat.card {H // P H}:ℝ) ≤
        (Nat.card (Σ p : ↥(profileFiber R false), ProfileLayout false p.val × NoncanonicalProfileProduct p):ℝ) :=
      by exact_mod_cast hraw
    apply hcast.trans
    rw [Nat.card_sigma,Nat.cast_sum]
    simp only [Nat.card_prod,Nat.cast_mul]
    simp_rw [card_profileLayout (R := R) (ε := false) (hp := Subtype.property _)]
    calc
      _ ≤ ∑ p : ↥(profileFiber R false), (n.factorial:ℝ)*profileWeight p.val*
          ((C*((R:ℝ)+1)*G)*(2:ℝ)^(-evenCriticalCentralLoss p.val)) := by
        apply Finset.sum_le_sum
        intro p _
        exact mul_le_mul_of_nonneg_left (hprof p)
          (mul_nonneg (by positivity) (profileWeight_pos p.val).le)
      _ = _ := by
        rw [show W' = ∑ p : ↥(profileFiber R false),
          profileWeight p.val*(2:ℝ)^(-evenCriticalCentralLoss p.val) from
            (Finset.sum_coe_sort _ _).symm, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro p _
        dsimp only [n]
        ring
  have hratio : subgroupFamilyRatio n P ≤
      (2*C)*((R:ℝ)+1)*(2:ℝ)^(-(R:ℝ)/32) := by
    rw [subgroupFamilyRatio]
    apply (div_le_iff₀ (subgroupCountBenchmark_pos n)).mpr
    apply (hcount.trans (mul_le_mul_of_nonneg_left hweight (by positivity))).trans_eq
    rw [hbenchmark]
    ring
  have hdec' : ((R:ℝ)+1)*(2:ℝ)^(-(R:ℝ)/32) ≤ 2*(2:ℝ)^(-(1/64:ℝ)*R) := by
    norm_num only [Nat.cast_add, Nat.cast_one, Nat.reduceAdd, Nat.cast_ofNat, pow_one] at hdec
    convert hdec using 1
    congr 2
    ring
  exact hratio.trans (by
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left hdec' (by positivity)).trans_eq (by ring))

end Erdos1162
end M695

section M700
namespace Erdos1162

structure ProfileQuadraticFactor (j : Fin 6) where
  flip : (profileBlock j).quotient.ker
  card_kernel : Nat.card (profileBlock j).quotient.ker = 2
  flip_ne_one : flip ≠ 1
  flip_sq : flip^2 = 1
  quadratic : QuadraticForm (ZMod 2) (Fin (profileOrbitRank j) → ZMod 2)
  separating : quadratic.polarBilin.SeparatingLeft
  square : ∀ g : (profileBlock j).group,
    g^2 = flip.val^(quadratic ((profileBlock j).quotient g).toAdd).val

noncomputable def profileQuadraticFactor (j : Fin 6) (hj : j = 0 ∨ j = 3) :
    ProfileQuadraticFactor j := by
  by_cases h : j = 0
  · subst j
    exact ⟨⟨dihedralBlockFlip, dihedralBlockFlip_mem_ker⟩,
      dihedralBlockQuotient_card_ker, fun h => dihedralBlockFlip_ne_one (congrArg Subtype.val h),
      Subtype.ext dihedralBlockFlip_sq, dihedralBlockQuadratic,
      dihedralBlockQuadratic_nonsingular, dihedralBlock_square⟩
  · have h3 := hj.resolve_left h
    subst j
    exact ⟨⟨extraspecialBlockFlip, extraspecialBlockFlip_mem_ker⟩,
      ExtraspecialBlock.card_finQuotient_ker, fun h => extraspecialBlockFlip_ne_one (congrArg Subtype.val h),
      Subtype.ext extraspecialBlockFlip_sq, extraspecialBlockQuadratic,
      extraspecialBlockQuadratic_nonsingular, extraspecialBlock_square⟩

noncomputable def ProfileQuadraticFactor.kernelEquiv {j : Fin 6} (B : ProfileQuadraticFactor j) :
    Multiplicative (ZMod 2) ≃* (profileBlock j).quotient.ker :=
  binaryFlipEquiv B.flip B.card_kernel B.flip_ne_one B.flip_sq

@[simp] theorem ProfileQuadraticFactor.kernelEquiv_apply {j : Fin 6} (B : ProfileQuadraticFactor j)
    (a : ZMod 2) : (B.kernelEquiv (Multiplicative.ofAdd a)).val = B.flip.val^a.val := by
  rw [ProfileQuadraticFactor.kernelEquiv, binaryFlipEquiv_apply]
  rfl

theorem even_profile_block_kernel_eq_one (j : Fin 6) (hc : ¬ (j = 0 ∨ j = 3)) (h4 : j ≠ 4)
    (g : (profileBlock j).group) (hg : g ∈ (profileBlock j).quotient.ker) : g = 1 := by
  have hc' : profileOrbitKernelCard j = 1 := by
    fin_cases j <;> simp_all [profileOrbitKernelCard]
  have hcard := (profileBlock j).card_ker.trans hc'
  exact Subgroup.mem_bot.mp (Subgroup.card_eq_one.mp hcard ▸ hg)

theorem profile_quadratic_block_two_le_rank (j : Fin 6) (hj : j = 0 ∨ j = 3) :
    2 ≤ Module.finrank (ZMod 2) (Fin (profileOrbitRank j) → ZMod 2) := by
  rw [Module.finrank_fin_fun]
  rcases hj with rfl | rfl <;> decide

theorem ProfileQuadraticFactor.card_surjective_pullback_le {j : Fin 6}
    (B : ProfileQuadraticFactor j) (k : ℕ) (q : QuadraticForm (ZMod 2) (Fin k → ZMod 2)) :
    Nat.card {f : (Fin k → ZMod 2) →ₗ[ZMod 2] (Fin (profileOrbitRank j) → ZMod 2) //
      Function.Surjective f ∧ B.quadratic.comp f = q} ≤ 2^16 := by
  have h := card_surjective_linear_quadratic_pullback_le k (profileOrbitRank j)
    B.quadratic (LinearMap.BilinForm.Nondegenerate.ofSeparatingLeft B.separating) q
  apply h.trans
  apply Nat.pow_le_pow_right (by decide)
  have hd := profileOrbitRank_le_four j
  calc
    _ ≤ 4 * profileOrbitRank j := Nat.mul_le_mul_right _ hd
    _ ≤ 4 * 4 := Nat.mul_le_mul_left _ hd

end Erdos1162
end M700

section M718
open Equiv MulAction

namespace Erdos1162

private theorem marked_degree_transport {m n v : ℕ} (h : m = n)
    (H : Subgroup (Perm (Fin m))) (V : Subgroup (Perm (Fin v))) :
    (∃ u, InducesLocalAction (subgroupDegreeEquiv h H) u V) → ∃ u, InducesLocalAction H u V := by
  subst n
  exact id

private theorem marked_even_configuration {R w : ℕ} {ε : Bool} (hε : ε = false)
    (hw : 13 ≤ w) (U : Subgroup (Perm (Fin w))) (hU : IsPreprimitive U (Fin w)) (x : Fin w)
    (c : LabelledConfiguration R ε) (hc : ConfigurationFull c)
    (hmark : ∃ u, InducesLocalAction (realizeProfileConfiguration profileBlock c) u
      (pointStabilizerComparator U x)) : ¬ ConfigurationJointFull w c := by
  subst ε
  obtain ⟨u,hu⟩ := hmark
  exact even_marked_pointStabilizer_not_jointFull profileBlock hw U hU x c hc u hu

theorem even_canonical_pointStabilizer_ratio_le {n w : ℕ} (hn : Even n) (hw : 13 ≤ w)
    (U : Subgroup (Perm (Fin w))) (hU : IsPreprimitive U (Fin w)) (x : Fin w) :
    subgroupFamilyRatio n (fun H =>
      (∃ u, InducesLocalAction H u (pointStabilizerComparator U x)) ∧
        H ∈ Set.range (configurationEmbedding n)) ≤
      10*(2:ℝ)^(4*w)*(w+1)*((n:ℝ)+1)^w*(2:ℝ)^(-(n:ℝ)/8) := by
  apply (familyRatio_mono n ?_).trans (jointProjectionDeficientRealizedRatio_le n w)
  rintro _ ⟨hm,⟨c,rfl⟩⟩
  refine ⟨c.val,?_,rfl⟩
  have hε : decide (n % 2 = 1) = false := by obtain ⟨k,hk⟩ := hn; simp [show n %2 ≠ 1 by omega]
  exact marked_even_configuration hε hw U hU x c.val c.property
    (marked_degree_transport (degree_from_rank_parity n) _ _ hm)

theorem even_pointStabilizer_ratio_le_outside_canonical {n w : ℕ} (hn : Even n) (hw : 13 ≤ w)
    (U : Subgroup (Perm (Fin w))) (hU : IsPreprimitive U (Fin w)) (x : Fin w) :
    subgroupFamilyRatio n (fun H => ∃ u, InducesLocalAction H u (pointStabilizerComparator U x)) ≤
      subgroupFamilyRatio n (fun H => H ∉ Set.range (configurationEmbedding n)) +
      10*(2:ℝ)^(4*w)*(w+1)*((n:ℝ)+1)^w*(2:ℝ)^(-(n:ℝ)/8) := by
  rw [← familyRatio_split n (fun H => ∃ u, InducesLocalAction H u (pointStabilizerComparator U x))
    (fun H => H ∈ Set.range (configurationEmbedding n)), add_comm]
  exact add_le_add (familyRatio_mono n fun _ h => h.2) (even_canonical_pointStabilizer_ratio_le hn hw U hU x)

theorem even_any_pointStabilizer_ratio_le_outside_canonical {n w : ℕ} (hn : Even n) (hw : 13 ≤ w) :
    subgroupFamilyRatio n (fun H => ∃ (U : Subgroup (Perm (Fin w))) (_ : IsPreprimitive U (Fin w))
      (x : Fin w) (u : Fin (w-1) ↪ Fin n), InducesLocalAction H u (pointStabilizerComparator U x)) ≤
      subgroupFamilyRatio n (fun H => H ∉ Set.range (configurationEmbedding n)) +
      10*(2:ℝ)^(4*w)*(w+1)*((n:ℝ)+1)^w*(2:ℝ)^(-(n:ℝ)/8) := by
  let P (H : Subgroup (Perm (Fin n))) := ∃ (U : Subgroup (Perm (Fin w))) (_ : IsPreprimitive U (Fin w))
    (x : Fin w) (u : Fin (w-1) ↪ Fin n), InducesLocalAction H u (pointStabilizerComparator U x)
  rw [← familyRatio_split n P (fun H => H ∈ Set.range (configurationEmbedding n)), add_comm]
  apply add_le_add (familyRatio_mono n fun _ h => h.2)
  apply (familyRatio_mono n ?_).trans (jointProjectionDeficientRealizedRatio_le n w)
  rintro _ ⟨⟨U,hU,x,u,hu⟩,c,rfl⟩
  have hε : decide (n % 2 = 1) = false := by obtain ⟨k,hk⟩ := hn; simp [show n %2 ≠ 1 by omega]
  exact ⟨c.val,marked_even_configuration hε hw U hU x c.val c.property
    (marked_degree_transport (degree_from_rank_parity n) _ _ ⟨u,hu⟩),rfl⟩

end Erdos1162
end M718

section M801
open Equiv MulAction
open scoped IsMulCommutative

namespace Erdos1162

open WreathProduct

private theorem wreath_compression_maps_le_of_separation {A D D' Q I : Type}
    [Group A] [Finite A] [Group D] [Group D'] [Group Q] [MulAction Q I]
    (ρ : A →* WreathProduct D Q I) (hρ : Function.Injective ρ)
    (φ : D →* D') [IsMulCommutative φ.ker] {p : ℕ} [Fact p.Prime]
    (hpow : ∀ x : φ.ker, x^p = 1) (t : ℕ)
    (hsep : OrbitFibre.SeparatesKernelQuotients ((WreathProduct.map φ).comp ρ).rangeRestrict
      (Multiplicative (ZMod p)) t) :
    ∃ C : ℕ, ∀ (b : ℕ) (J : Subgroup (Perm (Fin b))) (M : ℕ),
      (∀ F : Subgroup (Perm (Fin b)), F ≤ J → F.relIndex J ≤ Nat.card A →
        Nat.card (F →* Multiplicative (ZMod p)) ≤ M) →
        Nat.card (OrbitQuotientMap J A) ≤
          C*M^t*Nat.card (OrbitQuotientMap J ((WreathProduct.map φ).comp ρ).range) := by
  let π := ((WreathProduct.map φ).comp ρ).rangeRestrict
  let : Finite ((WreathProduct.map φ).comp ρ).range := Finite.of_surjective π ((WreathProduct.map φ).comp ρ).rangeRestrict_surjective
  have hker : π.ker = ((WreathProduct.map φ).comp ρ).ker := MonoidHom.ker_rangeRestrict _
  obtain ⟨hcomm,_⟩ := elementary_compression_kernel_properties ρ φ hρ hpow
  let : IsMulCommutative π.ker := by rw [hker]; exact hcomm
  have hcard := Nat.card_le_card_of_surjective π ((WreathProduct.map φ).comp ρ).rangeRestrict_surjective
  let C := Nat.card (OrbitFibre.InvariantKernelSubgroups π) * Nat.card π.ker ^ Group.rank ((WreathProduct.map φ).comp ρ).range
  refine ⟨C,fun b J M hM => ?_⟩
  exact quotient_maps_le_of_exterior_character_bound π ((WreathProduct.map φ).comp ρ).rangeRestrict_surjective
    J hsep (fun T => by
      obtain ⟨hle,hi⟩ := exteriorKernel_index_le T
      exact hM _ hle (hi.trans hcard))

theorem binary_cycle_wreath_compression_maps_le {A D D' Q I : Type}
    [Group A] [Finite A] [Group D] [Finite D] [Group D'] [Group Q]
    [MulAction Q I] [Fintype I] [DecidableEq I]
    (ρ : A →* WreathProduct D Q I) (hρ : Function.Injective ρ)
    (φ : D →* D') [IsMulCommutative φ.ker] (hpow : ∀ x : φ.ker, x^2 = 1)
    (d : ℕ) (hcard : Nat.card φ.ker ≤ 2^d) (g : A) {r : ℕ}
    (seeds : Fin r → I) (hr : 2*r ≤ Nat.card I)
    (hcover : ∀ i, ∃ j : Fin r, ∃ n : ℕ, (ρ g).right^n • seeds j = i) :
    ∃ C t : ℕ, 2*t ≤ d*Nat.card I ∧ ∀ (b : ℕ) (J : Subgroup (Perm (Fin b))) (M : ℕ),
      (∀ F : Subgroup (Perm (Fin b)), F ≤ J → F.relIndex J ≤ Nat.card A →
        Nat.card (F →* Multiplicative (ZMod 2)) ≤ M) →
        Nat.card (OrbitQuotientMap J A) ≤
          C*M^t*Nat.card (OrbitQuotientMap J ((WreathProduct.map φ).comp ρ).range) := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : Module (ZMod 2) (Additive φ.ker) := zmodModule hpow
  let : Finite (Additive φ.ker) := inferInstanceAs (Finite φ.ker)
  let : Module.Finite (ZMod 2) (Additive φ.ker) := Module.Finite.of_finite
  have hsize : Nat.card φ.ker = 2^Module.finrank (ZMod 2) (Additive φ.ker) := by
    rw [← Nat.card_congr (α := Additive φ.ker) Additive.toMul,
      Module.natCard_eq_pow_finrank (K := ZMod 2),Nat.card_zmod]
  have hdim : Module.finrank (ZMod 2) (Additive φ.ker) ≤ d :=
    (Nat.pow_le_pow_iff_right (by decide : 1 < (2:ℕ))).mp (hsize ▸ hcard)
  let t := r*Module.finrank (ZMod 2) (Additive φ.ker)
  let K := ((WreathProduct.map φ).comp ρ).ker
  obtain ⟨hcomm,hpowK⟩ := elementary_compression_kernel_properties ρ φ hρ hpow
  let : IsMulCommutative K := hcomm
  have hgenK := elementary_compression_dual_uniform_of_cycle_cover ρ hρ φ hpow hpowK g seeds hcover
  let π := ((WreathProduct.map φ).comp ρ).rangeRestrict
  have hker : π.ker = K := MonoidHom.ker_rangeRestrict _
  have uniform {T : Subgroup A} [T.Normal] (he : T = K) [IsMulCommutative T]
      (hpowT : ∀ x : T, x^2 = 1) :
      let := zmodModule hpowT
      SubrepresentationsGeneratedByAtMost (conjRepresentation T 2).dual t := by
    subst T
    exact hgenK
  let : IsMulCommutative π.ker := by rw [hker]; exact hcomm
  have hpowπ : ∀ x : π.ker, x^2 = 1 := by rw [hker]; exact hpowK
  have hsep := conjRepresentation_separates_kernel_quotients π 2 hpowπ (uniform hker hpowπ)
  obtain ⟨C,hC⟩ := wreath_compression_maps_le_of_separation ρ hρ φ hpow t hsep
  have ht : 2*t ≤ d*Nat.card I := by
    dsimp only [t]
    rw [← Nat.mul_assoc, Nat.mul_comm d]
    exact Nat.mul_le_mul hr hdim
  exact ⟨C,t,ht,hC⟩

theorem elementary_indexed_wreath_compression_maps_le {A D D' Q I : Type}
    [Group A] [Finite A] [Group D] [Finite D] [Group D'] [Group Q] [MulAction Q I] [Finite I]
    (ρ : A →* WreathProduct D Q I) (hρ : Function.Injective ρ)
    (φ : D →* D') [IsMulCommutative φ.ker] (p : ℕ) [Fact p.Prime]
    (hpow : ∀ x : φ.ker, x^p = 1) (d : ℕ) (hcard : Nat.card φ.ker ≤ p^d) :
    ∃ C : ℕ, ∀ (b : ℕ) (J : Subgroup (Perm (Fin b))) (M : ℕ),
      (∀ F : Subgroup (Perm (Fin b)), F ≤ J → F.relIndex J ≤ Nat.card A →
        Nat.card (F →* Multiplicative (ZMod p)) ≤ M) →
        Nat.card (OrbitQuotientMap J A) ≤
          C*M^(d*Nat.card I)*Nat.card (OrbitQuotientMap J ((WreathProduct.map φ).comp ρ).range) := by
  let π := ((WreathProduct.map φ).comp ρ).rangeRestrict
  have hker : π.ker = ((WreathProduct.map φ).comp ρ).ker := MonoidHom.ker_rangeRestrict _
  obtain ⟨hcomm,hpowK⟩ := elementary_compression_kernel_properties ρ φ hρ hpow
  let : IsMulCommutative π.ker := by rw [hker]; exact hcomm
  have hpowπ : ∀ x : π.ker, x^p = 1 := by rw [hker]; exact hpowK
  let : Module (ZMod p) (Additive π.ker) := zmodModule hpowπ
  let : Finite (Additive π.ker) := inferInstanceAs (Finite π.ker)
  let : Module.Finite (ZMod p) (Additive π.ker) := Module.Finite.of_finite
  have hc : Nat.card π.ker ≤ p^(d*Nat.card I) := by
    rw [hker]
    have h := Nat.card_le_card_of_injective (fun k i => WreathProduct.kernelCoordinate ρ φ i k)
      (WreathProduct.pi_kernelCoordinate_injective hρ φ)
    rw [Nat.card_fun] at h
    exact h.trans ((Nat.pow_le_pow_left hcard _).trans_eq (pow_mul p d (Nat.card I)).symm)
  have hsize : Nat.card π.ker = p^Module.finrank (ZMod p) (Additive π.ker) := by
    rw [← Nat.card_congr (α := Additive π.ker) Additive.toMul,
      Module.natCard_eq_pow_finrank (K := ZMod p),Nat.card_zmod]
  have hdim : Module.finrank (ZMod p) (Additive π.ker) ≤ d*Nat.card I :=
    (Nat.pow_le_pow_iff_right (Fact.out : p.Prime).one_lt).mp (hsize ▸ hc)
  have hgen : SubrepresentationsGeneratedByAtMost (conjRepresentation π.ker p).dual
      (d*Nat.card I) := SubrepresentationsGeneratedByAtMost.of_finrank_le _ (by rwa [Subspace.dual_finrank_eq])
  have hsep := conjRepresentation_separates_kernel_quotients π p hpowπ hgen
  exact wreath_compression_maps_le_of_separation ρ hρ φ hpow _ hsep

end Erdos1162
end M801

section M829
open scoped BigOperators

namespace Erdos1162

def repeatedTripleKernelCharge (t d : ℕ) : ℕ :=
  if 5*d ≤ 4*t then (t+1)*3^((t+1)^2/4) else 2^t*3^((t-d)^2/4+t)

private theorem tripleClass_square_div (s : ℕ) (hs : 1 ≤ s) :
    (s+1)^2/4 = (s-1)^2/4+s := by
  have he : (s+1)^2 = (s-1)^2+4*s := by
    rw [show s+1 = (s-1)+2 by omega, show 4*s = 4*((s-1)+1) by omega]
    ring
  rw [he, Nat.add_div_of_dvd_left (dvd_mul_right 4 s),
    Nat.mul_div_cancel_left s (by decide : 0 < 4)]

theorem tripleClass_product_le {t d : ℕ} (s : Fin d → ℕ)
    (hs : ∀ j, 1 ≤ s j) (ht : (∑ j, s j) = t) :
    (∏ j, (s j+1)*3^((s j+1)^2/4)) ≤ 2^t*3^((t-d)^2/4+t) := by
  have hdefect' : (∑ j, (s j-1))+d = t := by
    calc
      _ = ∑ j : Fin d, ((s j-1)+1) := by
        simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, smul_eq_mul, mul_one]
      _ = ∑ j : Fin d, s j := by
        apply Finset.sum_congr rfl
        intro j _
        exact Nat.sub_add_cancel (hs j)
      _ = t := ht
  have hdefect : (∑ j, (s j-1)) = t-d := by omega
  have hsquare : (∑ j, (s j-1)^2) ≤ (t-d)^2 := by
    simpa only [hdefect] using
      Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ)
        (f := fun j : Fin d => s j-1) (fun _ _ => Nat.zero_le _)
  have hdivision : (∑ j, (s j-1)^2/4) ≤ (∑ j, (s j-1)^2)/4 := by
    apply (Nat.le_div_iff_mul_le (by decide : 0 < 4)).mpr
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum (fun _ _ => Nat.div_mul_le_self _ _)
  have hsimp (j : Fin d) : (s j+1)^2/4 = (s j-1)^2/4+s j :=
    tripleClass_square_div (s j) (hs j)
  have hexponent : (∑ j, (s j+1)^2/4) ≤ (t-d)^2/4+t := by
    simp only [hsimp, Finset.sum_add_distrib, ht]
    exact Nat.add_le_add_right (hdivision.trans (Nat.div_le_div_right hsquare)) _
  calc
    _ ≤ ∏ j : Fin d, 2^(s j)*3^((s j+1)^2/4) := by
      apply Finset.prod_le_prod
      intro j _
      exact Nat.mul_le_mul_right _ (Nat.succ_le_of_lt Nat.lt_two_pow_self)
    _ = 2^t*3^(∑ j : Fin d, (s j+1)^2/4) := by
      simp only [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, ht]
    _ ≤ _ := Nat.mul_le_mul_left _ (pow_le_pow_right₀ (by decide : 1 ≤ (3:ℕ)) hexponent)

theorem card_fixed_tripleSignImage_le_charge {b t d : ℕ}
    (B : Subgroup (TripleSignProduct b t)) (hB : IsPGroup 2 B)
    (hd : tripleSignClassCount B = d) :
    Nat.card {H : Subgroup (SymmetricTripleProduct b t) // H.map (tripleSignMap b t) = B} ≤
      repeatedTripleKernelCharge t d * 3^t := by
  by_cases hlow : 5*d ≤ 4*t
  · simpa only [repeatedTripleKernelCharge, ite_eq_left hlow] using card_fixed_tripleSignImage_le_full B hB
  · obtain ⟨r, hr⟩ := exists_tripleSignChart B hd
    let s (j : Fin d) := Nat.card {i // r i = j}
    have hs (j : Fin d) : 1 ≤ s j := by
      obtain ⟨i, hi⟩ := hr.1 j
      let : Nonempty {i // r i = j} := ⟨⟨i, hi⟩⟩
      exact Nat.card_pos
    have ht : (∑ j, s j) = t := by
      simpa only [s, Nat.card_sigma, Nat.card_fin] using Nat.card_congr (Equiv.sigmaFiberEquiv r)
    have hprod := tripleClass_product_le s hs ht
    have h := (card_fixed_tripleSignImage_le_product B hB hr).trans (Nat.mul_le_mul_right (3^t) hprod)
    simpa only [repeatedTripleKernelCharge, ite_eq_right hlow] using h

end Erdos1162
end M829

section M863
open Filter
open scoped BigOperators Topology

namespace Erdos1162

theorem remainingSubgroupsNegligible_of_weighted_recurrence
    {scalar : ℕ → ℝ} {kernel : ℕ → ℕ → ℝ}
    (hkernel : ∀ᶠ n in atTop, ∀ m ∈ Finset.range (n + 1), 0 ≤ kernel n m)
    (hrec : ∀ᶠ n in atTop,
      subgroupFamilyRatio n (fun H =>
        H ∉ Set.range (configurationRealization n) ∧ ¬negligibleSubgroupCases n H) ≤
        scalar n + ∑ m ∈ Finset.range (n + 1), kernel n m * subgroupFamilyRatio m (fun _ => True))
    (hscalar : Tendsto scalar atTop (𝓝 0))
    (hrow : Tendsto (fun n => ∑ m ∈ Finset.range (n + 1), kernel n m) atTop (𝓝 0)) :
    RemainingSubgroupsNegligible := by
  let C (n : ℕ) (H : Subgroup (Equiv.Perm (Fin n))) :=
    H ∈ Set.range (configurationRealization n) ∨ negligibleSubgroupCases n H
  let F (n : ℕ) (H : Subgroup (Equiv.Perm (Fin n))) :=
    H ∈ Set.range (configurationEmbedding n)
  have hFC (n H) : F n H → C n H := by
    rintro ⟨x, rfl⟩
    exact Or.inl ⟨x.val, (configurationEmbedding_eq_realization n x).symm⟩
  have hfull : Tendsto (fun n => subgroupFamilyRatio n (fun H => C n H ∧ F n H)) atTop (𝓝 1) := by
    apply canonical_subgroup_ratio_tendsto.congr
    intro n
    congr 1
    funext H
    exact propext ⟨fun h => ⟨hFC n H h, h⟩, And.right⟩
  have hextra : Tendsto (fun n => subgroupFamilyRatio n (fun H => C n H ∧ ¬F n H)) atTop (𝓝 0) := by
    apply squeeze_zero (fun n => familyRatio_nonneg ..) _
      (subgroupFamilyRatio_union_tendsto nonfull_realized_subgroup_ratio_tendsto
        negligibleSubgroupCases_div_benchmark_tendsto)
    exact fun n => familyRatio_mono n fun _ h => h.1.elim (fun hR => Or.inl ⟨hR, h.2⟩) Or.inr
  have hcore : Tendsto (fun n => subgroupFamilyRatio n (C n)) atTop (𝓝 1) := by
    simpa only [familyRatio_split, add_zero] using hfull.add hextra
  have hsplit (n : ℕ) : subgroupFamilyRatio n (fun _ => True) =
      subgroupFamilyRatio n (C n) + subgroupFamilyRatio n (fun H =>
        H ∉ Set.range (configurationRealization n) ∧ ¬negligibleSubgroupCases n H) := by
    simpa only [true_and, C, not_or] using (familyRatio_split n (fun _ => True) (C n)).symm
  exact weighted_remainder_tendsto_zero hsplit (fun n => familyRatio_nonneg ..)
    (fun n => familyRatio_nonneg ..) hcore hkernel hrec hscalar hrow

end Erdos1162
end M863

section M868
namespace Erdos1162

variable {R : ℕ}

def oddProfileToEven (p : ↥(profileFiber R true)) : ↥(profileFiber R false) := by
  let raw : OrbitProfile :=
    (((p.val.1.1.1, p.val.1.1.2 + p.val.2.toNat), p.val.1.2), false)
  have hp := (mem_profileFiber.mp p.property).2
  refine ⟨raw, mem_profileFiber.mpr ⟨by simp [raw], ?_⟩⟩
  simp only [profileRank, lightDegree, raw, Bool.toNat_false, Nat.add_zero] at hp ⊢
  omega

theorem oddProfileToEven_injective_of_marker_eq {p q : ↥(profileFiber R true)}
    (hm : p.val.2 = q.val.2) (h : oddProfileToEven p = oddProfileToEven q) : p = q := by
  apply Subtype.ext
  have he := congrArg Subtype.val h
  have hpair := congrArg (fun x : OrbitProfile => x.1.1.1) he
  have hpairCount := congrArg (fun x : OrbitProfile => x.1.1.2) he
  have hoctets := congrArg (fun x : OrbitProfile => x.1.2) he
  change p.val.1.1.2 + p.val.2.toNat = q.val.1.1.2 + q.val.2.toNat at hpairCount
  rw [hm] at hpairCount
  exact Prod.ext (Prod.ext (Prod.ext hpair (Nat.add_right_cancel hpairCount)) hoctets) hm

private theorem pair_orbitWeight_succ (a : ℕ) :
    orbitWeight 2 a = 2 * ((a : ℝ) + 1) * orbitWeight 2 (a + 1) := by
  unfold orbitWeight
  rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_succ]
  field_simp [show (a.factorial : ℝ) ≠ 0 by positivity,
    show (a : ℝ) + 1 ≠ 0 by positivity]
  ring

theorem oddProfileToEven_weight_eq (p : ↥(profileFiber R true)) :
    profileWeight p.val =
      (if p.val.2 then ((p.val.1.1.2 : ℝ) + 1) / 3 else 1) *
        profileWeight (oddProfileToEven p).val := by
  cases hs : p.val.2 with
  | false => simp [oddProfileToEven, profileWeight, hs]
  | true =>
    simp only [oddProfileToEven, profileWeight, hs, Bool.toNat_true, Bool.toNat_false,
      pow_one, pow_zero, mul_one]
    rw [pair_orbitWeight_succ p.val.1.1.2]
    simp only [ite_true]
    ring

theorem oddProfileToEven_weight_le (p : ↥(profileFiber R true)) :
    profileWeight p.val ≤ ((R : ℝ) + 1) * profileWeight (oddProfileToEven p).val := by
  have hp := (mem_profileFiber.mp p.property).2
  simp only [profileRank, lightDegree] at hp
  have ha : (p.val.1.1.2 : ℝ) ≤ R := by
    exact_mod_cast (show p.val.1.1.2 ≤ R by omega)
  rw [oddProfileToEven_weight_eq]
  apply mul_le_mul_of_nonneg_right _ (profileWeight_pos _).le
  split_ifs
  · linarith [Nat.cast_nonneg (α := ℝ) p.val.1.1.2]
  · linarith [Nat.cast_nonneg (α := ℝ) R]

theorem card_odd_noncanonical_profile_product_le_of_quotient (p : ↥(profileFiber R true))
    (f : ProfileActionProduct p →* ProfileActionProduct (oddProfileToEven p))
    (hfull : ∀ J : Subgroup (ProfileActionProduct p), HasFullProfileProductProjections p J →
      HasFullProfileProductProjections (oddProfileToEven p) (J.map f))
    (hker : ∀ J : Subgroup (ProfileActionProduct p), HasFullProfileProductProjections p J → f.ker ≤ J)
    (hquotient : (profileProductQuotient (oddProfileToEven p)).ker.comap f =
      (profileProductQuotient p).ker) :
    Nat.card (NoncanonicalProfileProduct p) ≤ Nat.card (NoncanonicalProfileProduct (oddProfileToEven p)) := by
  let encode (J : NoncanonicalProfileProduct p) : NoncanonicalProfileProduct (oddProfileToEven p) :=
    ⟨J.val.map f, hfull J.val J.property.1, by
      intro h
      apply J.property.2
      exact hquotient.symm.le.trans ((Subgroup.comap_mono (f := f) h).trans_eq
        (Subgroup.comap_map_eq_self (hker J.val J.property.1)))⟩
  apply Nat.card_le_card_of_injective encode
  intro J K he
  apply Subtype.ext
  have hmap : J.val.map f = K.val.map f := congrArg Subtype.val he
  have hcomap := congrArg (fun L : Subgroup (ProfileActionProduct (oddProfileToEven p)) => L.comap f) hmap
  rw [Subgroup.comap_map_eq_self (hker J.val J.property.1),
    Subgroup.comap_map_eq_self (hker K.val K.property.1)] at hcomap
  exact hcomap

end Erdos1162
end M868

section M898
open Equiv MulAction
open scoped Pointwise

namespace Erdos1162

theorem induced_labelled_actual_orbit {n w : ℕ} (H : Subgroup (Perm (Fin n))) (x : Fin n)
    (e : orbit H x ≃ Fin w) :
    InducesLocalAction H (e.symm.toEmbedding.trans (Function.Embedding.subtype (· ∈ orbit H x)))
      (numberedGroup H e) := by
  let u := e.symm.toEmbedding.trans (Function.Embedding.subtype (· ∈ orbit H x))
  let ρ := numberedPermHom H e
  have h (g : H) (i : Fin w) : g.val (u i) = u (ρ g i) := by
    change (g • e.symm i).val = (e.symm (ρ g i)).val
    have h' := numberedPermHom_apply (e := e) g (e.symm i)
    rw [e.apply_symm_apply] at h'
    simpa only [e.symm_apply_apply] using
      congrArg (fun j : Fin w => (e.symm j).val) h'.symm
  constructor
  · intro g hg
    exact ⟨ρ.rangeRestrict ⟨g,hg⟩,h ⟨g,hg⟩⟩
  · intro l
    obtain ⟨g,rfl⟩ := ρ.rangeRestrict_surjective l
    exact ⟨g.val,g.property,h g⟩

theorem has_quartet_orbit_of_induced_minimal_block {n w : ℕ}
    {H : Subgroup (Perm (Fin n))} {U : Subgroup (Perm (Fin w))}
    [ht : IsPretransitive U (Fin w)] (u : Fin w ↪ Fin n) (hu : InducesLocalAction H u U)
    {x : Fin w} {B : Set (Fin w)} (hB : IsMinimalBlock U x B) (hr : Nat.card B = 4)
    (hs : Nat.card (blockSystem U B) = 3 ∨ Nat.card (blockSystem U B) = 4 ∨
      Nat.card (blockSystem U B) = 6) :
    HasThreeQuartetOrbit H ∨ HasFourQuartetOrbit H ∨ HasSixQuartetOrbit H := by
  have hdeg : 4 * Nat.card (blockSystem U B) = w := by
    simpa only [Nat.card_fin, hr] using hB.card_mul_card_blockSystem
  rcases hs with hs | hs | hs
  · have hw : w = 12 := by omega
    subst w
    exact Or.inl ⟨U, ⟨ht,x,B,hB,hr,hs⟩,u,hu⟩
  · have hw : w = 16 := by omega
    subst w
    exact Or.inr (Or.inl ⟨U, ⟨ht,x,B,hB,hr,hs⟩,u,hu⟩)
  · have hw : w = 24 := by omega
    subst w
    exact Or.inr (Or.inr ⟨U, ⟨ht,x,B,hB,hr,hs⟩,u,hu⟩)

theorem has_quartet_orbit_of_actual_minimal_block {n : ℕ} (H : Subgroup (Perm (Fin n)))
    (x : Fin n) {y : orbit H x} {B : Set (orbit H x)} (hB : IsMinimalBlock H y B)
    (hr : Nat.card B = 4)
    (hs : Nat.card (blockSystem H B) = 3 ∨ Nat.card (blockSystem H B) = 4 ∨
      Nat.card (blockSystem H B) = 6) :
    HasThreeQuartetOrbit H ∨ HasFourQuartetOrbit H ∨ HasSixQuartetOrbit H := by
  let e := Finite.equivFin (orbit H x)
  let f := toNumberedGroup H e
  have hf : Function.Surjective f := toNumberedGroup_surjective
  have he (g : H) (z : orbit H x) : e (g • z) = f g • e z :=
    (toNumberedGroup_smul (e := e) g z).symm
  have hB' : IsMinimalBlock (numberedGroup H e) (e y) (e '' B) :=
    (isMinimalBlock_image_iff he hf).mpr hB
  have hr' : Nat.card (e '' B) = 4 := by
    rw [Nat.card_coe_set_eq, Set.ncard_image_of_injective _ e.injective, ← Nat.card_coe_set_eq, hr]
  have hs' := card_blockSystem_image he hf B
  exact has_quartet_orbit_of_induced_minimal_block _ (induced_labelled_actual_orbit H x e)
    hB' hr' (hs' ▸ hs)

end Erdos1162
end M898

section M923
open Equiv Filter MulAction
open scoped BigOperators Pointwise

namespace Erdos1162

open WreathProduct

theorem four_quartet_character_comparison (U : Subgroup (Perm (Fin 16)))
    (hU : FourQuartetLocalAction U) : FourQuartetCharacterComparison U := by
  classical
  obtain ⟨h,x,B,hB,hsize,hs⟩ := hU
  let := h
  let ρ := quartetPairingWreath U hB hsize
  let f := (quartetPairing (inducedGroup (stabilizer U B) B) hsize).range.subtype
  let N := quartetCubicCore ρ f
  by_cases hN : N = ⊥
  · obtain ⟨V,D,hcomp⟩ := four_quartet_character_count_of_trivial_cubic_core U hB hsize hs hN
    refine ⟨4,4,0,V,D,Or.inl ⟨rfl,rfl,rfl⟩,fun b M₂ M₃ J hchar => ?_⟩
    simpa only [pow_zero,mul_one] using hcomp b M₂ J (fun F hle hi => (hchar F hle hi).1)
  have hternary := four_quartet_ternary_ambient_dual_uniform U hB hsize hs
  by_cases htypes : ∃ i j : blockSystem U B, (quartetCubicCoordinate ρ f i).ker ≠ (quartetCubicCoordinate ρ f j).ker
  · have hbinary := quartet_translation_dual_uniform_of_multiple_cubic_types U hB hsize hs htypes
    have hl : 2 * Nat.card (blockSystem U B) = 8 := by rw [hs]
    obtain ⟨V,D,hcomp⟩ := quartet_character_count_of_dual_bounds U hB hsize hl hbinary hternary
    exact ⟨8,2,1,V,D,Or.inr (Or.inr ⟨rfl,rfl,rfl⟩),hcomp⟩
  · have hsame (i : blockSystem U B) : (quartetCubicCoordinate ρ f i).ker =
        (quartetCubicCoordinate ρ f (blockSystem.baseBlock U B)).ker := by
      by_contra hn
      exact htypes ⟨i,(blockSystem.baseBlock U B),hn⟩
    have hc : Nat.card N = 3 := quartet_cubic_core_card_eq_three_of_same_kernels ρ f
      (quartetPairingWreath_injective U hB hsize) Subtype.val_injective
      (quartetPairingWreath_top_transitive U hB hsize) hN (blockSystem.baseBlock U B) hsame
    have hbinary := four_quartet_common_type_translation_dual_uniform U hB hsize hs hc
    obtain ⟨q,hq⟩ := four_quartet_common_type_quotient_embedding U hB hsize hs hc
    obtain ⟨V,D,hcomp⟩ := quartet_character_count_of_dual_bounds_of_embedding U hB hsize q hq hbinary hternary
    exact ⟨6,3,1,V,D,Or.inr (Or.inl ⟨rfl,rfl,rfl⟩),hcomp⟩

theorem four_quartet_recurrence
    (hcoarse : ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop,
      (Nat.card (Subgroup (Perm (Fin n))):ℝ) ≤ (2:ℝ)^((1/16+δ)*(n:ℝ)^2)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop, subgroupFamilyRatio n HasFourQuartetOrbit ≤
      K*(2:ℝ)^(-(1/256:ℝ)*n)/n * ∑ m ∈ Finset.range n, (fun n : ℕ => subgroupFamilyRatio n (fun _ => True)) m :=
  four_quartet_recurrence_of_comparison four_quartet_character_comparison hcoarse

end Erdos1162
end M923

section M953
open Equiv Filter
open scoped BigOperators

namespace Erdos1162

theorem symmetricThree_binary_faithful_five :
    ∃ f : Perm (Fin 3) × Multiplicative (ZMod 2) →* Perm (Fin 5), Function.Injective f := by
  have hc : Nat.card (Multiplicative (ZMod 2)) = 2 :=
    (Nat.card_congr Multiplicative.toAdd).trans (Nat.card_zmod 2)
  let e := Finite.equivFinOfCardEq hc
  let b : Multiplicative (ZMod 2) →* Perm (Fin 2) :=
    e.permCongrHom.toMonoidHom.comp
      (MulAction.toPermHom (Multiplicative (ZMod 2)) (Multiplicative (ZMod 2)))
  have hb' : Function.Injective
      (MulAction.toPermHom (Multiplicative (ZMod 2)) (Multiplicative (ZMod 2))) :=
    MulAction.toPerm_injective
  have hb : Function.Injective b := e.permCongrHom.injective.comp hb'
  let g := (MonoidHom.id (Perm (Fin 3))).prodMap b
  have hg : Function.Injective g := Function.Injective.prodMap Function.injective_id hb
  let f := (finSumFinEquiv (m := 3) (n := 2)).permCongrHom.toMonoidHom.comp
    ((Perm.sumCongrHom (Fin 3) (Fin 2)).comp g)
  exact ⟨f,(finSumFinEquiv (m := 3) (n := 2)).permCongrHom.injective.comp
    (Perm.sumCongrHom_injective.comp hg)⟩

theorem six_faithful_five_even_forward_row (U : Subgroup (Perm (Fin 6)))
    (f : U →* Perm (Fin 5)) (hf : Function.Injective f) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop, Even n →
      subgroupFamilyRatio n (fun H => ∃ u, InducesLocalAction H u U) ≤
        K*(2:ℝ)^(-(1/16:ℝ)*n)/n *
          ∑ m ∈ Finset.range n, subgroupFamilyRatio m (fun _ => True) := by
  have hcomp (b : ℕ) (J : Subgroup (Perm (Fin b))) :
      Nat.card (OrbitQuotientMap J U) ≤ (1*(b+1)^0)*Nat.card (OrbitQuotientMap J f.range) := by
    rw [orbit_quotient_maps_congr J (MonoidHom.ofInjective hf),pow_zero,mul_one,one_mul]
  have hrow := subgroupFamilyRatio_le_marked_predecessor_parity (D := 1) (d := 0)
    (by decide : 0 < 6) U f.range (fun _ _ => True) (fun _ _ _ => trivial) hcomp
  apply even_ambient_row_of_predecessor (fun n => subgroupFamilyRatio n (fun _ => True))
    (fun n => subgroupFamilyRatio n (fun H => ∃ u, InducesLocalAction H u U))
    (fun n => familyRatio_nonneg n _) 9 64 (by norm_num)
  simpa only [Nat.add_zero,Nat.reduceAdd,Nat.cast_one,mul_one] using hrow

end Erdos1162
end M953

section M984
open Equiv Filter MulAction
open scoped BigOperators Pointwise

namespace Erdos1162

def AlternatingFourPairLocalAction (U : Subgroup (Perm (Fin 8))) : Prop :=
  ∃ (ht : IsPretransitive U (Fin 8)), let := ht
    ∃ B : Set (Fin 8), IsMinimalBlock U (0 : Fin 8) B ∧
      Nat.card B = 2 ∧ ∃ e : blockSystem U B ≃ Fin 4,
        alternatingGroup (Fin 4) ≤ numberedGroup (inducedGroup U (blockSystem U B)) e

def HasAlternatingFourPairOrbit {n : ℕ} (H : Subgroup (Perm (Fin n))) : Prop :=
  ∃ U, AlternatingFourPairLocalAction U ∧ ∃ u, InducesLocalAction H u U

theorem alternating_four_pair_local_forward_row (U : Subgroup (Perm (Fin 8)))
    (hU : AlternatingFourPairLocalAction U)
    (hcoarse : ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop,
      (Nat.card (Subgroup (Perm (Fin n))):ℝ) ≤ (2:ℝ)^((1/16+δ)*(n:ℝ)^2)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop,
      subgroupFamilyRatio n (fun H => ∃ u, InducesLocalAction H u U) ≤
        K*(2:ℝ)^(-(1/256:ℝ)*n)/n * ∑ m ∈ Finset.range n, (fun n : ℕ => subgroupFamilyRatio n (fun _ => True)) m := by
  obtain ⟨ht,B,hB,hf,e,ha⟩ := hU
  let := ht
  have hc := four_pair_kernel_character_comparison U hB hf e ha
  obtain ⟨v,hv,K,hK,hcold⟩ := four_pair_cold_marked_comparison U hc
  let Hot (b : ℕ) := @BinaryCharacterHotExterior (Nat.card U) b
  apply local_action_forward_row_of_cold_hot hv U Hot
    (binary_character_hot_exterior_card_eventually (Nat.card U) hcoarse)
  refine ⟨K,hK,hcold.mono fun b hb => (familyRatio_mono _ ?_).trans hb⟩
  rintro H ⟨u,hu,hn⟩
  refine ⟨u,hu,fun F hf hi => le_of_not_gt (fun h => hn ⟨F,hf,hi,h⟩)⟩

theorem alternating_four_pair_forward_row
    (hcoarse : ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop,
      (Nat.card (Subgroup (Perm (Fin n))):ℝ) ≤ (2:ℝ)^((1/16+δ)*(n:ℝ)^2)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop, subgroupFamilyRatio n HasAlternatingFourPairOrbit ≤
      K*(2:ℝ)^(-(1/256:ℝ)*n)/n * ∑ m ∈ Finset.range n, (fun n : ℕ => subgroupFamilyRatio n (fun _ => True)) m := by
  classical
  let T := {U : Subgroup (Perm (Fin 8)) // AlternatingFourPairLocalAction U}
  let : Fintype T := Fintype.ofFinite _
  let P (t : T) {n : ℕ} (H : Subgroup (Perm (Fin n))) := ∃ u, InducesLocalAction H u t.val
  choose K hK hrow using fun t : T => alternating_four_pair_local_forward_row t.val t.property hcoarse
  refine ⟨∑ t, K t,Finset.sum_nonneg (fun t _ => hK t),?_⟩
  filter_upwards [Filter.eventually_all.mpr hrow] with n hn
  let Src := {H : Subgroup (Perm (Fin n)) // HasAlternatingFourPairOrbit H}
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
end M984

section M1009
open Equiv MulAction
open scoped commutatorElement Pointwise

namespace Erdos1162

private theorem eq_one_of_pow_three_eq_one_of_inv_eq {G : Type*} [Group G] {v : G}
    (hp : v^3 = 1) (he : v = v⁻¹) : v = 1 := by
  have h2 : v^2 = 1 := by
    rw [pow_two]
    exact (congrArg (·*v) he).trans (inv_mul_cancel v)
  rwa [pow_succ,h2,one_mul] at hp

private theorem conjugate_mul_right_of_commute {G : Type*} [Group G] (r v w : G)
    (h : v*w = w*v) : (r*v)*w*(r*v)⁻¹ = r*w*r⁻¹ := by
  calc
    _ = r*(v*w*v⁻¹)*r⁻¹ := by group
    _ = _ := by rw [h,mul_inv_cancel_right]

theorem reflecting_ternary_group_structure {G : Type*} [Group G]
    (W : Subgroup G) [W.Normal] (hW : W ≠ ⊥) (hcomm : IsMulCommutative W)
    (hpow : ∀ v ∈ W, v^3 = 1) (r : G)
    (hcover : ∀ g : G, g ∈ W ∨ ∃ v ∈ W, g = r*v)
    (hinv : ∀ v ∈ W, r*v*r⁻¹ = v⁻¹) :
    Subgroup.center G = ⊥ ∧ commutator G = W := by
  have hmemcomm (v w : G) (hv : v ∈ W) (hw : w ∈ W) : v*w = w*v :=
    congrArg Subtype.val ((isMulCommutative_iff.mp hcomm) ⟨v,hv⟩ ⟨w,hw⟩)
  obtain ⟨w,hw⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp hW
  constructor
  · apply le_bot_iff.mp
    intro g hg
    have hcenter := Subgroup.mem_center_iff.mp hg
    rcases hcover g with hgW | ⟨v,hv,rfl⟩
    · apply Subgroup.mem_bot.mpr
      have hgfix : r*g*r⁻¹ = g := (congrArg (·*r⁻¹) (hcenter r)).trans (mul_inv_cancel_right g r)
      exact eq_one_of_pow_three_eq_one_of_inv_eq (hpow g hgW) (hgfix.symm.trans (hinv g hgW))
    · exfalso
      apply hw
      apply Subtype.ext
      have hwfix : (r*v)*w.val*(r*v)⁻¹ = w.val :=
        (congrArg (·*(r*v)⁻¹) (hcenter w.val).symm).trans (mul_inv_cancel_right w.val (r*v))
      exact eq_one_of_pow_three_eq_one_of_inv_eq (hpow w.val w.property)
        (hwfix.symm.trans ((conjugate_mul_right_of_commute r v w.val (hmemcomm v w.val hv w.property)).trans
          (hinv w.val w.property)))
  · apply le_antisymm
    · let q := QuotientGroup.mk' W
      have hq (g : G) : q g = 1 ∨ q g = q r := by
        rcases hcover g with hg | ⟨v,hv,rfl⟩
        · exact Or.inl ((QuotientGroup.eq_one_iff g).mpr hg)
        · have hvq : q v = 1 := (QuotientGroup.eq_one_iff v).mpr hv
          exact Or.inr (by rw [map_mul,hvq,mul_one])
      let : CommGroup (G ⧸ W) := { (inferInstance : Group (G ⧸ W)) with
        mul_comm := by
          intro x y
          obtain ⟨a,rfl⟩ := QuotientGroup.mk'_surjective W x
          obtain ⟨b,rfl⟩ := QuotientGroup.mk'_surjective W y
          change q a*q b = q b*q a
          rcases hq a with ha | ha <;> rcases hq b with hb | hb <;> simp only [ha,hb,one_mul,mul_one] }
      simpa only [q,QuotientGroup.ker_mk'] using Group.Abelianization.commutator_le_ker q
    · intro v hv
      have he : ⁅r,v⁆ = v := by
        change r*v*r⁻¹*v⁻¹ = v
        rw [hinv v hv]
        calc
          _ = v^3*(v⁻¹*v⁻¹) := by rw [hpow v hv,one_mul]
          _ = v := by group
      rw [← he,commutator_def]
      exact Subgroup.commutator_mem_commutator (Subgroup.mem_top r) (Subgroup.mem_top v)

theorem reflecting_ternary_image_structure {G H : Type*} [Group G] [Group H]
    (q : G →* H) (hq : Function.Surjective q) (K E : Subgroup G) [E.Normal] (hEK : E ≤ K)
    (hcomm : IsMulCommutative E) (hpow : ∀ v ∈ E, v^3 = 1) (r : G) (hr : r ∈ K)
    (hcover : ∀ g ∈ K, g ∈ E ∨ ∃ v ∈ E, g = r*v)
    (hinv : ∀ v ∈ E, r*v*r⁻¹ = v⁻¹) (hkeep : ¬ E ≤ q.ker) :
    let W := E.map q
    let Kₙ := K.map q
    W ≠ ⊥ ∧ IsMulCommutative W ∧ (∀ v ∈ W, v^3 = 1) ∧
      Subgroup.center Kₙ = ⊥ ∧ commutator Kₙ = W.subgroupOf Kₙ := by
  let W := E.map q
  let Kₙ := K.map q
  let V := W.subgroupOf Kₙ
  let s : Kₙ := ⟨q r,⟨r,hr,rfl⟩⟩
  let : W.Normal := Subgroup.Normal.map inferInstance q hq
  let : V.Normal := Subgroup.Normal.subgroupOf (inferInstance : W.Normal) Kₙ
  have hWK : W ≤ Kₙ := Subgroup.map_mono hEK
  have hW : W ≠ ⊥ := fun h => hkeep ((Subgroup.map_eq_bot_iff E).mp h)
  have hWcomm : IsMulCommutative W := isMulCommutative_iff.mpr fun x y => by
    obtain ⟨u,hu,huq⟩ := x.property
    obtain ⟨v,hv,hvq⟩ := y.property
    apply Subtype.ext
    change x.val*y.val = y.val*x.val
    rw [← huq,← hvq,← map_mul,← map_mul]
    exact congrArg q (congrArg Subtype.val ((isMulCommutative_iff.mp hcomm) ⟨u,hu⟩ ⟨v,hv⟩))
  have hWpow (v : H) (hv : v ∈ W) : v^3 = 1 := by
    obtain ⟨u,hu,rfl⟩ := hv
    rw [← map_pow,hpow u hu,map_one]
  have hV : V ≠ ⊥ := by
    intro hb
    apply hW
    apply le_bot_iff.mp
    intro x hx
    have hxm : (⟨x,hWK hx⟩ : Kₙ) ∈ V := hx
    rw [hb] at hxm
    exact Subgroup.mem_bot.mpr (congrArg Subtype.val (Subgroup.mem_bot.mp hxm))
  have hVcomm : IsMulCommutative V := isMulCommutative_iff.mpr fun a b => by
    apply Subtype.ext
    apply Subtype.ext
    change a.val.val*b.val.val = b.val.val*a.val.val
    exact congrArg (fun x : W => x.val)
      ((isMulCommutative_iff.mp hWcomm) ⟨a.val.val,a.property⟩ ⟨b.val.val,b.property⟩)
  have hVpow (v : Kₙ) (hv : v ∈ V) : v^3 = 1 := Subtype.ext (hWpow v.val hv)
  have hVcover (x : Kₙ) : x ∈ V ∨ ∃ v ∈ V, x = s*v := by
    obtain ⟨a,ha,haq⟩ := x.property
    rcases hcover a ha with haE | ⟨v,hv,hav⟩
    · exact Or.inl ⟨a,haE,haq⟩
    · have hvm : q v ∈ W := ⟨v,hv,rfl⟩
      refine Or.inr ⟨⟨q v,hWK hvm⟩,hvm,Subtype.ext ?_⟩
      change x.val = q r*q v
      rw [← haq,hav,map_mul]
  have hVinv (v : Kₙ) (hv : v ∈ V) : s*v*s⁻¹ = v⁻¹ := by
    obtain ⟨u,hu,huq⟩ : ∃ u ∈ E, q u = v.val := hv
    apply Subtype.ext
    change q r*v.val*(q r)⁻¹ = v.val⁻¹
    rw [← huq,← map_inv,← map_mul,← map_mul,hinv u hu,map_inv]
  obtain ⟨hc,hd⟩ := reflecting_ternary_group_structure V hV hVcomm hVpow s hVcover hVinv
  exact ⟨hW,hWcomm,hWpow,hc,hd⟩

open WreathProduct

private theorem ternary_kernel_conj_eq_inv_of_neg_signs {A D Q I : Type} [Group A] [Group D]
    [Group Q] [MulAction Q I] {ρ : A →* WreathProduct D Q I} (hρ : Function.Injective ρ)
    {σ : D →* ℤˣ} (e : σ.ker ≃* Multiplicative (ZMod 3))
    (he : ∀ d : D, ∀ k : σ.ker,
      (e (MulAut.conjNormal d k)).toAdd = quartetTernaryRepresentation (σ d) (e k).toAdd)
    {r : A} (htop : ((WreathProduct.map σ).comp ρ r).right = 1)
    (hneg : ∀ j, ((WreathProduct.map σ).comp ρ r).left j = -1)
    (v : A) (hv : v ∈ ((WreathProduct.map σ).comp ρ).ker) : r*v*r⁻¹ = v⁻¹ := by
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let ν := (WreathProduct.map σ).comp ρ
  let F := vectorKernelCoordinates ρ σ e
  let a : ν.ker := ⟨v,hv⟩
  have ha : MulAut.conjNormal r a = a⁻¹ := by
    apply vectorKernelCoordinates_injective ρ σ e hρ
    apply Multiplicative.toAdd.injective
    rw [map_inv]
    funext j
    have hj := congrFun (vectorKernelCoordinates_conj ρ σ e quartetTernaryRepresentation he r a) j
    rw [wreathCoordinateRepresentation_apply] at hj
    change (F (MulAut.conjNormal r a)).toAdd j =
      quartetTernaryRepresentation ((ν r).left j) ((F a).toAdd ((ν r).right⁻¹ • j)) at hj
    rw [hneg j,htop,inv_one,one_smul,quartetTernaryRepresentation_apply] at hj
    change (F (MulAut.conjNormal r a)).toAdd j = (-1 : ZMod 3)*(F a).toAdd j at hj
    change (F (MulAut.conjNormal r a)).toAdd j = -(F a).toAdd j
    simpa only [neg_one_mul] using hj
  exact congrArg Subtype.val ha

variable (U : Subgroup (Perm (Fin 9))) [IsPretransitive U (Fin 9)]
  {x : Fin 9} {B : Set (Fin 9)} (hB : IsMinimalBlock U x B) (hsize : Nat.card B = 3)

noncomputable abbrev nineTripleBlockTop := wreathTopHom (tripleBlockWreath U hB hsize)

theorem nine_diagonal_reflection_retention
    (hdiag : ∀ g : U ⧸ nineTripleTranslationKernel U hB hsize,
      (tripleBlockSignWreath U hB hsize g).right = 1 →
        ∀ i j : blockSystem U B, (tripleBlockSignWreath U hB hsize g).left i = (tripleBlockSignWreath U hB hsize g).left j)
    (hreflection : ∃ g : U ⧸ nineTripleTranslationKernel U hB hsize,
      (tripleBlockSignWreath U hB hsize g).right = 1 ∧
        ∃ i : blockSystem U B, (tripleBlockSignWreath U hB hsize g).left i ≠ 1)
    (N : Subgroup U) [N.Normal] (hkeep : ¬ nineTripleTranslationKernel U hB hsize ≤ N) :
    let q := QuotientGroup.mk' N
    let W := (nineTripleTranslationKernel U hB hsize).map q
    let Kₙ := (nineTripleBlockTop U hB hsize).ker.map q
    W ≠ ⊥ ∧ IsMulCommutative W ∧ (∀ v ∈ W, v^3 = 1) ∧
      Subgroup.center Kₙ = ⊥ ∧ commutator Kₙ = W.subgroupOf Kₙ := by
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let ρ := tripleBlockWreath U hB hsize
  let L := (tripleBlockComponentMap U hsize).range
  let σ := Perm.sign.comp L.subtype
  let E := nineTripleTranslationKernel U hB hsize
  let K := (nineTripleBlockTop U hB hsize).ker
  let ν := (WreathProduct.map σ).comp ρ
  let e := quartetTernaryKernelEquiv L (tripleBlockComponent_three_dvd U hB hsize)
  let F := vectorKernelCoordinates ρ σ e
  have hF := vectorKernelCoordinates_injective ρ σ e (tripleBlockWreath_injective U hB hsize)
  have hEK : E ≤ K := fun a ha => (mem_ker_map_comp.mp ha).1
  have htop (a : U) (ha : a ∈ K) : (ν a).right = 1 := ha
  have hdiag' (a : U) (ha : a ∈ K) : ∀ i j : blockSystem U B, (ν a).left i = (ν a).left j :=
    hdiag (QuotientGroup.mk' E a) (htop a ha)
  have hcomm : IsMulCommutative E := isMulCommutative_iff.mpr fun a b => hF (by rw [map_mul,map_mul,mul_comm])
  have hpow (v : U) (hv : v ∈ E) : v^3 = 1 := by
    let a : E := ⟨v,hv⟩
    have ha : a^3 = 1 := by
      apply hF
      apply Multiplicative.toAdd.injective
      rw [map_pow,map_one]
      change 3 • (F a).toAdd = 0
      exact ZModModule.char_nsmul_eq_zero 3 _
    exact congrArg Subtype.val ha
  obtain ⟨g,hg,i,hi⟩ := hreflection
  obtain ⟨r,rfl⟩ := QuotientGroup.mk'_surjective E g
  have hr : r ∈ K := hg
  have hrneg (j : blockSystem U B) : (ν r).left j = -1 :=
    (hdiag' r hr j i).trans ((Int.units_eq_one_or _).resolve_left hi)
  have hcover (a : U) (ha : a ∈ K) : a ∈ E ∨ ∃ v ∈ E, a = r*v := by
    rcases Int.units_eq_one_or ((ν a).left i) with hp | hn
    · apply Or.inl
      show a ∈ ν.ker
      apply MonoidHom.mem_ker.mpr
      apply SemidirectProduct.ext
      · funext j
        exact (hdiag' a ha j i).trans hp
      · exact htop a ha
    · have he : ν a = ν r := by
        apply SemidirectProduct.ext
        · funext j
          exact (hdiag' a ha j i).trans (hn.trans (hrneg j).symm)
        · rw [htop a ha,htop r hr]
      refine Or.inr ⟨r⁻¹*a,?_,by group⟩
      show r⁻¹*a ∈ ν.ker
      apply MonoidHom.mem_ker.mpr
      rw [map_mul,map_inv,he,inv_mul_cancel]
  have hinv (v : U) (hv : v ∈ E) : r*v*r⁻¹ = v⁻¹ :=
    ternary_kernel_conj_eq_inv_of_neg_signs (tripleBlockWreath_injective U hB hsize) e
      (quartetTernaryKernelEquiv_conj L (tripleBlockComponent_three_dvd U hB hsize)) (htop r hr)
      hrneg v hv
  exact reflecting_ternary_image_structure (QuotientGroup.mk' N) (QuotientGroup.mk'_surjective N)
    K E hEK hcomm hpow r hr hcover hinv (by simpa only [QuotientGroup.ker_mk'] using hkeep)

end Erdos1162
end M1009

section M1011
open Equiv MulAction
open scoped Pointwise

namespace Erdos1162

open WreathProduct

variable (U : Subgroup (Perm (Fin 9))) [IsPretransitive U (Fin 9)]
  {x : Fin 9} {B : Set (Fin 9)} (hB : IsMinimalBlock U x B) (hsize : Nat.card B = 3)

private noncomputable def intUnitsSignEquiv : ℤˣ ≃* Multiplicative (ZMod 2) := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h : Nat.card ℤˣ = 2 := by rw [Nat.card_eq_fintype_card,Fintype.card_units_int]
  let : IsCyclic ℤˣ := isCyclic_of_prime_card h
  let : IsCyclic (Multiplicative (ZMod 2)) := isCyclic_of_prime_card (by
    rw [Nat.card_congr Multiplicative.toAdd,Nat.card_zmod])
  apply mulEquivOfCyclicCardEq
  rw [h,Nat.card_congr Multiplicative.toAdd,Nat.card_zmod]

private noncomputable abbrev nineBinarySignedWreath :=
  (WreathProduct.map intUnitsSignEquiv.toMonoidHom).comp (tripleBlockSignWreath U hB hsize)

private theorem nine_binary_signed_wreath_injective : Function.Injective (nineBinarySignedWreath U hB hsize) := by
  intro a b h
  apply QuotientGroup.kerLift_injective
    ((WreathProduct.map (Perm.sign.comp (tripleBlockComponentMap U hsize).range.subtype)).comp (tripleBlockWreath U hB hsize))
  apply SemidirectProduct.ext
  · funext i
    exact intUnitsSignEquiv.injective (congrArg (fun z => z.left i) h)
  · exact congrArg (fun z => z.right) h

include hB in
private theorem nine_diagonal_block_count (hsize : Nat.card B = 3) : Nat.card (blockSystem U B) = 3 := by
  have h := hB.card_mul_card_blockSystem
  rw [hsize,Nat.card_fin] at h
  omega

theorem nine_diagonal_signed_has_five_label_action
    (hdiag : ∀ a : U ⧸ (nineTripleTranslationKernel U hB hsize), ((tripleBlockSignWreath U hB hsize) a).right = 1 → ∀ i j : blockSystem U B, ((tripleBlockSignWreath U hB hsize) a).left i = ((tripleBlockSignWreath U hB hsize) a).left j) :
    ∃ f : U ⧸ (nineTripleTranslationKernel U hB hsize) →* Perm (Fin 5), Function.Injective f := by
  let : Fintype (blockSystem U B) := Fintype.ofFinite _
  let ψ := nineBinarySignedWreath U hB hsize
  have hs : Fintype.card (blockSystem U B) = 3 := (Nat.card_eq_fintype_card (α := blockSystem U B)).symm.trans
    (nine_diagonal_block_count U hB hsize)
  have hd (a : U ⧸ (nineTripleTranslationKernel U hB hsize)) (ha : (ψ a).right = 1) (i j : blockSystem U B) : (ψ a).left i = (ψ a).left j :=
    congrArg intUnitsSignEquiv (hdiag a ha i j)
  obtain ⟨f,hf⟩ := diagonal_signed_range_has_five_label_action ψ hs hd
  refine ⟨f.comp ψ.rangeRestrict,hf.comp ?_⟩
  exact fun _ _ h => nine_binary_signed_wreath_injective U hB hsize (congrArg Subtype.val h)

theorem nine_diagonal_fourth_lifts_same_sign
    (hdiag : ∀ a : U ⧸ (nineTripleTranslationKernel U hB hsize), ((tripleBlockSignWreath U hB hsize) a).right = 1 → ∀ i j : blockSystem U B, ((tripleBlockSignWreath U hB hsize) a).left i = ((tripleBlockSignWreath U hB hsize) a).left j)
    {a b : U} (h : ((tripleBlockWreath U hB hsize) a).right = ((tripleBlockWreath U hB hsize) b).right) :
    QuotientGroup.mk' (nineTripleTranslationKernel U hB hsize) (a^4) = QuotientGroup.mk' (nineTripleTranslationKernel U hB hsize) (b^4) := by
  let : Fintype (blockSystem U B) := Fintype.ofFinite _
  let ψ := nineBinarySignedWreath U hB hsize
  let π := QuotientGroup.mk' (nineTripleTranslationKernel U hB hsize)
  let m := signedWreathTotalSign.comp ψ
  have hs : Fintype.card (blockSystem U B) = 3 := (Nat.card_eq_fintype_card (α := blockSystem U B)).symm.trans
    (nine_diagonal_block_count U hB hsize)
  have hd (r : U ⧸ (nineTripleTranslationKernel U hB hsize)) (hr : (ψ r).right = 1) (i j : blockSystem U B) : (ψ r).left i = (ψ r).left j :=
    congrArg intUnitsSignEquiv (hdiag r hr i j)
  have hi : Function.Injective m := by
    intro x y he
    have he' : (signedWreathTotalSign.comp ψ.range.subtype) (ψ.rangeRestrict x) =
        (signedWreathTotalSign.comp ψ.range.subtype) (ψ.rangeRestrict y) := he
    exact nine_binary_signed_wreath_injective U hB hsize (congrArg Subtype.val
      (diagonal_signed_range_injective ψ hs hd he'))
  apply hi
  change m (π (a^4)) = m (π (b^4))
  rw [map_pow,map_pow,map_pow,map_pow]
  apply Prod.ext
  · exact ((by decide : ∀ s : Multiplicative (ZMod 2), s^4 = 1) (m (π a)).1).trans
      (((by decide : ∀ s : Multiplicative (ZMod 2), s^4 = 1) (m (π b)).1).symm)
  · exact congrArg (fun t => t^4) h

theorem nine_triple_top_fourth_cycle :
    ∃ a : U, orderOf (((tripleBlockWreath U hB hsize) a).right) = 3 ∧
      ∀ i : blockSystem U B, ∃ n : ℕ, (((tripleBlockWreath U hB hsize) (a^4)).right)^n • blockSystem.baseBlock U B = i := by
  classical
  let : Fintype (blockSystem U B) := Fintype.ofFinite _
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let T := inducedGroup U (blockSystem U B)
  have hs := nine_diagonal_block_count U hB hsize
  have hdiv := (stabilizer T (blockSystem.baseBlock U B)).index_dvd_card
  rw [index_stabilizer_of_transitive,hs] at hdiv
  obtain ⟨q,hq⟩ := exists_prime_orderOf_dvd_card' 3 hdiv
  obtain ⟨a,ha⟩ := toInducedGroup_surjective q
  have hq' : ((tripleBlockWreath U hB hsize) a).right = q := ha
  have hq3 := (orderOf_eq_prime_iff.mp hq).1
  have hqne := (orderOf_eq_prime_iff.mp hq).2
  have hq4 : q^4 = q := by rw [show (4:ℕ) = 3+1 by decide,pow_succ,hq3,one_mul]
  let z : blockSystem U B ≃ Fin 3 := Finite.equivFinOfCardEq hs
  let t := Equiv.swap (z (blockSystem.baseBlock U B)) 0
  let e := z.trans t
  have he : e (blockSystem.baseBlock U B) = 0 := by simp [e,t]
  let f := e.permCongrHom.toMonoidHom.comp T.subtype
  have hf : Function.Injective f := e.permCongrHom.injective.comp Subtype.val_injective
  have hp3 : (f q)^3 = 1 := by rw [← map_pow,hq3,map_one]
  have hpne : f q ≠ 1 := fun h => hqne (hf (h.trans (map_one _).symm))
  have htop : ((tripleBlockWreath U hB hsize) (a^4)).right = q := calc
    _ = ((tripleBlockWreath U hB hsize) a).right^4 := map_pow (wreathTopHom (tripleBlockWreath U hB hsize)) a 4
    _ = q := by rw [hq',hq4]
  refine ⟨a,hq'.symm ▸ hq,fun i => ?_⟩
  obtain ⟨n,hn⟩ := order_three_cycle_on_three (f q) hp3 hpne (e i)
  have hbase : e.symm 0 = blockSystem.baseBlock U B := by apply e.injective; rw [e.apply_symm_apply,he]
  refine ⟨n.val,e.injective ?_⟩
  rw [← map_pow] at hn
  change e ((q.val^n.val) (e.symm 0)) = e i at hn
  change e ((((tripleBlockWreath U hB hsize) (a^4)).right^n.val).val (blockSystem.baseBlock U B)) = e i
  have hqpow : (q^n.val).val = q.val^n.val := map_pow T.subtype q n.val
  rw [htop,hqpow,← hbase]
  exact hn

end Erdos1162
end M1011

section M1020
open Equiv MulAction
open scoped Pointwise

namespace Erdos1162

open WreathProduct

variable (U : Subgroup (Perm (Fin 9))) [IsPretransitive U (Fin 9)]
  {x : Fin 9} {B : Set (Fin 9)} (hB : IsMinimalBlock U x B) (hsize : Nat.card B = 3)

private noncomputable abbrev nineTernaryCoordinates :=
  vectorKernelCoordinates (tripleBlockWreath U hB hsize) (MonoidHom.comp Perm.sign (Subgroup.subtype (MonoidHom.range (tripleBlockComponentMap U hsize)))) (quartetTernaryKernelEquiv (MonoidHom.range (tripleBlockComponentMap U hsize)) (tripleBlockComponent_three_dvd U hB hsize))

private theorem nine_mixed_coordinates_surjective_of_normal (hmix : HasMixedTernarySigns (tripleBlockSignWreath U hB hsize))
    (N : Subgroup U) (hN : N.Normal) (hNE : N ≤ (nineTripleTranslationKernel U hB hsize)) (hne : N ≠ ⊥) :
    Function.Surjective ((nineTernaryCoordinates U hB hsize).comp (N.subgroupOf (nineTripleTranslationKernel U hB hsize)).subtype) := by
  classical
  let : Fintype (blockSystem U B) := Fintype.ofFinite _
  let e := nineTernaryCoordinates U hB hsize
  let d := e.comp (N.subgroupOf (nineTripleTranslationKernel U hB hsize)).subtype
  let S₀ : AddSubgroup (blockSystem U B → ZMod 3) := d.range.toAddSubgroup
  let S := AddSubgroup.toZModSubmodule 3 S₀
  have he : Function.Injective e := vectorKernelCoordinates_injective (tripleBlockWreath U hB hsize) (MonoidHom.comp Perm.sign (Subgroup.subtype (MonoidHom.range (tripleBlockComponentMap U hsize)))) _
    (tripleBlockWreath_injective U hB hsize)
  have hs : Nat.card (blockSystem U B) = 3 := by
    have h := hB.card_mul_card_blockSystem
    rw [hsize,Nat.card_fin] at h
    omega
  have htrans (i j : blockSystem U B) : ∃ g : U ⧸ (nineTripleTranslationKernel U hB hsize), ((tripleBlockSignWreath U hB hsize) g).right • i = j := by
    obtain ⟨a,ha⟩ := exists_smul_eq U i j
    exact ⟨QuotientGroup.mk' (nineTripleTranslationKernel U hB hsize) a,ha⟩
  have hstable (r : U ⧸ (nineTripleTranslationKernel U hB hsize)) (v : blockSystem U B → ZMod 3) (hv : v ∈ S) :
      wreathCoordinateRepresentation (tripleBlockSignWreath U hB hsize) quartetTernaryRepresentation r v ∈ S := by
    change Multiplicative.ofAdd v ∈ d.range at hv
    obtain ⟨n,hn⟩ := hv
    obtain ⟨a,rfl⟩ := QuotientGroup.mk'_surjective (nineTripleTranslationKernel U hB hsize) r
    let n' : N.subgroupOf (nineTripleTranslationKernel U hB hsize) := ⟨MulAut.conjNormal a n.val,hN.conj_mem n.val.val n.property a⟩
    change Multiplicative.ofAdd (wreathCoordinateRepresentation (tripleBlockSignWreath U hB hsize) quartetTernaryRepresentation
      (QuotientGroup.mk' (nineTripleTranslationKernel U hB hsize) a) v) ∈ d.range
    refine ⟨n',?_⟩
    apply Multiplicative.toAdd.injective
    change (e (MulAut.conjNormal a n.val)).toAdd =
      wreathCoordinateRepresentation (tripleBlockSignWreath U hB hsize) quartetTernaryRepresentation (QuotientGroup.mk' (nineTripleTranslationKernel U hB hsize) a) v
    have hv' : (e n.val).toAdd = v := congrArg Multiplicative.toAdd hn
    rw [← hv']
    exact vectorKernelCoordinates_conj (tripleBlockWreath U hB hsize) (MonoidHom.comp Perm.sign (Subgroup.subtype (MonoidHom.range (tripleBlockComponentMap U hsize)))) _ quartetTernaryRepresentation
      (quartetTernaryKernelEquiv_conj (MonoidHom.range (tripleBlockComponentMap U hsize)) (tripleBlockComponent_three_dvd U hB hsize)) a n.val
  obtain ⟨a,hane⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp hne
  let n : N.subgroupOf (nineTripleTranslationKernel U hB hsize) := ⟨⟨a.val,hNE a.property⟩,a.property⟩
  have hnot : (d n).toAdd ≠ 0 := by
    intro h
    have hd : d n = d 1 := by
      apply Multiplicative.toAdd.injective
      rw [map_one]
      exact h
    apply hane
    apply Subtype.ext
    have hd' : e n.val = e (1 : (nineTripleTranslationKernel U hB hsize)) := hd
    have hm : n.val = 1 := he hd'
    exact congrArg (fun v : (nineTripleTranslationKernel U hB hsize) => v.val) hm
  have htop := mixed_ternary_sign_submodule_eq_top (tripleBlockSignWreath U hB hsize) hs htrans hmix S hstable
    (d n).toAdd ⟨n,rfl⟩ hnot
  intro v
  have hv : v.toAdd ∈ S := htop.symm ▸ Submodule.mem_top
  exact hv

theorem nine_mixed_translation_minimal (hmix : HasMixedTernarySigns (tripleBlockSignWreath U hB hsize))
    (N : Subgroup U) (hN : N.Normal) (hNE : N ≤ (nineTripleTranslationKernel U hB hsize)) : N = ⊥ ∨ N = (nineTripleTranslationKernel U hB hsize) := by
  by_cases hne : N = ⊥
  · exact Or.inl hne
  right
  apply le_antisymm hNE
  intro a ha
  let e := nineTernaryCoordinates U hB hsize
  obtain ⟨n,hn⟩ := nine_mixed_coordinates_surjective_of_normal U hB hsize hmix N hN hNE hne (e ⟨a,ha⟩)
  have he : Function.Injective e := vectorKernelCoordinates_injective (tripleBlockWreath U hB hsize) (MonoidHom.comp Perm.sign (Subgroup.subtype (MonoidHom.range (tripleBlockComponentMap U hsize)))) _
    (tripleBlockWreath_injective U hB hsize)
  have han : n.val = ⟨a,ha⟩ := he hn
  have hav : n.val.val = a := congrArg Subtype.val han
  simpa only [hav] using (show n.val.val ∈ N from n.property)

theorem nine_mixed_translation_self_centralizing (hmix : HasMixedTernarySigns (tripleBlockSignWreath U hB hsize)) :
    Subgroup.centralizer ((nineTripleTranslationKernel U hB hsize) : Set U) ≤ (nineTripleTranslationKernel U hB hsize) := by
  let e := nineTernaryCoordinates U hB hsize
  have he := nine_mixed_coordinates_surjective_of_normal U hB hsize hmix (nineTripleTranslationKernel U hB hsize) inferInstance le_rfl
    (nine_triple_translation_kernel_ne_bot U hB hsize)
  intro a ha
  apply (QuotientGroup.eq_one_iff (N := (nineTripleTranslationKernel U hB hsize)) a).mp
  change QuotientGroup.mk' (nineTripleTranslationKernel U hB hsize) a = 1
  apply QuotientGroup.kerLift_injective ((WreathProduct.map (MonoidHom.comp Perm.sign (Subgroup.subtype (MonoidHom.range (tripleBlockComponentMap U hsize))))).comp (tripleBlockWreath U hB hsize))
  rw [map_one]
  apply ternary_sign_wreath_eq_one_of_coordinate_action
  intro v
  obtain ⟨n,hn⟩ := he (Multiplicative.ofAdd v)
  let c : (nineTripleTranslationKernel U hB hsize) := n.val
  have hc : e c = Multiplicative.ofAdd v := hn
  have hconj : MulAut.conjNormal a c = c := by
    apply Subtype.ext
    change a*c.val*a⁻¹ = c.val
    rw [← Subgroup.mem_centralizer_iff.mp ha c.val c.property,mul_inv_cancel_right]
  have hactual := vectorKernelCoordinates_conj (tripleBlockWreath U hB hsize) (MonoidHom.comp Perm.sign (Subgroup.subtype (MonoidHom.range (tripleBlockComponentMap U hsize)))) _ quartetTernaryRepresentation
    (quartetTernaryKernelEquiv_conj (MonoidHom.range (tripleBlockComponentMap U hsize)) (tripleBlockComponent_three_dvd U hB hsize)) a c
  change (e (MulAut.conjNormal a c)).toAdd =
    wreathCoordinateRepresentation (tripleBlockSignWreath U hB hsize) quartetTernaryRepresentation (QuotientGroup.mk' (nineTripleTranslationKernel U hB hsize) a) (e c).toAdd at hactual
  rw [hconj,hc] at hactual
  exact hactual.symm

theorem nine_translation_exists_ternary_character :
    ∃ χ : (nineTripleTranslationKernel U hB hsize) →* Multiplicative (ZMod 3), ∃ z : (nineTripleTranslationKernel U hB hsize), χ z ≠ 1 := by
  let e := quartetTernaryKernelEquiv (MonoidHom.range (tripleBlockComponentMap U hsize)) (tripleBlockComponent_three_dvd U hB hsize)
  let f := WreathProduct.kernelCoordinate (tripleBlockWreath U hB hsize) (MonoidHom.comp Perm.sign (Subgroup.subtype (MonoidHom.range (tripleBlockComponentMap U hsize)))) (blockSystem.baseBlock U B)
  let χ := e.toMonoidHom.comp f
  obtain ⟨z,hz⟩ := nine_triple_translation_coordinate_surjective U hB hsize (blockSystem.baseBlock U B)
    (e.symm (Multiplicative.ofAdd (1 : ZMod 3)))
  refine ⟨χ,z,?_⟩
  change e (f z) ≠ 1
  rw [show f z = _ from hz,e.apply_symm_apply]
  decide

end Erdos1162
end M1020

section M1055
open Equiv Filter
open scoped BigOperators

namespace Erdos1162

private theorem card_ten_six_weighted_comparison (b : ℕ)
    (U : Subgroup (Perm (Fin 10))) (V : Subgroup (Perm (Fin 6))) (D : ℕ)
    (hcomp : ∀ J : Subgroup (Perm (Fin b)), Nat.card (OrbitQuotientMap J U) ≤
      D*5^(b/5)*Nat.card (OrbitQuotientMap J V)) :
    Nat.card {H : Subgroup (Perm (Fin (b+10))) // ∃ u, InducesLocalAction H u U} ≤
      (b+10).descFactorial 10*(D*5^(b/5)*(fun n : ℕ => Nat.card (Subgroup (Perm (Fin n)))) (b+6)) := by
  classical
  apply (card_subgroups_with_local_action_le_sum b 10 U).trans
  apply Nat.mul_le_mul_left
  apply (Finset.sum_le_sum (fun J _ => hcomp J)).trans
  rw [← Finset.mul_sum]
  exact Nat.mul_le_mul_left _ (by simpa using orbitQuotientMap_tail_le b 6 0 0 V)

private theorem ten_six_weighted_pointing_budget (D : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ b : ℕ in atTop,
      ((b+10).descFactorial 10:ℝ)*((D:ℝ)*(5:ℝ)^(b/5)*(fun n : ℕ => Nat.card (Subgroup (Perm (Fin n)))) (b+6)) /
          subgroupCountBenchmark (b+10) ≤
        K*(2:ℝ)^(-(1/128:ℝ)*((b+6:ℕ):ℝ))*(fun n : ℕ => subgroupFamilyRatio n (fun _ => True)) (b+6) := by
  obtain ⟨K,hK,hbudget⟩ :=
    strict_width_cold_budget 4 D (7/15) (Nat.cast_nonneg D) (by norm_num)
  have hshift : Tendsto (fun b : ℕ => b+6) atTop atTop :=
    tendsto_atTop_atTop.mpr fun n => ⟨n,fun b hb => by omega⟩
  refine ⟨K,hK,?_⟩
  filter_upwards [hshift.eventually hbudget, hshift.eventually
    (eventually_shifted_pow_le_mul_two_rpow 0 6 (c := 1/60) (by norm_num))]
    with b hb hp
  let t := b+6
  have ht : t+4 = b+10 := rfl
  have hfactor : ((b+10).descFactorial 10:ℝ) =
      (t.descFactorial 6:ℝ)*((b+10).descFactorial 4:ℝ) := by
    have h := (Nat.descFactorial_mul_descFactorial (n := b+10) (show 4 ≤ 10 by decide)).symm
    rw [show b+10-4=t by dsimp [t]; omega, show (10:ℕ)-4=6 by decide] at h
    exact_mod_cast h
  have hpow : (5:ℝ)^(b/5) ≤ (2:ℝ)^((7/15:ℝ)*(t:ℝ)) := by
    apply (five_power_floor_le b).trans
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    exact mul_le_mul_of_nonneg_left
      (by exact_mod_cast (show b ≤ t by dsimp [t]; omega)) (by norm_num)
  have hdesc : (t.descFactorial 6:ℝ) ≤ (t:ℝ)^6 := by
    exact_mod_cast Nat.descFactorial_le_pow t 6
  change ((t+4).descFactorial 4:ℝ)*((D:ℝ)*(2:ℝ)^((7/15:ℝ)*(t:ℝ)))*
      (fun n : ℕ => Nat.card (Subgroup (Perm (Fin n)))) t / subgroupCountBenchmark (t+4) ≤ _ at hb
  rw [ht] at hb
  have hb' : ((b+10).descFactorial 4:ℝ)*((D:ℝ)*(2:ℝ)^((7/15:ℝ)*(t:ℝ)))*
      (fun n : ℕ => Nat.card (Subgroup (Perm (Fin n)))) t / subgroupCountBenchmark (b+10) ≤
        K*(2:ℝ)^(-(1/60:ℝ)*(t:ℝ))*(fun n : ℕ => subgroupFamilyRatio n (fun _ => True)) t := by
    simpa only [five_count_ratio_eq_total,Nat.reduceDiv,Nat.cast_ofNat,
      show -(((2:ℝ)/4-7/15)/2) = -(1/60) by norm_num] using hb
  have hp' : (t:ℝ)^6*(2:ℝ)^(-(1/60:ℝ)*(t:ℝ)) ≤ (2:ℝ)^(-(1/128:ℝ)*(t:ℝ)) := by
    have h : (t:ℝ)^6*(2:ℝ)^(-(1/60:ℝ)*(t:ℝ)) ≤ (2:ℝ)^(-(1/120:ℝ)*(t:ℝ)) := by
      have h := mul_le_mul_of_nonneg_right hp (by positivity : (0:ℝ) ≤ (2:ℝ)^(-(1/60:ℝ)*(t:ℝ)))
      rw [mul_assoc,← Real.rpow_add (by norm_num)] at h
      simpa only [t,Nat.add_zero,Nat.reduceAdd,Nat.cast_one,one_pow,one_mul,
        show (1/60:ℝ)*((b+6:ℕ):ℝ)/2+-(1/60:ℝ)*((b+6:ℕ):ℝ) = -(1/120:ℝ)*((b+6:ℕ):ℝ) by ring]
        using h
    apply h.trans
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    linarith [Nat.cast_nonneg (α := ℝ) t]
  change _ ≤ K*(2:ℝ)^(-(1/128:ℝ)*(t:ℝ))*(fun n : ℕ => subgroupFamilyRatio n (fun _ => True)) t
  calc
    _ ≤ (t.descFactorial 6:ℝ)*(((b+10).descFactorial 4:ℝ)*
        ((D:ℝ)*(2:ℝ)^((7/15:ℝ)*(t:ℝ)))*(fun n : ℕ => Nat.card (Subgroup (Perm (Fin n)))) t /
        subgroupCountBenchmark (b+10)) := by
      rw [hfactor, ← mul_div_assoc]
      apply div_le_div_of_nonneg_right _ (subgroupCountBenchmark_pos _).le
      have hweighted :
          (D:ℝ)*(5:ℝ)^(b/5)*(fun n : ℕ => Nat.card (Subgroup (Perm (Fin n)))) t ≤
            (D:ℝ)*(2:ℝ)^((7/15:ℝ)*(t:ℝ))*(fun n : ℕ => Nat.card (Subgroup (Perm (Fin n)))) t :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg _))
          (Nat.cast_nonneg _)
      calc
        _ ≤ ((t.descFactorial 6:ℝ)*((b+10).descFactorial 4:ℝ))*
            ((D:ℝ)*(2:ℝ)^((7/15:ℝ)*(t:ℝ))*(fun n : ℕ => Nat.card (Subgroup (Perm (Fin n)))) t) :=
          mul_le_mul_of_nonneg_left hweighted (by positivity)
        _ = _ := by ring
    _ ≤ (t:ℝ)^6*(K*(2:ℝ)^(-(1/60:ℝ)*(t:ℝ))*(fun n : ℕ => subgroupFamilyRatio n (fun _ => True)) t) :=
      mul_le_mul hdesc hb' (div_nonneg (by positivity) (subgroupCountBenchmark_pos _).le)
        (by positivity)
    _ = K*((t:ℝ)^6*(2:ℝ)^(-(1/60:ℝ)*(t:ℝ)))*(fun n : ℕ => subgroupFamilyRatio n (fun _ => True)) t := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp' hK)
      (familyRatio_nonneg ..)

theorem ten_six_weighted_comparison_forward_row
    (U : Subgroup (Perm (Fin 10))) (V : Subgroup (Perm (Fin 6))) (D : ℕ)
    (hcomp : ∀ (b : ℕ) (J : Subgroup (Perm (Fin b))), Nat.card (OrbitQuotientMap J U) ≤
      D*5^(b/5)*Nat.card (OrbitQuotientMap J V)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop,
      subgroupFamilyRatio n (fun H => ∃ u, InducesLocalAction H u U) ≤
        K*(2:ℝ)^(-(1/256:ℝ)*n)/n * ∑ m ∈ Finset.range n, (fun n : ℕ => subgroupFamilyRatio n (fun _ => True)) m := by
  obtain ⟨K,hK,hpoint⟩ := ten_six_weighted_pointing_budget D
  refine ⟨K,hK,?_⟩
  filter_upwards [(tendsto_sub_atTop_nat 10).eventually hpoint, eventually_ge_atTop 16,
    eventually_shifted_pow_le_mul_two_rpow 0 1 (c := 1/512) (by norm_num)]
    with n hn hnge hdecay
  let b := n-10
  let t := b+6
  have hnb : b+10 = n := by dsimp [b]; omega
  have hpos : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hsum : (fun n : ℕ => subgroupFamilyRatio n (fun _ => True)) t ≤ ∑ m ∈ Finset.range n, (fun n : ℕ => subgroupFamilyRatio n (fun _ => True)) m := by
    apply Finset.single_le_sum (f := (fun n : ℕ => subgroupFamilyRatio n (fun _ => True))) (fun m _ => familyRatio_nonneg m _)
    exact Finset.mem_range.mpr (by dsimp [b,t]; omega)
  have hexp : (2:ℝ)^(-(1/128:ℝ)*(t:ℝ)) ≤ (2:ℝ)^(-(3/512:ℝ)*n) := by
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    have hnt : (3:ℝ)*n ≤ 4*(t:ℝ) := by
      exact_mod_cast (show 3*n ≤ 4*t by dsimp [b,t]; omega)
    linarith
  have hrate : (2:ℝ)^(-(3/512:ℝ)*n) ≤ (2:ℝ)^(-(1/256:ℝ)*n)/n := by
    have hsmall : (n:ℝ)*(2:ℝ)^(-(1/512:ℝ)*n) ≤ 1 := by
      have h : (n:ℝ)*(2:ℝ)^(-(1/512:ℝ)*n) ≤ (2:ℝ)^(-(1/1024:ℝ)*n) := by
        have h := mul_le_mul_of_nonneg_right hdecay (by positivity : (0:ℝ) ≤ (2:ℝ)^(-(1/512:ℝ)*n))
        rw [mul_assoc,← Real.rpow_add (by norm_num)] at h
        simpa only [Nat.add_zero,Nat.reduceAdd,Nat.cast_one,pow_one,one_mul,
          show (1/512:ℝ)*n/2+-(1/512:ℝ)*n = -(1/1024:ℝ)*n by ring] using h
      exact h.trans (Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
        (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (Nat.cast_nonneg _)))
    apply (le_div_iff₀ hpos).mpr
    rw [show -(3/512:ℝ)*n=-(1/256:ℝ)*n+(-(1/512:ℝ)*n) by ring,
      Real.rpow_add (by norm_num),mul_assoc,mul_comm ((2:ℝ)^(-(1/512:ℝ)*n)) (n:ℝ)]
    exact mul_le_of_le_one_right (by positivity) hsmall
  have hcount := card_ten_six_weighted_comparison b U V D (hcomp b)
  have hq : subgroupFamilyRatio (b+10) (fun H => ∃ u, InducesLocalAction H u U) ≤
      K*(2:ℝ)^(-(1/128:ℝ)*(t:ℝ))*(fun n : ℕ => subgroupFamilyRatio n (fun _ => True)) t := by
    rw [subgroupFamilyRatio]
    apply (div_le_div_of_nonneg_right (Nat.cast_le.mpr hcount) (subgroupCountBenchmark_pos _).le).trans
    push_cast
    exact hn
  rw [hnb] at hq
  apply hq.trans
  rw [mul_div_assoc]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (hexp.trans hrate) hK) hsum
    (familyRatio_nonneg ..) (by positivity)

end Erdos1162
end M1055

section M1060
open Equiv MulAction
open scoped Pointwise

namespace Erdos1162

open WreathProduct

private theorem cube_one_perm_three_even :
    ∀ p : Perm (Fin 3), p^3 = 1 → Perm.sign p = 1 := by decide

variable (U : Subgroup (Perm (Fin 8))) [IsPretransitive U (Fin 8)]
    {x : Fin 8} {B : Set (Fin 8)} (hB : IsMinimalBlock U x B)
    (hsize : Nat.card B = 4) (hblocks : Nat.card (blockSystem U B) = 2)

include hblocks

theorem two_quartet_cubic_core_ne_bot (hthree : 3 ∣ Nat.card (inducedGroup (stabilizer U B) B)) :
    quartetCubicCore (quartetPairingWreath U hB hsize)
      (quartetPairing (inducedGroup (stabilizer U B) B) hsize).range.subtype ≠ ⊥ := by
  let E := quartetTranslationKernel U hB hsize
  let R := U ⧸ E
  let T := inducedGroup U (blockSystem U B)
  let ρ : R →* WreathProduct (quartetPairing (inducedGroup (stabilizer U B) B) hsize).range T
    (blockSystem U B) := quartetPairingWreath U hB hsize
  let f := (quartetPairing (inducedGroup (stabilizer U B) B) hsize).range.subtype
  have hU : 3 ∣ Nat.card U := hthree.trans
    ((Subgroup.card_dvd_of_surjective (f := toInducedGroup (stabilizer U B) B)
      toInducedGroup_surjective).trans
      (stabilizer U B).card_subgroup_dvd_card)
  have hE : IsPGroup 2 E := by
    intro k
    refine ⟨1,?_⟩
    rw [pow_one]
    apply quartetTranslationCoordinates_injective U hB hsize
    rw [map_pow,map_one]
    apply Multiplicative.toAdd.injective
    change 2 • ((quartetTranslationCoordinates U hB hsize) k).toAdd = 0
    rw [← Nat.cast_smul_eq_nsmul (ZMod 2),show ((2:ℕ):ZMod 2) = 0 by decide,zero_smul]
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨i,hi⟩ := IsPGroup.iff_card.mp hE
  have hE' : ¬ 3 ∣ Nat.card E := by
    rw [hi]
    exact fun h => (by decide : ¬ 3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow h)
  have hR : 3 ∣ Nat.card R := by
    rw [E.card_eq_card_quotient_mul_card_subgroup] at hU
    exact (Nat.prime_three.dvd_mul.mp hU).resolve_right hE'
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨z,hz⟩ := exists_prime_orderOf_dvd_card' (G := R) 3 hR
  have hz₃ : z^3 = 1 := orderOf_dvd_iff_pow_eq_one.mp (dvd_of_eq hz)
  have hT : Nat.card T ∣ 2 := by
    have ht := T.card_subgroup_dvd_card
    rwa [Nat.card_perm,hblocks,show (2:ℕ).factorial = 2 by decide] at ht
  have htop : (ρ z).right = 1 := by
    let p := wreathTopHom ρ
    have hpo : orderOf (p z) ∣ 3 := (orderOf_map_dvd p z).trans (dvd_of_eq hz)
    have hpt : orderOf (p z) ∣ 2 := (orderOf_dvd_natCard (p z)).trans hT
    apply orderOf_eq_one_iff.mp
    have hd := Nat.dvd_gcd hpo hpt
    exact Nat.dvd_one.mp hd
  have hleft (i : blockSystem U B) : ((ρ z).left i)^3 = 1 := by
    have hz' : (ρ z)^3 = 1 := by rw [← map_pow,hz₃,map_one]
    have h := congrArg (fun g => g.left i) hz'
    simpa [pow_succ,mul_left_apply,SemidirectProduct.mul_right,htop,one_smul] using h
  have hmem : z ∈ quartetCubicCore ρ f := by
    apply mem_ker_map_comp.mpr
    refine ⟨htop,fun i => ?_⟩
    exact cube_one_perm_three_even (f ((ρ z).left i)) (by rw [← map_pow,hleft,map_one])
  intro he
  have hz' := Subgroup.mem_bot.mp (he ▸ hmem)
  rw [hz',orderOf_one] at hz
  contradiction

theorem two_quartet_common_cubic_core_card_three
    (hthree : 3 ∣ Nat.card (inducedGroup (stabilizer U B) B))
    (hsame : let ρ := quartetPairingWreath U hB hsize
      let f := (quartetPairing (inducedGroup (stabilizer U B) B) hsize).range.subtype
      ∀ i j : blockSystem U B, (quartetCubicCoordinate ρ f i).ker = (quartetCubicCoordinate ρ f j).ker) :
    Nat.card (quartetCubicCore (quartetPairingWreath U hB hsize)
      (quartetPairing (inducedGroup (stabilizer U B) B) hsize).range.subtype) = 3 :=
  quartet_cubic_core_card_eq_three_of_same_kernels _ _ (quartetPairingWreath_injective U hB hsize)
    Subtype.val_injective (quartetPairingWreath_top_transitive U hB hsize)
    (two_quartet_cubic_core_ne_bot U hB hsize hblocks hthree) (blockSystem.baseBlock U B)
    (fun i => hsame i (blockSystem.baseBlock U B))

set_option maxHeartbeats 600000 in

theorem two_quartet_common_cubic_pairing_graph
    (hthree : 3 ∣ Nat.card (inducedGroup (stabilizer U B) B))
    (hsame : let ρ := quartetPairingWreath U hB hsize
      let f := (quartetPairing (inducedGroup (stabilizer U B) B) hsize).range.subtype
      ∀ i j : blockSystem U B, (quartetCubicCoordinate ρ f i).ker = (quartetCubicCoordinate ρ f j).ker)
    (i : blockSystem U B) :
    let ρ := quartetPairingWreath U hB hsize
    ∀ r, (ρ r).right = 1 → (ρ r).left i = 1 → r = 1 := by
  let ρ : U ⧸ quartetTranslationKernel U hB hsize →* WreathProduct
      (quartetPairing (inducedGroup (stabilizer U B) B) hsize).range
      (inducedGroup U (blockSystem U B)) (blockSystem U B) := quartetPairingWreath U hB hsize
  let f := (quartetPairing (inducedGroup (stabilizer U B) B) hsize).range.subtype
  let N := quartetCubicCore ρ f
  let c (i : blockSystem U B) := quartetCubicCoordinate ρ f i
  have hsame' (k j : blockSystem U B) : (c k).ker = (c j).ker := hsame k j
  have hjoint := WreathProduct.pi_kernelCoordinate_injective (ρ := ρ)
    (quartetPairingWreath_injective U hB hsize) (Perm.sign.comp f)
  have hci (j : blockSystem U B) : Function.Injective (c j) := by
    apply (injective_iff_map_eq_one (c j)).mpr
    intro n hn
    apply hjoint
    funext k
    have hmem : n ∈ (c k).ker := (hsame' k j).symm ▸ (show n ∈ (c j).ker from hn)
    apply Subtype.ext
    exact (MonoidHom.mem_ker.mp hmem).trans (map_one (c k)).symm
  have hN : Nat.card N = 3 :=
    two_quartet_common_cubic_core_card_three U hB hsize hblocks hthree hsame
  let : Nontrivial N := Finite.one_lt_card_iff_nontrivial.mp (by rw [hN]; decide)
  obtain ⟨n,hn⟩ := exists_ne (1:N)
  change ∀ r : U ⧸ quartetTranslationKernel U hB hsize,
    (ρ r).right = 1 → (ρ r).left i = 1 → r = 1
  intro r htop hi
  have hconj : MulAut.conjNormal r n = n := by
    apply hci i
    have h := quartetCubicCoordinate_conj ρ f r n i
    simpa [c,htop,hi] using h
  have hmem : r ∈ N := by
    apply mem_ker_map_comp.mpr
    refine ⟨htop,fun j => ?_⟩
    let p := f ((ρ r).left j)
    let q := f (c j n)
    have hq : q ≠ 1 := by
      intro h
      apply hn
      apply hci j
      rw [map_one]
      exact Subtype.val_injective (h.trans (map_one f).symm)
    have hqEven : Perm.sign q = 1 := by
      exact (mem_ker_map_comp.mp n.property).2 j
    have hcentral : c j n = (ρ r).left j * c j n * ((ρ r).left j)⁻¹ := by
      simpa only [htop,one_smul,hconj] using quartetCubicCoordinate_conj ρ f r n j
    have hcomm : (ρ r).left j * c j n = c j n * (ρ r).left j := by
      have h := congrArg (fun a => a * (ρ r).left j) hcentral
      simpa only [mul_assoc,inv_mul_cancel,mul_one] using h.symm
    exact fin_three_sign_of_commuting_even p q
      ⟨hq,hqEven,by simpa only [map_mul] using congrArg f hcomm⟩
  have hn' : (⟨r,hmem⟩ : N) = 1 := by
    apply hci i
    exact hi.trans (map_one (c i)).symm
  exact congrArg Subtype.val hn'

end Erdos1162
end M1060

section M104
open Filter
open scoped Topology

namespace Erdos1162

def primitiveOrderBudget (w : ℕ) : ℕ :=
  4*(Nat.log 2 w+1)^2*2^(Nat.log 2 w/2)

def BlockOrderLogSublinear (q : ℕ → ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ r : ℕ in atTop, (q r:ℝ)*(Nat.log 2 r+1) ≤ ε*r

private theorem eventually_succ_pow_le_two_pow (D k : ℕ) :
    ∀ᶠ j : ℕ in atTop, D*(j+1)^k ≤ 2^j := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp ((tendsto_pow_const_div_const_pow_of_one_lt k
    (by norm_num : (1:ℝ)<2)).eventually_lt_const
      (show (0:ℝ)<1/(2^k*((D:ℝ)+1)) by positivity))
  filter_upwards [eventually_ge_atTop (max N 1)] with j hj
  have h := hN j ((le_max_left ..).trans hj)
  change (j:ℝ)^k / 2^j < 1/(2^k*((D:ℝ)+1)) at h
  have he := (div_lt_div_iff₀ (by positivity : (0:ℝ)<2^j) (by positivity)).mp h
  have hR : (2:ℝ)^k*((D:ℝ)+1)*(j:ℝ)^k ≤ 2^j := by linarith
  have hNat : 2^k*(D+1)*j^k ≤ 2^j := by exact_mod_cast hR
  have hj₁ : j+1 ≤ 2*j := by have := (le_max_right N 1).trans hj; omega
  calc
    _ ≤ D*(2*j)^k := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hj₁ _)
    _ = 2^k*D*j^k := by rw [mul_pow]; ring
    _ ≤ 2^k*(D+1)*j^k := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.le_succ D))
    _ ≤ _ := hNat

private theorem tendsto_binary_log : Tendsto (Nat.log 2) atTop atTop := by
  apply tendsto_atTop.mpr
  intro N
  filter_upwards [eventually_ge_atTop (2^N : ℕ)] with w hw
  exact Nat.le_log_of_pow_le (by decide) hw

private theorem tendsto_half_binary_log : Tendsto (fun w : ℕ => Nat.log 2 w / 2) atTop atTop := by
  apply tendsto_atTop.mpr
  intro N
  filter_upwards [eventually_ge_atTop (2^(2*N) : ℕ)] with w hw
  have h := Nat.le_log_of_pow_le (by decide : 1 < 2) hw
  omega

theorem quasipolynomial_le_largeOrbitOrderCutoff (D k : ℕ) :
    ∀ᶠ w : ℕ in atTop, w^(D*(Nat.log 2 w+1)^k) ≤ largeOrbitOrderCutoff w := by
  filter_upwards [tendsto_binary_log.eventually (eventually_succ_pow_le_two_pow (1024*D) (k+2)),
    eventually_ge_atTop 1] with w hw hpos
  let l := Nat.log 2 w+1
  have h₀ : w ≤ 2^l := (Nat.lt_pow_succ_log_self (by decide) w).le
  apply (Nat.pow_le_pow_left h₀ _).trans
  rw [← pow_mul]
  unfold largeOrbitOrderCutoff
  apply Nat.pow_le_pow_right (by decide)
  apply (Nat.le_div_iff_mul_le (by change 0 < 1024*l; positivity)).mpr
  calc
    _ = (1024*D)*l^(k+2) := by change l*(D*l^k)*(1024*l) = _; rw [pow_add,pow_two]; ring
    _ ≤ 2^(Nat.log 2 w) := hw
    _ ≤ w := Nat.pow_log_le_self 2 (by omega)

theorem dyadic_sqrt_log_order_le_largeOrbitOrderCutoff (D k : ℕ) :
    ∀ᶠ w : ℕ in atTop,
      2^(D*(Nat.log 2 w+1)^k*2^(Nat.log 2 w/2)) ≤ largeOrbitOrderCutoff w := by
  filter_upwards [tendsto_half_binary_log.eventually
    (eventually_succ_pow_le_two_pow (1024*D*2^(k+1)) (k+1)),
    eventually_ge_atTop 1] with w hw hpos
  let l := Nat.log 2 w
  let t := l/2
  have hlen : l+1 ≤ 2*(t+1) := by dsimp [t]; omega
  have hpoly : 1024*D*(l+1)^(k+1) ≤ 2^t := by
    calc
      _ ≤ 1024*D*(2*(t+1))^(k+1) :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hlen _)
      _ = (1024*D*2^(k+1))*(t+1)^(k+1) := by rw [mul_pow]; ring
      _ ≤ 2^t := hw
  unfold largeOrbitOrderCutoff
  apply Nat.pow_le_pow_right (by decide)
  apply (Nat.le_div_iff_mul_le (by positivity : 0 < 1024*(l+1))).mpr
  calc
    _ = (1024*D*(l+1)^(k+1))*2^t := by
      change D*(l+1)^k*2^t*(1024*(l+1)) = _
      rw [pow_succ]
      ring
    _ ≤ 2^t*2^t := Nat.mul_le_mul_right _ hpoly
    _ = 2^(t+t) := (pow_add _ _ _).symm
    _ ≤ 2^l := Nat.pow_le_pow_right (by decide) (by dsimp [t]; omega)
    _ ≤ w := Nat.pow_log_le_self 2 (by omega)

theorem primitive_order_block_budget : BlockOrderLogSublinear primitiveOrderBudget := by
  intro ε hε
  let D := ⌈(1:ℝ)/ε⌉₊
  have hD : (1:ℝ)/ε ≤ D := Nat.le_ceil _
  filter_upwards [dyadic_sqrt_log_order_le_largeOrbitOrderCutoff (4*D) 2] with w hw
  let l := Nat.log 2 w+1
  change 2^((4*D)*l^2*2^(Nat.log 2 w/2)) ≤ 2^(w/(1024*l)) at hw
  have hh := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hw
  have hcost : D*primitiveOrderBudget w*l ≤ w := by
    calc
      _ ≤ (4*D)*l^2*2^(Nat.log 2 w/2)*(1024*l) := by
        have hnorm : D*primitiveOrderBudget w*l = ((4*D)*l^2*2^(Nat.log 2 w/2))*l := by
          unfold primitiveOrderBudget
          change D*(4*l^2*2^(Nat.log 2 w/2))*l = _
          ring
        rw [hnorm]
        apply Nat.mul_le_mul_left
        exact le_mul_of_one_le_left (by positivity) (by decide)
      _ ≤ w := (Nat.le_div_iff_mul_le (by positivity : 0 < 1024*l)).mp hh
  have hreal : (D:ℝ)*((primitiveOrderBudget w:ℝ)*(l:ℝ)) ≤ w := by
    have hn : D*(primitiveOrderBudget w*l) ≤ w := by rwa [← Nat.mul_assoc]
    exact_mod_cast hn
  have he := (mul_le_mul_of_nonneg_right hD
    (show 0 ≤ (primitiveOrderBudget w:ℝ)*(l:ℝ) by positivity)).trans hreal
  rw [div_mul_eq_mul_div,one_mul] at he
  simpa only [l,Nat.cast_add,Nat.cast_one,mul_comm (w:ℝ) ε] using (div_le_iff₀ hε).mp he

theorem primitive_order_block_budget_mul (C : ℕ) :
    BlockOrderLogSublinear (fun r => (C+1)*primitiveOrderBudget r) := by
  intro ε hε
  have hC : 0 < (C:ℝ)+1 := by positivity
  filter_upwards [primitive_order_block_budget (ε/((C:ℝ)+1)) (div_pos hε hC)] with r hr
  rw [Nat.cast_mul,Nat.cast_add,Nat.cast_one,mul_assoc]
  calc
    _ ≤ ((C:ℝ)+1)*(ε/((C:ℝ)+1)*r) := mul_le_mul_of_nonneg_left hr hC.le
    _ = ε*r := by field_simp

theorem babai_power_le_primitive_order_budget (n : ℕ) :
    n^(8*(Nat.sqrt (n-1)+1)*(Nat.log 2 n+1)) ≤ 2^((3+1)*primitiveOrderBudget n) := by
  let l := Nat.log 2 n+1
  let t := Nat.log 2 n/2
  let s := Nat.sqrt (n-1)+1
  have hn : n < 2^l := Nat.lt_pow_succ_log_self (by decide) n
  have ht : l ≤ (t+1)*2 := by dsimp [l,t]; omega
  have hs : s ≤ 2^(t+1) := by
    change Nat.sqrt (n-1)+1 ≤ 2^(t+1)
    apply Nat.succ_le_of_lt
    apply Nat.sqrt_lt'.mpr
    calc
      n-1 ≤ n := Nat.sub_le _ _
      _ < 2^l := hn
      _ ≤ (2^(t+1))^2 := by rw [← pow_mul]; exact Nat.pow_le_pow_right (by decide) ht
  change n^(8*s*l) ≤ 2^((3+1)*(4*l^2*2^t))
  apply (Nat.pow_le_pow_left hn.le _).trans
  rw [← pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  calc
    l*(8*s*l) ≤ l*(8*2^(t+1)*l) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hs))
    _ = (3+1)*(4*l^2*2^t) := by rw [pow_succ]; ring

theorem babai_power_le_orbit_order_cutoff :
    ∀ᶠ n : ℕ in atTop,
      n^(8*(Nat.sqrt (n-1)+1)*(Nat.log 2 n+1)) ≤ largeOrbitOrderCutoff n := by
  filter_upwards [dyadic_sqrt_log_order_le_largeOrbitOrderCutoff 16 2] with n hn
  apply (babai_power_le_primitive_order_budget n).trans
  convert hn using 2
  unfold primitiveOrderBudget
  ring

theorem exponent_le_largeOrbitOrderCutoff {q : ℕ → ℕ}
    (hq : BlockOrderLogSublinear q) :
    ∀ᶠ w : ℕ in atTop, 2^(q w) ≤ largeOrbitOrderCutoff w := by
  filter_upwards [hq (1/1024) (by norm_num)] with w hw
  unfold largeOrbitOrderCutoff
  apply Nat.pow_le_pow_right (by decide)
  apply (Nat.le_div_iff_mul_le (by positivity)).mpr
  have he : (1024:ℝ)*((q w:ℝ)*(Nat.log 2 w+1)) ≤ w := by linarith only [hw]
  have hr : ((q w*(1024*(Nat.log 2 w+1)):ℕ):ℝ) ≤ w := by
    push_cast
    nlinarith only [he]
  exact_mod_cast hr

end Erdos1162
end M104

section M139
open Equiv Filter MulAction
open scoped BigOperators IsMulCommutative Pointwise

namespace Erdos1162

open WreathProduct

def HasSixteenAffineBlockAction {w : ℕ} (U : Subgroup (Perm (Fin w))) : Prop :=
  ∃ (ht : IsPretransitive U (Fin w)) (x : Fin w), letI := ht
    ∃ B : Set (Fin w), IsMinimalBlock U x B ∧ Nat.card B = 16 ∧
      ∃ N : Subgroup (inducedGroup (stabilizer U B) B), N.Normal ∧ N ≠ ⊥ ∧ IsMulCommutative N ∧
        ∀ M : Subgroup (inducedGroup (stabilizer U B) B), M.Normal → M ≤ N → M = ⊥ ∨ M = N

def HasBoundedSixteenAffineBlockAction (W : ℕ) {n : ℕ} (H : Subgroup (Perm (Fin n))) : Prop :=
  ∃ w : ℕ, w < W ∧ ∃ U : Subgroup (Perm (Fin w)),
    HasSixteenAffineBlockAction U ∧ ∃ u, InducesLocalAction H u U

set_option maxHeartbeats 600000 in

theorem sixteen_affine_block_local_forward_row_of_eight_action {w : ℕ}
    (U : Subgroup (Perm (Fin w))) (hU : HasSixteenAffineBlockAction U)
    (hAction : ∃ f : ((Fin 4 → ZMod 2) ≃ₗ[ZMod 2] (Fin 4 → ZMod 2)) →* Perm (Fin 8),
      Function.Injective f)
    (hcoarse : ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop,
      (Nat.card (Subgroup (Perm (Fin n))):ℝ) ≤ (2:ℝ)^((1/16+δ)*(n:ℝ)^2)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop,
      subgroupFamilyRatio n (fun H => ∃ u, InducesLocalAction H u U) ≤
        K*(2:ℝ)^(-(1/256:ℝ)*n)/n * ∑ m ∈ Finset.range n, (fun n : ℕ => subgroupFamilyRatio n (fun _ => True)) m := by
  classical
  obtain ⟨ht,x,B,hB,hsize,N,hN,hne,hcomm,hmin⟩ := hU
  let := ht
  let := hN
  let := hcomm
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let s := Nat.card (blockSystem U B)
  have hs : 2 ≤ s := hB.two_le_card_blockSystem
  have hw : 16*s=w := by simpa only [Nat.card_fin,hsize,s] using hB.card_mul_card_blockSystem
  let : Fintype (blockSystem U B) := Fintype.ofFinite _
  let Q := inducedGroup U (blockSystem U B)
  let t := Classical.arbitrary (Transversal U hB.canonicalLabelling.baseLabel)
  let ρ : U →* WreathProduct (inducedGroup (stabilizer U B) B) Q (blockSystem U B) :=
    hB.canonicalLabelling.imprimitiveEmbedding t
  have hρ : Function.Injective ρ := hB.canonicalLabelling.imprimitiveEmbedding_injective t
  have htop : Function.Surjective (rightHom.comp ρ) := toInducedGroup_surjective
  let : IsPretransitive Q (blockSystem U B) := inferInstance
  obtain ⟨q,r,hr,seeds,hseed⟩ := exists_cycle_cover_of_pretransitive (Q := Q) hs
  obtain ⟨g,hg⟩ := htop q
  change (ρ g).right = q at hg
  have hcover (i : (blockSystem U B)) : ∃ j : Fin r, ∃ n : ℕ, (ρ g).right^n • seeds j = i := by
    rw [hg]
    exact hseed i
  let x₀ : B := ⟨x,hB.mem⟩
  have hP := hB.isPreprimitive_inducedGroup
  obtain ⟨hpow,hdim⟩ := primitive_binary_affine_translation_dimension hP x₀ N hne hmin (d := 4) hsize
  obtain ⟨j,hj⟩ := primitive_affine_stabilizer_linear_chart hP x₀ N hne hpow hdim
  obtain ⟨g₀,hg₀⟩ := hAction
  let f₀ := g₀.comp j
  have hf₀ : Function.Injective f₀ := hg₀.comp hj
  let φ := primitive_affine_complement_projection hP x₀ N hne
  have hφ : φ.ker = N := primitive_affine_complement_projection_ker hP x₀ N hne
  let : IsMulCommutative φ.ker := by rw [hφ]; infer_instance
  have hLocal : ∀ x : φ.ker, x^2 = 1 := by rw [hφ]; exact hpow
  let K := ((WreathProduct.map φ).comp ρ).ker
  obtain ⟨hKcomm,hKpow⟩ := elementary_compression_kernel_properties ρ φ hρ hLocal
  let : IsMulCommutative K := hKcomm
  let := zmodModule hLocal
  let : Finite (Additive φ.ker) := inferInstanceAs (Finite φ.ker)
  let : Module.Finite (ZMod 2) (Additive φ.ker) := Module.Finite.of_finite
  have hcard : Nat.card (Additive φ.ker) = 16 := by
    rw [Nat.card_congr Additive.toMul,hφ]
    exact (Nat.card_congr (primitive_commutative_normal_eval_equiv hP x₀ N hne)).trans hsize
  have hdim' : Module.finrank (ZMod 2) (Additive φ.ker) = 4 := by
    rw [Module.natCard_eq_pow_finrank (K := ZMod 2),Nat.card_zmod,show (16:ℕ) = 2^4 by decide] at hcard
    exact le_antisymm ((Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hcard.le)
      ((Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hcard.ge)
  have hgen := elementary_compression_dual_uniform_of_cycle_cover ρ hρ φ hLocal hKpow g seeds hcover
  rw [hdim'] at hgen
  let ρ' := QuotientGroup.kerLift ((WreathProduct.map φ).comp ρ)
  let e := WreathProduct.map (Q := Q) (I := blockSystem U B) f₀
  have he : Function.Injective e := WreathProduct.map_injective hf₀
  let label : blockSystem U B ≃ Fin s := Finite.equivFin (blockSystem U B)
  let f := (WreathProduct.toPermOfNumbering (Perm (Fin 8)) Q 8 label).comp (e.comp ρ')
  have hf : Function.Injective f :=
    (WreathProduct.toPermOfNumbering_injective (B := Perm (Fin 8)) (Q := Q) (by decide) label).comp
      (he.comp (QuotientGroup.kerLift_injective _))
  have hv : 8*s < w := by omega
  have hgap : (51/200:ℝ)*(r*4:ℕ)+1/32+1/8 ≤ (((w-8*s)/2:ℕ):ℝ)/4 := by
    have heq : (w-8*s)/2 = 4*s := by omega
    rw [heq]
    have hr' : r*4 ≤ 2*s := by omega
    have hrR : ((r*4:ℕ):ℝ) ≤ ((2*s:ℕ):ℝ) := by exact_mod_cast hr'
    have hsR : (2:ℝ) ≤ s := by exact_mod_cast hs
    push_cast at hrR ⊢
    linarith
  exact elementary_binary_short_comparator_forward_row U K hKpow (r*4) hgen f hf hv hgap hcoarse

theorem bounded_sixteen_affine_block_forward_row_of_eight_action (W : ℕ)
    (hAction : ∃ f : ((Fin 4 → ZMod 2) ≃ₗ[ZMod 2] (Fin 4 → ZMod 2)) →* Perm (Fin 8),
      Function.Injective f)
    (hcoarse : ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop,
      (Nat.card (Subgroup (Perm (Fin n))):ℝ) ≤ (2:ℝ)^((1/16+δ)*(n:ℝ)^2)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop,
      subgroupFamilyRatio n (HasBoundedSixteenAffineBlockAction W) ≤
        K*(2:ℝ)^(-(1/256:ℝ)*n)/n * ∑ m ∈ Finset.range n, (fun n : ℕ => subgroupFamilyRatio n (fun _ => True)) m := by
  classical
  let T := Σ w : Fin W, {U : Subgroup (Perm (Fin w.val)) // HasSixteenAffineBlockAction U}
  let : Fintype T := Fintype.ofFinite _
  let P (t : T) {n : ℕ} (H : Subgroup (Perm (Fin n))) := ∃ u, InducesLocalAction H u t.2.val
  choose K hK hrow using fun t : T =>
    sixteen_affine_block_local_forward_row_of_eight_action t.2.val t.2.property hAction hcoarse
  refine ⟨∑ t, K t,Finset.sum_nonneg (fun t _ => hK t),?_⟩
  filter_upwards [Filter.eventually_all.mpr hrow] with n hn
  let Src := {H : Subgroup (Perm (Fin n)) // HasBoundedSixteenAffineBlockAction W H}
  let Rows (t : T) := {H : Subgroup (Perm (Fin n)) // P t H}
  have hmark (H : Src) : ∃ t : T, P t H.val := by
    obtain ⟨w,hw,U,hU,u,hu⟩ := H.property
    exact ⟨⟨⟨w,hw⟩,⟨U,hU⟩⟩,u,hu⟩
  let mark (H : Src) : Σ t : T, Rows t := ⟨(hmark H).choose,H.val,(hmark H).choose_spec⟩
  have hi : Function.Injective mark := fun H J he =>
    Subtype.ext (congrArg (fun x : Σ t : T, Rows t => x.2.val) he)
  have hcount := Nat.card_le_card_of_injective mark hi
  rw [Nat.card_sigma] at hcount
  have hreal : (Nat.card Src:ℝ) ≤ ∑ t, (Nat.card (Rows t):ℝ) := by exact_mod_cast hcount
  rw [subgroupFamilyRatio]
  apply (div_le_div_of_nonneg_right hreal (subgroupCountBenchmark_pos n).le).trans
  rw [Finset.sum_div]
  simp only [subgroupFamilyRatio] at hn
  apply (Finset.sum_le_sum (fun t _ => hn t)).trans_eq
  rw [← Finset.sum_mul,← Finset.sum_div,← Finset.sum_mul]
  rfl

end Erdos1162
end M139

section M197
open Equiv MulAction
open scoped commutatorElement

namespace Erdos1162

open BinaryPermutationGeneration

def binaryAugmentation (K : Type*) {I : Type*} [Group K] [MulAction K I]
    (M : Submodule (ZMod 2) (I → ZMod 2)) : Submodule (ZMod 2) (I → ZMod 2) :=
  Submodule.span (ZMod 2) (Set.range fun p : K × M => shift p.1 p.2.val + p.2.val)

private theorem shift_comp {K I : Type*} [Group K] [MulAction K I]
    (g h : K) (v : I → ZMod 2) : shift g (shift h v) = shift (g*h) v := by
  funext x
  simp only [shift_apply,mul_inv_rev,mul_smul]

private theorem binaryAugmentation_stable {K I : Type*} [Group K] [MulAction K I]
    {M : Submodule (ZMod 2) (I → ZMod 2)} (hM : Stable K M) : Stable K (binaryAugmentation K M) := by
  intro g v hv
  let A := binaryAugmentation K M
  change v ∈ Submodule.span (ZMod 2) (Set.range fun p : K × M => shift p.1 p.2.val + p.2.val) at hv
  induction hv using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨⟨h,m⟩,rfl⟩ := hx
    change shift g (shift h m.val + m.val) ∈ A
    rw [map_add]
    let w : M := ⟨shift g m.val,hM g _ m.property⟩
    apply Submodule.subset_span
    refine ⟨⟨g*h*g⁻¹,w⟩,?_⟩
    change shift (g*h*g⁻¹) (shift g m.val) + shift g m.val = _
    rw [shift_comp,shift_comp,inv_mul_cancel_right]
  | zero =>
    rw [map_zero]
    exact A.zero_mem
  | add x y _ _ hx hy =>
    rw [map_add]
    exact A.add_mem hx hy
  | smul a x _ hx =>
    rw [map_smul]
    exact A.smul_mem a hx

namespace CyclicBlockCoordinates

variable {X I : Type} {U : Subgroup (Perm X)} (F : CyclicBlockCoordinates U 2 I)

private theorem bits_conj_eq_shift (u : U) (k : F.blockKernel) :
    F.displacement (MulAut.conjNormal u k) = shift (F.blockPerm.rangeRestrict u) (F.displacement k) := by
  funext i
  change F.displacement (MulAut.conjNormal u k) i = F.displacement k ((F.blockPerm u)⁻¹ i)
  rw [MulAut.conjNormal_apply]
  exact F.displacement_conj u k.property i

private theorem bits_inv_eq (k : F.blockKernel) : F.displacement k⁻¹ = F.displacement k := by
  have h := congrArg Multiplicative.toAdd (map_inv F.displacementVector k)
  change F.displacement k⁻¹ = -(F.displacement k) at h
  rw [h]
  funext i
  change -(F.displacement k i) = F.displacement k i
  exact (show ∀ x : ZMod 2, -x=x by decide +kernel) _

theorem bits_square_eq_one (k : F.blockKernel) : k^2 = 1 := by
  apply F.displacementVector_injective
  rw [map_pow,map_one]
  change (2 : ℕ) • (F.displacementVector k).toAdd = 0
  rw [← Nat.cast_smul_eq_nsmul (ZMod 2), ZMod.natCast_self, zero_smul]

theorem bits_commutator_eq_top_difference (u : U) (k : F.blockKernel) :
    F.displacement (↑(MulAut.conjNormal u k * k⁻¹) : U) =
      shift (F.blockPerm.rangeRestrict u) (F.displacement k) + F.displacement k := by
  have h := congrArg Multiplicative.toAdd (map_mul F.displacementVector (MulAut.conjNormal u k) k⁻¹)
  change F.displacement (↑(MulAut.conjNormal u k*k⁻¹) : U) = F.displacement (MulAut.conjNormal u k) + F.displacement k⁻¹ at h
  rw [h,F.bits_conj_eq_shift,F.bits_inv_eq]

theorem card_normalSpace_eq (B : Subgroup U) (hB : B ≤ F.blockKernel) :
    Nat.card (F.normalSpace B hB) = Nat.card B := by
  let f (k : B) : F.normalSpace B hB := ⟨F.displacement k.val,⟨k,rfl⟩⟩
  have hi : Function.Injective f := by
    intro a b he
    have h : F.displacement (⟨a.val,hB a.property⟩ : F.blockKernel) = F.displacement b.val :=
      congrArg Subtype.val he
    have he : (⟨a.val,hB a.property⟩ : F.blockKernel) = ⟨b.val,hB b.property⟩ :=
      F.displacementVector_injective (congrArg Multiplicative.ofAdd h)
    exact Subtype.ext (congrArg (fun x : F.blockKernel => x.val) he)
  have hs : Function.Surjective f := by
    rintro ⟨v,hv⟩
    change ∃ n : B, F.displacement n.val = v at hv
    obtain ⟨n,rfl⟩ := hv
    exact ⟨n,rfl⟩
  exact (Nat.card_congr (Equiv.ofBijective f ⟨hi,hs⟩)).symm

theorem normalSpace_stable (B : Subgroup U) [B.Normal] (hB : B ≤ F.blockKernel) :
    Stable F.blockPerm.range (F.normalSpace B hB) := by
  intro g v hv
  obtain ⟨u,rfl⟩ := F.blockPerm.rangeRestrict_surjective g
  change ∃ n : B, F.displacement n.val = v at hv
  obtain ⟨n,rfl⟩ := hv
  let k : F.blockKernel := ⟨n.val,hB n.property⟩
  let gk : B := ⟨u*n.val*u⁻¹,(inferInstance : B.Normal).conj_mem n.val n.property u⟩
  exact ⟨gk,F.bits_conj_eq_shift u k⟩

theorem normalSpace_mono {A B : Subgroup U} (hA : A ≤ F.blockKernel) (hB : B ≤ F.blockKernel)
    (h : A ≤ B) : F.normalSpace A hA ≤ F.normalSpace B hB := by
  rintro _ ⟨a,rfl⟩
  exact ⟨⟨a.val,h a.property⟩,rfl⟩

theorem le_of_normalSpace_le {A B : Subgroup U} (hA : A ≤ F.blockKernel) (hB : B ≤ F.blockKernel)
    (h : F.normalSpace A hA ≤ F.normalSpace B hB) : A ≤ B := by
  intro a ha
  let k : F.blockKernel := ⟨a,hA ha⟩
  have hk : F.displacement k ∈ F.normalSpace A hA := ⟨⟨a,ha⟩,rfl⟩
  obtain ⟨b,hb⟩ := h hk
  have he : (⟨b.val,hB b.property⟩ : F.blockKernel) = k :=
    F.displacementVector_injective (congrArg Multiplicative.ofAdd hb)
  have heab : b.val = a := congrArg (fun x : F.blockKernel => x.val) he
  rw [← heab]
  exact b.property

theorem normalSpace_relativeDenominator_eq_augmentation (B : Subgroup U) [B.Normal] (hB : B ≤ F.blockKernel) :
    F.normalSpace (relativeBurnsideDenominator B) ((relativeBurnsideDenominator_le B).trans hB) =
      binaryAugmentation F.blockPerm.range (F.normalSpace B hB) := by
  let M := F.normalSpace B hB
  let A := binaryAugmentation F.blockPerm.range M
  let D := relativeBurnsideDenominator B
  let hDker : D ≤ F.blockKernel := (relativeBurnsideDenominator_le B).trans hB
  have hA := binaryAugmentation_stable (F.normalSpace_stable B hB)
  let T : Subgroup F.blockKernel := A.toAddSubgroup.toSubgroup.comap F.displacementVector
  let C : Subgroup U := T.map F.blockKernel.subtype
  have : C.Normal := by
    refine ⟨?_⟩
    intro x hx u
    obtain ⟨k,hk,rfl⟩ := hx
    refine ⟨MulAut.conjNormal u k,?_,rfl⟩
    change F.displacement (MulAut.conjNormal u k) ∈ A
    rw [F.bits_conj_eq_shift]
    exact hA _ _ hk
  have hDC : D ≤ C := by
    apply Subgroup.normalClosure_le_normal
    rintro _ (⟨⟨u,n⟩,rfl⟩ | ⟨n,rfl⟩)
    · let k : F.blockKernel := ⟨n.val,hB n.property⟩
      refine ⟨MulAut.conjNormal u k*k⁻¹,?_,rfl⟩
      change F.displacement (↑(MulAut.conjNormal u k * k⁻¹) : U) ∈ A
      rw [F.bits_commutator_eq_top_difference]
      exact Submodule.subset_span ⟨⟨F.blockPerm.rangeRestrict u,⟨F.displacement k,⟨n,rfl⟩⟩⟩,rfl⟩
    · let k : F.blockKernel := ⟨n.val,hB n.property⟩
      have h : n.val^2 = 1 := congrArg Subtype.val (F.bits_square_eq_one k)
      change n.val^2 ∈ C
      rw [h]
      exact C.one_mem
  change F.normalSpace D hDker = A
  apply le_antisymm
  · rintro v ⟨k,rfl⟩
    obtain ⟨t,ht,he⟩ := hDC k.property
    have he' : t = (⟨k.val,hDker k.property⟩ : F.blockKernel) := Subtype.ext he
    change F.displacement t ∈ A at ht
    change F.displacement (⟨k.val,hDker k.property⟩ : F.blockKernel) ∈ A
    rw [← he']
    exact ht
  · apply Submodule.span_le.mpr
    rintro _ ⟨⟨t,b⟩,rfl⟩
    obtain ⟨u,rfl⟩ := F.blockPerm.rangeRestrict_surjective t
    have hb := b.property
    change ∃ n : B, F.displacement n.val = b.val at hb
    obtain ⟨n,hn⟩ := hb
    let k : F.blockKernel := ⟨n.val,hB n.property⟩
    let a : D := ⟨⁅u,n.val⁆,Subgroup.subset_normalClosure (Or.inl ⟨⟨u,n⟩,rfl⟩)⟩
    refine ⟨a,?_⟩
    have he : (⟨a.val,hDker a.property⟩ : F.blockKernel) = MulAut.conjNormal u k*k⁻¹ := by
      apply Subtype.ext
      rfl
    change F.displacement (⟨a.val,hDker a.property⟩ : F.blockKernel) =
      shift (F.blockPerm.rangeRestrict u) b.val + b.val
    rw [he,F.bits_commutator_eq_top_difference]
    change F.displacement k = b.val at hn
    rw [hn]

end CyclicBlockCoordinates

end Erdos1162
end M197

section M212
open Equiv MulAction

namespace Erdos1162

namespace CyclicBlockCoordinates

variable {X : Type} [Finite X] {U : Subgroup (Perm X)}
  (F : CyclicBlockCoordinates U 2 (Fin 8)) [IsPretransitive F.blockPerm.range (Fin 8)]

theorem normalGen_le_six_of_nontrivial_square (hU : IsPGroup 2 U)
    (hsq : ¬ ∀ g : U, (F.blockPerm g)^2 = 1) (N : Subgroup U) [N.Normal] : normalGenerationNumber N ≤ 6 := by
  let f := F.blockPerm.rangeRestrict
  have hf := F.blockPerm.rangeRestrict_surjective
  let : (N.map f).Normal := Subgroup.Normal.map inferInstance _ hf
  have hGt (x y : Fin 8) : ∃ g ∈ F.blockPerm.range, g x = y := by
    obtain ⟨g,hg⟩ := exists_smul_eq F.blockPerm.range x y
    exact ⟨g.val,g.property,hg⟩
  have htop := normalGenerationNumber_le_four_of_degree_eight (hU.of_surjective f hf) hGt (N.map f)
  have h := F.normalGen_le_quarter_add_top_of_nontrivial_square hU hsq N
  change normalGenerationNumber N ≤ Nat.card (Fin 8)/4 + normalGenerationNumber (N.map f) at h
  norm_num only [Nat.card_fin] at h
  omega

theorem proper_normalGen_le_four_of_nonexceptional_top
    (hU : IsPGroup 2 U) (hsq : ¬ ∀ g : U, (F.blockPerm g)^2 = 1)
    (htop : ¬ ∃ p : Perm (Fin 8), F.blockPerm.range.map (MulAut.conj p).toMonoidHom =
      ExtraspecialBlock.finBlock) (hrank : Group.rank U ≤ 5)
    (N : Subgroup U) [N.Normal] (hN : N ≠ ⊤) : normalGenerationNumber N ≤ 4 := by
  let f := F.blockPerm.rangeRestrict
  have hf := F.blockPerm.rangeRestrict_surjective
  let : (N.map f).Normal := Subgroup.Normal.map inferInstance _ hf
  by_cases hfull : N.map f = ⊤
  · let : Group.IsNilpotent U := hU.isNilpotent
    have h := F.normalGenerationNumber_add_one_le_top_of_map_eq_top hU N hfull hN
    rw [normalGenerationNumber_top_eq_rank] at h
    omega
  · have hGt (x y : Fin 8) : ∃ g ∈ F.blockPerm.range, g x = y := by
      obtain ⟨g,hg⟩ := exists_smul_eq F.blockPerm.range x y
      exact ⟨g.val,g.property,hg⟩
    have himage := (normalGenerationNumber_le_two_or_map_conj_eq_finBlock
      (hU.of_surjective f hf) hGt (N.map f) hfull).resolve_right htop
    have h := F.normalGen_le_quarter_add_top_of_nontrivial_square hU hsq N
    change normalGenerationNumber N ≤ Nat.card (Fin 8)/4 + normalGenerationNumber (N.map f) at h
    norm_num only [Nat.card_fin] at h
    omega

theorem top_conj_finBlock_of_excess_two_of_nontrivial_square (hU : IsPGroup 2 U)
    (hsq : ¬ ∀ g : U, (F.blockPerm g)^2 = 1) (hexcess : HasExcess U 16 2) :
    ∃ p : Perm (Fin 8), F.blockPerm.range.map (MulAut.conj p).toMonoidHom = ExtraspecialBlock.finBlock := by
  obtain ⟨N,hN,hrank⟩ := hexcess.1
  let : N.Normal := hN
  let f := F.blockPerm.rangeRestrict
  have hf := F.blockPerm.rangeRestrict_surjective
  let : (N.map f).Normal := Subgroup.Normal.map inferInstance _ hf
  have h := F.normalGen_le_quarter_add_top_of_nontrivial_square hU hsq N
  change normalGenerationNumber N ≤ Nat.card (Fin 8)/4 + normalGenerationNumber (N.map f) at h
  norm_num only [Nat.card_fin] at h
  have hn : normalGenerationNumber N = 6 := by
    norm_num at hrank
    exact_mod_cast hrank
  exact ((degreeEight_normalGen_le_three_or_conj_finBlock F.blockPerm.range
    (hU.of_surjective f hf) (N.map f)).resolve_left (by omega)).2

end CyclicBlockCoordinates

end Erdos1162
end M212

section M253
open Equiv MulAction

namespace Erdos1162

namespace ExtraspecialBlock

theorem card_abelianization_finBlock : Nat.card (Group.Abelianization finBlock) = 16 := by
  change (commutator finBlock).index = 16
  rw [commutator_finBlock_eq_center,← defectClosure_top_eq_center,← Subgroup.relIndex_top_right]
  exact defectClosure_top_relIndex_eq_sixteen

end ExtraspecialBlock

namespace CyclicBlockCoordinates

variable {X : Type} [Finite X] {U : Subgroup (Perm X)}
  (F : CyclicBlockCoordinates U 2 (Fin 8)) [IsPretransitive F.blockPerm.range (Fin 8)]

theorem proper_rank_five_extraspecial_saturates_abelianization_of_kernel_le
    (hU : IsPGroup 2 U) (e : F.blockPerm.range ≃* ExtraspecialBlock.finBlock)
    (hrank : Group.rank U ≤ 5) (N : Subgroup U) [N.Normal] (hN : N ≠ ⊤)
    (hfive : 5 ≤ normalGenerationNumber N) (hkernel : F.blockKernel ≤ N) :
    Nat.card (Group.Abelianization U) = 64 ∧
      Nat.card (Group.Abelianization U) =
        2^normalGenerationNumber F.blockKernel * Nat.card (Group.Abelianization F.blockPerm.range) := by
  let f := F.blockPerm.rangeRestrict
  have hf := F.blockPerm.rangeRestrict_surjective
  have hi := F.proper_rank_five_index_two_of_extraspecial_top_of_kernel_le
    hU e hrank N hN hfive hkernel
  have hprofile := F.proper_rank_five_extraspecial_top_profile hU e hrank N hN hfive
  have hker : normalGenerationNumber F.blockKernel = 2 := by
    simpa only [inf_eq_right.mpr hkernel] using hprofile.2.1
  have htopCard : Nat.card (Group.Abelianization F.blockPerm.range) = 16 :=
    (Nat.card_congr e.abelianizationCongr.toEquiv).trans ExtraspecialBlock.card_abelianization_finBlock
  have hlo := two_pow_normalGen_succ_le_card_abelianization_of_index_two hU N hi
  rw [hprofile.1] at hlo
  have hexp (k : f.ker) : k^2 = 1 := by
    have hker : f.ker = F.blockKernel := MonoidHom.ker_rangeRestrict F.blockPerm
    have hk : k.val ∈ F.blockKernel := by rw [← hker]; exact k.property
    let x : F.blockKernel := ⟨k.val,hk⟩
    have hx : x^2 = 1 := by
      apply F.displacementVector_injective
      rw [map_pow,map_one]
      change (2 : ℕ) • (F.displacementVector x).toAdd = 0
      rw [← Nat.cast_smul_eq_nsmul (ZMod 2),ZMod.natCast_self,zero_smul]
    apply Subtype.ext
    exact congrArg (fun y : F.blockKernel => y.val) hx
  have hup := card_abelianization_le_of_binary_elementary_kernel f hf hexp
  rw [show f.ker = F.blockKernel from MonoidHom.ker_rangeRestrict _,hker,htopCard] at hup
  have hc : Nat.card (Group.Abelianization U) = 64 := by omega
  exact ⟨hc,by rw [hc,hker,htopCard]; norm_num⟩

theorem six_le_rank_of_extraspecial_top_of_kernel_le_of_abelianization_pow_two
    (hU : IsPGroup 2 U) (e : F.blockPerm.range ≃* ExtraspecialBlock.finBlock)
    (N : Subgroup U) [N.Normal] (hN : N ≠ ⊤) (hfive : 5 ≤ normalGenerationNumber N)
    (hkernel : F.blockKernel ≤ N) (hexp : ∀ a : Group.Abelianization U, a^2 = 1) :
    6 ≤ Group.rank U := by
  by_contra h
  have hr : Group.rank U ≤ 5 := by omega
  have hc := (F.proper_rank_five_extraspecial_saturates_abelianization_of_kernel_le
    hU e hr N hN hfive hkernel).1
  let : Finite (Group.Abelianization U) := inferInstanceAs (Finite (U ⧸ commutator U))
  have hab := Group.rank_le_of_surjective (Group.Abelianization.of : U →* Group.Abelianization U)
    (QuotientGroup.mk'_surjective (commutator U))
  have hpow := Nat.le_of_dvd (by positivity : 0 < 2^Group.rank (Group.Abelianization U))
    (card_dvd_exponent_pow_rank' (Group.Abelianization U) hexp)
  rw [hc] at hpow
  have hh : 2^Group.rank (Group.Abelianization U) ≤ 2^5 :=
    Nat.pow_le_pow_right (by decide : 0 < 2) (hab.trans hr)
  omega

end CyclicBlockCoordinates

end Erdos1162
end M253

section M257
namespace Erdos1162

open Equiv

open scoped Classical in

noncomputable def priority (n : ℕ) (G : Subgroup (Perm (Fin n)))
    (N : {N : Subgroup G // N.Normal}) : ℕ :=
  letI := N.2
  if ¬IsMulCommutative (G ⧸ N.1) ∧ HasExcess G n 2 then (if n = 8 then 3 else 2)
  else if ¬IsMulCommutative (G ⧸ N.1) ∧ HasExcess G n 1 ∧
      ∃ V : Subgroup (G ⧸ N.1), V.Normal ∧ (n / 4 : ℝ) < normalGenerationNumber V then 1
  else 0

variable {n : ℕ} {G : Subgroup (Perm (Fin n))}

open scoped Classical in
private theorem priority_mk (N : Subgroup G) [hN : N.Normal] :
    priority n G ⟨N, hN⟩ =
      if ¬IsMulCommutative (G ⧸ N) ∧ HasExcess G n 2 then (if n = 8 then 3 else 2)
      else if ¬IsMulCommutative (G ⧸ N) ∧ HasExcess G n 1 ∧
          ∃ V : Subgroup (G ⧸ N), V.Normal ∧ (n / 4 : ℝ) < normalGenerationNumber V then 1
      else 0 :=
  rfl

theorem priority_le_three (N : Subgroup G) [hN : N.Normal] : priority n G ⟨N, hN⟩ ≤ 3 := by
  rw [priority_mk]
  split_ifs <;> omega

theorem priority_eq_three_iff (N : Subgroup G) [hN : N.Normal] :
    priority n G ⟨N, hN⟩ = 3 ↔ ¬IsMulCommutative (G ⧸ N) ∧ n = 8 ∧ HasExcess G n 2 := by
  rw [priority_mk]
  split_ifs with hA h8 hB
  · exact ⟨fun _ => ⟨hA.1, h8, hA.2⟩, fun _ => rfl⟩
  · exact ⟨fun h => absurd h (by decide), fun h => absurd h.2.1 h8⟩
  · exact ⟨fun h => absurd h (by decide), fun h => (hA ⟨h.1, h.2.2⟩).elim⟩
  · exact ⟨fun h => absurd h (by decide), fun h => (hA ⟨h.1, h.2.2⟩).elim⟩

theorem priority_eq_two_iff (N : Subgroup G) [hN : N.Normal] :
    priority n G ⟨N, hN⟩ = 2 ↔ ¬IsMulCommutative (G ⧸ N) ∧ n ≠ 8 ∧ HasExcess G n 2 := by
  rw [priority_mk]
  split_ifs with hA h8 hB
  · exact ⟨fun h => absurd h (by decide), fun h => absurd h8 h.2.1⟩
  · exact ⟨fun _ => ⟨hA.1, h8, hA.2⟩, fun _ => rfl⟩
  · exact ⟨fun h => absurd h (by decide), fun h => (hA ⟨h.1, h.2.2⟩).elim⟩
  · exact ⟨fun h => absurd h (by decide), fun h => (hA ⟨h.1, h.2.2⟩).elim⟩

theorem priority_eq_one_iff (N : Subgroup G) [hN : N.Normal] :
    priority n G ⟨N, hN⟩ = 1 ↔ ¬IsMulCommutative (G ⧸ N) ∧ HasExcess G n 1 ∧
      ∃ V : Subgroup (G ⧸ N), V.Normal ∧ (n / 4 : ℝ) < normalGenerationNumber V := by
  rw [priority_mk]
  split_ifs with hA h8 hB
  · exact ⟨fun h => absurd h (by decide), fun h => absurd (h.2.1.unique hA.2) (by decide)⟩
  · exact ⟨fun h => absurd h (by decide), fun h => absurd (h.2.1.unique hA.2) (by decide)⟩
  · exact ⟨fun _ => hB, fun _ => rfl⟩
  · exact ⟨fun h => absurd h (by decide), fun h => absurd h hB⟩

theorem not_hasExcess_two_of_priority_eq_one (N : Subgroup G) [hN : N.Normal]
    (h1 : priority n G ⟨N, hN⟩ = 1) : ¬HasExcess G n 2 := fun h2 =>
  absurd (((priority_eq_one_iff N).mp h1).2.1.unique h2) (by decide)

theorem priority_eq_zero_iff (N : Subgroup G) [hN : N.Normal] :
    priority n G ⟨N, hN⟩ = 0 ↔
      ¬(¬IsMulCommutative (G ⧸ N) ∧ n = 8 ∧ HasExcess G n 2) ∧
        ¬(¬IsMulCommutative (G ⧸ N) ∧ n ≠ 8 ∧ HasExcess G n 2) ∧
        ¬(¬IsMulCommutative (G ⧸ N) ∧ HasExcess G n 1 ∧
          ∃ V : Subgroup (G ⧸ N), V.Normal ∧ (n / 4 : ℝ) < normalGenerationNumber V) := by
  rw [← priority_eq_three_iff, ← priority_eq_two_iff, ← priority_eq_one_iff]
  have := priority_le_three N
  omega

theorem priority_eq_zero_of_isMulCommutative (N : Subgroup G) [hN : N.Normal]
    [hQ : IsMulCommutative (G ⧸ N)] : priority n G ⟨N, hN⟩ = 0 :=
  (priority_eq_zero_iff N).mpr ⟨fun h => h.1 hQ, fun h => h.1 hQ, fun h => h.1 hQ⟩

theorem not_hasExcess_two_of_priority_eq_zero (N : Subgroup G) [hN : N.Normal]
    (hQ : ¬IsMulCommutative (G ⧸ N)) (h0 : priority n G ⟨N, hN⟩ = 0) : ¬HasExcess G n 2 := by
  intro h2
  obtain ⟨h3, h2', -⟩ := (priority_eq_zero_iff N).mp h0
  by_cases h8 : n = 8
  · exact h3 ⟨hQ, h8, h2⟩
  · exact h2' ⟨hQ, h8, h2⟩

theorem normalGenerationNumber_le_of_priority_eq_zero (N : Subgroup G) [hN : N.Normal]
    (hQ : ¬IsMulCommutative (G ⧸ N)) (h0 : priority n G ⟨N, hN⟩ = 0) (h1 : HasExcess G n 1) :
    ∀ V : Subgroup (G ⧸ N), V.Normal → (normalGenerationNumber V : ℝ) ≤ n / 4 := by
  intro V hV
  by_contra hlt
  exact ((priority_eq_zero_iff N).mp h0).2.2 ⟨hQ, h1, V, hV, not_le.mp hlt⟩

theorem eq_bot_of_priority_eq_three (hG : IsPGroup 2 G) (hGt : ∀ x y : Fin n, ∃ g ∈ G, g x = y)
    (N : Subgroup G) [hN : N.Normal] (h3 : priority n G ⟨N, hN⟩ = 3) : N = ⊥ := by
  obtain ⟨hQ, rfl, hex⟩ := (priority_eq_three_iff N).mp h3
  exact (eq_bot_and_card_center_eq_two_of_hasExcess_two hG hGt hex N hQ).1

theorem commutatorLog_add_three_mul_centralizerLog_le_of_priority_eq_three (hG : IsPGroup 2 G)
    (hGt : ∀ x y : Fin n, ∃ g ∈ G, g x = y) (N : Subgroup G) [hN : N.Normal]
    (h3 : priority n G ⟨N, hN⟩ = 3) :
    commutatorLog (⊤ : Subgroup (G ⧸ N)) + 3 * centralizerLog (⊤ : Subgroup (G ⧸ N)) ≤ n / 2 ∧
      centralizerLog (⊤ : Subgroup (G ⧸ N)) ≤ n / 4 := by
  obtain ⟨hQ, rfl, hex⟩ := (priority_eq_three_iff N).mp h3
  obtain ⟨hsum, hz⟩ := commutatorLog_add_three_mul_centralizerLog_of_hasExcess_two hG hGt hex N hQ
  rw [Nat.cast_ofNat]
  exact ⟨hsum.le, hz⟩

end Erdos1162
end M257

section M281
open Equiv MulAction

namespace Erdos1162

namespace CyclicBlockCoordinates

variable {X I : Type*} {U : Subgroup (Perm X)} (C : CyclicBlockCoordinates U 2 I)

private noncomputable def numbered {n m : ℕ} (e : X ≃ Fin n) (b : I ≃ Fin m) :
    CyclicBlockCoordinates (numberedGroup U e) 2 (Fin m) where
  coordinateEquiv := (b.symm.prodCongr (Equiv.refl _)).trans (C.coordinateEquiv.trans e)
  exists_apply_coordinateEquiv g hg := by
    obtain ⟨u, hu⟩ := (numberedGroupEquiv U e).surjective ⟨g, hg⟩
    refine ⟨fun j => b (C.blockPerm u (b.symm j)), fun j => C.displacement u (b.symm j),
      fun j a => ?_⟩
    change g (e (C.coordinateEquiv (b.symm j, a))) =
      e (C.coordinateEquiv (b.symm (b (C.blockPerm u (b.symm j))), a + C.displacement u (b.symm j)))
    have hgu := congrArg (fun v : numberedGroup U e => (v : Perm (Fin n))) hu
    change (numberedGroupEquiv U e u : Perm (Fin n)) = g at hgu
    rw [← hgu, coe_numberedGroupEquiv_apply, numberedPermHom_apply, b.symm_apply_apply]
    exact congrArg e (C.apply_coordinateEquiv u (b.symm j) a)

private theorem numbered_blockPerm {n m : ℕ} (e : X ≃ Fin n) (b : I ≃ Fin m) (u : U) :
    (C.numbered e b).blockPerm (numberedGroupEquiv U e u) = b.permCongr (C.blockPerm u) := by
  apply Equiv.ext
  intro j
  refine (((C.numbered e b).apply_coordinateEquiv_eq_iff
    (u := numberedGroupEquiv U e u) (i := j) (j := b (C.blockPerm u (b.symm j))) (a := 0)
    (b := C.displacement u (b.symm j))).mp ?_).1
  change (numberedGroupEquiv U e u : Perm (Fin n)) (e (C.coordinateEquiv (b.symm j, 0))) =
    e (C.coordinateEquiv (b.symm (b (C.blockPerm u (b.symm j))), C.displacement u (b.symm j)))
  rw [coe_numberedGroupEquiv_apply, numberedPermHom_apply, b.symm_apply_apply]
  change e ((u : Perm X) (C.coordinateEquiv (b.symm j, 0))) = _
  rw [C.apply_coordinateEquiv, zero_add]

private theorem isPretransitive_numbered {n m : ℕ} (e : X ≃ Fin n) (b : I ≃ Fin m)
    (hI : IsPretransitive C.blockPerm.range I) :
    IsPretransitive (C.numbered e b).blockPerm.range (Fin m) := by
  apply (C.numbered e b).isPretransitive_range_blockPerm_iff.mpr
  intro i j
  obtain ⟨u, hu⟩ := C.isPretransitive_range_blockPerm_iff.mp hI (b.symm i) (b.symm j)
  refine ⟨numberedGroupEquiv U e u, ?_⟩
  rw [C.numbered_blockPerm, Equiv.permCongr_apply, hu, b.apply_symm_apply]

private theorem numbered_blockPerm_sq_eq_one_iff {n m : ℕ}
    (e : X ≃ Fin n) (b : I ≃ Fin m) (u : U) :
    (C.numbered e b).blockPerm (numberedGroupEquiv U e u) ^ 2 = 1 ↔ C.blockPerm u ^ 2 = 1 := by
  rw [C.numbered_blockPerm]
  change b.permCongrHom (C.blockPerm u) ^ 2 = 1 ↔ _
  rw [← map_pow, ← map_one b.permCongrHom]
  exact b.permCongrHom.injective.eq_iff

variable [Finite X]

theorem normalGenerationNumber_le_card_div_four_add_map (hU : IsPGroup 2 U)
    (hI : IsPretransitive C.blockPerm.range I) (hsq : ∃ u : U, C.blockPerm u ^ 2 ≠ 1)
    (N : Subgroup U) [N.Normal] :
    normalGenerationNumber N ≤ Nat.card I / 4 +
      normalGenerationNumber (N.map C.blockPerm.rangeRestrict) := by
  have hker : normalGenerationNumber (N ⊓ C.blockPerm.rangeRestrict.ker) ≤ Nat.card I / 4 := by
    rw [MonoidHom.ker_rangeRestrict]
    let : Finite I := C.finite_index
    let e := Finite.equivFin X
    let b := Finite.equivFin I
    let φ := numberedGroupEquiv U e
    let D := C.numbered e b
    let L := N ⊓ C.blockKernel
    let M := L.map φ.toMonoidHom
    let : M.Normal := Subgroup.Normal.map (inferInstance : L.Normal) _ φ.surjective
    have hM : M ≤ D.blockKernel := by
      rintro _ ⟨u, hu, rfl⟩
      have huK : C.blockPerm u = 1 := (Subgroup.mem_inf.mp hu).2
      change D.blockPerm (φ u) = 1
      rw [C.numbered_blockPerm, huK]
      exact map_one b.permCongrHom
    obtain ⟨u, hu⟩ := hsq
    have hsq' : ¬∀ v, D.blockPerm v ^ 2 = 1 :=
      fun h => hu ((C.numbered_blockPerm_sq_eq_one_iff e b u).mp (h (φ u)))
    have h := D.normalGenerationNumber_le_card_div_four (hU.of_equiv φ)
      (C.isPretransitive_numbered e b hI) hsq' hM
    calc
      normalGenerationNumber L = normalGenerationNumber M := (normalGenerationNumber_map_equiv φ L).symm
      _ ≤ Nat.card I / 4 := by simpa only [Nat.card_fin] using h
  exact normalGenerationNumber_le_add_of_le _ C.blockPerm.rangeRestrict_surjective N hker le_rfl

theorem normalGenerationNumber_le_choose_half_add (hU : IsPGroup 2 U)
    (hI : IsPretransitive C.blockPerm.range I) (hsq : ∀ u : U, C.blockPerm u ^ 2 = 1)
    (k : ℕ) (hcard : Nat.card I = 2 ^ k) (N : Subgroup U) [N.Normal] :
    normalGenerationNumber N ≤ k.choose (k / 2) + k := by
  let : Finite I := C.finite_index
  let e := Finite.equivFin X
  let b := Finite.equivFin I
  let φ := numberedGroupEquiv U e
  let D := C.numbered e b
  let M := N.map φ.toMonoidHom
  let : M.Normal := Subgroup.Normal.map inferInstance _ φ.surjective
  let : IsPretransitive D.blockPerm.range (Fin (Nat.card I)) := C.isPretransitive_numbered e b hI
  have hsq' (v : numberedGroup U e) : D.blockPerm v ^ 2 = 1 := by
    obtain ⟨u, rfl⟩ := φ.surjective v
    exact (C.numbered_blockPerm_sq_eq_one_iff e b u).mpr (hsq u)
  have hcard' : Nat.card (Fin (Nat.card I)) = 2 ^ k := (Nat.card_fin _).trans hcard
  obtain ⟨i⟩ : Nonempty (Fin (Nat.card I)) := Finite.card_pos_iff.mp (hcard' ▸ Nat.two_pow_pos k)
  have hker : normalGenerationNumber (M ⊓ D.blockPerm.rangeRestrict.ker) ≤ k.choose (k / 2) := by
    rw [MonoidHom.ker_rangeRestrict]
    exact D.normalGen_le_choose_half_of_le_ker (hU.of_equiv φ) k hcard' _ inf_le_right
  rw [← normalGenerationNumber_map_equiv φ N]
  exact normalGenerationNumber_le_add_of_le _ D.blockPerm.rangeRestrict_surjective M hker
    (D.normalGen_image_le_log_of_elementary_top i hsq' M k hcard')

end CyclicBlockCoordinates

private theorem normalGenerationNumber_le_of_numbered {X : Type*} [Finite X]
    {U : Subgroup (Perm X)} (hU : IsPGroup 2 U) (htrans : IsPretransitive U X)
    {n b : ℕ} (hcard : Nat.card X = n) (N : Subgroup U) [N.Normal]
    (hbound : ∀ (V : Subgroup (Perm (Fin n))), IsPGroup 2 V → IsPretransitive V (Fin n) →
      ∀ (M : Subgroup V) [M.Normal], normalGenerationNumber M ≤ b) :
    normalGenerationNumber N ≤ b := by
  let e : X ≃ Fin n := (Finite.equivFin X).trans (finCongr hcard)
  let V := numberedGroup U e
  let φ : U ≃* V := numberedGroupEquiv U e
  let M := N.comap φ.symm.toMonoidHom
  let : M.Normal := Subgroup.Normal.comap inferInstance _
  have hM := hbound V (hU.of_equiv φ) (isPretransitive_numberedGroup_iff.mpr htrans) M
  obtain ⟨S, _, hS, hcardS⟩ := exists_finset_card_eq_normalGenerationNumber M
  let T := S.map φ.symm.toEquiv.toEmbedding
  have hT : Subgroup.normalClosure (T : Set U) = N := by
    simp only [T, Finset.coe_map]
    change Subgroup.normalClosure (φ.toEquiv.symm '' (S : Set V)) = N
    rw [φ.toEquiv.image_symm_eq_preimage]
    change Subgroup.normalClosure (φ ⁻¹' (S : Set V)) = N
    rw [Subgroup.comap_normalClosure (S : Set V) φ, hS]
    ext u
    change φ.symm (φ u) ∈ N ↔ u ∈ N
    rw [φ.symm_apply_apply]
  calc
    normalGenerationNumber N ≤ T.card := normalGenerationNumber_le_card hT
    _ = normalGenerationNumber M := by simpa only [T, Finset.card_map] using hcardS
    _ ≤ b := hM

private theorem div_four_eq_two_pow_pred {n k : ℕ} (hk : 0 < k) (hcard : n = 2 * 2 ^ k) :
    n / 4 = 2 ^ (k - 1) := by
  calc
    n / 4 = 2 ^ (k + 1) / 2 ^ 2 := by rw [hcard, Nat.pow_add_one']
    _ = 2 ^ (k - 1) := Nat.pow_div (Nat.succ_le_succ hk) Nat.zero_lt_two

private theorem normalGenerationNumber_le_div_four_add_two_fin (n : ℕ) :
    ∀ (U : Subgroup (Perm (Fin n))), IsPGroup 2 U → IsPretransitive U (Fin n) →
      ∀ (N : Subgroup U) [N.Normal], normalGenerationNumber N ≤ n / 4 + 2 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro U hU htrans N hN
    let : IsPretransitive U (Fin n) := htrans
    have hn : n ≤ 2 ∨ n = 4 ∨ n = 8 ∨ 16 ≤ n := by
      by_cases hn : n = 0
      · omega
      let : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero hn⟩⟩
      obtain ⟨k, hk⟩ := binary_transitive_card_eq_two_pow hU (X := Fin n)
      rw [Nat.card_fin] at hk
      by_cases h : 4 ≤ k
      · have hn' : 16 ≤ n := hk ▸ Nat.pow_le_pow_right (by decide +kernel : 0 < (2 : ℕ)) h
        exact Or.inr (Or.inr (Or.inr hn'))
      interval_cases k <;> norm_num at hk <;> omega
    have hd := U.card_subgroup_dvd_card
    rw [Nat.card_perm, Nat.card_fin] at hd
    rcases hn with hn | rfl | rfl | hn
    · have hfac : n.factorial ≤ 2 := by interval_cases n <;> decide +kernel
      have hc := N.card_le_card_group.trans ((Nat.le_of_dvd (Nat.factorial_pos n) hd).trans hfac)
      have hlog : Nat.log 2 (Nat.card N) ≤ 1 :=
        (Nat.log_mono_right hc).trans (by decide +kernel)
      exact ((normalGen_le_subgroup_rank N).trans ((rank_le_natLog_card N).trans hlog)).trans
        (by omega)
    · obtain ⟨k, hk⟩ := hU.exists_card_eq

      have hk' : k ≤ 3 := by
        by_contra! h
        have hd' : 2 ^ 4 ∣ 2 ^ k := pow_dvd_pow 2 h
        rw [← hk] at hd'
        exact (by decide +kernel : ¬ 2 ^ 4 ∣ (4 : ℕ).factorial) (hd'.trans hd)
      have hc := N.card_le_card_group
      rw [hk] at hc
      have hlog : Nat.log 2 (Nat.card N) ≤ k :=
        (Nat.log_mono_right hc).trans_eq (Nat.log_pow (by decide +kernel) _)
      exact (normalGen_le_subgroup_rank N).trans ((rank_le_natLog_card N).trans (hlog.trans hk'))
    · exact normalGenerationNumber_le_four_of_degree_eight hU
        (fun x y => by
          obtain ⟨g, hg⟩ := exists_smul_eq U x y
          exact ⟨g.val, g.property, hg⟩) N
    · let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      obtain ⟨C, hC, hB⟩ := exists_cyclicBlockCoordinates_of_isPGroup
        (by rw [Nat.card_fin]; omega) htrans hU (Fin (n / 2)) (by simp)
      let : IsPretransitive C.blockPerm.range (Fin (n / 2)) := hC
      by_cases hsq : ∀ u : U, C.blockPerm u ^ 2 = 1
      · let : Nonempty (Fin (n / 2)) := ⟨⟨0, by omega⟩⟩
        obtain ⟨k, hk⟩ := binary_transitive_card_eq_two_pow hB (X := Fin (n / 2))
        have hk' : 3 ≤ k := (Nat.pow_le_pow_iff_right (by decide +kernel : 1 < (2 : ℕ))).mp
          (by rw [← hk, Nat.card_fin]; omega)
        have hcard : n = 2 * 2 ^ k := by simpa only [Nat.card_fin, hk] using C.card_eq
        rw [div_four_eq_two_pow_pred (by omega) hcard]
        exact (C.normalGenerationNumber_le_choose_half_add hU hC hsq k hk N).trans
          (choose_middle_add_le_two_pow_pred_add_two hk')
      · let M := N.map C.blockPerm.rangeRestrict
        let : M.Normal := Subgroup.Normal.map inferInstance _ C.blockPerm.rangeRestrict_surjective
        have himage := ih (n / 2) (by omega) C.blockPerm.range hB hC M
        have hbound := C.normalGenerationNumber_le_card_div_four_add_map hU hC
          (not_forall.mp hsq) N
        rw [Nat.card_fin] at hbound
        change normalGenerationNumber N ≤ n / 2 / 4 + normalGenerationNumber M at hbound
        omega

theorem normalGenerationNumber_le_card_div_four_add_two {X : Type*} [Finite X]
    {U : Subgroup (Perm X)} (hU : IsPGroup 2 U) (htrans : IsPretransitive U X)
    (N : Subgroup U) [N.Normal] :
    normalGenerationNumber N ≤ Nat.card X / 4 + 2 :=
  normalGenerationNumber_le_of_numbered hU htrans rfl N
    (normalGenerationNumber_le_div_four_add_two_fin (Nat.card X))

theorem normalGenerationNumber_le_card_div_four_of_degree_sixtyFour {X : Type*} [Finite X]
    (h64 : ∀ (V : Subgroup (Perm (Fin 64))), IsPGroup 2 V → IsPretransitive V (Fin 64) →
      ∀ (M : Subgroup V) [M.Normal], normalGenerationNumber M ≤ 16)
    {U : Subgroup (Perm X)} (hU : IsPGroup 2 U) (htrans : IsPretransitive U X)
    (hX : 64 ≤ Nat.card X) (N : Subgroup U) [N.Normal] :
    normalGenerationNumber N ≤ Nat.card X / 4 := by
  apply normalGenerationNumber_le_of_numbered hU htrans rfl N
  generalize Nat.card X = n at hX ⊢
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro V hV htrans M hM
    by_cases hn : n = 64
    · subst n
      exact h64 V hV htrans M
    let : IsPretransitive V (Fin n) := htrans
    let : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
    obtain ⟨j, hj⟩ := binary_transitive_card_eq_two_pow hV (X := Fin n)
    rw [Nat.card_fin] at hj
    have hj' : 7 ≤ j := (Nat.pow_lt_pow_iff_right (by decide +kernel : 1 < (2 : ℕ))).mp
      (by rw [← hj]; omega)
    have hn' : 128 ≤ n := hj ▸ Nat.pow_le_pow_right (by decide +kernel : 0 < (2 : ℕ)) hj'
    let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    obtain ⟨C, hC, hB⟩ := exists_cyclicBlockCoordinates_of_isPGroup
      (by rw [Nat.card_fin]; omega) htrans hV (Fin (n / 2)) (by simp)
    let : IsPretransitive C.blockPerm.range (Fin (n / 2)) := hC
    by_cases hsq : ∀ u : V, C.blockPerm u ^ 2 = 1
    · let : Nonempty (Fin (n / 2)) := ⟨⟨0, by omega⟩⟩
      obtain ⟨k, hk⟩ := binary_transitive_card_eq_two_pow hB (X := Fin (n / 2))
      have hk' : 5 ≤ k := (Nat.pow_le_pow_iff_right (by decide +kernel : 1 < (2 : ℕ))).mp
        (by rw [← hk, Nat.card_fin]; omega)
      have hcard : n = 2 * 2 ^ k := by simpa only [Nat.card_fin, hk] using C.card_eq
      rw [div_four_eq_two_pow_pred (by omega) hcard]
      exact (C.normalGenerationNumber_le_choose_half_add hV hC hsq k hk M).trans
        (choose_middle_add_le_two_pow_pred hk')
    · let P := M.map C.blockPerm.rangeRestrict
      let : P.Normal := Subgroup.Normal.map inferInstance _ C.blockPerm.rangeRestrict_surjective
      have himage := ih (n / 2) (by omega) (by omega) C.blockPerm.range hB hC P
      have hbound := C.normalGenerationNumber_le_card_div_four_add_map hV hC
        (not_forall.mp hsq) M
      rw [Nat.card_fin] at hbound
      change normalGenerationNumber M ≤ n / 2 / 4 + normalGenerationNumber P at hbound
      omega

end Erdos1162
end M281

section M313
open scoped commutatorElement

namespace Erdos1162

variable {G B H : Type} [Group G] [Group B] [Group H]

theorem quotient_commutes_of_center_preimage_maps_top (beta : G →* B)
    [IsMulCommutative beta.ker] (N : Subgroup G) [N.Normal]
    (hfull : ((Subgroup.center (G ⧸ N)).comap (QuotientGroup.mk' N)).map beta = ⊤) :
    ∀ x y : G ⧸ N, x*y=y*x := by
  let q := QuotientGroup.mk' N
  let P := (Subgroup.center (G ⧸ N)).comap q
  have hP : beta.ker ⊔ P = ⊤ := by
    rw [sup_comm,←Subgroup.comap_map_eq,hfull,Subgroup.comap_top]
  intro x y
  obtain ⟨a,rfl⟩ := QuotientGroup.mk'_surjective N x
  obtain ⟨b,rfl⟩ := QuotientGroup.mk'_surjective N y
  obtain ⟨k,hk,p,hp,rfl⟩ := Subgroup.mem_sup_of_normal_right.mp (hP ▸ Subgroup.mem_top a)
  obtain ⟨l,hl,r,hr,rfl⟩ := Subgroup.mem_sup_of_normal_right.mp (hP ▸ Subgroup.mem_top b)
  have hc : Commute (⟨k,hk⟩ : beta.ker) ⟨l,hl⟩ := by
    change (⟨k,hk⟩ : beta.ker) * ⟨l,hl⟩ = ⟨l,hl⟩ * ⟨k,hk⟩
    exact (inferInstance : IsMulCommutative beta.ker).is_comm.comm _ _
  have hkl : Commute (q k) (q l) := hc.map (q.comp beta.ker.subtype)
  have hpC (b : G ⧸ N) : Commute (q p) b :=
    ((Subgroup.mem_center_iff.mp (show q p ∈ Subgroup.center (G ⧸ N) from hp)) b).symm
  have hrC (b : G ⧸ N) : Commute (q r) b :=
    ((Subgroup.mem_center_iff.mp (show q r ∈ Subgroup.center (G ⧸ N) from hr)) b).symm
  rw [map_mul,map_mul]
  exact ((hkl.mul_right (hrC _).symm).mul_left (hpC _)).eq

theorem map_center_preimage_inf_ker
    (beta : G →* B) (N : Subgroup G) [N.Normal] (f : (G ⧸ N) →* H)
    (hker : f.ker = beta.ker.map (QuotientGroup.mk' N)) :
    (((Subgroup.center (G ⧸ N)).comap (QuotientGroup.mk' N)) ⊓ beta.ker).map
      (QuotientGroup.mk' N) = Subgroup.center (G ⧸ N) ⊓ f.ker := by
  let q := QuotientGroup.mk' N
  apply le_antisymm
  · rintro _ ⟨a,ha,rfl⟩
    exact ⟨ha.1,hker.symm ▸ ⟨a,ha.2,rfl⟩⟩
  · intro x hx
    obtain ⟨a,ha,rfl⟩ := (hker ▸ hx.2 : x ∈ beta.ker.map q)
    exact ⟨a,⟨hx.1,ha⟩,rfl⟩

theorem binary_quotient_center_card_mul_card_kernel_intersection [Finite G] [Finite H]
    (beta : G →* B) (N : Subgroup G) [N.Normal] (f : (G ⧸ N) →* H)
    (hker : f.ker = beta.ker.map (QuotientGroup.mk' N)) :
    Nat.card (Subgroup.center (G ⧸ N)) * Nat.card (N ⊓ beta.ker : Subgroup G) =
      Nat.card ((Subgroup.center (G ⧸ N)).map f) *
        Nat.card (((Subgroup.center (G ⧸ N)).comap (QuotientGroup.mk' N)) ⊓ beta.ker : Subgroup G) := by
  let Z := Subgroup.center (G ⧸ N)
  let q := QuotientGroup.mk' N
  let P := Z.comap q
  let A := P ⊓ beta.ker
  have hmatch : q.ker ⊓ A = N ⊓ beta.ker := by
    have hP : q.ker ≤ P := by
      intro x hx
      change q x ∈ Z
      rw [MonoidHom.mem_ker.mp hx]
      exact Z.one_mem
    rw [show A = P ⊓ beta.ker from rfl,←inf_assoc,inf_eq_left.mpr hP,QuotientGroup.ker_mk']
  have hA := q.ker.relIndex_mul_card (K := A)
  rw [Subgroup.relIndex_ker,map_center_preimage_inf_ker beta N f hker,hmatch] at hA
  have hZ := f.ker.relIndex_mul_card (K := Z)
  rw [Subgroup.relIndex_ker,inf_comm] at hZ
  change Nat.card Z * Nat.card (N ⊓ beta.ker : Subgroup G) = Nat.card (Z.map f) * Nat.card A
  rw [←hZ,Nat.mul_assoc,hA]

theorem relativeBurnsideDenominator_center_inf_ker_le
    (beta : G →* B) (hpow : ∀ k : beta.ker, (k : G)^2 = 1)
    (N : Subgroup G) [N.Normal] :
    relativeBurnsideDenominator ((Subgroup.center (G ⧸ N)).comap (QuotientGroup.mk' N) ⊓ beta.ker)
      ≤ (QuotientGroup.mk' N).ker := by
  let q := QuotientGroup.mk' N
  let Z := Subgroup.center (G ⧸ N)
  apply Subgroup.normalClosure_le_normal
  rintro _ (⟨⟨g,a⟩,rfl⟩ | ⟨a,rfl⟩)
  · have ha : q a.val ∈ Z := a.property.1
    change ⁅g,a.val⁆ ∈ q.ker
    rw [MonoidHom.mem_ker,map_commutatorElement]
    exact commutatorElement_eq_one_iff_mul_comm.mpr ((Subgroup.mem_center_iff.mp ha) (q g))
  · change a.val^2 ∈ q.ker
    have hs : a.val^2 = 1 := hpow ⟨a.val,a.property.2⟩
    rw [MonoidHom.mem_ker,hs,map_one]

theorem binary_quotient_center_card_le_map_mul_pow [Finite G] [Finite H]
    (hG : IsPGroup 2 G) (beta : G →* B) (hpow : ∀ k : beta.ker, (k : G)^2 = 1)
    (N : Subgroup G) [N.Normal] (f : (G ⧸ N) →* H)
    (hker : f.ker = beta.ker.map (QuotientGroup.mk' N)) (d : ℕ)
    (hbound : ∀ (A : Subgroup G) [A.Normal], A ≤ beta.ker → normalGenerationNumber A ≤ d) :
    Nat.card (Subgroup.center (G ⧸ N)) ≤
      Nat.card ((Subgroup.center (G ⧸ N)).map f) * 2^d := by
  let q := QuotientGroup.mk' N
  let Z := Subgroup.center (G ⧸ N)
  let A := Z.comap q ⊓ beta.ker
  let D := relativeBurnsideDenominator A
  have hAmap : A.map q = Z ⊓ f.ker := map_center_preimage_inf_ker beta N f hker
  have hD : D ≤ q.ker := relativeBurnsideDenominator_center_inf_ker_le beta hpow N
  have hA : Nat.card (Z ⊓ f.ker : Subgroup (G ⧸ N)) ≤ 2^d := by
    rw [←hAmap,←Subgroup.relIndex_ker]
    have hDA : D.relIndex A = 2^normalGenerationNumber A := relativeBurnside_relIndex_eq_pow_normalGen hG A
    have h := Subgroup.relIndex_le_of_le_left hD (show D.relIndex A ≠ 0 by rw [hDA]; positivity)
    rw [hDA] at h
    exact h.trans (Nat.pow_le_pow_right (by decide : 0 < 2) (hbound A inf_le_right))
  have hZ := f.ker.relIndex_mul_card (K := Z)
  rw [Subgroup.relIndex_ker,inf_comm] at hZ
  exact hZ.symm.trans_le (Nat.mul_le_mul_left _ hA)

end Erdos1162
end M313

section M315
namespace Erdos1162

variable {G H : Type} [Group G] [Group H]

theorem abelianization_card_eq_of_surjective_ker_le_commutator (f : G →* H)
    (hf : Function.Surjective f) (hker : f.ker ≤ commutator G) :
    Nat.card (Group.Abelianization H) = Nat.card (Group.Abelianization G) := by
  let af := Group.Abelianization.map f
  have ha : Function.Surjective af := by
    intro x
    obtain ⟨y,rfl⟩ := QuotientGroup.mk'_surjective (commutator H) x
    obtain ⟨g,rfl⟩ := hf y
    exact ⟨Group.Abelianization.of g,Group.Abelianization.map_of _ _⟩
  have hak : af.ker = ⊥ := by
    rw [ker_abelianization_map_of_surjective f hf,Subgroup.map_eq_bot_iff]
    rwa [Group.Abelianization.ker_of]
  let a := MulEquiv.ofBijective af ⟨(MonoidHom.ker_eq_bot_iff _).mp hak,ha⟩
  exact (Nat.card_congr a.toEquiv).symm

theorem abelianization_card_eq_of_quotient_le_commutator (N : Subgroup G) [N.Normal]
    (hN : N ≤ commutator G) : Nat.card (Group.Abelianization (G ⧸ N)) = Nat.card (Group.Abelianization G) :=
  abelianization_card_eq_of_surjective_ker_le_commutator (QuotientGroup.mk' N)
    (QuotientGroup.mk'_surjective N) (by rwa [QuotientGroup.ker_mk'])

theorem binary_derived_card_mul_pow_of_abelianization [Finite G] [Finite H]
    (f : G →* H) (hf : Function.Surjective f) (d r : ℕ)
    (hG : Nat.card (Group.Abelianization G) = 2^(d+r)) (hH : Nat.card (Group.Abelianization H) = 2^r) :
    2^d * Nat.card (commutator G) = Nat.card f.ker * Nat.card (commutator H) := by
  have hg := (commutator G).card_mul_index
  change Nat.card (commutator G) * Nat.card (Group.Abelianization G) = Nat.card G at hg
  have hh := (commutator H).card_mul_index
  change Nat.card (commutator H) * Nat.card (Group.Abelianization H) = Nat.card H at hh
  have h := Subgroup.card_ker_mul_card_of_surjective hf
  rw [←hg,←hh,hG,hH,pow_add] at h
  apply Nat.eq_of_mul_eq_mul_right (by positivity : 0 < (2 : ℕ)^r)
  simpa only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using h.symm

def binaryRetainedTopMap (beta : G →* H) (N : Subgroup G) [N.Normal] [(N.map beta).Normal] :
    G ⧸ N →* H ⧸ N.map beta :=
  QuotientGroup.map N (N.map beta) beta (Subgroup.le_comap_map _ _)

@[simp] theorem binaryRetainedTopMap_apply_mk (beta : G →* H) (N : Subgroup G)
    [N.Normal] [(N.map beta).Normal] (g : G) :
    binaryRetainedTopMap beta N (QuotientGroup.mk' N g) = QuotientGroup.mk' (N.map beta) (beta g) := rfl

theorem binaryRetainedTopMap_surjective (beta : G →* H) (hbeta : Function.Surjective beta)
    (N : Subgroup G) [N.Normal] [(N.map beta).Normal] : Function.Surjective (binaryRetainedTopMap beta N) :=
  QuotientGroup.map_surjective_of_surjective N (N.map beta) beta
    ((QuotientGroup.mk'_surjective _).comp hbeta) _

theorem binaryRetainedTopMap_ker (beta : G →* H) (N : Subgroup G)
    [N.Normal] [(N.map beta).Normal] :
    (binaryRetainedTopMap beta N).ker = beta.ker.map (QuotientGroup.mk' N) := by
  rw [binaryRetainedTopMap,QuotientGroup.ker_map,Subgroup.comap_map_eq,Subgroup.map_sup,
    QuotientGroup.map_mk'_self,bot_sup_eq]

theorem binaryRetainedTopMap_center_image (beta : G →* H) (N : Subgroup G)
    [N.Normal] [(N.map beta).Normal] :
    (Subgroup.center (G ⧸ N)).map (binaryRetainedTopMap beta N) =
      (((Subgroup.center (G ⧸ N)).comap (QuotientGroup.mk' N)).map beta).map
        (QuotientGroup.mk' (N.map beta)) := by
  let q := QuotientGroup.mk' N
  let qTop := QuotientGroup.mk' (N.map beta)
  let Z := Subgroup.center (G ⧸ N)
  have hcomp : (binaryRetainedTopMap beta N).comp q = qTop.comp beta := by
    ext g
    exact binaryRetainedTopMap_apply_mk beta N g
  calc
    Z.map (binaryRetainedTopMap beta N) = ((Z.comap q).map q).map (binaryRetainedTopMap beta N) := by
      rw [Subgroup.map_comap_eq_self_of_surjective (QuotientGroup.mk'_surjective N)]
    _ = ((Z.comap q).map beta).map qTop := by
      rw [Subgroup.map_map,Subgroup.map_map,hcomp]

end Erdos1162
end M315

section M418
namespace Erdos1162.CyclicBlockCoordinates

open BinaryPermutationGeneration Equiv MulAction

private theorem eq_top_of_singletons {I : Type} [Fintype I] [DecidableEq I]
    {W : Submodule (ZMod 2) (I → ZMod 2)} (hW : ∀ i : I, Pi.single i 1 ∈ W) : W = ⊤ := by
  apply top_unique
  rw [← LinearMap.iSup_range_single (ZMod 2) (fun _ : I => ZMod 2)]
  refine iSup_le fun i => ?_
  rintro _ ⟨a,rfl⟩
  simpa only [LinearMap.single_apply,← Pi.single_smul,smul_eq_mul,mul_one] using
    W.smul_mem a (hW i)

variable {X : Type} {U : Subgroup (Perm X)} (F : CyclicBlockCoordinates U 2 (Fin 8))

private theorem product_span_top_of_nonconstant [IsPretransitive F.blockPerm.range (Fin 8)]
    {M : Submodule (ZMod 2) (X → ZMod 2)} (hM : Stable U M)
    (hK : ∀ i j : Fin 8, i ≠ j →
      Pi.single i 1 + Pi.single j 1 ∈ F.normalSpace F.blockKernel le_rfl)
    {s : Fin 8 → ZMod 2} (hs : s ∈ F.pairSumLayer M) {i j : Fin 8}
    (hi : s i = 1) (hj : s j = 0) :
    Submodule.span (ZMod 2) (F.pairProducts M) = ⊤ := by
  apply eq_top_of_singletons
  intro n
  obtain ⟨g,rfl⟩ := MulAction.exists_smul_eq F.blockPerm.range i n
  have hij : g • i ≠ g • j := by
    intro h
    have he : i = j := by
      simpa only [inv_smul_smul] using congrArg (fun x : Fin 8 => g⁻¹ • x) h
    rw [he,hj] at hi
    exact zero_ne_one hi
  let v := shift g s
  have hvi : v (g • i) = 1 := by rw [show v = shift g s by rfl,shift_apply,inv_smul_smul,hi]
  have hvj : v (g • j) = 0 := by rw [show v = shift g s by rfl,shift_apply,inv_smul_smul,hj]
  apply Submodule.subset_span
  refine ⟨Pi.single (g • i) 1 + Pi.single (g • j) 1,hK _ _ hij,v,
    F.pairSumLayer_stable hM g s hs,?_⟩
  funext q
  change (Pi.single (g • i) 1 : Fin 8 → ZMod 2) q =
    ((Pi.single (g • i) 1 : Fin 8 → ZMod 2) q + (Pi.single (g • j) 1 : Fin 8 → ZMod 2) q) * v q
  by_cases hqi : q = g • i
  · subst q
    simp [hij,hvi]
  · by_cases hqj : q = g • j
    · subst q
      simp [hij.symm,hvj]
    · simp [hqi,hqj]

private theorem product_span_sup_singleton_top_of_one
    {M : Submodule (ZMod 2) (X → ZMod 2)}
    (hK : ∀ i j : Fin 8, i ≠ j →
      Pi.single i 1 + Pi.single j 1 ∈ F.normalSpace F.blockKernel le_rfl)
    (hone : (1 : Fin 8 → ZMod 2) ∈ F.pairSumLayer M) :
    Submodule.span (ZMod 2) (F.pairProducts M) ⊔
      Submodule.span (ZMod 2) {Pi.single (0 : Fin 8) (1 : ZMod 2)} = ⊤ := by
  let P := Submodule.span (ZMod 2) (F.pairProducts M)
  let z : Fin 8 → ZMod 2 := Pi.single 0 1
  let W := P ⊔ Submodule.span (ZMod 2) {z}
  change W = ⊤
  have hZW : Submodule.span (ZMod 2) {z} ≤ W := le_sup_right
  have hPW : P ≤ W := le_sup_left
  have hz : z ∈ W := hZW (Submodule.subset_span (Set.mem_singleton z))
  apply eq_top_of_singletons
  intro i
  by_cases hi : i = 0
  · subst i
    exact hz
  · have hp : Pi.single i 1 + z ∈ P := by
      apply Submodule.subset_span
      refine ⟨Pi.single i 1 + z,hK i 0 hi,1,hone,?_⟩
      funext j
      change ((Pi.single i 1 : Fin 8 → ZMod 2) + z) j =
        ((Pi.single i 1 : Fin 8 → ZMod 2) + z) j * 1
      rw [mul_one]
    have hall := W.add_mem (hPW hp) hz
    have hz2 : z+z=0 := funext fun j =>
      (show ∀ a : ZMod 2,a+a=0 by decide +kernel) (z j)
    simpa only [add_assoc,hz2,add_zero] using hall

private theorem generated_by_one_of_constant (S : Submodule (ZMod 2) (Fin 8 → ZMod 2))
    (hS : ∀ s ∈ S, ∀ i j, s i = s j) (hone : (1 : Fin 8 → ZMod 2) ∈ S) :
    Generated F.blockPerm.range S 1 := by
  let seeds : Fin 1 → S := fun _ => ⟨1,hone⟩
  let W := Submodule.span (ZMod 2) (Set.range fun gi : F.blockPerm.range × Fin 1 =>
    shift gi.1 (seeds gi.2).val)
  have hshift (g : F.blockPerm.range) : shift g (1 : Fin 8 → ZMod 2) = 1 := rfl
  refine ⟨seeds,le_antisymm ?_ ?_⟩
  · apply Submodule.span_le.mpr
    rintro _ ⟨⟨g,i⟩,rfl⟩
    change shift g (1 : Fin 8 → ZMod 2) ∈ S
    rw [hshift]
    exact hone
  · have hW : (1 : Fin 8 → ZMod 2) ∈ W := Submodule.subset_span ⟨(1,0),hshift 1⟩
    intro s hs
    have he : s 0 • (1 : Fin 8 → ZMod 2) = s := by
      funext i
      change s 0 * 1 = s i
      rw [mul_one,hS s hs 0 i]
    rw [← he]
    exact W.smul_mem (s 0) hW

theorem generated_le_three_of_elementary_eight_top_with_pairs
    [IsPretransitive F.blockPerm.range (Fin 8)] (hsq : ∀ g : U, (F.blockPerm g)^2 = 1)
    (hK : ∀ i j : Fin 8, i ≠ j →
      Pi.single i 1 + Pi.single j 1 ∈ F.normalSpace F.blockKernel le_rfl)
    (M : Submodule (ZMod 2) (X → ZMod 2)) (hM : Stable U M) : Generated U M 3 := by
  classical
  have ht (t : F.blockPerm.range) : t^2 = 1 := by
    obtain ⟨g,rfl⟩ := F.blockPerm.rangeRestrict_surjective t
    exact Subtype.ext (hsq g)
  obtain ⟨e,c,hc,he⟩ := elementaryEight_xor_chart (0 : Fin 8) (by simp) ht
  have hwidth (S : Submodule (ZMod 2) (Fin 8 → ZMod 2))
      (hS : Stable F.blockPerm.range S) : Generated F.blockPerm.range S 3 :=
    generated_of_xor_chart e c hc he S hS ElementaryEightModule.regular_three_seeds
  let S := F.pairSumLayer M
  let L := F.pairConstantLayer M
  by_cases hconstant : ∀ s ∈ S, ∀ i j, s i = s j
  · by_cases hS0 : S = ⊥
    · have hzero : Generated F.blockPerm.range S 0 := by
        refine ⟨Fin.elim0,?_⟩
        apply le_antisymm _ (hS0 ▸ bot_le)
        rw [hS0]
        apply Submodule.span_le.mpr
        rintro _ ⟨⟨_,i⟩,rfl⟩
        exact Fin.elim0 i
      simpa only [Nat.zero_add] using
        F.generated_of_pair_layers M hM hzero (hwidth L (F.pairConstantLayer_stable hM))
    · have hone : (1 : Fin 8 → ZMod 2) ∈ S := by
        have h : ∃ s ∈ S, s ≠ (0 : Fin 8 → ZMod 2) := by
          by_contra! h
          apply hS0
          apply bot_unique
          intro s hs
          rw [Submodule.mem_bot]
          exact h s hs
        obtain ⟨s,hs,hn⟩ := h
        have hs0 : s 0 ≠ 0 := by
          intro hz
          apply hn
          funext i
          exact (hconstant s hs i 0).trans hz
        have hs1 : s 0 = 1 :=
          ((show ∀ z : ZMod 2,z=0 ∨ z=1 by decide +kernel) (s 0)).resolve_left hs0
        have heq : s = 1 := funext fun i => (hconstant s hs i 0).trans hs1
        exact heq ▸ hs
      have hp := F.product_span_sup_singleton_top_of_one hK hone
      have hseed := exists_one_seed_of_span_sup_singleton_eq_top (K := F.blockPerm.range) (L := L) hp
      have htwo := F.generated_of_pair_layers_with_products M hM
        (F.generated_by_one_of_constant S hconstant hone) hseed
      exact Generated.mono hM (by decide : 1+1≤3) htwo
  · push Not at hconstant
    obtain ⟨s,hs,i,j,hij⟩ := hconstant
    have hcases : (s i = 1 ∧ s j = 0) ∨ (s j = 1 ∧ s i = 0) :=
      (show ∀ a b : ZMod 2,a ≠ b → (a=1 ∧ b=0) ∨ (b=1 ∧ a=0) by decide +kernel) _ _ hij
    have hp : Submodule.span (ZMod 2) (F.pairProducts M) = ⊤ := by
      rcases hcases with h | h
      · exact F.product_span_top_of_nonconstant hM hK hs h.1 h.2
      · exact F.product_span_top_of_nonconstant hM hK hs h.1 h.2
    have hn := F.generated_of_pair_layers_with_products M hM (b := 0)
      (hwidth S (F.pairSumLayer_stable hM)) ⟨Fin.elim0, (show L ≤ _ from hp.symm ▸ le_top).trans le_sup_right⟩
    simpa only [Nat.add_zero] using hn

end Erdos1162.CyclicBlockCoordinates
end M418

section M490
namespace Erdos1162

open Equiv
open scoped Classical commutatorElement

private theorem proper_card_le_half {G : Type*} [Group G] [Finite G] (N : Subgroup G)
    (hproper : N ≠ ⊤) (k : ℕ) (hc : Nat.card G ≤ 2*k) : Nat.card N ≤ k := by
  have hi := N.one_lt_index_of_ne_top hproper
  have h := (Nat.mul_le_mul_right (Nat.card N) hi).trans_eq N.index_mul_card
  omega

private theorem normalGen_le_of_card_le_pow {G : Type} [Group G] [Finite G]
    (hG : IsPGroup 2 G) (N : Subgroup G) [N.Normal] {k : ℕ} (hc : Nat.card N ≤ 2^k) :
    normalGenerationNumber N ≤ k := by
  apply normalGen_le_of_relativeBurnside_relIndex hG N
  have h := (Subgroup.normalClosure (relativeBurnsideDefects N)).relIndex_dvd_card N
  exact (Nat.le_of_dvd Nat.card_pos h).trans hc

private theorem card_le_degree_of_central_subgroup_filling_degree
    {G X : Type} [Group G] [Finite G] [Finite X] [MulAction G X] [FaithfulSMul G X]
    [MulAction.IsPretransitive G X] (N : Subgroup G) (hN : N ≤ Subgroup.center G)
    (x : X) (hc : Nat.card X ≤ Nat.card N) : Nat.card G ≤ Nat.card X := by
  let e : N → X := fun a => (a : G) • x
  have he : Function.Injective e := by
    intro a b hab
    apply Subtype.ext
    apply eq_of_smul_eq_smul (α := X)
    intro y
    obtain ⟨g,rfl⟩ := MulAction.exists_smul_eq G x y
    rw [← mul_smul, ← mul_smul,
      ← Subgroup.mem_center_iff.mp (hN a.property) g,
      ← Subgroup.mem_center_iff.mp (hN b.property) g, mul_smul, mul_smul]
    exact congrArg (g • ·) hab
  have hes : Function.Surjective e :=
    ((Nat.bijective_iff_injective_and_card e).mpr
      ⟨he, le_antisymm (Nat.card_le_card_of_injective e he) hc⟩).2
  let q : G → X := fun g => g • x
  apply Nat.card_le_card_of_injective q
  intro a b hab
  apply eq_of_smul_eq_smul (α := X)
  intro y
  obtain ⟨g,rfl⟩ := hes y
  change a • ((g : G) • x) = b • ((g : G) • x)
  rw [← mul_smul, ← mul_smul,
    Subgroup.mem_center_iff.mp (hN g.property) a,
    Subgroup.mem_center_iff.mp (hN g.property) b, mul_smul, mul_smul]
  exact congrArg ((g : G) • ·) hab

theorem normalGenerationNumber_lt_of_proper_of_card_le_degree
    {G X : Type} [Group G] [Finite G] [Finite X] [MulAction G X] [FaithfulSMul G X]
    [MulAction.IsPretransitive G X] (hG : IsPGroup 2 G) (k : ℕ) (hX : Nat.card X = 2^k)
    (N : Subgroup G) [N.Normal] (hproper : N ≠ ⊤) (hcard : Nat.card N ≤ Nat.card X) :
    normalGenerationNumber N < k := by
  by_contra! hr
  let D := relativeBurnsideDenominator N
  have hindex : Nat.card X ≤ D.relIndex N := by
    change Nat.card X ≤ (relativeBurnsideDenominator N).relIndex N
    rw [hX,relativeBurnside_relIndex_eq_pow_normalGen hG N]
    exact Nat.pow_le_pow_right (by decide) hr
  have hmul := D.relIndex_mul_card (K := N)
  rw [inf_eq_left.mpr (relativeBurnsideDenominator_le N)] at hmul
  have hpos : 0 < Nat.card X := hX ▸ (by positivity : 0 < 2^k)
  have hD : Nat.card D ≤ 1 := by
    apply Nat.le_of_mul_le_mul_left _ hpos
    rw [Nat.mul_one]
    exact ((Nat.mul_le_mul_right (Nat.card D) hindex).trans_eq hmul).trans hcard
  have hcenter : N ≤ Subgroup.center G := by
    by_contra h
    have htwo : 2 ≤ Nat.card D := two_le_relativeBurnside_card_of_not_le_center N h
    omega
  have hfill : Nat.card X ≤ Nat.card N :=
    hindex.trans (Nat.le_of_dvd Nat.card_pos (D.relIndex_dvd_card N))
  let x : X := Classical.choice (Nat.card_pos_iff.mp hpos).1
  have hGcard := card_le_degree_of_central_subgroup_filling_degree N hcenter x hfill
  apply hproper
  apply Subgroup.eq_of_le_of_card_ge le_top
  rw [Subgroup.card_top]
  exact hGcard.trans hfill

theorem degreeFour_proper_normalGen_le_one
    (G : Subgroup (Perm (Fin 4))) (hG : IsPGroup 2 G)
    [MulAction.IsPretransitive G (Fin 4)] (N : Subgroup G) [N.Normal] (hproper : N ≠ ⊤) :
    normalGenerationNumber N ≤ 1 := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨P,hP⟩ := hG.exists_le_sylow
  have hcardP : Nat.card P = 8 := by
    rw [P.card_eq_multiplicity, Nat.card_perm, Nat.card_fin]
    decide +kernel
  have hcard : Nat.card G ≤ 8 := (Subgroup.card_le_of_le hP).trans_eq hcardP
  have hN4 : Nat.card N ≤ 4 := proper_card_le_half N hproper 4 hcard
  have h := normalGenerationNumber_lt_of_proper_of_card_le_degree (X := Fin 4) hG 2 (by rw [Nat.card_fin]; decide) N hproper (by simpa only [Nat.card_fin] using hN4)
  omega

theorem degreeEight_large_proper_normal_index_two
    (G : Subgroup (Perm (Fin 8))) (hG : IsPGroup 2 G)
    [MulAction.IsPretransitive G (Fin 8)] (hcard : Nat.card G = 32)
    (N : Subgroup G) [N.Normal] (hproper : N ≠ ⊤) (hr : 3 ≤ normalGenerationNumber N) : N.index = 2 := by
  have hN : 8 < Nat.card N := by
    by_contra! hn
    have h := normalGenerationNumber_lt_of_proper_of_card_le_degree (X := Fin 8) hG 3 (by rw [Nat.card_fin]; decide) N hproper (by simpa only [Nat.card_fin] using hn)
    omega
  have hind := N.one_lt_index_of_ne_top hproper
  have hmul := N.index_mul_card
  rw [hcard] at hmul
  obtain ⟨j,hj⟩ := hG.index N
  have hI : N.index < 4 := by nlinarith
  have hjlt : j < 2 := (Nat.pow_lt_pow_iff_right (by decide : 1 < (2 : ℕ))).mp (hj ▸ hI)
  have hj0 : j ≠ 0 := by
    intro h
    rw [h,pow_zero] at hj
    exact (not_lt_of_ge hj.le) hind
  have hj1 : j = 1 := by omega
  simpa only [hj1,pow_one] using hj

theorem degreeEight_proper_normalGen_le_three
    (G : Subgroup (Perm (Fin 8))) (hG : IsPGroup 2 G)
    [MulAction.IsPretransitive G (Fin 8)] (N : Subgroup G) [N.Normal] (hproper : N ≠ ⊤) :
    normalGenerationNumber N ≤ 3 :=
  (degreeEight_normalGen_le_three_or_conj_finBlock G hG N).resolve_right
    (fun h => hproper h.1)

private theorem degree_le_two_or_eq_four_or_eq_eight {n : ℕ} (hn : n ≤ 8)
    (G : Subgroup (Perm (Fin n))) (hG : IsPGroup 2 G)
    [MulAction.IsPretransitive G (Fin n)] : n ≤ 2 ∨ n = 4 ∨ n = 8 := by
  by_cases hn2 : n ≤ 2
  · exact Or.inl hn2
  · let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    obtain ⟨k,hk⟩ := hG.card_orbit (⟨0,by omega⟩ : Fin n)
    rw [MulAction.orbit_eq_univ,Nat.card_univ,Nat.card_fin] at hk
    have hku : k ≤ 3 := (Nat.pow_le_pow_iff_right (by decide : 1 < (2:ℕ))).mp (hk ▸ hn)
    have hkl : 2 ≤ k := by
      by_contra! hlt
      have he := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (show k ≤ 1 by omega)
      rw [← hk,pow_one] at he
      contradiction
    interval_cases k <;> norm_num at hk <;> tauto

private theorem smallBinary_proper_normalGen_eq_zero {n : ℕ} (hn : n ≤ 2)
    (G : Subgroup (Perm (Fin n))) (hG : IsPGroup 2 G)
    (N : Subgroup G) [N.Normal] (hproper : N ≠ ⊤) : normalGenerationNumber N = 0 := by
  have hc : Nat.card G ≤ 2 := by
    have h := Subgroup.card_le_card_group G
    rw [Nat.card_perm,Nat.card_fin] at h
    interval_cases n <;> norm_num at h ⊢ <;> omega
  have hN := proper_card_le_half N hproper 1 hc
  exact Nat.eq_zero_of_le_zero (normalGen_le_of_card_le_pow hG N (k := 0) (by simpa using hN))

namespace BinaryNormalF

theorem smallBinary_proper_normal_price_quarter {n : ℕ} (hn : n ≤ 8)
    (G : Subgroup (Perm (Fin n))) (hG : IsPGroup 2 G)
    [MulAction.IsPretransitive G (Fin n)] (N : Subgroup G) [N.Normal] (hproper : N ≠ ⊤)
    (hexception : n = 8 → ¬HasExcess G n 2) : (normalGenerationNumber N : ℝ) ≤ (n : ℝ)/4 := by
  rcases degree_le_two_or_eq_four_or_eq_eight hn G hG with hn2 | rfl | rfl
  · rw [smallBinary_proper_normalGen_eq_zero hn2 G hG N hproper, Nat.cast_zero]
    exact div_nonneg (Nat.cast_nonneg n) (by norm_num)
  · have hb := degreeFour_proper_normalGen_le_one G hG N hproper
    norm_num
    exact_mod_cast hb
  · by_contra! hhigh
    have hGt (x y : Fin 8) : ∃ g ∈ G, g x = y := by
      obtain ⟨g,hg⟩ := MulAction.exists_smul_eq G x y
      exact ⟨g.val,g.property,hg⟩
    norm_num at hhigh
    rcases hasExcess_one_or_hasExcess_two_of_degree_eight hG hGt N hhigh with hExcess | hExcess
    · exact hproper (eq_top_of_hasExcess_one_of_degree_eight hG hGt hExcess N hhigh)
    · exact hexception rfl hExcess

end BinaryNormalF

theorem smallBinary_proper_normal_price {n : ℕ} (hn : n ≤ 8)
    (G : Subgroup (Perm (Fin n))) (hG : IsPGroup 2 G)
    [MulAction.IsPretransitive G (Fin n)] (N : Subgroup G) [N.Normal] (hproper : N ≠ ⊤) :
    (normalGenerationNumber N : ℝ) ≤ (3/8 : ℝ)*n := by
  rcases degree_le_two_or_eq_four_or_eq_eight hn G hG with hn2 | rfl | rfl
  · rw [smallBinary_proper_normalGen_eq_zero hn2 G hG N hproper, Nat.cast_zero]
    exact mul_nonneg (by norm_num) (Nat.cast_nonneg n)
  · have hb := degreeFour_proper_normalGen_le_one G hG N hproper
    have hR : (normalGenerationNumber N : ℝ) ≤ 1 := by exact_mod_cast hb
    linarith
  · have hb := degreeEight_proper_normalGen_le_three G hG N hproper
    have hR : (normalGenerationNumber N : ℝ) ≤ 3 := by exact_mod_cast hb
    linarith

end Erdos1162
end M490

section M505
namespace Erdos1162.TreeSylowEight

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 10000 in
def degreeEightPacketBlocks : List {b : DegreeEightQuotientBlock // b.check sylowProperPacket = true} :=
  [⟨degreeEightPacketBlock0,degreeEightPacketBlock0_checked⟩,
   ⟨degreeEightPacketBlock1,degreeEightPacketBlock1_checked⟩,
   ⟨degreeEightPacketBlock2,degreeEightPacketBlock2_checked⟩,
   ⟨degreeEightPacketBlock3,degreeEightPacketBlock3_checked⟩,
   ⟨degreeEightPacketBlock4,degreeEightPacketBlock4_checked⟩,
   ⟨degreeEightPacketBlock5,degreeEightPacketBlock5_checked⟩,
   ⟨degreeEightPacketBlock6,degreeEightPacketBlock6_checked⟩,
   ⟨degreeEightPacketBlock7,degreeEightPacketBlock7_checked⟩,
   ⟨degreeEightPacketBlock8,degreeEightPacketBlock8_checked⟩,
   ⟨degreeEightPacketBlock9,degreeEightPacketBlock9_checked⟩,
   ⟨degreeEightPacketBlock10,degreeEightPacketBlock10_checked⟩,
   ⟨degreeEightPacketBlock11,degreeEightPacketBlock11_checked⟩,
   ⟨degreeEightPacketBlock12,degreeEightPacketBlock12_checked⟩,
   ⟨degreeEightPacketBlock13,degreeEightPacketBlock13_checked⟩,
   ⟨degreeEightPacketBlock14,degreeEightPacketBlock14_checked⟩,
   ⟨degreeEightPacketBlock15,degreeEightPacketBlock15_checked⟩,
   ⟨degreeEightPacketBlock16,degreeEightPacketBlock16_checked⟩,
   ⟨degreeEightPacketBlock17,degreeEightPacketBlock17_checked⟩,
   ⟨degreeEightPacketBlock18,degreeEightPacketBlock18_checked⟩,
   ⟨degreeEightPacketBlock19,degreeEightPacketBlock19_checked⟩,
   ⟨degreeEightPacketBlock20,degreeEightPacketBlock20_checked⟩,
   ⟨degreeEightPacketBlock21,degreeEightPacketBlock21_checked⟩,
   ⟨degreeEightPacketBlock22,degreeEightPacketBlock22_checked⟩,
   ⟨degreeEightPacketBlock23,degreeEightPacketBlock23_checked⟩,
   ⟨degreeEightPacketBlock24,degreeEightPacketBlock24_checked⟩,
   ⟨degreeEightPacketBlock25,degreeEightPacketBlock25_checked⟩,
   ⟨degreeEightPacketBlock26,degreeEightPacketBlock26_checked⟩,
   ⟨degreeEightPacketBlock27,degreeEightPacketBlock27_checked⟩,
   ⟨degreeEightPacketBlock28,degreeEightPacketBlock28_checked⟩,
   ⟨degreeEightPacketBlock29,degreeEightPacketBlock29_checked⟩,
   ⟨degreeEightPacketBlock30,degreeEightPacketBlock30_checked⟩,
   ⟨degreeEightPacketBlock31,degreeEightPacketBlock31_checked⟩,
   ⟨degreeEightPacketBlock32,degreeEightPacketBlock32_checked⟩,
   ⟨degreeEightPacketBlock33,degreeEightPacketBlock33_checked⟩,
   ⟨degreeEightPacketBlock34,degreeEightPacketBlock34_checked⟩,
   ⟨degreeEightPacketBlock35,degreeEightPacketBlock35_checked⟩,
   ⟨degreeEightPacketBlock36,degreeEightPacketBlock36_checked⟩,
   ⟨degreeEightPacketBlock37,degreeEightPacketBlock37_checked⟩,
   ⟨degreeEightPacketBlock38,degreeEightPacketBlock38_checked⟩,
   ⟨degreeEightPacketBlock39,degreeEightPacketBlock39_checked⟩,
   ⟨degreeEightPacketBlock40,degreeEightPacketBlock40_checked⟩,
   ⟨degreeEightPacketBlock41,degreeEightPacketBlock41_checked⟩,
   ⟨degreeEightPacketBlock42,degreeEightPacketBlock42_checked⟩,
   ⟨degreeEightPacketBlock43,degreeEightPacketBlock43_checked⟩,
   ⟨degreeEightPacketBlock44,degreeEightPacketBlock44_checked⟩,
   ⟨degreeEightPacketBlock45,degreeEightPacketBlock45_checked⟩,
   ⟨degreeEightPacketBlock46,degreeEightPacketBlock46_checked⟩,
   ⟨degreeEightPacketBlock47,degreeEightPacketBlock47_checked⟩,
   ⟨degreeEightPacketBlock48,degreeEightPacketBlock48_checked⟩,
   ⟨degreeEightPacketBlock49,degreeEightPacketBlock49_checked⟩,
   ⟨degreeEightPacketBlock50,degreeEightPacketBlock50_checked⟩,
   ⟨degreeEightPacketBlock51,degreeEightPacketBlock51_checked⟩,
   ⟨degreeEightPacketBlock52,degreeEightPacketBlock52_checked⟩,
   ⟨degreeEightPacketBlock53,degreeEightPacketBlock53_checked⟩,
   ⟨degreeEightPacketBlock54,degreeEightPacketBlock54_checked⟩,
   ⟨degreeEightPacketBlock55,degreeEightPacketBlock55_checked⟩,
   ⟨degreeEightPacketBlock56,degreeEightPacketBlock56_checked⟩,
   ⟨degreeEightPacketBlock57,degreeEightPacketBlock57_checked⟩,
   ⟨degreeEightPacketBlock58,degreeEightPacketBlock58_checked⟩,
   ⟨degreeEightPacketBlock59,degreeEightPacketBlock59_checked⟩,
   ⟨degreeEightPacketBlock60,degreeEightPacketBlock60_checked⟩,
   ⟨degreeEightPacketBlock61,degreeEightPacketBlock61_checked⟩,
   ⟨degreeEightPacketBlock62,degreeEightPacketBlock62_checked⟩,
   ⟨degreeEightPacketBlock63,degreeEightPacketBlock63_checked⟩,
   ⟨degreeEightPacketBlock64,degreeEightPacketBlock64_checked⟩,
   ⟨degreeEightPacketBlock65,degreeEightPacketBlock65_checked⟩,
   ⟨degreeEightPacketBlock66,degreeEightPacketBlock66_checked⟩,
   ⟨degreeEightPacketBlock67,degreeEightPacketBlock67_checked⟩,
   ⟨degreeEightPacketBlock68,degreeEightPacketBlock68_checked⟩,
   ⟨degreeEightPacketBlock69,degreeEightPacketBlock69_checked⟩,
   ⟨degreeEightPacketBlock70,degreeEightPacketBlock70_checked⟩,
   ⟨degreeEightPacketBlock71,degreeEightPacketBlock71_checked⟩,
   ⟨degreeEightPacketBlock72,degreeEightPacketBlock72_checked⟩,
   ⟨degreeEightPacketBlock73,degreeEightPacketBlock73_checked⟩,
   ⟨degreeEightPacketBlock74,degreeEightPacketBlock74_checked⟩,
   ⟨degreeEightPacketBlock75,degreeEightPacketBlock75_checked⟩,
   ⟨degreeEightPacketBlock76,degreeEightPacketBlock76_checked⟩,
   ⟨degreeEightPacketBlock77,degreeEightPacketBlock77_checked⟩,
   ⟨degreeEightPacketBlock78,degreeEightPacketBlock78_checked⟩,
   ⟨degreeEightPacketBlock79,degreeEightPacketBlock79_checked⟩,
   ⟨degreeEightPacketBlock80,degreeEightPacketBlock80_checked⟩,
   ⟨degreeEightPacketBlock81,degreeEightPacketBlock81_checked⟩,
   ⟨degreeEightPacketBlock82,degreeEightPacketBlock82_checked⟩,
   ⟨degreeEightPacketBlock83,degreeEightPacketBlock83_checked⟩,
   ⟨degreeEightPacketBlock84,degreeEightPacketBlock84_checked⟩]

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 10000 in
theorem degreeEightPacketBlockMasks :
    degreeEightPacketBlocks.map (fun b => b.val.blueprint.ambient) = transitiveSectionMasks := by
  decide +kernel

end Erdos1162.TreeSylowEight
end M505

noncomputable section M523
open scoped BigOperators

namespace Erdos1162.ActualNormalWordHistory

def quadraticCost {t : ℕ} (n : Fin t → ℕ) : ℝ := ((∑ i, n i : ℕ) : ℝ)^2/16

def PositiveEpiBound {t : ℕ} (F : Fin (t+1) → Type) [∀ i, Group (F i)] [∀ i, Finite (F i)]
    (n : Fin (t+1) → ℕ) (R : ChainSystem F) (hR : ∀ i, (R.chain i 0).Normal) (P : ℝ) : Prop :=
  let : (R.chain 0 0).Normal := hR 0
  let Ns := currentTailNormals F R hR
  let : ∀ i, (Ns i).val.Normal := fun i => (Ns i).property
  ∀ J : canonicalFibre (TailFactors F) (suffixChainSystem F R),
    (Nat.card {f : J.val.map (coordinateQuotientHom Ns) →* F 0 ⧸ R.chain 0 0 //
      Function.Surjective f} : ℝ) ≤
      P*(2 : ℝ)^(quadraticCost n-quadraticCost (fun i : Fin t => n i.succ))

theorem card_history_positive_step {t : ℕ} (F : Fin (t+1) → Type)
    [∀ i, Group (F i)] [∀ i, Finite (F i)] (n : Fin (t+1) → ℕ)
    (R : ChainSystem F) (hR : ∀ i, (R.chain i 0).Normal) (P : ℝ)
    (hE : PositiveEpiBound F n R hR P) :
    (Nat.card (canonicalFibre F R) : ℝ) ≤
      P*(2 : ℝ)^(quadraticCost n-quadraticCost (fun i : Fin t => n i.succ))*
        Nat.card (canonicalFibre (TailFactors F) (suffixChainSystem F R)) := by
  classical
  let S := canonicalFibre (TailFactors F) (suffixChainSystem F R)
  let : Fintype S := Fintype.ofFinite _
  let : (R.chain 0 0).Normal := hR 0
  let Ns := currentTailNormals F R hR
  let : ∀ i, (Ns i).val.Normal := fun i => (Ns i).property
  let B := P*(2 : ℝ)^(quadraticCost n-quadraticCost (fun i : Fin t => n i.succ))
  have hh : (Nat.card (canonicalFibre F R) : ℝ) ≤
      (((∑ J : S, Nat.card {f : J.val.map (coordinateQuotientHom Ns) →*
        F 0 ⧸ R.chain 0 0 // Function.Surjective f}) : ℕ) : ℝ) :=
    by exact_mod_cast card_history_step F R hR
  rw [Nat.cast_sum] at hh
  calc
    _ ≤ ∑ _ : S, B := hh.trans (Finset.sum_le_sum fun J _ => hE J)
    _ = _ := by
      change (∑ _ : S, B) = B * (Nat.card S : ℝ)
      simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.card_eq_fintype_card,mul_comm]

abbrev BinaryHistoryCondition :=
  ∀ {t : ℕ} (n : Fin t → ℕ) (U : ∀ i, Subgroup (Equiv.Perm (Fin (n i)))),
    ChainSystem (fun i => ↥(U i)) → Prop

def terminalError (C B : ℕ) : ℝ :=
  ((3+2^(2^C)+C^2 : ℕ) : ℝ)*B*Real.logb 2 ((B : ℝ)+2)

private theorem terminalError_nonneg (C B : ℕ) : 0 ≤ terminalError C B := by
  unfold terminalError
  apply mul_nonneg (by positivity)
  apply Real.logb_nonneg (by norm_num : (1:ℝ) < 2)
  linarith [Nat.cast_nonneg (α := ℝ) B]

private theorem terminalError_mono (C : ℕ) {b B : ℕ} (h : b ≤ B) :
    terminalError C b ≤ terminalError C B := by
  have hR : (b : ℝ) ≤ B := by exact_mod_cast h
  have hlog := Real.logb_le_logb_of_le (by norm_num : (1:ℝ) < 2)
    (by positivity : (0:ℝ) < (b:ℝ)+2)
    (show (b:ℝ)+2 ≤ (B:ℝ)+2 by linarith only [hR])
  have hlog0 := Real.logb_nonneg (by norm_num : (1:ℝ) < 2)
    (show (1:ℝ) ≤ (b:ℝ)+2 by linarith [Nat.cast_nonneg (α := ℝ) b])
  exact mul_le_mul (mul_le_mul_of_nonneg_left hR (by positivity)) hlog hlog0 (by positivity)

theorem card_fixed_history (C B : ℕ) (P : ℝ) (hP : 1 ≤ P)
    (admissible : BinaryHistoryCondition)
    (hclose : ∀ {t : ℕ} (n : Fin (t+1) → ℕ)
      (U : ∀ i, Subgroup (Equiv.Perm (Fin (n i)))) (R : ChainSystem (fun i => ↥(U i))),
      admissible n U R → admissible (fun i => n i.succ) (fun i => U i.succ)
        (suffixChainSystem (fun i => ↥(U i)) R))
    (hlocal : ∀ {t : ℕ} (n : Fin (t+1) → ℕ)
      (U : ∀ i, Subgroup (Equiv.Perm (Fin (n i)))) (R : ChainSystem (fun i => ↥(U i)))
      (hR : ∀ i m, (R.chain i m).Normal), admissible n U R →
      (∀ i, 0 < n i) → (∀ i, n i ≤ C) → (∀ i, IsPGroup 2 (U i)) → (∑ i,n i) ≤ B →
      TerminalCaseI (fun i => ↥(U i)) n R (fun i => hR i 0) ∨
        PositiveEpiBound (fun i => ↥(U i)) n R (fun i => hR i 0) P) :
    ∀ (t : ℕ) (n : Fin t → ℕ) (U : ∀ i, Subgroup (Equiv.Perm (Fin (n i))))
      (R : ChainSystem (fun i => ↥(U i))),
      (∀ i m, (R.chain i m).Normal) → admissible n U R →
      (∀ i, 0 < n i) → (∀ i, n i ≤ C) → (∀ i, IsPGroup 2 (U i)) → (∑ i,n i) ≤ B →
      (Nat.card (canonicalFibre (fun i => ↥(U i)) R) : ℝ) ≤
        P^t*(2 : ℝ)^(quadraticCost n+terminalError C B) := by
  classical
  intro t
  induction t with
  | zero =>
    intro n U R _ _ _ _ _ _
    let : Subsingleton ((i : Fin 0) → U i) := ⟨fun _ _ => funext fun i => Fin.elim0 i⟩
    have hc : Nat.card (canonicalFibre (fun i => ↥(U i)) R) ≤ 1 :=
      Finite.card_le_one_iff_subsingleton.mpr inferInstance
    have hreal : (Nat.card (canonicalFibre (fun i => ↥(U i)) R) : ℝ) ≤ 1 := by exact_mod_cast hc
    rw [pow_zero,one_mul]
    exact hreal.trans (Real.one_le_rpow (by norm_num : (1 : ℝ) ≤ 2)
      (add_nonneg (by unfold quadraticCost; positivity) (terminalError_nonneg C B)))
  | succ t ih =>
    intro n U R hR ha hpos hcut hU hb
    let F := fun i => ↥(U i)
    let Ns := fun i : Fin t => n i.succ
    rcases hlocal n U R hR ha hpos hcut hU hb with hI | hE
    · have hc := card_history_caseI n C U hU hpos hcut R (fun i => hR i 0) hI
      have he : (2 : ℝ)^(quadraticCost n + terminalError C (∑ i,n i)) ≤
          (2 : ℝ)^(quadraticCost n+terminalError C B) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [terminalError_mono C hb])
      exact hc.trans (he.trans (le_mul_of_one_le_left (by positivity) (one_le_pow₀ hP)))
    · have hstep := card_history_positive_step F n R (fun i => hR i 0) P hE
      have hbTail : (∑ i : Fin t, Ns i) ≤ B := by
        change (∑ i : Fin t, n i.succ) ≤ B
        rw [Fin.sum_univ_succ] at hb
        omega
      have ht := ih Ns (fun i => U i.succ) (suffixChainSystem F R)
        (fun i m => hR i.succ m.succ) (hclose n U R ha) (fun i => hpos i.succ)
        (fun i => hcut i.succ) (fun i => hU i.succ) hbTail
      apply hstep.trans
      apply (mul_le_mul_of_nonneg_left ht (by positivity)).trans_eq
      have he : (2 : ℝ)^(quadraticCost n-quadraticCost Ns)*
          (2 : ℝ)^(quadraticCost Ns+terminalError C B) =
          (2 : ℝ)^(quadraticCost n+terminalError C B) := by
        rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
        congr 1
        ring
      calc
        _ = (P^t*P)*((2 : ℝ)^(quadraticCost n-quadraticCost Ns)*
            (2 : ℝ)^(quadraticCost Ns+terminalError C B)) := by ring
        _ = _ := by rw [← pow_succ,he]

end Erdos1162.ActualNormalWordHistory
end M523
