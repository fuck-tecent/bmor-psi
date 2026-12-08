import Conjectures.Erdos.P1162.P01
import Conjectures.Erdos.P1162.P05
import Conjectures.Erdos.P1162.P08
import Conjectures.Erdos.P1162.P09
import Conjectures.Erdos.P1162.P12
import Conjectures.Erdos.P1162.P14
import Conjectures.Erdos.P1162.P17
import Conjectures.Erdos.P1162.P24
import Conjectures.Erdos.P1162.P30
import Conjectures.Erdos.P1162.P31
import Conjectures.Erdos.P1162.P32
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-
Adapted from plasma-ai/erdos-1162 (Apache-2.0 License).
-/

section M994
open Equiv MulAction
open scoped Pointwise

namespace Erdos1162

open WreathProduct

variable {w : ℕ} (U : Subgroup (Perm (Fin w))) [IsPretransitive U (Fin w)]
  {x : Fin w} {B : Set (Fin w)} (hB : IsMinimalBlock U x B) (hsize : Nat.card B = 4)

theorem quartet_ternary_ambient_dual_uniform_of_binary_power {k : ℕ} (hs : Nat.card (blockSystem U B) = 2^k) :
    SubrepresentationsGeneratedByAtMost
      (wreathCoordinateRepresentation (quartetSignWreath U hB hsize) quartetTernaryRepresentation).dual 1 := by
  classical
  let : Fintype (blockSystem U B) := Fintype.ofFinite _
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let R := U ⧸ quartetTranslationKernel U hB hsize
  let ρ := quartetPairingWreath U hB hsize
  let σ := Perm.sign.comp (quartetPairing (inducedGroup (stabilizer U B) B) hsize).range.subtype
  let N := ((WreathProduct.map σ).comp ρ).ker
  let T := R ⧸ N
  let φ := quartetSignWreath U hB hsize
  let : MulAction T (blockSystem U B) := MulAction.compHom (blockSystem U B) (wreathTopHom φ)
  let : IsPretransitive T (blockSystem U B) := ⟨fun i j => by
    obtain ⟨a,ha⟩ := quartetPairingWreath_top_transitive U hB hsize i j
    exact ⟨QuotientGroup.mk' N a,ha⟩⟩
  let P : Sylow 2 T := Classical.choice inferInstance
  let S : Subgroup T := P
  let ℓ := quartetTernaryRepresentation
  let D := Module.Dual (ZMod 3) (ZMod 3)
  let θ : Representation (ZMod 3) T (blockSystem U B → D) := wreathCoordinateRepresentation φ ℓ.dual
  let basis : Module.Basis (Fin 1) (ZMod 3) D :=
    Module.finBasisOfFinrankEq _ _ (by rw [Subspace.dual_finrank_eq,CommSemiring.finrank_self])
  have hd : 2^k ∣ Nat.card (blockSystem U B) := hs ▸ dvd_rfl
  have hcount : Nat.card (orbitRel.Quotient P (blockSystem U B)) ≤ 1 := by
    simpa only [hs, Nat.div_self (pow_pos (by decide : 0 < (2:ℕ)) k)] using card_orbitRel_quotient_le_div_of_sylow P hd
  have hgen : GeneratedByAtMost (θ.comp S.subtype) 1 :=
    wreath_coordinate_generatedBy_of_orbit_basis (φ.comp S.subtype) ℓ.dual basis (by
      change Nat.card (orbitRel.Quotient P (blockSystem U B)) * Fintype.card (Fin 1) ≤ 1
      simpa only [Fintype.card_fin,mul_one] using hcount)
  obtain ⟨a,ha⟩ := P.isPGroup'.exists_card_eq
  let : NeZero (Nat.card S : ZMod 3) := ⟨by
    change (Nat.card P : ZMod 3) ≠ 0
    rw [ha,Nat.cast_pow]
    exact pow_ne_zero a (by decide : ((2:ℕ) : ZMod 3) ≠ 0)⟩
  have h : SubrepresentationsGeneratedByAtMost θ 1 :=
    SubrepresentationsGeneratedByAtMost.of_precomp (ρ := θ) S.subtype
      (GeneratedByAtMost.subrepresentations_of_natCard_ne_zero (θ.comp S.subtype) hgen)
  let e := (wreathCoordinateDualEquiv φ ℓ).symm
  exact SubrepresentationsGeneratedByAtMost.of_surjective_intertwining h e.toIntertwiningMap e.toLinearEquiv.surjective

end Erdos1162
end M994

section M1007
open Equiv MulAction
open scoped Pointwise

namespace Erdos1162

open WreathProduct

variable {w : ℕ} (U : Subgroup (Perm (Fin w))) [IsPretransitive U (Fin w)]
  {x : Fin w} {B : Set (Fin w)} (hB : IsMinimalBlock U x B) (hsize : Nat.card B = 3)

noncomputable def tripleBlockComponentMap : inducedGroup (stabilizer U B) B →* Perm (Fin 3) :=
  (Finite.equivFinOfCardEq hsize).permCongrHom.toMonoidHom.comp (inducedGroup (stabilizer U B) B).subtype

omit [IsPretransitive U (Fin w)] in
theorem tripleBlockComponentMap_injective : Function.Injective (tripleBlockComponentMap U hsize) :=
  (Finite.equivFinOfCardEq hsize).permCongrHom.injective.comp Subtype.val_injective

noncomputable abbrev tripleBlockWreath :=
  (WreathProduct.map (tripleBlockComponentMap U hsize).rangeRestrict).comp
    (hB.canonicalLabelling.imprimitiveEmbedding (Classical.arbitrary _))

theorem tripleBlockWreath_injective : Function.Injective (tripleBlockWreath U hB hsize) := by
  intro a b h
  apply hB.canonicalLabelling.imprimitiveEmbedding_injective (Classical.arbitrary _)
  apply SemidirectProduct.ext
  · funext i
    apply tripleBlockComponentMap_injective U hsize
    exact congrArg (fun z => (z.left i).val) h
  · exact congrArg (fun z => z.right) h

theorem tripleBlockWreath_fullComponent : WreathProduct.SurjectiveOnBlockStabilizers (tripleBlockWreath U hB hsize) :=
  (hB.canonicalLabelling.surjectiveOnBlockStabilizers_imprimitiveEmbedding (Classical.arbitrary _)).map_comp
    (tripleBlockComponentMap U hsize).rangeRestrict_surjective

include hB in
theorem tripleBlockComponent_three_dvd : 3 ∣ Nat.card (tripleBlockComponentMap U hsize).range := by
  let : IsPreprimitive (inducedGroup (stabilizer U B) B) B := hB.isPreprimitive_inducedGroup
  let y : B := ⟨x,hB.mem⟩
  have h := (stabilizer (inducedGroup (stabilizer U B) B) y).index_dvd_card
  rw [index_stabilizer_of_transitive,hsize] at h
  rw [← Nat.card_congr (MonoidHom.ofInjective (tripleBlockComponentMap_injective U hsize)).toEquiv]
  exact h

noncomputable abbrev tripleBlockSignWreath := QuotientGroup.kerLift ((WreathProduct.map
  (Perm.sign.comp (tripleBlockComponentMap U hsize).range.subtype)).comp (tripleBlockWreath U hB hsize))

theorem tripleBlockSignTop_surjective : Function.Surjective (wreathTopHom (tripleBlockSignWreath U hB hsize)) := by
  intro g
  obtain ⟨a,ha⟩ := toInducedGroup_surjective g
  exact ⟨QuotientGroup.mk' _ a,ha⟩

theorem order_three_cycle_on_three : ∀ g : Perm (Fin 3), g^3 = 1 → g ≠ 1 →
    ∀ i : Fin 3, ∃ n : Fin 3, (g^(n:ℕ)) 0 = i := by decide

theorem tripleBlock_ternary_ambient_dual_uniform (hs : Nat.card (blockSystem U B) = 3) :
    SubrepresentationsGeneratedByAtMost
      (wreathCoordinateRepresentation (tripleBlockSignWreath U hB hsize) quartetTernaryRepresentation).dual 1 := by
  classical
  let : Fintype (blockSystem U B) := Fintype.ofFinite _
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let T := inducedGroup U (blockSystem U B)
  have hdiv := (stabilizer T (blockSystem.baseBlock U B)).index_dvd_card
  rw [index_stabilizer_of_transitive,hs] at hdiv
  obtain ⟨q,hq⟩ := exists_prime_orderOf_dvd_card' 3 hdiv
  obtain ⟨g,hg⟩ := tripleBlockSignTop_surjective U hB hsize q
  have hq3 : q^3 = 1 := (orderOf_eq_prime_iff.mp hq).1
  have hqne : q ≠ 1 := (orderOf_eq_prime_iff.mp hq).2
  let e : blockSystem U B ≃ Fin 3 := Finite.equivFinOfCardEq hs
  let f := e.permCongrHom.toMonoidHom.comp T.subtype
  have hf : Function.Injective f := e.permCongrHom.injective.comp Subtype.val_injective
  have hp3 : (f q)^3 = 1 := by rw [← map_pow,hq3,map_one]
  have hpne : f q ≠ 1 := fun h => hqne (hf (h.trans (map_one _).symm))
  refine (cyclic_wreath_scalar_uniform (tripleBlockSignWreath U hB hsize)
    quartetTernaryRepresentation g (e.symm 0) ?_).2
  intro i
  obtain ⟨n,hn⟩ := order_three_cycle_on_three (f q) hp3 hpne (e i)
  refine ⟨n.val,e.injective ?_⟩
  rw [← map_pow] at hn
  change e ((q.val^n.val) (e.symm 0)) = e i at hn
  change (tripleBlockSignWreath U hB hsize g).right = q at hg
  rw [hg]
  have hpow : (q^n.val).val = q.val^n.val := map_pow T.subtype q n.val
  change e ((q^n.val).val (e.symm 0)) = e i
  rwa [hpow]

end Erdos1162
end M1007

section M1016
open Equiv Filter
open scoped BigOperators

namespace Erdos1162

private theorem diagonal_count_ratio_eq_total (n : ℕ) :
    ((fun n : ℕ => Nat.card (Subgroup (Perm (Fin n)))) n:ℝ) / subgroupCountBenchmark n = (fun n : ℕ => subgroupFamilyRatio n (fun _ => True)) n := by
  simp [subgroupFamilyRatio]

theorem retained_width_pointing_budget (s w : ℕ) (D η : ℝ) (hD : 0 ≤ D) (hη : 0 ≤ η)
    (hgap : η < ((w/2:ℕ):ℝ)/4) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ b : ℕ in atTop,
      ((b+s+w).descFactorial (s+w):ℝ)*(D*(2:ℝ)^(η*b))*(fun n : ℕ => Nat.card (Subgroup (Perm (Fin n)))) (b+s) /
          subgroupCountBenchmark (b+s+w) ≤
        K*(2:ℝ)^(-(((((w/2:ℕ):ℝ)/4-η)/2)/2)*b)*(fun n : ℕ => subgroupFamilyRatio n (fun _ => True)) (b+s) := by
  let c : ℝ := ((((w/2:ℕ):ℝ)/4-η)/2)
  have hc : 0 < c := by dsimp [c]; linarith
  obtain ⟨K,hK,hbudget⟩ := strict_width_cold_budget w D η hD hgap
  refine ⟨K*((s+1:ℕ):ℝ)^s,by positivity,?_⟩
  filter_upwards [(tendsto_add_atTop_nat s).eventually hbudget,
    eventually_shifted_pow_le_mul_two_rpow s s hc] with b hb hpoly
  replace hpoly : ((b+s:ℕ):ℝ)^s*(2:ℝ)^(-c*b) ≤ ((s+1:ℕ):ℝ)^s*(2:ℝ)^(-(c/2)*b) := by
    have h := mul_le_mul_of_nonneg_right hpoly (by positivity : (0:ℝ) ≤ (2:ℝ)^(-c*b))
    rwa [mul_assoc,← Real.rpow_add (by norm_num),show c*b/2+-c*b = -(c/2)*b by ring] at h
  have hfactor : ((b+s+w).descFactorial (s+w):ℝ) =
      ((b+s).descFactorial s:ℝ)*((b+s+w).descFactorial w:ℝ) := by
    have h := (Nat.descFactorial_mul_descFactorial (n := b+s+w) (show w ≤ s+w by omega)).symm
    rw [show b+s+w-w = b+s by omega,show s+w-w = s by omega] at h
    exact_mod_cast h
  have hshift : (2:ℝ)^(η*b) ≤ (2:ℝ)^(η*((b+s:ℕ):ℝ)) := by
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.le_add_right b s) hη
  have hdecay : (2:ℝ)^(-c*((b+s:ℕ):ℝ)) ≤ (2:ℝ)^(-c*b) := by
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    exact mul_le_mul_of_nonpos_left (by exact_mod_cast Nat.le_add_right b s) (neg_nonpos.mpr hc.le)
  have hdesc : ((b+s).descFactorial s:ℝ) ≤ ((b+s:ℕ):ℝ)^s := by
    exact_mod_cast Nat.descFactorial_le_pow (b+s) s
  have hb' : ((b+s+w).descFactorial w:ℝ)*(D*(2:ℝ)^(η*((b+s:ℕ):ℝ)))*(fun n : ℕ => Nat.card (Subgroup (Perm (Fin n)))) (b+s) /
        subgroupCountBenchmark (b+s+w) ≤ K*(2:ℝ)^(-c*((b+s:ℕ):ℝ))*(fun n : ℕ => subgroupFamilyRatio n (fun _ => True)) (b+s) := by
    simpa only [c,diagonal_count_ratio_eq_total] using hb
  calc
    _ = ((b+s).descFactorial s:ℝ)*
        (((b+s+w).descFactorial w:ℝ)*(D*(2:ℝ)^(η*b))*(fun n : ℕ => Nat.card (Subgroup (Perm (Fin n)))) (b+s) /
          subgroupCountBenchmark (b+s+w)) := by rw [hfactor]; ring
    _ ≤ ((b+s).descFactorial s:ℝ)*
        (((b+s+w).descFactorial w:ℝ)*(D*(2:ℝ)^(η*((b+s:ℕ):ℝ)))*(fun n : ℕ => Nat.card (Subgroup (Perm (Fin n)))) (b+s) /
          subgroupCountBenchmark (b+s+w)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply div_le_div_of_nonneg_right _ (subgroupCountBenchmark_pos _).le
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hshift hD) (by positivity)) (by positivity)
    _ ≤ ((b+s).descFactorial s:ℝ)*(K*(2:ℝ)^(-c*((b+s:ℕ):ℝ))*(fun n : ℕ => subgroupFamilyRatio n (fun _ => True)) (b+s)) :=
      mul_le_mul_of_nonneg_left hb' (by positivity)
    _ = K*(((b+s).descFactorial s:ℝ)*(2:ℝ)^(-c*((b+s:ℕ):ℝ)))*(fun n : ℕ => subgroupFamilyRatio n (fun _ => True)) (b+s) := by ring
    _ ≤ K*(((b+s:ℕ):ℝ)^s*(2:ℝ)^(-c*b))*(fun n : ℕ => subgroupFamilyRatio n (fun _ => True)) (b+s) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (mul_le_mul hdesc hdecay (by positivity) (by positivity)) hK) (familyRatio_nonneg ..)
    _ ≤ _ := (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpoly hK)
      (familyRatio_nonneg ..)).trans_eq (by dsimp only [c]; ring)

private theorem nine_diagonal_ternary_power_le (b : ℕ) :
    (3:ℝ)^(b/3) ≤ (2:ℝ)^((8/15:ℝ)*b) := by
  have h : (3^(b/3):ℕ)^3 ≤ 3^b := by
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  simpa only [Nat.cast_pow,Nat.cast_ofNat] using natCast_le_two_rpow_eight_fifteenths_mul_of_pow_three_le h

private theorem card_nine_diagonal_quotient_comparison (b : ℕ)
    (U : Subgroup (Perm (Fin 9))) (V₃ : Subgroup (Perm (Fin 3)))
    (V₅ : Subgroup (Perm (Fin 5))) (D : ℕ)
    (hcomp : ∀ J : Subgroup (Perm (Fin b)), Nat.card (OrbitQuotientMap J U) ≤
      D*(3^(b/3)*Nat.card (OrbitQuotientMap J V₃)+Nat.card (OrbitQuotientMap J V₅))) :
    Nat.card {H : Subgroup (Perm (Fin (b+9))) // ∃ u, InducesLocalAction H u U} ≤
      (b+9).descFactorial 9*(D*(3^(b/3)*(fun n : ℕ => Nat.card (Subgroup (Perm (Fin n)))) (b+3)+(fun n : ℕ => Nat.card (Subgroup (Perm (Fin n)))) (b+5))) := by
  classical
  apply (card_subgroups_with_local_action_le_sum b 9 U).trans
  apply Nat.mul_le_mul_left
  apply (Finset.sum_le_sum (fun J _ => hcomp J)).trans
  rw [← Finset.mul_sum,Finset.sum_add_distrib,← Finset.mul_sum]
  exact Nat.mul_le_mul_left D (Nat.add_le_add
    (Nat.mul_le_mul_left _ (by simpa using orbitQuotientMap_tail_le b 3 0 0 V₃))
    (by simpa using orbitQuotientMap_tail_le b 5 0 0 V₅))

theorem nine_diagonal_quotient_comparison_deletion
    (U : Subgroup (Perm (Fin 9))) (V₃ : Subgroup (Perm (Fin 3)))
    (V₅ : Subgroup (Perm (Fin 5))) (D : ℕ)
    (hcomp : ∀ (b : ℕ) (J : Subgroup (Perm (Fin b))), Nat.card (OrbitQuotientMap J U) ≤
      D*(3^(b/3)*Nat.card (OrbitQuotientMap J V₃)+Nat.card (OrbitQuotientMap J V₅))) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ b : ℕ in atTop,
      subgroupFamilyRatio (b+9) (fun H => ∃ u, InducesLocalAction H u U) ≤
        K*(2:ℝ)^(-(1/64:ℝ)*b)*((fun n : ℕ => subgroupFamilyRatio n (fun _ => True)) (b+3)+(fun n : ℕ => subgroupFamilyRatio n (fun _ => True)) (b+5)) := by
  obtain ⟨A,hA,hcharged⟩ := retained_width_pointing_budget 3 6 D (8/15)
    (by positivity) (by norm_num) (by norm_num)
  obtain ⟨B,hB,huncharged⟩ := retained_width_pointing_budget 5 4 D 0
    (by positivity) (by norm_num) (by norm_num)
  refine ⟨A+B,add_nonneg hA hB,?_⟩
  filter_upwards [hcharged,huncharged] with b ha hb
  have hexp (r : ℝ) (hr : 1/64 ≤ r) :
      (2:ℝ)^(-r*b) ≤ (2:ℝ)^(-(1/64:ℝ)*b) := by
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    exact mul_le_mul_of_nonneg_right (neg_le_neg hr) (Nat.cast_nonneg _)
  have ha' : ((b+9).descFactorial 9:ℝ)*((D:ℝ)*(3:ℝ)^(b/3)*(fun n : ℕ => Nat.card (Subgroup (Perm (Fin n)))) (b+3)) /
      subgroupCountBenchmark (b+9) ≤ A*(2:ℝ)^(-(1/64:ℝ)*b)*(fun n : ℕ => subgroupFamilyRatio n (fun _ => True)) (b+3) := by
    calc
      _ ≤ ((b+9).descFactorial 9:ℝ)*((D:ℝ)*(2:ℝ)^((8/15:ℝ)*b)*(fun n : ℕ => Nat.card (Subgroup (Perm (Fin n)))) (b+3)) /
          subgroupCountBenchmark (b+9) := by
        apply div_le_div_of_nonneg_right _ (subgroupCountBenchmark_pos _).le
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (nine_diagonal_ternary_power_le b) (by positivity))
          (by positivity)) (by positivity)
      _ ≤ A*(2:ℝ)^(-(13/240:ℝ)*b)*(fun n : ℕ => subgroupFamilyRatio n (fun _ => True)) (b+3) := by
        simpa only [show b+3+6 = b+9 by omega,show (3+6:ℕ)=9 by decide,
          show (((((6/2:ℕ):ℝ)/4-8/15)/2)/2) = 13/240 by norm_num,mul_assoc] using ha
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (hexp (13/240) (by norm_num)) hA) (familyRatio_nonneg ..)
  have hb' : ((b+9).descFactorial 9:ℝ)*((D:ℝ)*(fun n : ℕ => Nat.card (Subgroup (Perm (Fin n)))) (b+5)) /
      subgroupCountBenchmark (b+9) ≤ B*(2:ℝ)^(-(1/64:ℝ)*b)*(fun n : ℕ => subgroupFamilyRatio n (fun _ => True)) (b+5) := by
    have hb'' : ((b+9).descFactorial 9:ℝ)*((D:ℝ)*(fun n : ℕ => Nat.card (Subgroup (Perm (Fin n)))) (b+5)) /
        subgroupCountBenchmark (b+9) ≤ B*(2:ℝ)^(-(1/8:ℝ)*b)*(fun n : ℕ => subgroupFamilyRatio n (fun _ => True)) (b+5) := by
      simpa only [show b+5+4 = b+9 by omega,show (5+4:ℕ)=9 by decide,zero_mul,Real.rpow_zero,mul_one,
        show (((((4/2:ℕ):ℝ)/4-0)/2)/2) = 1/8 by norm_num,mul_assoc] using hb
    exact hb''.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (hexp (1/8) (by norm_num)) hB) (familyRatio_nonneg ..))
  have hcount := card_nine_diagonal_quotient_comparison b U V₃ V₅ D (hcomp b)
  rw [subgroupFamilyRatio]
  apply (div_le_div_of_nonneg_right (Nat.cast_le.mpr hcount) (subgroupCountBenchmark_pos _).le).trans
  push_cast
  rw [mul_add,mul_add,add_div]
  apply (add_le_add (by simpa only [mul_assoc] using ha') hb').trans
  have hcoef (t : ℝ) (ht : t ≤ A+B) (m : ℕ) :
      t*(2:ℝ)^(-(1/64:ℝ)*b)*(fun n : ℕ => subgroupFamilyRatio n (fun _ => True)) m ≤ (A+B)*(2:ℝ)^(-(1/64:ℝ)*b)*(fun n : ℕ => subgroupFamilyRatio n (fun _ => True)) m :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ht (by positivity)) (familyRatio_nonneg ..)
  calc
    _ ≤ (A+B)*(2:ℝ)^(-(1/64:ℝ)*b)*(fun n : ℕ => subgroupFamilyRatio n (fun _ => True)) (b+3)+
        (A+B)*(2:ℝ)^(-(1/64:ℝ)*b)*(fun n : ℕ => subgroupFamilyRatio n (fun _ => True)) (b+5) := by
      simpa only [mul_assoc] using add_le_add (hcoef A (le_add_of_nonneg_right hB) (b+3))
        (hcoef B (le_add_of_nonneg_left hA) (b+5))
    _ = (A+B)*(2:ℝ)^(-(1/64:ℝ)*b)*((fun n : ℕ => subgroupFamilyRatio n (fun _ => True)) (b+3)+(fun n : ℕ => subgroupFamilyRatio n (fun _ => True)) (b+5)) := by ring

theorem nine_diagonal_quotient_comparison_forward_row
    (U : Subgroup (Perm (Fin 9))) (V₃ : Subgroup (Perm (Fin 3)))
    (V₅ : Subgroup (Perm (Fin 5))) (D : ℕ)
    (hcomp : ∀ (b : ℕ) (J : Subgroup (Perm (Fin b))), Nat.card (OrbitQuotientMap J U) ≤
      D*(3^(b/3)*Nat.card (OrbitQuotientMap J V₃)+Nat.card (OrbitQuotientMap J V₅))) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop,
      subgroupFamilyRatio n (fun H => ∃ u, InducesLocalAction H u U) ≤
        K*(2:ℝ)^(-(1/256:ℝ)*n)/n * ∑ m ∈ Finset.range n, (fun n : ℕ => subgroupFamilyRatio n (fun _ => True)) m := by
  obtain ⟨K,hK,hrow⟩ := nine_diagonal_quotient_comparison_deletion U V₃ V₅ D hcomp
  refine ⟨K,hK,?_⟩
  filter_upwards [(tendsto_sub_atTop_nat 9).eventually hrow, eventually_ge_atTop 18,
    eventually_shifted_pow_le_mul_two_rpow 0 1 (c := 1/128) (by norm_num)]
    with n hn hnge hdecay
  replace hdecay : ((n+0:ℕ):ℝ)^1*(2:ℝ)^(-(1/128:ℝ)*n) ≤
      ((0+1:ℕ):ℝ)^1*(2:ℝ)^(-((1/128:ℝ)/2)*n) := by
    have h := mul_le_mul_of_nonneg_right hdecay (by positivity : (0:ℝ) ≤ (2:ℝ)^(-(1/128:ℝ)*n))
    rwa [mul_assoc,← Real.rpow_add (by norm_num),
      show (1/128:ℝ)*n/2+-(1/128)*n = -((1/128)/2)*n by ring] at h
  let b := n-9
  have hnb : b+9 = n := by dsimp [b]; omega
  have hpos : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hs : (fun n : ℕ => subgroupFamilyRatio n (fun _ => True)) (b+3)+(fun n : ℕ => subgroupFamilyRatio n (fun _ => True)) (b+5) ≤ ∑ m ∈ Finset.range n, (fun n : ℕ => subgroupFamilyRatio n (fun _ => True)) m := by
    have hsubset : ({b+3,b+5} : Finset ℕ) ⊆ Finset.range n := by
      intro m hm
      simp only [Finset.mem_insert,Finset.mem_singleton,Finset.mem_range] at hm ⊢
      rcases hm with rfl | rfl <;> omega
    have hp := Finset.sum_le_sum_of_subset_of_nonneg hsubset (f := (fun n : ℕ => subgroupFamilyRatio n (fun _ => True)))
      (fun m _ _ => familyRatio_nonneg m _)
    simpa only [Finset.sum_pair (by omega : b+3 ≠ b+5)] using hp
  have hexp : (2:ℝ)^(-(1/64:ℝ)*b) ≤ (2:ℝ)^(-(1/128:ℝ)*n) := by
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    have hnb₂ : (n:ℝ) ≤ 2*(b:ℝ) := by exact_mod_cast (show n ≤ 2*b by omega)
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hrate : (2:ℝ)^(-(1/128:ℝ)*n) ≤ (2:ℝ)^(-(1/256:ℝ)*n)/n := by
    apply (le_div_iff₀ hpos).mpr
    rw [mul_comm]
    norm_num at hdecay ⊢
    exact hdecay
  change subgroupFamilyRatio (b+9) (fun H => ∃ u, InducesLocalAction H u U) ≤ _ at hn
  rw [hnb] at hn
  apply hn.trans
  rw [mul_div_assoc]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (hexp.trans hrate) hK) hs
    (add_nonneg (familyRatio_nonneg ..) (familyRatio_nonneg ..)) (by positivity)

theorem nine_diagonal_quotient_comparison_family_forward_row
    (P : Subgroup (Perm (Fin 9)) → Prop)
    (hcomp : ∀ U, P U → ∃ (V₃ : Subgroup (Perm (Fin 3))) (V₅ : Subgroup (Perm (Fin 5))) (D : ℕ),
      ∀ (b : ℕ) (J : Subgroup (Perm (Fin b))), Nat.card (OrbitQuotientMap J U) ≤
        D*(3^(b/3)*Nat.card (OrbitQuotientMap J V₃)+Nat.card (OrbitQuotientMap J V₅))) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop,
      subgroupFamilyRatio n (fun H => ∃ U, P U ∧ ∃ u, InducesLocalAction H u U) ≤
        K*(2:ℝ)^(-(1/256:ℝ)*n)/n * ∑ m ∈ Finset.range n, (fun n : ℕ => subgroupFamilyRatio n (fun _ => True)) m := by
  classical
  let T := {U : Subgroup (Perm (Fin 9)) // P U}
  let : Fintype T := Fintype.ofFinite _
  choose V₃ V₅ D hcomp using fun U : T => hcomp U.val U.property
  choose K hK hrow using fun U : T =>
    nine_diagonal_quotient_comparison_forward_row U.val (V₃ U) (V₅ U) (D U) (hcomp U)
  refine ⟨∑ U, K U,Finset.sum_nonneg (fun U _ => hK U),?_⟩
  filter_upwards [Filter.eventually_all.mpr hrow] with n hn
  let Src := {H : Subgroup (Perm (Fin n)) // ∃ U, P U ∧ ∃ u, InducesLocalAction H u U}
  let Rows (U : T) := {H : Subgroup (Perm (Fin n)) // ∃ u, InducesLocalAction H u U.val}
  let mark (H : Src) : Σ U : T, Rows U :=
    ⟨⟨H.property.choose,H.property.choose_spec.1⟩,H.val,H.property.choose_spec.2⟩
  have hi : Function.Injective mark := fun H J h =>
    Subtype.ext (congrArg (fun x : Σ U : T, Rows U => x.2.val) h)
  have hcount := Nat.card_le_card_of_injective mark hi
  rw [Nat.card_sigma] at hcount
  have hreal : (Nat.card Src:ℝ) ≤ ∑ U, (Nat.card (Rows U):ℝ) := by exact_mod_cast hcount
  rw [subgroupFamilyRatio]
  apply (div_le_div_of_nonneg_right hreal (subgroupCountBenchmark_pos n).le).trans
  rw [Finset.sum_div]
  simp only [subgroupFamilyRatio] at hn
  apply (Finset.sum_le_sum (fun U _ => hn U)).trans_eq
  rw [← Finset.sum_mul,← Finset.sum_div,← Finset.sum_mul]
  rfl

end Erdos1162
end M1016

section M1017
open MulAction
open scoped BigOperators

namespace Erdos1162

open WreathProduct

variable {R Q I : Type*} [Group R] [Group Q] [MulAction Q I]
  (ρ : R →* WreathProduct ℤˣ Q I)

def HasMixedTernarySigns : Prop :=
  ∃ g : R, (ρ g).right = 1 ∧ ∃ i j : I, (ρ g).left i ≠ (ρ g).left j

private theorem finThree_bool_exception : ∀ f : Fin 3 → Bool,
    (∃ i j, f i ≠ f j) → ∃ i, ∀ j, j ≠ i → f i ≠ f j := by decide

private theorem scalar_eq_one_or_neg_one (u : ℤˣ) :
    (quartetTernaryScalar u).val = 1 ∨ (quartetTernaryScalar u).val = -1 := by
  rcases Int.units_eq_one_or u with h | h
  · exact Or.inl (h ▸ rfl)
  · exact Or.inr (h ▸ rfl)

private theorem ternary_scalar_injective : Function.Injective (fun u : ℤˣ => (quartetTernaryScalar u).val) := by
  intro u v he
  rcases Int.units_eq_one_or u with hu | hu <;> rcases Int.units_eq_one_or v with hv | hv
  · exact hu.trans hv.symm
  · rw [hu,hv] at he
    exact ((by decide : (1 : ZMod 3) ≠ -1) he).elim
  · rw [hu,hv] at he
    exact ((by decide : (-1 : ZMod 3) ≠ 1) he).elim
  · exact hu.trans hv.symm

private theorem ternaryScalar_square (u : ℤˣ) :
    (quartetTernaryScalar u).val*(quartetTernaryScalar u).val = 1 := by
  rcases scalar_eq_one_or_neg_one u with h | h <;> rw [h] <;> simp

private theorem ternaryScalar_mul_of_ne {u v : ℤˣ} (h : u ≠ v) :
    (quartetTernaryScalar u).val*(quartetTernaryScalar v).val = -1 := by
  rcases scalar_eq_one_or_neg_one u with hu | hu <;> rcases scalar_eq_one_or_neg_one v with hv | hv
  · exact (h (ternary_scalar_injective (hu.trans hv.symm))).elim
  · simp [hu,hv]
  · simp [hu,hv]
  · exact (h (ternary_scalar_injective (hu.trans hv.symm))).elim

private theorem exists_ternary_exception [Finite I] (hI : Nat.card I = 3)
    (s : I → ℤˣ) (hmix : ∃ i j, s i ≠ s j) : ∃ i, ∀ j, j ≠ i → s i ≠ s j := by
  classical
  let e : I ≃ Fin 3 := Finite.equivFinOfCardEq hI
  let b (i : Fin 3) := decide (s (e.symm i) = 1)
  have hb (i j : Fin 3) : b i = b j ↔ s (e.symm i) = s (e.symm j) := by
    rcases Int.units_eq_one_or (s (e.symm i)) with hi | hi <;>
      rcases Int.units_eq_one_or (s (e.symm j)) with hj | hj <;>
      simp [b,hi,hj,show (-1 : ℤˣ) ≠ 1 by decide,show (1 : ℤˣ) ≠ -1 by decide]
  obtain ⟨i,j,hij⟩ := hmix
  have hne : b (e i) ≠ b (e j) := fun h => hij (by simpa only [e.symm_apply_apply] using (hb _ _).mp h)
  obtain ⟨k,hk⟩ := finThree_bool_exception b ⟨e i,e j,hne⟩
  refine ⟨e.symm k,fun t ht he => hk (e t) (fun h => ht (e.injective (h.trans (e.apply_symm_apply k).symm))) ?_⟩
  apply (hb _ _).mpr
  simpa only [e.symm_apply_apply] using he

theorem mixed_ternary_sign_submodule_eq_top [Fintype I] (hI : Nat.card I = 3)
    (htrans : ∀ i j : I, ∃ g : R, (ρ g).right • i = j) (hmix : HasMixedTernarySigns ρ)
    (S : Submodule (ZMod 3) (I → ZMod 3))
    (hS : ∀ (g : R) (v : I → ZMod 3), v ∈ S →
      wreathCoordinateRepresentation ρ quartetTernaryRepresentation g v ∈ S)
    (v : I → ZMod 3) (hv : v ∈ S) (hvne : v ≠ 0) : S = ⊤ := by
  classical
  let θ := wreathCoordinateRepresentation ρ quartetTernaryRepresentation
  obtain ⟨g,hg,hgdiff⟩ := hmix
  obtain ⟨i,hi⟩ := exists_ternary_exception hI (ρ g).left hgdiff
  obtain ⟨j,hj⟩ : ∃ j, v j ≠ 0 := by
    by_contra h
    exact hvne (funext fun j => not_not.mp (fun hj => h ⟨j,hj⟩))
  obtain ⟨a,ha⟩ := htrans j i
  let w := θ a v
  have hw : w ∈ S := hS a v hv
  have hwne : w i ≠ 0 := by
    have hsrc : (ρ a).right⁻¹ • i = j := by rw [← ha,inv_smul_smul]
    change ((quartetTernaryScalar ((ρ a).left i)).val * v ((ρ a).right⁻¹ • i)) ≠ 0
    rw [hsrc]
    exact mul_ne_zero (Units.ne_zero _) hj
  let c := (quartetTernaryScalar ((ρ g).left i)).val
  have hproj : Pi.single i ((2 : ZMod 3)*w i) ∈ S := by
    have he : w+c • θ g w = Pi.single i ((2 : ZMod 3)*w i) := by
      funext t
      have hcoord : θ g w t = (quartetTernaryScalar ((ρ g).left t)).val*w t := by
        change quartetTernaryRepresentation ((ρ g).left t) (w ((ρ g).right⁻¹ • t)) = _
        rw [hg,inv_one,one_smul,quartetTernaryRepresentation_apply]
      change w t+c*(θ g w t) = (Pi.single i ((2 : ZMod 3)*w i) : I → ZMod 3) t
      rw [hcoord,← mul_assoc]
      by_cases ht : t = i
      · subst t
        rw [Pi.single_eq_same]
        change w i+((quartetTernaryScalar ((ρ g).left i)).val*
          (quartetTernaryScalar ((ρ g).left i)).val)*w i = 2*w i
        rw [ternaryScalar_square,one_mul]
        ring
      · rw [Pi.single_eq_of_ne ht]
        change w t+((quartetTernaryScalar ((ρ g).left i)).val*
          (quartetTernaryScalar ((ρ g).left t)).val)*w t = 0
        rw [ternaryScalar_mul_of_ne (hi t ht),neg_one_mul,add_neg_cancel]
    rw [← he]
    exact S.add_mem hw (S.smul_mem c (hS g w hw))
  have hcoord (t : I) (z : ZMod 3) : Pi.single t z ∈ S := by
    obtain ⟨b,hb⟩ := htrans i t
    let d := (quartetTernaryScalar ((ρ b).left t)).val*((2 : ZMod 3)*w i)
    have hd : d ≠ 0 := mul_ne_zero (Units.ne_zero _) (mul_ne_zero (by decide) hwne)
    have hs := hS b _ hproj
    rw [wreathCoordinateRepresentation_single,hb,quartetTernaryRepresentation_apply] at hs
    change Pi.single t d ∈ S at hs
    have hsm : (z/d) • Pi.single t d = Pi.single t z := by
      funext u
      by_cases hu : u = t
      · subst u
        change (z/d)*(Pi.single t d : I → ZMod 3) t = (Pi.single t z : I → ZMod 3) t
        rw [Pi.single_eq_same,Pi.single_eq_same,div_mul_cancel₀ _ hd]
      · change (z/d)*(Pi.single t d : I → ZMod 3) u = (Pi.single t z : I → ZMod 3) u
        rw [Pi.single_eq_of_ne hu,Pi.single_eq_of_ne hu,mul_zero]
    rw [← hsm]
    exact S.smul_mem (z/d) hs
  apply eq_top_iff.mpr
  intro z _
  have hsum : (∑ t : I, Pi.single t (z t)) = z := by
    funext t
    rw [Finset.sum_apply]
    rw [Finset.sum_eq_single t]
    · exact Pi.single_eq_same _ _
    · intro u _ hu
      exact Pi.single_eq_of_ne hu.symm _
    · simp
  rw [← hsum]
  exact S.sum_mem fun t _ => hcoord t (z t)

theorem ternary_sign_wreath_eq_one_of_coordinate_action [FaithfulSMul Q I]
    (a : R) (ha : ∀ v : I → ZMod 3, wreathCoordinateRepresentation ρ quartetTernaryRepresentation a v = v) :
    ρ a = 1 := by
  classical
  have hs (i : I) : Pi.single ((ρ a).right • i) (quartetTernaryScalar ((ρ a).left ((ρ a).right • i))).val =
      (Pi.single i 1 : I → ZMod 3) := by
    simpa only [wreathCoordinateRepresentation_single,quartetTernaryRepresentation_apply,mul_one]
      using ha (Pi.single i 1)
  have ht (i : I) : (ρ a).right • i = i := by
    by_contra h
    have he := congrFun (hs i) ((ρ a).right • i)
    rw [Pi.single_eq_same,Pi.single_eq_of_ne h] at he
    exact (Units.ne_zero _) he
  have hright : (ρ a).right = 1 := eq_of_smul_eq_smul fun i => (ht i).trans (one_smul _ i).symm
  apply SemidirectProduct.ext
  · funext i
    have he := congrFun (hs i) i
    rw [ht i,Pi.single_eq_same,Pi.single_eq_same] at he
    exact ternary_scalar_injective he
  · exact hright

end Erdos1162
end M1017

section M1022
open Equiv Filter
open scoped BigOperators

namespace Erdos1162

private theorem nine_count_ratio_eq_total (n : ℕ) :
    ((fun n : ℕ => Nat.card (Subgroup (Perm (Fin n)))) n:ℝ) / subgroupCountBenchmark n = (fun n : ℕ => subgroupFamilyRatio n (fun _ => True)) n := by
  simp [subgroupFamilyRatio]

private theorem nine_mixed_ternary_power_le (b : ℕ) :
    (3:ℝ)^(b/3) ≤ (2:ℝ)^((8/15:ℝ)*b) := by
  have h : (3^(b/3):ℕ)^3 ≤ 3^b := by
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  simpa only [Nat.cast_pow,Nat.cast_ofNat] using natCast_le_two_rpow_eight_fifteenths_mul_of_pow_three_le h

private theorem card_nine_additive_quotient_comparison (b : ℕ)
    (U : Subgroup (Perm (Fin 9))) (V : Subgroup (Perm (Fin 6))) (D : ℕ)
    (hcomp : ∀ J : Subgroup (Perm (Fin b)), Nat.card (OrbitQuotientMap J U) ≤
      Nat.card (OrbitQuotientMap J V)+D*3^(b/3)) :
    Nat.card {H : Subgroup (Perm (Fin (b+9))) // ∃ u, InducesLocalAction H u U} ≤
      (b+9).descFactorial 9 * (D*3^(b/3)*(fun n : ℕ => Nat.card (Subgroup (Perm (Fin n)))) b+(fun n : ℕ => Nat.card (Subgroup (Perm (Fin n)))) (b+6)) := by
  classical
  apply (card_subgroups_with_local_action_le_sum b 9 U).trans
  apply Nat.mul_le_mul_left
  apply (Finset.sum_le_sum (fun J _ => (hcomp J).trans_eq (add_comm _ _))).trans
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ← Nat.card_eq_fintype_card]
  simp only [Nat.cast_id]
  rw [mul_comm ((fun n : ℕ => Nat.card (Subgroup (Perm (Fin n)))) b) (D*3^(b/3))]
  exact Nat.add_le_add_left (by simpa using orbitQuotientMap_tail_le b 6 0 0 V) _

private theorem nine_affine_pointing_budget (D : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ b : ℕ in atTop,
      ((b+9).descFactorial 9:ℝ)*((D:ℝ)*(3:ℝ)^(b/3))*(fun n : ℕ => Nat.card (Subgroup (Perm (Fin n)))) b /
          subgroupCountBenchmark (b+9) ≤ K*(2:ℝ)^(-(1/16:ℝ)*b)*(fun n : ℕ => subgroupFamilyRatio n (fun _ => True)) b := by
  obtain ⟨K,hK,hbudget⟩ := strict_width_cold_budget 9 D (8/15) (Nat.cast_nonneg D) (by norm_num)
  refine ⟨K,hK,?_⟩
  filter_upwards [hbudget] with b hb
  calc
    _ ≤ ((b+9).descFactorial 9:ℝ)*((D:ℝ)*(2:ℝ)^((8/15:ℝ)*b))*(fun n : ℕ => Nat.card (Subgroup (Perm (Fin n)))) b /
        subgroupCountBenchmark (b+9) := by
      apply div_le_div_of_nonneg_right _ (subgroupCountBenchmark_pos _).le
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (nine_mixed_ternary_power_le b)
          (Nat.cast_nonneg _)) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
    _ ≤ K*(2:ℝ)^(-(7/30:ℝ)*b)*(fun n : ℕ => subgroupFamilyRatio n (fun _ => True)) b := by
      rw [← nine_count_ratio_eq_total]
      norm_num at hb ⊢
      exact hb
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (familyRatio_nonneg ..)
      apply mul_le_mul_of_nonneg_left _ hK
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      linarith [Nat.cast_nonneg (α := ℝ) b]

private theorem nine_comparator_pointing_budget :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ b : ℕ in atTop,
      ((b+9).descFactorial 9:ℝ)*(fun n : ℕ => Nat.card (Subgroup (Perm (Fin n)))) (b+6) /
          subgroupCountBenchmark (b+9) ≤ K*(2:ℝ)^(-(1/16:ℝ)*b)*(fun n : ℕ => subgroupFamilyRatio n (fun _ => True)) (b+6) := by
  obtain ⟨K,hK,hbudget⟩ := strict_width_cold_budget 3 1 0 (by norm_num) (by norm_num)
  refine ⟨K*(7:ℝ)^6,by positivity,?_⟩
  filter_upwards [(tendsto_add_atTop_nat 6).eventually hbudget,
    eventually_shifted_pow_le_mul_two_rpow 6 6 (c := 1/8) (by norm_num)] with b hb hp
  replace hp : ((b+6:ℕ):ℝ)^6*(2:ℝ)^(-(1/8:ℝ)*b) ≤ ((6+1:ℕ):ℝ)^6*(2:ℝ)^(-((1/8:ℝ)/2)*b) := by
    have h := mul_le_mul_of_nonneg_right hp (by positivity : (0:ℝ) ≤ (2:ℝ)^(-(1/8:ℝ)*b))
    rwa [mul_assoc,← Real.rpow_add (by norm_num),
      show (1/8:ℝ)*b/2+-(1/8)*b = -((1/8)/2)*b by ring] at h
  have hfactor : ((b+9).descFactorial 9:ℝ) =
      ((b+6).descFactorial 6:ℝ)*((b+9).descFactorial 3:ℝ) := by
    have h := (Nat.descFactorial_mul_descFactorial (n := b+9) (show 3 ≤ 9 by decide)).symm
    rw [show b+9-3=b+6 by omega, show (9:ℕ)-3=6 by decide] at h
    exact_mod_cast h
  have hsmall : ((b+9).descFactorial 3:ℝ)*(fun n : ℕ => Nat.card (Subgroup (Perm (Fin n)))) (b+6) /
      subgroupCountBenchmark (b+9) ≤ K*(2:ℝ)^(-(1/8:ℝ)*((b+6:ℕ):ℝ))*(fun n : ℕ => subgroupFamilyRatio n (fun _ => True)) (b+6) := by
    rw [← nine_count_ratio_eq_total]
    rw [show b+6+3=b+9 by omega] at hb
    norm_num at hb ⊢
    exact hb
  have hexp : (2:ℝ)^(-(1/8:ℝ)*((b+6:ℕ):ℝ)) ≤ (2:ℝ)^(-(1/8:ℝ)*b) := by
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    push_cast
    linarith
  have hdesc : ((b+6).descFactorial 6:ℝ) ≤ ((b+6:ℕ):ℝ)^6 := by
    exact_mod_cast Nat.descFactorial_le_pow (b+6) 6
  calc
    _ = ((b+6).descFactorial 6:ℝ)*
        (((b+9).descFactorial 3:ℝ)*(fun n : ℕ => Nat.card (Subgroup (Perm (Fin n)))) (b+6)/subgroupCountBenchmark (b+9)) := by
      rw [hfactor]
      ring
    _ ≤ ((b+6).descFactorial 6:ℝ)*
        (K*(2:ℝ)^(-(1/8:ℝ)*((b+6:ℕ):ℝ))*(fun n : ℕ => subgroupFamilyRatio n (fun _ => True)) (b+6)) :=
      mul_le_mul_of_nonneg_left hsmall (by positivity)
    _ ≤ K*(((b+6:ℕ):ℝ)^6*(2:ℝ)^(-(1/8:ℝ)*b))*(fun n : ℕ => subgroupFamilyRatio n (fun _ => True)) (b+6) := by
      rw [show ((b+6).descFactorial 6:ℝ)*
        (K*(2:ℝ)^(-(1/8:ℝ)*((b+6:ℕ):ℝ))*(fun n : ℕ => subgroupFamilyRatio n (fun _ => True)) (b+6)) =
        K*(((b+6).descFactorial 6:ℝ)*(2:ℝ)^(-(1/8:ℝ)*((b+6:ℕ):ℝ)))*(fun n : ℕ => subgroupFamilyRatio n (fun _ => True)) (b+6) by ring]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (mul_le_mul hdesc hexp (by positivity) (by positivity)) hK) (familyRatio_nonneg ..)
    _ ≤ _ := by
      have hp' : ((b+6:ℕ):ℝ)^6*(2:ℝ)^(-(1/8:ℝ)*b) ≤
          (7:ℝ)^6*(2:ℝ)^(-(1/16:ℝ)*b) := by
        simpa only [Nat.reduceAdd, Nat.cast_ofNat, show (1/8:ℝ)/2=1/16 by norm_num] using hp
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp' hK)
        (familyRatio_nonneg ..)).trans_eq (by ring)

theorem nine_additive_quotient_comparison_deletion
    (U : Subgroup (Perm (Fin 9))) (V : Subgroup (Perm (Fin 6))) (D : ℕ)
    (hcomp : ∀ (b : ℕ) (J : Subgroup (Perm (Fin b))), Nat.card (OrbitQuotientMap J U) ≤
      Nat.card (OrbitQuotientMap J V)+D*3^(b/3)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ b : ℕ in atTop,
      subgroupFamilyRatio (b+9) (fun H => ∃ u, InducesLocalAction H u U) ≤
        K*(2:ℝ)^(-(1/16:ℝ)*b)*((fun n : ℕ => subgroupFamilyRatio n (fun _ => True)) b+(fun n : ℕ => subgroupFamilyRatio n (fun _ => True)) (b+6)) := by
  obtain ⟨A,hA,hleft⟩ := nine_affine_pointing_budget D
  obtain ⟨B,hB,hright⟩ := nine_comparator_pointing_budget
  refine ⟨A+B,add_nonneg hA hB,?_⟩
  filter_upwards [hleft,hright] with b ha hb
  have hcount := card_nine_additive_quotient_comparison b U V D (hcomp b)
  rw [subgroupFamilyRatio]
  apply (div_le_div_of_nonneg_right (Nat.cast_le.mpr hcount) (subgroupCountBenchmark_pos _).le).trans
  push_cast
  rw [mul_add, add_div]
  have ha' : ((b+9).descFactorial 9:ℝ)*((D:ℝ)*(3:ℝ)^(b/3)*(fun n : ℕ => Nat.card (Subgroup (Perm (Fin n)))) b) /
        subgroupCountBenchmark (b+9) ≤ A*(2:ℝ)^(-(1/16:ℝ)*b)*(fun n : ℕ => subgroupFamilyRatio n (fun _ => True)) b := by
    simpa only [mul_assoc] using ha
  apply (add_le_add ha' hb).trans
  rw [mul_add, add_mul]
  exact add_le_add
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (familyRatio_nonneg ..))
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) (familyRatio_nonneg ..))

theorem nine_additive_quotient_comparison_forward_row
    (U : Subgroup (Perm (Fin 9))) (V : Subgroup (Perm (Fin 6))) (D : ℕ)
    (hcomp : ∀ (b : ℕ) (J : Subgroup (Perm (Fin b))), Nat.card (OrbitQuotientMap J U) ≤
      Nat.card (OrbitQuotientMap J V)+D*3^(b/3)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop,
      subgroupFamilyRatio n (fun H => ∃ u, InducesLocalAction H u U) ≤
        K*(2:ℝ)^(-(1/256:ℝ)*n)/n * ∑ m ∈ Finset.range n, (fun n : ℕ => subgroupFamilyRatio n (fun _ => True)) m := by
  obtain ⟨K,hK,hrow⟩ := nine_additive_quotient_comparison_deletion U V D hcomp
  refine ⟨K,hK,?_⟩
  filter_upwards [(tendsto_sub_atTop_nat 9).eventually hrow, eventually_ge_atTop 18,
    eventually_shifted_pow_le_mul_two_rpow 0 1 (c := 1/128) (by norm_num)]
    with n hn hnge hdecay
  replace hdecay : ((n+0:ℕ):ℝ)^1*(2:ℝ)^(-(1/128:ℝ)*n) ≤
      ((0+1:ℕ):ℝ)^1*(2:ℝ)^(-((1/128:ℝ)/2)*n) := by
    have h := mul_le_mul_of_nonneg_right hdecay (by positivity : (0:ℝ) ≤ (2:ℝ)^(-(1/128:ℝ)*n))
    rwa [mul_assoc,← Real.rpow_add (by norm_num),
      show (1/128:ℝ)*n/2+-(1/128)*n = -((1/128)/2)*n by ring] at h
  let b := n-9
  have hnb : b+9 = n := by dsimp [b]; omega
  have hpos : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hs : (fun n : ℕ => subgroupFamilyRatio n (fun _ => True)) b+(fun n : ℕ => subgroupFamilyRatio n (fun _ => True)) (b+6) ≤ ∑ m ∈ Finset.range n, (fun n : ℕ => subgroupFamilyRatio n (fun _ => True)) m := by
    have hsubset : ({b,b+6} : Finset ℕ) ⊆ Finset.range n := by
      intro m hm
      simp only [Finset.mem_insert,Finset.mem_singleton,Finset.mem_range] at hm ⊢
      rcases hm with rfl | rfl <;> omega
    have hp := Finset.sum_le_sum_of_subset_of_nonneg hsubset (f := (fun n : ℕ => subgroupFamilyRatio n (fun _ => True)))
      (fun m _ _ => familyRatio_nonneg m _)
    simpa only [Finset.sum_pair (by omega : b ≠ b+6)] using hp
  have hexp : (2:ℝ)^(-(1/16:ℝ)*b) ≤ (2:ℝ)^(-(1/128:ℝ)*n) := by
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    have hnb₂ : (n:ℝ) ≤ 2*(b:ℝ) := by exact_mod_cast (show n ≤ 2*b by omega)
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hrate : (2:ℝ)^(-(1/128:ℝ)*n) ≤ (2:ℝ)^(-(1/256:ℝ)*n)/n := by
    apply (le_div_iff₀ hpos).mpr
    rw [mul_comm]
    norm_num at hdecay ⊢
    exact hdecay
  change subgroupFamilyRatio (b+9) (fun H => ∃ u, InducesLocalAction H u U) ≤ _ at hn
  rw [hnb] at hn
  apply hn.trans
  rw [mul_div_assoc]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (hexp.trans hrate) hK) hs
    (add_nonneg (familyRatio_nonneg ..) (familyRatio_nonneg ..)) (by positivity)

theorem nine_additive_quotient_comparison_family_forward_row
    (P : Subgroup (Perm (Fin 9)) → Prop)
    (hcomp : ∀ U, P U → ∃ (V : Subgroup (Perm (Fin 6))) (D : ℕ),
      ∀ (b : ℕ) (J : Subgroup (Perm (Fin b))), Nat.card (OrbitQuotientMap J U) ≤
        Nat.card (OrbitQuotientMap J V)+D*3^(b/3)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop,
      subgroupFamilyRatio n (fun H => ∃ U, P U ∧ ∃ u, InducesLocalAction H u U) ≤
        K*(2:ℝ)^(-(1/256:ℝ)*n)/n * ∑ m ∈ Finset.range n, (fun n : ℕ => subgroupFamilyRatio n (fun _ => True)) m := by
  classical
  let T := {U : Subgroup (Perm (Fin 9)) // P U}
  let : Fintype T := Fintype.ofFinite _
  choose V D hcomp using fun U : T => hcomp U.val U.property
  choose K hK hrow using fun U : T =>
    nine_additive_quotient_comparison_forward_row U.val (V U) (D U) (hcomp U)
  refine ⟨∑ U, K U,Finset.sum_nonneg (fun U _ => hK U),?_⟩
  filter_upwards [Filter.eventually_all.mpr hrow] with n hn
  let Src := {H : Subgroup (Perm (Fin n)) // ∃ U, P U ∧ ∃ u, InducesLocalAction H u U}
  let Rows (U : T) := {H : Subgroup (Perm (Fin n)) // ∃ u, InducesLocalAction H u U.val}
  let mark (H : Src) : Σ U : T, Rows U :=
    ⟨⟨H.property.choose,H.property.choose_spec.1⟩,H.val,H.property.choose_spec.2⟩
  have hi : Function.Injective mark := fun H J h =>
    Subtype.ext (congrArg (fun x : Σ U : T, Rows U => x.2.val) h)
  have hcount := Nat.card_le_card_of_injective mark hi
  rw [Nat.card_sigma] at hcount
  have hreal : (Nat.card Src:ℝ) ≤ ∑ U, (Nat.card (Rows U):ℝ) := by exact_mod_cast hcount
  rw [subgroupFamilyRatio]
  apply (div_le_div_of_nonneg_right hreal (subgroupCountBenchmark_pos n).le).trans
  rw [Finset.sum_div]
  simp only [subgroupFamilyRatio] at hn
  apply (Finset.sum_le_sum (fun U _ => hn U)).trans_eq
  rw [← Finset.sum_mul,← Finset.sum_div,← Finset.sum_mul]
  rfl

end Erdos1162
end M1022

section M1025
open Equiv Filter
open scoped BigOperators

namespace Erdos1162

private theorem nine_ternary_power_le (b : ℕ) :
    (3:ℝ)^(b/3) ≤ (2:ℝ)^((8/15:ℝ)*b) := by
  have h : (3^(b/3):ℕ)^3 ≤ 3^b := by
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  simpa only [Nat.cast_pow,Nat.cast_ofNat] using natCast_le_two_rpow_eight_fifteenths_mul_of_pow_three_le h

private theorem nine_signless_placement_le :
    ∀ᶠ b : ℕ in atTop,
      ((b+9).descFactorial 9:ℝ)*(2:ℝ)^((8/15:ℝ)*b) ≤
        ((b+9).descFactorial 6:ℝ)*(4:ℝ)^3*(2:ℝ)^((2/3:ℝ)*((b+3:ℕ):ℝ)) := by
  filter_upwards [eventually_shifted_pow_le_mul_two_rpow 3 3
    (c := 2/15) (by norm_num)] with b hpoly
  replace hpoly : ((b+3:ℕ):ℝ)^3*(2:ℝ)^(-(2/15:ℝ)*b) ≤
      ((3+1:ℕ):ℝ)^3*(2:ℝ)^(-((2/15:ℝ)/2)*b) := by
    have h := mul_le_mul_of_nonneg_right hpoly (by positivity : (0:ℝ) ≤ (2:ℝ)^(-(2/15:ℝ)*b))
    rwa [mul_assoc,← Real.rpow_add (by norm_num),
      show (2/15:ℝ)*b/2+-(2/15)*b = -((2/15)/2)*b by ring] at h
  have hdesc : ((b+3).descFactorial 3:ℝ) ≤ ((b+3:ℕ):ℝ)^3 := by
    exact_mod_cast Nat.descFactorial_le_pow (b+3) 3
  have hscale : (2:ℝ)^(-((2/15:ℝ)/2)*b) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
      (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (Nat.cast_nonneg b))
  have hplacement : ((b+3).descFactorial 3:ℝ)*(2:ℝ)^(-(2/15:ℝ)*b) ≤ (4:ℝ)^3 := by
    apply (mul_le_mul_of_nonneg_right hdesc (by positivity)).trans
    rw [show (((3+1:ℕ):ℝ)) = 4 by norm_num] at hpoly
    apply hpoly.trans
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hscale (by positivity : 0 ≤ (4:ℝ)^3)
  have hfactor := Nat.descFactorial_mul_descFactorial (n := b+9) (show 6 ≤ 9 by decide)
  rw [show b+9-6 = b+3 by omega, show (9:ℕ)-6 = 3 by decide] at hfactor
  have hshift : (2:ℝ)^((2/3:ℝ)*b) ≤ (2:ℝ)^((2/3:ℝ)*((b+3:ℕ):ℝ)) := by
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.le_add_right b 3) (by positivity)
  have hsplit : (2:ℝ)^((8/15:ℝ)*b) =
      (2:ℝ)^(-(2/15:ℝ)*b)*(2:ℝ)^((2/3:ℝ)*b) := by
    rw [← Real.rpow_add (by norm_num : (0:ℝ) < 2)]
    congr 1
    ring
  calc
    _ = ((b+9).descFactorial 6:ℝ)*
        (((b+3).descFactorial 3:ℝ)*(2:ℝ)^(-(2/15:ℝ)*b))*(2:ℝ)^((2/3:ℝ)*b) := by
      rw [← hfactor,Nat.cast_mul,hsplit]
      ac_rfl
    _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left hplacement (by positivity))
      hshift (by positivity) (by positivity)

theorem nine_signless_quotient_comparison_deletion
    (U : Subgroup (Perm (Fin 9))) (V : Subgroup (Perm (Fin 3))) (D : ℕ)
    (hcomp : ∀ (b : ℕ) (J : Subgroup (Perm (Fin b))),
      Nat.card (OrbitQuotientMap J U) ≤ D*3^(b/3)*Nat.card (OrbitQuotientMap J V)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ b : ℕ in atTop,
      subgroupFamilyRatio (b+9) (fun H => ∃ u, InducesLocalAction H u U) ≤
        K*(2:ℝ)^(-(1/64:ℝ)*b)*(fun n : ℕ => subgroupFamilyRatio n (fun _ => True)) (b+3) := by
  classical
  obtain ⟨K,hK,hbudget⟩ := strict_width_cold_budget 6 ((D:ℝ)*(4:ℝ)^3) (2/3)
    (by positivity) (by norm_num)
  refine ⟨K,hK,?_⟩
  filter_upwards [nine_signless_placement_le, (tendsto_add_atTop_nat 3).eventually hbudget]
    with b hplacement hbudget
  let : Fintype (Subgroup (Perm (Fin b))) := SetLike.instFintype
  have hsum : (∑ J : Subgroup (Perm (Fin b)), Nat.card (OrbitQuotientMap J U)) ≤
      (D*3^(b/3))*(fun n : ℕ => Nat.card (Subgroup (Perm (Fin n)))) (b+3) := by
    apply (Finset.sum_le_sum (fun J _ => hcomp b J)).trans
    rw [← Finset.mul_sum]
    exact Nat.mul_le_mul_left _ (by simpa using orbitQuotientMap_tail_le b 3 0 0 V)
  have hcount := (card_subgroups_with_local_action_le_sum b 9 U).trans
    (Nat.mul_le_mul_left _ hsum)
  have hbudget' : ((b+9).descFactorial 6:ℝ)*((D:ℝ)*(4:ℝ)^3*
        (2:ℝ)^((2/3:ℝ)*((b+3:ℕ):ℝ)))*(fun n : ℕ => Nat.card (Subgroup (Perm (Fin n)))) (b+3) /
        subgroupCountBenchmark (b+9) ≤
      K*(2:ℝ)^(-(1/24:ℝ)*((b+3:ℕ):ℝ))*(fun n : ℕ => subgroupFamilyRatio n (fun _ => True)) (b+3) := by
    simpa only [show b+3+6 = b+9 by omega,
      show ((((6/2:ℕ):ℝ)/4-2/3)/2) = 1/24 by norm_num,subgroupFamilyRatio,
      Nat.card_subtype_true] using hbudget
  have hexp : (2:ℝ)^(-(1/24:ℝ)*((b+3:ℕ):ℝ)) ≤ (2:ℝ)^(-(1/64:ℝ)*b) := by
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    push_cast
    linarith only [Nat.cast_nonneg (α := ℝ) b]
  have hn := subgroupCountBenchmark_pos (b+9)
  rw [subgroupFamilyRatio]
  apply (div_le_div_of_nonneg_right (Nat.cast_le.mpr hcount) hn.le).trans
  push_cast
  calc
    _ ≤ ((b+9).descFactorial 9:ℝ)*((D:ℝ)*(2:ℝ)^((8/15:ℝ)*b)*(fun n : ℕ => Nat.card (Subgroup (Perm (Fin n)))) (b+3)) /
        subgroupCountBenchmark (b+9) := by
      apply div_le_div_of_nonneg_right _ hn.le
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (nine_ternary_power_le b)
          (by positivity)) (by positivity)) (by positivity)
    _ = ((((b+9).descFactorial 9:ℝ)*(2:ℝ)^((8/15:ℝ)*b))*D)*(fun n : ℕ => Nat.card (Subgroup (Perm (Fin n)))) (b+3) /
        subgroupCountBenchmark (b+9) := by congr 1; ac_rfl
    _ ≤ ((((b+9).descFactorial 6:ℝ)*(4:ℝ)^3*(2:ℝ)^((2/3:ℝ)*((b+3:ℕ):ℝ)))*D)*(fun n : ℕ => Nat.card (Subgroup (Perm (Fin n)))) (b+3) /
        subgroupCountBenchmark (b+9) :=
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hplacement (by positivity))
          (by positivity)) hn.le
    _ = ((b+9).descFactorial 6:ℝ)*((D:ℝ)*(4:ℝ)^3*
        (2:ℝ)^((2/3:ℝ)*((b+3:ℕ):ℝ)))*(fun n : ℕ => Nat.card (Subgroup (Perm (Fin n)))) (b+3) /
        subgroupCountBenchmark (b+9) := by congr 1; ac_rfl
    _ ≤ _ := hbudget'.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hexp hK) (familyRatio_nonneg ..))

theorem nine_signless_quotient_comparison_forward_row
    (U : Subgroup (Perm (Fin 9))) (V : Subgroup (Perm (Fin 3))) (D : ℕ)
    (hcomp : ∀ (b : ℕ) (J : Subgroup (Perm (Fin b))),
      Nat.card (OrbitQuotientMap J U) ≤ D*3^(b/3)*Nat.card (OrbitQuotientMap J V)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop,
      subgroupFamilyRatio n (fun H => ∃ u, InducesLocalAction H u U) ≤
        K*(2:ℝ)^(-(1/256:ℝ)*n)/n * ∑ m ∈ Finset.range n, (fun n : ℕ => subgroupFamilyRatio n (fun _ => True)) m := by
  obtain ⟨K,hK,hrow⟩ := nine_signless_quotient_comparison_deletion U V D hcomp
  refine ⟨K,hK,?_⟩
  filter_upwards [(tendsto_sub_atTop_nat 9).eventually hrow, eventually_ge_atTop 18,
    eventually_shifted_pow_le_mul_two_rpow 0 1 (c := 1/128) (by norm_num)]
    with n hn hsize hdecay
  replace hdecay : ((n+0:ℕ):ℝ)^1*(2:ℝ)^(-(1/128:ℝ)*n) ≤
      ((0+1:ℕ):ℝ)^1*(2:ℝ)^(-((1/128:ℝ)/2)*n) := by
    have h := mul_le_mul_of_nonneg_right hdecay (by positivity : (0:ℝ) ≤ (2:ℝ)^(-(1/128:ℝ)*n))
    rwa [mul_assoc,← Real.rpow_add (by norm_num),
      show (1/128:ℝ)*n/2+-(1/128)*n = -((1/128)/2)*n by ring] at h
  let b := n-9
  have hnb : b+9 = n := by dsimp [b]; omega
  have hpos : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hsum : (fun n : ℕ => subgroupFamilyRatio n (fun _ => True)) (b+3) ≤ ∑ m ∈ Finset.range n, (fun n : ℕ => subgroupFamilyRatio n (fun _ => True)) m :=
    Finset.single_le_sum (f := (fun n : ℕ => subgroupFamilyRatio n (fun _ => True))) (fun m _ => familyRatio_nonneg m _)
      (Finset.mem_range.mpr (by omega))
  have hexp : (2:ℝ)^(-(1/64:ℝ)*b) ≤ (2:ℝ)^(-(1/128:ℝ)*n) := by
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    linarith only [show (n:ℝ) ≤ 2*(b:ℝ) by exact_mod_cast (show n ≤ 2*b by omega)]
  have hrate : (2:ℝ)^(-(1/128:ℝ)*n) ≤ (2:ℝ)^(-(1/256:ℝ)*n)/n := by
    apply (le_div_iff₀ hpos).mpr
    rw [mul_comm]
    norm_num at hdecay ⊢
    exact hdecay
  change subgroupFamilyRatio (b+9) (fun H => ∃ u, InducesLocalAction H u U) ≤ _ at hn
  rw [hnb] at hn
  apply hn.trans
  rw [mul_div_assoc]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (hexp.trans hrate) hK) hsum
    (familyRatio_nonneg ..) (by positivity)

theorem nine_signless_quotient_comparison_family_forward_row
    (P : Subgroup (Perm (Fin 9)) → Prop)
    (hcomp : ∀ U, P U → ∃ (V : Subgroup (Perm (Fin 3))) (D : ℕ),
      ∀ (b : ℕ) (J : Subgroup (Perm (Fin b))),
        Nat.card (OrbitQuotientMap J U) ≤ D*3^(b/3)*Nat.card (OrbitQuotientMap J V)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop,
      subgroupFamilyRatio n (fun H => ∃ U, P U ∧ ∃ u, InducesLocalAction H u U) ≤
        K*(2:ℝ)^(-(1/256:ℝ)*n)/n * ∑ m ∈ Finset.range n, (fun n : ℕ => subgroupFamilyRatio n (fun _ => True)) m := by
  classical
  let T := {U : Subgroup (Perm (Fin 9)) // P U}
  let : Fintype T := Fintype.ofFinite _
  choose V D hcomp using fun U : T => hcomp U.val U.property
  choose K hK hrow using fun U : T =>
    nine_signless_quotient_comparison_forward_row U.val (V U) (D U) (hcomp U)
  refine ⟨∑ U, K U,Finset.sum_nonneg (fun U _ => hK U),?_⟩
  filter_upwards [Filter.eventually_all.mpr hrow] with n hn
  let Src := {H : Subgroup (Perm (Fin n)) // ∃ U, P U ∧ ∃ u, InducesLocalAction H u U}
  let Rows (U : T) := {H : Subgroup (Perm (Fin n)) // ∃ u, InducesLocalAction H u U.val}
  let mark (H : Src) : Σ U : T, Rows U :=
    ⟨⟨H.property.choose,H.property.choose_spec.1⟩,H.val,H.property.choose_spec.2⟩
  have hi : Function.Injective mark := fun _ _ h =>
    Subtype.ext (congrArg (fun x : Σ U : T, Rows U => x.2.val) h)
  have hcount := Nat.card_le_card_of_injective mark hi
  rw [Nat.card_sigma] at hcount
  have hreal : (Nat.card Src:ℝ) ≤ ∑ U, (Nat.card (Rows U):ℝ) := by exact_mod_cast hcount
  rw [subgroupFamilyRatio]
  apply (div_le_div_of_nonneg_right hreal (subgroupCountBenchmark_pos n).le).trans
  rw [Finset.sum_div]
  simp only [subgroupFamilyRatio] at hn
  apply (Finset.sum_le_sum (fun U _ => hn U)).trans_eq
  rw [← Finset.sum_mul,← Finset.sum_div,← Finset.sum_mul]
  rfl

end Erdos1162
end M1025

section M1047
open Equiv MulAction
open scoped Pointwise

namespace Erdos1162

open WreathProduct

theorem two_block_perm_eq_one_or_swap :
    ∀ p : Perm (Fin 2), p = 1 ∨ p = Equiv.swap 0 1 := by decide

private theorem two_block_perm_eq_one_of_fixed (q : Perm (Fin 2)) {i : Fin 2}
    (h : q • i = i) : q = 1 := by
  rcases two_block_perm_eq_one_or_swap q with hq | hq
  · exact hq
  · subst q
    fin_cases i <;> contradiction

structure ActualTwoBlockWreathChart (U D : Type) [Group U] [Group D] where
  hom : U →* TwoBlockWreath D
  injective : Function.Injective hom
  top_surjective : Function.Surjective (two_block_subgroup_top hom)
  full_component : WreathProduct.SurjectiveOnBlockStabilizers hom

noncomputable def IsMinimalBlock.actualTwoBlockWreathChart
    {w : ℕ} {U : Subgroup (Perm (Fin w))} [IsPretransitive U (Fin w)]
    {x : Fin w} {B : Set (Fin w)} (hB : IsMinimalBlock U x B)
    (ht : Nat.card (blockSystem U B) = 2) :
    ActualTwoBlockWreathChart U (inducedGroup (stabilizer U B) B) := by
  let S := hB.canonicalLabelling
  let g : Transversal U S.baseLabel := Classical.choice inferInstance
  let D := inducedGroup (stabilizer U B) B
  let I := blockSystem U B
  let eI := Finite.equivFinOfCardEq ht
  let T := inducedGroup U I
  let eQ := numberedGroupEquiv T eI
  let Q := numberedGroup T eI
  have hQ (q : T) (i : I) : eI (q • i) = eQ q • eI i :=
    (toNumberedGroup_smul q i).symm
  let b := S.imprimitiveEmbedding g
  let r := WreathProduct.relabelEquiv (MulEquiv.refl D) eQ eI hQ
  let ι : WreathProduct D Q (Fin 2) →* TwoBlockWreath D :=
    { toFun := fun a => ⟨a.left,a.right.val⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  have hi : Function.Injective ι := by
    intro a c h
    apply SemidirectProduct.ext
    · exact congrArg (fun z : TwoBlockWreath D => z.left) h
    · exact Subtype.ext (congrArg SemidirectProduct.right h)
  let ρ := ι.comp (r.toMonoidHom.comp b)
  have hρ (g : U) (i : Fin 2) : (ρ g).right i = eI (g • eI.symm i) := by
    have h := hQ (toInducedGroup U I g) (eI.symm i)
    rw [eI.apply_symm_apply] at h
    change eI (g • eI.symm i) = (ρ g).right i at h
    exact h.symm
  refine ⟨ρ,hi.comp (r.injective.comp (S.imprimitiveEmbedding_injective g)),?_,?_⟩
  · intro q
    rcases two_block_perm_eq_one_or_swap q with rfl | rfl
    · exact ⟨1,map_one _⟩
    obtain ⟨g,hg⟩ := exists_smul_eq U (eI.symm 0) (eI.symm 1)
    have hmove : (ρ g).right 0 = 1 := by rw [hρ,hg,eI.apply_symm_apply]
    refine ⟨g,(two_block_perm_eq_one_or_swap _).resolve_left ?_⟩
    intro he
    change (ρ g).right = 1 at he
    rw [he] at hmove
    exact (by decide : (0 : Fin 2) ≠ 1) hmove
  · intro i c
    obtain ⟨⟨a,hfix⟩,hc⟩ := S.surjectiveOnBlockStabilizers_imprimitiveEmbedding g (eI.symm i) c
    refine ⟨⟨a,?_⟩,hc⟩
    change (ρ a).right i = i
    change a • eI.symm i = eI.symm i at hfix
    rw [hρ,hfix,eI.apply_symm_apply]

namespace ActualTwoBlockWreathChart

variable {U D : Type} [Group U] [Group D] (C : ActualTwoBlockWreathChart U D)

theorem coordinate_surjective : Function.Surjective (two_block_subgroup_coordinate C.hom) := by
  intro c
  obtain ⟨⟨g,hfix⟩,hc⟩ := C.full_component 0 c
  exact ⟨⟨g,two_block_perm_eq_one_of_fixed _ hfix⟩,hc⟩

include C in

theorem epimorphisms_le {r M : ℕ} [Finite U] [Finite D]
    (h : ∀ (b : ℕ) (J : Subgroup (Perm (Fin b))), Nat.card (TwoBlockOnto J D) ≤ M*r^(b/r))
    (b : ℕ) (J : Subgroup (Perm (Fin b))) :
    Nat.card (TwoBlockOnto J U) ≤
      (Nat.card U^Nat.card TwoBlockTop*M)*(2^(b/2)*r^(b/r)) := by
  have htop := C.top_surjective
  have hcard (b : ℕ) (J : Subgroup (Perm (Fin b))) :
      Nat.card (TwoBlockOnto J (two_block_subgroup_coordinate C.hom).range) ≤ M*r^(b/r) := by
    have heq := MonoidHom.range_eq_top.mpr C.coordinate_surjective
    rw [heq]
    let e := Subgroup.topEquiv (G := D)
    let f (x : TwoBlockOnto J (⊤ : Subgroup D)) : TwoBlockOnto J D :=
      ⟨e.toMonoidHom.comp x.val,e.surjective.comp x.property⟩
    have hf : Function.Injective f := fun _ _ hh =>
      Subtype.ext (MonoidHom.ext fun j => e.injective (DFunLike.congr_fun (congrArg Subtype.val hh) j))
    let : Finite (J →* D) :=
      Finite.of_injective (fun f : J →* D => (f : J → D)) DFunLike.coe_injective
    exact (Nat.card_le_card_of_injective f hf).trans (h b J)
  exact two_block_subgroup_epimorphism_le_general C.hom C.injective htop M r hcard b J

end ActualTwoBlockWreathChart

end Erdos1162
end M1047

section M1052
open Equiv Filter
open scoped BigOperators

namespace Erdos1162

private theorem ten_count_ratio_eq_total (n : ℕ) :
    ((fun n : ℕ => Nat.card (Subgroup (Perm (Fin n)))) n:ℝ) / subgroupCountBenchmark n = (fun n : ℕ => subgroupFamilyRatio n (fun _ => True)) n := by
  simp [subgroupFamilyRatio]

private theorem card_ten_additive_quotient_comparison (b : ℕ)
    (U : Subgroup (Perm (Fin 10))) (V : Subgroup (Perm (Fin 8))) (D : ℕ)
    (hcomp : ∀ J : Subgroup (Perm (Fin b)), Nat.card (OrbitQuotientMap J U) ≤
      D*2^b+Nat.card (OrbitQuotientMap J V)) :
    Nat.card {H : Subgroup (Perm (Fin (b+10))) // ∃ u, InducesLocalAction H u U} ≤
      (b+10).descFactorial 10 * (D*2^b*(fun n : ℕ => Nat.card (Subgroup (Perm (Fin n)))) b+(fun n : ℕ => Nat.card (Subgroup (Perm (Fin n)))) (b+8)) := by
  classical
  apply (card_subgroups_with_local_action_le_sum b 10 U).trans
  apply Nat.mul_le_mul_left
  apply (Finset.sum_le_sum (fun J _ => hcomp J)).trans
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ← Nat.card_eq_fintype_card]
  simp only [Nat.cast_id]
  rw [mul_comm ((fun n : ℕ => Nat.card (Subgroup (Perm (Fin n)))) b) (D*2^b)]
  exact Nat.add_le_add_left (by simpa using orbitQuotientMap_tail_le b 8 0 0 V) _

private theorem ten_affine_pointing_budget (D : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ b : ℕ in atTop,
      ((b+10).descFactorial 10:ℝ)*((D:ℝ)*(2:ℝ)^b)*(fun n : ℕ => Nat.card (Subgroup (Perm (Fin n)))) b /
          subgroupCountBenchmark (b+10) ≤ K*(2:ℝ)^(-(1/16:ℝ)*b)*(fun n : ℕ => subgroupFamilyRatio n (fun _ => True)) b := by
  obtain ⟨K,hK,hbudget⟩ := strict_width_cold_budget 10 D 1 (Nat.cast_nonneg D) (by norm_num)
  refine ⟨K,hK,?_⟩
  filter_upwards [hbudget] with b hb
  have hb' : ((b+10).descFactorial 10:ℝ)*((D:ℝ)*(2:ℝ)^b)*(fun n : ℕ => Nat.card (Subgroup (Perm (Fin n)))) b /
      subgroupCountBenchmark (b+10) ≤ K*(2:ℝ)^(-(1/8:ℝ)*b)*(fun n : ℕ => subgroupFamilyRatio n (fun _ => True)) b := by
    simpa only [ten_count_ratio_eq_total, Nat.reduceDiv, Nat.cast_ofNat, one_mul,
      Real.rpow_natCast, show -(((5 : ℝ)/4-1)/2) = -(1/8) by norm_num] using hb
  apply hb'.trans
  apply mul_le_mul_of_nonneg_right _ (familyRatio_nonneg ..)
  apply mul_le_mul_of_nonneg_left _ hK
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  linarith [Nat.cast_nonneg (α := ℝ) b]

private theorem ten_comparator_pointing_budget :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ b : ℕ in atTop,
      ((b+10).descFactorial 10:ℝ)*(fun n : ℕ => Nat.card (Subgroup (Perm (Fin n)))) (b+8) /
          subgroupCountBenchmark (b+10) ≤ K*(2:ℝ)^(-(1/16:ℝ)*b)*(fun n : ℕ => subgroupFamilyRatio n (fun _ => True)) (b+8) := by
  obtain ⟨K,hK,hbudget⟩ := strict_width_cold_budget 2 1 0 (by norm_num) (by norm_num)
  have hshift : Tendsto (fun b : ℕ => b+8) atTop atTop :=
    tendsto_atTop_atTop.mpr fun n => ⟨n,fun b hb => by omega⟩
  refine ⟨K*(9:ℝ)^8,by positivity,?_⟩
  filter_upwards [hshift.eventually hbudget,
    eventually_shifted_pow_le_mul_two_rpow 8 8 (c := 1/8) (by norm_num)] with b hb hp
  replace hp : ((b+8:ℕ):ℝ)^8*(2:ℝ)^(-(1/8:ℝ)*b) ≤ ((8+1:ℕ):ℝ)^8*(2:ℝ)^(-((1/8:ℝ)/2)*b) := by
    have h := mul_le_mul_of_nonneg_right hp (by positivity : (0:ℝ) ≤ (2:ℝ)^(-(1/8:ℝ)*b))
    rwa [mul_assoc,← Real.rpow_add (by norm_num),
      show (1/8:ℝ)*b/2+-(1/8)*b = -((1/8)/2)*b by ring] at h
  have hfactor : ((b+10).descFactorial 10:ℝ) =
      ((b+8).descFactorial 8:ℝ)*((b+10).descFactorial 2:ℝ) := by
    have h := (Nat.descFactorial_mul_descFactorial (n := b+10) (show 2 ≤ 10 by decide)).symm
    rw [show b+10-2=b+8 by omega, show (10:ℕ)-2=8 by decide] at h
    exact_mod_cast h
  have hsmall : ((b+10).descFactorial 2:ℝ)*(fun n : ℕ => Nat.card (Subgroup (Perm (Fin n)))) (b+8) /
      subgroupCountBenchmark (b+10) ≤ K*(2:ℝ)^(-(1/8:ℝ)*((b+8:ℕ):ℝ))*(fun n : ℕ => subgroupFamilyRatio n (fun _ => True)) (b+8) := by
    rw [← ten_count_ratio_eq_total]
    rw [show b+8+2=b+10 by omega] at hb
    norm_num at hb ⊢
    exact hb
  have hexp : (2:ℝ)^(-(1/8:ℝ)*((b+8:ℕ):ℝ)) ≤ (2:ℝ)^(-(1/8:ℝ)*b) := by
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    push_cast
    linarith
  have hdesc : ((b+8).descFactorial 8:ℝ) ≤ ((b+8:ℕ):ℝ)^8 := by
    exact_mod_cast Nat.descFactorial_le_pow (b+8) 8
  calc
    _ = ((b+8).descFactorial 8:ℝ)*
        (((b+10).descFactorial 2:ℝ)*(fun n : ℕ => Nat.card (Subgroup (Perm (Fin n)))) (b+8)/subgroupCountBenchmark (b+10)) := by
      rw [hfactor]
      ring
    _ ≤ ((b+8).descFactorial 8:ℝ)*
        (K*(2:ℝ)^(-(1/8:ℝ)*((b+8:ℕ):ℝ))*(fun n : ℕ => subgroupFamilyRatio n (fun _ => True)) (b+8)) :=
      mul_le_mul_of_nonneg_left hsmall (by positivity)
    _ ≤ K*(((b+8:ℕ):ℝ)^8*(2:ℝ)^(-(1/8:ℝ)*b))*(fun n : ℕ => subgroupFamilyRatio n (fun _ => True)) (b+8) := by
      rw [show ((b+8).descFactorial 8:ℝ)*
        (K*(2:ℝ)^(-(1/8:ℝ)*((b+8:ℕ):ℝ))*(fun n : ℕ => subgroupFamilyRatio n (fun _ => True)) (b+8)) =
        K*(((b+8).descFactorial 8:ℝ)*(2:ℝ)^(-(1/8:ℝ)*((b+8:ℕ):ℝ)))*(fun n : ℕ => subgroupFamilyRatio n (fun _ => True)) (b+8) by ring]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (mul_le_mul hdesc hexp (by positivity) (by positivity)) hK) (familyRatio_nonneg ..)
    _ ≤ _ := by
      have hp' : ((b+8:ℕ):ℝ)^8*(2:ℝ)^(-(1/8:ℝ)*b) ≤
          (9:ℝ)^8*(2:ℝ)^(-(1/16:ℝ)*b) := by
        simpa only [Nat.reduceAdd, Nat.cast_ofNat, show (1/8:ℝ)/2=1/16 by norm_num] using hp
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp' hK)
        (familyRatio_nonneg ..)).trans_eq (by ring)

theorem ten_additive_quotient_comparison_deletion
    (U : Subgroup (Perm (Fin 10))) (V : Subgroup (Perm (Fin 8))) (D : ℕ)
    (hcomp : ∀ (b : ℕ) (J : Subgroup (Perm (Fin b))), Nat.card (OrbitQuotientMap J U) ≤
      D*2^b+Nat.card (OrbitQuotientMap J V)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ b : ℕ in atTop,
      subgroupFamilyRatio (b+10) (fun H => ∃ u, InducesLocalAction H u U) ≤
        K*(2:ℝ)^(-(1/16:ℝ)*b)*((fun n : ℕ => subgroupFamilyRatio n (fun _ => True)) b+(fun n : ℕ => subgroupFamilyRatio n (fun _ => True)) (b+8)) := by
  obtain ⟨A,hA,hleft⟩ := ten_affine_pointing_budget D
  obtain ⟨B,hB,hright⟩ := ten_comparator_pointing_budget
  refine ⟨A+B,add_nonneg hA hB,?_⟩
  filter_upwards [hleft,hright] with b ha hb
  have hcount := card_ten_additive_quotient_comparison b U V D (hcomp b)
  rw [subgroupFamilyRatio]
  apply (div_le_div_of_nonneg_right (Nat.cast_le.mpr hcount) (subgroupCountBenchmark_pos _).le).trans
  push_cast
  rw [mul_add, add_div]
  have ha' : ((b+10).descFactorial 10:ℝ)*((D:ℝ)*(2:ℝ)^b*(fun n : ℕ => Nat.card (Subgroup (Perm (Fin n)))) b) /
        subgroupCountBenchmark (b+10) ≤ A*(2:ℝ)^(-(1/16:ℝ)*b)*(fun n : ℕ => subgroupFamilyRatio n (fun _ => True)) b := by
    simpa only [mul_assoc] using ha
  apply (add_le_add ha' hb).trans
  rw [mul_add, add_mul]
  exact add_le_add
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (familyRatio_nonneg ..))
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) (familyRatio_nonneg ..))

theorem ten_additive_quotient_comparison_forward_row
    (U : Subgroup (Perm (Fin 10))) (V : Subgroup (Perm (Fin 8))) (D : ℕ)
    (hcomp : ∀ (b : ℕ) (J : Subgroup (Perm (Fin b))), Nat.card (OrbitQuotientMap J U) ≤
      D*2^b+Nat.card (OrbitQuotientMap J V)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop,
      subgroupFamilyRatio n (fun H => ∃ u, InducesLocalAction H u U) ≤
        K*(2:ℝ)^(-(1/256:ℝ)*n)/n * ∑ m ∈ Finset.range n, (fun n : ℕ => subgroupFamilyRatio n (fun _ => True)) m := by
  obtain ⟨K,hK,hrow⟩ := ten_additive_quotient_comparison_deletion U V D hcomp
  refine ⟨K,hK,?_⟩
  filter_upwards [(tendsto_sub_atTop_nat 10).eventually hrow, eventually_ge_atTop 20,
    eventually_shifted_pow_le_mul_two_rpow 0 1 (c := 1/128) (by norm_num)]
    with n hn hnge hdecay
  replace hdecay : ((n+0:ℕ):ℝ)^1*(2:ℝ)^(-(1/128:ℝ)*n) ≤
      ((0+1:ℕ):ℝ)^1*(2:ℝ)^(-((1/128:ℝ)/2)*n) := by
    have h := mul_le_mul_of_nonneg_right hdecay (by positivity : (0:ℝ) ≤ (2:ℝ)^(-(1/128:ℝ)*n))
    rwa [mul_assoc,← Real.rpow_add (by norm_num),
      show (1/128:ℝ)*n/2+-(1/128)*n = -((1/128)/2)*n by ring] at h
  let b := n-10
  have hnb : b+10 = n := by dsimp [b]; omega
  have hpos : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hs : (fun n : ℕ => subgroupFamilyRatio n (fun _ => True)) b+(fun n : ℕ => subgroupFamilyRatio n (fun _ => True)) (b+8) ≤ ∑ m ∈ Finset.range n, (fun n : ℕ => subgroupFamilyRatio n (fun _ => True)) m := by
    have hsubset : ({b,b+8} : Finset ℕ) ⊆ Finset.range n := by
      intro m hm
      simp only [Finset.mem_insert,Finset.mem_singleton,Finset.mem_range] at hm ⊢
      rcases hm with rfl | rfl <;> omega
    have hp := Finset.sum_le_sum_of_subset_of_nonneg hsubset (f := (fun n : ℕ => subgroupFamilyRatio n (fun _ => True)))
      (fun m _ _ => familyRatio_nonneg m _)
    simpa only [Finset.sum_pair (by omega : b ≠ b+8)] using hp
  have hexp : (2:ℝ)^(-(1/16:ℝ)*b) ≤ (2:ℝ)^(-(1/128:ℝ)*n) := by
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    have hnb₂ : (n:ℝ) ≤ 2*(b:ℝ) := by exact_mod_cast (show n ≤ 2*b by omega)
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hrate : (2:ℝ)^(-(1/128:ℝ)*n) ≤ (2:ℝ)^(-(1/256:ℝ)*n)/n := by
    apply (le_div_iff₀ hpos).mpr
    rw [mul_comm]
    norm_num at hdecay ⊢
    exact hdecay
  change subgroupFamilyRatio (b+10) (fun H => ∃ u, InducesLocalAction H u U) ≤ _ at hn
  rw [hnb] at hn
  apply hn.trans
  rw [mul_div_assoc]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (hexp.trans hrate) hK) hs
    (add_nonneg (familyRatio_nonneg ..) (familyRatio_nonneg ..)) (by positivity)

end Erdos1162
end M1052

section M1063
open Equiv Filter
open scoped BigOperators

namespace Erdos1162

private theorem eight_count_ratio_eq_total (n : ℕ) :
    ((fun n : ℕ => Nat.card (Subgroup (Perm (Fin n)))) n:ℝ) / subgroupCountBenchmark n = (fun n : ℕ => subgroupFamilyRatio n (fun _ => True)) n := by
  simp [subgroupFamilyRatio]

private theorem eight_direct_pointing_budget (D : ℝ) (hD : 0 ≤ D) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ b : ℕ in atTop,
      ((b+8).descFactorial 8:ℝ)*(D*(2:ℝ)^((1/2:ℝ)*b)*(fun n : ℕ => Nat.card (Subgroup (Perm (Fin n)))) b) /
        subgroupCountBenchmark (b+8) ≤ K*(2:ℝ)^(-(1/16:ℝ)*b)*(fun n : ℕ => subgroupFamilyRatio n (fun _ => True)) b := by
  obtain ⟨K,hK,hbudget⟩ := strict_width_cold_budget 8 D (1/2) hD (by norm_num)
  refine ⟨K,hK,?_⟩
  filter_upwards [hbudget] with b hb
  calc
    _ ≤ K*(2:ℝ)^(-(1/4:ℝ)*b)*(fun n : ℕ => subgroupFamilyRatio n (fun _ => True)) b := by
      rw [← eight_count_ratio_eq_total]
      norm_num at hb ⊢
      simpa only [mul_assoc] using hb
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (familyRatio_nonneg ..)
      apply mul_le_mul_of_nonneg_left _ hK
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      linarith [Nat.cast_nonneg (α := ℝ) b]

private theorem eight_comparator_pointing_budget (E : ℝ) (hE : 0 ≤ E) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ b : ℕ in atTop,
      ((b+8).descFactorial 8:ℝ)*(E*(fun n : ℕ => Nat.card (Subgroup (Perm (Fin n)))) (b+6)) /
        subgroupCountBenchmark (b+8) ≤ K*(2:ℝ)^(-(1/16:ℝ)*b)*(fun n : ℕ => subgroupFamilyRatio n (fun _ => True)) (b+6) := by
  obtain ⟨K,hK,hbudget⟩ := strict_width_cold_budget 2 E 0 hE (by norm_num)
  have hshift : Tendsto (fun b : ℕ => b+6) atTop atTop :=
    tendsto_atTop_atTop.mpr fun n => ⟨n,fun b hb => by omega⟩
  refine ⟨K*(7:ℝ)^6,by positivity,?_⟩
  filter_upwards [hshift.eventually hbudget,
    eventually_shifted_pow_le_mul_two_rpow 6 6 (c := 1/8) (by norm_num)] with b hb hp
  replace hp : ((b+6:ℕ):ℝ)^6*(2:ℝ)^(-(1/8:ℝ)*b) ≤ ((6+1:ℕ):ℝ)^6*(2:ℝ)^(-((1/8:ℝ)/2)*b) := by
    have h := mul_le_mul_of_nonneg_right hp (by positivity : (0:ℝ) ≤ (2:ℝ)^(-(1/8:ℝ)*b))
    rwa [mul_assoc,← Real.rpow_add (by norm_num),
      show (1/8:ℝ)*b/2+-(1/8)*b = -((1/8)/2)*b by ring] at h
  have hfactor : ((b+8).descFactorial 8:ℝ) =
      ((b+6).descFactorial 6:ℝ)*((b+8).descFactorial 2:ℝ) := by
    have h := (Nat.descFactorial_mul_descFactorial (n := b+8) (show 2 ≤ 8 by decide)).symm
    rw [show b+8-2=b+6 by omega,show (8:ℕ)-2=6 by decide] at h
    exact_mod_cast h
  have hsmall : ((b+8).descFactorial 2:ℝ)*(E*(fun n : ℕ => Nat.card (Subgroup (Perm (Fin n)))) (b+6)) /
      subgroupCountBenchmark (b+8) ≤ K*(2:ℝ)^(-(1/8:ℝ)*((b+6:ℕ):ℝ))*(fun n : ℕ => subgroupFamilyRatio n (fun _ => True)) (b+6) := by
    rw [← eight_count_ratio_eq_total]
    rw [show b+6+2=b+8 by omega] at hb
    norm_num at hb ⊢
    simpa only [mul_assoc] using hb
  have hexp : (2:ℝ)^(-(1/8:ℝ)*((b+6:ℕ):ℝ)) ≤ (2:ℝ)^(-(1/8:ℝ)*b) := by
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    push_cast
    linarith
  have hdesc : ((b+6).descFactorial 6:ℝ) ≤ ((b+6:ℕ):ℝ)^6 := by
    exact_mod_cast Nat.descFactorial_le_pow (b+6) 6
  calc
    _ = ((b+6).descFactorial 6:ℝ)*
        (((b+8).descFactorial 2:ℝ)*(E*(fun n : ℕ => Nat.card (Subgroup (Perm (Fin n)))) (b+6))/subgroupCountBenchmark (b+8)) := by
      rw [hfactor]
      ring
    _ ≤ ((b+6).descFactorial 6:ℝ)*
        (K*(2:ℝ)^(-(1/8:ℝ)*((b+6:ℕ):ℝ))*(fun n : ℕ => subgroupFamilyRatio n (fun _ => True)) (b+6)) :=
      mul_le_mul_of_nonneg_left hsmall (by positivity)
    _ ≤ K*(((b+6:ℕ):ℝ)^6*(2:ℝ)^(-(1/8:ℝ)*b))*(fun n : ℕ => subgroupFamilyRatio n (fun _ => True)) (b+6) := by
      rw [show ((b+6).descFactorial 6:ℝ)*
        (K*(2:ℝ)^(-(1/8:ℝ)*((b+6:ℕ):ℝ))*(fun n : ℕ => subgroupFamilyRatio n (fun _ => True)) (b+6)) =
        K*(((b+6).descFactorial 6:ℝ)*(2:ℝ)^(-(1/8:ℝ)*((b+6:ℕ):ℝ)))*(fun n : ℕ => subgroupFamilyRatio n (fun _ => True)) (b+6) by ring]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (mul_le_mul hdesc hexp (by positivity) (by positivity)) hK) (familyRatio_nonneg ..)
    _ ≤ _ := by
      have hp' : ((b+6:ℕ):ℝ)^6*(2:ℝ)^(-(1/8:ℝ)*b) ≤
          (7:ℝ)^6*(2:ℝ)^(-(1/16:ℝ)*b) := by
        simpa only [Nat.reduceAdd,Nat.cast_ofNat,show (1/8:ℝ)/2=1/16 by norm_num] using hp
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp' hK)
        (familyRatio_nonneg ..)).trans_eq (by ring)

private theorem eight_additive_quotient_comparison_deletion
    (U : Subgroup (Perm (Fin 8))) (V : Subgroup (Perm (Fin 6)))
    (D E : ℝ) (hD : 0 ≤ D) (hE : 0 ≤ E)
    (hcomp : ∀ (b : ℕ) (J : Subgroup (Perm (Fin b))), (Nat.card (OrbitQuotientMap J U):ℝ) ≤
      D*(2:ℝ)^((1/2:ℝ)*b)+E*Nat.card (OrbitQuotientMap J V)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ b : ℕ in atTop,
      subgroupFamilyRatio (b+8) (fun H => ∃ u, InducesLocalAction H u U) ≤
        K*(2:ℝ)^(-(1/16:ℝ)*b)*((fun n : ℕ => subgroupFamilyRatio n (fun _ => True)) b+(fun n : ℕ => subgroupFamilyRatio n (fun _ => True)) (b+6)) := by
  classical
  obtain ⟨A,hA,hleft⟩ := eight_direct_pointing_budget D hD
  obtain ⟨B,hB,hright⟩ := eight_comparator_pointing_budget E hE
  refine ⟨A+B,add_nonneg hA hB,?_⟩
  filter_upwards [hleft,hright] with b ha hb
  have hsum : (∑ J : Subgroup (Perm (Fin b)), Nat.card (OrbitQuotientMap J V)) ≤
      (fun n : ℕ => Nat.card (Subgroup (Perm (Fin n)))) (b+6) := by
    simpa using orbitQuotientMap_tail_le b 6 0 0 V
  have hcount : (Nat.card {H : Subgroup (Perm (Fin (b+8))) // ∃ u, InducesLocalAction H u U}:ℝ) ≤
      ((b+8).descFactorial 8:ℝ)*
        (D*(2:ℝ)^((1/2:ℝ)*b)*(fun n : ℕ => Nat.card (Subgroup (Perm (Fin n)))) b+E*(fun n : ℕ => Nat.card (Subgroup (Perm (Fin n)))) (b+6)) := by
    apply (Nat.cast_le.mpr (card_subgroups_with_local_action_le_sum b 8 U)).trans
    push_cast
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    apply (Finset.sum_le_sum (fun J _ => hcomp b J)).trans
    rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
      ← Finset.mul_sum,← Nat.card_eq_fintype_card,mul_comm ((fun n : ℕ => Nat.card (Subgroup (Perm (Fin n)))) b : ℝ)]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (by exact_mod_cast hsum) hE)
  rw [subgroupFamilyRatio]
  apply (div_le_div_of_nonneg_right hcount (subgroupCountBenchmark_pos _).le).trans
  rw [mul_add,add_div]
  apply (add_le_add ha hb).trans
  rw [mul_add,add_mul]
  exact add_le_add
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (familyRatio_nonneg ..))
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) (familyRatio_nonneg ..))

theorem eight_additive_quotient_comparison_forward_row
    (U : Subgroup (Perm (Fin 8))) (V : Subgroup (Perm (Fin 6)))
    (D E : ℝ) (hD : 0 ≤ D) (hE : 0 ≤ E)
    (hcomp : ∀ (b : ℕ) (J : Subgroup (Perm (Fin b))), (Nat.card (OrbitQuotientMap J U):ℝ) ≤
      D*(2:ℝ)^((1/2:ℝ)*b)+E*Nat.card (OrbitQuotientMap J V)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop,
      subgroupFamilyRatio n (fun H => ∃ u, InducesLocalAction H u U) ≤
        K*(2:ℝ)^(-(1/256:ℝ)*n)/n * ∑ m ∈ Finset.range n, (fun n : ℕ => subgroupFamilyRatio n (fun _ => True)) m := by
  obtain ⟨K,hK,hrow⟩ := eight_additive_quotient_comparison_deletion U V D E hD hE hcomp
  refine ⟨K,hK,?_⟩
  filter_upwards [(tendsto_sub_atTop_nat 8).eventually hrow,eventually_ge_atTop 16,
    eventually_shifted_pow_le_mul_two_rpow 0 1 (c := 1/128) (by norm_num)]
    with n hn hnge hdecay
  replace hdecay : ((n+0:ℕ):ℝ)^1*(2:ℝ)^(-(1/128:ℝ)*n) ≤
      ((0+1:ℕ):ℝ)^1*(2:ℝ)^(-((1/128:ℝ)/2)*n) := by
    have h := mul_le_mul_of_nonneg_right hdecay (by positivity : (0:ℝ) ≤ (2:ℝ)^(-(1/128:ℝ)*n))
    rwa [mul_assoc,← Real.rpow_add (by norm_num),
      show (1/128:ℝ)*n/2+-(1/128)*n = -((1/128)/2)*n by ring] at h
  let b := n-8
  have hnb : b+8 = n := by dsimp [b]; omega
  have hpos : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hs : (fun n : ℕ => subgroupFamilyRatio n (fun _ => True)) b+(fun n : ℕ => subgroupFamilyRatio n (fun _ => True)) (b+6) ≤ ∑ m ∈ Finset.range n, (fun n : ℕ => subgroupFamilyRatio n (fun _ => True)) m := by
    have hsubset : ({b,b+6} : Finset ℕ) ⊆ Finset.range n := by
      intro m hm
      simp only [Finset.mem_insert,Finset.mem_singleton,Finset.mem_range] at hm ⊢
      rcases hm with rfl | rfl <;> omega
    have hp := Finset.sum_le_sum_of_subset_of_nonneg hsubset (f := (fun n : ℕ => subgroupFamilyRatio n (fun _ => True)))
      (fun m _ _ => familyRatio_nonneg m _)
    simpa only [Finset.sum_pair (by omega : b ≠ b+6)] using hp
  have hexp : (2:ℝ)^(-(1/16:ℝ)*b) ≤ (2:ℝ)^(-(1/128:ℝ)*n) := by
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    have hnb₂ : (n:ℝ) ≤ 2*(b:ℝ) := by exact_mod_cast (show n ≤ 2*b by omega)
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hrate : (2:ℝ)^(-(1/128:ℝ)*n) ≤ (2:ℝ)^(-(1/256:ℝ)*n)/n := by
    apply (le_div_iff₀ hpos).mpr
    rw [mul_comm]
    norm_num at hdecay ⊢
    exact hdecay
  change subgroupFamilyRatio (b+8) (fun H => ∃ u, InducesLocalAction H u U) ≤ _ at hn
  rw [hnb] at hn
  apply hn.trans
  rw [mul_div_assoc]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (hexp.trans hrate) hK) hs
    (add_nonneg (familyRatio_nonneg ..) (familyRatio_nonneg ..)) (by positivity)

theorem eight_point_additive_recurrence (P : Subgroup (Perm (Fin 8)) → Prop)
    (hP : ∀ U, P U → ∃ (V : Subgroup (Perm (Fin 6))) (D E : ℝ), 0 ≤ D ∧ 0 ≤ E ∧
      ∀ (b : ℕ) (J : Subgroup (Perm (Fin b))), (Nat.card (OrbitQuotientMap J U):ℝ) ≤
        D*(2:ℝ)^((1/2:ℝ)*b)+E*Nat.card (OrbitQuotientMap J V)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop,
      subgroupFamilyRatio n (fun H => ∃ U, P U ∧ ∃ u, InducesLocalAction H u U) ≤
        K*(2:ℝ)^(-(1/256:ℝ)*n)/n * ∑ m ∈ Finset.range n, (fun n : ℕ => subgroupFamilyRatio n (fun _ => True)) m := by
  classical
  let T := {U : Subgroup (Perm (Fin 8)) // P U}
  let : Fintype T := Fintype.ofFinite _
  choose V D E hD hE hcomp using fun U : T => hP U.val U.property
  choose K hK hrow using fun U : T =>
    eight_additive_quotient_comparison_forward_row U.val (V U) (D U) (E U)
      (hD U) (hE U) (hcomp U)
  refine ⟨∑ U, K U,Finset.sum_nonneg (fun U _ => hK U),?_⟩
  filter_upwards [Filter.eventually_all.mpr hrow] with n hn
  let Src := {H : Subgroup (Perm (Fin n)) // ∃ U, P U ∧ ∃ u, InducesLocalAction H u U}
  let Rows (U : T) := {H : Subgroup (Perm (Fin n)) // ∃ u, InducesLocalAction H u U.val}
  let mark (H : Src) : Σ U : T, Rows U :=
    ⟨⟨H.property.choose,H.property.choose_spec.1⟩,H.val,H.property.choose_spec.2⟩
  have hi : Function.Injective mark := fun H J h =>
    Subtype.ext (congrArg (fun x : Σ U : T, Rows U => x.2.val) h)
  have hcount := Nat.card_le_card_of_injective mark hi
  rw [Nat.card_sigma] at hcount
  have hreal : (Nat.card Src:ℝ) ≤ ∑ U, (Nat.card (Rows U):ℝ) := by exact_mod_cast hcount
  rw [subgroupFamilyRatio]
  apply (div_le_div_of_nonneg_right hreal (subgroupCountBenchmark_pos n).le).trans
  rw [Finset.sum_div]
  simp only [subgroupFamilyRatio] at hn
  apply (Finset.sum_le_sum (fun U _ => hn U)).trans_eq
  rw [← Finset.sum_mul,← Finset.sum_div,← Finset.sum_mul]
  rfl

end Erdos1162
end M1063

section M1070
open Equiv MulAction
open scoped Pointwise

namespace Erdos1162

open WreathProduct

private theorem quartet_binary_plane_distinct_nonzero :
    ∀ v : QuartetBinaryPlane, ∃ z : QuartetBinaryPlane, z ≠ 0 ∧ z ≠ v := by
  decide

variable {w : ℕ} (U : Subgroup (Perm (Fin w))) [IsPretransitive U (Fin w)]
  {x : Fin w} {B : Set (Fin w)} (hB : IsMinimalBlock U x B) (hsize : Nat.card B = 4)

theorem two_quartet_independent_klein_kernel_minimal
    (hblocks : Nat.card (blockSystem U B) = 2)
    (hind : TwoQuartetIndependentCubic U hB hsize)
    (N : Subgroup U) (hN : N.Normal) (hNV : N ≤ quartetTranslationKernel U hB hsize) :
    N = ⊥ ∨ N = quartetTranslationKernel U hB hsize := by
  classical
  let V := quartetTranslationKernel U hB hsize
  let c := quartetTranslationCoordinates U hB hsize
  let vec (k : V) := (c k).toAdd
  have hinj : Function.Injective vec :=
    Multiplicative.toAdd.injective.comp (quartetTranslationCoordinates_injective U hB hsize)
  have hone : vec 1 = 0 := congrArg Multiplicative.toAdd (map_one c)
  have hmul (k l : V) : vec (k*l) = vec k + vec l :=
    congrArg Multiplicative.toAdd (map_mul c k l)
  have hinv (k : V) : vec k⁻¹ = -vec k :=
    congrArg Multiplicative.toAdd (map_inv c k)
  by_cases hbot : N = ⊥
  · exact Or.inl hbot
  right
  have plane (k : V) (hk : k.val ∈ N) (i : blockSystem U B) (hi : vec k i ≠ 0) (z : QuartetBinaryPlane) :
      ∃ l : V, l.val ∈ N ∧ vec l = Pi.single i z := by
    by_cases hz : z = 0
    · exact ⟨1,N.one_mem,by rw [hone,hz,Pi.single_zero]⟩
    obtain ⟨y,hy,hyne⟩ := quartet_binary_plane_distinct_nonzero (vec k i)
    obtain ⟨a,ha,hstay⟩ := two_quartet_localized_cubic_mover U hB hsize hblocks hind i
      (vec k i) y hi hy
    let l := MulAut.conjNormal a k * k⁻¹
    have hlN : l.val ∈ N := N.mul_mem (hN.conj_mem k.val hk a) (N.inv_mem hk)
    have hnonzero : y - vec k i ≠ 0 := sub_ne_zero.mpr hyne
    have hl : vec l = Pi.single i (y - vec k i) := by
      funext j
      change vec (MulAut.conjNormal a k * k⁻¹) j = _
      rw [hmul,hinv,Pi.add_apply,Pi.neg_apply]
      by_cases hj : j = i
      · subst j
        have hmove : vec (MulAut.conjNormal a k) i = y := ha k rfl
        rw [hmove,Pi.single_eq_same,sub_eq_add_neg]
      · have hkeep : vec (MulAut.conjNormal a k) j = vec k j := hstay j hj k
        rw [hkeep,Pi.single_eq_of_ne hj,add_neg_cancel]
    obtain ⟨b,hb,hstay'⟩ := two_quartet_localized_cubic_mover U hB hsize hblocks hind i
      (y - vec k i) z hnonzero hz
    refine ⟨MulAut.conjNormal b l,hN.conj_mem l.val hlN b,?_⟩
    funext j
    by_cases hj : j = i
    · subst j
      have hlo : vec l i = y - vec k i := by rw [hl,Pi.single_eq_same]
      have hmove : vec (MulAut.conjNormal b l) i = z := hb l hlo
      rw [hmove,Pi.single_eq_same]
    · have hkeep : vec (MulAut.conjNormal b l) j = vec l j := hstay' j hj l
      rw [hkeep,hl,Pi.single_eq_of_ne hj,Pi.single_eq_of_ne hj]
  obtain ⟨⟨u,hu⟩,hu₁⟩ := (Subgroup.ne_bot_iff_exists_ne_one).mp hbot
  let k : V := ⟨u,hNV hu⟩
  obtain ⟨i,hi⟩ : ∃ i : blockSystem U B, vec k i ≠ 0 := by
    by_contra! h
    apply hu₁
    apply Subtype.ext
    have hz : vec k = 0 := funext h
    have he : k = 1 := hinj (hz.trans hone.symm)
    change u = 1
    exact congrArg (fun a : V => a.val) he

  let ρ : U →* WreathProduct (inducedGroup (stabilizer U B) B) (inducedGroup U (blockSystem U B))
      (blockSystem U B) :=
    hB.canonicalLabelling.imprimitiveEmbedding (Classical.arbitrary _)
  let φ := (quartetPairing (inducedGroup (stabilizer U B) B) hsize).rangeRestrict
  have all_planes (j : blockSystem U B) (z : QuartetBinaryPlane) :
      ∃ l : V, l.val ∈ N ∧ vec l = Pi.single j z := by
    obtain ⟨a,ha⟩ := exists_smul_eq U i j
    let l := MulAut.conjNormal a k
    have htop : (ρ a).right • i = j := ha
    have hpre : (ρ a).right⁻¹ • j = i := by rw [← htop,inv_smul_smul]
    have he : vec l j = quartetPairingRepresentation (φ ((ρ a).left j)).val (vec k i) := by
      have h := quartet_original_kernel_coordinate_conj U hB hsize a j k
      change vec l j = quartetPairingRepresentation (φ ((ρ a).left j)).val
        (vec k ((ρ a).right⁻¹ • j)) at h
      rwa [hpre] at h
    have hnonzero : vec l j ≠ 0 := by
      intro hz
      rw [he] at hz
      have hh := congrArg (quartetPairingRepresentation (φ ((ρ a).left j)).val⁻¹) hz
      rw [Representation.inv_self_apply,map_zero] at hh
      exact hi hh
    exact plane l (hN.conj_mem k.val hu a) j hnonzero z
  apply le_antisymm hNV
  intro v hv
  let v' : V := ⟨v,hv⟩
  let e : blockSystem U B ≃ Fin 2 := Finite.equivFinOfCardEq hblocks
  let j₀ := e.symm 0
  let j₁ := e.symm 1
  have hne : j₀ ≠ j₁ := e.symm.injective.ne (by decide)
  have htwo (j : blockSystem U B) : j = j₀ ∨ j = j₁ := by
    have hf : ∀ i : Fin 2, i = 0 ∨ i = 1 := by decide
    exact (hf (e j)).imp
      (fun h => e.injective (h.trans (e.apply_symm_apply 0).symm))
      (fun h => e.injective (h.trans (e.apply_symm_apply 1).symm))
  obtain ⟨l,hlN,hl⟩ := all_planes j₀ (vec v' j₀)
  obtain ⟨r,hrN,hr⟩ := all_planes j₁ (vec v' j₁)
  have he : l*r = v' := by
    apply hinj
    rw [hmul,hl,hr]
    funext j
    rcases htwo j with h | h
    · rw [h,Pi.add_apply,Pi.single_eq_same,Pi.single_eq_of_ne hne,add_zero]
    · rw [h,Pi.add_apply,Pi.single_eq_same,Pi.single_eq_of_ne hne.symm,zero_add]
  have hval : l.val * r.val = v := congrArg (fun a : V => a.val) he
  rw [← hval]
  exact N.mul_mem hlN hrN

end Erdos1162
end M1070
