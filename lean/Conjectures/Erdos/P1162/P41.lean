import Conjectures.Erdos.P1162.P01
import Conjectures.Erdos.P1162.P04
import Conjectures.Erdos.P1162.P05
import Conjectures.Erdos.P1162.P06
import Conjectures.Erdos.P1162.P08
import Conjectures.Erdos.P1162.P12
import Conjectures.Erdos.P1162.P14
import Conjectures.Erdos.P1162.P16
import Conjectures.Erdos.P1162.P17
import Conjectures.Erdos.P1162.P21
import Conjectures.Erdos.P1162.P24
import Conjectures.Erdos.P1162.P25
import Conjectures.Erdos.P1162.P27
import Conjectures.Erdos.P1162.P30
import Conjectures.Erdos.P1162.P32
import Conjectures.Erdos.P1162.P33
import Conjectures.Erdos.P1162.P35
import Conjectures.Erdos.P1162.P36
import Conjectures.Erdos.P1162.P37
import Conjectures.Erdos.P1162.P39
import Conjectures.Erdos.P1162.P40
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Cast.Order.Field
import Mathlib.GroupTheory.GroupAction.MultipleTransitivity
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.Perm.ViaEmbedding
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple
import Mathlib.GroupTheory.Sylow
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Tactic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-
Adapted from plasma-ai/erdos-1162 (Apache-2.0 License).
-/

section M633
open Equiv Filter
open scoped BigOperators

namespace Erdos1162

def LargePrimitiveOrderDichotomy : Prop :=
  ∀ᶠ w : ℕ in atTop, ∀ U : Subgroup (Perm (Fin w)),
    MulAction.IsPreprimitive U (Fin w) →
      Nat.card U ≤ largeOrbitOrderCutoff w ∨ alternatingGroup (Fin w) ≤ U

theorem large_primitive_orbit_recurrence_of_order_dichotomy
    (h : LargePrimitiveOrderDichotomy) :
    ∃ W : ℕ, ∀ᶠ n : ℕ in atTop, subgroupFamilyRatio n (fun H => ∃ w ∈ Finset.Icc W n,
      HasTransitiveOrbitWith w (fun U => MulAction.IsPreprimitive U (Fin w)) H) ≤
        2*(2:ℝ)^(-(n:ℝ)/256)/n * ∑ m ∈ Finset.range n, subgroupFamilyRatio m (fun _ => True) := by
  classical
  obtain ⟨Wd,hd⟩ := eventually_atTop.mp h
  obtain ⟨Ws,hs⟩ := large_small_order_orbit_recurrence
  obtain ⟨Wa,ha⟩ := large_natural_alternating_orbit_recurrence
  let W := max Wd (max Ws Wa)
  refine ⟨W,?_⟩
  filter_upwards [hs,ha] with n hsn han
  let P (H : Subgroup (Perm (Fin n))) : Prop := ∃ w ∈ Finset.Icc Ws n,
    HasSmallLocalAction w (largeOrbitOrderCutoff w) H
  let Q (H : Subgroup (Perm (Fin n))) : Prop := ∃ w ∈ Finset.Icc Wa n,
    HasNaturalAlternatingAction w H
  have hle : subgroupFamilyRatio n (fun H => ∃ w ∈ Finset.Icc W n,
      HasTransitiveOrbitWith w (fun U => MulAction.IsPreprimitive U (Fin w)) H) ≤
        subgroupFamilyRatio n (fun H => P H ∨ Q H) := by
    apply familyRatio_mono
    rintro H ⟨w,hw,U,⟨_,hu⟩,u,hU⟩
    obtain ⟨hlo,hhi⟩ := Finset.mem_Icc.mp hw
    have hWd : Wd ≤ w := (le_max_left ..).trans hlo
    have hWs : Ws ≤ w := ((le_max_left Ws Wa).trans (le_max_right Wd _)).trans hlo
    have hWa : Wa ≤ w := ((le_max_right Ws Wa).trans (le_max_right Wd _)).trans hlo
    rcases hd w hWd U hu with hs | ha
    · exact Or.inl ⟨w,Finset.mem_Icc.mpr ⟨hWs,hhi⟩,U,hs,u,hU⟩
    · exact Or.inr ⟨w,Finset.mem_Icc.mpr ⟨hWa,hhi⟩,U,ha,u,hU⟩
  apply hle.trans
  rw [← familyRatio_split n (fun H => P H ∨ Q H) P]
  apply (add_le_add ((familyRatio_mono n (fun _ h => h.2)).trans hsn)
    ((familyRatio_mono n (fun _ h => h.1.resolve_left h.2)).trans han)).trans_eq
  ring

theorem large_transitive_recurrence_of_primitive_order_and_imprimitive_comparison
    (hp : LargePrimitiveOrderDichotomy)
    (hcount : HasSubquadraticExponent (fun w => Nat.card
      {U : Subgroup (Perm (Fin w)) // MulAction.IsPretransitive U (Fin w) ∧
        ¬MulAction.IsPreprimitive U (Fin w)}))
    (hcomp : LargeTransitiveComparisonFor (fun w U => ¬MulAction.IsPreprimitive U (Fin w))) :
    ∃ W : ℕ, ∀ᶠ n : ℕ in atTop,
      subgroupFamilyRatio n (fun H => ∃ w ∈ Finset.Icc W n, HasTransitiveOrbit w H) ≤
        3*(2:ℝ)^(-(n:ℝ)/256)/n * ∑ m ∈ Finset.range n, subgroupFamilyRatio m (fun _ => True) := by
  obtain ⟨Wp,hp⟩ := large_primitive_orbit_recurrence_of_order_dichotomy hp
  obtain ⟨Wi,hi⟩ := transitive_orbit_recurrence_for _ hcount hcomp
  refine ⟨max Wp Wi,?_⟩
  have h := transitive_orbit_recurrence_of_primitive_and_imprimitive Wp Wi 2 1 hp
    (by simpa only [one_mul] using hi)
  norm_num at h ⊢
  exact h

end Erdos1162
end M633

section M658
namespace Erdos1162

open WreathProduct

def subgroupKernelRestriction {G Q : Type} [Group G] [Group Q] (π : G →* Q)
    (H : Subgroup G) : Subgroup π.ker :=
  H.comap π.ker.subtype

theorem subgroup_eq_of_compressed_image_and_self_normalizing
    {G Q : Type} [Group G] [Group Q] (π : G →* Q) {H L : Subgroup G}
    (him : H.map π = L.map π)
    (hrest : subgroupKernelRestriction π H = subgroupKernelRestriction π L)
    (hn : Subgroup.normalizer (subgroupKernelRestriction π H : Set π.ker) =
      subgroupKernelRestriction π H) :
    H = L := by
  have hle {A B : Subgroup G} (hπ : A.map π = B.map π)
      (hr : subgroupKernelRestriction π A = subgroupKernelRestriction π B)
      (hNorm : Subgroup.normalizer (subgroupKernelRestriction π A : Set π.ker) =
        subgroupKernelRestriction π A) : A ≤ B := by
    intro x hx
    have hy : π x ∈ B.map π := hπ ▸ ⟨x,hx,rfl⟩
    obtain ⟨y,hy,he⟩ := hy
    let k : π.ker := ⟨x*y⁻¹,by change π (x*y⁻¹) = 1; simp [he]⟩
    have hk : k ∈ Subgroup.normalizer (subgroupKernelRestriction π A : Set π.ker) := by
      apply Subgroup.mem_normalizer_iff.mpr
      have stab (R : Subgroup G) (z : G) (hz : z ∈ R)
          (g : π.ker) (hg : g ∈ subgroupKernelRestriction π R) :
          z*g.val*z⁻¹ ∈ R := R.mul_mem (R.mul_mem hz hg) (R.inv_mem hz)
      intro g
      constructor
      · intro hg
        have hg' : g ∈ subgroupKernelRestriction π B := hr ▸ hg
        let t : π.ker := ⟨y⁻¹*g.val*y,by change π (y⁻¹*g.val*y) = 1; simp [show π g.val = 1 from g.property]⟩
        have ht : t ∈ subgroupKernelRestriction π B := by
          change y⁻¹*g.val*y ∈ B
          simpa only [inv_inv] using stab B y⁻¹ (B.inv_mem hy) g hg'
        have ht' : t ∈ subgroupKernelRestriction π A := hr.symm ▸ ht
        have h := stab A x hx t ht'
        change k.val*g.val*k.val⁻¹ ∈ A
        simpa only [k,t,mul_inv_rev,inv_inv,mul_assoc] using h
      · intro hg
        let t : π.ker := ⟨x⁻¹*(k*g*k⁻¹).val*x,by
          change π (x⁻¹*(k*g*k⁻¹).val*x) = 1
          simp [show π k.val = 1 from k.property,show π g.val = 1 from g.property]⟩
        have ht : t ∈ subgroupKernelRestriction π A := by
          change x⁻¹*(k*g*k⁻¹).val*x ∈ A
          simpa only [inv_inv] using stab A x⁻¹ (A.inv_mem hx) _ hg
        have ht' : t ∈ subgroupKernelRestriction π B := hr ▸ ht
        have h := stab B y hy t ht'
        have hval : y*t.val*y⁻¹ = g.val := by
          change y*(x⁻¹*(x*y⁻¹*g.val*(x*y⁻¹)⁻¹)*x)*y⁻¹ = g.val
          group
        rw [hval] at h
        exact hr.symm ▸ (show g ∈ subgroupKernelRestriction π B from h)
    rw [hNorm,hr] at hk
    have hprod := B.mul_mem (show k.val ∈ B from hk) hy
    simpa only [k,inv_mul_cancel_right] using hprod
  exact le_antisymm (hle him hrest hn) (hle him.symm hrest.symm (hrest ▸ hn))

def wreath_base_kernel_equiv {D M Q I : Type} [Group D] [Group M] [Group Q]
    [MulAction Q I] (φ : D →* M) :
    (WreathProduct.map (Q := Q) (I := I) φ).ker ≃* (I → φ.ker) where
  toFun a i := ⟨a.val.left i,(mem_ker_map.mp a.property).2 i⟩
  invFun f := ⟨⟨fun i => (f i).val,1⟩,mem_ker_map.mpr ⟨rfl,fun i => (f i).property⟩⟩
  left_inv a := by
    apply Subtype.ext
    apply SemidirectProduct.ext
    · rfl
    · exact (mem_ker_map.mp a.property).1.symm
  right_inv _ := rfl
  map_mul' a b := by
    funext i
    apply Subtype.ext
    change a.val.left i * b.val.left (a.val.right⁻¹ • i) = a.val.left i * b.val.left i
    rw [(mem_ker_map.mp a.property).1,inv_one,one_smul]

theorem card_full_subdirect_preimages_le {G Q I S : Type} [Group G] [Group Q]
    [Finite G] [Finite Q] [Finite I] [Group S] [Finite S] [IsSimpleGroup S] (hZ : IsCenterless S)
    (π : G →* Q) (e : π.ker ≃* (I → S)) (L : Subgroup Q) :
    Nat.card {H : Subgroup G // H.map π = L ∧
      IsFullSubdirect ((subgroupKernelRestriction π H).map e.toMonoidHom)} ≤
        (Nat.card I * Nat.card (MulAut S))^Nat.card I := by
  let f (H : {H : Subgroup G // H.map π = L ∧
      IsFullSubdirect ((subgroupKernelRestriction π H).map e.toMonoidHom)}) :
      {K : Subgroup (I → S) // IsFullSubdirect K} :=
    ⟨(subgroupKernelRestriction π H.val).map e.toMonoidHom,H.property.2⟩
  have hi : Function.Injective f := by
    intro H H' he
    apply Subtype.ext
    have hrest := Subgroup.map_injective (f := e.toMonoidHom) e.injective (congrArg Subtype.val he)
    apply subgroup_eq_of_compressed_image_and_self_normalizing π
      (H.property.1.trans H'.property.1.symm) hrest
    apply Subgroup.map_injective (f := e.toMonoidHom) e.injective
    rw [Subgroup.map_equiv_normalizer_eq]
    exact full_subdirect_self_normalizing hZ _ H.property.2
  exact (Nat.card_le_card_of_injective f hi).trans (card_full_subdirect_le hZ)

end Erdos1162
end M658

section M684
open Equiv

namespace Erdos1162

def HasRawCriticalProfile (n : ℕ) (H : Subgroup (Perm (Fin n))) : Prop :=
  ∃ (p : ↥(profileFiber (n/2) (decide (n %2=1))))
    (label : (Σ i : ProfileBlock (decide (n %2=1)) p.val, Fin (profileOrbitDegree i.1)) ≃
      Fin (2 * (n/2) + (decide (n %2=1)).toNat))
    (J : Subgroup (ProfileActionProduct p)), HasFullProfileProductProjections p J ∧
      subgroupDegreeEquiv (degree_from_rank_parity n) (J.map (profileProductChartHom p label)) = H

theorem hasRealizedCriticalProfile_iff_raw (n : ℕ) (H : Subgroup (Perm (Fin n))) :
    HasRealizedCriticalProfile n H ↔ HasRawCriticalProfile n H := by
  constructor
  · rintro ⟨p,l,J,hJ,rfl⟩
    exact ⟨p,profilePointLabel p l,J,hJ,rfl⟩
  · rintro ⟨p,label,J,hJ,hH⟩
    obtain ⟨l,K,hK,he⟩ := exists_normalized_profileProductChart p label J hJ
    exact ⟨p,l,K,hK,(congrArg (subgroupDegreeEquiv (degree_from_rank_parity n)) he).trans hH⟩

end Erdos1162
end M684

section M685
open Equiv

namespace Erdos1162

def HasEvenCriticalOrbitCharts {n : ℕ} (H : Subgroup (Perm (Fin n))) : Prop :=
  ∀ o : Quotient (MulAction.orbitRel H (Fin n)),
    ∃ (i : Fin 6) (e : Fin (profileOrbitDegree i) ≃ OrbitBlock (MulAction.orbitRel H (Fin n)) o),
      i.val < 4 ∧ IsOrbitChart H (profileBlock i).group (fun x => (e x).val)

private theorem p685_exists_profileProduct_of_charts {R : ℕ}
    (H : Subgroup (Perm (Fin (2 * R)))) (p : ↥(profileFiber R false))
    (label : (Σ b : ProfileBlock false p.val, Fin (profileOrbitDegree b.1)) ≃ Fin (2 * R))
    (hcharts : ∀ b : ProfileBlock false p.val,
      IsOrbitChart H (profileBlock b.1).group (fun x => label ⟨b, x⟩)) :
    ∃ J : Subgroup (ProfileActionProduct p), HasFullProfileProductProjections p J ∧
      J.map (profileProductChartHom p label) = H := by
  classical
  let f := profileProductChartHom p label
  have hpoint (t : ProfileActionProduct p) (b : ProfileBlock false p.val)
      (x : Fin (profileOrbitDegree b.1)) :
      f t (label ⟨b, x⟩) = label ⟨b, (t b).val x⟩ :=
    labelledPermHom_apply_block label _ b x
  have hrestrict (g : H) : ∃ t : ProfileActionProduct p, f t = g.val := by
    have h (b : ProfileBlock false p.val) :
        ∃ a : (profileBlock b.1).group, ∀ x, g.val (label ⟨b, x⟩) = label ⟨b, a.val x⟩ :=
      (hcharts b).restrict g
    choose t ht using h
    refine ⟨t, ?_⟩
    apply Equiv.ext
    intro z
    obtain ⟨⟨b, x⟩, rfl⟩ := label.surjective z
    exact (hpoint t b x).trans (ht b x).symm
  refine ⟨H.comap f, ?_, ?_⟩
  · intro b a
    obtain ⟨g, hg⟩ := (hcharts b).lift a
    obtain ⟨t, ht⟩ := hrestrict g
    refine ⟨⟨t, show f t ∈ H from ht.symm ▸ g.property⟩, ?_⟩
    apply Subtype.ext
    apply Equiv.ext
    intro x
    exact (hcharts b).injective
      ((hpoint t b x).symm.trans ((congrArg (fun v : Perm (Fin (2 * R)) =>
        v (label ⟨b, x⟩)) ht).trans (hg x)))
  · ext g
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact ht
    · intro hg
      obtain ⟨t, ht⟩ := hrestrict ⟨g, hg⟩
      exact ⟨t, show f t ∈ H from ht.symm ▸ hg, ht⟩

theorem exists_even_profileProductChart {R : ℕ}
    (H : Subgroup (Perm (Fin (2 * R)))) (h : HasEvenCriticalOrbitCharts H) :
    ∃ (p : ↥(profileFiber R false))
      (label : (Σ b : ProfileBlock false p.val, Fin (profileOrbitDegree b.1)) ≃ Fin (2 * R))
      (J : Subgroup (ProfileActionProduct p)),
      HasFullProfileProductProjections p J ∧ J.map (profileProductChartHom p label) = H := by
  classical
  let π := MulAction.orbitRel H (Fin (2 * R))
  change ∀ o : Quotient π, ∃ (i : Fin 6) (e : Fin (profileOrbitDegree i) ≃ OrbitBlock π o),
    i.val < 4 ∧ IsOrbitChart H (profileBlock i).group (fun x => (e x).val) at h
  choose kind localLabel hkind hlocal using h
  let F (i : Fin 6) := {o : Quotient π // kind o = i}
  let m (i : Fin 6) := Nat.card (F i)
  let enumerate (i : Fin 6) : Fin (m i) ≃ F i :=
    (Finite.equivFinOfCardEq (show Nat.card (F i) = m i from rfl)).symm
  let chartOnOrbit (i : Fin 6) (o : F i) : Fin (profileOrbitDegree i) ≃ OrbitBlock π o.val := by
    rcases o with ⟨c, rfl⟩
    exact localLabel c
  have hlocal' (i : Fin 6) (o : F i) :
      IsOrbitChart H (profileBlock i).group (fun x => (chartOnOrbit i o x).val) := by
    rcases o with ⟨c, rfl⟩
    exact hlocal c
  let chart (a : Fin 6 → ℕ) (e : ∀ i, Fin (a i) ≃ F i) :
      (Σ b : (Σ i : Fin 6, Fin (a i)), Fin (profileOrbitDegree b.1)) ≃ Fin (2 * R) :=
    (Equiv.sigmaCongr
      ((Equiv.sigmaCongrRight e).trans (Equiv.sigmaFiberEquiv kind))
      (fun b => chartOnOrbit b.1 (e b.1 b.2))).trans (orbitBlockLabel π)
  have hcard : (∑ i : Fin 6, m i * profileOrbitDegree i) = 2 * R := by
    let reassociate : (Σ i : Fin 6, Fin (m i) × Fin (profileOrbitDegree i)) ≃
        (Σ b : (Σ i : Fin 6, Fin (m i)), Fin (profileOrbitDegree b.1)) :=
      ⟨fun ⟨i, j, x⟩ => ⟨⟨i, j⟩, x⟩, fun ⟨⟨i, j⟩, x⟩ => ⟨i, j, x⟩,
        fun _ => rfl, fun _ => rfl⟩
    simpa only [Nat.card_sigma, Nat.card_prod, Nat.card_fin] using
      Nat.card_congr (reassociate.trans (chart m enumerate))
  have hzero (i : Fin 6) (hi : ¬ i.val < 4) : m i = 0 := by
    let : IsEmpty (F i) := ⟨fun o => hi (o.property ▸ hkind o.val)⟩
    exact Nat.card_of_isEmpty
  have hfour : m 4 = 0 := hzero 4 (by decide)
  have hfive : m 5 = 0 := hzero 5 (by decide)
  let raw : OrbitProfile := ((((m 0, m 1), m 2), m 3), false)
  have hraw : raw ∈ profileFiber R false := by
    apply mem_profileFiber.mpr
    refine ⟨by simp [raw], ?_⟩
    simp [Fin.sum_univ_succ, profileOrbitDegree, hfour, hfive] at hcard
    simp [raw, profileRank, lightDegree]
    omega
  let p : ↥(profileFiber R false) := ⟨raw, hraw⟩
  have hmult (i : Fin 6) : profileMultiplicity false p.val i = m i := by
    fin_cases i <;> simp [p, raw, profileMultiplicity, hfour, hfive]
  let e (i : Fin 6) : Fin (profileMultiplicity false p.val i) ≃ F i :=
    (finCongr (hmult i)).trans (enumerate i)
  let label := chart (profileMultiplicity false p.val) e
  have hcharts (b : ProfileBlock false p.val) :
      IsOrbitChart H (profileBlock b.1).group (fun x => label ⟨b, x⟩) :=
    hlocal' b.1 (e b.1 b.2)
  obtain ⟨J, hJ, heq⟩ := p685_exists_profileProduct_of_charts H p label hcharts
  exact ⟨p, label, J, hJ, heq⟩

end Erdos1162
end M685

section M701
namespace Erdos1162

variable {R : ℕ}

noncomputable def evenCriticalBinaryQuotient (p : ↥(profileFiber R false)) :
    ProfileActionProduct p →* Multiplicative (Fin R → ZMod 2) :=
  (configurationQuotientEquiv p).symm.toMonoidHom.comp (profileProductQuotient p)

theorem evenCriticalBinaryQuotient_coordinate (p : ↥(profileFiber R false))
    (g : ProfileActionProduct p) (i : ProfileBlock false p.val) :
    configurationProjection p i ((evenCriticalBinaryQuotient p) g).toAdd =
      (((profileBlock i.1).quotient) (g i)).toAdd :=
  congrArg (fun x => (x i).toAdd)
    ((configurationQuotientEquiv p).apply_symm_apply (profileProductQuotient p g))

theorem evenCriticalBinaryQuotient_mem_ker (p : ↥(profileFiber R false))
    (g : ProfileActionProduct p) : g ∈ (evenCriticalBinaryQuotient p).ker ↔
      ∀ i, g i ∈ (profileBlock i.1).quotient.ker := by
  change (configurationQuotientEquiv p).symm (profileProductQuotient p g) = 1 ↔
    ∀ i, (profileBlock i.1).quotient (g i) = 1
  rw [← (configurationQuotientEquiv p).symm.map_one, (configurationQuotientEquiv p).symm.injective.eq_iff]
  exact funext_iff

theorem evenCriticalBinaryQuotient_ker (p : ↥(profileFiber R false)) :
    (evenCriticalBinaryQuotient p).ker = (profileProductQuotient p).ker :=
  Subgroup.ext fun g => (evenCriticalBinaryQuotient_mem_ker p g).trans funext_iff.symm

theorem evenCriticalBinaryQuotient_square_mem (p : ↥(profileFiber R false))
    (g : ProfileActionProduct p) : g^2 ∈ (evenCriticalBinaryQuotient p).ker := by
  rw [MonoidHom.mem_ker, map_pow, pow_two]
  apply Multiplicative.toAdd.injective
  change (((evenCriticalBinaryQuotient p) g).toAdd + ((evenCriticalBinaryQuotient p) g).toAdd) = 0
  exact ZModModule.add_self _

noncomputable def evenCriticalKernelElement (p : ↥(profileFiber R false))
    (b : EvenQuadraticBlock p → ZMod 2) : ProfileActionProduct p :=
  fun i => if h : i.1 = 0 ∨ i.1 = 3 then
    ((profileQuadraticFactor i.1 h).kernelEquiv (Multiplicative.ofAdd (b ⟨i,h⟩))).val else 1

theorem evenCriticalKernelElement_mem (p : ↥(profileFiber R false))
    (b : EvenQuadraticBlock p → ZMod 2) :
    evenCriticalKernelElement p b ∈ (evenCriticalBinaryQuotient p).ker := by
  rw [evenCriticalBinaryQuotient_mem_ker]
  intro i
  by_cases hi : i.1 = 0 ∨ i.1 = 3
  · rw [evenCriticalKernelElement, dite_eq_left hi]
    exact Subtype.property _
  · rw [evenCriticalKernelElement, dite_eq_right hi]
    exact Subgroup.one_mem _

noncomputable def evenCriticalKernelEquiv (p : ↥(profileFiber R false)) :
    Multiplicative (EvenQuadraticBlock p → ZMod 2) ≃* (evenCriticalBinaryQuotient p).ker := by
  let f : Multiplicative (EvenQuadraticBlock p → ZMod 2) →* (evenCriticalBinaryQuotient p).ker :=
    { toFun := fun b => ⟨evenCriticalKernelElement p b.toAdd, evenCriticalKernelElement_mem p b.toAdd⟩
      map_one' := by
        apply Subtype.ext
        funext i
        change evenCriticalKernelElement p 0 i = 1
        by_cases hi : i.1 = 0 ∨ i.1 = 3
        · rw [evenCriticalKernelElement, dite_eq_left hi]
          exact congrArg Subtype.val ((profileQuadraticFactor i.1 hi).kernelEquiv.map_one)
        · rw [evenCriticalKernelElement, dite_eq_right hi]
      map_mul' := by
        intro x y
        apply Subtype.ext
        funext i
        change evenCriticalKernelElement p (x.toAdd+y.toAdd) i =
          evenCriticalKernelElement p x.toAdd i * evenCriticalKernelElement p y.toAdd i
        by_cases hi : i.1 = 0 ∨ i.1 = 3
        · simp only [evenCriticalKernelElement, dite_eq_left hi]
          exact congrArg Subtype.val ((profileQuadraticFactor i.1 hi).kernelEquiv.map_mul
            (Multiplicative.ofAdd (x.toAdd ⟨i,hi⟩)) (Multiplicative.ofAdd (y.toAdd ⟨i,hi⟩)))
        · simp [evenCriticalKernelElement, hi] }
  apply MulEquiv.ofBijective f
  constructor
  · intro x y h
    apply Multiplicative.toAdd.injective
    funext i
    have he := congrFun (congrArg Subtype.val h) i.val
    change evenCriticalKernelElement p x.toAdd i.val = evenCriticalKernelElement p y.toAdd i.val at he
    simp only [evenCriticalKernelElement, dite_eq_left i.property] at he
    apply Multiplicative.ofAdd.injective
    exact (profileQuadraticFactor i.val.1 i.property).kernelEquiv.injective (Subtype.ext he)
  · intro g
    let z (i : EvenQuadraticBlock p) : (profileBlock i.val.1).quotient.ker :=
      ⟨g.val i.val, (evenCriticalBinaryQuotient_mem_ker p g.val).mp g.property i.val⟩
    let x (i : EvenQuadraticBlock p) :=
      ((profileQuadraticFactor i.val.1 i.property).kernelEquiv.symm (z i)).toAdd
    refine ⟨Multiplicative.ofAdd x, Subtype.ext ?_⟩
    funext i
    change evenCriticalKernelElement p x i = g.val i
    by_cases hi : i.1 = 0 ∨ i.1 = 3
    · rw [evenCriticalKernelElement, dite_eq_left hi]
      exact congrArg Subtype.val ((profileQuadraticFactor i.1 hi).kernelEquiv.apply_symm_apply (z ⟨i,hi⟩))
    · rw [evenCriticalKernelElement, dite_eq_right hi]
      exact (even_profile_block_kernel_eq_one i.1 hi (evenProfileBlock_ne_four p i)
        (g.val i) ((evenCriticalBinaryQuotient_mem_ker p g.val).mp g.property i)).symm

@[simp] theorem evenCriticalKernelEquiv_val (p : ↥(profileFiber R false))
    (b : Multiplicative (EvenQuadraticBlock p → ZMod 2)) :
    (evenCriticalKernelEquiv p b).val = evenCriticalKernelElement p b.toAdd := rfl

noncomputable def evenCriticalQuadratics (p : ↥(profileFiber R false))
    (i : EvenQuadraticBlock p) : QuadraticForm (ZMod 2) (Fin (profileOrbitRank i.val.1) → ZMod 2) :=
  (profileQuadraticFactor i.val.1 i.property).quadratic

theorem evenCriticalKernelEquiv_square (p : ↥(profileFiber R false)) (g : ProfileActionProduct p) :
    (evenCriticalKernelEquiv p (Multiplicative.ofAdd (fun i => evenCriticalQuadratics p i
      ((evenCriticalQuotientChart p ((evenCriticalBinaryQuotient p) g).toAdd).2 i)))).val = g^2 := by
  rw [evenCriticalKernelEquiv_val]
  funext i
  by_cases hi : i.1 = 0 ∨ i.1 = 3
  · simp only [evenCriticalKernelElement, dite_eq_left hi, toAdd_ofAdd,
      ProfileQuadraticFactor.kernelEquiv_apply, evenCriticalQuotientChart_snd_apply]
    change (profileQuadraticFactor i.1 hi).flip.val ^
      ((profileQuadraticFactor i.1 hi).quadratic
        (configurationProjection p i ((evenCriticalBinaryQuotient p) g).toAdd)).val = (g i)^2
    rw [evenCriticalBinaryQuotient_coordinate]
    exact ((profileQuadraticFactor i.1 hi).square (g i)).symm
  · simp only [evenCriticalKernelElement, dite_eq_right hi]
    exact (even_profile_block_kernel_eq_one i.1 hi (evenProfileBlock_ne_four p i) ((g^2) i)
      ((evenCriticalBinaryQuotient_mem_ker p (g^2)).mp (evenCriticalBinaryQuotient_square_mem p g) i)).symm

theorem evenCriticalBinaryImage_full (p : ↥(profileFiber R false))
    (J : Subgroup (ProfileActionProduct p)) (hJ : HasFullProfileProductProjections p J)
    (U : Submodule (ZMod 2) (Fin R → ZMod 2))
    (hU : J.map (evenCriticalBinaryQuotient p) = U.toAddSubgroup.toSubgroup)
    (i : EvenQuadraticBlock p) : Function.Surjective (fun u : U => (evenCriticalQuotientChart p u.val).2 i) := by
  intro v
  obtain ⟨g,hg⟩ := (profileBlock i.val.1).quotient_surjective (Multiplicative.ofAdd v)
  obtain ⟨x,hx⟩ := hJ i.val g
  have hm : ((evenCriticalBinaryQuotient p) x.val).toAdd ∈ U := by
    change (evenCriticalBinaryQuotient p) x.val ∈ U.toAddSubgroup.toSubgroup
    rw [← hU]
    exact Subgroup.mem_map_of_mem _ x.property
  refine ⟨⟨_,hm⟩, ?_⟩
  change (evenCriticalQuotientChart p ((evenCriticalBinaryQuotient p) x.val).toAdd).2 i = v
  rw [evenCriticalQuotientChart_snd_apply]
  change x.val i.val = g at hx
  change configurationProjection p i.val ((evenCriticalBinaryQuotient p) x.val).toAdd = v
  rw [evenCriticalBinaryQuotient_coordinate, hx, hg]
  rfl

theorem evenCriticalQuadratics_fibre_bound (p : ↥(profileFiber R false)) (k : ℕ) :
    PullbackMultiplicityAtMost (evenCriticalQuadratics p) (2^16) (Fin k → ZMod 2) := by
  intro i q
  exact (profileQuadraticFactor i.val.1 i.property).card_surjective_pullback_le k q

end Erdos1162
end M701

section M721
open Equiv Filter MulAction
open scoped BigOperators

namespace Erdos1162

def EvenRemainderHasPolynomialForwardBounds : Prop :=
  ∀ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop, Even n →
    subgroupFamilyRatio n (fun H => H ∉ Set.range (configurationEmbedding n)) ≤
      C/((n+1:ℕ):ℝ)^k *
        (1+∑ m ∈ Finset.range (n+1), subgroupFamilyRatio m (fun _ => True))

private theorem joint_projection_error_le_inverse_pow (w k : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ n : ℕ in atTop,
      10*(2:ℝ)^(4*w)*(w+1)*((n:ℝ)+1)^w*(2:ℝ)^(-(n:ℝ)/8) ≤
        B/((n+1:ℕ):ℝ)^k := by
  let C : ℝ := 10*(2:ℝ)^(4*w)*(w+1)
  let B : ℝ := C*(2:ℝ)^(w+k)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨B,by positivity,?_⟩
  filter_upwards [
    eventually_shifted_pow_le_mul_two_rpow 1 (w+k) (show (0:ℝ) < 1/8 by norm_num)]
    with n hn
  let b : ℝ := (n:ℝ)+1
  have hb : 0 < b := by dsimp [b]; positivity
  have hs : (2:ℝ)^(-((1/8:ℝ)/2)*n) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
      (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (Nat.cast_nonneg _))
  have hp : b^(w+k)*(2:ℝ)^(-(n:ℝ)/8) ≤ (2:ℝ)^(w+k) := by
    rw [show -(n:ℝ)/8 = -(1/8:ℝ)*n by ring]
    have h := (mul_le_of_le_one_right (show (0:ℝ) ≤ (2:ℝ)^(w+k) by positivity) hs)
    apply le_trans _ h
    have hn' := mul_le_mul_of_nonneg_right hn (by positivity : (0:ℝ) ≤ (2:ℝ)^(-(1/8:ℝ)*n))
    rw [mul_assoc,← Real.rpow_add (by norm_num),
      show (1/8:ℝ)*n/2+-(1/8:ℝ)*n = -((1/8:ℝ)/2)*n by ring] at hn'
    simpa only [b,Nat.cast_add,Nat.cast_one,Nat.reduceAdd,Nat.cast_ofNat] using hn'
  rw [Nat.cast_add,Nat.cast_one]
  change C*b^w*(2:ℝ)^(-(n:ℝ)/8) ≤ B/b^k
  apply (le_div_iff₀ (pow_pos hb _)).mpr
  calc
    _ = C*(b^(w+k)*(2:ℝ)^(-(n:ℝ)/8)) := by rw [pow_add]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hp hC

theorem primitive_nonabelian_minimal_normal_odd_ambient_row
    {w : ℕ} (hw : 13 ≤ w) (U : Subgroup (Perm (Fin w))) (hU : IsPreprimitive U (Fin w))
    (x : Fin w) (M : Subgroup U) [M.Normal]
    (hmin : ∀ K : Subgroup U, K.Normal → K ≤ M → K = ⊥ ∨ K = M)
    (hnc : ¬ IsMulCommutative M) (heven : EvenRemainderHasPolynomialForwardBounds) :
    ∀ k : ℕ, ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop, Odd n →
      subgroupFamilyRatio n (fun H => ∃ u, InducesLocalAction H u U) ≤
        K/((n+1:ℕ):ℝ)^k * (1+∑ m ∈ Finset.range n, subgroupFamilyRatio m (fun _ => True)) := by
  let : IsPretransitive M (Fin w) := primitive_nonabelian_normal_isPretransitive U hU M hnc
  obtain ⟨D⟩ := nonempty_directPowerDecomposition_of_minimal M hnc hmin
  let L : Subgroup (Perm (Fin (w-1))) := pointStabilizerComparator U x
  obtain ⟨f,hf⟩ := quotient_has_point_stabilizer_comparator U x M
  let A := semisimpleCoverWeight (U ⧸ M) D 0
  let d := 2*D.n
  let P (n : ℕ) (H : Subgroup (Perm (Fin n))) := ∃ u, InducesLocalAction H u L
  let a (n : ℕ) := subgroupFamilyRatio n (fun _ => True)
  have ha (n : ℕ) : 0 ≤ a n := familyRatio_nonneg n _
  have hcomp (b : ℕ) (J : Subgroup (Perm (Fin b))) :
      Nat.card (OrbitQuotientMap J U) ≤ (A*(b+1)^d)*Nat.card (OrbitQuotientMap J L) := by
    simpa only [A,d,semisimpleCoverWeight,Nat.zero_add,one_pow,mul_one] using
      orbitQuotientMap_le_semisimple_cover J M D L f hf
  have hpre := subgroupFamilyRatio_le_marked_predecessor (D := A) (d := d)
    (show 0 < w by omega) U L P (fun _ _ h => h) hcomp
  refine odd_forward_row_of_even_predecessor a (fun n => subgroupFamilyRatio n (P n))
    (fun n => subgroupFamilyRatio n (fun H => ∃ u, InducesLocalAction H u U)) ha
    (w+d+3) (64*(A:ℝ)) (mul_nonneg (by norm_num) (Nat.cast_nonneg _))
    (hpre.mono fun _ h _ => h) ?_
  intro k
  obtain ⟨C,hC,hCbound⟩ := heven k
  obtain ⟨B,hB,hBbound⟩ := joint_projection_error_le_inverse_pow w k
  refine ⟨C+B,add_nonneg hC hB,?_⟩
  filter_upwards [hCbound,hBbound] with n hn hBbound hpar
  let b : ℝ := ((n+1:ℕ):ℝ)^k
  let S : ℝ := 1+∑ m ∈ Finset.range (n+1), a m
  have hS : 1 ≤ S := by
    dsimp only [S]
    linarith only [Finset.sum_nonneg (s := Finset.range (n+1)) (fun m _ => ha m)]
  have hb : 0 < b := pow_pos (Nat.cast_pos.mpr (Nat.succ_pos n)) _
  have he := even_pointStabilizer_ratio_le_outside_canonical hpar hw U hU x
  apply he.trans
  change _ ≤ (C+B)/b*S
  calc
    _ ≤ C/b*S+B/b := add_le_add (hn hpar) hBbound
    _ ≤ C/b*S+B/b*S := add_le_add le_rfl (le_mul_of_one_le_right (div_nonneg hB hb.le) hS)
    _ = _ := by rw [add_div,add_mul]

end Erdos1162
end M721

section M739
open Equiv Filter MulAction
open scoped BigOperators Pointwise

namespace Erdos1162

theorem original_block_strict_cover {v : ℕ} {X : Type} [Finite X]
    (U : Subgroup (Perm (Fin (v+2)))) [MulAction U X] [IsPretransitive U X]
    (b : Fin (v+2) → X) (hb : ∀ (a : U) y, b (a • y) = a • b y) (x₀ : X)
    (hr : 2 ≤ Nat.card (b ⁻¹' {x₀})) (hs : 2 ≤ Nat.card X)
    (S : Subgroup (inducedGroup (stabilizer U (b ⁻¹' {x₀})) (b ⁻¹' {x₀}))) [S.Normal] [IsPretransitive S (b ⁻¹' {x₀})]
    (D : DirectPowerDecomposition S) :
    HasStrictSemisimpleCover U ∨
      ∃ C : Subgroup (Perm (Fin v)), ∃ f : C →* U, Function.Surjective f := by
  obtain ⟨E,hE,⟨n,⟨e⟩⟩,C,f,hf⟩ := original_block_quotient_cover U b hb x₀ hr hs S D
  cases n with
  | zero =>
    right
    have hbot : E = ⊥ := by
      apply le_antisymm _ bot_le
      intro g hg
      have h : (⟨g,hg⟩ : E) = 1 := e.injective (Subsingleton.elim _ _)
      exact congrArg Subtype.val h
    subst E
    exact ⟨C,QuotientGroup.quotientBot.toMonoidHom.comp f,
      QuotientGroup.quotientBot.surjective.comp hf⟩
  | succ n =>
    left
    refine HasStrictSemisimpleCover.of_quotient_cover U E ?_ (by omega) C f hf
    exact {
      T := D.T, n := n+1, n_pos := Nat.succ_pos _, equiv := e }

theorem nonaffine_original_block_strict_cover {v : ℕ} {X : Type} [Finite X]
    (U : Subgroup (Perm (Fin (v+2)))) [MulAction U X] [IsPretransitive U X]
    (b : Fin (v+2) → X) (hb : ∀ (a : U) y, b (a • y) = a • b y) (x₀ : X)
    (hr : 2 ≤ Nat.card (b ⁻¹' {x₀})) (hs : 2 ≤ Nat.card X)
    (S : Subgroup (inducedGroup (stabilizer U (b ⁻¹' {x₀})) (b ⁻¹' {x₀}))) [S.Normal]
    (hP : IsPreprimitive (inducedGroup (stabilizer U (b ⁻¹' {x₀})) (b ⁻¹' {x₀})) (b ⁻¹' {x₀}))
    (hmin : ∀ K : Subgroup (inducedGroup (stabilizer U (b ⁻¹' {x₀})) (b ⁻¹' {x₀})), K.Normal → K ≤ S → K = ⊥ ∨ K = S)
    (hnc : ¬ IsMulCommutative S) :
    HasStrictSemisimpleCover U ∨
      ∃ C : Subgroup (Perm (Fin v)), ∃ f : C →* U, Function.Surjective f := by
  let : IsPreprimitive (inducedGroup (stabilizer U (b ⁻¹' {x₀})) (b ⁻¹' {x₀})) (b ⁻¹' {x₀}) := hP
  have hfixed : fixedPoints S (b ⁻¹' {x₀}) ≠ Set.univ := by
    intro h
    have hone (m : S) : m = 1 := by
      apply Subtype.ext
      apply Subtype.ext
      apply Equiv.ext
      intro x
      have hx : x ∈ fixedPoints S (b ⁻¹' {x₀}) := by rw [h]; exact Set.mem_univ _
      exact (mem_fixedPoints.mp hx) m
    exact hnc ⟨⟨fun x y => by rw [hone x,one_mul,mul_one]⟩⟩
  let : IsPretransitive S (b ⁻¹' {x₀}) := IsQuasiPreprimitive.isPretransitive_of_normal hfixed
  obtain ⟨D⟩ := nonempty_directPowerDecomposition_of_minimal S hnc hmin
  exact original_block_strict_cover U b hb x₀ hr hs S D

theorem direct_cover_two_label_forward_row {v : ℕ} (U : Subgroup (Equiv.Perm (Fin (v+2))))
    (C : Subgroup (Equiv.Perm (Fin v))) (p : C →* U) (hp : Function.Surjective p)
    (hcoarse : ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop,
      (Nat.card (Subgroup (Equiv.Perm (Fin n))):ℝ) ≤ (2:ℝ)^((1/16+δ)*(n:ℝ)^2)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop,
      subgroupFamilyRatio n (fun H => ∃ u, InducesLocalAction H u U) ≤
        K*(2:ℝ)^(-(1/256:ℝ)*n)/n * ∑ m ∈ Finset.range n, (fun n : ℕ => subgroupFamilyRatio n (fun _ => True)) m := by
  have hv : (v:ℝ)+1 ≤ 2*(((v+2)/2:ℕ):ℝ) := by
    exact_mod_cast (show v+1 ≤ 2*((v+2)/2) by omega)
  have hwgt (b : ℕ) (J : Subgroup (Equiv.Perm (Fin b))) :
      (Nat.card (OrbitQuotientMap J U):ℝ) ≤
        (1:ℝ)*((b+1:ℕ):ℝ)^0*(2:ℝ)^((0:ℝ)*b)*Nat.card (OrbitQuotientMap J C) := by
    simpa using (show (Nat.card (OrbitQuotientMap J U):ℝ) ≤ Nat.card (OrbitQuotientMap J C) by
      exact_mod_cast orbitQuotientMap_card_le_of_surjective J p hp)
  obtain ⟨K,hK,hrow⟩ := strict_width_quotient_comparison_recurrence (v+2) v 0 U C 1 0
    (by norm_num) (by linarith) (Eventually.of_forall hwgt) hcoarse
  refine ⟨K,hK,forward_row_of_strict_quotient_recurrence (by omega) U hK ?_⟩
  filter_upwards [hrow] with b hb
  apply hb.trans
  apply mul_le_mul_of_nonneg_right _ (div_nonneg (Nat.cast_nonneg _) (subgroupCountBenchmark_pos b).le)
  apply mul_le_mul_of_nonneg_left _ hK
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  exact mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg b)

theorem nonaffine_original_block_forward_row {v : ℕ} {X : Type} [Finite X]
    (U : Subgroup (Perm (Fin (v+2)))) [MulAction U X] [IsPretransitive U X]
    (b : Fin (v+2) → X) (hb : ∀ (a : U) y, b (a • y) = a • b y) (x₀ : X)
    (hr : 2 ≤ Nat.card (b ⁻¹' {x₀})) (hs : 2 ≤ Nat.card X)
    (S : Subgroup (inducedGroup (stabilizer U (b ⁻¹' {x₀})) (b ⁻¹' {x₀}))) [S.Normal]
    (hP : IsPreprimitive (inducedGroup (stabilizer U (b ⁻¹' {x₀})) (b ⁻¹' {x₀})) (b ⁻¹' {x₀}))
    (hmin : ∀ K : Subgroup (inducedGroup (stabilizer U (b ⁻¹' {x₀})) (b ⁻¹' {x₀})), K.Normal → K ≤ S → K = ⊥ ∨ K = S)
    (hnc : ¬ IsMulCommutative S)
    (hcoarse : ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop,
      (Nat.card (Subgroup (Perm (Fin n))):ℝ) ≤ (2:ℝ)^((1/16+δ)*(n:ℝ)^2)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop,
      subgroupFamilyRatio n (fun H => ∃ u, InducesLocalAction H u U) ≤
        K*(2:ℝ)^(-(1/256:ℝ)*n)/n * ∑ m ∈ Finset.range n, (fun n : ℕ => subgroupFamilyRatio n (fun _ => True)) m := by
  rcases nonaffine_original_block_strict_cover U b hb x₀ hr hs S hP hmin hnc with h | ⟨C,p,hp⟩
  · exact strict_semisimple_cover_forward_row U h hcoarse
  · exact direct_cover_two_label_forward_row U C p hp hcoarse

end Erdos1162
end M739

section M763
open Equiv Filter
open scoped BigOperators

namespace Erdos1162

theorem shifted_short_orbit_pointing_budget {w v : ℕ} (hv : v ≤ w)
    (D a c : ℝ) (hD : 0 ≤ D) (ha : 0 ≤ a) (hc : 0 < c)
    (hmargin : 2*c ≤ ((((w-v)/2:ℕ):ℝ)/4-a)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ b : ℕ in atTop,
      ((b+w).descFactorial w:ℝ)*(D*(2:ℝ)^(a*b))*(fun n : ℕ => Nat.card (Subgroup (Perm (Fin n)))) (b+v) /
        subgroupCountBenchmark (b+w) ≤ K*(2:ℝ)^(-(c/2)*b)*(fun n : ℕ => subgroupFamilyRatio n (fun _ => True)) (b+v) := by
  let s := w-v
  obtain ⟨K,hK,hcold⟩ := strict_width_cold_budget s D a hD (by dsimp [s]; linarith)
  refine ⟨K*((v+1:ℕ):ℝ)^v,by positivity,?_⟩
  filter_upwards [(tendsto_add_atTop_nat v).eventually hcold,
    eventually_shifted_pow_le_mul_two_rpow v v hc] with b hb hp
  replace hp : ((b+v:ℕ):ℝ)^v*(2:ℝ)^(-c*b) ≤ ((v+1:ℕ):ℝ)^v*(2:ℝ)^(-(c/2)*b) := by
    have h := mul_le_mul_of_nonneg_right hp (by positivity : (0:ℝ) ≤ (2:ℝ)^(-c*b))
    rwa [mul_assoc,← Real.rpow_add (by norm_num),show c*b/2+-c*b = -(c/2)*b by ring] at h
  have hdegree : b+v+s = b+w := by dsimp [s]; omega
  have hfactor : ((b+w).descFactorial w:ℝ) =
      ((b+v).descFactorial v:ℝ)*((b+w).descFactorial s:ℝ) := by
    have h := (Nat.descFactorial_mul_descFactorial (n := b+w) (show s ≤ w by dsimp [s]; omega)).symm
    rw [show b+w-s=b+v by dsimp [s]; omega, show w-s=v by dsimp [s]; omega] at h
    exact_mod_cast h
  have hbR : (b:ℝ) ≤ ((b+v:ℕ):ℝ) := by exact_mod_cast Nat.le_add_right b v
  have hvalue : (2:ℝ)^(a*b) ≤ (2:ℝ)^(a*((b+v:ℕ):ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (mul_le_mul_of_nonneg_left hbR ha)
  have hrate : (2:ℝ)^(-((((s/2:ℕ):ℝ)/4-a)/2)*((b+v:ℕ):ℝ)) ≤ (2:ℝ)^(-c*b) := by
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    have hs : c ≤ ((((s/2:ℕ):ℝ)/4-a)/2) := by dsimp [s]; linarith
    have h := mul_le_mul hs hbR (Nat.cast_nonneg b) (hc.le.trans hs)
    linarith
  have hdesc : ((b+v).descFactorial v:ℝ) ≤ ((b+v:ℕ):ℝ)^v := by
    exact_mod_cast Nat.descFactorial_le_pow (b+v) v
  have htotal : ((fun n : ℕ => Nat.card (Subgroup (Perm (Fin n)))) (b+v):ℝ) / subgroupCountBenchmark (b+v) = (fun n : ℕ => subgroupFamilyRatio n (fun _ => True)) (b+v) := by
    simp [subgroupFamilyRatio]
  have hbound : ((b+w).descFactorial s:ℝ)*(D*(2:ℝ)^(a*b))*(fun n : ℕ => Nat.card (Subgroup (Perm (Fin n)))) (b+v) /
      subgroupCountBenchmark (b+w) ≤ K*(2:ℝ)^(-c*b)*(fun n : ℕ => subgroupFamilyRatio n (fun _ => True)) (b+v) := by
    rw [hdegree] at hb
    calc
      _ ≤ ((b+w).descFactorial s:ℝ)*(D*(2:ℝ)^(a*((b+v:ℕ):ℝ)))*(fun n : ℕ => Nat.card (Subgroup (Perm (Fin n)))) (b+v) /
          subgroupCountBenchmark (b+w) := by
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hvalue hD) (Nat.cast_nonneg _))
          (Nat.cast_nonneg _)) (subgroupCountBenchmark_pos _).le
      _ ≤ K*(2:ℝ)^(-((((s/2:ℕ):ℝ)/4-a)/2)*((b+v:ℕ):ℝ))*
          (((fun n : ℕ => Nat.card (Subgroup (Perm (Fin n)))) (b+v):ℝ) / subgroupCountBenchmark (b+v)) := hb
      _ = K*(2:ℝ)^(-((((s/2:ℕ):ℝ)/4-a)/2)*((b+v:ℕ):ℝ))*(fun n : ℕ => subgroupFamilyRatio n (fun _ => True)) (b+v) := by rw [htotal]
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrate hK) (familyRatio_nonneg ..)
  calc
    _ = ((b+v).descFactorial v:ℝ)*(((b+w).descFactorial s:ℝ)*(D*(2:ℝ)^(a*b))*
        (fun n : ℕ => Nat.card (Subgroup (Perm (Fin n)))) (b+v)/subgroupCountBenchmark (b+w)) := by rw [hfactor]; ring
    _ ≤ ((b+v).descFactorial v:ℝ)*(K*(2:ℝ)^(-c*b)*(fun n : ℕ => subgroupFamilyRatio n (fun _ => True)) (b+v)) :=
      mul_le_mul_of_nonneg_left hbound (Nat.cast_nonneg _)
    _ ≤ K*((((b+v:ℕ):ℝ)^v)*(2:ℝ)^(-c*b))*(fun n : ℕ => subgroupFamilyRatio n (fun _ => True)) (b+v) := by
      have hnonneg : 0 ≤ K*(2:ℝ)^(-c*b)*(fun n : ℕ => subgroupFamilyRatio n (fun _ => True)) (b+v) :=
        mul_nonneg (by positivity) (familyRatio_nonneg ..)
      exact (mul_le_mul_of_nonneg_right hdesc hnonneg).trans_eq (by ring)
    _ ≤ _ := (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp hK)
      (familyRatio_nonneg ..)).trans_eq (by ring)

theorem multiplicative_short_orbit_comparison_forward_row {w v : ℕ}
    (hv : v < w) (U : Subgroup (Perm (Fin w))) (V : Subgroup (Perm (Fin v)))
    (D a : ℝ) (hD : 0 ≤ D) (ha : 0 ≤ a) (hmargin : 1/16 ≤ (((w-v)/2:ℕ):ℝ)/4-a)
    (hcomp : ∀ b (J : Subgroup (Perm (Fin b))), (Nat.card (OrbitQuotientMap J U):ℝ) ≤
      D*(2:ℝ)^(a*b)*Nat.card (OrbitQuotientMap J V)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop,
      subgroupFamilyRatio n (fun H => ∃ u, InducesLocalAction H u U) ≤
        K*(2:ℝ)^(-(1/256:ℝ)*n)/n * ∑ m ∈ Finset.range n,(fun n : ℕ => subgroupFamilyRatio n (fun _ => True)) m := by
  obtain ⟨K,hK,hbudget⟩ := shifted_short_orbit_pointing_budget hv.le D a (1/32)
    hD ha (by norm_num) (by linarith)
  have hrow : ∀ᶠ b : ℕ in atTop,
      subgroupFamilyRatio (b+w) (fun H => ∃ u, InducesLocalAction H u U) ≤
        K*(2:ℝ)^(-(1/64:ℝ)*b)*(fun n : ℕ => subgroupFamilyRatio n (fun _ => True)) (b+v) := by
    classical
    filter_upwards [hbudget] with b hb
    have htail : (∑ J : Subgroup (Perm (Fin b)), (Nat.card (OrbitQuotientMap J V):ℝ)) ≤ (fun n : ℕ => Nat.card (Subgroup (Perm (Fin n)))) (b+v) := by
      have h : (∑ J : Subgroup (Perm (Fin b)), Nat.card (OrbitQuotientMap J V)) ≤
          (fun n : ℕ => Nat.card (Subgroup (Perm (Fin n)))) (b+v) := by
        have h := orbitQuotientMap_tail_le b v 0 0 V
        rw [show b+((0:ℕ)+1)*v=b+v by simp] at h
        simpa only [pow_zero,Nat.zero_le,ite_true,Nat.one_mul] using h
      exact_mod_cast h
    have htotal : (∑ J : Subgroup (Perm (Fin b)), (Nat.card (OrbitQuotientMap J U):ℝ)) ≤
        D*(2:ℝ)^(a*b)*(fun n : ℕ => Nat.card (Subgroup (Perm (Fin n)))) (b+v) := by
      calc
        _ ≤ ∑ J : Subgroup (Perm (Fin b)), D*(2:ℝ)^(a*b)*Nat.card (OrbitQuotientMap J V) :=
          Finset.sum_le_sum (fun J _ => hcomp b J)
        _ = D*(2:ℝ)^(a*b)*∑ J : Subgroup (Perm (Fin b)), (Nat.card (OrbitQuotientMap J V):ℝ) := by
          rw [Finset.mul_sum]
        _ ≤ _ := mul_le_mul_of_nonneg_left htail (by positivity)
    have hmark : (Nat.card {H : Subgroup (Perm (Fin (b+w))) // ∃ u, InducesLocalAction H u U}:ℝ) ≤
        ((b+w).descFactorial w:ℝ)*(D*(2:ℝ)^(a*b)*(fun n : ℕ => Nat.card (Subgroup (Perm (Fin n)))) (b+v)) := by
      apply (show _ ≤ ((b+w).descFactorial w:ℝ)*∑ J : Subgroup (Perm (Fin b)),
        (Nat.card (OrbitQuotientMap J U):ℝ) by exact_mod_cast card_subgroups_with_local_action_le_sum b w U).trans
      exact mul_le_mul_of_nonneg_left htotal (by positivity)
    rw [subgroupFamilyRatio]
    apply (div_le_div_of_nonneg_right hmark (subgroupCountBenchmark_pos _).le).trans
    simpa only [mul_assoc,show (1/32:ℝ)/2=1/64 by norm_num] using hb
  refine ⟨K,hK,?_⟩
  filter_upwards [(tendsto_sub_atTop_nat w).eventually hrow, eventually_ge_atTop (2*w),
    eventually_shifted_pow_le_mul_two_rpow 0 1 (show (0:ℝ) < 1/128 by norm_num)]
    with n hn hsize hdecay
  replace hdecay : ((n+0:ℕ):ℝ)^1*(2:ℝ)^(-(1/128:ℝ)*n) ≤
      ((0+1:ℕ):ℝ)^1*(2:ℝ)^(-((1/128:ℝ)/2)*n) := by
    have h := mul_le_mul_of_nonneg_right hdecay (by positivity : (0:ℝ) ≤ (2:ℝ)^(-(1/128:ℝ)*n))
    rwa [mul_assoc,← Real.rpow_add (by norm_num),
      show (1/128:ℝ)*n/2+-(1/128)*n = -((1/128)/2)*n by ring] at h
  let b := n-w
  have hnb : b+w = n := by dsimp [b]; omega
  have hbn : b+v < n := by omega
  have hb : n ≤ 2*b := by omega
  have hpos : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hsum : (fun n : ℕ => subgroupFamilyRatio n (fun _ => True)) (b+v) ≤ ∑ m ∈ Finset.range n,(fun n : ℕ => subgroupFamilyRatio n (fun _ => True)) m :=
    Finset.single_le_sum (f := (fun n : ℕ => subgroupFamilyRatio n (fun _ => True))) (fun m _ => familyRatio_nonneg m _) (Finset.mem_range.mpr hbn)
  have hexp : (2:ℝ)^(-(1/64:ℝ)*b) ≤ (2:ℝ)^(-(1/128:ℝ)*n) := by
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    linarith only [show (n:ℝ) ≤ 2*(b:ℝ) by exact_mod_cast hb]
  have hrate : (2:ℝ)^(-(1/128:ℝ)*n) ≤ (2:ℝ)^(-(1/256:ℝ)*n)/n := by
    apply (le_div_iff₀ hpos).mpr
    rw [mul_comm]
    norm_num at hdecay ⊢
    exact hdecay
  change subgroupFamilyRatio (b+w) (fun H => ∃ u, InducesLocalAction H u U) ≤ _ at hn
  rw [hnb] at hn
  apply hn.trans
  rw [mul_div_assoc]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (hexp.trans hrate) hK) hsum
    (familyRatio_nonneg ..) (by positivity)

end Erdos1162
end M763

section M803
open Equiv Filter MulAction
open scoped BigOperators IsMulCommutative Pointwise

namespace Erdos1162

open WreathProduct

private theorem commutative_exponent_of_card_dvd_prime (G : Type) [Group G] [Finite G]
    (p : ℕ) (hp : p.Prime) (h : Nat.card G ∣ p) : IsMulCommutative G ∧ ∀ x : G, x^p = 1 := by
  rcases hp.eq_one_or_self_of_dvd _ h with hc|hc
  · let : Subsingleton G := (Nat.card_eq_one_iff_unique.mp hc).1
    exact ⟨⟨⟨fun _ _ => Subsingleton.elim _ _⟩⟩,fun _ => Subsingleton.elim _ _⟩
  · let : Fact p.Prime := ⟨hp⟩
    refine ⟨(isCyclic_of_prime_card hc).isMulCommutative,fun x => ?_⟩
    rw [← hc]
    exact pow_card_eq_one'

private theorem affine_eight_joint_weight_le (b v j a₂ a₃ a₇ : ℕ)
    (hv : 2*j ≤ v) (h₂ : a₂ ≤ 2^(b/2)) (hj : (a₂*a₃*a₇)^3 ≤ 3^b) :
    ((a₂^j*(a₂*a₃*a₇)^v:ℕ):ℝ) ≤ (2:ℝ)^((47/60:ℝ)*v*b) := by
  have hvR : (2:ℝ)*j ≤ v := by exact_mod_cast hv
  have hB : 2*((b/2:ℕ):ℝ) ≤ b := by exact_mod_cast (by omega : 2*(b/2) ≤ b)
  have hleft : (a₂:ℝ)^j ≤ (2:ℝ)^((1/4:ℝ)*v*b) := by
    calc
      _ ≤ (2:ℝ)^((b/2)*j:ℕ) := by
        rw [pow_mul]
        exact_mod_cast Nat.pow_le_pow_left h₂ j
      _ ≤ _ := by
        rw [← Real.rpow_natCast]
        apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
        push_cast
        nlinarith only [mul_le_mul_of_nonneg_right hvR (Nat.cast_nonneg (α := ℝ) b),
          mul_le_mul_of_nonneg_right hB (Nat.cast_nonneg (α := ℝ) j)]
  have hright : ((a₂*a₃*a₇:ℕ):ℝ)^v ≤ (2:ℝ)^((8/15:ℝ)*v*b) := by
    calc
      _ ≤ ((2:ℝ)^((8/15:ℝ)*b))^v :=
        pow_le_pow_left₀ (by positivity) (natCast_le_two_rpow_eight_fifteenths_mul_of_pow_three_le hj) _
      _ = _ := by
        rw [← Real.rpow_natCast,← Real.rpow_mul (by norm_num)]
        congr 1
        ring
  have hcast : ((a₂^j*(a₂*a₃*a₇)^v:ℕ):ℝ) = (a₂:ℝ)^j*((a₂*a₃*a₇:ℕ):ℝ)^v := by
    push_cast
    rfl
  rw [hcast]
  apply (mul_le_mul hleft hright (by positivity) (by positivity)).trans_eq
  rw [← Real.rpow_add (by norm_num)]
  congr 1
  ring

theorem eight_affine_soluble_original_block_comparison {w : ℕ}
    (U : Subgroup (Perm (Fin w))) [IsPretransitive U (Fin w)]
    {x : Fin w} {B : Set (Fin w)} (hB : IsMinimalBlock U x B) (hsize : Nat.card B = 8)
    (N : Subgroup (inducedGroup (stabilizer U B) B)) [N.Normal] [IsMulCommutative N] (hN : N ≠ ⊥)
    (hmin : ∀ L : Subgroup (inducedGroup (stabilizer U B) B), L.Normal → L ≤ N → L = ⊥ ∨ L = N)
    (V : Subgroup (stabilizer (inducedGroup (stabilizer U B) B) (⟨x,hB.mem⟩ : B))) [V.Normal]
    (hV : Nat.card V = 7) (hVq : Nat.card ((stabilizer (inducedGroup (stabilizer U B) B) (⟨x,hB.mem⟩ : B)) ⧸ V) ∣ 3) :
    ∃ (D : ℕ), ∀ (b : ℕ) (J : Subgroup (Perm (Fin b))),
      (Nat.card (OrbitQuotientMap J U):ℝ) ≤
        D*(2:ℝ)^((47/60:ℝ)*Nat.card (blockSystem U B)*b)*
          Nat.card (OrbitQuotientMap J (inducedGroup U (blockSystem U B))) := by
  classical
  let z : B := ⟨x,hB.mem⟩
  let R := stabilizer (inducedGroup (stabilizer U B) B) z
  let Q := inducedGroup U (blockSystem U B)
  let s := Nat.card (blockSystem U B)
  let t := Classical.arbitrary (Transversal U hB.canonicalLabelling.baseLabel)
  let ρ : U →* WreathProduct (inducedGroup (stabilizer U B) B) Q (blockSystem U B) :=
    hB.canonicalLabelling.imprimitiveEmbedding t
  have hρ : Function.Injective ρ := hB.canonicalLabelling.imprimitiveEmbedding_injective t
  have htop : Function.Surjective (rightHom.comp ρ) := toInducedGroup_surjective
  let : IsPretransitive Q (blockSystem U B) := inferInstance
  have hNcard : Nat.card N = 8 :=
    (Nat.card_congr (primitive_commutative_normal_eval_equiv hB.isPreprimitive_inducedGroup z N hN)).trans hsize
  obtain ⟨p,hp,hpdiv,hpow⟩ := exists_prime_forall_pow_eq_one_of_minimal N hN hmin
  replace hpow : ∀ a : N, a^p = 1 := fun a => Subtype.ext (by simpa using hpow a a.2)
  have hp₂ : p = 2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp
    (hp.dvd_of_dvd_pow (by simpa only [hNcard,Nat.reducePow] using hpdiv : p ∣ (2:ℕ)^3))
  subst p
  let φ := primitive_affine_complement_projection hB.isPreprimitive_inducedGroup z N hN
  have hφ : φ.ker = N := primitive_affine_complement_projection_ker hB.isPreprimitive_inducedGroup z N hN
  let : IsMulCommutative φ.ker := by rw [hφ]; infer_instance
  have hpowφ : ∀ a : φ.ker, a^2 = 1 := by rw [hφ]; exact hpow
  have hcφ : Nat.card φ.ker ≤ 2^3 := by simpa only [hφ,hNcard] using (by decide : 8 ≤ (2:ℕ)^3)
  let : Fintype (blockSystem U B) := Fintype.ofFinite _
  obtain ⟨q,r,hr,seeds,hcover⟩ := exists_cycle_cover_of_pretransitive (Q := Q) hB.two_le_card_blockSystem
  obtain ⟨g,hg⟩ := htop q
  change (ρ g).right = q at hg
  have hgcover (i : (blockSystem U B)) : ∃ j : Fin r, ∃ n : ℕ, (ρ g).right^n • seeds j = i := by
    simpa only [hg] using hcover i
  have hr' : 2*r ≤ Nat.card (blockSystem U B) := by omega
  obtain ⟨D₂,t₂,ht₂,h₂⟩ := binary_cycle_wreath_compression_maps_le ρ hρ φ hpowφ 3 hcφ g seeds hr' hgcover
  let F := ((WreathProduct.map φ).comp ρ).range
  let ρF := F.subtype
  let ψ := QuotientGroup.mk' V
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  have hψ : Nat.card ψ.ker = 7 := by dsimp [ψ]; rw [QuotientGroup.ker_mk',hV]
  obtain ⟨hcommψ,hpowψ⟩ := commutative_exponent_of_card_dvd_prime ψ.ker 7 (by decide)
    (by rw [hψ])
  let : IsMulCommutative ψ.ker := hcommψ
  obtain ⟨D₇,h₇⟩ := elementary_indexed_wreath_compression_maps_le ρF F.subtype_injective ψ 7 hpowψ 1
    (by rw [hψ,pow_one])
  let T := ((WreathProduct.map ψ).comp ρF).range
  let ρT := T.subtype
  let χ : (R ⧸ V) →* PUnit := 1
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hχ : Nat.card χ.ker ∣ 3 := χ.ker.card_subgroup_dvd_card.trans hVq
  obtain ⟨hcommχ,hpowχ⟩ := commutative_exponent_of_card_dvd_prime χ.ker 3 Nat.prime_three hχ
  let : IsMulCommutative χ.ker := hcommχ
  obtain ⟨D₃,h₃⟩ := elementary_indexed_wreath_compression_maps_le ρT T.subtype_injective χ 3 hpowχ 1
    (by simpa only [pow_one] using Nat.le_of_dvd (by decide : 0<3) hχ)
  let L := ((WreathProduct.map χ).comp ρT).range
  let f : L →* Q := rightHom.comp L.subtype
  have hf : Function.Injective f := by
    intro a b h
    apply Subtype.ext
    exact WreathProduct.ext (fun _ => Subsingleton.elim _ _) h
  have hsurj : Function.Surjective f := by
    intro q
    obtain ⟨a,ha⟩ := htop q
    refine ⟨((WreathProduct.map χ).comp ρT).rangeRestrict
      (((WreathProduct.map ψ).comp ρF).rangeRestrict (((WreathProduct.map φ).comp ρ).rangeRestrict a)),ha⟩
  let e : L ≃* Q := MulEquiv.ofBijective f ⟨hf,hsurj⟩
  have hFcard : Nat.card F ≤ Nat.card U := Nat.card_le_card_of_surjective _ ((WreathProduct.map φ).comp ρ).rangeRestrict_surjective
  have hTcard : Nat.card T ≤ Nat.card U :=
    (Nat.card_le_card_of_surjective _ ((WreathProduct.map ψ).comp ρF).rangeRestrict_surjective).trans hFcard
  let j := s/2
  have hj : 2*j ≤ s := by dsimp [j]; omega
  have ht : t₂ ≤ j+s := by change 2*t₂ ≤ 3*s at ht₂; dsimp [j]; omega
  let d := Nat.card U
  let A := (2^(d*d))^t₂*(3^(d*d))^s*(7^(d*d))^s
  refine ⟨D₂*D₇*D₃*A,fun b J => ?_⟩
  obtain ⟨M₂,M₃,M₇,a₂,a₃,a₇,hchar,hM₂,hM₃,hM₇,ha₂,ha₃,ha₇,hjoint,hbinary⟩ :=
    exists_bounded_index_joint_character_budget_two_three_seven J d Nat.card_pos
  have h₂' := h₂ b J M₂ (fun S hSJ hi => (hchar S hSJ hi).1)
  have h₇' := h₇ b J M₇ (fun S hSJ hi => (hchar S hSJ (hi.trans hFcard)).2.2)
  have h₃' := h₃ b J M₃ (fun S hSJ hi => (hchar S hSJ (hi.trans hTcard)).2.1)
  change _ ≤ _ * _ * Nat.card (OrbitQuotientMap J L) at h₃'
  rw [orbit_quotient_maps_congr J e] at h₃'
  simp only [one_mul] at h₇' h₃'
  have hmul : Nat.card (OrbitQuotientMap J U) ≤
      (D₂*D₇*D₃)*(M₂^t₂*M₃^s*M₇^s)*Nat.card (OrbitQuotientMap J Q) := by
    apply (h₂'.trans (Nat.mul_le_mul_left _ (h₇'.trans (Nat.mul_le_mul_left _ h₃')))).trans_eq
    ring
  have hweight : M₂^t₂*M₃^s*M₇^s ≤ A*(a₂^j*(a₂*a₃*a₇)^s) := by
    calc
      _ ≤ (2^(d*d)*a₂)^t₂*(3^(d*d)*a₃)^s*(7^(d*d)*a₇)^s :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_left hM₂ _) (Nat.pow_le_pow_left hM₃ _))
          (Nat.pow_le_pow_left hM₇ _)
      _ = A*(a₂^t₂*a₃^s*a₇^s) := by simp only [A,mul_pow]; ring
      _ ≤ A*(a₂^(j+s)*a₃^s*a₇^s) := Nat.mul_le_mul_left _
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right ha₂ ht)))
      _ = _ := by simp only [pow_add,mul_pow]; ring
  have hpoint := hmul.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left (D₂*D₇*D₃) hweight))
  have hreal : (Nat.card (OrbitQuotientMap J U):ℝ) ≤
      ((D₂*D₇*D₃:ℕ):ℝ)*((A:ℝ)*((a₂^j*(a₂*a₃*a₇)^s:ℕ):ℝ))*Nat.card (OrbitQuotientMap J Q) := by
    exact_mod_cast hpoint
  calc
    _ ≤ _ := hreal
    _ ≤ ((D₂*D₇*D₃:ℕ):ℝ)*((A:ℝ)*(2:ℝ)^((47/60:ℝ)*s*b))*Nat.card (OrbitQuotientMap J Q) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (affine_eight_joint_weight_le b s j a₂ a₃ a₇ hj hbinary hjoint) (Nat.cast_nonneg A)) (by positivity))
        (by positivity)
    _ = _ := by push_cast; ring

end Erdos1162
end M803

section M830
namespace Erdos1162

private theorem ternary_power_le_binary_charge (e : ℕ) :
    (3 : ℝ) ^ e ≤ (2 : ℝ) ^ ((8 / 5 : ℝ) * e) := by
  have hlog : 5 * Real.log 3 ≤ 8 * Real.log 2 := by
    have hpow : (3 : ℝ) ^ 5 ≤ (2 : ℝ) ^ 8 := by norm_num
    have h := (Real.log_le_log_iff (by positivity) (by positivity)).2 hpow
    simpa only [Real.log_pow, Nat.cast_ofNat] using h
  rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 3),
    Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), Real.exp_le_exp, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by linarith only [hlog]) (Nat.cast_nonneg e)

theorem repeatedTripleKernelCharge_le_exponent (t d : ℕ) (ht : 2 ≤ t) (hd : d ≤ t) :
    (repeatedTripleKernelCharge t d : ℝ) ≤
      (2 : ℝ) ^ ((if 5 * d ≤ 4 * t then (2 / 5 : ℝ) else 2 / 125) * (t : ℝ) ^ 2 + 5 * t) := by
  by_cases h : 5 * d ≤ 4 * t
  · simp only [repeatedTripleKernelCharge, ite_eq_left h, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    let e := (t + 1) ^ 2 / 4
    have he : (e : ℝ) ≤ ((t : ℝ) + 1) ^ 2 / 4 := by
      calc
        (e : ℝ) ≤ (((t + 1) ^ 2 : ℕ) : ℝ) / 4 := Nat.cast_div_le
        _ = _ := by
          push_cast
          rfl
    have ht₁ : ((t + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ t := by
      exact_mod_cast Nat.succ_le_of_lt t.lt_two_pow_self
    calc
      _ ≤ (2 : ℝ) ^ t * (2 : ℝ) ^ ((8 / 5 : ℝ) * e) :=
        mul_le_mul ht₁ (ternary_power_le_binary_charge e) (by positivity) (by positivity)
      _ = (2 : ℝ) ^ ((t : ℝ) + (8 / 5 : ℝ) * e) := by
        rw [← Real.rpow_natCast (2 : ℝ) t, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      _ ≤ _ := by
        apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
        nlinarith only [he, show (2 : ℝ) ≤ t by exact_mod_cast ht]
  · simp only [repeatedTripleKernelCharge, ite_eq_right h, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    let e := (t - d) ^ 2 / 4 + t
    have he : (e : ℝ) ≤ ((t : ℝ) - d) ^ 2 / 4 + t := by
      have hdiv := Nat.cast_div_le (α := ℝ) (m := (t - d) ^ 2) (n := 4)
      simpa only [e, Nat.cast_pow, Nat.cast_sub hd, Nat.cast_ofNat, Nat.cast_add] using add_le_add hdiv (le_refl (t : ℝ))
    have htd : (t : ℝ) - d ≤ (t : ℝ) / 5 := by
      have h' : (4 : ℝ) * t < 5 * d := by exact_mod_cast (show 4 * t < 5 * d by omega)
      linarith only [h']
    have hsq := pow_le_pow_left₀
      (sub_nonneg.mpr (show (d : ℝ) ≤ t by exact_mod_cast hd)) htd 2
    calc
      _ ≤ (2 : ℝ) ^ t * (2 : ℝ) ^ ((8 / 5 : ℝ) * e) :=
        mul_le_mul_of_nonneg_left (ternary_power_le_binary_charge e) (by positivity)
      _ = (2 : ℝ) ^ ((t : ℝ) + (8 / 5 : ℝ) * e) := by
        rw [← Real.rpow_natCast (2 : ℝ) t, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      _ ≤ _ := by
        apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
        nlinarith only [he, hsq, Nat.cast_nonneg (α := ℝ) t]

end Erdos1162
end M830

section M831
open Equiv Filter MulAction
open scoped BigOperators Pointwise Topology

namespace Erdos1162

theorem natural_alternating_supergroup_isPreprimitive {w : ℕ} (hw : 3 ≤ w)
    (U : Subgroup (Perm (Fin w))) (hU : alternatingGroup (Fin w) ≤ U) :
    IsPreprimitive U (Fin w) := by
  let A := alternatingGroup (Fin w)
  let : IsPreprimitive A (Fin w) :=
    alternatingGroup.isPreprimitive_of_three_le_card (Fin w) (by simpa using hw)
  refine { exists_smul_eq := ?_, isTrivialBlock_of_isBlock := ?_ }
  · intro x y
    obtain ⟨a, ha⟩ := MulAction.exists_smul_eq A x y
    exact ⟨Subgroup.inclusion hU a, ha⟩
  · intro B hB
    apply IsPreprimitive.isTrivialBlock_of_isBlock (G := A)
    intro a b hab
    exact hB (g₁ := Subgroup.inclusion hU a) (g₂ := Subgroup.inclusion hU b) hab

theorem fixed_natural_alternating_even_row {w : ℕ} (hw : 5 ≤ w)
    (U : Subgroup (Perm (Fin w))) (hU : alternatingGroup (Fin w) ≤ U) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop, Even n →
      subgroupFamilyRatio n (fun H => ∃ u, InducesLocalAction H u U) ≤
        C * (2 : ℝ) ^ (-(1 / 16 : ℝ) * n) / n *
          ∑ m ∈ Finset.range n, subgroupFamilyRatio m (fun _ => True) := by
  let A := alternatingGroup (Fin w)
  let M := A.subgroupOf U
  let : M.Normal := inferInstance
  let : IsSimpleGroup A := alternatingGroup.isSimpleGroup (by simpa using hw)
  let e : M ≃* A := Subgroup.subgroupOfEquivOfLe hU
  let : IsSimpleGroup M := e.isSimpleGroup
  have hmin (K : Subgroup U) (hK : K.Normal) (hKM : K ≤ M) : K = ⊥ ∨ K = M := by
    let : K.Normal := hK
    rcases Subgroup.Normal.eq_bot_or_eq_top (K.subgroupOf M) with h | h
    · left
      rw [← Subgroup.map_subgroupOf_eq_of_le hKM, h, Subgroup.map_bot]
    · exact Or.inr (le_antisymm hKM (Subgroup.subgroupOf_eq_top.mp h))
  have hnc : ¬ IsMulCommutative M := by
    intro hcomm
    obtain ⟨a, ha⟩ := exists_ne (1 : A)
    have hmem : a ∈ Subgroup.center A := by
      apply Subgroup.mem_center_iff.mpr
      intro b
      apply e.symm.injective
      simpa only [map_mul] using hcomm.is_comm.comm (e.symm b) (e.symm a)
    have hcenter : Subgroup.center A = ⊥ := alternatingGroup.center_eq_bot
      (by simpa using (show 4 ≤ w by omega))
    exact ha (by simpa only [hcenter, Subgroup.mem_bot] using hmem)
  let x : Fin w := ⟨0, by omega⟩
  exact primitive_nonabelian_minimal_normal_even_ambient_row U
    (natural_alternating_supergroup_isPreprimitive (by omega) U hU) x M hmin hnc

theorem fixed_natural_alternating_even_polynomial {w : ℕ} (hw : 5 ≤ w)
    (U : Subgroup (Perm (Fin w))) (hU : alternatingGroup (Fin w) ≤ U) (k : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop, Even n →
      subgroupFamilyRatio n (fun H => ∃ u, InducesLocalAction H u U) ≤
        K / ((n + 1 : ℕ) : ℝ) ^ k *
          (1 + ∑ m ∈ Finset.range (n + 1), subgroupFamilyRatio m (fun _ => True)) := by
  obtain ⟨C, hC, hrow⟩ := fixed_natural_alternating_even_row hw U hU
  refine ⟨C * (2 : ℝ) ^ k, by positivity, ?_⟩
  filter_upwards [hrow, eventually_ge_atTop 1,
    eventually_shifted_pow_le_mul_two_rpow 1 k (c := 1 / 16) (by norm_num)]
    with n hn h₁ hpoly he
  replace hpoly : ((n + 1 : ℕ) : ℝ) ^ k * (2 : ℝ) ^ (-(1 / 16 : ℝ) * n) ≤
      ((1 + 1 : ℕ) : ℝ) ^ k * (2 : ℝ) ^ (-((1 / 16 : ℝ) / 2) * n) := by
    have h := mul_le_mul_of_nonneg_right hpoly
      (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (-(1 / 16 : ℝ) * n))
    rwa [mul_assoc, ← Real.rpow_add (by norm_num),
      show (1 / 16 : ℝ) * n / 2 + -(1 / 16) * n = -((1 / 16) / 2) * n by ring] at h
  let B : ℝ := ((n + 1 : ℕ) : ℝ) ^ k
  have hB : 0 < B := by dsimp [B]; positivity
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast h₁
  have hsmall : (2 : ℝ) ^ (-((1 / 16 : ℝ) / 2) * n) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
      (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (Nat.cast_nonneg _))
  have hp : B * (2 : ℝ) ^ (-(1 / 16 : ℝ) * n) ≤ (2 : ℝ) ^ k := by
    apply le_trans _ (mul_le_of_le_one_right (by positivity) hsmall)
    simpa only [B, Nat.reduceAdd, Nat.cast_ofNat] using hpoly
  have hdiv : (2 : ℝ) ^ (-(1 / 16 : ℝ) * n) ≤ (2 : ℝ) ^ k / B := by
    apply (le_div_iff₀ hB).mpr
    rwa [mul_comm]
  have hcoeff : C * (2 : ℝ) ^ (-(1 / 16 : ℝ) * n) / n ≤ (C * (2 : ℝ) ^ k) / B := by
    calc
      _ ≤ C * (2 : ℝ) ^ (-(1 / 16 : ℝ) * n) := div_le_self (by positivity) hn'
      _ ≤ _ := by rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left hdiv hC
  have hprefix : (∑ m ∈ Finset.range n, subgroupFamilyRatio m (fun _ => True)) ≤
      1 + ∑ m ∈ Finset.range (n + 1), subgroupFamilyRatio m (fun _ => True) := by
    rw [Finset.sum_range_succ]
    exact (le_add_of_nonneg_right (familyRatio_nonneg n _)).trans
      (le_add_of_nonneg_left zero_le_one)
  exact (hn he).trans (mul_le_mul hcoeff hprefix
    (Finset.sum_nonneg (fun m _ => familyRatio_nonneg m _)) (by positivity))

theorem bounded_natural_alternating_even_polynomial (W k : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop, Even n →
      subgroupFamilyRatio n (fun H => ∃ w, 5 ≤ w ∧ w < W ∧ HasNaturalAlternatingAction w H) ≤
        K / ((n + 1 : ℕ) : ℝ) ^ k *
          (1 + ∑ m ∈ Finset.range (n + 1), subgroupFamilyRatio m (fun _ => True)) := by
  classical
  let T := Σ w : Fin W, {U : Subgroup (Perm (Fin w.val)) //
    5 ≤ w.val ∧ alternatingGroup (Fin w.val) ≤ U}
  let : Fintype T := Fintype.ofFinite _
  let Marked (t : T) {n : ℕ} (H : Subgroup (Perm (Fin n))) := ∃ u, InducesLocalAction H u t.2.val
  choose K hK hrow using fun t : T =>
    fixed_natural_alternating_even_polynomial t.2.property.1 t.2.val t.2.property.2 k
  refine ⟨∑ t, K t, Finset.sum_nonneg (fun t _ => hK t), ?_⟩
  filter_upwards [Filter.eventually_all.mpr hrow] with n hn he
  let Src := {H : Subgroup (Perm (Fin n)) // ∃ w, 5 ≤ w ∧ w < W ∧ HasNaturalAlternatingAction w H}
  let Rows (t : T) := {H : Subgroup (Perm (Fin n)) // Marked t H}
  have hmark (H : Src) : ∃ t : T, Marked t H.val := by
    obtain ⟨w, hw, hW, U, hU, u, hu⟩ := H.property
    exact ⟨⟨⟨w, hW⟩, ⟨U, hw, hU⟩⟩, u, hu⟩
  let mark (H : Src) : Σ t : T, Rows t := ⟨(hmark H).choose, H.val, (hmark H).choose_spec⟩
  have hinj : Function.Injective mark := by
    intro H J h
    exact Subtype.ext (congrArg (fun x : Σ t : T, Rows t => x.2.val) h)
  have hcount := Nat.card_le_card_of_injective mark hinj
  rw [Nat.card_sigma] at hcount
  have hreal : (Nat.card Src : ℝ) ≤ ∑ t, (Nat.card (Rows t) : ℝ) := by exact_mod_cast hcount
  rw [subgroupFamilyRatio]
  apply (div_le_div_of_nonneg_right hreal (subgroupCountBenchmark_pos n).le).trans
  rw [Finset.sum_div]
  simp only [subgroupFamilyRatio] at hn
  apply (Finset.sum_le_sum (fun t _ => hn t he)).trans_eq
  rw [← Finset.sum_mul, ← Finset.sum_div]
  rfl

end Erdos1162
end M831

section M870
namespace Erdos1162

theorem odd_profile_weighted_transfer (R : ℕ) (f : ↥(profileFiber R false) → ℝ)
    (hf : ∀ q, 0 ≤ f q) :
    (∑ p : ↥(profileFiber R true), profileWeight p.val * f (oddProfileToEven p)) ≤
      2*((R:ℝ)+1)*∑ q : ↥(profileFiber R false), profileWeight q.val * f q := by
  classical
  let E (q : ↥(profileFiber R false)) := profileWeight q.val * f q
  let O (p : ↥(profileFiber R true)) := profileWeight p.val * f (oddProfileToEven p)
  have hb (s : Bool) : (∑ p ∈ Finset.univ.filter (fun p : ↥(profileFiber R true) => p.val.2 = s), O p) ≤
      ((R:ℝ)+1)*∑ q, E q := by
    let T := Finset.univ.filter (fun p : ↥(profileFiber R true) => p.val.2 = s)
    have hi : Set.InjOn (oddProfileToEven (R := R)) (T : Set _) := by
      intro a ha b hb h
      exact oddProfileToEven_injective_of_marker_eq ((Finset.mem_filter.mp ha).2.trans
        (Finset.mem_filter.mp hb).2.symm) h
    calc
      _ ≤ ∑ p ∈ T, ((R:ℝ)+1)*E (oddProfileToEven p) := by
        apply Finset.sum_le_sum
        intro p _
        exact (mul_le_mul_of_nonneg_right (oddProfileToEven_weight_le p) (hf _)).trans_eq (mul_assoc ..)
      _ = ((R:ℝ)+1)*∑ q ∈ T.image oddProfileToEven, E q := by
        rw [Finset.sum_image hi, Finset.mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.subset_univ _) fun q _ _ => mul_nonneg (profileWeight_pos _).le (hf _)) (by positivity)
  change (∑ p, O p) ≤ _
  rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ) (p := fun p : ↥(profileFiber R true) => p.val.2 = true)]
  have hfalse := hb false
  simp only [Bool.not_eq_true]
  exact (add_le_add (hb true) hfalse).trans_eq (by dsimp [E]; ring)

theorem even_weight_sum_le_odd (R : ℕ) :
    (∑ p ∈ profileFiber R false, profileWeight p) ≤ ∑ p ∈ profileFiber R true, profileWeight p :=
  Finset.sum_le_sum_of_subset_of_nonneg
    (fun _ hp => mem_profileFiber.mpr ⟨fun _ => rfl, (mem_profileFiber.mp hp).2⟩)
    (fun p _ _ => (profileWeight_pos p).le)

end Erdos1162
end M870

section M908
open Equiv Filter MulAction
open scoped BigOperators IsMulCommutative

namespace Erdos1162

theorem primitive_even_hasStrictSemisimpleCover_of_not_prime_power
    {w : ℕ} (hw : 2 ≤ w) (he : Even w)
    (hwidth : ∀ p d : ℕ, p.Prime → w ≠ p^d)
    (U : Subgroup (Perm (Fin w))) (hU : IsPreprimitive U (Fin w)) : HasStrictSemisimpleCover U := by
  classical
  let := hU
  let x : Fin w := ⟨0,by omega⟩
  let y : Fin w := ⟨1,by omega⟩
  obtain ⟨g,hg⟩ := exists_smul_eq U x y
  let : Nontrivial U := ⟨⟨g,1,by
    intro h
    rw [h,one_smul] at hg
    have hh := congrArg Fin.val hg
    exact Nat.zero_ne_one hh⟩⟩
  obtain ⟨M,hMn,hM,hmin⟩ := exists_nontrivial_minimal_normal_subgroup U
  let := hMn
  have hnc : ¬ IsMulCommutative M := by
    intro hm
    let := hm
    obtain ⟨p,d,hp,hd⟩ := primitive_commutative_minimal_normal_degree_prime_power hU x M hM hmin
    exact hwidth p d hp ((Nat.card_fin w).symm.trans hd)
  obtain ⟨D,C,p,hp,_⟩ := primitive_nonabelian_minimal_normal_cover (by omega) U hU M hmin hnc
  obtain ⟨k,hk⟩ := he
  exact HasStrictSemisimpleCover.of_quotient_cover U M D (by omega) C p hp

theorem primitive_twelve_hasStrictSemisimpleCover
    (U : Subgroup (Perm (Fin 12))) (hU : IsPreprimitive U (Fin 12)) : HasStrictSemisimpleCover U := by
  apply primitive_even_hasStrictSemisimpleCover_of_not_prime_power (by decide) (by decide) _ U hU
  intro p d hp h
  have h₂ : 2 ∣ p^d := h ▸ (by decide : 2 ∣ (12:ℕ))
  have h₃ : 3 ∣ p^d := h ▸ (by decide : 3 ∣ (12:ℕ))
  have htwo := (Nat.dvd_prime hp).mp ((by decide : Nat.Prime 2).dvd_of_dvd_pow h₂)
  have hthree := (Nat.dvd_prime hp).mp ((by decide : Nat.Prime 3).dvd_of_dvd_pow h₃)
  omega

theorem primitive_twelve_forward_row
    (U : Subgroup (Perm (Fin 12))) (hU : IsPreprimitive U (Fin 12))
    (hcoarse : ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop,
      (Nat.card (Subgroup (Perm (Fin n))):ℝ) ≤ (2:ℝ)^((1/16+δ)*(n:ℝ)^2)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop,
      subgroupFamilyRatio n (fun H => ∃ u, InducesLocalAction H u U) ≤
        K*(2:ℝ)^(-(1/256:ℝ)*n)/n * ∑ m ∈ Finset.range n, subgroupFamilyRatio m (fun _ => True) :=
  strict_semisimple_cover_forward_row U (primitive_twelve_hasStrictSemisimpleCover U hU) hcoarse

end Erdos1162
end M908

section M927
open Equiv Filter
open scoped BigOperators

namespace Erdos1162

theorem residual_quartet_recurrence
    (hcoarse : ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop,
      (Nat.card (Subgroup (Perm (Fin n))):ℝ) ≤ (2:ℝ)^((1/16+δ)*(n:ℝ)^2)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop,
      subgroupFamilyRatio n (fun H => HasThreeQuartetOrbit H ∨ HasFourQuartetOrbit H ∨
        HasSixQuartetOrbit H) ≤
        K*(2:ℝ)^(-(1/256:ℝ)*n)/n *
          ∑ m ∈ Finset.range n, subgroupFamilyRatio m (fun _ => True) := by
  obtain ⟨K₃,hK₃,h₃⟩ := three_quartet_recurrence
  obtain ⟨K₄,hK₄,h₄⟩ := four_quartet_recurrence hcoarse
  obtain ⟨K₆,hK₆,h₆⟩ := six_quartet_recurrence
  refine ⟨K₃+(K₄+K₆),add_nonneg hK₃ (add_nonneg hK₄ hK₆),?_⟩
  filter_upwards [h₃,h₄,h₆] with n hn₃ hn₄ hn₆
  have hu (P Q : Subgroup (Perm (Fin n)) → Prop) :
      subgroupFamilyRatio n (fun H => P H ∨ Q H) ≤
        subgroupFamilyRatio n P + subgroupFamilyRatio n Q := by
    rw [← familyRatio_split n (fun H => P H ∨ Q H) P]
    exact add_le_add (familyRatio_mono n fun _ h => h.2)
      (familyRatio_mono n fun _ h => h.1.resolve_left h.2)
  refine ((hu HasThreeQuartetOrbit (fun H => HasFourQuartetOrbit H ∨ HasSixQuartetOrbit H)).trans
    (add_le_add hn₃ ((hu HasFourQuartetOrbit HasSixQuartetOrbit).trans
      (add_le_add hn₄ hn₆)))).trans_eq ?_
  ring

end Erdos1162
end M927

section M937
open Equiv Filter MulAction
open scoped BigOperators

namespace Erdos1162

theorem prime_degree_nonabelian_minimal_normal_hasStrictSemisimpleCover
    {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (U : Subgroup (Perm (Fin p))) (hU : IsPreprimitive U (Fin p)) (E : Subgroup U) [E.Normal]
    (hmin : ∀ M : Subgroup U, M.Normal → M ≤ E → M = ⊥ ∨ M = E)
    (hnc : ¬ IsMulCommutative E) : HasStrictSemisimpleCover U := by
  classical
  let : IsPretransitive E (Fin p) := primitive_nonabelian_normal_isPretransitive U hU E hnc
  let : Group.IsPerfect E := isPerfect_of_minimal E hnc hmin
  let Q := U ⧸ E
  have hq : Nat.card Q ≤ p-2 := by
    have h := prime_degree_perfect_normal_transitive_quotient_card_le hp E
    change 2*Nat.card Q ≤ p-1 at h
    omega
  let : Fintype Q := Fintype.ofFinite _
  let i : Q ↪ Fin (p-2) := (Function.Embedding.nonempty_of_card_le (by
    simpa only [Fintype.card_fin,Nat.card_eq_fintype_card] using hq)).some
  let f : Q →* Perm (Fin (p-2)) := (Perm.viaEmbeddingHom i).comp (MulAction.toPermHom Q Q)
  have hf : Function.Injective f := (Perm.viaEmbeddingHom_injective i).comp MulAction.toPerm_injective
  let e := MonoidHom.ofInjective hf
  obtain ⟨D⟩ := nonempty_directPowerDecomposition_of_minimal E hnc hmin
  have hwidth : p-2 < 2*(p/2) := by omega
  exact HasStrictSemisimpleCover.of_quotient_cover U E D hwidth f.range e.symm.toMonoidHom e.symm.surjective

theorem prime_degree_normal_cycle_or_strict_cover
    {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (U : Subgroup (Perm (Fin p))) [IsPretransitive U (Fin p)] :
    (∃ M : Subgroup U, M.Normal ∧ Nat.card M = p) ∨ HasStrictSemisimpleCover U := by
  let x : Fin p := ⟨0,hp.pos⟩
  have hdiv : p ∣ Nat.card U := by
    have h := (stabilizer U x).index_dvd_card
    rwa [index_stabilizer_of_transitive,Nat.card_fin] at h
  let : Nontrivial U := Finite.one_lt_card_iff_nontrivial.mp (hp.one_lt.trans_le (Nat.le_of_dvd Nat.card_pos hdiv))
  have hP : IsPreprimitive U (Fin p) := IsPreprimitive.of_prime_card (by simpa only [Nat.card_fin] using hp)
  obtain ⟨M,hMn,hM,hmin⟩ := exists_nontrivial_minimal_normal_subgroup U
  let := hMn
  by_cases hcomm : IsMulCommutative M
  · let := hcomm
    exact Or.inl ⟨M,hMn,(Nat.card_congr (primitive_commutative_normal_eval_equiv hP x M hM)).trans (Nat.card_fin p)⟩
  · exact Or.inr (prime_degree_nonabelian_minimal_normal_hasStrictSemisimpleCover hp hp5 U hP M hmin hcomm)

theorem prime_degree_nonabelian_minimal_normal_forward_row
    {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (U : Subgroup (Perm (Fin p))) (hU : IsPreprimitive U (Fin p)) (E : Subgroup U) [E.Normal]
    (hmin : ∀ M : Subgroup U, M.Normal → M ≤ E → M = ⊥ ∨ M = E)
    (hnc : ¬ IsMulCommutative E)
    (hcoarse : ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop,
      (Nat.card (Subgroup (Perm (Fin n))):ℝ) ≤ (2:ℝ)^((1/16+δ)*(n:ℝ)^2)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop,
      subgroupFamilyRatio n (fun H => ∃ u, InducesLocalAction H u U) ≤
        K*(2:ℝ)^(-(1/256:ℝ)*n)/n * ∑ m ∈ Finset.range n, subgroupFamilyRatio m (fun _ => True) :=
  strict_semisimple_cover_forward_row U
    (prime_degree_nonabelian_minimal_normal_hasStrictSemisimpleCover hp hp5 U hU E hmin hnc) hcoarse

end Erdos1162
end M937

section M957
open Equiv
open scoped BigOperators commutatorElement

namespace Erdos1162

abbrev S4 := Perm (Fin 4)
abbrev S3 := Perm (Fin 3)
private abbrev p957_Onto (J Q : Type) [Group J] [Group Q] := {f : J →* Q // Function.Surjective f}

private instance finiteProductHom {A B : Type} [Monoid A] [Monoid B] [Finite A] [Finite B] :
    Finite (A →* B) := Finite.of_injective DFunLike.coe DFunLike.coe_injective

private theorem epi_card_le_quotient_maps_of_cover {J V Q : Type} [Group J] [Group V] [Group Q]
    [Finite J] [Finite V]
    (f : V →* Q) (hf : Function.Surjective f) :
    Nat.card (p957_Onto J Q) ≤ Nat.card (OrbitQuotientMap J V) := by
  let e := QuotientGroup.quotientKerEquivOfSurjective f hf
  let code (g : p957_Onto J Q) : OrbitQuotientMap J V :=
    ⟨⟨f.ker,inferInstance⟩,⟨e.symm.toMonoidHom.comp g.val,e.symm.surjective.comp g.property⟩⟩
  apply Nat.card_le_card_of_injective code
  intro g h he
  have hcode := eq_of_heq (Sigma.mk.inj_iff.mp he).2
  apply Subtype.ext
  ext x
  exact e.symm.injective (DFunLike.congr_fun (congrArg Subtype.val hcode) x)

theorem epi_card_congr_target {J V Q : Type} [Group J] [Group V] [Group Q]
    (e : Q ≃* V) : Nat.card (p957_Onto J Q) = Nat.card (p957_Onto J V) := by
  let x : p957_Onto J Q ≃ p957_Onto J V :=
    ⟨fun f => ⟨e.toMonoidHom.comp f.val,e.surjective.comp f.property⟩,
      fun f => ⟨e.symm.toMonoidHom.comp f.val,e.symm.surjective.comp f.property⟩,
      fun f => Subtype.ext (MonoidHom.ext fun x => e.symm_apply_apply (f.val x)),
      fun f => Subtype.ext (MonoidHom.ext fun x => e.apply_symm_apply (f.val x))⟩
  exact Nat.card_congr x

private theorem epi_binary_product_le {J V : Type} [Group J] [Group V] [Finite J] [Finite V] :
    Nat.card (p957_Onto J (V × Multiplicative (ZMod 2))) ≤
      Nat.card (p957_Onto J V) * Nat.card (J →* Multiplicative (ZMod 2)) := by
  let B := Multiplicative (ZMod 2)
  let e : (J →* V × B) ≃ (J →* V) × (J →* B) :=
    ⟨fun f => ((MonoidHom.fst V B).comp f,(MonoidHom.snd V B).comp f),
      fun p => p.1.prod p.2,MonoidHom.prod_unique,
      fun p => Prod.ext (MonoidHom.fst_comp_prod p.1 p.2) (MonoidHom.snd_comp_prod p.1 p.2)⟩
  let P : Set ((J →* V) × (J →* B)) := {p | Function.Surjective (e.symm p)}
  let Q : Set ((J →* V) × (J →* B)) := {p | Function.Surjective p.1}
  have hPQ : P ⊆ Q := by
    intro p hp
    change Function.Surjective (e.symm p) at hp
    exact Prod.fst_surjective.comp hp
  calc
    Nat.card (p957_Onto J (V × B)) = Nat.card P := Nat.card_congr e.subtypeEquivOfSubtype'
    _ ≤ Nat.card Q := Nat.card_mono (Set.toFinite Q) hPQ
    _ = _ := (Nat.card_congr Equiv.prodSubtypeFstEquivSubtypeProd).trans
      (Nat.card_prod (p957_Onto J V) (J →* B))

private theorem symmetric_four_epi_real_le {b : ℕ} (J : Subgroup (Perm (Fin b))) :
    (Nat.card (p957_Onto J S4):ℝ) ≤ Nat.card (S4 ≃* S4)*(2:ℝ)^((1/4:ℝ)*b) := by
  have hc := (Nat.cast_le.mpr (natural_four_epimorphism_card_le J) :
    (Nat.card (p957_Onto J S4):ℝ) ≤ ((2^(b/4)*Nat.card (S4 ≃* S4):ℕ):ℝ))
  push_cast at hc
  rw [mul_comm,← Real.rpow_natCast] at hc
  apply hc.trans
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  have h := Nat.cast_div_le (m := b) (n := 4) (α := ℝ)
  linarith

private theorem symmetric_pairing_kernel_absorbed : quartetPairingOnFour.ker ≤
    ⁅(⊤ : Subgroup S4),quartetPairingOnFour.ker⁆ := by
  apply quartetPairingOnFour_ker_le_of_ne_bot _ inferInstance
  intro hbot
  let a : S4 := swap 0 1
  let k : S4 := swap 0 2 * swap 1 3
  have hk : k ∈ quartetPairingOnFour.ker := by
    change quartetPairingOnFour k = 1
    decide +kernel
  have h := Subgroup.commutator_mem_commutator (Subgroup.mem_top a) hk
  rw [hbot,Subgroup.mem_bot] at h
  exact (by decide +kernel : ⁅a,k⁆ ≠ 1) h

theorem symmetric_four_binary_axis_weight {b : ℕ} (J : Subgroup (Perm (Fin b)))
    (N : Subgroup (S4 × Multiplicative (ZMod 2))) [N.Normal] :
    (Nat.card (p957_Onto J ((S4 × Multiplicative (ZMod 2)) ⧸ N)):ℝ) ≤
      Nat.card (OrbitQuotientMap J (S3 × Multiplicative (ZMod 2))) +
      Nat.card (S4 ≃* S4)*(2:ℝ)^((1/4:ℝ)*b)*Nat.card (J →* Multiplicative (ZMod 2)) := by
  rcases central_binary_product_quotient_cases quartetPairingOnFour quartetPairingOnFour_surjective
    (fun M hM h => quartetPairingOnFour_ker_le_of_ne_bot M hM h)
    symmetric_pairing_kernel_absorbed N with ⟨f,hf⟩ | ⟨e⟩ | ⟨e⟩
  · have h := epi_card_le_quotient_maps_of_cover (J := J) f hf
    exact (by exact_mod_cast h : (Nat.card (p957_Onto J ((S4 × Multiplicative (ZMod 2)) ⧸ N)):ℝ) ≤
      Nat.card (OrbitQuotientMap J (S3 × Multiplicative (ZMod 2)))).trans
        (le_add_of_nonneg_right (by positivity))
  · rw [epi_card_congr_target (J := J) e.some]
    have h₁ : (1:ℝ) ≤ Nat.card (J →* Multiplicative (ZMod 2)) := by
      exact_mod_cast (Nat.card_pos (α := J →* Multiplicative (ZMod 2)))
    exact (symmetric_four_epi_real_le J).trans ((le_mul_of_one_le_right (by positivity) h₁).trans
      (le_add_of_nonneg_left (by positivity)))
  · rw [epi_card_congr_target (J := J) e.some]
    have h := epi_binary_product_le (J := J) (V := S4)
    have hr : (Nat.card (p957_Onto J (S4 × Multiplicative (ZMod 2))):ℝ) ≤
        Nat.card (p957_Onto J S4)*Nat.card (J →* Multiplicative (ZMod 2)) := by
      exact_mod_cast h
    exact hr.trans ((mul_le_mul_of_nonneg_right (symmetric_four_epi_real_le J)
      (by positivity)).trans (le_add_of_nonneg_left (by positivity)))

theorem symmetric_four_binary_quotient_sum_le :
    ∃ A D : ℝ, 0 ≤ A ∧ 0 ≤ D ∧ ∀ b : ℕ,
      (∑ J : Subgroup (Perm (Fin b)),
        (Nat.card (OrbitQuotientMap J (Perm (Fin 4) × Multiplicative (ZMod 2))):ℝ)) ≤
        A*Nat.card (Subgroup (Perm (Fin (b+5)))) +
          D*(2:ℝ)^((1/4:ℝ)*b)*Nat.card (Subgroup (Perm (Fin (b+2)))) := by
  classical
  let axes : ℝ := Nat.card {N : Subgroup (S4 × Multiplicative (ZMod 2)) // N.Normal}
  let aut : ℝ := Nat.card (S4 ≃* S4)
  refine ⟨axes,axes*aut,by positivity,by positivity,?_⟩
  intro b
  obtain ⟨f,hf⟩ := symmetricThree_binary_faithful_five
  have h₅ : (∑ J : Subgroup (Perm (Fin b)),
      (Nat.card (OrbitQuotientMap J (S3 × Multiplicative (ZMod 2))):ℝ)) ≤
      Nat.card (Subgroup (Perm (Fin (b+5)))) := by
    have h := orbitQuotientMap_tail_le b 5 0 0 f.range
    simp only [pow_zero,one_mul,zero_le,ite_true] at h
    exact_mod_cast (show (∑ J : Subgroup (Perm (Fin b)),
      Nat.card (OrbitQuotientMap J (S3 × Multiplicative (ZMod 2)))) ≤
      Nat.card (Subgroup (Perm (Fin (b+5)))) by
      simpa only [← orbit_quotient_maps_congr _ (MonoidHom.ofInjective hf)] using h)
  have h₂ : (∑ J : Subgroup (Perm (Fin b)), (Nat.card (J →* Multiplicative (ZMod 2)):ℝ)) ≤
      Nat.card (Subgroup (Perm (Fin (b+2)))) := by
    have h := orbitQuotientMap_tail_le b 2 0 0 (⊤ : Subgroup (Perm (Fin 2)))
    simp only [pow_zero,one_mul,zero_le,ite_true] at h
    have hh := Finset.sum_le_sum fun (J : Subgroup (Perm (Fin b))) (_ : J ∈ Finset.univ) =>
      binary_character_card_le_quotient_maps J
    exact_mod_cast hh.trans h
  have haxis (J : Subgroup (Perm (Fin b))) :
      (Nat.card (OrbitQuotientMap J (S4 × Multiplicative (ZMod 2))):ℝ) ≤ axes*
        (Nat.card (OrbitQuotientMap J (S3 × Multiplicative (ZMod 2))) +
          aut*(2:ℝ)^((1/4:ℝ)*b)*Nat.card (J →* Multiplicative (ZMod 2))) := by
    let : Fintype {N : Subgroup (S4 × Multiplicative (ZMod 2)) // N.Normal} := Fintype.ofFinite _
    rw [OrbitQuotientMap,Nat.card_sigma,Nat.cast_sum]
    apply (Finset.sum_le_sum fun N _ => by
      let := N.property
      exact symmetric_four_binary_axis_weight J N.val).trans_eq
    simp only [axes,aut,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.card_eq_fintype_card]
  apply (Finset.sum_le_sum fun J _ => haxis J).trans
  rw [← Finset.mul_sum,Finset.sum_add_distrib,← Finset.mul_sum,mul_add]
  exact (add_le_add (mul_le_mul_of_nonneg_left h₅ (by positivity))
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h₂ (by positivity)) (by positivity))).trans_eq
      (by ring)

end Erdos1162
end M957

section M979
open Equiv Filter MulAction
open scoped BigOperators IsMulCommutative

namespace Erdos1162

private theorem exists_binary_translation_character {w : ℕ} (hw : Even w)
    (U : Subgroup (Perm (Fin w))) (hU : IsPreprimitive U (Fin w)) (x : Fin w)
    (N : Subgroup U) [N.Normal] [IsMulCommutative N] (hne : N ≠ ⊥)
    (hmin : ∀ K : Subgroup U, K.Normal → K ≤ N → K = ⊥ ∨ K = N) :
    ∃ χ : N →* Multiplicative (ZMod 2), ∃ z : N, χ z ≠ 1 := by
  have hc := (Nat.card_congr (primitive_commutative_normal_eval_equiv hU x N hne)).trans (Nat.card_fin w)
  obtain ⟨p,hp,_,he⟩ := exists_prime_forall_pow_eq_one_of_minimal N hne hmin
  replace he : ∀ a : N, a^p = 1 := fun a => Subtype.ext (by simpa using he a a.2)
  let : Fact p.Prime := ⟨hp⟩
  have hP : IsPGroup p N := fun a => ⟨1,by simpa only [pow_one] using he a⟩
  obtain ⟨d,hd⟩ := hP.exists_card_eq
  have hdvd : 2 ∣ p^d := hd ▸ hc.symm ▸ even_iff_two_dvd.mp hw
  have hp₂ := Nat.prime_two.dvd_of_dvd_pow hdvd
  have htwo := (Nat.dvd_prime hp).mp hp₂ |>.resolve_left (by decide)
  subst p
  let : Module (ZMod 2) (Additive N) := zmodModule he
  obtain ⟨z,hz⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp hne
  obtain ⟨f,hf⟩ := Module.Projective.exists_dual_ne_zero (ZMod 2)
    (show Additive.ofMul z ≠ 0 from hz)
  exact ⟨f.toAddMonoidHom.toMultiplicative,z,hf⟩

theorem even_primitive_affine_local_forward_row {w : ℕ} (hw : Even w) (hw₆ : 6 ≤ w)
    (U : Subgroup (Perm (Fin w))) (hU : IsPreprimitive U (Fin w))
    (N : Subgroup U) [N.Normal] [IsMulCommutative N] (hne : N ≠ ⊥)
    (hmin : ∀ K : Subgroup U, K.Normal → K ≤ N → K = ⊥ ∨ K = N)
    (hcoarse : ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop,
      (Nat.card (Subgroup (Perm (Fin n))):ℝ) ≤ (2:ℝ)^((1/16+δ)*(n:ℝ)^2)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop,
      subgroupFamilyRatio n (fun H => ∃ u, InducesLocalAction H u U) ≤
        K*(2:ℝ)^(-(1/256:ℝ)*n)/n * ∑ m ∈ Finset.range n,(fun n : ℕ => subgroupFamilyRatio n (fun _ => True)) m := by
  let x : Fin w := ⟨0,by omega⟩
  let L := pointStabilizerComparator U x
  let q := QuotientGroup.mk' N
  have hself := (primitive_commutative_normal_centralizer_eq hU x N hne).le
  have hproper (M : Subgroup U) (hM : M.Normal) (hMbot : M ≠ ⊥) : N ≤ M := by
    let := hM
    exact primitive_commutative_minimal_normal_le_nontrivial_normal hU x N hne hmin M hMbot
  let : IsPretransitive N (Fin w) := ⟨fun a b => by
    obtain ⟨g,hg⟩ := (primitive_commutative_normal_eval_equiv hU a N hne).surjective b
    exact ⟨g,hg⟩⟩
  obtain ⟨π,hπ⟩ := quotient_has_point_stabilizer_comparator U x N
  obtain ⟨χ,z,hz⟩ := exists_binary_translation_character hw U hU x N hne hmin
  let A := Nat.card (U ≃* U)
  have hweight (b : ℕ) (J : Subgroup (Perm (Fin b))) :
      (Nat.card (OrbitQuotientMap J U):ℝ) ≤
        Nat.card (OrbitQuotientMap J L)+(A:ℝ)*(2:ℝ)^((1/2:ℝ)*b) := by
    have hsplit := card_orbitQuotientMap_le_of_ker_le J q
      (QuotientGroup.mk'_surjective N) (by simpa [q,QuotientGroup.ker_mk'] using hproper)
    have hepi := affine_fixed_source_epimorphisms_le_prime_characters N hne hproper hself
      (by decide : Nat.Prime 2) J χ ⟨z,hz⟩
    have hh := hsplit.trans (Nat.add_le_add (orbitQuotientMap_card_le_of_surjective J π hπ) hepi)
    have hr : (Nat.card (OrbitQuotientMap J U):ℝ) ≤
        Nat.card (OrbitQuotientMap J L)+(A:ℝ)*(2:ℝ)^(b/2) := by exact_mod_cast hh
    apply hr.trans
    apply add_le_add_right
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg A)
    rw [← Real.rpow_natCast]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    have h : ((b/2:ℕ):ℝ)*2 ≤ b := by exact_mod_cast Nat.div_mul_le_self b 2
    linarith
  have hhalf : (2:ℝ)*((w/2:ℕ):ℝ) = (w:ℝ) := by
    exact_mod_cast (show 2*(w/2) = w by obtain ⟨k,hk⟩ := hw; omega)
  have hpred : ((w-1:ℕ):ℝ) = (w:ℝ)-1 := by rw [Nat.cast_sub (by omega : 1 ≤ w)]; norm_num
  have hwr : (6:ℝ) ≤ w := by exact_mod_cast hw₆
  obtain ⟨K,hK,hrow⟩ := strict_width_quotient_comparison_recurrence_additive w (w-1) 0 U L
    1 0 A (1/2) (by norm_num) (Nat.cast_nonneg A) (by linarith) (by linarith)
    (.of_forall fun b J => by
      simpa only [zero_mul,Real.rpow_zero,pow_zero,one_mul,mul_one] using hweight b J)
    hcoarse
  refine ⟨K,hK,forward_row_of_strict_quotient_recurrence (by omega) U hK ?_⟩
  filter_upwards [hrow] with b hb
  apply hb.trans
  apply mul_le_mul_of_nonneg_right _ (div_nonneg (Nat.cast_nonneg _) (subgroupCountBenchmark_pos _).le)
  apply mul_le_mul_of_nonneg_left _ hK
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
  rw [neg_le_neg_iff,le_min_iff]
  constructor <;> linarith

end Erdos1162
end M979

section M993
open Equiv Filter MulAction
open scoped BigOperators IsMulCommutative Pointwise

namespace Erdos1162

theorem odd_affine_block_local_forward_row {w : ℕ}
    (U : Subgroup (Perm (Fin w))) [IsPretransitive U (Fin w)] {x : Fin w}
    {B : Set (Fin w)} (hB : IsMinimalBlock U x B) (hOdd : Odd (Nat.card B))
    (hr : 5 ≤ Nat.card B)
    (N : Subgroup (inducedGroup (stabilizer U B) B)) [N.Normal] [IsMulCommutative N] (hN : N ≠ ⊥)
    (hcoarse : ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop,
      (Nat.card (Subgroup (Perm (Fin n))):ℝ) ≤ (2:ℝ)^((1/16+δ)*(n:ℝ)^2)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop,
      subgroupFamilyRatio n (fun H => ∃ u, InducesLocalAction H u U) ≤
        K*(2:ℝ)^(-(1/256:ℝ)*n)/n * ∑ m ∈ Finset.range n,(fun n : ℕ => subgroupFamilyRatio n (fun _ => True)) m := by
  obtain ⟨v,L,D,η,hD,hgap,hcount⟩ := odd_affine_block_comparison U hB hOdd hr N hN
  obtain ⟨K,hK,hrow⟩ := strict_width_quotient_comparison_recurrence w v 0 U L D η hD
    (by linarith) (.of_forall fun b J => by simpa only [pow_zero,mul_one] using hcount b J) hcoarse
  refine ⟨K,hK,forward_row_of_strict_quotient_recurrence (Nat.zero_lt_of_lt x.isLt) U hK ?_⟩
  filter_upwards [hrow] with b hb
  apply hb.trans
  apply mul_le_mul_of_nonneg_right _ (div_nonneg (Nat.cast_nonneg _) (subgroupCountBenchmark_pos _).le)
  apply mul_le_mul_of_nonneg_left _ hK
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  have hrate : (1/64:ℝ) ≤ (((w/2:ℕ):ℝ)/4-η-(v:ℝ)/8)/6 := by linarith
  linarith only [mul_le_mul_of_nonneg_right hrate (Nat.cast_nonneg (α := ℝ) b)]

def HasOddAffineBlockAction {w : ℕ} (U : Subgroup (Perm (Fin w))) : Prop :=
  ∃ (ht : IsPretransitive U (Fin w)) (x : Fin w),
    letI := ht
    ∃ B : Set (Fin w), IsMinimalBlock U x B ∧
      Odd (Nat.card B) ∧ 5 ≤ Nat.card B ∧
      ∃ N : Subgroup (inducedGroup (stabilizer U B) B), N.Normal ∧ IsMulCommutative N ∧ N ≠ ⊥

def HasBoundedOddAffineBlockAction (W : ℕ) {n : ℕ} (H : Subgroup (Perm (Fin n))) : Prop :=
  ∃ (w : ℕ), w < W ∧ ∃ U : Subgroup (Perm (Fin w)),
    HasOddAffineBlockAction U ∧ ∃ u, InducesLocalAction H u U

theorem bounded_odd_affine_block_forward_row (W : ℕ)
    (hcoarse : ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop,
      (Nat.card (Subgroup (Perm (Fin n))):ℝ) ≤ (2:ℝ)^((1/16+δ)*(n:ℝ)^2)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop,
      subgroupFamilyRatio n (HasBoundedOddAffineBlockAction W) ≤
        K*(2:ℝ)^(-(1/256:ℝ)*n)/n * ∑ m ∈ Finset.range n,(fun n : ℕ => subgroupFamilyRatio n (fun _ => True)) m := by
  classical
  let T := Σ w : Fin W, {U : Subgroup (Perm (Fin w.val)) // HasOddAffineBlockAction U}
  let : Fintype T := Fintype.ofFinite _
  let P (t : T) {n : ℕ} (H : Subgroup (Perm (Fin n))) := ∃ u, InducesLocalAction H u t.2.val
  have hrow (t : T) : ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop,
      subgroupFamilyRatio n (P t) ≤ K*(2:ℝ)^(-(1/256:ℝ)*n)/n * ∑ m ∈ Finset.range n,(fun n : ℕ => subgroupFamilyRatio n (fun _ => True)) m := by
    obtain ⟨ht,x,B,hB,hOdd,hr,N,hN,hComm,hNne⟩ := t.2.property
    let := ht
    let := hN
    let := hComm
    exact odd_affine_block_local_forward_row t.2.val hB hOdd hr N hNne hcoarse
  choose K hK hrows using hrow
  refine ⟨∑ t, K t,Finset.sum_nonneg (fun t _ => hK t),?_⟩
  filter_upwards [Filter.eventually_all.mpr hrows] with n hn
  let Src := {H : Subgroup (Perm (Fin n)) // HasBoundedOddAffineBlockAction W H}
  let Rows (t : T) := {H : Subgroup (Perm (Fin n)) // P t H}
  have hmark (H : Src) : ∃ t : T, P t H.val := by
    obtain ⟨w,hw,U,hU,u,hu⟩ := H.property
    exact ⟨⟨⟨w,hw⟩,⟨U,hU⟩⟩,u,hu⟩
  let mark (H : Src) : Σ t : T, Rows t := ⟨(hmark H).choose,H.val,(hmark H).choose_spec⟩
  have hi : Function.Injective mark := fun _ _ h =>
    Subtype.ext (congrArg (fun t : Σ t : T, Rows t => t.2.val) h)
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
end M993

section M1014
open Equiv MulAction
open scoped Pointwise

namespace Erdos1162

open WreathProduct CenterlessQuotientEpimorphisms

variable (U : Subgroup (Perm (Fin 9))) [IsPretransitive U (Fin 9)]
  {x : Fin 9} {B : Set (Fin 9)} (hB : IsMinimalBlock U x B) (hsize : Nat.card B = 3)

private theorem nine_triple_top_surjective : Function.Surjective (nineTripleBlockTop U hB hsize) := by
  intro t
  obtain ⟨a,ha⟩ := toInducedGroup_surjective t
  exact ⟨a,ha⟩

private theorem nine_translation_le_top_kernel : (nineTripleTranslationKernel U hB hsize) ≤ MonoidHom.ker (nineTripleBlockTop U hB hsize) := by
  intro z hz
  exact (mem_ker_map_comp.mp hz).1

private theorem nine_same_signed_conjugates_in_quotient (N : Subgroup U) [N.Normal]
    {a b : U} (he : QuotientGroup.mk' (nineTripleTranslationKernel U hB hsize) a = QuotientGroup.mk' (nineTripleTranslationKernel U hB hsize) b)
    {v : U ⧸ N} (hv : v ∈ Subgroup.map (QuotientGroup.mk' N) (nineTripleTranslationKernel U hB hsize)) :
    QuotientGroup.mk' N a*v*(QuotientGroup.mk' N a)⁻¹ =
      QuotientGroup.mk' N b*v*(QuotientGroup.mk' N b)⁻¹ := by
  obtain ⟨z,hz,rfl⟩ := hv
  let z' : (nineTripleTranslationKernel U hB hsize) := ⟨z,hz⟩
  let e := quartetTernaryKernelEquiv (MonoidHom.range (tripleBlockComponentMap U hsize)) (tripleBlockComponent_three_dvd U hB hsize)
  let ψ := vectorKernelCoordinates (tripleBlockWreath U hB hsize) (MonoidHom.comp Perm.sign (Subgroup.subtype (MonoidHom.range (tripleBlockComponentMap U hsize)))) e
  have hψ : Function.Injective ψ := vectorKernelCoordinates_injective (tripleBlockWreath U hB hsize) (MonoidHom.comp Perm.sign (Subgroup.subtype (MonoidHom.range (tripleBlockComponentMap U hsize)))) e
    (tripleBlockWreath_injective U hB hsize)
  have hc : MulAut.conjNormal a z' = MulAut.conjNormal b z' := by
    apply hψ
    apply Multiplicative.toAdd.injective
    change (vectorKernelCoordinates (tripleBlockWreath U hB hsize) (MonoidHom.comp Perm.sign (Subgroup.subtype (MonoidHom.range (tripleBlockComponentMap U hsize)))) e (MulAut.conjNormal a z')).toAdd =
      (vectorKernelCoordinates (tripleBlockWreath U hB hsize) (MonoidHom.comp Perm.sign (Subgroup.subtype (MonoidHom.range (tripleBlockComponentMap U hsize)))) e (MulAut.conjNormal b z')).toAdd
    rw [vectorKernelCoordinates_conj (tripleBlockWreath U hB hsize) (MonoidHom.comp Perm.sign (Subgroup.subtype (MonoidHom.range (tripleBlockComponentMap U hsize)))) e quartetTernaryRepresentation
      (quartetTernaryKernelEquiv_conj (MonoidHom.range (tripleBlockComponentMap U hsize)) (tripleBlockComponent_three_dvd U hB hsize)),
      vectorKernelCoordinates_conj (tripleBlockWreath U hB hsize) (MonoidHom.comp Perm.sign (Subgroup.subtype (MonoidHom.range (tripleBlockComponentMap U hsize)))) e quartetTernaryRepresentation
      (quartetTernaryKernelEquiv_conj (MonoidHom.range (tripleBlockComponentMap U hsize)) (tripleBlockComponent_three_dvd U hB hsize)),he]
  have hc' := congrArg (fun k : (nineTripleTranslationKernel U hB hsize) => (QuotientGroup.mk' N) k.val) hc
  change QuotientGroup.mk' N (a*z*a⁻¹) = QuotientGroup.mk' N (b*z*b⁻¹) at hc'
  simpa only [map_mul,map_inv] using hc'

set_option maxHeartbeats 600000 in

theorem nine_diagonal_retained_epimorphisms_le
    (hdiag : ∀ r : U ⧸ (nineTripleTranslationKernel U hB hsize), ((tripleBlockSignWreath U hB hsize) r).right = 1 → ∀ i j : blockSystem U B, ((tripleBlockSignWreath U hB hsize) r).left i = ((tripleBlockSignWreath U hB hsize) r).left j)
    (hreflection : ∃ r : U ⧸ (nineTripleTranslationKernel U hB hsize), ((tripleBlockSignWreath U hB hsize) r).right = 1 ∧ ∃ i : blockSystem U B, ((tripleBlockSignWreath U hB hsize) r).left i ≠ 1)
    (N : Subgroup U) [N.Normal] (hkeep : ¬ (nineTripleTranslationKernel U hB hsize) ≤ N)
    {b : ℕ} (J : Subgroup (Perm (Fin b))) :
    Nat.card {f : J →* U ⧸ N // Function.Surjective f} ≤
      Nat.card (OrbitQuotientMap J (inducedGroup U (blockSystem U B)))*3^(b/3)*Nat.card ((U ⧸ N) ≃* (U ⧸ N)) := by
  classical
  let : Fintype (blockSystem U B) := Fintype.ofFinite _
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let hτ := nine_triple_top_surjective U hB hsize
  let : (N.map (nineTripleBlockTop U hB hsize)).Normal := (inferInstance : N.Normal).map (nineTripleBlockTop U hB hsize) hτ
  let Q := (inducedGroup U (blockSystem U B)) ⧸ N.map (nineTripleBlockTop U hB hsize)
  let π : (U ⧸ N) →* Q := quotientImageTop (nineTripleBlockTop U hB hsize) hτ N
  let p : (inducedGroup U (blockSystem U B)) →* Q := imageTopProjection (nineTripleBlockTop U hB hsize) hτ N
  let q := QuotientGroup.mk' N
  let K := Subgroup.map q (MonoidHom.ker (nineTripleBlockTop U hB hsize))
  let W := Subgroup.map q (nineTripleTranslationKernel U hB hsize)
  let : W.Normal := (inferInstance : Subgroup.Normal (nineTripleTranslationKernel U hB hsize)).map q (QuotientGroup.mk'_surjective N)
  have hπ : Function.Surjective π := quotientImageTop_surjective (nineTripleBlockTop U hB hsize) hτ N
  have hK : π.ker = K := quotientImageTop_ker (nineTripleBlockTop U hB hsize) hτ N
  have hWK : W ≤ K := Subgroup.map_mono (nine_translation_le_top_kernel U hB hsize)
  obtain ⟨_,_,_,hZ,hD⟩ := nine_diagonal_reflection_retention U hB hsize hdiag hreflection N hkeep
  let eK : π.ker ≃* K := MulEquiv.subgroupCongr hK
  let eD : commutator π.ker ≃* W :=
    ((eK.subgroupMap (commutator π.ker)).trans
      (MulEquiv.subgroupCongr ((map_commutator_of_surjective eK.surjective).trans hD))).trans
        (Subgroup.subgroupOfEquivOfLe hWK)
  have hEval (v : commutator π.ker) : (eD v).val = v.val.val := rfl
  have hcenter (v : π.ker) (hcomm : ∀ w : π.ker, Commute v w) : v = 1 := by
    apply eK.injective
    rw [map_one]
    apply Subgroup.mem_bot.mp
    rw [← hZ]
    apply Subgroup.mem_center_iff.mpr
    intro w
    obtain ⟨z,rfl⟩ := eK.surjective w
    exact ((hcomm z).map eK.toMonoidHom).eq.symm
  obtain ⟨a,_,hcycle⟩ := nine_triple_top_fourth_cycle U hB hsize
  let e := quartetTernaryKernelEquiv (MonoidHom.range (tripleBlockComponentMap U hsize)) (tripleBlockComponent_three_dvd U hB hsize)
  obtain ⟨χ,hχ⟩ := elementary_wreath_quotient_character_of_cyclic_lift (tripleBlockWreath U hB hsize) (MonoidHom.comp Perm.sign (Subgroup.subtype (MonoidHom.range (tripleBlockComponentMap U hsize)))) e
    quartetTernaryRepresentation (quartetTernaryKernelEquiv_conj (MonoidHom.range (tripleBlockComponentMap U hsize)) (tripleBlockComponent_three_dvd U hB hsize))
    (tripleBlockWreath_injective U hB hsize) (a^4) (blockSystem.baseBlock U B) hcycle N
  let χD := χ.comp eD.toMonoidHom
  let β (n : ℤ) : MulAut (commutator π.ker) :=
    (eD.trans (MulAut.conjNormal (q (a^4) ^ n))).trans eD.symm
  have hsep (z : commutator π.ker) (hz : ∀ n, χD (β n z) = 1) : z = 1 := by
    apply eD.injective
    rw [map_one]
    apply hχ
    intro n
    have hn := hz n
    change χ (eD (eD.symm (MulAut.conjNormal (q (a^4) ^ n) (eD z)))) = 1 at hn
    simpa only [eD.apply_symm_apply] using hn
  have hs (ψ : {f : J →* Q // Function.Surjective f}) :
      ∃ (C : Type) (_ : Finite C) (signature : Lift π ψ.val → C),
        Nat.card C ≤ 3^(b/3) ∧
          (∀ f g, signature f = signature g → commutatorRestriction π ψ.val f = commutatorRestriction π ψ.val g) := by
    obtain ⟨z,hz⟩ := ψ.property (p ((nineTripleBlockTop U hB hsize) a))
    let zpow (n : ℤ) := (z^4)^n
    have hmatch (f : Lift π ψ.val) (n : ℤ) (w : commutator π.ker) :
        (β n w).val.val = f.val.val (zpow n)*w.val.val*(f.val.val (zpow n))⁻¹ := by
      have htop : π (f.val.val z) = p ((nineTripleBlockTop U hB hsize) a) := (DFunLike.congr_fun f.property z).trans hz
      obtain ⟨y,hy,hyt⟩ := exists_representative_with_top (nineTripleBlockTop U hB hsize) hτ N (f.val.val z) ((nineTripleBlockTop U hB hsize) a) htop
      have hsign : QuotientGroup.mk' (nineTripleTranslationKernel U hB hsize) ((a^4)^n) = QuotientGroup.mk' (nineTripleTranslationKernel U hB hsize) ((y^4)^n) := by
        rw [map_zpow,map_zpow,nine_diagonal_fourth_lifts_same_sign U hB hsize hdiag hyt.symm]
      have hsource : f.val.val (zpow n) = q ((y^4)^n) := by
        change f.val.val ((z^4)^n) = q ((y^4)^n)
        rw [map_zpow,map_zpow,map_pow,map_pow,hy]
      have hconj : (β n w).val.val = q ((a^4)^n)*w.val.val*(q ((a^4)^n))⁻¹ := by
        rw [← hEval (β n w)]
        change (eD (eD.symm (MulAut.conjNormal (q (a^4) ^ n) (eD w)))).val = _
        rw [eD.apply_symm_apply]
        change (q (a^4)^n)*(eD w).val*(q (a^4)^n)⁻¹ = _
        rw [hEval,map_zpow]
      rw [hsource]
      have hw : w.val.val ∈ W := by
        rw [← hEval w]
        exact (eD w).property
      exact hconj.trans (nine_same_signed_conjugates_in_quotient U hB hsize N hsign hw)
    let C := commutator ψ.val.ker →* Multiplicative (ZMod 3)
    let hfin : Finite C := Finite.of_injective (fun c : C => (c : commutator ψ.val.ker → Multiplicative (ZMod 3)))
      DFunLike.coe_injective
    let emb := J.subtype.comp (ψ.val.ker.subtype.comp (commutator ψ.val.ker).subtype)
    have hei : Function.Injective emb := J.subtype_injective.comp
      (ψ.val.ker.subtype_injective.comp (commutator ψ.val.ker).subtype_injective)
    have hC : Nat.card C ≤ 3^(b/3) := by
      rw [Nat.card_congr (MonoidHom.ofInjective hei).monoidHomCongrLeftEquiv]
      exact permutation_prime_character_card_le Nat.prime_three emb.range
    refine ⟨C,hfin,fun f => χD.comp (commutatorRestrictionToDerived π ψ.val f),hC,?_⟩
    intro f g hfg
    exact commutatorRestriction_eq_of_diagonal_signature_eq π ψ.val χD zpow β hmatch hsep hfg
  have hcount := card_epimorphisms_le_quotient_commutator_signatures π hπ hcenter (3^(b/3)) hs
  have hp : Function.Surjective p := QuotientGroup.mk'_surjective _
  have ht := card_surjective_le_card_orbitQuotientMap hp J
  exact hcount.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ ht))

end Erdos1162
end M1014

section M1021
open Equiv MulAction
open scoped Pointwise

namespace Erdos1162

theorem nine_mixed_quotient_maps_le (U : Subgroup (Perm (Fin 9))) [IsPretransitive U (Fin 9)]
    {x : Fin 9} {B : Set (Fin 9)} (hB : IsMinimalBlock U x B) (hsize : Nat.card B = 3)
    (hmix : HasMixedTernarySigns (tripleBlockSignWreath U hB hsize)) :
    ∃ V : Subgroup (Perm (Fin 6)), ∀ (b : ℕ) (J : Subgroup (Perm (Fin b))),
      Nat.card (OrbitQuotientMap J U) ≤ Nat.card (OrbitQuotientMap J V) +
        Nat.card (U ≃* U)*3^(b/3) := by
  let : Group.IsSolvable U := nine_triple_block_isSolvable U hB hsize
  let E := nineTripleTranslationKernel U hB hsize
  let f := nineTripleSignPermutation U hB hsize
  let π := QuotientGroup.mk' E
  have hE := nine_triple_translation_kernel_ne_bot U hB hsize
  have hmin := nine_mixed_translation_minimal U hB hsize hmix
  have hself := nine_mixed_translation_self_centralizing U hB hsize hmix
  obtain ⟨χ,hχ⟩ := nine_translation_exists_ternary_character U hB hsize
  refine ⟨f.range,fun b J => ?_⟩
  have hker (N : Subgroup U) (hN : N.Normal) (hne : N ≠ ⊥) : π.ker ≤ N := by
    change (QuotientGroup.mk' E).ker ≤ N
    rw [QuotientGroup.ker_mk']
    exact minimal_self_centralizing_le_nontrivial_normal E hmin hself N hN hne
  have h := card_orbitQuotientMap_le_of_ker_le J π (QuotientGroup.mk'_surjective E) hker
  have hepi := solvable_minimal_self_centralizing_epimorphisms_le_prime_characters E
    hE hmin hself Nat.prime_three J χ hχ
  rw [orbit_quotient_maps_congr J (MonoidHom.ofInjective (nineTripleSignPermutation_injective U hB hsize))] at h
  exact h.trans (Nat.add_le_add_left hepi _)

end Erdos1162
end M1021

section M1037
open Equiv Filter MulAction
open scoped BigOperators

namespace Erdos1162

private theorem ternary_character_power_le (b : ℕ) :
    ((3:ℕ)^(b/3):ℝ) ≤ (2:ℝ)^((2/3:ℝ)*b) := by
  have hN : 3^(b/3) ≤ 2^(2*(b/3)) := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left (by decide) _
  have hR : ((3:ℕ)^(b/3):ℝ) ≤ (2:ℝ)^(2*(b/3)) := by exact_mod_cast hN
  have hdiv : (3:ℝ)*((b/3:ℕ):ℝ) ≤ b := by exact_mod_cast Nat.mul_div_le b 3
  have hex : ((2*(b/3):ℕ):ℝ) ≤ (2/3:ℝ)*b := by
    push_cast
    linarith
  exact hR.trans ((Real.rpow_natCast _ _).symm.le.trans
    (Real.rpow_le_rpow_of_exponent_le (by norm_num) hex))

theorem primitive_nine_affine_local_forward_row
    (U : Subgroup (Perm (Fin 9))) (hU : IsPreprimitive U (Fin 9))
    (N : Subgroup U) [N.Normal] [IsMulCommutative N] (hne : N ≠ ⊥)
    (hmin : ∀ K : Subgroup U, K.Normal → K ≤ N → K = ⊥ ∨ K = N)
    (hcoarse : ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop,
      (Nat.card (Subgroup (Perm (Fin n))):ℝ) ≤ (2:ℝ)^((1/16+δ)*(n:ℝ)^2)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop,
      subgroupFamilyRatio n (fun H => ∃ u, InducesLocalAction H u U) ≤
        K*(2:ℝ)^(-(1/256:ℝ)*n)/n * ∑ m ∈ Finset.range n,(fun n : ℕ => subgroupFamilyRatio n (fun _ => True)) m := by
  let : Group.IsSolvable U := primitive_nine_affine_solvable U hU N hne hmin
  obtain ⟨e⟩ := primitive_nine_translation_plane U hU N hne hmin
  obtain ⟨V,D,hcomp⟩ := primitive_nine_affine_quotient_maps_le U hU N hne hmin
  let χ : N →* Multiplicative (ZMod 3) :=
    (Pi.evalMonoidHom (fun _ : Fin 2 => Multiplicative (ZMod 3)) 0).comp e.toMonoidHom
  have hχ : ∃ z : N, χ z ≠ 1 := by
    let v : Multiplicative TernaryPlane := Multiplicative.ofAdd (fun _ => 1)
    refine ⟨e.symm v,?_⟩
    change (e (e.symm v)).toAdd 0 ≠ 0
    rw [e.apply_symm_apply]
    decide
  have hself := (primitive_commutative_normal_centralizer_eq hU (0 : Fin 9) N hne).le
  let A := Nat.card (U ≃* U)
  have hweight (b : ℕ) (J : Subgroup (Perm (Fin b))) :
      (Nat.card (OrbitQuotientMap J U):ℝ) ≤
        (D:ℝ)*Nat.card (OrbitQuotientMap J V) + (A:ℝ)*(2:ℝ)^((2/3:ℝ)*b) := by
    have hepi := solvable_minimal_self_centralizing_epimorphisms_le_prime_characters
      N hne hmin hself (by decide : Nat.Prime 3) J χ hχ
    have hcard := (hcomp b J).trans (Nat.add_le_add_right hepi _)
    have hreal : (Nat.card (OrbitQuotientMap J U):ℝ) ≤
        (D:ℝ)*Nat.card (OrbitQuotientMap J V) + (A:ℝ)*((3:ℕ)^(b/3):ℝ) := by
      rw [add_comm]
      exact_mod_cast hcard
    exact hreal.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (ternary_character_power_le b) (Nat.cast_nonneg A)))
  obtain ⟨K,hK,hrow⟩ := strict_width_quotient_comparison_recurrence_additive 9 6 0 U V
    D 0 A (2/3) (Nat.cast_nonneg D) (Nat.cast_nonneg A) (by norm_num) (by norm_num)
    (.of_forall fun b J => by
      simpa only [zero_mul,Real.rpow_zero,pow_zero,one_mul,mul_one] using hweight b J)
    hcoarse
  refine ⟨K,hK,forward_row_of_strict_quotient_recurrence (by decide) U hK ?_⟩
  filter_upwards [hrow] with b hb
  apply hb.trans
  apply mul_le_mul_of_nonneg_right _
    (div_nonneg (Nat.cast_nonneg _) (subgroupCountBenchmark_pos _).le)
  apply mul_le_mul_of_nonneg_left _ hK
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
  norm_num

def IsPrimitiveAffineNineAction (U : Subgroup (Perm (Fin 9))) : Prop :=
  IsPreprimitive U (Fin 9) ∧
    ∃ N : Subgroup U, N.Normal ∧ IsMulCommutative N ∧ N ≠ ⊥ ∧
      ∀ M : Subgroup U, M.Normal → M ≤ N → M = ⊥ ∨ M = N

def HasPrimitiveAffineNineOrbit {n : ℕ} (H : Subgroup (Perm (Fin n))) : Prop :=
  ∃ U : Subgroup (Perm (Fin 9)), IsPrimitiveAffineNineAction U ∧ ∃ u, InducesLocalAction H u U

theorem primitive_nine_affine_forward_row
    (hcoarse : ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop,
      (Nat.card (Subgroup (Perm (Fin n))):ℝ) ≤ (2:ℝ)^((1/16+δ)*(n:ℝ)^2)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop,
      subgroupFamilyRatio n HasPrimitiveAffineNineOrbit ≤
        K*(2:ℝ)^(-(1/256:ℝ)*n)/n * ∑ m ∈ Finset.range n,(fun n : ℕ => subgroupFamilyRatio n (fun _ => True)) m := by
  classical
  let T := {U : Subgroup (Perm (Fin 9)) // IsPrimitiveAffineNineAction U}
  let : Fintype T := Fintype.ofFinite _
  let P (t : T) (n : ℕ) (H : Subgroup (Perm (Fin n))) := ∃ u, InducesLocalAction H u t.val
  have hrow (t : T) : ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop,
      subgroupFamilyRatio n (P t n) ≤
        K*(2:ℝ)^(-(1/256:ℝ)*n)/n * ∑ m ∈ Finset.range n,(fun n : ℕ => subgroupFamilyRatio n (fun _ => True)) m := by
    obtain ⟨ht,N,hN,hcomm,hne,hmin⟩ := t.property
    let := hN
    let := hcomm
    exact primitive_nine_affine_local_forward_row t.val ht N hne hmin hcoarse
  choose K hK hrow using hrow
  refine ⟨∑ t, K t,Finset.sum_nonneg (fun t _ => hK t),?_⟩
  filter_upwards [Filter.eventually_all.mpr hrow] with n hn
  let Src := {H : Subgroup (Perm (Fin n)) // HasPrimitiveAffineNineOrbit H}
  let Rows (t : T) := {H : Subgroup (Perm (Fin n)) // P t n H}
  have hm (H : Src) : ∃ t : T, P t n H.val := by
    obtain ⟨U,hU,u,hu⟩ := H.property
    exact ⟨⟨U,hU⟩,u,hu⟩
  let mark (H : Src) : Σ t : T, Rows t := ⟨(hm H).choose,H.val,(hm H).choose_spec⟩
  have hi : Function.Injective mark := fun _ _ h =>
    Subtype.ext (congrArg (fun x : Σ t : T, Rows t => x.2.val) h)
  have hcount := Nat.card_le_card_of_injective mark hi
  rw [Nat.card_sigma] at hcount
  have hreal : (Nat.card Src : ℝ) ≤ ∑ t, (Nat.card (Rows t) : ℝ) := by exact_mod_cast hcount
  rw [subgroupFamilyRatio]
  apply (div_le_div_of_nonneg_right hreal (subgroupCountBenchmark_pos n).le).trans
  rw [Finset.sum_div]
  simp only [subgroupFamilyRatio] at hn
  apply (Finset.sum_le_sum (fun t _ => hn t)).trans_eq
  simp only [mul_div_assoc,← Finset.sum_mul]
  rfl

end Erdos1162
end M1037

section M1061
open Equiv MulAction
open scoped Pointwise

namespace Erdos1162

open WreathProduct

private theorem perm_three_centralizer
    (q a : Perm (Fin 3)) (hne : q ≠ 1) (hq : q^3 = 1) (ha : a*q = q*a) :
    a = 1 ∨ a = q ∨ a = q*q := by
  exact (by decide : ∀ q a : Perm (Fin 3), q ≠ 1 → q^3 = 1 → a*q = q*a →
    a = 1 ∨ a = q ∨ a = q*q) q a hne hq ha

private theorem cubic_graph_coset_embedding {R : Type} [Group R] [Finite R]
    (χ : R →* Perm (Fin 2)) (p : χ.ker →* Perm (Fin 3)) (hp : Function.Injective p)
    (N : Subgroup R) [N.Normal] (hN : Nat.card N = 3) (hle : N ≤ χ.ker) :
    ∃ f : R →* Perm (Fin 5), Function.Injective f := by
  classical
  have hK : Nat.card χ.ker ∣ 6 := by
    have h := Subgroup.card_dvd_of_injective p hp
    rwa [Nat.card_perm,Nat.card_fin,show (3:ℕ).factorial = 6 by decide] at h
  have hχ : Nat.card (R ⧸ χ.ker) ∣ 2 := by
    rw [Nat.card_congr (QuotientGroup.quotientKerEquivRange χ).toEquiv]
    have h := χ.range.card_subgroup_dvd_card
    rwa [Nat.card_perm,Nat.card_fin,show (2:ℕ).factorial = 2 by decide] at h
  have hR : Nat.card R ∣ 12 := by
    rw [χ.ker.card_eq_card_quotient_mul_card_subgroup]
    exact Nat.mul_dvd_mul hχ hK
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let P : Sylow 2 R := Classical.choice inferInstance
  obtain ⟨k,hk⟩ := IsPGroup.iff_card.mp P.isPGroup'
  have hP : ¬ 3 ∣ Nat.card P := by
    rw [hk]
    exact fun h => (by decide : ¬ 3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow h)
  have hR₃ : 3 ∣ Nat.card R := by rw [← hN]; exact N.card_subgroup_dvd_card
  have hindex₃ : 3 ∣ P.index := by
    rw [P.toSubgroup.card_eq_card_quotient_mul_card_subgroup] at hR₃
    exact (Nat.prime_three.dvd_mul.mp hR₃).resolve_right hP
  have hindex₁₂ : P.index ∣ 12 := P.toSubgroup.index_dvd_card.trans hR
  have hindex₂ := P.not_dvd_index
  have hindex : P.index = 3 := by
    have hmax := Nat.le_of_dvd (by decide : 0 < 12) hindex₁₂
    interval_cases h : P.index <;> norm_num [h] at *
  let X := R ⧸ P.toSubgroup
  let t := toPermHom R X
  let e : X ≃ Fin 3 := Finite.equivFinOfCardEq hindex
  have hNker (z : N) (hz : t z.val = 1) : z = 1 := by
    have hm : z.val ∈ P.toSubgroup := by
      rw [← stabilizer_quotient P.toSubgroup]
      exact Equiv.congr_fun hz ((1:R) : X)
    obtain ⟨m,hm'⟩ := P.isPGroup'.exists_orderOf_dvd_pow ⟨z.val,hm⟩
    have h₃ : orderOf z.val ∣ 3 := by
      rw [Subgroup.orderOf_coe,← hN]
      exact orderOf_dvd_natCard z
    have h₂ : orderOf z.val ∣ 2^m := by
      simpa only [Subgroup.orderOf_mk] using hm'
    have he : orderOf z.val = 1 := Nat.eq_one_of_dvd_coprimes
      ((by decide : Nat.Coprime 3 2).pow_right m) h₃ h₂
    exact Subtype.ext (orderOf_eq_one_iff.mp he)
  let t' := e.permCongrHom.toMonoidHom.comp t
  let d := (finSumFinEquiv (m := 3) (n := 2)).permCongrHom.toMonoidHom.comp
    (Perm.sumCongrHom (Fin 3) (Fin 2))
  have hd : Function.Injective d := (finSumFinEquiv (m := 3) (n := 2)).permCongrHom.injective.comp
    Perm.sumCongrHom_injective
  refine ⟨d.comp (t'.prod χ),hd.comp ((injective_iff_map_eq_one (t'.prod χ)).mpr ?_)⟩
  intro g hg
  have ht : t g = 1 := by
    apply e.permCongrHom.injective
    rw [map_one]
    exact congrArg (fun a : Perm (Fin 3) × Perm (Fin 2) => a.1) hg
  have hχg : g ∈ χ.ker :=
    congrArg (fun a : Perm (Fin 3) × Perm (Fin 2) => a.2) hg
  have hcentral (z : N) : MulAut.conjNormal g z = z := by
    let a : N := MulAut.conjNormal g z * z⁻¹
    have ha : t a.val = 1 := by
      change t (g*z.val*g⁻¹*z.val⁻¹) = _
      simp [map_mul,ht]
    have he := hNker a ha
    have h := congrArg (fun b : N => b*z) he
    simpa [a,mul_assoc] using h
  let : Nontrivial N := Finite.one_lt_card_iff_nontrivial.mp (by rw [hN]; decide)
  obtain ⟨z,hz⟩ := exists_ne (1:N)
  let z' : χ.ker := Subgroup.inclusion hle z
  let g' : χ.ker := ⟨g,hχg⟩
  have hgz : g' * z' = z' * g' := by
    apply Subtype.ext
    change g*z.val = z.val*g
    have h := congrArg (fun a : N => a.val*g) (hcentral z)
    change g*z.val*g⁻¹*g = z.val*g at h
    simpa [mul_assoc] using h
  have hz' : p z' ≠ 1 := by
    intro h
    apply hz
    apply Subgroup.inclusion_injective hle
    apply hp
    simpa only [map_one] using h
  have hpow : (p z')^3 = 1 := by
    let j := p.comp (Subgroup.inclusion hle)
    have hz₃ : z^3 = 1 := orderOf_dvd_iff_pow_eq_one.mp (by
      rw [← hN]
      exact orderOf_dvd_natCard z)
    change (j z)^3 = 1
    rw [← map_pow,hz₃,map_one]
  have hmem : g ∈ N := by
    have he := perm_three_centralizer (p z') (p g') hz' hpow (by
      simpa only [map_mul] using congrArg p hgz)
    rcases he with he | he | he
    · rw [← p.map_one] at he
      rw [show g = 1 from congrArg Subtype.val (hp he)]
      exact N.one_mem
    · rw [show g = z.val from congrArg Subtype.val (hp he)]
      exact z.property
    · rw [← map_mul] at he
      rw [show g = z.val*z.val from congrArg Subtype.val (hp he)]
      exact N.mul_mem z.property z.property
  exact congrArg Subtype.val (hNker ⟨g,hmem⟩ ht)

variable (U : Subgroup (Perm (Fin 8))) [IsPretransitive U (Fin 8)]
    {x : Fin 8} {B : Set (Fin 8)} (hB : IsMinimalBlock U x B)
    (hsize : Nat.card B = 4)

theorem two_quartet_common_cubic_quotient_has_faithful_five_label_action
    (hblocks : Nat.card (blockSystem U B) = 2)
    (hthree : 3 ∣ Nat.card (inducedGroup (stabilizer U B) B))
    (hsame : let ρ := quartetPairingWreath U hB hsize
      let f := (quartetPairing (inducedGroup (stabilizer U B) B) hsize).range.subtype
      ∀ i j : blockSystem U B, (quartetCubicCoordinate ρ f i).ker = (quartetCubicCoordinate ρ f j).ker) :
    ∃ f : (U ⧸ quartetTranslationKernel U hB hsize) →* Perm (Fin 5), Function.Injective f := by
  let R := U ⧸ quartetTranslationKernel U hB hsize
  let ρ : R →* WreathProduct (quartetPairing (inducedGroup (stabilizer U B) B) hsize).range
      (inducedGroup U (blockSystem U B)) (blockSystem U B) := quartetPairingWreath U hB hsize
  let f := (quartetPairing (inducedGroup (stabilizer U B) B) hsize).range.subtype
  let e := Finite.equivFinOfCardEq hblocks
  let χ : R →* Perm (Fin 2) := e.permCongrHom.toMonoidHom.comp
    ((inducedGroup U (blockSystem U B)).subtype.comp (wreathTopHom ρ))
  have htop (r : R) (hr : r ∈ χ.ker) : (ρ r).right = 1 := by
    apply Subtype.ext
    apply e.permCongrHom.injective
    rw [Subgroup.coe_one,map_one]
    exact hr
  let p : χ.ker →* Perm (Fin 3) := {
    toFun r := f ((ρ r.val).left (blockSystem.baseBlock U B))
    map_one' := by simp only [Subgroup.coe_one,map_one,SemidirectProduct.one_left,Pi.one_apply]
    map_mul' r s := by
      change f ((ρ (r.val*s.val)).left (blockSystem.baseBlock U B)) = _
      rw [map_mul,mul_left_apply,htop r.val r.property]
      simp only [inv_one,one_smul,map_mul] }
  have hp : Function.Injective p := by
    apply (injective_iff_map_eq_one p).mpr
    intro r hr
    apply Subtype.ext
    exact two_quartet_common_cubic_pairing_graph U hB hsize hblocks hthree hsame
      (blockSystem.baseBlock U B) r.val (htop r.val r.property)
      (Subtype.val_injective (hr.trans (map_one f).symm))
  let N := quartetCubicCore ρ f
  have hN : Nat.card N = 3 := two_quartet_common_cubic_core_card_three U hB hsize hblocks hthree hsame
  have hle : N ≤ χ.ker := by
    intro r hr
    have hg := (mem_ker_map_comp.mp hr).1
    change e.permCongrHom ((ρ r).right.val) = 1
    rw [hg,Subgroup.coe_one,map_one]
  exact cubic_graph_coset_embedding χ p hp N hN hle

end Erdos1162
end M1061

section M107
namespace Erdos1162

open Equiv Filter WreathProduct

theorem bounded_wreath_semisimple_compression_maps_le
    {A D M Q I : Type} [Group A] [Finite A] [Group D] [Finite D] [Group M]
    [Group Q] [MulAction Q I] [Finite I] (ρ : A →* WreathProduct D Q I)
    (φ : D →* M) (hρ : Function.Injective ρ) (hfull : WreathProduct.SurjectiveOnBlockStabilizers ρ)
    (C : DirectPowerDecomposition φ.ker) {B : ℕ} (hB : Nat.card φ.ker ≤ B)
    {b : ℕ} (J : Subgroup (Perm (Fin b))) :
    Nat.card (OrbitQuotientMap J A) ≤
      (2^(B*Nat.card I)*(1+b*(b+1)*B^B)^(B*Nat.card I)) *
        Nat.card (OrbitQuotientMap J ((WreathProduct.map φ).comp ρ).range) := by
  classical
  let π := ((WreathProduct.map φ).comp ρ).rangeRestrict
  let : Finite ((WreathProduct.map φ).comp ρ).range :=
    Finite.of_surjective π ((WreathProduct.map φ).comp ρ).rangeRestrict_surjective
  have hker : π.ker = ((WreathProduct.map φ).comp ρ).ker := MonoidHom.ker_rangeRestrict _
  obtain ⟨t,⟨e⟩⟩ := compression_kernel_simple_power ρ hρ hfull φ C
  have hS2 : 1 < Nat.card C.T := Finite.one_lt_card
  have hcard : Nat.card φ.ker = Nat.card C.T^C.n := by
    simpa only [Nat.card_fun,Nat.card_fin] using Nat.card_congr C.equiv.toEquiv
  have hS : Nat.card C.T ≤ B := by
    rw [hcard] at hB
    exact ((Nat.pow_one _).symm.le.trans
      (Nat.pow_le_pow_right (by omega) C.n_pos)).trans hB
  have hC : C.n ≤ B := by
    rw [hcard] at hB
    exact ((Nat.lt_two_pow_self (n := C.n)).le.trans
      (Nat.pow_le_pow_left (by omega : 2 ≤ Nat.card C.T) _)).trans hB
  have ht : t ≤ B*Nat.card I := by
    have h := Nat.card_le_card_of_injective _ (WreathProduct.pi_kernelCoordinate_injective hρ φ)
    rw [Nat.card_congr e.toEquiv,Nat.card_fun,Nat.card_fin,Nat.card_fun,hcard,← pow_mul] at h
    exact ((Nat.pow_le_pow_iff_right hS2).mp h).trans (Nat.mul_le_mul_right _ hC)
  have haut : Nat.card (MulAut C.T) ≤ B^B := by
    have he : Function.Injective (fun (f : MulAut C.T) => (f : C.T → C.T)) :=
      fun _ _ h => MulEquiv.ext (congrFun h)
    calc
      _ ≤ Nat.card (C.T → C.T) := Nat.card_le_card_of_injective _ he
      _ = Nat.card C.T ^ Nat.card C.T := Nat.card_fun
      _ ≤ B^B := (Nat.pow_le_pow_left hS _).trans (Nat.pow_le_pow_right (by omega) hS)
  let S (_ : Fin t) : Type := C.T
  let e' : π.ker ≃* ∀ i, S i := (MulEquiv.subgroupCongr hker).trans e
  have h := orbitQuotientMap_le_semisimple_centerless_kernel J π
    ((WreathProduct.map φ).comp ρ).rangeRestrict_surjective S e'
      (fun _ => inferInstance) (fun _ => inferInstance) (B^B) (fun _ => haut)
  rw [Fintype.card_fin] at h
  exact h.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul
    (Nat.pow_le_pow_right (by decide) ht) (Nat.pow_le_pow_right (by positivity) ht)))

private theorem eventually_mul_log_le_degree (D : ℕ) :
    ∀ᶠ n : ℕ in atTop, D*(Nat.log 2 n+1) ≤ n := by
  let δ := (1:ℝ)/((D:ℝ)+1)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  filter_upwards [primitive_order_block_budget δ hδ] with n hn
  let l := Nat.log 2 n+1
  have hq : 1 ≤ primitiveOrderBudget n := Nat.succ_le_of_lt (by unfold primitiveOrderBudget; positivity)
  have hreal : (l:ℝ) ≤ (primitiveOrderBudget n:ℝ)*(l:ℝ) :=
    le_mul_of_one_le_left (Nat.cast_nonneg _) (by exact_mod_cast hq)
  have h := hreal.trans (by simpa only [l,Nat.cast_add,Nat.cast_one] using hn)
  have hscaled := (le_div_iff₀ (show (0:ℝ)<(D:ℝ)+1 by positivity)).mp
    (show (l:ℝ) ≤ (n:ℝ)/((D:ℝ)+1) by
      simpa only [δ,one_div,mul_comm (n:ℝ),div_eq_mul_inv,one_mul] using h)
  exact_mod_cast (show (D:ℝ)*(l:ℝ) ≤ n by nlinarith only [hscaled,Nat.cast_nonneg (α := ℝ) l])

theorem bounded_semisimple_wreath_budget (B m : ℕ) (hm : 0 < m) :
    ∀ᶠ s : ℕ in atTop, ∀ b : ℕ,
      2^(B*s)*(1+b*(b+1)*B^B)^(B*s) ≤ 2^(s*(s+b)/m) := by
  let k := B*(Nat.log 2 B+1)
  let C := 4+k
  obtain ⟨N,hN⟩ := eventually_atTop.mp (eventually_mul_log_le_degree (m*B*C))
  filter_upwards [eventually_ge_atTop N] with s hs
  intro b
  let l := Nat.log 2 (s+b)+1
  have hl : 1 ≤ l := Nat.succ_pos _
  have hbl : b+1 ≤ 2^l := (Nat.add_le_add_right (Nat.le_add_left b s) _).trans
    (Nat.lt_pow_succ_log_self (by decide) (s+b))
  have hb : b*(b+1) ≤ 2^(2*l) := by
    rw [mul_comm 2,pow_mul,pow_two]
    exact Nat.mul_le_mul ((Nat.le_succ _).trans hbl) hbl
  have hB : B^B ≤ 2^k := by
    dsimp only [k]
    rw [Nat.mul_comm,pow_mul]
    exact Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self (by decide) B).le _
  have hbody : 1+b*(b+1)*B^B ≤ 2^(1+2*l+k) := by
    have h := Nat.mul_le_mul hb hB
    rw [← pow_add] at h
    have he : 1+(2:ℕ)*l+k = 1+(2*l+k) := by ring
    rw [he,pow_add,pow_one,two_mul]
    exact Nat.add_le_add (Nat.succ_le_of_lt (Nat.two_pow_pos _)) h
  have hbits : (2+2*l+k)*(B*s) ≤ s*(s+b)/m := by
    apply (Nat.le_div_iff_mul_le hm).mpr
    have hloc : 2+2*l+k ≤ C*l := by
      dsimp [C]
      nlinarith only [hl,Nat.mul_le_mul_left k hl]
    calc
      _ ≤ (C*l)*(B*s)*m := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hloc)
      _ = s*((m*B*C)*l) := by ring
      _ ≤ _ := Nat.mul_le_mul_left s (hN (s+b) (by omega))
  calc
    _ ≤ 2^(B*s)*(2^(1+2*l+k))^(B*s) :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hbody _)
    _ = 2^((2+2*l+k)*(B*s)) := by rw [← pow_mul,← pow_add]; congr 1; ring
    _ ≤ _ := Nat.pow_le_pow_right (by decide) hbits

end Erdos1162
end M107

section M198
namespace Erdos1162.ExtraspecialBinaryModule

open ExtraspecialBlock BinaryPermutationGeneration

def augmentationBasis (i : Fin 15) : List (BitVec 8) :=
  (radicalBasis i).map fun (w,a) => actWord w a ^^^ a

def augmentationMask (i : Fin 15) : BitVec 256 := spanMask (augmentationBasis i)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem augmentationBasis_check (i : Fin 15) :
    ((radicalBasis i).all fun (w,a) => blockWordMask.testBit w.val &&
      inMask (moduleMask i) a) = true ∧
      (actionWords.all fun w => (moduleBasis i).all fun a =>
        inMask (augmentationMask i) (actWord w a ^^^ a)) = true := by
  revert i
  decide +kernel

private theorem vector_difference {g : finBlock} {w : Fin 128}
    (hg : g.val = TreeSylowEight.action (TreeSylowEight.word w)) (a : BitVec 8) :
    vector (actWord w a ^^^ a) = shift g⁻¹ (vector a) + vector a := by
  funext j
  rw [vector_xor,Pi.add_apply,Pi.add_apply,vector_actWord,shift_apply,inv_inv]
  change vector a (TreeSylowEight.action (TreeSylowEight.word w) j) + vector a j =
    vector a (g.val j) + vector a j
  rw [hg]

theorem augmentation_eq_submoduleOfCodes (M : Submodule (ZMod 2) (Fin 8 → ZMod 2))
    (i : Fin 15) (hi : ∀ a : BitVec 8, vector a ∈ M ↔ inMask (moduleMask i) a = true) :
    binaryAugmentation finBlock M = submoduleOfCodes (augmentationBasis i) := by
  obtain ⟨hgen,hall⟩ := augmentationBasis_check i
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨⟨g,m⟩,rfl⟩
    obtain ⟨w,hw,he⟩ := mem_finBlock_iff_exists_masked_word.mp (g⁻¹ : finBlock).property
    have hw' : w ∈ actionWords := List.mem_filter.mpr ⟨List.mem_finRange _,hw⟩
    let T : Module.End (ZMod 2) (Fin 8 → ZMod 2) := shift g + LinearMap.id
    have hword (a : BitVec 8) : vector (actWord w a ^^^ a) = T (vector a) := by
      rw [vector_difference he,inv_inv]
      rfl
    obtain ⟨b,hb⟩ := vector_surjective m.val
    have hb' := (inMask_span b _).mp ((hi b).mp (hb.symm ▸ m.property))
    change T m.val ∈ _
    rw [← hb]
    apply linearMap_codedSpan_mem _ T (moduleBasis i) ?_ b hb'
    intro a ha
    rw [← hword,mem_submoduleOfCodes,← inMask_span]
    exact List.all_eq_true.mp (List.all_eq_true.mp hall w hw') a ha
  · rintro _ ⟨a,ha,rfl⟩
    apply codedSpan_mem _ _ ?_ a ha
    intro b hb
    obtain ⟨⟨w,c⟩,hwc,rfl⟩ := List.mem_map.mp hb
    have h := Bool.and_eq_true_iff.mp (List.all_eq_true.mp hgen (w,c) hwc)
    let g : finBlock := ⟨TreeSylowEight.action (TreeSylowEight.word w),
      mem_finBlock_iff_exists_masked_word.mpr ⟨w,h.1,rfl⟩⟩
    let m : M := ⟨vector c,(hi _).mpr h.2⟩
    exact Submodule.subset_span ⟨⟨g⁻¹,m⟩,(vector_difference (g := g) rfl c).symm⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem headTwo_rows_check (i : Fin 15) :
    (codedSpan (moduleBasis i)).Nodup ∧
      (codedSpan (augmentationBasis i)).Nodup ∧
      ((codedSpan (moduleBasis i)).length = 4 * (codedSpan (augmentationBasis i)).length →
        (moduleMask i,augmentationMask i) ∈ headTwoMasks) := by
  revert i
  decide +kernel

theorem exists_headTwoMasks (M : Submodule (ZMod 2) (Fin 8 → ZMod 2))
    (hM : Stable finBlock M) (hcard : Nat.card M = 4 * Nat.card (binaryAugmentation finBlock M)) :
    ∃ row ∈ headTwoMasks,
      (∀ a : BitVec 8, vector a ∈ M ↔ inMask row.1 a = true) ∧
      (∀ a : BitVec 8, vector a ∈ binaryAugmentation finBlock M ↔ inMask row.2 a = true) := by
  obtain ⟨i,hi⟩ := exists_moduleMask M hM
  have hA := augmentation_eq_submoduleOfCodes M i hi
  have haug (a : BitVec 8) : vector a ∈ binaryAugmentation finBlock M ↔
      inMask (augmentationMask i) a = true := by
    rw [hA,mem_submoduleOfCodes,augmentationMask,inMask_span]
  obtain ⟨hnd,hndA,hrow⟩ := headTwo_rows_check i
  have hMcard := card_of_codedSpan M (moduleBasis i) hnd
    (fun a => (hi a).trans (inMask_span a _))
  have hAcard := card_of_codedSpan (binaryAugmentation finBlock M) (augmentationBasis i) hndA
    (fun a => (haug a).trans (inMask_span a _))
  exact ⟨(moduleMask i,augmentationMask i),hrow (hMcard ▸ hAcard ▸ hcard),hi,haug⟩

theorem mem_of_large_fixing_group (M : Submodule (ZMod 2) (Fin 8 → ZMod 2))
    (hM : Stable finBlock M) (hcard : Nat.card M = 4 * Nat.card (binaryAugmentation finBlock M))
    (H : Subgroup (Equiv.Perm (Fin 8))) (hH : H ≤ finBlock) (hlarge : 8 < Nat.card H)
    (v : Fin 8 → ZMod 2)
    (hfix : ∀ g : H, (fun i => v (g.val i) + v i) ∈ binaryAugmentation finBlock M) :
    v ∈ M := by
  obtain ⟨a,rfl⟩ := vector_surjective v
  obtain ⟨row,hrow,hm,ha⟩ := exists_headTwoMasks M hM hcard
  by_contra hnot
  have hout : inMask row.1 a = false := Bool.eq_false_iff.mpr (fun h => hnot ((hm a).mpr h))
  have hle := card_le_fixingWords_length H hH (binaryAugmentation finBlock M : Set _) row.2 a ha hfix
  have hbound := hle.trans (fixingWords_length_le_eight_of_headTwoMasks a row hrow hout)
  omega

end Erdos1162.ExtraspecialBinaryModule
end M198

section M200
open Equiv
open scoped commutatorElement

namespace Erdos1162

namespace ExtraspecialBinaryModule

open BinaryPermutationGeneration

def fixedAxis (K A : Submodule (ZMod 2) (Fin 8 → ZMod 2)) (v : Fin 8 → ZMod 2) : Prop :=
  v ∈ K ∧ ∀ g : ExtraspecialBlock.finBlock, shift g⁻¹ v + v ∈ A

def topAxis (K A : Submodule (ZMod 2) (Fin 8 → ZMod 2)) (g : ExtraspecialBlock.finBlock) : Prop :=
  ∀ v ∈ K, shift g⁻¹ v + v ∈ A

def centralTopAxis (K A : Submodule (ZMod 2) (Fin 8 → ZMod 2))
    (g : ExtraspecialBlock.finBlock) : Prop :=
  g ∈ Subgroup.center ExtraspecialBlock.finBlock ∧ topAxis K A g

end ExtraspecialBinaryModule

namespace CyclicBlockCoordinates

open BinaryPermutationGeneration ExtraspecialBinaryModule

variable {X : Type} {U : Subgroup (Perm X)} (F : CyclicBlockCoordinates U 2 (Fin 8))

private abbrev p200_centerPreimage (N : Subgroup U) [N.Normal] : Subgroup U :=
  (Subgroup.center (U ⧸ N)).comap (QuotientGroup.mk' N)

private theorem p200_commutator_mem_denominator (N : Subgroup U) [N.Normal] {a b : U}
    (h : a ∈ p200_centerPreimage N ∨ b ∈ p200_centerPreimage N) : ⁅a,b⁆ ∈ N := by
  let q := QuotientGroup.mk' N
  have hcomm : q a * q b = q b * q a := by
    rcases h with ha | hb
    · exact (Subgroup.mem_center_iff.mp ha (q b)).symm
    · exact Subgroup.mem_center_iff.mp hb (q a)
  rw [← QuotientGroup.ker_mk' N,MonoidHom.mem_ker,map_commutatorElement]
  exact commutatorElement_eq_one_iff_mul_comm.mpr hcomm

private theorem p200_center_mul_card_eq_preimage_card (N : Subgroup U) [N.Normal] :
    Nat.card (Subgroup.center (U ⧸ N)) * Nat.card N = Nat.card (p200_centerPreimage N) := by
  let q := QuotientGroup.mk' N
  let P := p200_centerPreimage N
  have h := q.ker.relIndex_mul_card (K := P)
  rw [Subgroup.relIndex_ker,QuotientGroup.ker_mk'] at h
  have hN : N ≤ P := by
    intro n hn
    change q n ∈ Subgroup.center (U ⧸ N)
    have he : q n = 1 := (QuotientGroup.eq_one_iff n).mpr hn
    rw [he]
    exact (Subgroup.center (U ⧸ N)).one_mem
  change Nat.card (P.map q) * Nat.card (N ⊓ P : Subgroup U) = Nat.card P at h
  rw [inf_eq_left.mpr hN] at h
  change Nat.card (((Subgroup.center (U ⧸ N)).comap q).map q) * Nat.card N = _ at h
  rwa [Subgroup.map_comap_eq_self_of_surjective (QuotientGroup.mk'_surjective N)] at h

private theorem p200_shift_inv_eq_shift_of_top (g : ExtraspecialBlock.finBlock) (u : U)
    (hu : F.blockPerm u = g.val⁻¹) (v : Fin 8 → ZMod 2) :
    shift g⁻¹ v = shift (F.blockPerm.rangeRestrict u) v := by
  funext i
  change v (g.val i) = v ((F.blockPerm u)⁻¹ i)
  rw [hu,inv_inv]

private theorem p200_mem_axis_of_commutator_mem (N : Subgroup U) (u : U) (k : F.blockKernel)
    (h : ⁅u,k.val⁆ ∈ N) :
    shift (F.blockPerm.rangeRestrict u) (F.displacement k) + F.displacement k ∈
      F.normalSpace (N ⊓ F.blockKernel) inf_le_right := by
  let d : F.blockKernel := MulAut.conjNormal u k * k⁻¹
  have hd : d.val ∈ N ⊓ F.blockKernel := ⟨h,d.property⟩
  rw [← F.bits_commutator_eq_top_difference]
  exact ⟨⟨d.val,hd⟩,rfl⟩

theorem normalF_center_axis_capacities (htop : F.blockPerm.range = ExtraspecialBlock.finBlock)
    (N : Subgroup U) [N.Normal] :
    let K := F.normalSpace F.blockKernel le_rfl
    let A := F.normalSpace (N ⊓ F.blockKernel) inf_le_right
    Nat.card (Subgroup.center (U ⧸ N)) * Nat.card N ≤
      Nat.card {v // fixedAxis K A v} * Nat.card {g // topAxis K A g} ∧
    (N ≤ F.blockKernel → Nat.card (Subgroup.center (U ⧸ N)) * Nat.card N ≤
      Nat.card {v // fixedAxis K A v} * Nat.card {g // centralTopAxis K A g}) := by
  intro K A
  let P := p200_centerPreimage N
  have hcard := F.blockKernel.relIndex_mul_card (K := P)
  rw [Subgroup.relIndex_ker, mul_comm, ← p200_center_mul_card_eq_preimage_card N] at hcard
  have hfixed : Nat.card (F.blockKernel ⊓ P : Subgroup U) ≤ Nat.card {v // fixedAxis K A v} := by
    let f (x : (F.blockKernel ⊓ P : Subgroup U)) : {v // fixedAxis K A v} := by
      let k : F.blockKernel := ⟨x.val,x.property.1⟩
      refine ⟨F.displacement k,⟨⟨k,rfl⟩,?_⟩⟩
      intro g
      have hg : g.val⁻¹ ∈ F.blockPerm.range := htop.symm ▸ ExtraspecialBlock.finBlock.inv_mem g.property
      obtain ⟨u,hu⟩ := hg
      rw [F.p200_shift_inv_eq_shift_of_top g u hu]
      exact F.p200_mem_axis_of_commutator_mem N u k
        (p200_commutator_mem_denominator N (Or.inr x.property.2))
    refine Nat.card_le_card_of_injective f ?_
    intro a b he
    apply Subtype.ext
    have hv : F.displacement (⟨a.val,a.property.1⟩ : F.blockKernel) =
        F.displacement (⟨b.val,b.property.1⟩ : F.blockKernel) :=
      congrArg Subtype.val he
    exact congrArg (fun k : F.blockKernel => k.val) (F.displacementVector_injective (congrArg Multiplicative.ofAdd hv))
  let topImage (x : P.map F.blockPerm) : ExtraspecialBlock.finBlock :=
    ⟨x.val,htop ▸ Subgroup.map_le_range F.blockPerm P x.property⟩
  have htopAxis (x : P.map F.blockPerm) : topAxis K A (topImage x) := by
    intro v hv
    obtain ⟨k,rfl⟩ := hv
    obtain ⟨u,hu,he⟩ := x.property
    have hh : F.blockPerm u⁻¹ = (topImage x).val⁻¹ := by
      rw [map_inv,he]
    rw [F.p200_shift_inv_eq_shift_of_top _ _ hh]
    exact F.p200_mem_axis_of_commutator_mem N u⁻¹ k
      (p200_commutator_mem_denominator N (Or.inl (P.inv_mem hu)))
  have hcentral (hN : N ≤ F.blockKernel) (x : P.map F.blockPerm) :
      topImage x ∈ Subgroup.center ExtraspecialBlock.finBlock := by
    apply Subgroup.mem_center_iff.mpr
    intro g
    apply Subtype.ext
    obtain ⟨u,hu,he⟩ := x.property
    have hg : g.val ∈ F.blockPerm.range := htop.symm ▸ g.property
    obtain ⟨v,hv⟩ := hg
    change g.val * x.val = x.val * g.val
    rw [← he,← hv,← commutatorElement_eq_one_iff_mul_comm,← map_commutatorElement]
    exact MonoidHom.mem_ker.mp (hN (p200_commutator_mem_denominator N (Or.inr hu)))
  constructor
  · have ht : Nat.card (P.map F.blockPerm) ≤ Nat.card {g // topAxis K A g} :=
      Nat.card_le_card_of_injective (fun x => ⟨topImage x,htopAxis x⟩)
        (fun _ _ he => Subtype.ext (congrArg (fun y => y.val.val) he))
    rw [← hcard]
    exact Nat.mul_le_mul hfixed ht
  · intro hN
    have ht : Nat.card (P.map F.blockPerm) ≤ Nat.card {g // centralTopAxis K A g} :=
      Nat.card_le_card_of_injective (fun x => ⟨topImage x,hcentral hN x,htopAxis x⟩)
        (fun _ _ he => Subtype.ext (congrArg (fun y => y.val.val) he))
    rw [← hcard]
    exact Nat.mul_le_mul hfixed ht

end CyclicBlockCoordinates

end Erdos1162
end M200

section M214
open Equiv MulAction

namespace Erdos1162

theorem normalGen_le_of_binary_card_le_pow {G : Type} [Group G] [Finite G]
    (hG : IsPGroup 2 G) (N : Subgroup G) [N.Normal] {k : ℕ} (hn : Nat.card N ≤ 2^k) : normalGenerationNumber N ≤ k := by
  have hpos : 1 ≤ Nat.card (Subgroup.normalClosure (relativeBurnsideDefects N)) := Nat.card_pos
  exact normalGen_le_of_card_le_relativeBurnside_card hG N
    (hn.trans (by simpa only [mul_one] using Nat.mul_le_mul_left (2^k) hpos))

namespace CyclicBlockCoordinates

variable {X : Type} [Finite X] {U : Subgroup (Perm X)}
  (F : CyclicBlockCoordinates U 2 (Fin 8)) [IsPretransitive F.blockPerm.range (Fin 8)]

omit [Finite X] in

theorem card_top_eq_eight_of_elementary (hsq : ∀ g : U, (F.blockPerm g)^2 = 1) :
    Nat.card F.blockPerm.range = 8 := by
  have ht (t : F.blockPerm.range) : t^2 = 1 := by
    obtain ⟨u,rfl⟩ := F.blockPerm.rangeRestrict_surjective t
    exact Subtype.ext (hsq u)
  obtain ⟨_,c,_⟩ := elementaryBinary_action_chart (0 : Fin 8) 3 (by simp) ht
  rw [Nat.card_congr c.toEquiv]
  change Nat.card (Fin 3 → ZMod 2) = 8
  rw [Nat.card_eq_fintype_card]
  decide +kernel

theorem normalGen_le_six_of_elementary_top
    (hRegular : RegularEightSeedBound) (hU : IsPGroup 2 U) (hsq : ∀ g : U, (F.blockPerm g)^2 = 1)
    (N : Subgroup U) [N.Normal] : normalGenerationNumber N ≤ 6 := by
  let f := F.blockPerm.rangeRestrict
  have hf := F.blockPerm.rangeRestrict_surjective
  let : (N.map f).Normal := Subgroup.Normal.map inferInstance _ hf
  have hker : normalGenerationNumber (N ⊓ f.ker) ≤ 3 := by
    rw [show f.ker = F.blockKernel from MonoidHom.ker_rangeRestrict _]
    exact F.normalGen_le_three_of_elementary_eight_top hRegular hsq _ inf_le_right
  have htop : normalGenerationNumber (N.map f) ≤ 3 := by
    apply normalGen_le_of_binary_card_le_pow (hU.of_surjective f hf)
    exact (Subgroup.card_le_card_group _).trans_eq (F.card_top_eq_eight_of_elementary hsq)
  exact normalGenerationNumber_le_add_of_le f hf N hker htop

theorem elementary_top_rank_five_saturates_of_proper_image
    (hRegular : RegularEightSeedBound) (hU : IsPGroup 2 U) (hsq : ∀ g : U, (F.blockPerm g)^2 = 1)
    (N : Subgroup U) [N.Normal] (hnot : N.map F.blockPerm.rangeRestrict ≠ ⊤)
    (hfive : 5 ≤ normalGenerationNumber N) :
    normalGenerationNumber (N ⊓ F.blockKernel) = 3 ∧ normalGenerationNumber (N.map F.blockPerm.rangeRestrict) = 2 ∧
      (N.map F.blockPerm.rangeRestrict).index = 2 := by
  let f := F.blockPerm.rangeRestrict
  have hf := F.blockPerm.rangeRestrict_surjective
  let : (N.map f).Normal := Subgroup.Normal.map inferInstance _ hf
  have hTop := hU.of_surjective f hf
  have hk : f.ker = F.blockKernel := MonoidHom.ker_rangeRestrict _
  have hker : normalGenerationNumber (N ⊓ f.ker) ≤ 3 := by
    rw [hk]
    exact F.normalGen_le_three_of_elementary_eight_top hRegular hsq _ inf_le_right
  have htCard := F.card_top_eq_eight_of_elementary hsq
  have hPidx := (N.map f).one_lt_index_of_ne_top hnot
  have hPsize := (N.map f).index_mul_card
  rw [htCard] at hPsize
  have hPsize₂ := Nat.mul_le_mul_right (Nat.card (N.map f)) hPidx
  rw [hPsize] at hPsize₂
  have hPcard : Nat.card (N.map f) ≤ 4 := by omega
  have hP : normalGenerationNumber (N.map f) ≤ 2 := normalGen_le_of_binary_card_le_pow hTop _ hPcard
  have hsum := normalGenerationNumber_le_inf_ker_add_map f hf N
  have hke : normalGenerationNumber (N ⊓ f.ker) = 3 := by omega
  have hpe : normalGenerationNumber (N.map f) = 2 := by omega
  have hPbig : 2 < Nat.card (N.map f) := by
    by_contra! hsmall
    have h := normalGen_le_of_binary_card_le_pow hTop (N.map f) (k := 1) hsmall
    omega
  have hindex : (N.map f).index = 2 := by nlinarith
  exact ⟨hk ▸ hke,hpe,hindex⟩

end CyclicBlockCoordinates

theorem normalGenerationNumber_le_six_of_card_eq_sixteen {X : Type} [Finite X]
    (hRegular : RegularEightSeedBound) (U : Subgroup (Perm X)) [IsPretransitive U X]
    (hU : IsPGroup 2 U) (hX : Nat.card X = 16) (N : Subgroup U) [N.Normal] :
    normalGenerationNumber N ≤ 6 := by
  obtain ⟨F, hF⟩ := exists_transitive_binary_frame_fin U hU 8 (by decide +kernel) hX
  let : IsPretransitive F.blockPerm.range (Fin 8) := hF
  by_cases hsq : ∀ g : U, (F.blockPerm g)^2 = 1
  · exact F.normalGen_le_six_of_elementary_top hRegular hU hsq N
  · exact F.normalGen_le_six_of_nontrivial_square hU hsq N

end Erdos1162
end M214

section M229
namespace Erdos1162

open BinaryPermutationGeneration

section Chart

variable {K I : Type} [Group K] [MulAction K I]
  (e : I ≃ BitVec 3) (c : K → BitVec 3)

abbrev elementaryEightLabelMap : (I → ZMod 2) ≃ₗ[ZMod 2] (BitVec 3 → ZMod 2) :=
  LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) e.symm

theorem elementaryEightLabelMap_shift (he : ∀ g i, e (g • i) = c g ^^^ e i)
    (g : K) (v : I → ZMod 2) :
    elementaryEightLabelMap e (shift g v) = fun i => elementaryEightLabelMap e v (c g⁻¹ ^^^ i) := by
  funext i
  change v (g⁻¹ • e.symm i) = v (e.symm (c g⁻¹ ^^^ i))
  apply congrArg v
  apply e.injective
  rw [he,Equiv.apply_symm_apply,Equiv.apply_symm_apply]

theorem elementaryEightLabelMap_stable (hc : Function.Surjective c)
    (he : ∀ g i, e (g • i) = c g ^^^ e i)
    {M : Submodule (ZMod 2) (I → ZMod 2)} (hM : Stable K M) :
    ElementaryEightModule.Stable (M.map (elementaryEightLabelMap e).toLinearMap) := by
  intro b v hv
  obtain ⟨u,hu,rfl⟩ := Submodule.mem_map.mp hv
  obtain ⟨g,hg⟩ := hc b
  refine Submodule.mem_map.mpr ⟨shift g⁻¹ u,hM _ _ hu,?_⟩
  change elementaryEightLabelMap e (shift g⁻¹ u) = fun i => elementaryEightLabelMap e u (b ^^^ i)
  rw [elementaryEightLabelMap_shift e c he,inv_inv,hg]

theorem elementaryEightLabelMap_augmentation (hc : Function.Surjective c)
    (he : ∀ g i, e (g • i) = c g ^^^ e i)
    (M : Submodule (ZMod 2) (I → ZMod 2)) :
    (binaryAugmentation K M).map (elementaryEightLabelMap e).toLinearMap =
      ElementaryEightModule.augmentation (M.map (elementaryEightLabelMap e).toLinearMap) := by
  let L := elementaryEightLabelMap e
  let W := M.map L.toLinearMap
  rw [binaryAugmentation,Submodule.map_span,ElementaryEightModule.augmentation]
  congr 1
  ext w
  constructor
  · rintro ⟨_,⟨⟨g,v⟩,rfl⟩,rfl⟩
    let Lv : W := ⟨L v.val,Submodule.mem_map.mpr ⟨v.val,v.property,rfl⟩⟩
    refine ⟨⟨c g⁻¹,Lv⟩,?_⟩
    change (fun i => L v.val (c g⁻¹ ^^^ i) + L v.val i) = L (shift g v.val + v.val)
    rw [map_add,elementaryEightLabelMap_shift e c he]
    rfl
  · rintro ⟨⟨b,v⟩,rfl⟩
    obtain ⟨u,hu,huv⟩ := Submodule.mem_map.mp v.property
    obtain ⟨g,hg⟩ := hc b
    refine ⟨shift g⁻¹ u + u,⟨⟨g⁻¹,⟨u,hu⟩⟩,rfl⟩,?_⟩
    change L (shift g⁻¹ u + u) = fun i => v.val (b ^^^ i) + v.val i
    change L u = v.val at huv
    rw [map_add,elementaryEightLabelMap_shift e c he,inv_inv,hg,huv]
    rfl

end Chart

end Erdos1162
end M229
