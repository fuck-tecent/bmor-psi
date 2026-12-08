import Conjectures.Erdos.P1162.P01
import Conjectures.Erdos.P1162.P02
import Conjectures.Erdos.P1162.P03
import Conjectures.Erdos.P1162.P04
import Conjectures.Erdos.P1162.P05
import Conjectures.Erdos.P1162.P06
import Conjectures.Erdos.P1162.P07
import Conjectures.Erdos.P1162.P08
import Conjectures.Erdos.P1162.P09
import Conjectures.Erdos.P1162.P12
import Conjectures.Erdos.P1162.P14
import Conjectures.Erdos.P1162.P15
import Conjectures.Erdos.P1162.P16
import Conjectures.Erdos.P1162.P17
import Conjectures.Erdos.P1162.P23
import Conjectures.Erdos.P1162.P26
import Conjectures.Erdos.P1162.P29
import Conjectures.Erdos.P1162.P30
import Conjectures.Erdos.P1162.P32
import Conjectures.Erdos.P1162.P33
import Conjectures.Erdos.P1162.P35
import Conjectures.Erdos.P1162.P36
import Conjectures.Erdos.P1162.P37
import Conjectures.Erdos.P1162.P39
import Conjectures.Erdos.P1162.P40
import Conjectures.Erdos.P1162.P41
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Module.ZMod
import Mathlib.FieldTheory.Finiteness
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.Perm.Closure
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.GroupTheory.Perm.ViaEmbedding
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.Schreier
import Mathlib.GroupTheory.SpecificGroups.Alternating
import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple
import Mathlib.GroupTheory.Sylow
import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Tactic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-
Adapted from plasma-ai/erdos-1162 (Apache-2.0 License).
-/

section M258
open Equiv

namespace Erdos1162.BinaryNormalF

theorem card_le_eight_of_isPGroup_degree_four (G : Subgroup (Perm (Fin 4)))
    (hG : IsPGroup 2 G) : Nat.card G ≤ 8 := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨P,hP⟩ := hG.exists_le_sylow
  have hcard : Nat.card P = 8 := by
    rw [P.card_eq_multiplicity, Nat.card_perm, Nat.card_fin]
    decide +kernel
  exact (Subgroup.card_le_of_le hP).trans_eq hcard

theorem degreeFour_card_eq_four_of_commutative (G : Subgroup (Perm (Fin 4)))
    [MulAction.IsPretransitive G (Fin 4)] [IsMulCommutative G] : Nat.card G = 4 := by
  let f (g : G) := g.val (0 : Fin 4)
  have hs : Function.Surjective f := fun x => MulAction.exists_smul_eq G 0 x
  have hi : Function.Injective f := by
    intro g h he
    apply Subtype.ext
    apply Equiv.ext
    intro x
    obtain ⟨u,hu⟩ := hs x
    change g.val x = h.val x
    change u.val (0 : Fin 4) = x at hu
    rw [← hu]
    have hgu : g.val (u.val 0) = u.val (g.val 0) :=
      congrArg (fun a : G => a.val (0 : Fin 4)) (mul_comm' g u)
    have hhu : h.val (u.val 0) = u.val (h.val 0) :=
      congrArg (fun a : G => a.val (0 : Fin 4)) (mul_comm' h u)
    rw [hgu,hhu]
    exact congrArg (fun y : Fin 4 => u.val y) he
  rw [Nat.card_congr (Equiv.ofBijective f ⟨hi,hs⟩),Nat.card_fin]

private theorem degreeFour_twice_normal_card_le (G : Subgroup (Perm (Fin 4)))
    (N : Subgroup G) (hproper : N ≠ ⊤) : 2 * Nat.card N ≤ Nat.card G := by
  rw [← N.index_mul_card]
  exact Nat.mul_le_mul_right _ (N.one_lt_index_of_ne_top hproper)

theorem degreeFour_proper_normalGen_le_one (G : Subgroup (Perm (Fin 4))) (hG : IsPGroup 2 G)
    [MulAction.IsPretransitive G (Fin 4)] (N : Subgroup G) [N.Normal] (hproper : N ≠ ⊤) :
    normalGenerationNumber N ≤ 1 := by
  apply normalGen_le_of_card_le_relativeBurnside_card hG N
  let D := Subgroup.normalClosure (relativeBurnsideDefects N)
  change Nat.card N ≤ 2 * Nat.card D
  have ht := degreeFour_twice_normal_card_le G N hproper
  have hGcard := card_le_eight_of_isPGroup_degree_four G hG
  have hNcard : Nat.card N ≤ 4 := by omega
  have hDpos : 0 < Nat.card D := Nat.card_pos
  by_cases hNsmall : Nat.card N ≤ 2
  · omega
  · have hnoncomm : ¬ IsMulCommutative G := by
      intro hc
      let := hc
      have hc' := degreeFour_card_eq_four_of_commutative G
      omega
    have hz := (commutator_eq_center_card_two_of_binary_card_le_eight hG hGcard hnoncomm).2
    have hnot : ¬ N ≤ Subgroup.center G := by
      intro hN
      have hcard := Subgroup.card_le_of_le hN
      omega
    have hD : 2 ≤ Nat.card D := two_le_relativeBurnside_card_of_not_le_center N hnot
    omega

theorem degreeFour_normalGen_le_two (G : Subgroup (Perm (Fin 4))) (hG : IsPGroup 2 G)
    [MulAction.IsPretransitive G (Fin 4)] (N : Subgroup G) [N.Normal] : normalGenerationNumber N ≤ 2 := by
  by_cases htop : N = ⊤
  · subst N
    apply normalGen_le_of_card_le_relativeBurnside_card hG ⊤
    let D := Subgroup.normalClosure (relativeBurnsideDefects (⊤ : Subgroup G))
    change Nat.card (⊤ : Subgroup G) ≤ 4 * Nat.card D
    rw [Subgroup.card_top]
    by_cases hc : IsMulCommutative G
    · let := hc
      have hcard := degreeFour_card_eq_four_of_commutative G
      have hDpos : 0 < Nat.card D := Nat.card_pos
      omega
    · have hnot : ¬ (⊤ : Subgroup G) ≤ Subgroup.center G := fun ht =>
        hc (Subgroup.center_eq_top_iff.mp (top_unique ht))
      have hD : 2 ≤ Nat.card D := two_le_relativeBurnside_card_of_not_le_center ⊤ hnot
      have hcard := card_le_eight_of_isPGroup_degree_four G hG
      omega
  · exact (degreeFour_proper_normalGen_le_one G hG N htop).trans (by decide)

theorem hasExcess_one_and_eq_top_of_degree_four (G : Subgroup (Perm (Fin 4)))
    (hG : IsPGroup 2 G) [MulAction.IsPretransitive G (Fin 4)]
    (h : ∃ N : Subgroup G, N.Normal ∧ 1 < (normalGenerationNumber N : ℝ)) :
    HasExcess G 4 1 ∧
      ∀ V : Subgroup G, V.Normal → 1 < (normalGenerationNumber V : ℝ) → V = ⊤ := by
  obtain ⟨N,hN,hNhigh⟩ := h
  have hbound := degreeFour_normalGen_le_two G hG N
  have hhigh : 1 < normalGenerationNumber N := by exact_mod_cast hNhigh
  have htwo : normalGenerationNumber N = 2 := by omega
  constructor
  · refine ⟨⟨N,hN,by norm_num [htwo]⟩, fun V hV => ?_⟩
    have hVbound := degreeFour_normalGen_le_two G hG V
    norm_num
    exact_mod_cast hVbound
  · intro V hV hVhigh
    by_contra hproper
    have hVbound := degreeFour_proper_normalGen_le_one G hG V hproper
    exact (not_lt_of_ge (show (normalGenerationNumber V : ℝ) ≤ 1 by exact_mod_cast hVbound)) hVhigh

private theorem degreeFour_dihedral_center_le_pair_ker :
    Subgroup.center dihedralBlock ≤ dihedralBlockQuotient.ker := by
  let a : dihedralBlock := ⟨swap 0 1, Subgroup.mem_centralizer_singleton_iff.mpr (show _ * _ = _ * _ by decide +kernel)⟩
  let b : dihedralBlock :=
    ⟨swap 0 2 * swap 1 3, Subgroup.mem_centralizer_singleton_iff.mpr (show _ * _ = _ * _ by decide +kernel)⟩
  have htest : ∀ g : Perm (Fin 4), a.val * g = g * a.val → b.val * g = g * b.val →
      dihedralPairBits g = 1 := by decide +kernel
  intro g hg
  change dihedralPairBits g.val = 1
  exact htest g.val (congrArg Subtype.val (Subgroup.mem_center_iff.mp hg a))
    (congrArg Subtype.val (Subgroup.mem_center_iff.mp hg b))

theorem degreeFour_quotient_top_logs (G : Subgroup (Perm (Fin 4))) (hG : IsPGroup 2 G)
    (N : Subgroup G) [N.Normal] (hnonab : ¬ ∀ x y : G ⧸ N, x*y = y*x) :
    commutatorLog (⊤ : Subgroup (G ⧸ N)) = 1 ∧ centralizerLog (⊤ : Subgroup (G ⧸ N)) = 1 := by
  let Q := G ⧸ N
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hQ : IsPGroup 2 Q := hG.to_quotient N
  have hnoncomm : ¬ IsMulCommutative Q := fun h => hnonab h.is_comm.comm
  have hGle := card_le_eight_of_isPGroup_degree_four G hG
  have hQle : Nat.card Q ≤ 8 := (Nat.le_of_dvd Nat.card_pos N.card_quotient_dvd_card).trans hGle
  have hQcard : Nat.card Q = 8 := by
    obtain ⟨k,hk⟩ := hQ.exists_card_eq
    have hpow : 2 ^ k ≤ 2 ^ 3 := hk ▸ hQle
    have hk3 := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hpow
    have hklo : 2 ≤ k := by
      by_contra! hsmall
      have hdvd : Nat.card Q ∣ 2 := by
        rw [hk]
        interval_cases k <;> decide +kernel
      let : IsCyclic Q := isCyclic_of_card_dvd_prime hdvd
      exact hnoncomm inferInstance
    have hne : k ≠ 2 := fun he =>
      hnoncomm (IsPGroup.isMulCommutative_of_card_eq_prime_sq (p := 2) (hk.trans (by rw [he])))
    rw [hk, show k = 3 by omega]
    decide +kernel
  have hindex := N.index_mul_card
  change Nat.card Q * Nat.card N = Nat.card G at hindex
  rw [hQcard] at hindex
  have hNpos : 0 < Nat.card N := Nat.card_pos
  have hN : N = ⊥ := Subgroup.eq_bot_of_card_eq N (by omega)
  have hGcard : Nat.card G = 8 := by omega
  have hDcard : Nat.card dihedralBlock = 8 := card_profileOrbitNormalizer (0 : Fin 6)
  have hSylowCard : 8 = 2 ^ (Nat.card (Perm (Fin 4))).factorization 2 := by
    rw [Nat.card_perm, Nat.card_fin]
    decide +kernel
  let P : Sylow 2 (Perm (Fin 4)) := Sylow.ofCard G (hGcard.trans hSylowCard)
  let D : Sylow 2 (Perm (Fin 4)) := Sylow.ofCard dihedralBlock (hDcard.trans hSylowCard)
  let e : Q ≃* dihedralBlock :=
    ((QuotientGroup.quotientMulEquivOfEq hN).trans QuotientGroup.quotientBot).trans (P.equiv D)
  have hc : Nat.card (commutator Q) = 2 := by
    have hker : commutator dihedralBlock ≤ dihedralBlockQuotient.ker := by
      rw [← Subgroup.map_eq_bot_iff, map_commutator_of_surjective dihedralBlockQuotient_surjective]
      exact (commutator_eq_bot_iff _).mpr inferInstance
    have he : Nat.card (commutator Q) = Nat.card (commutator dihedralBlock) := by
      rw [Nat.card_congr (e.subgroupMap (commutator Q)).toEquiv,
        map_commutator_of_surjective e.surjective]
    have hle := (Subgroup.card_le_of_le hker).trans_eq dihedralBlockQuotient_card_ker
    have hbot : commutator Q ≠ ⊥ := fun h => hnoncomm ((commutator_eq_bot_iff Q).mp h)
    have hge := (Subgroup.one_lt_card_iff_ne_bot _).mpr hbot
    omega
  have hz : Nat.card (Subgroup.center Q) = 2 := by
    let : Nontrivial Q := Finite.one_lt_card_iff_nontrivial.mp (by rw [hQcard]; decide +kernel)
    let : Nontrivial (Subgroup.center Q) := hQ.center_nontrivial
    have hge : 1 < Nat.card (Subgroup.center Q) := Finite.one_lt_card
    have hle := (Subgroup.card_le_of_le degreeFour_dihedral_center_le_pair_ker).trans_eq
      dihedralBlockQuotient_card_ker
    have he := Nat.card_congr (Subgroup.centerCongr e).toEquiv
    omega
  rw [commutatorLog_top, centralizerLog_top, hc, hz, Nat.cast_ofNat]
  constructor <;> exact Real.logb_self_eq_one one_lt_two

theorem degreeFour_normalPriority_one_packet (G : Subgroup (Perm (Fin 4))) (hG : IsPGroup 2 G)
    (N : {K : Subgroup G // K.Normal}) (hpriority : priority 4 G N = 1) :
    let : N.val.Normal := N.property
    ∃ F : Subgroup (G ⧸ N.val), F.Normal ∧ F = ⊤ ∧
      commutatorLog F + centralizerLog F ≤ 2 ∧ centralizerLog F ≤ 1 := by
  let : N.val.Normal := N.property
  have hnoncomm := ((priority_eq_one_iff (n := 4) N.val).mp hpriority).1
  have hnonab : ¬ ∀ x y : G ⧸ N.val, x*y = y*x := fun h => hnoncomm ⟨⟨h⟩⟩
  obtain ⟨hc,hz⟩ := degreeFour_quotient_top_logs G hG N.val hnonab
  exact ⟨⊤,inferInstance,rfl,by rw [hc,hz]; norm_num,hz.le⟩

end Erdos1162.BinaryNormalF
end M258

section M290
open Equiv
open scoped commutatorElement

namespace Erdos1162

namespace BinaryTopQuotient

open BinaryPermutationGeneration

def fixedAxis (H : Subgroup (Perm (Fin 8)))
    (K A : Submodule (ZMod 2) (Fin 8 → ZMod 2)) (v : Fin 8 → ZMod 2) : Prop :=
  v ∈ K ∧ ∀ h : H, shift h⁻¹ v + v ∈ A

def topAxis (H : Subgroup (Perm (Fin 8)))
    (K A : Submodule (ZMod 2) (Fin 8 → ZMod 2))
    (J : Subgroup (Perm (Fin 8))) (g : H) : Prop :=
  (∀ v ∈ K, shift g⁻¹ v + v ∈ A) ∧ (∀ h : H, ⁅g.val,h.val⁆ ∈ J)

end BinaryTopQuotient

namespace CyclicBlockCoordinates

open BinaryPermutationGeneration BinaryTopQuotient

variable {X : Type} {U : Subgroup (Perm X)} (F : CyclicBlockCoordinates U 2 (Fin 8))

private abbrev p290_centerPreimage (N : Subgroup U) [N.Normal] : Subgroup U :=
  (Subgroup.center (U ⧸ N)).comap (QuotientGroup.mk' N)

private theorem p290_commutator_mem_denominator (N : Subgroup U) [N.Normal] {a b : U}
    (h : a ∈ p290_centerPreimage N ∨ b ∈ p290_centerPreimage N) : ⁅a,b⁆ ∈ N := by
  let q := QuotientGroup.mk' N
  have hcomm : q a * q b = q b * q a := by
    rcases h with ha | hb
    · exact (Subgroup.mem_center_iff.mp ha (q b)).symm
    · exact Subgroup.mem_center_iff.mp hb (q a)
  rw [← QuotientGroup.ker_mk' N,MonoidHom.mem_ker,map_commutatorElement]
  exact commutatorElement_eq_one_iff_mul_comm.mpr hcomm

private theorem p290_center_mul_card_eq_preimage_card (N : Subgroup U) [N.Normal] :
    Nat.card (Subgroup.center (U ⧸ N)) * Nat.card N = Nat.card (p290_centerPreimage N) := by
  let q := QuotientGroup.mk' N
  let P := p290_centerPreimage N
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

private theorem p290_shift_inv_eq_shift_of_top {H : Subgroup (Perm (Fin 8))} (g : H) (u : U)
    (hu : F.blockPerm u = g.val⁻¹) (v : Fin 8 → ZMod 2) :
    shift g⁻¹ v = shift (F.blockPerm.rangeRestrict u) v := by
  funext i
  change v (g.val i) = v ((F.blockPerm u)⁻¹ i)
  rw [hu,inv_inv]

private theorem p290_mem_axis_of_commutator_mem (N : Subgroup U) (u : U) (k : F.blockKernel)
    (h : ⁅u,k.val⁆ ∈ N) :
    shift (F.blockPerm.rangeRestrict u) (F.displacement k) + F.displacement k ∈
      F.normalSpace (N ⊓ F.blockKernel) inf_le_right := by
  let d : F.blockKernel := MulAut.conjNormal u k * k⁻¹
  have hd : d.val ∈ N ⊓ F.blockKernel := ⟨h,d.property⟩
  rw [← F.bits_commutator_eq_top_difference]
  exact ⟨⟨d.val,hd⟩,rfl⟩

theorem center_card_le_top_axes {H : Subgroup (Perm (Fin 8))} (htop : F.blockPerm.range = H)
    (N : Subgroup U) [N.Normal] :
    let K := F.normalSpace F.blockKernel le_rfl
    let A := F.normalSpace (N ⊓ F.blockKernel) inf_le_right
    let J := N.map F.blockPerm
    Nat.card (Subgroup.center (U ⧸ N)) * Nat.card N ≤
      Nat.card {v // fixedAxis H K A v} * Nat.card {g // topAxis H K A J g} := by
  intro K A J
  let P := p290_centerPreimage N
  have hcard := F.blockKernel.relIndex_mul_card (K := P)
  rw [Subgroup.relIndex_ker,mul_comm,← p290_center_mul_card_eq_preimage_card N] at hcard
  have hfixed : Nat.card (F.blockKernel ⊓ P : Subgroup U) ≤ Nat.card {v // fixedAxis H K A v} := by
    let f (x : (F.blockKernel ⊓ P : Subgroup U)) : {v // fixedAxis H K A v} := by
      let k : F.blockKernel := ⟨x.val,x.property.1⟩
      refine ⟨F.displacement k,⟨⟨k,rfl⟩,?_⟩⟩
      intro g
      have hg : g.val⁻¹ ∈ F.blockPerm.range := htop.symm ▸ H.inv_mem g.property
      obtain ⟨u,hu⟩ := hg
      rw [F.p290_shift_inv_eq_shift_of_top g u hu]
      exact F.p290_mem_axis_of_commutator_mem N u k
        (p290_commutator_mem_denominator N (Or.inr x.property.2))
    refine Nat.card_le_card_of_injective f ?_
    intro a b he
    apply Subtype.ext
    have hv : F.displacement (⟨a.val,a.property.1⟩ : F.blockKernel) =
        F.displacement (⟨b.val,b.property.1⟩ : F.blockKernel) :=
      congrArg Subtype.val he
    exact congrArg (fun k : F.blockKernel => k.val) (F.displacementVector_injective (congrArg Multiplicative.ofAdd hv))
  let topImage (x : P.map F.blockPerm) : H :=
    ⟨x.val,htop ▸ Subgroup.map_le_range F.blockPerm P x.property⟩
  have htopAxis (x : P.map F.blockPerm) : topAxis H K A J (topImage x) := by
    obtain ⟨u,hu,he⟩ := x.property
    constructor
    · intro v hv
      obtain ⟨k,rfl⟩ := hv
      have hh : F.blockPerm u⁻¹ = (topImage x).val⁻¹ := by rw [map_inv,he]
      rw [F.p290_shift_inv_eq_shift_of_top _ _ hh]
      exact F.p290_mem_axis_of_commutator_mem N u⁻¹ k
        (p290_commutator_mem_denominator N (Or.inl (P.inv_mem hu)))
    · intro g
      have hg : g.val ∈ F.blockPerm.range := htop.symm ▸ g.property
      obtain ⟨v,hv⟩ := hg
      change ⁅x.val,g.val⁆ ∈ N.map F.blockPerm
      rw [← he,← hv,← map_commutatorElement]
      exact Subgroup.mem_map_of_mem _ (p290_commutator_mem_denominator N (Or.inl hu))
  have ht : Nat.card (P.map F.blockPerm) ≤ Nat.card {g // topAxis H K A J g} :=
    Nat.card_le_card_of_injective (fun x => ⟨topImage x,htopAxis x⟩)
      (fun _ _ he => Subtype.ext (congrArg (fun y => y.val.val) he))
  rw [← hcard]
  exact Nat.mul_le_mul hfixed ht

end CyclicBlockCoordinates

end Erdos1162
end M290

section M300
open Equiv MulAction

namespace Erdos1162

theorem CyclicBlockCoordinates.index_two_of_full_image_of_five_le_normalGen
    {X : Type} [Finite X] {U : Subgroup (Perm X)} [IsPretransitive U X]
    (F : CyclicBlockCoordinates U 2 (Fin 8)) (hU : IsPGroup 2 U)
    (N : Subgroup U) [N.Normal] (hproper : N ≠ ⊤) (hN : 5 ≤ normalGenerationNumber N)
    (hfull : N.map F.blockPerm.rangeRestrict = ⊤) : N.index = 2 := by
  have hdeg : Nat.card X = 16 := by
    rw [← Nat.card_congr F.coordinateEquiv, Nat.card_prod, Nat.card_zmod, Nat.card_fin]
  have : Group.IsNilpotent U := hU.isNilpotent
  have hrank : Group.rank U ≤ 5 + 1 := by
    have hbound := normalGenerationNumber_le_card_div_four_add_two hU
      (inferInstance : IsPretransitive U X) (⊤ : Subgroup U)
    rw [hdeg, normalGenerationNumber_top_eq_rank] at hbound
    omega
  exact F.index_two_of_full_top_image hU N hfull hproper hN hrank

end Erdos1162
end M300

section M302
open Equiv

namespace Erdos1162.CyclicBlockCoordinates

variable {X I : Type} [Finite X] {U : Subgroup (Perm X)} (F : CyclicBlockCoordinates U 2 I)

theorem card_normalSpace_eq_pow_normalGen_mul_augmentation
    (hU : IsPGroup 2 U) (B : Subgroup U) [B.Normal] (hB : B ≤ F.blockKernel) :
    Nat.card (F.normalSpace B hB) = 2^normalGenerationNumber B * Nat.card (binaryAugmentation F.blockPerm.range (F.normalSpace B hB)) := by
  let D := relativeBurnsideDenominator B
  let hDB : D ≤ B := relativeBurnsideDenominator_le B
  have h := D.relIndex_mul_card B
  rw [inf_of_le_left hDB,relativeBurnside_relIndex_eq_pow_normalGen hU B] at h
  rw [← F.normalSpace_relativeDenominator_eq_augmentation B hB,F.card_normalSpace_eq,F.card_normalSpace_eq]
  exact h.symm

theorem map_augmentation_eq_of_cardinality {J : Type} [Finite J]
    (hU : IsPGroup 2 U) (B : Subgroup U) [B.Normal] (hB : B ≤ F.blockKernel)
    (L : (I → ZMod 2) ≃ₗ[ZMod 2] (J → ZMod 2))
    (R : Submodule (ZMod 2) (J → ZMod 2))
    (hle : (binaryAugmentation F.blockPerm.range (F.normalSpace B hB)).map L.toLinearMap ≤ R)
    (hcard : Nat.card ((F.normalSpace B hB).map L.toLinearMap) = 2^normalGenerationNumber B * Nat.card R) :
    (binaryAugmentation F.blockPerm.range (F.normalSpace B hB)).map L.toLinearMap = R := by
  let W := F.normalSpace B hB
  let A := binaryAugmentation F.blockPerm.range W
  have hW := Nat.card_congr (L.submoduleMap W).toEquiv
  have hA := Nat.card_congr (L.submoduleMap A).toEquiv
  have h := F.card_normalSpace_eq_pow_normalGen_mul_augmentation hU B hB
  change Nat.card W = 2^normalGenerationNumber B * Nat.card A at h
  rw [hW,hA,hcard] at h
  have hc := (Nat.mul_left_cancel (by positivity : 0 < (2:ℕ)^normalGenerationNumber B) h).symm
  apply Submodule.eq_of_le_of_finrank_eq hle
  let : Fintype (A.map L.toLinearMap) := Fintype.ofFinite _
  let : Fintype R := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card (α := ↥(A.map L.toLinearMap)),Nat.card_eq_fintype_card (α := ↥R),
    Module.card_eq_pow_finrank (K := ZMod 2) (V := ↥(A.map L.toLinearMap)),
    Module.card_eq_pow_finrank (K := ZMod 2) (V := ↥R),ZMod.card] at hc
  exact Nat.pow_right_injective (by decide : 2 ≤ (2 : ℕ)) hc

end Erdos1162.CyclicBlockCoordinates
end M302

section M303
open Equiv MulAction
open scoped commutatorElement

namespace Erdos1162

private theorem pow_rank_le_abelianization_card {G : Type} [Group G] [Finite G]
    (hG : IsPGroup 2 G) : 2 ^ Group.rank G ≤ Nat.card (Group.Abelianization G) := by
  let D := relativeBurnsideDenominator (⊤ : Subgroup G)
  have hle : commutator G ≤ D := by
    rw [commutator_def]
    exact commutator_le_relativeBurnsideDenominator ⊤ ⊤
  let : Group.IsNilpotent G := hG.isNilpotent
  have hD : D.index = 2 ^ Group.rank G := by
    rw [← Subgroup.relIndex_top_right,relativeBurnside_relIndex_eq_pow_normalGen hG,
      normalGenerationNumber_top_eq_rank]
  have hdvd := Subgroup.index_dvd_of_le hle
  change D.index ∣ Nat.card (Group.Abelianization G) at hdvd
  rw [hD] at hdvd
  exact Nat.le_of_dvd (Nat.card_pos (α := G ⧸ commutator G)) hdvd

namespace CyclicBlockCoordinates

theorem relativeBurnsideDenominator_ker_le_commutator
    {X I : Type} {U : Subgroup (Perm X)} (F : CyclicBlockCoordinates U 2 I) :
    relativeBurnsideDenominator F.blockKernel ≤ commutator U := by
  apply Subgroup.normalClosure_le_normal
  rintro g (⟨⟨u,k⟩,rfl⟩ | ⟨k,rfl⟩)
  · exact Subgroup.commutator_mem_commutator
      (Subgroup.mem_top u) (Subgroup.mem_top (k : U))
  · have h : (k : U)^2 = 1 := congrArg Subtype.val (F.bits_square_eq_one k)
    change (k : U)^2 ∈ commutator U
    rw [h]
    exact (commutator U).one_mem

variable {X : Type} [Finite X] {U : Subgroup (Perm X)} (F : CyclicBlockCoordinates U 2 (Fin 8))

theorem extraspecial_rank_six_card_profile
    (hU : IsPGroup 2 U) (htop : F.blockPerm.range = ExtraspecialBlock.finBlock)
    (hrank : 6 ≤ Group.rank U) :
    normalGenerationNumber F.blockKernel = 2 ∧
      Nat.card U = 128 * Nat.card
        (binaryAugmentation ExtraspecialBlock.finBlock (F.normalSpace F.blockKernel le_rfl)) ∧
      Nat.card (commutator U) = 2 * Nat.card
        (binaryAugmentation ExtraspecialBlock.finBlock (F.normalSpace F.blockKernel le_rfl)) := by
  let K := F.blockKernel
  let D := relativeBurnsideDenominator K
  let R := binaryAugmentation ExtraspecialBlock.finBlock (F.normalSpace K le_rfl)
  let e : F.blockPerm.range ≃* ExtraspecialBlock.finBlock := MulEquiv.subgroupCongr htop
  let : IsPretransitive F.blockPerm.range (Fin 8) := by
    rw [htop]
    exact ⟨ExtraspecialBlock.finBlock_transitive⟩
  have hkerUpper : normalGenerationNumber K ≤ 2 := by
    simpa only [Nat.card_fin] using F.normalGenerationNumber_le_card_div_four (N := K) hU
      inferInstance (F.exists_nontrivial_square_of_extraspecial_top e) le_rfl
  let f := F.blockPerm.rangeRestrict
  have hf := F.blockPerm.rangeRestrict_surjective
  have hfker : f.ker = K := MonoidHom.ker_rangeRestrict F.blockPerm
  have hsq (k : f.ker) : k^2 = 1 := by
    have hk : k.val ∈ K := hfker ▸ k.property
    let x : K := ⟨k.val,hk⟩
    apply Subtype.ext
    exact congrArg (fun y : K => y.val) (F.bits_square_eq_one x)
  have htopAb : Nat.card (Group.Abelianization F.blockPerm.range) = 16 :=
    (Nat.card_congr e.abelianizationCongr.toEquiv).trans ExtraspecialBlock.card_abelianization_finBlock
  have hUpper := card_abelianization_le_of_binary_elementary_kernel f hf hsq
  rw [hfker,htopAb] at hUpper
  have hLower : 64 ≤ Nat.card (Group.Abelianization U) :=
    (Nat.pow_le_pow_right (by decide : 0 < 2) hrank).trans (pow_rank_le_abelianization_card hU)
  have hkerRank : normalGenerationNumber K = 2 := by
    by_contra! h
    have hpow : 2 ^ normalGenerationNumber K ≤ 2^1 :=
      Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
    omega
  have hAb : Nat.card (Group.Abelianization U) = 64 := by
    rw [hkerRank] at hUpper
    omega
  have hDK : D ≤ K := relativeBurnsideDenominator_le K
  have hcardR : Nat.card R = Nat.card D := by
    have he : F.normalSpace D hDK = R := by
      change F.normalSpace D hDK =
        binaryAugmentation ExtraspecialBlock.finBlock (F.normalSpace K le_rfl)
      rw [← htop]
      exact F.normalSpace_relativeDenominator_eq_augmentation K le_rfl
    rw [← he,F.card_normalSpace_eq]
  have hcardK : Nat.card K = 4 * Nat.card R := by
    have hc := D.relIndex_mul_card (K := K)
    rw [inf_eq_left.mpr hDK] at hc
    change (relativeBurnsideDenominator K).relIndex K * Nat.card D = Nat.card K at hc
    rw [relativeBurnside_relIndex_eq_pow_normalGen hU,hkerRank,← hcardR] at hc
    exact hc.symm
  have htopCard := (Nat.card_congr e.toEquiv).trans ExtraspecialBlock.card_finBlock
  have hsource : Nat.card U = 128 * Nat.card R := by
    have hc := Subgroup.card_ker_mul_card_of_surjective hf
    rw [hfker,htopCard,hcardK] at hc
    omega
  have hderived : Nat.card (commutator U) = 2 * Nat.card R := by
    have hc := (commutator U).index_mul_card
    change Nat.card (Group.Abelianization U) * Nat.card (commutator U) = Nat.card U at hc
    rw [hAb,hsource] at hc
    omega
  exact ⟨hkerRank,hsource,hderived⟩

end CyclicBlockCoordinates

end Erdos1162
end M303

section M312
open Equiv MulAction

namespace Erdos1162.CyclicBlockCoordinates

variable {X I : Type} {U : Subgroup (Perm X)} (F : CyclicBlockCoordinates U 2 I)

private theorem bits_fixed_of_commute (u : U) (k : F.blockKernel)
    (h : u*k.val = k.val*u) (i : I) : F.displacement k (F.blockPerm u i) = F.displacement k i := by
  have hconj : MulAut.conjNormal u k = k := by
    apply Subtype.ext
    change u*k.val*u⁻¹ = k.val
    rw [h,mul_inv_cancel_right]
  have he : F.displacement (MulAut.conjNormal u k : U) (F.blockPerm u i) =
      F.displacement k ((F.blockPerm u)⁻¹ (F.blockPerm u i)) := by
    rw [MulAut.conjNormal_apply]
    exact F.displacement_conj u k.property _
  rw [hconj] at he
  simpa only [Equiv.Perm.inv_def,Equiv.symm_apply_apply] using he

theorem central_kernel_bits_constant [IsPretransitive F.blockPerm.range I]
    (k : F.blockKernel) (hk : k.val ∈ Subgroup.center U) (i j : I) : F.displacement k i = F.displacement k j := by
  obtain ⟨g,hg⟩ := MulAction.exists_smul_eq F.blockPerm.range i j
  obtain ⟨u,rfl⟩ := F.blockPerm.rangeRestrict_surjective g
  change F.blockPerm u i = j at hg
  rw [← hg]
  exact (F.bits_fixed_of_commute u k (Subgroup.mem_center_iff.mp hk u) i).symm

theorem center_inter_pair_kernel_card_le_two (F : CyclicBlockCoordinates U 2 (Fin 16))
    [IsPretransitive F.blockPerm.range (Fin 16)] :
    Nat.card (Subgroup.center U ⊓ F.blockKernel : Subgroup U) ≤ 2 := by
  let f (u : (Subgroup.center U ⊓ F.blockKernel : Subgroup U)) : ZMod 2 :=
    F.displacement (⟨u.val,u.property.2⟩ : F.blockKernel) 0
  have hf : Function.Injective f := by
    intro u v h
    have hbits : F.displacement (⟨u.val,u.property.2⟩ : F.blockKernel) =
        F.displacement (⟨v.val,v.property.2⟩ : F.blockKernel) := by
      funext i
      exact (F.central_kernel_bits_constant ⟨u.val,u.property.2⟩ u.property.1 i 0).trans
        (h.trans (F.central_kernel_bits_constant ⟨v.val,v.property.2⟩ v.property.1 i 0).symm)
    exact Subtype.ext (congrArg (fun k : F.blockKernel => k.val)
      (F.displacementVector_injective (congrArg Multiplicative.ofAdd hbits)))
  exact (Nat.card_le_card_of_injective f hf).trans_eq (Nat.card_zmod 2)

theorem original_center_le_kernel_of_large_kernel (F : CyclicBlockCoordinates U 2 (Fin 16))
    [IsPretransitive F.blockPerm.range (Fin 16)] (hU : IsPGroup 2 U) (hlarge : 512 ≤ Nat.card F.blockKernel) :
    Subgroup.center U ≤ F.blockKernel := by
  intro z hz
  by_contra hn
  let t := F.blockPerm.rangeRestrict z
  have htne : t ≠ 1 := fun h => hn (congrArg Subtype.val h)
  have htZ : t ∈ Subgroup.center F.blockPerm.range := by
    apply Subgroup.mem_center_iff.mpr
    intro g
    obtain ⟨u,rfl⟩ := F.blockPerm.rangeRestrict_surjective g
    change F.blockPerm.rangeRestrict u * F.blockPerm.rangeRestrict z =
      F.blockPerm.rangeRestrict z * F.blockPerm.rangeRestrict u
    rw [← map_mul,← map_mul,Subgroup.mem_center_iff.mp hz u]
  let C := Subgroup.zpowers t
  have hC : C ≠ ⊥ := fun h => htne (Subgroup.zpowers_eq_bot.mp h)
  let : Nontrivial C := (Subgroup.nontrivial_iff_ne_bot C).mpr hC
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hTop : IsPGroup 2 F.blockPerm.range := hU.of_surjective
    F.blockPerm.rangeRestrict F.blockPerm.rangeRestrict_surjective
  have hdvd : 2 ∣ Nat.card C :=
    (hTop.to_subgroup C).card_eq_or_dvd.resolve_left (ne_of_gt Finite.one_lt_card)
  obtain ⟨c,hc⟩ := exists_prime_orderOf_dvd_card' 2 hdvd
  have hcZ : c.val ∈ Subgroup.center F.blockPerm.range :=
    Subgroup.zpowers_le.mpr htZ c.property
  have hcOrder : orderOf (c.val : Perm (Fin 16)) = 2 :=
    (Subgroup.orderOf_coe c.val).trans ((Subgroup.orderOf_coe c).trans hc)
  obtain ⟨n,hnc⟩ := Subgroup.mem_zpowers_iff.mp c.property
  let u := z ^ n
  have hu : F.blockPerm u = (c.val : Perm (Fin 16)) := by
    change F.blockPerm (z ^ n) = _
    rw [map_zpow]
    exact congrArg Subtype.val hnc
  have huZ : u ∈ Subgroup.center U := (Subgroup.center U).zpow_mem hz n
  have hcne : c.val ≠ 1 := by
    intro h
    rw [h,Subgroup.coe_one,orderOf_one] at hcOrder
    exact (by decide : (1 : ℕ) ≠ 2) hcOrder
  have hfree (i : Fin 16) : (c.val : Perm (Fin 16)) i ≠ i :=
    apply_ne_of_mem_center inferInstance hcZ hcne i
  let L := F.normalSpace F.blockKernel le_rfl
  have hfixed (v : Fin 16 → ZMod 2) (hv : v ∈ L) (i : Fin 16) :
      v ((c.val : Perm (Fin 16)) i) = v i := by
    obtain ⟨k,rfl⟩ := hv
    rw [← hu]
    exact F.bits_fixed_of_commute u k (Subgroup.mem_center_iff.mp huZ k.val).symm i
  have hdim := finrank_le_div_of_prime_cycle_fixed Nat.prime_two
    (c.val : Perm (Fin 16)) hcOrder hfree L hfixed
  have hdim8 : Module.finrank (ZMod 2) L ≤ 8 := by simpa only [Nat.card_fin] using hdim
  have hcard : Nat.card L ≤ 256 := by
    rw [Module.natCard_eq_pow_finrank (K := ZMod 2),Nat.card_zmod]
    exact Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hdim8
  rw [show Nat.card L = Nat.card F.blockKernel from F.card_normalSpace_eq _ _] at hcard
  omega

end Erdos1162.CyclicBlockCoordinates
end M312

section M320
namespace Erdos1162.CyclicBlockCoordinates

open Equiv BinaryPermutationGeneration

variable {X I : Type} [Finite X] [Finite I] {U : Subgroup (Perm X)}
  (F : CyclicBlockCoordinates U 2 I)

theorem normalGen_add_finrank_augmentation (hU : IsPGroup 2 U)
    (B : Subgroup U) [B.Normal] (hB : B ≤ F.blockKernel) :
    normalGenerationNumber B + Module.finrank (ZMod 2) (binaryAugmentation F.blockPerm.range (F.normalSpace B hB)) =
      Module.finrank (ZMod 2) (F.normalSpace B hB) := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let D := relativeBurnsideDenominator B
  let hD : D ≤ F.blockKernel := (relativeBurnsideDenominator_le B).trans hB
  have hn := D.relIndex_mul_card B
  rw [inf_of_le_left (relativeBurnsideDenominator_le B),
    relativeBurnside_relIndex_eq_pow_normalGen hU B, ← F.card_normalSpace_eq B hB,
    ← F.card_normalSpace_eq D hD, F.normalSpace_relativeDenominator_eq_augmentation B hB] at hn
  have hc : Nat.card (ZMod 2) = 2 := by rw [Nat.card_eq_fintype_card, ZMod.card]
  rw [Module.natCard_eq_pow_finrank (K := ZMod 2)
        (V := binaryAugmentation F.blockPerm.range (F.normalSpace B hB)),
    Module.natCard_eq_pow_finrank (K := ZMod 2) (V := F.normalSpace B hB), hc, ← pow_add] at hn
  exact (Nat.pow_right_injective (by decide : 1 < (2 : ℕ))) hn

theorem normalGen_le_of_displacement_rows (hU : IsPGroup 2 U)
    (B : Subgroup U) [B.Normal] (hB : B ≤ F.blockKernel)
    {V : Type} [AddCommGroup V] [Module (ZMod 2) V]
    (C : (I → ZMod 2) →ₗ[ZMod 2] V) (hC : Function.Injective C)
    {r d m : ℕ} (D : (Fin r → ZMod 2) →ₗ[ZMod 2] V) (hD : Function.Injective D)
    (hW : Module.finrank (ZMod 2) ((F.normalSpace B hB).map C) ≤ d)
    (hrows : ∀ j : Fin r, ∃ (g : F.blockPerm.range) (v : F.normalSpace B hB),
      C (shift g v.val - v.val) = D (Pi.single j 1))
    (hnum : d ≤ r + m) : normalGenerationNumber B ≤ m := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let W := F.normalSpace B hB
  let A := binaryAugmentation F.blockPerm.range W
  have hrel : D.range ≤ A.map C := by
    rintro _ ⟨x,rfl⟩
    rw [pi_eq_sum_univ' x, map_sum]
    apply Submodule.sum_mem
    intro j _
    rw [map_smul]
    apply Submodule.smul_mem
    obtain ⟨g,v,h⟩ := hrows j
    refine Submodule.mem_map.mpr ⟨shift g v.val - v.val, ?_, h⟩
    have he : shift g v.val - v.val = shift g v.val + v.val := by
      funext i
      exact CharTwo.sub_eq_add _ _
    rw [he]
    exact Submodule.subset_span ⟨(g,v),rfl⟩
  have hdim := Submodule.finrank_mono hrel
  have hA : Module.finrank (ZMod 2) (A.map C) = Module.finrank (ZMod 2) A :=
    (Submodule.equivMapOfInjective C hC A).finrank_eq.symm
  have hR : Module.finrank (ZMod 2) D.range = r := by
    rw [← (LinearEquiv.ofInjective D hD).finrank_eq, Module.finrank_pi, Fintype.card_fin]
  have hW' : Module.finrank (ZMod 2) W ≤ d :=
    (Submodule.equivMapOfInjective C hC W).finrank_eq.le.trans hW
  have ha := F.normalGen_add_finrank_augmentation hU B hB
  change normalGenerationNumber B + Module.finrank (ZMod 2) A = Module.finrank (ZMod 2) W at ha
  rw [hR,hA] at hdim
  omega

end Erdos1162.CyclicBlockCoordinates
end M320

section M342
open Equiv

namespace Erdos1162.CyclicBlockCoordinates

variable {X I : Type} {U : Subgroup (Perm X)} (F : CyclicBlockCoordinates U 2 I)

def binaryFibreShift (a : I → ZMod 2) : Perm (I × ZMod 2) :=
  Equiv.prodShear (Equiv.refl I) fun i => Equiv.addRight (a i)

@[simp] theorem binaryFibreShift_apply (a : I → ZMod 2) (q : I × ZMod 2) :
    binaryFibreShift a q = (q.1, q.2 + a q.1) :=
  rfl

@[simp] theorem binaryFibreShift_symm (a : I → ZMod 2) :
    (binaryFibreShift a).symm = binaryFibreShift a := by
  ext q : 1
  apply (binaryFibreShift a).injective
  rw [Equiv.apply_symm_apply, binaryFibreShift_apply, binaryFibreShift_apply]
  change q = (q.1, q.2 + a q.1 + a q.1)
  rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]

theorem binaryFibreShift_mul (a b : I → ZMod 2) :
    binaryFibreShift a * binaryFibreShift b = binaryFibreShift (a + b) := by
  ext q : 1
  change (q.1, q.2 + b q.1 + a q.1) = (q.1, q.2 + (a q.1 + b q.1))
  rw [add_right_comm, add_assoc]

theorem add_cancel_binary (x a : ZMod 2) : x+a+a=x := by
  revert x a
  decide +kernel

theorem reorient_action (a : I → ZMod 2) (u : U) (q : I × ZMod 2) :
    ((binaryFibreShift a).trans F.coordinateEquiv).symm ((u : Perm X) (((binaryFibreShift a).trans F.coordinateEquiv) q)) =
      (F.blockPerm u q.1,q.2+(F.displacement u q.1+a q.1+a (F.blockPerm u q.1))) := by
  change (binaryFibreShift a).symm (F.coordinateEquiv.symm ((u : Perm X) (F.coordinateEquiv (q.1,q.2+a q.1)))) = _
  rw [binaryFibreShift_symm,F.apply_coordinateEquiv,F.coordinateEquiv.symm_apply_apply]
  apply Prod.ext
  · rfl
  · change q.2 + a q.1 + F.displacement u q.1 + a (F.blockPerm u q.1) = _
    abel_nf

def reorient (a : I → ZMod 2) : CyclicBlockCoordinates U 2 I :=
  F.moveBasePoints a

@[simp] theorem top_reorient (a : I → ZMod 2) : (F.reorient a).blockPerm = F.blockPerm :=
  F.moveBasePoints_blockPerm a

theorem offset_reorient (a : I → ZMod 2) (u : U) (i : I) :
    (F.reorient a).displacement u i = F.displacement u i + a i + a (F.blockPerm u i) := by
  exact (F.moveBasePoints_displacement a u i).trans (CharTwo.sub_eq_add _ _)

theorem normalSpace_reorient (a : I → ZMod 2) (B : Subgroup U) (hB : B ≤ F.blockKernel) :
    (F.reorient a).normalSpace B ((F.moveBasePoints_blockKernel a).symm ▸ hB) =
      F.normalSpace B hB := by
  ext v
  change (∃ k : B, (F.reorient a).displacement k.val = v) ↔
    (∃ k : B, F.displacement k.val = v)
  exact exists_congr fun k => by
    rw [show (F.reorient a).displacement k.val = F.displacement k.val from
      F.moveBasePoints_displacement_of_mem_blockKernel a (hB k.property)]

theorem offset_one : F.displacement 1 = 0 :=
  F.displacement_one

def zeroLiftTop : Subgroup F.blockPerm.range where
  carrier := {t | ∃ u : U, F.blockPerm.rangeRestrict u = t ∧ F.displacement u = 0}
  one_mem' := ⟨1,map_one _,F.offset_one⟩
  mul_mem' := by
    rintro s t ⟨u,hu,hu0⟩ ⟨v,hv,hv0⟩
    refine ⟨u*v,by rw [map_mul,hu,hv],?_⟩
    funext i
    rw [F.displacement_mul,hu0,hv0]
    rfl
  inv_mem' := by
    rintro t ⟨u,hu,hu0⟩
    refine ⟨u⁻¹,by rw [map_inv,hu],?_⟩
    funext i
    have h := F.displacement_mul u u⁻¹ i
    rw [mul_inv_cancel,F.offset_one,hu0] at h
    simpa only [Pi.zero_apply,zero_add,add_zero] using h.symm

theorem lift_mem_zeroLiftTop (u : U) (hu : F.displacement u ∈ F.normalSpace F.blockKernel le_rfl) :
    F.blockPerm.rangeRestrict u ∈ F.zeroLiftTop := by
  change ∃ k : F.blockKernel, F.displacement k = F.displacement u at hu
  obtain ⟨k,hk⟩ := hu
  have ht : F.blockPerm.rangeRestrict k = 1 := by
    apply Subtype.ext
    exact k.property
  refine ⟨u*k,by rw [map_mul,ht,mul_one],?_⟩
  funext i
  rw [F.displacement_mul]
  have ht' : F.blockPerm k = 1 := k.property
  have he : F.displacement k = F.displacement u := hk
  rw [he,ht']
  change F.displacement u i + F.displacement u i = 0
  simpa only [zero_add] using add_cancel_binary 0 (F.displacement u i)

theorem zeroLiftTop_eq_top_of_lifts {J : Type*} (u : J → U)
    (hgen : Subgroup.closure (Set.range fun i => F.blockPerm.rangeRestrict (u i)) = ⊤)
    (hoff : ∀ i, F.displacement (u i) ∈ F.normalSpace F.blockKernel le_rfl) : F.zeroLiftTop = ⊤ := by
  apply top_unique
  rw [← hgen,Subgroup.closure_le]
  rintro _ ⟨i,rfl⟩
  exact F.lift_mem_zeroLiftTop (u i) (hoff i)

end Erdos1162.CyclicBlockCoordinates
end M342

section M354
open Equiv MulAction
open scoped commutatorElement

namespace Erdos1162.CyclicBlockCoordinates

open BinaryPermutationGeneration

variable {X I : Type} [Finite X] [Finite I] {U : Subgroup (Perm X)}
  (F : CyclicBlockCoordinates U 2 I)

omit [Finite X] [Finite I] in
private theorem shifts_comp (g h : F.blockPerm.range) (v : I → ZMod 2) :
    shift g (shift h v) = shift (g*h) v := by
  funext i
  simp only [shift_apply,mul_inv_rev,mul_smul]

omit [Finite X] in

theorem kernel_le_and_index_two_of_three_orbit_witnesses
    (N : Subgroup U) [N.Normal] (hIndex : (N.map F.blockPerm.rangeRestrict).index = 2)
    (hComm : ⁅F.blockKernel,N⁆ ≤ relativeBurnsideDenominator (N ⊓ F.blockKernel))
    (hWitness : ∀ v : I → ZMod 2, v ∉ F.normalSpace (N ⊓ F.blockKernel) inf_le_right →
      ∃ g : Fin 3 → F.blockPerm.range, ∀ i j, i ≠ j →
        shift (g i) v + shift (g j) v ∉ binaryAugmentation F.blockPerm.range
          (F.normalSpace (N ⊓ F.blockKernel) inf_le_right)) : F.blockKernel ≤ N ∧ N.index = 2 := by
  let K := F.blockKernel
  let B := N ⊓ K
  let hBK : B ≤ K := inf_le_right
  let D := relativeBurnsideDenominator B
  let : D.Normal := inferInstanceAs (Subgroup.normalClosure (relativeBurnsideDefects B)).Normal
  let hDK : D ≤ K := (relativeBurnsideDenominator_le B).trans hBK
  let P := N.map F.blockPerm.rangeRestrict
  let : P.Normal := Subgroup.Normal.map inferInstance _ F.blockPerm.rangeRestrict_surjective
  let R := F.normalSpace D hDK
  have hR : R = binaryAugmentation F.blockPerm.range (F.normalSpace B hBK) :=
    F.normalSpace_relativeDenominator_eq_augmentation B hBK
  have hn : ⁅N,K⁆ ≤ D := by rw [Subgroup.commutator_comm]; exact hComm
  have hKernel : K ≤ N := by
    intro k hk
    let v := F.displacement (⟨k,hk⟩ : K)
    by_contra! hN
    have hv : v ∉ F.normalSpace B hBK := by
      intro hv
      change ∃ b : B, F.displacement (⟨b.val,hBK b.property⟩ : F.blockKernel) = v at hv
      obtain ⟨b,hb⟩ := hv
      have hbk : (⟨b.val,hBK b.property⟩ : K) = ⟨k,hk⟩ :=
        F.displacementVector_injective (congrArg Multiplicative.ofAdd hb)
      have hbk' : b.val = k := congrArg (fun w : K => w.val) hbk
      exact hN (hbk' ▸ b.property.1)
    have hFixed (t : F.blockPerm.range) (ht : t ∈ P) : shift t v + v ∈ R := by
      obtain ⟨u,hu,rfl⟩ := ht
      have hd : ⁅u,k⁆ ∈ D := hn (Subgroup.commutator_mem_commutator hu hk)
      let d : D := ⟨⁅u,k⁆,hd⟩
      let a : K := ⟨k,hk⟩
      have he : (⟨d.val,hDK d.property⟩ : K) = MulAut.conjNormal u a * a⁻¹ := Subtype.ext rfl
      have hm : F.displacement (⟨d.val,hDK d.property⟩ : K) ∈ R := ⟨d,rfl⟩
      rw [he,F.bits_commutator_eq_top_difference] at hm
      exact hm
    obtain ⟨g,hg⟩ := hWitness v hv
    let q : Fin 3 → F.blockPerm.range ⧸ P := fun j => QuotientGroup.mk' P (g j)
    have hi : Function.Injective q := by
      intro i j hij
      by_contra! hij'
      have hmem : (g i)⁻¹ * g j ∈ P := QuotientGroup.eq.mp hij
      have hm := F.normalSpace_stable D hDK (g i) _ (hFixed _ hmem)
      change shift (g i) (shift ((g i)⁻¹ * g j) v + v) ∈ R at hm
      rw [map_add,F.shifts_comp,mul_inv_cancel_left,add_comm,hR] at hm
      exact hg i j hij' hm
    have hn := Nat.card_le_card_of_injective q hi
    change Nat.card (Fin 3) ≤ P.index at hn
    rw [Nat.card_fin,show P.index = 2 from hIndex] at hn
    omega
  have hI : N.index = 2 := by
    rw [← N.index_map_eq F.blockPerm.rangeRestrict_surjective]
    · exact hIndex
    · simpa only [MonoidHom.ker_rangeRestrict] using hKernel
  exact ⟨hKernel,hI⟩

end Erdos1162.CyclicBlockCoordinates
end M354

section M355
open Equiv

namespace Erdos1162.CyclicBlockCoordinates

variable {X I J : Type} {U : Subgroup (Perm X)} (F : CyclicBlockCoordinates U 2 I)

@[simp] theorem top_ker_reindexBlocks (e : I ≃ J) : (F.relabelBlocks e).blockKernel = F.blockKernel :=
  F.reindex_blockKernel e

theorem normalSpace_reindexBlocks (e : I ≃ J) (B : Subgroup U) (hB : B ≤ F.blockKernel) :
    (F.relabelBlocks e).normalSpace B ((F.top_ker_reindexBlocks e).symm ▸ hB) =
      (F.normalSpace B hB).map (LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) e.symm).toLinearMap := by
  let L := LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) e.symm
  ext v
  change (∃ b : B, (F.relabelBlocks e).displacement b.val = v) ↔
    v ∈ (F.normalSpace B hB).map L.toLinearMap
  constructor
  · rintro ⟨b,rfl⟩
    exact Submodule.mem_map.mpr
      ⟨F.displacement b.val,⟨b,rfl⟩,(F.reindex_displacement e b.val).symm⟩
  · intro hv
    obtain ⟨u,hu,rfl⟩ := Submodule.mem_map.mp hv
    change ∃ b : B, F.displacement b.val = u at hu
    obtain ⟨b,rfl⟩ := hu
    exact ⟨b,F.reindex_displacement e b.val⟩

end Erdos1162.CyclicBlockCoordinates
end M355

section M366
open MulAction

namespace Erdos1162

open BinaryPermutationGeneration

private theorem shift_product {G I : Type} [Group G] [MulAction G I]
    (g h : G) (v : I → ZMod 2) : shift g (shift h v) = shift (g*h) v := by
  funext x
  simp only [shift_apply,mul_inv_rev,mul_smul]

private theorem plus_cancel_binary {I : Type} (u v : I → ZMod 2) : u+v+v=u := by
  funext i
  exact (show ∀ a b : ZMod 2, a+b+b=a by decide +kernel) _ _

theorem binaryAugmentation_le_of_generators {G I : Type} [Group G] [MulAction G I]
    {M R : Submodule (ZMod 2) (I → ZMod 2)} (hM : Stable G M) {J : Type*} (g : J → G)
    (hGen : Subgroup.closure (Set.range g) = ⊤)
    (hR : ∀ j v, v ∈ M → shift (g j) v + v ∈ R) : binaryAugmentation G M ≤ R := by
  let H : Subgroup G :=
    { carrier := {t | ∀ v, v ∈ M → shift t v + v ∈ R}
      one_mem' := by
        intro v _
        have hz : shift (1 : G) v = v := by funext i; simp
        rw [hz,show v+v=0 from by simpa only [zero_add] using plus_cancel_binary 0 v]
        exact R.zero_mem
      mul_mem' := by
        intro x y hx hy v hv
        have hr := R.add_mem (hx (shift y v) (hM y v hv)) (hy v hv)
        have hz : shift y v + shift y v = 0 := by simpa only [zero_add] using plus_cancel_binary 0 (shift y v)
        rw [shift_product,add_assoc, ← add_assoc (shift y v) (shift y v) v,hz,zero_add] at hr
        exact hr
      inv_mem' := by
        intro x hx v hv
        have hr := hx (shift x⁻¹ v) (hM _ v hv)
        rw [shift_product,mul_inv_cancel] at hr
        have he : shift (1 : G) v = v := by funext i; simp
        rwa [he,add_comm] at hr }
  have hH : (⊤ : Subgroup G) ≤ H := by
    rw [← hGen,Subgroup.closure_le]
    rintro _ ⟨j,rfl⟩
    exact hR j
  apply Submodule.span_le.mpr
  rintro _ ⟨⟨t,v⟩,rfl⟩
  exact hH (Subgroup.mem_top t) v.val v.property

theorem binaryAugmentation_le_of_spanning_displacements {G I : Type} [Group G] [MulAction G I]
    {M R : Submodule (ZMod 2) (I → ZMod 2)} (hM : Stable G M) {J K : Type*} (g : J → G)
    (hGen : Subgroup.closure (Set.range g) = ⊤) (b : K → I → ZMod 2)
    (hBasis : Submodule.span (ZMod 2) (Set.range b) = M)
    (hR : ∀ j k, shift (g j) (b k) + b k ∈ R) : binaryAugmentation G M ≤ R := by
  apply binaryAugmentation_le_of_generators hM g hGen
  intro j v hv
  let T : Module.End (ZMod 2) (I → ZMod 2) := shift (g j) + LinearMap.id
  have h : M ≤ R.comap T := by
    rw [← hBasis,Submodule.span_le]
    rintro _ ⟨k,rfl⟩
    exact hR j k
  exact h hv

end Erdos1162
end M366

section M405
open Equiv MulAction

namespace Erdos1162

open BinaryPermutationGeneration

def BinaryDegreeThirtyTwoNormalWidth (r m : ℕ) : Prop :=
  ∀ {I : Type} [Finite I] (T : Subgroup (Perm I)) [IsPretransitive T I],
    IsPGroup 2 T → Nat.card I = 32 → ∀ (D : Subgroup T) [D.Normal], r ≤ normalGenerationNumber D →
    ∀ M : Submodule (ZMod 2) (I → ZMod 2), Stable T M → Generated T M m

private theorem normalGen_le_of_original_top_width {X I : Type} [Finite X] [Finite I]
    {U : Subgroup (Perm X)} (F : CyclicBlockCoordinates U 2 I) (m : ℕ)
    (h : ∀ M : Submodule (ZMod 2) (I → ZMod 2), Stable F.blockPerm.range M → Generated F.blockPerm.range M m)
    (N : Subgroup U) [N.Normal] (hN : N ≤ F.blockKernel) : normalGenerationNumber N ≤ m := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : MulAction U I := MulAction.compHom I F.blockPerm
  have hshift (u : U) (v : I → ZMod 2) : shift (F.blockPerm.rangeRestrict u) v = shift u v := by
    funext i
    change v ((F.blockPerm u)⁻¹ i) = v (F.blockPerm u⁻¹ i)
    rw [map_inv]
  have hstable : Stable F.blockPerm.range (F.normalSpace N hN) := by
    intro g v hv
    obtain ⟨u, rfl⟩ := F.blockPerm.rangeRestrict_surjective g
    rw [hshift]
    exact F.binary_normalSpace_stable N hN u v hv
  exact F.normalGenerationNumber_le_of_generated hN (h _ hstable)

theorem binary_degree_sixty_four_normalGen_le_sixteen
    (hNine : BinaryDegreeThirtyTwoNormalWidth 9 7)
    (hTen : BinaryDegreeThirtyTwoNormalWidth 10 6)
    {X : Type} [Finite X] (U : Subgroup (Perm X))
    [IsPretransitive U X] (hU : IsPGroup 2 U) (h64 : Nat.card X = 64)
    (N : Subgroup U) [N.Normal] : normalGenerationNumber N ≤ 16 := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨F, hT, hTop⟩ := exists_cyclicBlockCoordinates_of_isPGroup
    (by omega) inferInstance hU (Fin 32) (by simp [h64])
  let : IsPretransitive F.blockPerm.range (Fin 32) := hT
  let f := F.blockPerm.rangeRestrict
  let D := N.map f
  let : D.Normal := Subgroup.Normal.map inferInstance f F.blockPerm.rangeRestrict_surjective
  have h32 := Nat.card_fin 32
  have hD : normalGenerationNumber D ≤ 10 := by
    simpa [h32] using normalGenerationNumber_le_card_div_four_add_two hTop hT D
  have hext (c : ℕ) (hwidth : ∀ M : Submodule (ZMod 2) (Fin 32 → ZMod 2),
      Stable F.blockPerm.range M → Generated F.blockPerm.range M c) :
      normalGenerationNumber N ≤ c + normalGenerationNumber D := by
    have hker : normalGenerationNumber (N ⊓ f.ker) ≤ c := by
      rw [show f.ker = F.blockKernel from MonoidHom.ker_rangeRestrict _]
      exact normalGen_le_of_original_top_width F c hwidth (N ⊓ F.blockKernel) inf_le_right
    exact normalGenerationNumber_le_add_of_le f F.blockPerm.rangeRestrict_surjective N hker le_rfl
  by_cases hel : ∀ u : U, (F.blockPerm u)^2 = 1
  · have he := F.normalGenerationNumber_le_choose_half_add hU hT hel 5 (by simp) N
    have hn : (5:ℕ).choose (5/2) + 5 = 15 := by decide +kernel
    rw [hn] at he
    omega
  by_cases hlarge : 10 ≤ normalGenerationNumber D
  · exact (hext 6 (hTen F.blockPerm.range hTop h32 D hlarge)).trans (by omega)
  by_cases hhigh : 9 ≤ normalGenerationNumber D
  · have h₉ := hext 7 (hNine F.blockPerm.range hTop h32 D hhigh)
    omega
  · have h₈ := F.normalGenerationNumber_le_card_div_four_add_map hU hT (not_forall.mp hel) N
    change normalGenerationNumber N ≤ Nat.card (Fin 32) / 4 + normalGenerationNumber D at h₈
    omega

end Erdos1162
end M405

section M425
open scoped commutatorElement

namespace Erdos1162.CyclicBlockCoordinates

open Equiv MulAction

variable {X : Type} [Finite X] {U : Subgroup (Perm X)} (F : CyclicBlockCoordinates U 2 (Fin 16))
  [IsPretransitive F.blockPerm.range (Fin 16)]

omit [Finite X] [IsPretransitive F.blockPerm.range (Fin 16)] in

private theorem quotient_commutes_of_full_center_top (N : Subgroup U) [N.Normal]
    (hfull : ((Subgroup.center (U ⧸ N)).comap (QuotientGroup.mk' N)).map F.blockPerm.rangeRestrict = ⊤) :
    ∀ a b : U ⧸ N, a*b=b*a := by
  let q := QuotientGroup.mk' N
  let P := (Subgroup.center (U ⧸ N)).comap q
  have hs : F.blockKernel ⊔ P = ⊤ := by
    change F.blockPerm.ker ⊔ P = ⊤
    rw [← MonoidHom.ker_rangeRestrict F.blockPerm,sup_comm,← Subgroup.comap_map_eq,hfull,Subgroup.comap_top]
  intro a b
  obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective N a
  obtain ⟨y,rfl⟩ := QuotientGroup.mk'_surjective N b
  obtain ⟨k,hk,p,hp,rfl⟩ := Subgroup.mem_sup_of_normal_right.mp (hs ▸ Subgroup.mem_top x)
  obtain ⟨l,hl,r,hr,rfl⟩ := Subgroup.mem_sup_of_normal_right.mp (hs ▸ Subgroup.mem_top y)
  have hkl : Commute (q k) (q l) := by
    change q k * q l = q l * q k
    have he : (⟨k,hk⟩ : F.blockKernel) * ⟨l,hl⟩ = ⟨l,hl⟩ * ⟨k,hk⟩ := by
      apply F.displacementVector_injective
      rw [map_mul,map_mul,mul_comm]
    have h := congrArg (fun a : F.blockKernel => q a.val) he
    change q (k*l) = q (l*k) at h
    simpa only [map_mul] using h
  have hpC (b : U ⧸ N) : Commute (q p) b :=
    ((Subgroup.mem_center_iff.mp (show q p ∈ Subgroup.center (U ⧸ N) from hp)) b).symm
  have hrC (b : U ⧸ N) : Commute (q r) b :=
    ((Subgroup.mem_center_iff.mp (show q r ∈ Subgroup.center (U ⧸ N) from hr)) b).symm
  rw [map_mul,map_mul]
  exact ((hkl.mul_right (hrC _).symm).mul_left (hpC _)).eq

theorem quotient_center_le_256_of_top_order_sixteen
    (hU : IsPGroup 2 U) (hTop : Nat.card F.blockPerm.range = 16) (hK : Nat.card F.blockKernel ≤ 2048)
    (hhead : ∀ (A : Subgroup U) [A.Normal], A ≤ F.blockKernel →
      6 ≤ normalGenerationNumber A → 2048 ≤ Nat.card A)
    (N : Subgroup U) [N.Normal] (hnonab : ¬ ∀ a b : U ⧸ N, a*b=b*a) :
    Nat.card (Subgroup.center (U ⧸ N)) ≤ 256 := by
  let q := QuotientGroup.mk' N
  let Z := Subgroup.center (U ⧸ N)
  let P := Z.comap q
  let A := P ⊓ F.blockKernel
  let f := F.blockPerm.rangeRestrict
  let J := P.map f
  let D := relativeBurnsideDenominator A
  have hq := QuotientGroup.mk'_surjective N
  have hqK : q.ker = N := QuotientGroup.ker_mk' N
  have hfull : J ≠ ⊤ := fun he => hnonab (F.quotient_commutes_of_full_center_top N he)
  have hN : N ≤ P := by
    intro u hu
    change q u ∈ Z
    have he : q u = 1 := MonoidHom.mem_ker.mp (hqK.symm ▸ hu)
    rw [he]
    exact Z.one_mem
  have hPZ : Nat.card Z * Nat.card N = Nat.card P := by
    have hPmap : P.map q = Z := Subgroup.map_comap_eq_self_of_surjective hq Z
    have hPi : N.relIndex P = Nat.card Z := by
      rw [← hPmap,← Subgroup.relIndex_ker,hqK]
    have hc := N.relIndex_mul_card (K := P)
    rwa [hPi,inf_eq_left.mpr hN] at hc
  have hPA : Nat.card J * Nat.card A = Nat.card P := by
    have hc := F.blockPerm.ker.relIndex_mul_card (K := P)
    rw [← MonoidHom.ker_rangeRestrict,Subgroup.relIndex_ker,
      MonoidHom.ker_rangeRestrict,inf_comm] at hc
    exact hc
  have hDN : D ≤ N := by
    apply Subgroup.normalClosure_le_normal
    rintro _ (⟨⟨g,a⟩,rfl⟩ | ⟨a,rfl⟩)
    · have ha : q a.val ∈ Z := a.property.1
      change ⁅g,a.val⁆ ∈ N
      rw [← hqK,MonoidHom.mem_ker,map_commutatorElement]
      exact commutatorElement_eq_one_iff_mul_comm.mpr ((Subgroup.mem_center_iff.mp ha) (q g))
    · have he : a.val^2 = 1 :=
        congrArg Subtype.val (F.bits_square_eq_one ⟨a.val,a.property.2⟩)
      change a.val^2 ∈ N
      rw [he]
      exact N.one_mem
  have hDA : 2^normalGenerationNumber A * Nat.card D = Nat.card A := by
    have hc := D.relIndex_mul_card (K := A)
    have hle := relativeBurnsideDenominator_le A
    rw [inf_eq_left.mpr hle] at hc
    change (relativeBurnsideDenominator A).relIndex A * Nat.card D = Nat.card A at hc
    rwa [relativeBurnside_relIndex_eq_pow_normalGen hU] at hc
  have hBound : Nat.card Z ≤ Nat.card J * 2^normalGenerationNumber A := by
    apply Nat.le_of_mul_le_mul_right (c := Nat.card N) _ Nat.card_pos
    calc
      Nat.card Z * Nat.card N = Nat.card P := hPZ
      _ = (Nat.card J * 2^normalGenerationNumber A) * Nat.card D := by
        rw [Nat.mul_assoc,hDA,hPA]
      _ ≤ _ := Nat.mul_le_mul_left _ (Subgroup.card_le_of_le hDN)
  have hAupper : normalGenerationNumber A ≤ 6 := by
    have h := F.normalGen_le_choose_half_of_le_ker hU 4 (by simp) A inf_le_right
    exact h.trans (by decide)
  have hJupper : Nat.card J ≤ 8 := by
    have hi := J.one_lt_index_of_ne_top hfull
    have hc := J.index_mul_card
    rw [hTop] at hc
    have h := Nat.mul_le_mul_right (Nat.card J) (show 2 ≤ J.index from hi)
    rw [hc] at h
    omega
  by_cases hsmall : Nat.card J ≤ 4
  · exact hBound.trans ((Nat.mul_le_mul hsmall
      (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hAupper)).trans (by decide))
  · have hJeight : Nat.card J = 8 := by
      obtain ⟨k,hk⟩ := ((hU.of_surjective f F.blockPerm.rangeRestrict_surjective).to_subgroup J).exists_card_eq
      have hkLe : k ≤ 3 := (Nat.pow_le_pow_iff_right (by decide : 1 < (2 : ℕ))).mp
        (by simpa only [← hk] using hJupper)
      have hkGe : 3 ≤ k := by
        by_contra! h
        have hb : 2^k ≤ 2^2 := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (by omega)
        exact hsmall (hk ▸ hb)
      rw [hk,show k = 3 by omega]
      rfl
    have hnoncomm : ¬ IsMulCommutative (U ⧸ N) := fun h => hnonab h.is_comm.comm
    have hidx : 4 ≤ P.index := by
      change 4 ≤ (Z.comap q).index
      rw [Z.index_comap_of_surjective hq]
      exact four_le_index_center_of_not_isMulCommutative hnoncomm
    have hUcard : Nat.card U = 16 * Nat.card F.blockKernel := by
      have hc := Subgroup.card_ker_mul_card_range F.blockPerm
      rw [hTop] at hc
      exact hc.symm.trans (Nat.mul_comm _ _)
    have hAP : Nat.card A ≤ 1024 := by
      have hc := Nat.mul_le_mul_right (Nat.card P) hidx
      rw [P.index_mul_card,← hPA,hJeight,hUcard] at hc
      omega
    have hAupper' : normalGenerationNumber A ≤ 5 := by
      by_contra! h
      have hlarge := hhead A inf_le_right h
      omega
    exact hBound.trans ((Nat.mul_le_mul hJupper
      (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hAupper')).trans (by decide))

end Erdos1162.CyclicBlockCoordinates
end M425

section M427
open MulAction

namespace Erdos1162

open BinaryPermutationGeneration

private theorem elementarySixteen_word_coord :
    ∀ a : BitVec 4, ElementarySixteenMoment.coordCode (ElementarySixteenMoment.coord a) = a := by
  decide +kernel

private theorem elementarySixteen_word_add : ∀ v w : Fin 4 → ZMod 2,
    ElementarySixteenMoment.coordCode (v+w) =
      ElementarySixteenMoment.coordCode v ^^^ ElementarySixteenMoment.coordCode w := by
  decide +kernel

private def elementarySixteenWordEquiv : (Fin 4 → ZMod 2) ≃ BitVec 4 :=
  ⟨ElementarySixteenMoment.coordCode, ElementarySixteenMoment.coord,
    fun v => funext (ElementarySixteenMoment.coord_coordCode v), elementarySixteen_word_coord⟩

theorem elementarySixteen_xor_chart
    {G X : Type} [Group G] [Finite G] [MulAction G X] [FaithfulSMul G X]
    [IsPretransitive G X] (x₀ : X) (hcard : Nat.card X = 16) (hsq : ∀ g : G, g^2 = 1) :
    ∃ (e : X ≃ BitVec 4) (c : G → BitVec 4), Function.Surjective c ∧
      ∀ g x, e (g • x) = c g ^^^ e x := by
  obtain ⟨e,c,h⟩ := elementaryBinary_action_chart x₀ 4 hcard hsq
  refine ⟨e.trans elementarySixteenWordEquiv, fun g => ElementarySixteenMoment.coordCode (c g).toAdd, ?_, ?_⟩
  · intro b
    obtain ⟨g,hg⟩ := c.surjective (Multiplicative.ofAdd (ElementarySixteenMoment.coord b))
    refine ⟨g,?_⟩
    change ElementarySixteenMoment.coordCode (c g).toAdd = b
    rw [hg]
    exact elementarySixteen_word_coord b
  · intro g x
    change ElementarySixteenMoment.coordCode (e (g • x)) =
      ElementarySixteenMoment.coordCode (c g).toAdd ^^^ ElementarySixteenMoment.coordCode (e x)
    rw [h, elementarySixteen_word_add]

theorem exists_three_xor_directions_of_proper {G : Type*} [Group G] [Finite G]
    (P : Subgroup G) (hP : P ≠ ⊤) (hcard : 3 ≤ Nat.card P) {w : ℕ}
    (c : G → BitVec w) (hci : Function.Injective c)
    (hcmul : ∀ t s, c (t*s) = c t ^^^ c s) :
    ∃ t p q : G, t ∉ P ∧ p ∈ P ∧ q ∈ P ∧
      c t ≠ 0 ∧ c p ≠ 0 ∧ c q ≠ 0 ∧
      c t ≠ c p ∧ c t ≠ c q ∧ c p ≠ c q ∧ c t ^^^ c p ≠ c q := by
  classical
  obtain ⟨t,ht⟩ : ∃ t : G, t ∉ P := by
    by_contra! hall
    exact hP (top_unique fun u _ => hall u)
  have hP₃ : 3 ≤ ENat.card P := by
    rw [ENat.card_eq_coe_natCard]
    exact_mod_cast hcard
  obtain ⟨p,hp,_⟩ := ENat.exists_ne_ne_of_three_le hP₃ (1 : P) (1 : P)
  obtain ⟨q,hq,hqp⟩ := ENat.exists_ne_ne_of_three_le hP₃ (1 : P) p
  have h1 : c 1 = 0 := by simpa only [one_mul, BitVec.xor_self, BitVec.ofNat_eq_ofNat] using hcmul 1 1
  have hzero {u : G} (hu : u ≠ 1) : c u ≠ 0 := fun h => hu (hci (h.trans h1.symm))
  refine ⟨t,p,q,ht,p.property,q.property,hzero ?_,hzero ?_,hzero ?_,?_,?_,?_,?_⟩
  · exact fun h => ht (h.symm ▸ P.one_mem)
  · exact fun h => hp (Subtype.ext h)
  · exact fun h => hq (Subtype.ext h)
  · exact fun h => ht (hci h ▸ p.property)
  · exact fun h => ht (hci h ▸ q.property)
  · exact fun h => hqp (Subtype.ext (hci h).symm)
  · intro h
    have he : t * (p : G) = q := hci ((hcmul t p).trans h)
    have hpq : t * (p : G) ∈ P := he.symm ▸ q.property
    exact ht (by simpa only [mul_inv_cancel_right] using P.mul_mem hpq (P.inv_mem p.property))

section Chart

variable {K I : Type} [Group K] [MulAction K I]
  (e : I ≃ BitVec 4) (c : K → BitVec 4)

abbrev elementarySixteenLabelMap : (I → ZMod 2) ≃ₗ[ZMod 2] (BitVec 4 → ZMod 2) :=
  LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) e.symm

theorem elementarySixteenLabelMap_shift (he : ∀ g i, e (g • i) = c g ^^^ e i)
    (g : K) (v : I → ZMod 2) :
    elementarySixteenLabelMap e (shift g v) = fun i => elementarySixteenLabelMap e v (c g⁻¹ ^^^ i) := by
  funext i
  change v (g⁻¹ • e.symm i) = v (e.symm (c g⁻¹ ^^^ i))
  apply congrArg v
  apply e.injective
  rw [he,Equiv.apply_symm_apply,Equiv.apply_symm_apply]

theorem elementarySixteenLabelMap_stable (hc : Function.Surjective c)
    (he : ∀ g i, e (g • i) = c g ^^^ e i)
    {M : Submodule (ZMod 2) (I → ZMod 2)} (hM : Stable K M) :
    ElementarySixteenMoment.Stable (M.map (elementarySixteenLabelMap e).toLinearMap) := by
  intro b v hv
  obtain ⟨u,hu,rfl⟩ := Submodule.mem_map.mp hv
  obtain ⟨g,hg⟩ := hc b
  refine Submodule.mem_map.mpr ⟨shift g⁻¹ u,hM _ _ hu,?_⟩
  change elementarySixteenLabelMap e (shift g⁻¹ u) = fun i => elementarySixteenLabelMap e u (b ^^^ i)
  rw [elementarySixteenLabelMap_shift e c he,inv_inv,hg]

theorem elementarySixteenLabelMap_augmentation (hc : Function.Surjective c)
    (he : ∀ g i, e (g • i) = c g ^^^ e i)
    (M : Submodule (ZMod 2) (I → ZMod 2)) :
    (binaryAugmentation K M).map (elementarySixteenLabelMap e).toLinearMap =
      ElementarySixteenMoment.augmentation (M.map (elementarySixteenLabelMap e).toLinearMap) := by
  let L := elementarySixteenLabelMap e
  let W := M.map L.toLinearMap
  rw [binaryAugmentation,Submodule.map_span,ElementarySixteenMoment.augmentation]
  congr 1
  ext w
  constructor
  · rintro ⟨_,⟨⟨g,v⟩,rfl⟩,rfl⟩
    let Lv : W := ⟨L v.val,Submodule.mem_map.mpr ⟨v.val,v.property,rfl⟩⟩
    refine ⟨⟨c g⁻¹,Lv⟩,?_⟩
    change (fun i => L v.val (c g⁻¹ ^^^ i) + L v.val i) = L (shift g v.val + v.val)
    rw [map_add,elementarySixteenLabelMap_shift e c he]
    rfl
  · rintro ⟨⟨b,v⟩,rfl⟩
    obtain ⟨u,hu,huv⟩ := Submodule.mem_map.mp v.property
    obtain ⟨g,hg⟩ := hc b
    refine ⟨shift g⁻¹ u + u,⟨⟨g⁻¹,⟨u,hu⟩⟩,rfl⟩,?_⟩
    change L (shift g⁻¹ u + u) = fun i => v.val (b ^^^ i) + v.val i
    change L u = v.val at huv
    rw [map_add,elementarySixteenLabelMap_shift e c he,inv_inv,hg,huv]
    rfl

end Chart

end Erdos1162
end M427

section M451
open Equiv MulAction

namespace Erdos1162.CyclicBlockCoordinates

open BinaryPermutationGeneration

variable {X : Type} {U : Subgroup (Perm X)}
    (F : CyclicBlockCoordinates U 2 (Fin 16)) [IsPretransitive F.blockPerm.range (Fin 16)]

theorem pair_kernel_card_le_32768_of_normal_rank_two (hhead : 2 ≤ normalGenerationNumber F.blockKernel) :
    Nat.card F.blockKernel ≤ 32768 := by
  let W := F.normalSpace F.blockKernel le_rfl
  have hProper : W ≠ ⊤ := by
    intro hW
    apply (by omega : ¬ normalGenerationNumber F.blockKernel ≤ 1)
    apply F.normalGen_le_of_top_module_seeds F.blockKernel le_rfl
    change Generated F.blockPerm.range W 1
    rw [hW]
    let s : Fin 1 → (⊤ : Submodule (ZMod 2) (Fin 16 → ZMod 2)) :=
      fun _ => ⟨Pi.single 0 1,Submodule.mem_top⟩
    refine ⟨s,top_unique ?_⟩
    intro v _
    have hSingle (i : Fin 16) : Pi.single i 1 ∈ Submodule.span (ZMod 2)
        (Set.range fun gi : F.blockPerm.range × Fin 1 => shift gi.1 (s gi.2).val) := by
      obtain ⟨g,hg⟩ := MulAction.exists_smul_eq F.blockPerm.range (0 : Fin 16) i
      have ht : (g : Perm (Fin 16)) 0 = i := hg
      apply Submodule.subset_span
      refine ⟨(g,0),?_⟩
      funext j
      change (Pi.single 0 1 : Fin 16 → ZMod 2) (g.val.symm j) = (Pi.single i 1 : Fin 16 → ZMod 2) j
      by_cases hj : j = i
      · subst j
        rw [←ht]
        simp only [Equiv.symm_apply_apply,Pi.single_eq_same]
      · have hInv : g.val.symm j ≠ 0 := by
          intro he
          apply hj
          exact (g.val.apply_symm_apply j).symm.trans ((congrArg g.val he).trans ht)
        simp [Pi.single,hj,hInv]
    have hv : (∑ i, v i • (Pi.single i 1 : Fin 16 → ZMod 2)) = v := by
      simp only [←Pi.single_smul',smul_eq_mul,mul_one,Finset.univ_sum_single]
    rw [←hv]
    exact Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _ (hSingle i))
  have hd : Module.finrank (ZMod 2) W ≤ 15 := by
    have h := W.finrank_le
    rw [Module.finrank_pi,Fintype.card_fin] at h
    by_contra! he
    apply hProper
    apply Submodule.eq_top_of_finrank_eq
    rw [Module.finrank_pi,Fintype.card_fin]
    omega
  rw [←F.card_normalSpace_eq F.blockKernel le_rfl,Module.natCard_eq_pow_finrank (K := ZMod 2),Nat.card_zmod]
  exact Nat.pow_le_pow_right (by decide : 0 < 2) hd

end Erdos1162.CyclicBlockCoordinates
end M451

section M491
namespace Erdos1162.BinaryPositiveEpimorphism

variable {t : ℕ} (V : Fin t → Type) [∀ i, Group (V i)]

theorem dependentProperPrice_fiveQuarters (n : Fin t → ℕ)
    (U : ∀ i, Subgroup (Equiv.Perm (Fin (n i)))) (hpos : ∀ i, 0 < n i)
    (hU : ∀ i, IsPGroup 2 (U i)) (htrans : ∀ i, MulAction.IsPretransitive (U i) (Fin (n i)))
    (hno8 : ∀ i, ¬ AbelianQuotientWord.IsAbelian V i →
      ¬ (HasExcess (U i) (n i) 2 ∧ n i = 8))
    (h16 : ∀ i, n i = 16 → ∀ M : Subgroup (U i), M.Normal → M ≠ ⊤ → normalGenerationNumber M ≤ 5)
    (hlarge : ∀ i, 32 ≤ n i → ∀ M : Subgroup (U i), M.Normal →
      (normalGenerationNumber M : ℝ) ≤ (n i : ℝ)/4+2) :
    DependentProperPrice V n U (5/4) := by
  intro i hna M hM hproper
  let : M.Normal := hM
  let : MulAction.IsPretransitive (U i) (Fin (n i)) := htrans i
  by_cases hs : n i ≤ 8
  · have hsmall := BinaryNormalF.smallBinary_proper_normal_price_quarter hs (U i) (hU i) M hproper
      (fun h8 hexcess => hno8 i hna ⟨hexcess,h8⟩)
    linarith only [hsmall,Nat.cast_nonneg (α := ℝ) (n i)]
  · let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    obtain ⟨k,hk⟩ := (hU i).card_orbit (⟨0,hpos i⟩ : Fin (n i))
    rw [MulAction.orbit_eq_univ,Nat.card_univ,Nat.card_fin] at hk
    have hk4 : 4 ≤ k := by
      by_contra! hlt
      have hpow := Nat.pow_le_pow_right (show 0 < (2:ℕ) by decide) (show k ≤ 3 by omega)
      rw [← hk] at hpow
      exact hs hpow
    by_cases he : k = 4
    · have hdeg : n i = 16 := hk.trans (by norm_num [he])
      norm_num [hdeg]
      exact h16 i hdeg M hM hproper
    · have hd : 32 ≤ n i := by
        rw [hk]
        exact Nat.pow_le_pow_right (by decide : (0:ℕ) < 2) (show 5 ≤ k by omega)
      have hdR : (32:ℝ) ≤ n i := by exact_mod_cast hd
      linarith only [hlarge i hd M hM,hdR]

end Erdos1162.BinaryPositiveEpimorphism
end M491

section M506
open Equiv Subgroup

namespace Erdos1162

theorem quotientLogBound_of_degree_eight {G : Subgroup (Perm (Fin 8))} (hG : IsPGroup 2 G)
    (htrans : ∀ x y : Fin 8, ∃ g : G, g.val x = y) (N : Subgroup G) [hN : N.Normal]
    (hQ : ¬ IsMulCommutative (G ⧸ N)) :
    HasQuotientLogBound (G ⧸ N) 1 4 2 := by
  let : MulAction.IsPretransitive G (Fin 8) := ⟨htrans⟩
  obtain ⟨_, H, e, _, hH⟩ := TreeSylowEight.transport_ambient G hG
  let M := N.map (e : G →* H)
  let : M.Normal := hN.map _ e.surjective
  let q := QuotientGroup.congr N M e rfl
  have hnonab : ¬ IsMulCommutative (H ⧸ M) := by
    intro h
    apply hQ
    exact ⟨⟨fun x y => q.injective (by
      simpa only [map_mul] using h.is_comm.comm (q x) (q y))⟩⟩
  obtain ⟨hm, hhm, heH⟩ := TreeSylowEight.fast_census_complete H
  obtain ⟨mm, hmm, heM⟩ := TreeSylowEight.fast_census_complete (M.map H.subtype)
  have htransmask := TreeSylowEight.transitiveMask_of_reachesAllLeaves heH.symm hH
  have hcover := TreeSylowEight.fastMasks_transitive_covered hm hhm htransmask
  rw [← TreeSylowEight.degreeEightPacketBlockMasks] at hcover
  obtain ⟨b, _, hb⟩ := List.mem_map.mp hcover
  have hMH : M.map H.subtype ≤ H := Subgroup.map_subtype_le M
  have hh := TreeSylowEight.matches_members heH
  have hn := TreeSylowEight.matches_members heM
  have hle : TreeSylowEight.maskLe mm hm = true := by
    apply beq_iff_eq.mpr
    apply TreeSylowEight.and_eq_of_maskRow_subset
    rw [← heM, ← heH]
    intro x hx
    exact IndexTwoCensus.mem_members.mpr (hMH (IndexTwoCensus.mem_members.mp hx))
  obtain ⟨F, hF, hg, hz⟩ := b.val.sound TreeSylowEight.sylowProperPacket
    TreeSylowEight.sylowProperPacket_checked b.property M (hb.symm ▸ hh) hn hmm
    (hb.symm ▸ hle) hnonab
  exact HasQuotientLogBound.of_mulEquiv q.symm ⟨F, hF, by simpa only [one_mul] using hg, hz⟩

end Erdos1162
end M506

noncomputable section M524
open scoped Classical BigOperators

namespace Erdos1162.ActualNormalWordHistory

open BinaryPositiveEpimorphism

def LiteralSuffixRankBudget {t : ℕ} (n : Fin (t+1) → ℕ)
    (U : ∀ i, Subgroup (Equiv.Perm (Fin (n i)))) (R : ChainSystem (fun i => ↥(U i)))
    (hR : ∀ i, (R.chain i 0).Normal) (e : ℝ) : Prop :=
  let F := fun i => ↥(U i)
  let Ns := currentTailNormals F R hR
  let (i : Fin t) : (Ns i).val.Normal := (Ns i).property
  let W := fun i : Fin t => (TailFactors F i) ⧸ (Ns i).val
  ∀ J : canonicalFibre (TailFactors F) (suffixChainSystem F R),
    let A := J.val.map (coordinateQuotientHom Ns)
    ∃ T : Finset (Fin t), Function.Surjective (finsetRestrictHom W A T) ∧
      let b₃ := dependentWidth W (fun i : Fin t => n i.succ) T
      let b₄ := (∑ i : Fin t, n i.succ) - b₃
      (Group.rank A : ℝ) ≤ e * (b₃ : ℝ) / 4 + (b₄ : ℝ) / 2

private theorem card_binary_quotient_le_pow {m : ℕ} (P : Subgroup (Equiv.Perm (Fin m)))
    (hP : IsPGroup 2 P) (N : Subgroup P) [N.Normal] : Nat.card (P ⧸ N) ≤ 2 ^ m := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨T, hT⟩ := hP.exists_le_sylow
  exact (Nat.card_le_card_of_surjective _ (QuotientGroup.mk'_surjective N)).trans
    ((Subgroup.card_le_of_le hT).trans (card_permutation_sylow_le_two_pow m 2 T))

theorem positiveEpiBound_of_literalSuffixBudgets {t : ℕ} (n : Fin (t+1) → ℕ)
    (U : ∀ i, Subgroup (Equiv.Perm (Fin (n i)))) (R : ChainSystem (fun i => ↥(U i)))
    (hR : ∀ i, (R.chain i 0).Normal) (C B : ℕ)
    (hcut : ∀ i, n i ≤ C) (hU : ∀ i, IsPGroup 2 (U i))
    (htrans : ∀ i, MulAction.IsPretransitive (U i) (Fin (n i))) (hB : (∑ i, n i) ≤ B) :
    let : (R.chain 0 0).Normal := hR 0
    ∀ (QF : Subgroup (U 0 ⧸ R.chain 0 0)) [QF.Normal] (e : ℝ),
      e * centralizerLog QF + commutatorLog QF ≤ (n 0 : ℝ) / 2 →
      centralizerLog QF ≤ (n 0 : ℝ) / 4 → LiteralSuffixRankBudget n U R hR e →
      PositiveEpiBound (fun i => ↥(U i)) n R hR (surjCountFactor C B) := by
  dsimp only
  intro QF _ e hexcess hzcap hsuffix
  let F := fun i => ↥(U i)
  let N₀ := R.chain 0 0
  let : N₀.Normal := hR 0
  let Ns := currentTailNormals F R hR
  let (i : Fin t) : (Ns i).val.Normal := (Ns i).property
  let W := fun i : Fin t => (TailFactors F i) ⧸ (Ns i).val
  let S := canonicalFibre (TailFactors F) (suffixChainSystem F R)
  let β := coordinateQuotientHom Ns
  change ∀ J : S, (Nat.card {f : J.val.map β →* U 0 ⧸ N₀ // Function.Surjective f} : ℝ) ≤
    surjCountFactor C B * (2 : ℝ) ^ (quadraticCost n - quadraticCost (fun i : Fin t => n i.succ))
  intro J
  let A := J.val.map β
  obtain ⟨T, hT, hsource⟩ := hsuffix J
  let b₃ := dependentWidth W (fun i : Fin t => n i.succ) T
  let total := ∑ i : Fin t, n i.succ
  let b₄ := total - b₃
  let d := b₃ / 4
  have hb : b₃ ≤ total := dependentWidth_le_total W _ T
  have hwidth : (b₃ : ℝ) + (b₄ : ℝ) = ∑ i : Fin t, (n i.succ : ℝ) := by
    exact_mod_cast Nat.add_sub_of_le hb
  have hnormal : (d : ℝ) ≤ (b₃ : ℝ) / 4 := Nat.cast_div_le
  let q (i : Fin t) := QuotientGroup.mk' (Ns i).val
  have hq (i : Fin t) : Function.Surjective (q i) := QuotientGroup.mk'_surjective (Ns i).val
  have hfull (i : Fin t) : Function.Surjective (fun a : A => a.val i) := by
    intro y
    obtain ⟨x, rfl⟩ := hq i y
    obtain ⟨v, hv⟩ := J.property.choose i x
    refine ⟨⟨β v.val, Subgroup.mem_map_of_mem β v.property⟩, ?_⟩
    change β v.val i = q i x
    rw [coordinateQuotientHom_apply]
    exact congrArg (q i) hv
  have hd (N : Subgroup A) (hN : N.Normal)
      (hker : N ≤ commutator A ⊓ (finsetRestrictHom W A T).ker) : normalGenerationNumber N ≤ d := by
    let : N.Normal := hN
    exact derived_tail_normalGen_le_quarter W (fun i : Fin t => n i.succ) (fun i => U i.succ)
      (fun i => hU i.succ) (fun i => htrans i.succ) q hq A hfull T N hker
  have hW (i : Fin t) : IsPGroup 2 (W i) := (hU i.succ).to_quotient (Ns i).val
  have horder (i : Fin t) : Nat.card (W i) ≤ 2 ^ n i.succ :=
    card_binary_quotient_le_pow (U i.succ) (hU i.succ) (Ns i).val
  have hQ : IsPGroup 2 (U 0 ⧸ N₀) := (hU 0).to_quotient N₀
  have hQcard : Nat.card (U 0 ⧸ N₀) ≤ 2 ^ C :=
    (card_binary_quotient_le_pow (U 0) (hU 0) N₀).trans (Nat.pow_le_pow_right (by decide) (hcut 0))
  have hBTail : (∑ i : Fin t, n i.succ) ≤ B := by
    rw [Fin.sum_univ_succ] at hB
    omega
  have hc := card_surjective_subgroup_le_reserve W (fun i : Fin t => n i.succ) hW horder
    A T hT hQ QF C B d hBTail (fun i => hcut i.succ) hQcard hd
    (Nat.cast_nonneg b₃) (Nat.cast_nonneg b₄) hwidth hexcess hzcap hsource hnormal
  have he : quadraticCost n - quadraticCost (fun i : Fin t => n i.succ) =
      (((∑ i : Fin t, (n i.succ : ℝ)) + (n 0 : ℝ)) ^ 2 / 16) -
        (∑ i : Fin t, (n i.succ : ℝ)) ^ 2 / 16 := by
    unfold quadraticCost
    rw [Fin.sum_univ_succ]
    push_cast
    ring
  rwa [he]

theorem positiveEpiBound_polynomial {t : ℕ} (F : Fin (t+1) → Type)
    [∀ i, Group (F i)] [∀ i, Finite (F i)]
    (n : Fin (t+1) → ℕ) (R : ChainSystem F) (hR : ∀ i, (R.chain i 0).Normal) (C B : ℕ)
    (hE : PositiveEpiBound F n R hR (surjCountFactor C B)) :
    PositiveEpiBound F n R hR (((B : ℝ) + 2) ^ (surjCountExponent C : ℝ)) := by
  intro J
  exact (hE J).trans (mul_le_mul_of_nonneg_right (surjCountFactor_le_rpow C B) (by positivity))

end Erdos1162.ActualNormalWordHistory
end M524

section M529
open Equiv
open scoped BigOperators

namespace Erdos1162

open ActualNormalWordHistory

def BinaryChosenHistoryBound (C : ℕ) (A : ℝ) : Prop :=
  ∀ {t : ℕ} (n : Fin t → ℕ) (U : ∀ i, Subgroup (Perm (Fin (n i)))) {b : ℕ}
    (R : ChainSystem (fun i => ↥(U i))),
    1 ≤ b → (∑ i, n i) = b → (∀ i, 0 < n i) → (∀ i, n i ≤ C) →
    (∀ i, IsPGroup 2 (U i)) → (∀ i x y, ∃ g : U i, g.val x = y) →
    ChosenHistoryChainSystem (fun i => ↥(U i)) (fun i => Erdos1162.priority (n i) (U i)) R →
    (Nat.card {H : SubdirectFamily (fun i => ↥(U i)) //
      historyChainSystem (fun i => ↥(U i)) H 1 = R} : ℝ) ≤
      (2:ℝ)^((b:ℝ)^2/16 + A*b*Real.logb 2 ((b:ℝ)+2) + 4)

theorem canonical_binary_fixed_word_of_chosen_history {C : ℕ} {A : ℝ}
    (h : BinaryChosenHistoryBound C A) :
    CanonicalBinaryFixedWordBound C (A+((2^C.factorial : ℕ)+1)) := by
  intro t n U b hb hsum hpos hcut hU htrans
  have hK (i : Fin t) : Nat.card (U i) ≤ C.factorial := by
    apply (U i).card_le_card_group.trans
    rw [Nat.card_perm,Nat.card_fin]
    exact Nat.factorial_le (hcut i)
  have ht : t ≤ b := by
    rw [← hsum]
    calc
      _ = ∑ _i : Fin t, (1 : ℕ) := by simp
      _ ≤ _ := Finset.sum_le_sum (fun i _ => hpos i)
  let R := (2:ℝ)^((b:ℝ)^2/16 + A*b*Real.logb 2 ((b:ℝ)+2) + 4)
  have hcard := card_le_of_chosen_histories (fun i => ↥(U i))
    (fun i => Erdos1162.priority (n i) (U i)) C.factorial R (by positivity) hK
  apply (hcard ?_).trans
  · apply (mul_le_mul_of_nonneg_right (history_menu_le_log C.factorial t b ht)
      (show 0 ≤ R by positivity)).trans_eq
    dsimp [R]
    rw [← Real.rpow_add (by norm_num)]
    congr 1
    ring
  · intro e H he
    have hsum' : (∑ i : Fin t, n (e i)) = b :=
      (Fintype.sum_equiv e (fun i => n (e i)) n (fun _ => rfl)).trans hsum
    exact h (fun i => n (e i)) (fun i => U (e i)) H hb hsum'
      (fun i => hpos (e i)) (fun i => hcut (e i)) (fun i => hU (e i))
      (fun i => htrans (e i)) he

end Erdos1162
end M529

section M630
open Equiv Filter MulAction

namespace Erdos1162

private theorem card_le_budget_of_halving_power {n : ℕ} {s : ℕ}
    (hs : s ≤ 4*2^(Nat.log 2 n/4)*2^(Nat.log 2 n/4)) :
    n^(s*(2*Nat.log 2 n+2)) ≤ 2^(2*primitiveOrderBudget n) := by
  let l := Nat.log 2 n
  let k := 2^(l/4)
  have hn : n ≤ 2^(l+1) := (Nat.lt_pow_succ_log_self (by decide) n).le
  have hk : k*k ≤ 2^(l/2) := by
    change 2^(l/4)*2^(l/4) ≤ 2^(l/2)
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hs' : s ≤ 4*2^(l/2) := by
    apply hs.trans
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ hk
  calc
    _ ≤ (2^(l+1))^(s*(2*l+2)) := Nat.pow_le_pow_left hn _
    _ = 2^((l+1)*(s*(2*l+2))) := (pow_mul ..).symm
    _ ≤ 2^(2*primitiveOrderBudget n) := by
      apply Nat.pow_le_pow_right (by decide)
      calc
        _ ≤ (l+1)*((4*2^(l/2))*(2*l+2)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hs')
        _ = 2*primitiveOrderBudget n := by unfold primitiveOrderBudget; change _ = 2*(4*(l+1)^2*2^(l/2)); ring

theorem two_pretransitive_order_le_budget :
    ∀ᶠ n : ℕ in atTop, ∀ U : Subgroup (Perm (Fin n)), IsMultiplyPretransitive U (Fin n) 2 →
      ¬ alternatingGroup (Fin n) ≤ U → Nat.card U ≤ 2^(2*primitiveOrderBudget n) := by
  filter_upwards [PyberHighOrder.high_order_alternating_perm_scaled_eventually,
    eventually_ge_atTop 2] with n hn hn₂
  intro U htwo hAlt
  let k := 2^(Nat.log 2 n/4)
  obtain ⟨p,_,hp⟩ := hn
  change n^10 < orderOf p at hp
  let : Nonempty (Fin n) := ⟨⟨0,by omega⟩⟩
  have horder (g : U) : orderOf g ≤ n^10 := by
    simpa only [Nat.card_fin] using OrderFromMotion.orderOf_le_card_pow_of_motion 10
      (bochert_nat_card_motion_of_two_pretransitive U htwo hAlt) g
  have hsection (H : Subgroup U) (f : H →* Perm (Fin k)) : ¬ Function.Surjective f := by
    intro h
    obtain ⟨g,rfl⟩ := h p
    have hdiv := Nat.le_of_dvd (orderOf_pos g) (orderOf_map_dvd f g)
    rw [← orderOf_injective H.subtype Subtype.val_injective g] at hdiv
    exact (not_lt_of_ge (hdiv.trans (horder g.val))) hp
  obtain ⟨s,hs,hhalf⟩ := GreedyHalving.exists_halving_set (G := U) (X := Fin n) (k := k) (Nat.two_pow_pos _)
    (by simpa only [Nat.card_fin] using hn₂) hsection
  have h := PyberSplitting.card_group_le_of_halving_finset htwo s hhalf
  rw [Nat.card_fin] at h
  exact h.trans (card_le_budget_of_halving_power hs)

theorem two_pretransitive_large_order_dichotomy :
    ∀ᶠ w : ℕ in atTop, ∀ U : Subgroup (Perm (Fin w)), IsMultiplyPretransitive U (Fin w) 2 →
      Nat.card U ≤ largeOrbitOrderCutoff w ∨ alternatingGroup (Fin w) ≤ U := by
  filter_upwards [two_pretransitive_order_le_budget,
    exponent_le_largeOrbitOrderCutoff (primitive_order_block_budget_mul 1)] with w hw hcutoff
  intro U hU
  by_cases hAlt : alternatingGroup (Fin w) ≤ U
  · exact Or.inr hAlt
  · exact Or.inl ((hw U hU hAlt).trans hcutoff)

end Erdos1162
end M630

section M634
open Equiv Filter MulAction
open scoped BigOperators Pointwise

namespace Erdos1162

def UniformPrimitiveOrderBudget (q : ℕ → ℕ) : Prop :=
  ∀ (G X : Type) [Group G] [Finite G] [Finite X] [MulAction G X] [FaithfulSMul G X]
    [MulAction.IsPreprimitive G X], 2 ≤ Nat.card X →
    Nat.card G ≤ 2^(q (Nat.card X)) ∨
      (5 ≤ Nat.card X ∧ alternatingGroup (Fin (Nat.card X)) ≤
        numberedGroup G (Finite.equivFin X))

theorem uniform_primitive_order_budget_of_labelled {q : ℕ → ℕ}
    (h : ∀ w (U : Subgroup (Perm (Fin w))), MulAction.IsPreprimitive U (Fin w) →
      2 ≤ w → Nat.card U ≤ 2^(q w) ∨ (5 ≤ w ∧ alternatingGroup (Fin w) ≤ U)) :
    UniformPrimitiveOrderBudget q := by
  intro G X _ _ _ _ _ hprim hw
  let e := Finite.equivFin X
  rcases h _ (numberedGroup G e)
      ((isPreprimitive_numberedGroup_iff (e := e)).mpr hprim) hw with ho | ha
  · exact Or.inl ((Nat.card_congr (numberedGroupEquiv G e).toEquiv).le.trans ho)
  · exact Or.inr ha

theorem original_minimal_block_order_dichotomy {q : ℕ → ℕ}
    (h : UniformPrimitiveOrderBudget q) {A X : Type} [Group A] [Finite A]
    [Finite X] [MulAction A X] [IsPretransitive A X] {x : X}
    {B : Set X} (hB : IsMinimalBlock A x B) :
    Nat.card (inducedGroup (stabilizer A B) B) ≤ 2^(q (Nat.card B)) ∨
      (5 ≤ Nat.card B ∧ alternatingGroup (Fin (Nat.card B)) ≤
        numberedGroup (inducedGroup (stabilizer A B) B) (Finite.equivFin B)) := by
  let : IsPreprimitive (inducedGroup (stabilizer A B) B) B := hB.isPreprimitive_inducedGroup
  exact h (inducedGroup (stabilizer A B) B) B hB.two_le_card

theorem large_primitive_order_dichotomy_of_uniform {q : ℕ → ℕ}
    (hq : BlockOrderLogSublinear q) (h : UniformPrimitiveOrderBudget q) :
    LargePrimitiveOrderDichotomy := by
  filter_upwards [exponent_le_largeOrbitOrderCutoff hq,eventually_ge_atTop 2] with w hcost hw
  intro U hU
  let : IsPreprimitive U (Fin w) := hU
  let e := Finite.equivFin (Fin w)
  rcases h U (Fin w) (by simpa only [Nat.card_fin] using hw) with ho | ⟨_,ha⟩
  · exact Or.inl ((by simpa only [Nat.card_fin] using ho : Nat.card U ≤ 2^(q w)).trans hcost)
  · refine Or.inr (fun σ hσ => ?_)
    let τ := e.altCongrHom ⟨σ,hσ⟩
    obtain ⟨u,hu⟩ := ha τ.property
    change e.permCongrHom u.val = e.permCongrHom σ at hu
    exact (e.permCongrHom.injective hu) ▸ u.property

end Erdos1162
end M634

section M656
namespace Erdos1162

open Equiv Filter MulAction WreathProduct
open scoped Pointwise

private theorem natural_alternating_rank_le_four {r : ℕ} (hr : 5 ≤ r) :
    Group.rank (alternatingGroup (Fin r)) ≤ 4 := by
  classical
  let : Nontrivial (Fin r) := Fin.nontrivial_iff_two_le.mpr (by omega)
  let x : Fin r := ⟨0,by omega⟩
  let g := finRotate r
  let t := Equiv.swap x (g x)
  have hgen : Subgroup.closure ({g,t} : Set (Perm (Fin r))) = ⊤ :=
    Equiv.Perm.closure_cycle_adjacent_swap (isCycle_finRotate_of_le (by omega))
      (support_finRotate_of_le (by omega)) x
  have hs : Group.rank (Perm (Fin r)) ≤ 2 := by
    have h := Group.rank_le (S := {g,t}) (by simpa using hgen)
    exact h.trans ((Finset.card_insert_le ..).trans (by simp))
  have h := (alternatingGroup (Fin r)).rank_le_index_mul_rank
  rw [alternatingGroup.index_eq_two] at h
  omega

theorem alternating_wreath_sign_kernel_rank_le {A P M Q I : Type}
    [Group A] [Finite A] [Group P] [Group M] [Group Q] [MulAction Q I] [Finite I]
    (ρ : A →* WreathProduct P Q I) (hρ : Function.Injective ρ)
    (hfull : WreathProduct.SurjectiveOnBlockStabilizers ρ) (φ : P →* M) {r : ℕ} (hr : 5 ≤ r)
    (eK : φ.ker ≃* alternatingGroup (Fin r)) :
    Group.rank ((WreathProduct.map φ).comp ρ).ker ≤ 8*(Nat.log 2 (Nat.card I+1)+1) := by
  classical
  let S := alternatingGroup (Fin r)
  let : IsSimpleGroup S := alternatingGroup.isSimpleGroup (by simpa only [Nat.card_fin] using hr)
  let : IsCenterless S := ⟨alternatingGroup.center_eq_bot (by rw [Nat.card_fin]; omega)⟩
  let : Group.IsPerfect S := by
    rcases Subgroup.Normal.eq_bot_or_eq_top (H := commutator S) with h | h
    · exfalso
      obtain ⟨a,ha⟩ := exists_ne (1 : S)
      exact ha (IsCenterless.eq_one_of_forall_commute fun b =>
        ((commutator_eq_bot_iff _).mp h).is_comm.comm a b)
    · exact ⟨h⟩
  let K : DirectPowerDecomposition φ.ker := {
    n := 1, n_pos := by decide, T := S
    equiv := eK.trans (MulEquiv.piUnique (fun _ : Fin 1 => ↥S)).symm }
  obtain ⟨t,⟨e⟩⟩ := compression_kernel_simple_power ρ hρ hfull φ K
  let f (g : ((WreathProduct.map φ).comp ρ).ker) (i : I) := eK (WreathProduct.kernelCoordinate ρ φ i g)
  have hf : Function.Injective f := by
    intro g h he
    apply WreathProduct.pi_kernelCoordinate_injective hρ φ
    funext i
    exact eK.injective (congrFun he i)
  have hc := Nat.card_le_card_of_injective f hf
  rw [Nat.card_congr e.toEquiv,Nat.card_fun,Nat.card_fin,Nat.card_fun] at hc
  have ht : t ≤ Nat.card I :=
    (Nat.pow_le_pow_iff_right (show 1 < Nat.card S from Finite.one_lt_card)).mp hc
  rw [Group.rank_congr e]
  apply (rank_perfect_power_le (ι := Fin t) (S := S)).trans
  rw [Nat.card_fin]
  exact Nat.mul_le_mul (Nat.mul_le_mul_left 2 (natural_alternating_rank_le_four hr))
    (Nat.add_le_add_right (Nat.log_mono_right (Nat.add_le_add_right ht 1)) 1)

private theorem sign_wreath_rank_le_top_add_degree {B Q I M : Type}
    [Group B] [Group Q] [Group M] [MulAction Q I] [Finite I] [Finite B] [Finite Q] [Finite M]
    (ρ : B →* WreathProduct M Q I) (hρ : Function.Injective ρ)
    (ht : Function.Surjective (rightHom.comp ρ)) (hM : Nat.card M ≤ 2) :
    Group.rank B ≤ Group.rank Q + Nat.card I := by
  let f := rightHom.comp ρ
  let g (x : f.ker) := (ρ x.val).left
  have hg : Function.Injective g := by
    intro x y he
    apply Subtype.ext
    apply hρ
    have hx : (ρ x.val).right = 1 := x.property
    have hy : (ρ y.val).right = 1 := y.property
    exact SemidirectProduct.ext he (hx.trans hy.symm)
  have hc := Nat.card_le_card_of_injective g hg
  rw [Nat.card_fun] at hc
  have hK := hc.trans (Nat.pow_le_pow_left hM (Nat.card I))
  have hK' : Group.rank f.ker ≤ Nat.card I :=
    (rank_le_natLog_card f.ker).trans ((Nat.log_mono_right hK).trans_eq (Nat.log_pow (by decide) _))
  have he : Group.rank f.range = Group.rank Q := by
    rw [Group.rank_congr (MulEquiv.subgroupCongr (MonoidHom.range_eq_top.mpr ht)),
      Group.rank_congr (Subgroup.topEquiv (G := Q))]
  have hr := rank_le_rank_ker_add_rank_range f
  rw [he] at hr
  exact hr.trans (by omega)

private theorem alternating_log_rank_eventually {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ w : ℕ in atTop, ((8*(Nat.log 2 (w+1)+1):ℕ):ℝ) ≤ ε*w := by
  have hs : Tendsto (fun w : ℕ => w+1) atTop atTop := by
    apply tendsto_atTop.mpr
    intro N
    exact (eventually_ge_atTop N).mono fun _ h => by omega
  filter_upwards [hs.eventually (primitive_order_block_budget (ε/16) (by positivity)),
    eventually_ge_atTop (1 : ℕ)] with w hq hw
  let l := Nat.log 2 (w+1)+1
  rw [Nat.cast_mul]
  change (8:ℝ)*(l:ℝ) ≤ ε*w
  have hl : l ≤ primitiveOrderBudget (w+1) := by
    unfold primitiveOrderBudget
    change l ≤ 4*l^2*2^(Nat.log 2 (w+1)/2)
    have h₁ : l ≤ l^2 := by nlinarith only [Nat.mul_le_mul_left l (show 1 ≤ l from Nat.succ_pos (Nat.log 2 (w+1)))]
    exact h₁.trans ((le_mul_of_one_le_left (by positivity) (by decide)).trans
      (le_mul_of_one_le_right (by positivity) (Nat.one_le_pow _ _ (by decide))))
  have hcost : (l:ℝ) ≤ (primitiveOrderBudget (w+1):ℝ)*(l:ℝ) :=
    (by exact_mod_cast hl : (l:ℝ) ≤ primitiveOrderBudget (w+1)).trans
      (le_mul_of_one_le_right (Nat.cast_nonneg _) (by exact_mod_cast (Nat.succ_pos _)))
  have hh : (l:ℝ) ≤ ε/16*((w:ℝ)+1) := hcost.trans (by simpa only [l,Nat.cast_add,Nat.cast_one] using hq)
  have hw' : (1:ℝ) ≤ w := by exact_mod_cast hw
  nlinarith only [hh,mul_le_mul_of_nonneg_left hw' hε.le]

theorem natural_alternating_block_rank_increment_of_commutative_layers
    (hComm : BoundedCommutativeWreathRankIncrement) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ w : ℕ in atTop, ∀ (U : Subgroup (Perm (Fin w))) [IsPretransitive U (Fin w)]
      {x : Fin w} {B : Set (Fin w)} (hB : IsMinimalBlock U x B),
      5 ≤ Nat.card B → alternatingGroup (Fin (Nat.card B)) ≤ hB.finBaseGroup →
        (Group.rank U:ℝ) ≤ Group.rank (MulAction.toPermHom U (blockSystem U B)).range + ε*w := by
  classical
  obtain ⟨S,hS⟩ := eventually_atTop.mp
    (bounded_wreath_rank_increment_of_commutative_layers hComm 2 (ε/2) (by positivity))
  filter_upwards [alternating_log_rank_eventually (show 0 < ε/2 by positivity),
    eventually_ge_atTop ⌈(S:ℝ)/(ε/2)⌉₊] with w hlog hw
  intro U _ x B hB hr hAlt
  let r := Nat.card B
  let s := Nat.card (blockSystem U B)
  let P := hB.finBaseGroup
  let Q := hB.finTopGroup
  let φ := naturalAlternatingSign P.subtype
  let M := (Perm.sign.comp P.subtype).range
  have hM : Nat.card M ≤ 2 := naturalAlternatingSign_card_le_two P.subtype
  have hφ : Function.Surjective φ := MonoidHom.rangeRestrict_surjective _
  have hp : alternatingGroup (Fin r) ≤ P.subtype.range := by simpa only [Subgroup.range_subtype] using hAlt
  let k := naturalAlternatingSignKerEquiv P.subtype P.subtype_injective hp
  obtain ⟨L,hTop,hFull,_,_,hRank⟩ := hB.exists_locallyFull_fin_wreath_chart
  let ρ := L.subtype
  let f := (WreathProduct.map φ).comp ρ
  have htop : Function.Surjective (rightHom.comp ρ) := by
    intro q
    have hq : q ∈ L.map rightHom := hTop ▸ Subgroup.mem_top q
    obtain ⟨z,hz,he⟩ := hq
    exact ⟨⟨z,hz⟩,he⟩
  have ht : Function.Surjective (rightHom.comp f.range.subtype) := by
    intro q
    obtain ⟨z,hz⟩ := htop q
    exact ⟨f.rangeRestrict z,hz⟩
  have hfull : WreathProduct.SurjectiveOnBlockStabilizers f.range.subtype :=
    (hFull.map_comp hφ).range_subtype
  have hK := alternating_wreath_sign_kernel_rank_le ρ Subtype.val_injective hFull φ hr k
  have hsw : s ≤ w := by simpa only [Nat.card_fin] using hB.card_blockSystem_lt_card.le
  have hle : (Group.rank f.ker:ℝ) ≤ ε/2*w := by
    apply le_trans _ hlog
    have h' : Group.rank f.ker ≤ 8*(Nat.log 2 (w+1)+1) := by
      have hc : Group.rank f.ker ≤ 8*(Nat.log 2 (s+1)+1) := by
        simpa only [f,Nat.card_fin,s] using hK
      exact hc.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right
        (Nat.log_mono_right (Nat.add_le_add_right hsw 1)) 1))
    exact_mod_cast h'
  have hsign : (Group.rank f.range:ℝ) ≤ Group.rank Q+ε/2*w := by
    by_cases hs : S ≤ s
    · exact (hS s hs f.range M Q hB.finTopGroup_pretransitive hM f.range.subtype
        Subtype.val_injective ht hfull).trans
          (add_le_add le_rfl (mul_le_mul_of_nonneg_left (by exact_mod_cast hsw) (by positivity)))
    · have hb := sign_wreath_rank_le_top_add_degree f.range.subtype Subtype.val_injective ht hM
      have hs' : (s:ℝ) ≤ S := by exact_mod_cast (show s≤S by omega)
      have he : (S:ℝ)/(ε/2) ≤ w := (Nat.le_ceil _).trans (by exact_mod_cast hw)
      have hs'' := hs'.trans ((div_le_iff₀ (show 0 < ε/2 by positivity)).mp he)
      have hc : Group.rank f.range ≤ Group.rank Q+s := by simpa only [Nat.card_fin] using hb
      have hcr : (Group.rank f.range:ℝ) ≤ Group.rank Q+(s:ℝ) := by exact_mod_cast hc
      exact hcr.trans (add_le_add le_rfl (by linarith only [hs'']))
  have hRankTop : Group.rank Q = Group.rank (MulAction.toPermHom U (blockSystem U B)).range :=
    (Group.rank_congr (numberedGroupEquiv (inducedGroup U (blockSystem U B))
      (Finite.equivFin (blockSystem U B)))).symm
  have hrL : (Group.rank L:ℝ) ≤ (Group.rank f.ker:ℝ)+Group.rank f.range := by
    exact_mod_cast rank_le_rank_ker_add_rank_range f
  rw [hRank] at hrL
  rw [← hRankTop]
  linarith only [hrL,hle,hsign]

end Erdos1162
end M656

section M659
namespace Erdos1162

open WreathProduct MulAction

section Wreath

variable {P T Q I A : Type} [Group P] [Group T] [Group Q] [MulAction Q I]

variable [Group A] [IsPretransitive Q I]

theorem compression_kernelCoordinate_surjective_of_nontrivial
    (ρ : A →* WreathProduct P Q I) (hρ : Function.Injective ρ)
    (ht : Function.Surjective (fun a : A => (ρ a).right))
    (hfull : WreathProduct.SurjectiveOnBlockStabilizers ρ)
    (φ : P →* T) [IsSimpleGroup φ.ker] [Nontrivial ((WreathProduct.map φ).comp ρ).ker] (j : I) :
    Function.Surjective (WreathProduct.kernelCoordinate ρ φ j) := by
  classical
  let E := ((WreathProduct.map φ).comp ρ).ker
  let p := WreathProduct.kernelCoordinate ρ φ
  obtain ⟨k,hk⟩ := exists_ne (1 : E)
  have hc : ∃ i, p i k ≠ 1 := by
    by_contra! h
    apply hk
    apply pi_kernelCoordinate_injective hρ φ
    funext i
    change p i k = p i 1
    rw [h i,map_one]
  obtain ⟨i,hi⟩ := hc
  have hs (i : I) : (p i).range = ⊥ ∨ (p i).range = ⊤ := by
    let : (p i).range.Normal := hfull.normal_range_kernelCoordinate φ i
    exact Subgroup.Normal.eq_bot_or_eq_top _
  have hpi : Function.Surjective (p i) := by
    apply MonoidHom.range_eq_top.mp
    refine (hs i).resolve_left (fun h => hi ?_)
    exact Subgroup.mem_bot.mp (h ▸ (show p i k ∈ (p i).range from ⟨k,rfl⟩))
  obtain ⟨q,hq⟩ := MulAction.exists_smul_eq Q i j
  obtain ⟨a,ha⟩ := ht q
  change (ρ a).right = q at ha
  have ha' : (ρ a).right • i = j := by rw [ha,hq]
  intro c
  let d : φ.ker := ⟨((ρ a).left j)⁻¹*c.val*(ρ a).left j,by
    change φ (((ρ a).left j)⁻¹*c.val*(ρ a).left j) = 1
    simp [show φ c.val = 1 from c.property]⟩
  obtain ⟨z,hz⟩ := hpi d
  let e : E :=
    ⟨a*z.val*a⁻¹,((WreathProduct.map φ).comp ρ).normal_ker.conj_mem z.val z.property a⟩
  refine ⟨e,?_⟩
  apply Subtype.ext
  change (ρ (a*z.val*a⁻¹)).left j = c.val
  rw [map_mul,map_mul,map_inv,← ha']
  have hzright := (mem_ker_map_comp.mp z.property).1
  rw [conj_left_smul _ hzright i,ha']
  have he : (ρ z.val).left i = d.val := congrArg Subtype.val hz
  rw [he]
  dsimp only [d]
  group

theorem wreath_sign_kernel_full_subdirect
    (φ : P →* T) {S : Type} [Group S] [IsSimpleGroup S]
    (eK : φ.ker ≃* S) (H : Subgroup (WreathProduct P Q I))
    (ht : Function.Surjective (fun a : H => a.val.right))
    (hfull : WreathProduct.SurjectiveOnBlockStabilizers H.subtype)
    (hK : subgroupKernelRestriction (WreathProduct.map φ) H ≠ ⊥) :
    IsFullSubdirect ((subgroupKernelRestriction (WreathProduct.map φ) H).map
      ((wreath_base_kernel_equiv φ).trans (MulEquiv.piCongrRight (fun _ : I => eK))).toMonoidHom) := by
  let ρ := H.subtype
  let E := ((WreathProduct.map φ).comp ρ).ker
  have ne : Nontrivial E := by
    obtain ⟨x,hne⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp hK
    refine ⟨⟨1,⟨⟨x.val.val,x.property⟩,x.val.property⟩,?_⟩⟩
    intro he
    exact hne (Subtype.ext (Subtype.ext (congrArg (fun y : E => y.val.val) he.symm)))
  let : Nontrivial E := ne
  let : IsSimpleGroup φ.ker := eK.isSimpleGroup
  intro i y
  obtain ⟨k,hk⟩ := compression_kernelCoordinate_surjective_of_nontrivial ρ Subtype.val_injective
    ht hfull φ i (eK.symm y)
  let z : (WreathProduct.map (Q := Q) (I := I) φ).ker := ⟨k.val.val,k.property⟩
  have hz : z ∈ subgroupKernelRestriction (WreathProduct.map φ) H := k.val.property
  let e := (wreath_base_kernel_equiv (Q := Q) (I := I) φ).trans (MulEquiv.piCongrRight (fun _ : I => eK))
  refine ⟨⟨e z,⟨z,hz,rfl⟩⟩,?_⟩
  change eK (WreathProduct.kernelCoordinate ρ φ i k) = y
  rw [hk,MulEquiv.apply_symm_apply]

end Wreath

end Erdos1162
end M659

section M660
namespace Erdos1162

open Equiv MulAction WreathProduct

local instance {G Q : Type*} [Group G] [Group Q] [Finite G] [Finite Q] : Finite (G →* Q) :=
  Finite.of_injective (fun f : G →* Q => (f : G → Q)) DFunLike.coe_injective

private theorem hom_census_le_rank_power {G Q : Type*} [Group G] [Finite G] [Group Q] [Finite Q] :
    Nat.card (G →* Q) ≤ Nat.card Q ^ Group.rank G := by
  classical
  obtain ⟨S,hcard,hgen⟩ := Group.rank_spec G
  let restrict (f : G →* Q) (x : S) := f x
  have hi : Function.Injective restrict := fun _ _ h =>
    MonoidHom.eq_of_eqOn_dense hgen (fun x hx => congrFun h ⟨x,hx⟩)
  simpa only [Nat.card_fun,Nat.card_eq_fintype_card (α := ↥S),Fintype.card_coe,hcard] using
    Nat.card_le_card_of_injective restrict hi

theorem card_wreath_sections_le {P T Q I : Type} [Group P] [Group T] [Group Q]
    [MulAction Q I] [Finite P] [Finite T] [Finite Q] [Finite I]
    (φ : P →* T) (L : Subgroup (WreathProduct T Q I)) (i₀ : I)
    (htrans : ∀ i : I, ∃ z : L, z.val.right • i₀ = i) :
    Nat.card {f : L →* WreathProduct P Q I //
        (WreathProduct.map φ).comp f = L.subtype} ≤
      Nat.card P ^ (Nat.card I + Nat.log 2 (Nat.card L)) := by
  classical
  let W := WreathProduct P Q I
  let B := {f : L →* W // (WreathProduct.map φ).comp f = L.subtype}
  let : MulAction L I := MulAction.compHom I (rightHom.comp L.subtype)
  let H := stabilizer L i₀
  let t (i : I) : L := (htrans i).choose
  have ht (i : I) : t i • i₀ = i := (htrans i).choose_spec
  have hright (f : B) (z : L) : (f.val z).right = z.val.right :=
    congrArg (fun a : WreathProduct T Q I => a.right)
      (DFunLike.congr_fun f.property z)
  have hsmul (f : B) (z : L) (i : I) : (f.val z).right • i = z • i := by
    rw [hright]
    rfl
  let α (f : B) : H →* P := {
    toFun := fun z => (f.val z.val).left i₀
    map_one' := by simp
    map_mul' := fun x y => by
      have hx : x.val • i₀ = i₀ := mem_stabilizer_iff.mp x.property
      have hi : (f.val x.val).right⁻¹ • i₀ = i₀ := by
        rw [← hsmul f x.val i₀] at hx
        exact inv_smul_eq_iff.mpr hx.symm
      change (f.val (x.val*y.val)).left i₀ = _
      rw [map_mul,mul_left_apply,hi] }
  let τ (f : B) (i : I) := (f.val (t i)).left i
  let d (z : L) (i : I) : H :=
    ⟨(t (z • i))⁻¹*z*t i,mem_stabilizer_iff.mpr (by
      simp only [mul_smul,ht]
      exact inv_smul_eq_iff.mpr (ht _).symm)⟩
  have hcoord (f : B) (z : L) (i : I) :
      (f.val z).left (z • i) = τ f (z • i)*α f (d z i)*(τ f i)⁻¹ := by
    have hd : (d z i).val • i₀ = i₀ := mem_stabilizer_iff.mp (d z i).property
    have hzd : t (z • i)*(d z i).val*(t i)⁻¹ = z := by dsimp [d]; group
    have h₁ : (f.val (t (z • i))).right⁻¹ • (z • i) = i₀ := by
      exact inv_smul_eq_iff.mpr (by rw [hsmul,ht])
    have h₂ : (f.val (d z i).val).right⁻¹ • i₀ = i₀ := by
      rw [← hsmul f (d z i).val i₀] at hd
      exact inv_smul_eq_iff.mpr hd.symm
    have h₃ : (f.val (t i)).right • i₀ = i := by rw [hsmul,ht]
    calc
      _ = (f.val (t (z • i)*(d z i).val*(t i)⁻¹)).left (z • i) := by rw [hzd]
      _ = _ := by
        rw [map_mul,map_mul,map_inv,mul_left_apply,mul_left_apply,inv_left_apply,SemidirectProduct.mul_right]
        change (f.val (t (z • i))).left (z • i) *
            (f.val (d z i).val).left ((f.val (t (z • i))).right⁻¹ • (z • i)) *
            ((f.val (t i)).left ((f.val (t i)).right •
              (((f.val (t (z • i))).right*(f.val (d z i).val).right)⁻¹ • (z • i))))⁻¹ =
          (f.val (t (z • i))).left (z • i)*(f.val (d z i).val).left i₀*((f.val (t i)).left i)⁻¹
        rw [mul_inv_rev,mul_smul,h₁,h₂,h₃]
  let enc (f : B) := (τ f,α f)
  have hi : Function.Injective enc := by
    intro f g he
    have hτ : τ f = τ g := congrArg Prod.fst he
    have hα : α f = α g := congrArg Prod.snd he
    apply Subtype.ext
    apply MonoidHom.ext
    intro z
    apply WreathProduct.ext
    · intro y
      let i := z⁻¹ • y
      have hy : z • i = y := smul_inv_smul z y
      rw [← hy]
      rw [hcoord f z i,hcoord g z i,hτ,hα]
    · rw [hright,hright]
  apply (Nat.card_le_card_of_injective enc hi).trans
  rw [Nat.card_prod,Nat.card_fun]
  have hH := H.card_le_card_group
  have hr := (rank_le_natLog_card H).trans (Nat.log_mono_right hH)
  rw [pow_add]
  apply Nat.mul_le_mul_left
  exact hom_census_le_rank_power.trans (Nat.pow_le_pow_right Nat.card_pos hr)

theorem card_trivial_wreath_preimages_le {P T Q I : Type} [Group P] [Group T] [Group Q]
    [MulAction Q I] [Finite P] [Finite T] [Finite Q] [Finite I]
    (φ : P →* T) (L : Subgroup (WreathProduct T Q I)) (i₀ : I)
    (htrans : ∀ i : I, ∃ z : L, z.val.right • i₀ = i) :
    Nat.card {H : Subgroup (WreathProduct P Q I) //
        H.map (WreathProduct.map φ) = L ∧ subgroupKernelRestriction (WreathProduct.map φ) H = ⊥} ≤
      Nat.card P ^ (Nat.card I + Nat.log 2 (Nat.card L)) := by
  classical
  let W := WreathProduct P Q I
  let π : W →* WreathProduct T Q I := WreathProduct.map φ
  let X := {H : Subgroup W // H.map π = L ∧ subgroupKernelRestriction π H = ⊥}
  let q (H : X) : H.val →* L :=
    (π.comp H.val.subtype).codRestrict L (fun a => by
      change π a.val ∈ L
      have ha : π a.val ∈ H.val.map π := ⟨a.val,a.property,rfl⟩
      exact (Iff.of_eq (congrArg (fun B => π a.val ∈ B) H.property.1)).mp ha)
  have hq (H : X) : Function.Bijective (q H) := by
    constructor
    · apply (q H).ker_eq_bot_iff.mp
      apply le_antisymm _ bot_le
      intro x hx
      apply Subgroup.mem_bot.mpr
      have hx' : π x.val = 1 := congrArg Subtype.val (MonoidHom.mem_ker.mp hx)
      let z : π.ker := ⟨x.val,hx'⟩
      have hz : z ∈ subgroupKernelRestriction π H.val := x.property
      rw [H.property.2] at hz
      have he : z = 1 := Subgroup.mem_bot.mp hz
      exact Subtype.ext (congrArg (fun k : π.ker => k.val) he)
    · intro y
      have hy : y.val ∈ H.val.map π := H.property.1.symm ▸ y.property
      obtain ⟨x,hx,he⟩ := hy
      exact ⟨⟨x,hx⟩,Subtype.ext he⟩
  let e (H : X) := MulEquiv.ofBijective (q H) (hq H)
  let f (H : X) : L →* W := H.val.subtype.comp (e H).symm.toMonoidHom
  have hf (H : X) : π.comp (f H) = L.subtype := by
    apply MonoidHom.ext
    intro y
    exact congrArg Subtype.val ((e H).apply_symm_apply y)
  have hrange (H : X) : (f H).range = H.val := by
    rw [MonoidHom.range_comp,MonoidHom.range_eq_top.mpr (e H).symm.surjective,Subgroup.map_top,
      Subgroup.range_subtype]
  let code (H : X) : {f : L →* W // π.comp f = L.subtype} := ⟨f H,hf H⟩
  have hi : Function.Injective code := fun H H' he => Subtype.ext
    ((hrange H).symm.trans ((congrArg (fun y : {f : L →* W // π.comp f = L.subtype} => y.val.range) he).trans
      (hrange H')))
  exact (Nat.card_le_card_of_injective code hi).trans (card_wreath_sections_le φ L i₀ htrans)

end Erdos1162
end M660

section M702
open Filter

namespace Erdos1162

set_option maxHeartbeats 1000000 in

theorem card_even_noncanonical_profile_product_le {R : ℕ} (p : ↥(profileFiber R false)) :
    (Nat.card (NoncanonicalProfileProduct p) : ℝ) ≤
      4 * exceptionalIncidenceSum R (p.val.1.1.1.1+p.val.1.2) := by
  classical
  let f := evenCriticalBinaryQuotient p
  let κ := evenCriticalKernelEquiv p
  let e := evenCriticalQuotientChart p
  let q := evenCriticalQuadratics p
  let encode (J : NoncanonicalProfileProduct p) : fullNoncanonicalSubgroups f e := by
    let U := AddSubgroup.toZModSubmodule 2 (AddSubgroup.toSubgroup.symm (J.val.map f))
    have hU : J.val.map f = U.toAddSubgroup.toSubgroup := by
      dsimp only [U]
      rw [AddSubgroup.toZModSubmodule_toAddSubgroup, AddSubgroup.toSubgroup.apply_symm_apply]
    refine ⟨J.val, ?_, U, hU, evenCriticalBinaryImage_full p J.val J.property.1 U hU⟩
    rw [evenCriticalBinaryQuotient_ker p]
    exact J.property.2
  have hinj : Function.Injective encode := fun _ _ h => Subtype.ext
    (congrArg (fun v : fullNoncanonicalSubgroups f e => v.val) h)
  have hsq (g : ProfileActionProduct p) : binaryQuadraticSquareCoordinate f κ g =
      fun i => q i ((e (f g).toAdd).2 i) := by
    apply Multiplicative.ofAdd.injective
    apply κ.injective
    change κ (κ.symm ⟨g^2, binaryQuadraticSquare_mem_ker f g⟩) = κ (Multiplicative.ofAdd _)
    rw [κ.apply_symm_apply]
    exact Subtype.ext (evenCriticalKernelEquiv_square p g).symm
  have hphys : (Nat.card (fullNoncanonicalSubgroups f e) : ℝ) ≤ weightedIncidenceSum e q := by
    exact card_fullNoncanonicalBinarySubgroup_le (ι := EvenQuadraticBlock p) f κ e q hsq
  have hcount := weightedIncidenceSum_le_exceptionalIncidenceSum e q
    (fun i => profile_quadratic_block_two_le_rank i.val.1 i.property) (evenCriticalQuadratics_fibre_bound p)
  rw [← Nat.card_eq_fintype_card, card_evenQuadraticBlock] at hcount
  have hencode : (Nat.card (NoncanonicalProfileProduct p) : ℝ) ≤
      Nat.card (fullNoncanonicalSubgroups f e) := by
    exact_mod_cast Nat.card_le_card_of_injective encode hinj
  exact hencode.trans (hphys.trans hcount)

theorem evenCriticalPhysicalIncidenceBound : EvenCriticalPhysicalIncidenceBound :=
  ⟨4, by norm_num, fun _ p => card_even_noncanonical_profile_product_le p⟩

theorem even_noncanonical_realized_profile_tail :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ R : ℕ in atTop,
      subgroupFamilyRatio (2*R) (fun H => HasRealizedCriticalProfile (2*R) H ∧
        H ∉ Set.range (configurationEmbedding (2*R))) ≤ K*(2:ℝ)^(-(1/64:ℝ)*R) :=
  even_realized_critical_noncanonical_tail evenCriticalPhysicalIncidenceBound

theorem even_noncanonical_realized_profile_polynomial (k : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop, Even n →
      subgroupFamilyRatio n (fun H => HasRealizedCriticalProfile n H ∧
        H ∉ Set.range (configurationEmbedding n)) ≤ K/((n+1:ℕ):ℝ)^k := by
  obtain ⟨C,hC,hTail⟩ := even_noncanonical_realized_profile_tail
  refine ⟨C*(2:ℝ)^(2*k), by positivity, ?_⟩
  have ht : Tendsto (fun n : ℕ => n/2) atTop atTop := by
    refine tendsto_atTop.2 fun b => ?_
    filter_upwards [eventually_ge_atTop (2*b)] with n hn
    change b ≤ n/2
    omega
  filter_upwards [ht.eventually hTail, ht.eventually
    (eventually_shifted_pow_le_mul_two_rpow 1 k (show (0:ℝ) < 1/64 by norm_num))]
    with n hcount hpoly
  intro hn
  let a := n/2
  have hn' : 2*a = n := by obtain ⟨d,hd⟩ := hn; dsimp [a]; omega
  have hratio : subgroupFamilyRatio n (fun H => HasRealizedCriticalProfile n H ∧
      H ∉ Set.range (configurationEmbedding n)) ≤ C*(2:ℝ)^(-(1/64:ℝ)*a) := by
    change subgroupFamilyRatio (2*a) (fun H => HasRealizedCriticalProfile (2*a) H ∧
      H ∉ Set.range (configurationEmbedding (2*a))) ≤ C*(2:ℝ)^(-(1/64:ℝ)*a) at hcount
    let Q (m : ℕ) := subgroupFamilyRatio m (fun H => HasRealizedCriticalProfile m H ∧
      H ∉ Set.range (configurationEmbedding m))
    change Q n ≤ _
    exact (congrArg Q hn').symm.trans_le hcount
  have hpower : ((n+1:ℕ):ℝ)^k ≤ (2:ℝ)^k*((a+1:ℕ):ℝ)^k := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast
      (show n+1 ≤ 2*(a+1) by omega)) k
  have hpoly' : ((a+1:ℕ):ℝ)^k*(2:ℝ)^(-(1/64:ℝ)*a) ≤
      ((1+1:ℕ):ℝ)^k*(2:ℝ)^(-((1/64:ℝ)/2)*a) := by
    have h : ((a+1:ℕ):ℝ)^k*(2:ℝ)^(-(1/64:ℝ)*a) ≤
        ((1+1:ℕ):ℝ)^k*(2:ℝ)^((1/64:ℝ)*a/2)*(2:ℝ)^(-(1/64:ℝ)*a) :=
      mul_le_mul_of_nonneg_right hpoly (by positivity)
    rwa [mul_assoc,← Real.rpow_add (by norm_num),
      show (1/64:ℝ)*a/2+-(1/64:ℝ)*a = -((1/64:ℝ)/2)*a by ring] at h
  have hhalf : (2:ℝ)^(-((1/64:ℝ)/2)*a) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
      (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (Nat.cast_nonneg _))
  have hp : ((a+1:ℕ):ℝ)^k*(2:ℝ)^(-(1/64:ℝ)*a) ≤ (2:ℝ)^k :=
    hpoly'.trans (mul_le_of_le_one_right (by positivity) hhalf)
  apply (le_div_iff₀ (by positivity)).mpr
  calc
    _ ≤ (C*(2:ℝ)^(-(1/64:ℝ)*a))*((2:ℝ)^k*((a+1:ℕ):ℝ)^k) :=
      mul_le_mul hratio hpower (by positivity) (by positivity)
    _ = C*(2:ℝ)^k*(((a+1:ℕ):ℝ)^k*(2:ℝ)^(-(1/64:ℝ)*a)) := by ring
    _ ≤ C*(2:ℝ)^k*(2:ℝ)^k := mul_le_mul_of_nonneg_left hp (by positivity)
    _ = _ := by rw [two_mul, pow_add, mul_assoc]

end Erdos1162
end M702

section M706
open Equiv

namespace Erdos1162

def HasEvenCriticalOrbitCover {n : ℕ} (H : Subgroup (Perm (Fin n))) : Prop :=
  ∀ x : Fin n, ∃ (i : Fin 6) (u : Fin (profileOrbitDegree i) ↪ Fin n),
    i.val < 4 ∧ x ∈ Set.range u ∧ InducesLocalAction H u (profileBlock i).group

theorem HasEvenCriticalOrbitCover.hasOrbitCharts {n : ℕ} {H : Subgroup (Perm (Fin n))}
    (h : HasEvenCriticalOrbitCover H) : HasEvenCriticalOrbitCharts H := by
  let π := MulAction.orbitRel H (Fin n)
  change ∀ o : Quotient π, ∃ (i : Fin 6) (e : Fin (profileOrbitDegree i) ≃ OrbitBlock π o),
    i.val < 4 ∧ IsOrbitChart H (profileBlock i).group (fun x => (e x).val)
  intro o
  refine Quotient.inductionOn o ?_
  intro x
  obtain ⟨i, u, hi, ⟨a, rfl⟩, hu⟩ := h x
  let j (b : Fin (profileOrbitDegree i)) : OrbitBlock π (Quotient.mk π (u a)) := ⟨u b, by
    obtain ⟨p, hp⟩ := (profileBlock i).transitive a b
    obtain ⟨g, hg, hgu⟩ := hu.2 p
    apply Quotient.sound
    exact ⟨⟨g, hg⟩, (hgu a).trans (congrArg u hp)⟩⟩
  have hj : Function.Bijective j := by
    constructor
    · intro b c hbc
      exact u.injective (congrArg Subtype.val hbc)
    · intro y
      obtain ⟨g, hg⟩ := Quotient.exact y.property
      obtain ⟨p, hp⟩ := hu.1 g.val g.property
      exact ⟨p.val a, Subtype.ext ((hp a).symm.trans hg)⟩
  refine ⟨i, Equiv.ofBijective j hj, hi, ⟨u.injective, ?_, ?_⟩⟩
  · intro g
    exact hu.1 g.val g.property
  · intro p
    obtain ⟨g, hg, hgu⟩ := hu.2 p
    exact ⟨⟨g, hg⟩, hgu⟩

end Erdos1162
end M706

section M730
namespace Erdos1162

variable {R : ℕ}

abbrev EvenCriticalFreeCoordinates (p : ↥(profileFiber R false)) :=
  ∀ i : EvenFreeBlock p, Fin (profileOrbitRank i.val.1) → ZMod 2

abbrev EvenCriticalQuadraticCoordinates (p : ↥(profileFiber R false)) :=
  ∀ i : EvenQuadraticBlock p, Fin (profileOrbitRank i.val.1) → ZMod 2

def mixedEvenCriticalCoordinateSplit (R a : ℕ) :
    (Fin (R+a) → ZMod 2) ≃ₗ[ZMod 2] ((Fin R → ZMod 2) × (Fin a → ZMod 2)) where
  toEquiv := (Equiv.arrowCongr finSumFinEquiv.symm (Equiv.refl _)).trans
    (Equiv.sumPiEquivProdPi (fun _ : Fin R ⊕ Fin a => ZMod 2))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

noncomputable def mixedEvenCriticalBinaryQuotient (p : ↥(profileFiber R false)) (a : ℕ) :
    ProfileActionProduct p × CyclicFourPower a →* Multiplicative (Fin (R+a) → ZMod 2) :=
  let pack : (Multiplicative (Fin R → ZMod 2) × Multiplicative (Fin a → ZMod 2)) →*
      Multiplicative ((Fin R → ZMod 2) × (Fin a → ZMod 2)) :=
    { toFun := fun z => Multiplicative.ofAdd (z.1.toAdd, z.2.toAdd)
      map_one' := rfl
      map_mul' _ _ := rfl }
  (AddMonoidHom.toMultiplicative (mixedEvenCriticalCoordinateSplit R a).symm.toLinearMap.toAddMonoidHom).comp
    (pack.comp ((evenCriticalBinaryQuotient p).prodMap (cyclicFourPacketParity a)))

theorem mixedEvenCriticalBinaryQuotient_mem_ker (p : ↥(profileFiber R false)) (a : ℕ)
    (g : ProfileActionProduct p × CyclicFourPower a) :
    g ∈ (mixedEvenCriticalBinaryQuotient p a).ker ↔
      g.1 ∈ (evenCriticalBinaryQuotient p).ker ∧ g.2 ∈ (cyclicFourPacketParity a).ker := by
  change (mixedEvenCriticalCoordinateSplit R a).symm
    ((evenCriticalBinaryQuotient p g.1).toAdd, (cyclicFourPacketParity a g.2).toAdd) = 0 ↔ _
  rw [← (mixedEvenCriticalCoordinateSplit R a).symm.map_zero,
    (mixedEvenCriticalCoordinateSplit R a).symm.injective.eq_iff]
  exact Prod.ext_iff

noncomputable def mixedEvenCriticalQuotientChart (p : ↥(profileFiber R false)) (a : ℕ) :
    (Fin (R+a) → ZMod 2) ≃ₗ[ZMod 2]
      ((EvenCriticalFreeCoordinates p × (Fin a → ZMod 2)) × EvenCriticalQuadraticCoordinates p) :=
  ((mixedEvenCriticalCoordinateSplit R a).trans
      ((evenCriticalQuotientChart p).prodCongr (LinearEquiv.refl (ZMod 2) _))).trans
    { toFun x := ((x.1.1, x.2), x.1.2)
      invFun x := ((x.1.1, x.2), x.1.2)
      left_inv _ := rfl
      right_inv _ := rfl
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }

@[simp] theorem mixedEvenCriticalQuotientChart_apply_quotient
    (p : ↥(profileFiber R false)) (a : ℕ) (g : ProfileActionProduct p × CyclicFourPower a) :
    mixedEvenCriticalQuotientChart p a (mixedEvenCriticalBinaryQuotient p a g).toAdd =
      (((evenCriticalQuotientChart p (evenCriticalBinaryQuotient p g.1).toAdd).1,
        (cyclicFourPacketParity a g.2).toAdd),
        (evenCriticalQuotientChart p (evenCriticalBinaryQuotient p g.1).toAdd).2) := by
  let x := ((evenCriticalBinaryQuotient p g.1).toAdd, (cyclicFourPacketParity a g.2).toAdd)
  exact congrArg (fun z => (((evenCriticalQuotientChart p z.1).1, z.2),
    (evenCriticalQuotientChart p z.1).2))
    ((mixedEvenCriticalCoordinateSplit R a).apply_symm_apply x)

noncomputable def mixedEvenCriticalKernelEquiv (p : ↥(profileFiber R false)) (a : ℕ) :
    Multiplicative (Fin a ⊕ EvenQuadraticBlock p → ZMod 2) ≃*
      (mixedEvenCriticalBinaryQuotient p a).ker where
  toFun b :=
    let u := evenCriticalKernelEquiv p (Multiplicative.ofAdd (fun i => b.toAdd (.inr i)))
    let v := cyclicFourPacketParityKernel a (Multiplicative.ofAdd (fun i => b.toAdd (.inl i)))
    ⟨(u.val, v.val), (mixedEvenCriticalBinaryQuotient_mem_ker p a _).mpr ⟨u.property, v.property⟩⟩
  invFun z :=
    let h := (mixedEvenCriticalBinaryQuotient_mem_ker p a z.val).mp z.property
    Multiplicative.ofAdd (Sum.elim ((cyclicFourPacketParityKernel a).symm ⟨z.val.2, h.2⟩).toAdd
      ((evenCriticalKernelEquiv p).symm ⟨z.val.1, h.1⟩).toAdd)
  left_inv b := by
    apply Multiplicative.toAdd.injective
    funext i
    cases i with
    | inl i =>
      change ((cyclicFourPacketParityKernel a).symm
        (cyclicFourPacketParityKernel a (Multiplicative.ofAdd (fun j => b.toAdd (.inl j))))).toAdd i = _
      rw [MulEquiv.symm_apply_apply]
      rfl
    | inr i =>
      change ((evenCriticalKernelEquiv p).symm
        (evenCriticalKernelEquiv p (Multiplicative.ofAdd (fun j => b.toAdd (.inr j))))).toAdd i = _
      rw [MulEquiv.symm_apply_apply]
      rfl
  right_inv z := by
    apply Subtype.ext
    apply Prod.ext
    · change (evenCriticalKernelEquiv p ((evenCriticalKernelEquiv p).symm
        ⟨z.val.1, ((mixedEvenCriticalBinaryQuotient_mem_ker p a z.val).mp z.property).1⟩)).val = _
      rw [MulEquiv.apply_symm_apply]
    · change (cyclicFourPacketParityKernel a ((cyclicFourPacketParityKernel a).symm
        ⟨z.val.2, ((mixedEvenCriticalBinaryQuotient_mem_ker p a z.val).mp z.property).2⟩)).val = _
      rw [MulEquiv.apply_symm_apply]
  map_mul' b c := by
    apply Subtype.ext
    apply Prod.ext
    · exact congrArg Subtype.val ((evenCriticalKernelEquiv p).map_mul
        (Multiplicative.ofAdd (fun i => b.toAdd (.inr i)))
        (Multiplicative.ofAdd (fun i => c.toAdd (.inr i))))
    · exact congrArg Subtype.val ((cyclicFourPacketParityKernel a).map_mul
        (Multiplicative.ofAdd (fun i => b.toAdd (.inl i)))
        (Multiplicative.ofAdd (fun i => c.toAdd (.inl i))))

theorem mixedEvenCriticalSquareCoordinate (p : ↥(profileFiber R false)) (a : ℕ)
    (g : ProfileActionProduct p × CyclicFourPower a) :
    binaryQuadraticSquareCoordinate (mixedEvenCriticalBinaryQuotient p a)
      (mixedEvenCriticalKernelEquiv p a) g =
      Sum.elim (fun i => (mixedEvenCriticalQuotientChart p a
        (mixedEvenCriticalBinaryQuotient p a g).toAdd).1.2 i)
        (fun i => evenCriticalQuadratics p i ((mixedEvenCriticalQuotientChart p a
          (mixedEvenCriticalBinaryQuotient p a g).toAdd).2 i)) := by
  apply Multiplicative.ofAdd.injective
  apply (mixedEvenCriticalKernelEquiv p a).injective
  change mixedEvenCriticalKernelEquiv p a ((mixedEvenCriticalKernelEquiv p a).symm _) = _
  rw [MulEquiv.apply_symm_apply]
  apply Subtype.ext
  rw [mixedEvenCriticalQuotientChart_apply_quotient]
  apply Prod.ext
  · exact (evenCriticalKernelEquiv_square p g.1).symm
  · exact (cyclicFourPacketParityKernel_parity a g.2).symm

theorem mixedEvenCriticalBinaryQuotient_surjective (p : ↥(profileFiber R false)) (a : ℕ) :
    Function.Surjective (mixedEvenCriticalBinaryQuotient p a) := by
  have h : Function.Surjective (evenCriticalBinaryQuotient p) := by
    intro b
    choose g hg using fun i : ProfileBlock false p.val =>
      (profileBlock i.1).quotient_surjective ((configurationQuotientEquiv p b) i)
    refine ⟨g, ?_⟩
    have he : profileProductQuotient p g = configurationQuotientEquiv p b := funext hg
    change (configurationQuotientEquiv p).symm (profileProductQuotient p g) = b
    rw [he, MulEquiv.symm_apply_apply]
  intro b
  let u := mixedEvenCriticalCoordinateSplit R a b.toAdd
  obtain ⟨g, hg⟩ := h (Multiplicative.ofAdd u.1)
  obtain ⟨v, hv⟩ := cyclicFourPacketParity_surjective a (Multiplicative.ofAdd u.2)
  refine ⟨(g,v), ?_⟩
  change Multiplicative.ofAdd ((mixedEvenCriticalCoordinateSplit R a).symm
    ((evenCriticalBinaryQuotient p g).toAdd, (cyclicFourPacketParity a v).toAdd)) = b
  rw [hg, hv]
  exact congrArg Multiplicative.ofAdd
    ((mixedEvenCriticalCoordinateSplit R a).symm_apply_apply b.toAdd)

private theorem evenCriticalLocalKernel_central (j : Fin 6) (h4 : j ≠ 4) :
    (profileBlock j).quotient.ker ≤ Subgroup.center (profileBlock j).group := by
  intro g hg
  by_cases h : j = 0 ∨ j = 3
  · rcases h with h | h
    · subst j
      exact dihedralBlockQuotient_ker_central hg
    · subst j
      exact extraspecialBlockQuotient_ker_central hg
  · rw [even_profile_block_kernel_eq_one j h h4 g hg]
    exact Subgroup.one_mem _

theorem mixedEvenCriticalBinaryQuotient_ker_central (p : ↥(profileFiber R false)) (a : ℕ) :
    (mixedEvenCriticalBinaryQuotient p a).ker ≤ Subgroup.center
      (ProfileActionProduct p × CyclicFourPower a) := by
  intro g hg
  have h := (mixedEvenCriticalBinaryQuotient_mem_ker p a g).mp hg
  apply Subgroup.mem_center_iff.mpr
  intro x
  apply Prod.ext
  · funext i
    have hi := (evenCriticalBinaryQuotient_mem_ker p g.1).mp h.1 i
    exact Subgroup.mem_center_iff.mp (evenCriticalLocalKernel_central i.1
      (evenProfileBlock_ne_four p i) hi) (x.1 i)
  · exact mul_comm x.2 g.2

def HasFullMixedEvenCriticalProjections (p : ↥(profileFiber R false)) (a : ℕ)
    (J : Subgroup (ProfileActionProduct p × CyclicFourPower a)) : Prop :=
  (∀ i : ProfileBlock false p.val, Function.Surjective (fun x : J => x.val.1 i)) ∧
  (∀ i : Fin a, Function.Surjective (fun x : J => x.val.2.toAdd i))

theorem mixedEvenCriticalBinaryImage_full (p : ↥(profileFiber R false)) (a : ℕ)
    (J : Subgroup (ProfileActionProduct p × CyclicFourPower a))
    (hJ : HasFullMixedEvenCriticalProjections p a J)
    (U : Submodule (ZMod 2) (Fin (R+a) → ZMod 2))
    (hU : J.map (mixedEvenCriticalBinaryQuotient p a) = U.toAddSubgroup.toSubgroup) :
    (∀ i : Fin a, Function.Surjective (fun u : U => (mixedEvenCriticalQuotientChart p a u.val).1.2 i)) ∧
    (∀ i : EvenQuadraticBlock p,
      Function.Surjective (fun u : U => (mixedEvenCriticalQuotientChart p a u.val).2 i)) := by
  let code (x : J) : U := ⟨(mixedEvenCriticalBinaryQuotient p a x.val).toAdd, by
    change mixedEvenCriticalBinaryQuotient p a x.val ∈ U.toAddSubgroup.toSubgroup
    rw [← hU]
    exact Subgroup.mem_map_of_mem _ x.property⟩
  constructor
  · intro i v
    obtain ⟨g, hg⟩ := ZMod.castHom_surjective (by decide : 2 ∣ 4) v
    obtain ⟨x, hx⟩ := hJ.2 i g
    refine ⟨code x, ?_⟩
    change (mixedEvenCriticalQuotientChart p a (mixedEvenCriticalBinaryQuotient p a x.val).toAdd).1.2 i = v
    rw [mixedEvenCriticalQuotientChart_apply_quotient]
    change (cyclicFourPacketParity a x.val.2).toAdd i = v
    change x.val.2.toAdd i = g at hx
    rw [cyclicFourPacketParity_apply, hx]
    exact hg
  · intro i v
    obtain ⟨g, hg⟩ := (profileBlock i.val.1).quotient_surjective (Multiplicative.ofAdd v)
    obtain ⟨x, hx⟩ := hJ.1 i.val g
    refine ⟨code x, ?_⟩
    change (mixedEvenCriticalQuotientChart p a (mixedEvenCriticalBinaryQuotient p a x.val).toAdd).2 i = v
    rw [mixedEvenCriticalQuotientChart_apply_quotient, evenCriticalQuotientChart_snd_apply]
    change configurationProjection p i.val (evenCriticalBinaryQuotient p x.val.1).toAdd = v
    change x.val.1 i.val = g at hx
    rw [evenCriticalBinaryQuotient_coordinate, hx, hg]
    rfl

end Erdos1162
end M730

section M764
open Equiv Filter
open scoped BigOperators

namespace Erdos1162

theorem local_action_cold_ratio_eventually {w v : ℕ} (hv : v ≤ w)
    (U : Subgroup (Perm (Fin w))) (V : Subgroup (Perm (Fin v)))
    (Cold : (b : ℕ) → Subgroup (Perm (Fin b)) → Prop)
    (D a : ℝ) (hD : 0 ≤ D) (ha : 0 ≤ a) (hgap : a+1/16 ≤ ((((w-v)/2:ℕ):ℝ)/4))
    (hcomp : ∀ (b : ℕ) (J : Subgroup (Perm (Fin b))), Cold b J →
      (Nat.card (OrbitQuotientMap J U):ℝ) ≤ D*(2:ℝ)^(a*b)*Nat.card (OrbitQuotientMap J V)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ b : ℕ in atTop,
      subgroupFamilyRatio (b+w) (fun H => ∃ u, ∃ hu : InducesLocalAction H u U,
        Cold b (inducedExterior u U ⟨H,hu⟩)) ≤
        K*(2:ℝ)^(-(1/64:ℝ)*b)*(fun n : ℕ => (Nat.card (Subgroup (Perm (Fin n))):ℝ) / subgroupCountBenchmark n) (b+v) := by
  classical
  obtain ⟨K,hK,hbudget⟩ := shifted_short_orbit_pointing_budget hv D a (1/32)
    hD ha (by norm_num) (by linarith only [hgap])
  refine ⟨K,hK,?_⟩
  filter_upwards [hbudget] with b hbudget
  let Short := {J : Subgroup (Perm (Fin b)) // Cold b J}
  let : Fintype Short := Fintype.ofFinite _
  let : Fintype (Subgroup (Perm (Fin b))) := SetLike.instFintype
  have htail : (∑ J : Short, (Nat.card (OrbitQuotientMap J.val V):ℝ)) ≤
      Nat.card (Subgroup (Perm (Fin (b+v)))) := by
    let e : Short ↪ Subgroup (Perm (Fin b)) := ⟨Subtype.val,Subtype.val_injective⟩
    have hall : (∑ J : Subgroup (Perm (Fin b)), (Nat.card (OrbitQuotientMap J V):ℝ)) ≤
        Nat.card (Subgroup (Perm (Fin (b+v)))) := by
      have h : (∑ J : Subgroup (Perm (Fin b)), Nat.card (OrbitQuotientMap J V)) ≤
          Nat.card (Subgroup (Perm (Fin (b+v)))) := by
        have hm := orbitQuotientMap_tail_le b v 0 0 V
        rw [show b+(0+1)*v = b+v by omega] at hm
        simpa only [pow_zero,zero_le,ite_true,one_mul] using hm
      exact_mod_cast h
    calc
      _ = ∑ J ∈ (Finset.univ : Finset Short).map e, (Nat.card (OrbitQuotientMap J V):ℝ) := by
        rw [Finset.sum_map]
        rfl
      _ ≤ _ := (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun _ _ _ => by positivity)).trans hall
  have htotal : (∑ J : Short, (Nat.card (OrbitQuotientMap J.val U):ℝ)) ≤
      D*(2:ℝ)^(a*b)*Nat.card (Subgroup (Perm (Fin (b+v)))) := by
    calc
      _ ≤ ∑ J : Short, D*(2:ℝ)^(a*b)*Nat.card (OrbitQuotientMap J.val V) :=
        Finset.sum_le_sum (fun J _ => hcomp b J.val J.property)
      _ = D*(2:ℝ)^(a*b)*∑ J : Short, (Nat.card (OrbitQuotientMap J.val V):ℝ) := by rw [Finset.mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left htail (by positivity)
  have hmark : (Nat.card {H : Subgroup (Perm (Fin (b+w))) // ∃ u, ∃ hu : InducesLocalAction H u U,
        Cold b (inducedExterior u U ⟨H,hu⟩)}:ℝ) ≤
      ((b+w).descFactorial w:ℝ)*(D*(2:ℝ)^(a*b)*Nat.card (Subgroup (Perm (Fin (b+v))))) := by
    have hpointed : (Nat.card {H : Subgroup (Perm (Fin (b+w))) // ∃ u, ∃ hu : InducesLocalAction H u U,
          Cold b (inducedExterior u U ⟨H,hu⟩)}:ℝ) ≤
        ((b+w).descFactorial w:ℝ)*∑ J : Short, (Nat.card (OrbitQuotientMap J.val U):ℝ) := by
      exact_mod_cast card_subgroups_with_local_action_over_le_sum b w U (Cold b)
    exact hpointed.trans (mul_le_mul_of_nonneg_left htotal (by positivity))
  rw [subgroupFamilyRatio]
  apply (div_le_div_of_nonneg_right hmark (subgroupCountBenchmark_pos _).le).trans
  simpa only [mul_assoc, show (1/32:ℝ)/2=1/64 by norm_num, subgroupFamilyRatio,
    Nat.card_subtype_true] using hbudget

end Erdos1162
end M764

section M804
open Equiv Filter MulAction
open scoped BigOperators IsMulCommutative

namespace Erdos1162

open scoped Pointwise

theorem eight_affine_soluble_original_block_forward_row {w : ℕ}
    (U : Subgroup (Perm (Fin w))) [IsPretransitive U (Fin w)]
    {x : Fin w} {B : Set (Fin w)} (hB : IsMinimalBlock U x B) (hsize : Nat.card B = 8)
    (N : Subgroup (inducedGroup (stabilizer U B) B)) [N.Normal] [IsMulCommutative N] (hN : N ≠ ⊥)
    (hmin : ∀ L : Subgroup (inducedGroup (stabilizer U B) B), L.Normal → L ≤ N → L = ⊥ ∨ L = N)
    (V : Subgroup (stabilizer (inducedGroup (stabilizer U B) B) (⟨x,hB.mem⟩ : B))) [V.Normal]
    (hV : Nat.card V = 7) (hVq : Nat.card ((stabilizer (inducedGroup (stabilizer U B) B) (⟨x,hB.mem⟩ : B)) ⧸ V) ∣ 3)
    (hcoarse : ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop,
      (Nat.card (Subgroup (Perm (Fin n))):ℝ) ≤ (2:ℝ)^((1/16+δ)*(n:ℝ)^2)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop,
      subgroupFamilyRatio n (fun H => ∃ u, InducesLocalAction H u U) ≤
        K*(2:ℝ)^(-(1/256:ℝ)*n)/n * ∑ m ∈ Finset.range n,(fun n : ℕ => subgroupFamilyRatio n (fun _ => True)) m := by
  obtain ⟨D,hD⟩ := eight_affine_soluble_original_block_comparison U hB hsize N hN hmin V hV hVq
  let s := Nat.card (blockSystem U B)
  let Q := inducedGroup U (blockSystem U B)
  let e : (blockSystem U B) ≃ Fin s := Finite.equivFin (blockSystem U B)
  let f : Q →* Perm (Fin s) := e.permCongrHom.toMonoidHom.comp Q.subtype
  have hf : Function.Injective f := e.permCongrHom.injective.comp Subtype.val_injective
  have hcomp (b : ℕ) (J : Subgroup (Perm (Fin b))) :
      (Nat.card (OrbitQuotientMap J U):ℝ) ≤
        D*((b+1:ℕ):ℝ)^0*(2:ℝ)^(((47/60:ℝ)*s)*b)*Nat.card (OrbitQuotientMap J f.range) := by
    rw [← orbit_quotient_maps_congr J (MonoidHom.ofInjective hf),pow_zero,mul_one]
    exact hD b J
  have hprod : 8*s = w := by simpa only [s,hsize,Nat.card_fin] using hB.card_mul_card_blockSystem
  have hhalf : w/2 = 4*s := by omega
  have hw : 0 < w := by have : 2 ≤ s := hB.two_le_card_blockSystem; omega
  have hmargin : (1/8:ℝ) ≤ ((w/2:ℕ):ℝ)/4-(47/60:ℝ)*s-(s:ℝ)/8 := by
    rw [hhalf]
    push_cast
    linarith only [show (2:ℝ) ≤ s by exact_mod_cast hB.two_le_card_blockSystem]
  obtain ⟨K,hK,hrow⟩ := strict_width_quotient_comparison_recurrence w s 0 U f.range (D:ℝ)
    ((47/60:ℝ)*s) (by positivity) (by linarith) (Eventually.of_forall hcomp) hcoarse
  refine ⟨K,hK,forward_row_of_strict_quotient_recurrence hw U hK ?_⟩
  filter_upwards [hrow] with b hb
  apply hb.trans
  apply mul_le_mul_of_nonneg_right _ (div_nonneg (Nat.cast_nonneg _) (subgroupCountBenchmark_pos _).le)
  apply mul_le_mul_of_nonneg_left _ hK
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  exact mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg b)

def HasSolubleEightAffineBlockAction {w : ℕ} (U : Subgroup (Perm (Fin w))) : Prop :=
  ∃ (h : IsPretransitive U (Fin w)) (x : Fin w),
    letI := h
    ∃ (B : Set (Fin w)) (hB : IsMinimalBlock U x B) (N : Subgroup (inducedGroup (stabilizer U B) B)),
      Nat.card B = 8 ∧ N.Normal ∧ N ≠ ⊥ ∧ IsMulCommutative N ∧
      (∀ L : Subgroup (inducedGroup (stabilizer U B) B), L.Normal → L ≤ N → L = ⊥ ∨ L = N) ∧
      ∃ (V : Subgroup (stabilizer (inducedGroup (stabilizer U B) B) (⟨x,hB.mem⟩ : B))) (_ : V.Normal),
        Nat.card V = 7 ∧ Nat.card ((stabilizer (inducedGroup (stabilizer U B) B) (⟨x,hB.mem⟩ : B)) ⧸ V) ∣ 3

def HasBoundedSolubleEightAffineBlockAction (c : ℕ) {n : ℕ} (H : Subgroup (Perm (Fin n))) : Prop :=
  ∃ (w : ℕ), w < c ∧ ∃ U : Subgroup (Perm (Fin w)),
    HasSolubleEightAffineBlockAction U ∧ ∃ u, InducesLocalAction H u U

private theorem fixed_soluble_eight_affine_block_forward_row {w : ℕ}
    (U : Subgroup (Perm (Fin w))) (hU : HasSolubleEightAffineBlockAction U)
    (hcoarse : ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop,
      (Nat.card (Subgroup (Perm (Fin n))):ℝ) ≤ (2:ℝ)^((1/16+δ)*(n:ℝ)^2)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop,
      subgroupFamilyRatio n (fun H => ∃ u, InducesLocalAction H u U) ≤
        K*(2:ℝ)^(-(1/256:ℝ)*n)/n * ∑ m ∈ Finset.range n,(fun n : ℕ => subgroupFamilyRatio n (fun _ => True)) m := by
  obtain ⟨ht,x,B,hB,N,hsize,hN,hne,hcomm,hmin,V,hVN,hV,hVq⟩ := hU
  let := ht
  let := hN
  let := hcomm
  let := hVN
  exact eight_affine_soluble_original_block_forward_row U hB hsize N hne hmin V hV hVq hcoarse

theorem bounded_soluble_eight_affine_block_forward_row (c : ℕ)
    (hcoarse : ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop,
      (Nat.card (Subgroup (Perm (Fin n))):ℝ) ≤ (2:ℝ)^((1/16+δ)*(n:ℝ)^2)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop,
      subgroupFamilyRatio n (HasBoundedSolubleEightAffineBlockAction c) ≤
        K*(2:ℝ)^(-(1/256:ℝ)*n)/n * ∑ m ∈ Finset.range n, (fun n : ℕ => subgroupFamilyRatio n (fun _ => True)) m := by
  classical
  let T := Σ w : Fin c, {U : Subgroup (Perm (Fin w.val)) // HasSolubleEightAffineBlockAction U}
  let : Fintype T := Fintype.ofFinite _
  let P (t : T) {n : ℕ} (H : Subgroup (Perm (Fin n))) := ∃ u, InducesLocalAction H u t.2.val
  choose K hK hrow using fun t : T => fixed_soluble_eight_affine_block_forward_row t.2.val t.2.property hcoarse
  refine ⟨∑ t, K t,Finset.sum_nonneg (fun t _ => hK t),?_⟩
  filter_upwards [Filter.eventually_all.mpr hrow] with n hn
  let Src := {H : Subgroup (Perm (Fin n)) // HasBoundedSolubleEightAffineBlockAction c H}
  let Rows (t : T) := {H : Subgroup (Perm (Fin n)) // P t H}
  have hmark (H : Src) : ∃ t : T, P t H.val := by
    obtain ⟨w,hw,U,hU,u,hu⟩ := H.property
    exact ⟨⟨⟨w,hw⟩,⟨U,hU⟩⟩,u,hu⟩
  let mark (H : Src) : Σ t : T, Rows t := ⟨(hmark H).choose,H.val,(hmark H).choose_spec⟩
  have hi : Function.Injective mark := fun _ _ he =>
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
end M804

section M866
open Equiv Filter MulAction
open scoped BigOperators

namespace Erdos1162

def HasNonabelianPrimitiveAction {w : ℕ} (U : Subgroup (Perm (Fin w))) : Prop :=
  IsPreprimitive U (Fin w) ∧ ∃ M : Subgroup U, M.Normal ∧
    (∀ K : Subgroup U, K.Normal → K ≤ M → K = ⊥ ∨ K = M) ∧ ¬ IsMulCommutative M

def HasBoundedNonabelianPrimitiveAction (c : ℕ) {n : ℕ}
    (H : Subgroup (Perm (Fin n))) : Prop :=
  ∃ w : ℕ, 13 ≤ w ∧ w < c ∧ ∃ U : Subgroup (Perm (Fin w)),
    HasNonabelianPrimitiveAction U ∧ ∃ u, InducesLocalAction H u U

theorem even_primitive_row_polynomial
    (a q : ℕ → ℝ) (ha : ∀ m, 0 ≤ a m) (k : ℕ)
    (C : ℝ) (hC : 0 ≤ C)
    (hrow : ∀ᶠ n : ℕ in atTop, Even n →
      q n ≤ C*(2:ℝ)^(-(1/16:ℝ)*n)/n*∑ m ∈ Finset.range n, a m) :
    ∀ᶠ n : ℕ in atTop, Even n →
      q n ≤ (C*(2:ℝ)^k)/((n+1:ℕ):ℝ)^k * (1+∑ m ∈ Finset.range n, a m) := by
  filter_upwards [hrow, eventually_ge_atTop 1,
    eventually_shifted_pow_le_mul_two_rpow 1 k (show (0:ℝ) < 1/16 by norm_num)]
    with n hn h₁ hp heven
  replace hp : ((n+1:ℕ):ℝ)^k*(2:ℝ)^(-(1/16:ℝ)*n) ≤
      ((1+1:ℕ):ℝ)^k*(2:ℝ)^(-((1/16:ℝ)/2)*n) := by
    have h := mul_le_mul_of_nonneg_right hp (by positivity : (0:ℝ) ≤ (2:ℝ)^(-(1/16:ℝ)*n))
    rwa [mul_assoc,← Real.rpow_add (by norm_num),
      show (1/16:ℝ)*n/2+-(1/16:ℝ)*n = -((1/16:ℝ)/2)*n by ring] at h
  let B : ℝ := ((n+1:ℕ):ℝ)^k
  let S : ℝ := ∑ m ∈ Finset.range n, a m
  have hB : 0 < B := by dsimp only [B]; positivity
  have hS : 0 ≤ S := Finset.sum_nonneg (fun m _ => ha m)
  have hnR : (1:ℝ) ≤ n := by exact_mod_cast h₁
  have ht : (2:ℝ)^(-((1/16:ℝ)/2)*n) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
      (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (Nat.cast_nonneg _))
  have hp' : B*(2:ℝ)^(-(1/16:ℝ)*n) ≤ (2:ℝ)^k := by
    apply le_trans _ (mul_le_of_le_one_right (by positivity : (0:ℝ) ≤ 2^k) ht)
    simpa only [B,Nat.reduceAdd,Nat.cast_ofNat] using hp
  have hdiv : (2:ℝ)^(-(1/16:ℝ)*n) ≤ (2:ℝ)^k/B := by
    apply (le_div_iff₀ hB).mpr
    rwa [mul_comm]
  have hcoeff : C*(2:ℝ)^(-(1/16:ℝ)*n)/n ≤ (C*(2:ℝ)^k)/B := by
    rw [mul_div_assoc]
    apply (mul_le_mul_of_nonneg_left (div_le_self (by positivity) hnR) hC).trans
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left hdiv hC
  exact (hn heven).trans (mul_le_mul hcoeff (le_add_of_nonneg_left zero_le_one) hS (by positivity))

private theorem fixed_nonabelian_primitive_even_forward_row {w : ℕ}
    (hw : 13 ≤ w) (U : Subgroup (Perm (Fin w))) (hU : HasNonabelianPrimitiveAction U)
    (k : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop, Even n →
      subgroupFamilyRatio n (fun H => ∃ u, InducesLocalAction H u U) ≤
        K/((n+1:ℕ):ℝ)^k * (1+∑ m ∈ Finset.range n, subgroupFamilyRatio m (fun _ => True)) := by
  obtain ⟨hU,M,hM,hmin,hnc⟩ := hU
  let := hM
  let x : Fin w := ⟨0,by omega⟩
  obtain ⟨C,hC,hCbound⟩ := primitive_nonabelian_minimal_normal_even_ambient_row U hU x M hmin hnc
  refine ⟨C*(2:ℝ)^k,by positivity,?_⟩
  exact even_primitive_row_polynomial (fun n => subgroupFamilyRatio n (fun _ => True))
    (fun n => subgroupFamilyRatio n (fun H => ∃ u, InducesLocalAction H u U))
    (fun m => familyRatio_nonneg m _) k C hC hCbound

private theorem fixed_nonabelian_primitive_forward_row {w : ℕ}
    (hw : 13 ≤ w) (U : Subgroup (Perm (Fin w))) (hU : HasNonabelianPrimitiveAction U)
    (heven : EvenRemainderHasPolynomialForwardBounds) (k : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop,
      subgroupFamilyRatio n (fun H => ∃ u, InducesLocalAction H u U) ≤
        K/((n+1:ℕ):ℝ)^k * (1+∑ m ∈ Finset.range n, subgroupFamilyRatio m (fun _ => True)) := by
  obtain ⟨C,hC,hCbound⟩ := fixed_nonabelian_primitive_even_forward_row hw U hU k
  obtain ⟨hU,M,hM,hmin,hnc⟩ := hU
  let := hM
  let x : Fin w := ⟨0,by omega⟩
  let a (n : ℕ) := subgroupFamilyRatio n (fun _ => True)
  let q (n : ℕ) := subgroupFamilyRatio n (fun H => ∃ u, InducesLocalAction H u U)
  have ha (n : ℕ) : 0 ≤ a n := familyRatio_nonneg n _
  obtain ⟨D,hD,hDbound⟩ :=
    primitive_nonabelian_minimal_normal_odd_ambient_row hw U hU x M hmin hnc heven k
  refine ⟨C+D,add_nonneg hC hD,?_⟩
  filter_upwards [hCbound,hDbound] with n hCbound hDbound
  let B : ℝ := ((n+1:ℕ):ℝ)^k
  let S : ℝ := 1+∑ m ∈ Finset.range n, a m
  have hB : 0 < B := by dsimp only [B]; positivity
  have hS : 0 ≤ S := add_nonneg zero_le_one (Finset.sum_nonneg (fun m _ => ha m))
  change q n ≤ (C+D)/B*S
  rcases Nat.even_or_odd n with hn | hn
  · exact (hCbound hn).trans (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (le_add_of_nonneg_right hD) hB.le) hS)
  · exact (hDbound hn).trans (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (le_add_of_nonneg_left hC) hB.le) hS)

private theorem bounded_nonabelian_primitive_forward_row_of (c k : ℕ) (P : ℕ → Prop)
    (hrow : ∀ (w : ℕ) (_ : 13 ≤ w) (U : Subgroup (Perm (Fin w))),
      HasNonabelianPrimitiveAction U → ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop, P n →
        subgroupFamilyRatio n (fun H => ∃ u, InducesLocalAction H u U) ≤
          K/((n+1:ℕ):ℝ)^k * (1+∑ m ∈ Finset.range n, subgroupFamilyRatio m (fun _ => True))) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop, P n →
      subgroupFamilyRatio n (HasBoundedNonabelianPrimitiveAction c) ≤
        K/((n+1:ℕ):ℝ)^k * (1+∑ m ∈ Finset.range n, subgroupFamilyRatio m (fun _ => True)) := by
  classical
  let T := Σ w : Fin c, {U : Subgroup (Perm (Fin w.val)) // 13 ≤ w.val ∧ HasNonabelianPrimitiveAction U}
  let : Fintype T := Fintype.ofFinite _
  let Marked (t : T) {n : ℕ} (H : Subgroup (Perm (Fin n))) := ∃ u, InducesLocalAction H u t.2.val
  choose K hK h_t using fun t : T => hrow t.1.val t.2.property.1 t.2.val t.2.property.2
  refine ⟨∑ t, K t, Finset.sum_nonneg (fun t _ => hK t),?_⟩
  filter_upwards [Filter.eventually_all.mpr h_t] with n hn hp
  let Src := {H : Subgroup (Perm (Fin n)) // HasBoundedNonabelianPrimitiveAction c H}
  let Rows (t : T) := {H : Subgroup (Perm (Fin n)) // Marked t H}
  have hmark (H : Src) : ∃ t : T, Marked t H.val := by
    obtain ⟨w,hw,hc,U,hU,u,hu⟩ := H.property
    exact ⟨⟨⟨w,hc⟩,⟨U,hw,hU⟩⟩,u,hu⟩
  let mark (H : Src) : Σ t : T, Rows t := ⟨(hmark H).choose,H.val,(hmark H).choose_spec⟩
  have hi : Function.Injective mark := by
    intro H J h
    exact Subtype.ext (congrArg (fun x : Σ t : T, Rows t => x.2.val) h)
  have hcount := Nat.card_le_card_of_injective mark hi
  rw [Nat.card_sigma] at hcount
  have hreal : (Nat.card Src:ℝ) ≤ ∑ t, (Nat.card (Rows t):ℝ) := by exact_mod_cast hcount
  rw [subgroupFamilyRatio]
  apply (div_le_div_of_nonneg_right hreal (subgroupCountBenchmark_pos n).le).trans
  rw [Finset.sum_div]
  simp only [subgroupFamilyRatio] at hn
  apply (Finset.sum_le_sum (fun t _ => hn t hp)).trans_eq
  rw [← Finset.sum_mul,← Finset.sum_div]
  rfl

theorem bounded_nonabelian_primitive_even_forward_row (c k : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop, Even n →
      subgroupFamilyRatio n (HasBoundedNonabelianPrimitiveAction c) ≤
        K/((n+1:ℕ):ℝ)^k * (1+∑ m ∈ Finset.range n, subgroupFamilyRatio m (fun _ => True)) :=
  bounded_nonabelian_primitive_forward_row_of c k Even fun _ hw U hU =>
    fixed_nonabelian_primitive_even_forward_row hw U hU k

theorem bounded_nonabelian_primitive_forward_row (c k : ℕ)
    (heven : EvenRemainderHasPolynomialForwardBounds) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop,
      subgroupFamilyRatio n (HasBoundedNonabelianPrimitiveAction c) ≤
        K/((n+1:ℕ):ℝ)^k * (1+∑ m ∈ Finset.range n, subgroupFamilyRatio m (fun _ => True)) := by
  obtain ⟨K,hK,hrow⟩ := bounded_nonabelian_primitive_forward_row_of c k (fun _ => True) fun _ hw U hU => by
    obtain ⟨K,hK,hrow⟩ := fixed_nonabelian_primitive_forward_row hw U hU heven k
    exact ⟨K,hK,hrow.mono fun _ hn _ => hn⟩
  exact ⟨K,hK,hrow.mono fun _ hn => hn trivial⟩

end Erdos1162
end M866

section M867
open Equiv

namespace Erdos1162

def HasOddCriticalOrbitCharts {n : ℕ} (H : Subgroup (Perm (Fin n))) : Prop :=
  ∃ kind : Quotient (MulAction.orbitRel H (Fin n)) → Fin 6,
    Nat.card {o // kind o = 4} + Nat.card {o // kind o = 5} = 1 ∧
    ∀ o, ∃ e : Fin (profileOrbitDegree (kind o)) ≃ OrbitBlock (MulAction.orbitRel H (Fin n)) o,
      IsOrbitChart H (profileBlock (kind o)).group (fun x => (e x).val)

private theorem p867_exists_profileProduct_of_charts {R : ℕ}
    (H : Subgroup (Perm (Fin (2 * R + 1)))) (p : ↥(profileFiber R true))
    (label : (Σ b : ProfileBlock true p.val, Fin (profileOrbitDegree b.1)) ≃ Fin (2 * R + 1))
    (hcharts : ∀ b : ProfileBlock true p.val,
      IsOrbitChart H (profileBlock b.1).group (fun x => label ⟨b, x⟩)) :
    ∃ J : Subgroup (ProfileActionProduct p), HasFullProfileProductProjections p J ∧
      J.map (profileProductChartHom p label) = H := by
  classical
  let f := profileProductChartHom p label
  have hpoint (t : ProfileActionProduct p) (b : ProfileBlock true p.val)
      (x : Fin (profileOrbitDegree b.1)) :
      f t (label ⟨b, x⟩) = label ⟨b, (t b).val x⟩ :=
    labelledPermHom_apply_block label _ b x
  have hrestrict (g : H) : ∃ t : ProfileActionProduct p, f t = g.val := by
    have h (b : ProfileBlock true p.val) :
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
      ((hpoint t b x).symm.trans ((congrArg (fun v : Perm (Fin (2 * R + 1)) =>
        v (label ⟨b, x⟩)) ht).trans (hg x)))
  · ext g
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact ht
    · intro hg
      obtain ⟨t, ht⟩ := hrestrict ⟨g, hg⟩
      exact ⟨t, show f t ∈ H from ht.symm ▸ hg, ht⟩

theorem exists_odd_profileProductChart {R : ℕ}
    (H : Subgroup (Perm (Fin (2 * R + 1)))) (h : HasOddCriticalOrbitCharts H) :
    ∃ (p : ↥(profileFiber R true))
      (label : (Σ b : ProfileBlock true p.val, Fin (profileOrbitDegree b.1)) ≃ Fin (2 * R + 1))
      (J : Subgroup (ProfileActionProduct p)),
      HasFullProfileProductProjections p J ∧ J.map (profileProductChartHom p label) = H := by
  classical
  let π := MulAction.orbitRel H (Fin (2 * R + 1))
  obtain ⟨kind,hodd,h⟩ := h
  choose localLabel hlocal using h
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
      (Σ b : (Σ i : Fin 6, Fin (a i)), Fin (profileOrbitDegree b.1)) ≃ Fin (2 * R + 1) :=
    (Equiv.sigmaCongr
      ((Equiv.sigmaCongrRight e).trans (Equiv.sigmaFiberEquiv kind))
      (fun b => chartOnOrbit b.1 (e b.1 b.2))).trans (orbitBlockLabel π)
  have hcard : (∑ i : Fin 6, m i * profileOrbitDegree i) = 2 * R + 1 := by
    let reassociate : (Σ i : Fin 6, Fin (m i) × Fin (profileOrbitDegree i)) ≃
        (Σ b : (Σ i : Fin 6, Fin (m i)), Fin (profileOrbitDegree b.1)) :=
      ⟨fun ⟨i, j, x⟩ => ⟨⟨i, j⟩, x⟩, fun ⟨⟨i, j⟩, x⟩ => ⟨i, j, x⟩,
        fun _ => rfl, fun _ => rfl⟩
    simpa only [Nat.card_sigma, Nat.card_prod, Nat.card_fin] using
      Nat.card_congr (reassociate.trans (chart m enumerate))
  have hsum : m 4 + m 5 = 1 := hodd
  let mark := decide (m 4 = 1)
  let raw : OrbitProfile := ((((m 0, m 1), m 2), m 3), mark)
  have hfour : m 4 = mark.toNat := by
    dsimp only [mark]
    by_cases h : m 4 = 1 <;> simp [h]
    omega
  have hfive : m 5 = 1-mark.toNat := by omega
  have hraw : raw ∈ profileFiber R true := by
    apply mem_profileFiber.mpr
    refine ⟨fun _ => rfl, ?_⟩
    simp [Fin.sum_univ_succ, profileOrbitDegree] at hcard
    simp [raw, profileRank, lightDegree]
    omega
  let p : ↥(profileFiber R true) := ⟨raw, hraw⟩
  have hmult (i : Fin 6) : profileMultiplicity true p.val i = m i := by
    fin_cases i <;> simp [p, raw, profileMultiplicity,hfour,hfive]
  let e (i : Fin 6) : Fin (profileMultiplicity true p.val i) ≃ F i :=
    (finCongr (hmult i)).trans (enumerate i)
  let label := chart (profileMultiplicity true p.val) e
  have hcharts (b : ProfileBlock true p.val) :
      IsOrbitChart H (profileBlock b.1).group (fun x => label ⟨b, x⟩) :=
    hlocal' b.1 (e b.1 b.2)
  obtain ⟨J, hJ, heq⟩ := p867_exists_profileProduct_of_charts H p label hcharts
  exact ⟨p, label, J, hJ, heq⟩

theorem hasRealizedCriticalProfile_of_oddOrbitCharts {n : ℕ}
    (H : Subgroup (Perm (Fin n))) (hn : Odd n) (hH : HasOddCriticalOrbitCharts H) :
    HasRealizedCriticalProfile n H := by
  obtain ⟨R, hR⟩ := hn
  have hn : n = 2*R+1 := by omega
  clear hR
  cases hn
  rw [hasRealizedCriticalProfile_iff_raw]
  obtain ⟨p,label,J,hJ,hReal⟩ := exists_odd_profileProductChart H hH
  let F (r : ℕ) (ε : Bool) :=
    ∃ (he : 2*r+ε.toNat = 2*R+1) (s : ↥(profileFiber r ε))
      (u : (Σ i : ProfileBlock ε s.val, Fin (profileOrbitDegree i.1)) ≃ Fin (2*r+ε.toNat))
      (K : Subgroup (ProfileActionProduct s)), HasFullProfileProductProjections s K ∧
        subgroupDegreeEquiv he (K.map (profileProductChartHom s u)) = H
  have hf : F R true := ⟨rfl,p,label,J,hJ,hReal⟩
  have hR' : (2*R+1)/2 = R := by omega
  have hpar : decide ((2*R+1)%2=1) = true := by simp
  have h := show F ((2*R+1)/2) (decide ((2*R+1)%2=1)) from by rw [hR',hpar]; exact hf
  obtain ⟨_,s,u,K,hK,h⟩ := h
  exact ⟨s,u,K,hK,h⟩

end Erdos1162
end M867

section M906
open Equiv Filter MulAction
open scoped BigOperators Pointwise

namespace Erdos1162

theorem original_minimal_block_nonaffine_forward_row {v : ℕ}
    (U : Subgroup (Perm (Fin (v+2)))) [IsPretransitive U (Fin (v+2))]
    {x : Fin (v+2)} {B : Set (Fin (v+2))} (hB : IsMinimalBlock U x B)
    (S : Subgroup (inducedGroup (stabilizer U B) B)) [S.Normal]
    (hmin : ∀ K : Subgroup (inducedGroup (stabilizer U B) B), K.Normal → K ≤ S → K = ⊥ ∨ K = S)
    (hnc : ¬ IsMulCommutative S)
    (hcoarse : ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop,
      (Nat.card (Subgroup (Perm (Fin n))):ℝ) ≤ (2:ℝ)^((1/16+δ)*(n:ℝ)^2)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop,
      subgroupFamilyRatio n (fun H => ∃ u, InducesLocalAction H u U) ≤
        K*(2:ℝ)^(-(1/256:ℝ)*n)/n *
          ∑ m ∈ Finset.range n, subgroupFamilyRatio m (fun _ => True) := by
  let C := hB.canonicalLabelling
  have he : C.blockMap ⁻¹' {C.baseLabel} = B := C.baseBlock_eq_preimage.symm
  have h := nonaffine_original_block_forward_row U C.blockMap (map_smul C.blockMap) C.baseLabel
    (he.symm ▸ hB.two_le_card) hB.two_le_card_blockSystem
  rw [he] at h
  exact h S hB.isPreprimitive_inducedGroup hmin hnc hcoarse

end Erdos1162
end M906

section M942
open Equiv Filter MulAction
open scoped BigOperators

namespace Erdos1162

private theorem faithful_five_points_of_card_le_six (G : Type) [Group G] [Finite G]
    (hG : Nat.card G ≤ 6) : ∃ f : G →* Perm (Fin 5), Function.Injective f := by
  classical
  let : Fintype G := Fintype.ofFinite G
  by_cases hc : Nat.card G ≤ 5
  · let e : G ↪ Fin 5 := (Function.Embedding.nonempty_of_card_le (by
      rw [Fintype.card_fin,← Nat.card_eq_fintype_card]
      exact hc)).some
    exact ⟨(Perm.viaEmbeddingHom e).comp (MulAction.toPermHom G G),
      (Perm.viaEmbeddingHom_injective e).comp MulAction.toPerm_injective⟩
  have hc' : Nat.card G = 6 := by omega
  let P : Sylow 2 G := Classical.choice inferInstance
  let Q : Sylow 3 G := Classical.choice inferInstance
  let A : Subgroup G := P
  let B : Subgroup G := Q
  have hA : Nat.card A = 2 := by
    rw [show Nat.card A = Nat.card P from rfl,P.card_eq_multiplicity,hc']
    decide +kernel
  have hB : Nat.card B = 3 := by
    rw [show Nat.card B = Nat.card Q from rfl,Q.card_eq_multiplicity,hc']
    decide +kernel
  have hIdxA : A.index = 3 := by
    have h := A.card_mul_index
    rw [hA,hc'] at h
    omega
  have hIdxB : B.index = 2 := by
    have h := B.card_mul_index
    rw [hB,hc'] at h
    omega
  let : Fintype (G ⧸ A) := Fintype.ofFinite _
  let : Fintype (G ⧸ B) := Fintype.ofFinite _
  let e : (G ⧸ A) ⊕ (G ⧸ B) ↪ Fin 5 :=
    (Function.Embedding.nonempty_of_card_le (by
      rw [Fintype.card_fin,← Nat.card_eq_fintype_card,Nat.card_sum]
      exact (congrArg₂ (·+·) hIdxA hIdxB).le)).some
  let a := MulAction.toPermHom G (G ⧸ A)
  let b := MulAction.toPermHom G (G ⧸ B)
  let f := (Perm.sumCongrHom (G ⧸ A) (G ⧸ B)).comp (a.prod b)
  refine ⟨(Perm.viaEmbeddingHom e).comp f,(Perm.viaEmbeddingHom_injective e).comp ?_⟩
  apply (MonoidHom.ker_eq_bot_iff f).mp
  apply le_bot_iff.mp
  intro g hg
  have h := Perm.sumCongrHom_injective (show Perm.sumCongrHom _ _ (a g,b g) =
      Perm.sumCongrHom _ _ (1,1) from (show f g = 1 from hg).trans (map_one (Perm.sumCongrHom (G ⧸ A) (G ⧸ B))).symm)
  have hga : a g = 1 := congrArg Prod.fst h
  have hgb : b g = 1 := congrArg Prod.snd h
  have hAg : g ∈ A := A.normalCore_le (by rw [Subgroup.normalCore_eq_ker]; exact hga)
  have hBg : g ∈ B := B.normalCore_le (by rw [Subgroup.normalCore_eq_ker]; exact hgb)
  have h₂ : g^2 = 1 := by
    have h := pow_card_eq_one' (G := A) (x := ⟨g,hAg⟩)
    rw [hA] at h
    exact congrArg Subtype.val h
  have h₃ : g^3 = 1 := by
    have h := pow_card_eq_one' (G := B) (x := ⟨g,hBg⟩)
    rw [hB] at h
    exact congrArg Subtype.val h
  exact Subgroup.mem_bot.mpr (by rwa [pow_succ,h₂,one_mul] at h₃)

theorem normal_cycle_seven_quotient_comparison (U : Subgroup (Perm (Fin 7)))
    (P : Subgroup U) [P.Normal] (hP : Nat.card P = 7) :
    ∃ (V : Subgroup (Perm (Fin 5))) (D : ℕ), ∀ (b : ℕ) (J : Subgroup (Perm (Fin b))),
      Nat.card (OrbitQuotientMap J U) ≤ D*7^(b/7) + Nat.card (OrbitQuotientMap J V) := by
  have hp : Nat.Prime 7 := by decide
  have horder := normal_prime_cycle_quotient_card_le hp U P hP
  obtain ⟨f,hf⟩ := faithful_five_points_of_card_le_six (U ⧸ P) horder
  refine ⟨f.range,Nat.card (U ≃* U)+1,fun b J => ?_⟩
  let π := QuotientGroup.mk' P
  have hπ : Function.Surjective π := QuotientGroup.mk'_surjective P
  have hker (N : Subgroup U) (hN : N.Normal) (hne : N ≠ ⊥) : π.ker ≤ N := by
    rw [QuotientGroup.ker_mk' P]
    exact normal_prime_cycle_le_nontrivial_normal hp U P hP N hN hne
  have hsplit := card_orbitQuotientMap_le_of_ker_le J π hπ hker
  rw [orbit_quotient_maps_congr J (MonoidHom.ofInjective hf)] at hsplit
  apply hsplit.trans
  rw [add_comm (Nat.card (OrbitQuotientMap J f.range))]
  exact Nat.add_le_add_right (normal_prime_cycle_epimorphisms_le hp U P hP J) _

theorem transitive_seven_forward_row
    (hcoarse : ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop,
      (Nat.card (Subgroup (Perm (Fin n))):ℝ) ≤ (2:ℝ)^((1/16+δ)*(n:ℝ)^2)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop,
      subgroupFamilyRatio n (HasTransitiveOrbit 7) ≤
        K*(2:ℝ)^(-(1/256:ℝ)*n)/n * ∑ m ∈ Finset.range n, (fun n : ℕ => subgroupFamilyRatio n (fun _ => True)) m := by
  obtain ⟨A,hA,ha⟩ := normal_cycle_seven_recurrence_of_comparison (fun U _ P hP hcard => by
    let := hP
    exact normal_cycle_seven_quotient_comparison U P hcard)
  obtain ⟨B,hB,hb⟩ := bounded_semisimple_cover_forward_row 8 hcoarse
  refine ⟨A+B,add_nonneg hA hB,?_⟩
  filter_upwards [ha,hb] with n ha hb
  let S := HasNormalCycleSevenAction (n := n)
  let T := HasBoundedSemisimpleCoverAction 8 (n := n)
  have hmark (H : Subgroup (Perm (Fin n))) (h : HasTransitiveOrbit 7 H) : S H ∨ T H := by
    obtain ⟨U,ht,u,hu⟩ := h
    let := ht
    rcases prime_degree_normal_cycle_or_strict_cover (by decide : Nat.Prime 7) (by decide) U with hN | hC
    · exact Or.inl ⟨U,ht,hN,u,hu⟩
    · exact Or.inr ⟨7,by decide,U,hC,u,hu⟩
  have hsplit : subgroupFamilyRatio n (fun H => S H ∨ T H) ≤
      subgroupFamilyRatio n S + subgroupFamilyRatio n T := by
    rw [← familyRatio_split n (fun H => S H ∨ T H) S]
    exact add_le_add (familyRatio_mono n (fun _ h => h.2))
      (familyRatio_mono n (fun _ h => h.1.resolve_left h.2))
  exact ((familyRatio_mono n hmark).trans hsplit).trans ((add_le_add ha hb).trans_eq (by ring))

end Erdos1162
end M942

section M943
open Equiv Filter MulAction
open scoped BigOperators

namespace Erdos1162

theorem prime_unit_action_of_coprime_factors {p a b : ℕ} (hp : p.Prime)
    (hab : a.Coprime b) (hprod : a*b = p-1) :
    ∃ f : (ZMod p)ˣ →* Perm (Fin (a+b)), Function.Injective f := by
  let : Fact p.Prime := ⟨hp⟩
  let : NeZero p := ⟨hp.ne_zero⟩
  have habpos : 0 < a*b := hprod.symm ▸ Nat.sub_pos_of_lt hp.one_lt
  let : NeZero a := ⟨Nat.ne_zero_of_mul_ne_zero_left habpos.ne'⟩
  let : NeZero b := ⟨Nat.ne_zero_of_mul_ne_zero_right habpos.ne'⟩
  let : NeZero (a*b) := ⟨habpos.ne'⟩
  let : IsCyclic (ZMod p)ˣ := ZMod.isCyclic_units_prime hp
  let A := Multiplicative (ZMod a)
  let B := Multiplicative (ZMod b)
  let e : (ZMod p)ˣ ≃* Multiplicative (ZMod (a*b)) := mulEquivOfCyclicCardEq (by
    rw [Nat.card_eq_fintype_card (α := (ZMod p)ˣ),ZMod.card_units_eq_totient,Nat.totient_prime hp,
      Nat.card_congr Multiplicative.toAdd,Nat.card_zmod,hprod])
  let prod : Multiplicative (ZMod a × ZMod b) ≃* A × B := {
    toFun := fun x => (Multiplicative.ofAdd x.toAdd.1,Multiplicative.ofAdd x.toAdd.2)
    invFun := fun x => Multiplicative.ofAdd (x.1.toAdd,x.2.toAdd)
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    map_mul' := fun _ _ => rfl }
  let e' := e.trans ((ZMod.chineseRemainder hab).toAddEquiv.toMultiplicative.trans prod)
  have hsum : Nat.card (A ⊕ B) = a+b := by
    rw [Nat.card_sum,Nat.card_congr (α := A) Multiplicative.toAdd,
      Nat.card_congr (α := B) Multiplicative.toAdd,Nat.card_zmod,Nat.card_zmod]
  let labels := Finite.equivFinOfCardEq hsum
  let ra := toPermHom A A
  let rb := toPermHom B B
  let action := (Perm.sumCongrHom A B).comp (ra.prodMap rb)
  refine ⟨labels.permCongrHom.toMonoidHom.comp (action.comp e'.toMonoidHom),?_⟩
  exact labels.permCongrHom.injective.comp
    ((Perm.sumCongrHom_injective.comp (toPerm_injective.prodMap toPerm_injective)).comp e'.injective)

theorem prime_power_floor_le_half {p b : ℕ} (hp : p ≤ 2^(p/2)) :
    (p^(b/p):ℝ) ≤ (2:ℝ)^((1/2:ℝ)*b) := by
  have hN : p^(b/p) ≤ 2^((p/2)*(b/p)) := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left hp _
  have hR : (p^(b/p):ℝ) ≤ (2:ℝ)^((p/2)*(b/p)) := by
    exact_mod_cast hN
  have hmul : 2*((p/2)*(b/p)) ≤ b := by
    calc
      _ = (2*(p/2))*(b/p) := by rw [Nat.mul_assoc]
      _ ≤ p*(b/p) := Nat.mul_le_mul_right _ (by omega)
      _ ≤ b := Nat.mul_div_le b p
  have hm : (2:ℝ)*((p/2)*(b/p):ℕ) ≤ (b:ℝ) := by exact_mod_cast hmul
  have hex : (((p/2)*(b/p):ℕ):ℝ) ≤ (1/2:ℝ)*b := by linarith
  exact hR.trans ((Real.rpow_natCast _ _).symm.le.trans
    (Real.rpow_le_rpow_of_exponent_le (by norm_num) hex))

private theorem normal_prime_cycle_split_forward_row {p v : ℕ} (hp : p.Prime) (hp7 : 7 ≤ p)
    (hpow : p ≤ 2^(p/2)) (hv : v+2 ≤ p)
    (f : (ZMod p)ˣ →* Perm (Fin v)) (hf : Function.Injective f)
    (U : Subgroup (Perm (Fin p))) (P : Subgroup U) [P.Normal] (hP : Nat.card P = p)
    (hcoarse : ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop,
      (Nat.card (Subgroup (Perm (Fin n))):ℝ) ≤ (2:ℝ)^((1/16+δ)*(n:ℝ)^2)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop,
      subgroupFamilyRatio n (fun H => ∃ u, InducesLocalAction H u U) ≤
        K*(2:ℝ)^(-(1/256:ℝ)*n)/n * ∑ m ∈ Finset.range n,(fun n : ℕ => subgroupFamilyRatio n (fun _ => True)) m := by
  obtain ⟨j,hj⟩ := normal_prime_cycle_quotient_units_embedding hp U P hP
  let g := f.comp j
  let V := g.range
  have hg : Function.Injective g := hf.comp hj
  let D := Nat.card (U ≃* U)+1
  have hweight (b : ℕ) (J : Subgroup (Perm (Fin b))) :
      (Nat.card (OrbitQuotientMap J U):ℝ) ≤
        Nat.card (OrbitQuotientMap J V) + (D:ℝ)*(2:ℝ)^((1/2:ℝ)*b) := by
    let π := QuotientGroup.mk' P
    have hπ : Function.Surjective π := QuotientGroup.mk'_surjective P
    have hker (N : Subgroup U) (hN : N.Normal) (hne : N ≠ ⊥) : π.ker ≤ N := by
      rw [QuotientGroup.ker_mk' P]
      exact normal_prime_cycle_le_nontrivial_normal hp U P hP N hN hne
    have hsplit := card_orbitQuotientMap_le_of_ker_le J π hπ hker
    rw [orbit_quotient_maps_congr J (MonoidHom.ofInjective hg)] at hsplit
    have hcount := hsplit.trans
      (Nat.add_le_add_left (normal_prime_cycle_epimorphisms_le hp U P hP J)
        (Nat.card (OrbitQuotientMap J V)))
    refine (show _ ≤ (Nat.card (OrbitQuotientMap J V):ℝ)+(D:ℝ)*(p^(b/p):ℝ) by
      exact_mod_cast hcount).trans ?_
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (prime_power_floor_le_half hpow) (Nat.cast_nonneg D))
  have hv' : (v:ℝ)+1 ≤ 2*((p/2:ℕ):ℝ) := by
    exact_mod_cast (show v+1 ≤ 2*(p/2) by omega)
  have hp' : (3:ℝ) ≤ ((p/2:ℕ):ℝ) := by exact_mod_cast (show 3 ≤ p/2 by omega)
  obtain ⟨K,hK,hrow⟩ := strict_width_quotient_comparison_recurrence_additive p v 0 U V
    1 0 D (1/2) (by norm_num) (by positivity) (by linarith) (by linarith)
    (.of_forall fun b J => by
      simpa only [zero_mul,Real.rpow_zero,pow_zero,one_mul,mul_one] using hweight b J) hcoarse
  refine ⟨K,hK,forward_row_of_strict_quotient_recurrence hp.pos U hK ?_⟩
  filter_upwards [hrow] with b hb
  apply hb.trans
  apply mul_le_mul_of_nonneg_right _
    (div_nonneg (Nat.cast_nonneg _) (subgroupCountBenchmark_pos _).le)
  apply mul_le_mul_of_nonneg_left _ hK
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
  have hrate : (1/64:ℝ) ≤
      min ((((p/2:ℕ):ℝ)/4-0-(v:ℝ)/8)/6) ((((p/2:ℕ):ℝ)/4-1/2)/2) :=
    le_min (by linarith) (by linarith)
  linarith

theorem transitive_prime_forward_row_of_unit_comparator
    {p v : ℕ} (hp : p.Prime) (hp7 : 7 ≤ p) (hpow : p ≤ 2^(p/2)) (hv : v+2 ≤ p)
    (f : (ZMod p)ˣ →* Perm (Fin v)) (hf : Function.Injective f) (hcoarse : ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop,
      (Nat.card (Subgroup (Perm (Fin n))):ℝ) ≤ (2:ℝ)^((1/16+δ)*(n:ℝ)^2)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop,
      subgroupFamilyRatio n (HasTransitiveOrbit p) ≤
        K*(2:ℝ)^(-(1/256:ℝ)*n)/n * ∑ m ∈ Finset.range n,(fun n : ℕ => subgroupFamilyRatio n (fun _ => True)) m := by
  classical
  let T := {U : Subgroup (Perm (Fin p)) // IsPretransitive U (Fin p)}
  let : Fintype T := Fintype.ofFinite _
  let P (t : T) (n : ℕ) (H : Subgroup (Perm (Fin n))) := ∃ u, InducesLocalAction H u t.val
  have hrow (t : T) : ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop,
      subgroupFamilyRatio n (P t n) ≤
        K*(2:ℝ)^(-(1/256:ℝ)*n)/n * ∑ m ∈ Finset.range n,(fun n : ℕ => subgroupFamilyRatio n (fun _ => True)) m := by
    let := t.property
    rcases prime_degree_normal_cycle_or_strict_cover hp (by omega) t.val with h | h
    · obtain ⟨N,hN,hcard⟩ := h
      let := hN
      exact normal_prime_cycle_split_forward_row hp hp7 hpow hv f hf t.val N hcard hcoarse
    · exact strict_semisimple_cover_forward_row t.val h hcoarse
  choose K hK hrow using hrow
  refine ⟨∑ t, K t,Finset.sum_nonneg (fun t _ => hK t),?_⟩
  filter_upwards [Filter.eventually_all.mpr hrow] with n hn
  let Src := {H : Subgroup (Perm (Fin n)) // HasTransitiveOrbit p H}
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

theorem transitive_eleven_forward_row (hcoarse : ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop,
      (Nat.card (Subgroup (Perm (Fin n))):ℝ) ≤ (2:ℝ)^((1/16+δ)*(n:ℝ)^2)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop,
      subgroupFamilyRatio n (HasTransitiveOrbit 11) ≤
        K*(2:ℝ)^(-(1/256:ℝ)*n)/n * ∑ m ∈ Finset.range n,(fun n : ℕ => subgroupFamilyRatio n (fun _ => True)) m := by
  have hp : Nat.Prime 11 := by decide
  obtain ⟨f,hf⟩ := prime_unit_action_of_coprime_factors (a := 2) (b := 5) hp (by decide) (by decide)
  exact transitive_prime_forward_row_of_unit_comparator hp (by decide) (by decide) (by decide)
    f hf hcoarse

end Erdos1162
end M943

section M980
open Equiv Filter MulAction
open scoped BigOperators

namespace Erdos1162

theorem even_primitive_local_forward_row {w : ℕ} (he : Even w) (h₆ : 6 ≤ w)
    (U : Subgroup (Perm (Fin w))) (hU : IsPreprimitive U (Fin w))
    (hcoarse : ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop,
      (Nat.card (Subgroup (Perm (Fin n))):ℝ) ≤ (2:ℝ)^((1/16+δ)*(n:ℝ)^2)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop,
      subgroupFamilyRatio n (fun H => ∃ u, InducesLocalAction H u U) ≤
        K*(2:ℝ)^(-(1/256:ℝ)*n)/n * ∑ m ∈ Finset.range n,(fun n : ℕ => subgroupFamilyRatio n (fun _ => True)) m := by
  let := hU
  let x : Fin w := ⟨0,by omega⟩
  let y : Fin w := ⟨1,by omega⟩
  obtain ⟨g,hg⟩ := exists_smul_eq U x y
  let : Nontrivial U := ⟨⟨g,1,by
    rintro rfl
    exact Nat.zero_ne_one (congrArg Fin.val ((one_smul U x).symm.trans hg))⟩⟩
  obtain ⟨N,hN,hne,hmin⟩ := exists_nontrivial_minimal_normal_subgroup U
  let := hN
  by_cases hc : IsMulCommutative N
  · let := hc
    exact even_primitive_affine_local_forward_row he h₆ U hU N hne hmin hcoarse
  obtain ⟨D,C,p,hp,_⟩ := primitive_nonabelian_minimal_normal_cover (by omega) U hU N hmin hc
  obtain ⟨k,hk⟩ := he
  exact strict_semisimple_cover_forward_row U
    (HasStrictSemisimpleCover.of_quotient_cover U N D (by omega) C p hp) hcoarse

def HasBoundedEvenPrimitiveAction (W : ℕ) {n : ℕ} (H : Subgroup (Perm (Fin n))) : Prop :=
  ∃ w : ℕ, w < W ∧ 6 ≤ w ∧ Even w ∧ ∃ U : Subgroup (Perm (Fin w)),
    IsPreprimitive U (Fin w) ∧ ∃ u, InducesLocalAction H u U

theorem bounded_even_primitive_forward_row (W : ℕ)
    (hcoarse : ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop,
      (Nat.card (Subgroup (Perm (Fin n))):ℝ) ≤ (2:ℝ)^((1/16+δ)*(n:ℝ)^2)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop,
      subgroupFamilyRatio n (HasBoundedEvenPrimitiveAction W) ≤
        K*(2:ℝ)^(-(1/256:ℝ)*n)/n * ∑ m ∈ Finset.range n,(fun n : ℕ => subgroupFamilyRatio n (fun _ => True)) m := by
  classical
  let T := Σ w : Fin W, {U : Subgroup (Perm (Fin w.val)) // 6 ≤ w.val ∧ Even w.val ∧ IsPreprimitive U (Fin w.val)}
  let : Fintype T := Fintype.ofFinite _
  let P (t : T) (n : ℕ) (H : Subgroup (Perm (Fin n))) := ∃ u, InducesLocalAction H u t.2.val
  have hrow (t : T) : ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop,
      subgroupFamilyRatio n (P t n) ≤
        K*(2:ℝ)^(-(1/256:ℝ)*n)/n * ∑ m ∈ Finset.range n,(fun n : ℕ => subgroupFamilyRatio n (fun _ => True)) m := by
    exact even_primitive_local_forward_row t.2.property.2.1 t.2.property.1 t.2.val t.2.property.2.2 hcoarse
  choose K hK hrow using hrow
  refine ⟨∑ t, K t,Finset.sum_nonneg (fun t _ => hK t),?_⟩
  filter_upwards [Filter.eventually_all.mpr hrow] with n hn
  let Src := {H : Subgroup (Perm (Fin n)) // HasBoundedEvenPrimitiveAction W H}
  let Rows (t : T) := {H : Subgroup (Perm (Fin n)) // P t n H}
  have hm (H : Src) : ∃ t : T, P t n H.val := by
    obtain ⟨w,hw,h6,he,U,hU,u,hu⟩ := H.property
    exact ⟨⟨⟨w,hw⟩,U,h6,he,hU⟩,u,hu⟩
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

theorem primitive_eight_forward_row
    (hcoarse : ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop,
      (Nat.card (Subgroup (Perm (Fin n))):ℝ) ≤ (2:ℝ)^((1/16+δ)*(n:ℝ)^2)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop,
      subgroupFamilyRatio n (fun H => ∃ (U : Subgroup (Perm (Fin 8))), IsPreprimitive U (Fin 8) ∧
        ∃ u, InducesLocalAction H u U) ≤
        K*(2:ℝ)^(-(1/256:ℝ)*n)/n * ∑ m ∈ Finset.range n,(fun n : ℕ => subgroupFamilyRatio n (fun _ => True)) m := by
  obtain ⟨K,hK,hrow⟩ := bounded_even_primitive_forward_row 9 hcoarse
  refine ⟨K,hK,hrow.mono fun n hn => (familyRatio_mono n ?_).trans hn⟩
  rintro _ ⟨U,hp,u,hu⟩
  exact ⟨8,by decide,by decide,by decide,U,hp,u,hu⟩

end Erdos1162
end M980

section M1003
open Equiv Filter MulAction
open scoped BigOperators Pointwise

namespace Erdos1162

def TwelveDivisorQuartetLocalAction {w : ℕ} (U : Subgroup (Perm (Fin w))) : Prop :=
  ∃ (h : IsPretransitive U (Fin w)) (x : Fin w),
    letI := h
    ∃ B : Set (Fin w), IsMinimalBlock U x B ∧ Nat.card B = 4 ∧
      12 ∣ Nat.card (blockSystem U B)

def HasBoundedTwelveDivisorQuartetOrbit (W : ℕ) {n : ℕ} (H : Subgroup (Perm (Fin n))) : Prop :=
  ∃ (w : ℕ), w < W ∧ ∃ U : Subgroup (Perm (Fin w)),
    TwelveDivisorQuartetLocalAction U ∧ ∃ u, InducesLocalAction H u U

theorem twelve_divisor_quartet_local_forward_row {w : ℕ} (U : Subgroup (Perm (Fin w)))
    (hU : TwelveDivisorQuartetLocalAction U) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop,
      subgroupFamilyRatio n (fun H => ∃ u, InducesLocalAction H u U) ≤
        K*(2:ℝ)^(-(1/256:ℝ)*n)/n * ∑ m ∈ Finset.range n,(fun n : ℕ => subgroupFamilyRatio n (fun _ => True)) m := by
  obtain ⟨h,x,B,hB,hsize,hdiv⟩ := hU
  let := h
  let s := Nat.card (blockSystem U B)
  have hs : 12 ≤ s := Nat.le_of_dvd Nat.card_pos hdiv
  have hdegree : 4*s = w := by simpa only [s,Nat.card_fin,hsize] using hB.card_mul_card_blockSystem
  have hgap : (w-2*s)/2 = s := by omega
  have hsR : (12:ℝ) ≤ s := by exact_mod_cast hs
  have hmargin : 1/16 ≤ (((w-2*s)/2:ℕ):ℝ)/4-(8/45:ℝ)*(s:ℝ) := by rw [hgap]; linarith
  obtain ⟨V,D,hV⟩ := quartet_quotient_maps_le_of_twelve_dvd U hB hsize hdiv
  exact multiplicative_short_orbit_comparison_forward_row (show 2*s < w by omega) U V
    (D:ℝ) ((8/45:ℝ)*(s:ℝ)) (Nat.cast_nonneg D) (by positivity) hmargin hV

theorem bounded_twelve_divisor_quartet_forward_row (W : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop,
      subgroupFamilyRatio n (HasBoundedTwelveDivisorQuartetOrbit W) ≤
        K*(2:ℝ)^(-(1/256:ℝ)*n)/n * ∑ m ∈ Finset.range n,(fun n : ℕ => subgroupFamilyRatio n (fun _ => True)) m := by
  classical
  let T := Σ w : Fin W, {U : Subgroup (Perm (Fin w.val)) // TwelveDivisorQuartetLocalAction U}
  let : Fintype T := Fintype.ofFinite _
  let P (t : T) {n : ℕ} (H : Subgroup (Perm (Fin n))) := ∃ u, InducesLocalAction H u t.2.val
  choose K hK hrow using fun t : T => twelve_divisor_quartet_local_forward_row t.2.val t.2.property
  refine ⟨∑ t, K t,Finset.sum_nonneg (fun t _ => hK t),?_⟩
  filter_upwards [Filter.eventually_all.mpr hrow] with n hn
  let Src := {H : Subgroup (Perm (Fin n)) // HasBoundedTwelveDivisorQuartetOrbit W H}
  let Rows (t : T) := {H : Subgroup (Perm (Fin n)) // P t H}
  have hmark (H : Src) : ∃ t : T, P t H.val := by
    obtain ⟨w,hw,U,hU,u,hu⟩ := H.property
    exact ⟨⟨⟨w,hw⟩,⟨U,hU⟩⟩,u,hu⟩
  let mark (H : Src) : Σ t : T, Rows t := ⟨(hmark H).choose,H.val,(hmark H).choose_spec⟩
  have hi : Function.Injective mark := fun _ _ he =>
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
end M1003

section M1015
open Equiv MulAction
open scoped BigOperators Pointwise

namespace Erdos1162

open WreathProduct

theorem nine_diagonal_quotient_maps_le (U : Subgroup (Perm (Fin 9))) [IsPretransitive U (Fin 9)]
    {x : Fin 9} {B : Set (Fin 9)} (hB : IsMinimalBlock U x B) (hsize : Nat.card B = 3)
    (hdiag : ∀ r : U ⧸ nineTripleTranslationKernel U hB hsize,
      (tripleBlockSignWreath U hB hsize r).right = 1 →
        ∀ i j : blockSystem U B, (tripleBlockSignWreath U hB hsize r).left i =
          (tripleBlockSignWreath U hB hsize r).left j)
    (hreflection : ∃ r : U ⧸ nineTripleTranslationKernel U hB hsize,
      (tripleBlockSignWreath U hB hsize r).right = 1 ∧
        ∃ i : blockSystem U B, (tripleBlockSignWreath U hB hsize r).left i ≠ 1) :
    ∃ (V3 : Subgroup (Perm (Fin 3))) (V5 : Subgroup (Perm (Fin 5))) (D : ℕ),
      ∀ (b : ℕ) (J : Subgroup (Perm (Fin b))),
        Nat.card (OrbitQuotientMap J U) ≤
          D*(3^(b/3)*Nat.card (OrbitQuotientMap J V3)+Nat.card (OrbitQuotientMap J V5)) := by
  classical
  let E := nineTripleTranslationKernel U hB hsize
  let T := inducedGroup U (blockSystem U B)
  have hs : Nat.card (blockSystem U B) = 3 := by
    have h := hB.card_mul_card_blockSystem
    rw [hsize,Nat.card_fin] at h
    omega
  let e := Finite.equivFinOfCardEq hs
  let f3 := e.permCongrHom.toMonoidHom.comp T.subtype
  have hf3 : Function.Injective f3 := e.permCongrHom.injective.comp Subtype.val_injective
  obtain ⟨f5,hf5⟩ := nine_diagonal_signed_has_five_label_action U hB hsize hdiag
  let Axes := {N : Subgroup U // N.Normal}
  let : Fintype Axes := Fintype.ofFinite _
  let coeff (N : Axes) : ℕ := letI := N.property
    Nat.card ((U ⧸ N.val) ≃* (U ⧸ N.val)) + 1
  refine ⟨f3.range,f5.range,∑ N : Axes, coeff N,fun b J => ?_⟩
  let L := 3^(b/3)*Nat.card (OrbitQuotientMap J f3.range)
  let H := Nat.card (OrbitQuotientMap J f5.range)
  have haxis (N : Axes) : letI := N.property
      Nat.card ({f : J →* U ⧸ N.val // Function.Surjective f}) ≤ coeff N*(L+H) := by
    let := N.property
    by_cases hn : E ≤ N.val
    · let f : U ⧸ E →* U ⧸ N.val := QuotientGroup.lift E (QuotientGroup.mk' N.val)
        (by rwa [QuotientGroup.ker_mk'])
      have hf : Function.Surjective f := by
        intro a
        obtain ⟨u,rfl⟩ := QuotientGroup.mk'_surjective N.val a
        exact ⟨QuotientGroup.mk' E u,rfl⟩
      have h := card_surjective_le_card_orbitQuotientMap (π := f) hf J
      rw [orbit_quotient_maps_congr J (MonoidHom.ofInjective hf5)] at h
      have hc : 0 < coeff N := Nat.succ_pos _
      exact h.trans ((Nat.le_add_left _ _).trans (Nat.le_mul_of_pos_left _ hc))
    · have h := nine_diagonal_retained_epimorphisms_le U hB hsize hdiag hreflection N.val hn J
      rw [orbit_quotient_maps_congr J (MonoidHom.ofInjective hf3)] at h
      have h' : Nat.card ({f : J →* U ⧸ N.val // Function.Surjective f}) ≤ Nat.card ((U ⧸ N.val) ≃* (U ⧸ N.val))*L := by
        apply h.trans_eq
        dsimp [L]
        ac_rfl
      have hc : Nat.card ((U ⧸ N.val) ≃* (U ⧸ N.val)) ≤ coeff N := Nat.le_add_right _ _
      exact h'.trans (Nat.mul_le_mul hc (Nat.le_add_right _ _))
  let (N : Axes) : Finite (letI := N.property
      {f : J →* U ⧸ N.val // Function.Surjective f}) := by
    let := N.property
    let : Finite (J →* U ⧸ N.val) := Finite.of_injective
      (fun f : J →* U ⧸ N.val => (f : J → U ⧸ N.val)) DFunLike.coe_injective
    infer_instance
  rw [OrbitQuotientMap,Nat.card_sigma]
  apply (Finset.sum_le_sum (fun N _ => haxis N)).trans_eq
  rw [Finset.sum_mul]

end Erdos1162
end M1015
