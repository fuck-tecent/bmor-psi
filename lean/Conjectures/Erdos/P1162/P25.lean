import Conjectures.Erdos.P1162.P06
import Conjectures.Erdos.P1162.P09
import Conjectures.Erdos.P1162.P12
import Conjectures.Erdos.P1162.P14
import Conjectures.Erdos.P1162.P15
import Conjectures.Erdos.P1162.P17
import Conjectures.Erdos.P1162.P18
import Conjectures.Erdos.P1162.P19
import Conjectures.Erdos.P1162.P20
import Conjectures.Erdos.P1162.P21
import Mathlib.Algebra.BigOperators.Group.Finset.Pi
import Mathlib.Algebra.Module.Submodule.Defs
import Mathlib.GroupTheory.Abelianization.Defs
import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.GroupTheory.Exponent
import Mathlib.LinearAlgebra.Pi
import Mathlib.Tactic

/-
Adapted from plasma-ai/erdos-1162 (Apache-2.0 License).
-/

section M150
namespace Erdos1162.ExtraspecialBinaryModule

open ExtraspecialBlock
open BinaryPermutationGeneration

def moduleMask (i : Fin 15) : BitVec 256 := spanMask (moduleBasis i)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem p150_orbitBasis_check (a : Fin 256) :
    let row := orbitBasis a
    (row.2.all fun w => blockWordMask.testBit w.val) = true ∧
      spanMask (row.2.map fun w => actWord w (BitVec.ofFin a)) = moduleMask row.1 ∧
      inMask (moduleMask row.1) (BitVec.ofFin a) = true := by
  revert a
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem p150_joinBasis_check (i j : Fin 15) :
    let row := joinBasis i j
    (row.2.all fun (x,y) => inMask (moduleMask i) x && inMask (moduleMask j) y) = true ∧
      row.2.map (fun (x,y) => x ^^^ y) = moduleBasis row.1 ∧
      moduleMask i ||| moduleMask row.1 = moduleMask row.1 ∧
      moduleMask j ||| moduleMask row.1 = moduleMask row.1 := by
  revert i j
  decide +kernel

theorem vector_actWord_mem (M : Submodule (ZMod 2) (Fin 8 → ZMod 2))
    (hM : Stable finBlock M) {a : BitVec 8} (ha : vector a ∈ M)
    {w : Fin 128} (hw : w ∈ actionWords) : vector (actWord w a) ∈ M := by
  let g : finBlock := ⟨TreeSylowEight.action (TreeSylowEight.word w),(mem_actionWords _).mp hw⟩
  have he : vector (actWord w a) = shift g⁻¹ (vector a) := by
    funext i
    rw [vector_actWord,shift_apply,inv_inv]
    rfl
  rw [he]
  exact hM g⁻¹ (vector a) ha

private theorem orbit_basis_mem (M : Submodule (ZMod 2) (Fin 8 → ZMod 2))
    (hM : Stable finBlock M) {a : BitVec 8} (ha : vector a ∈ M) :
    ∀ b : BitVec 8, inMask (moduleMask (orbitBasis a.toFin).1) b = true → vector b ∈ M := by
  intro b hb
  obtain ⟨hw,hrow,_⟩ := p150_orbitBasis_check a.toFin
  rw [BitVec.ofFin_toFin] at hrow
  rw [← hrow,inMask_span] at hb
  apply codedSpan_mem M _ ?_ b hb
  intro x hx
  obtain ⟨w,hw',rfl⟩ := List.mem_map.mp hx
  exact vector_actWord_mem M hM ha
    (List.mem_filter.mpr ⟨List.mem_finRange _,List.all_eq_true.mp hw w hw'⟩)

private theorem join_basis_mem (M : Submodule (ZMod 2) (Fin 8 → ZMod 2))
    (i j : Fin 15) (hi : ∀ b : BitVec 8, inMask (moduleMask i) b = true → vector b ∈ M)
    (hj : ∀ b : BitVec 8, inMask (moduleMask j) b = true → vector b ∈ M) :
    ∀ b : BitVec 8, inMask (moduleMask (joinBasis i j).1) b = true → vector b ∈ M := by
  intro b hb
  obtain ⟨hw,hrow,_,_⟩ := p150_joinBasis_check i j
  change inMask (spanMask _) b = true at hb
  rw [← hrow,inMask_span] at hb
  apply codedSpan_mem M _ ?_ b hb
  intro x hx
  obtain ⟨⟨a,c⟩,hac,rfl⟩ := List.mem_map.mp hx
  have h := Bool.and_eq_true_iff.mp (List.all_eq_true.mp hw (a,c) hac)
  rw [vector_xor]
  exact M.add_mem (hi _ h.1) (hj _ h.2)

private def p150_rowFinset (i : Fin 15) : Finset (BitVec 8) := (codedSpan (moduleBasis i)).toFinset

private theorem p150_mem_rowFinset (i : Fin 15) (a : BitVec 8) :
    a ∈ p150_rowFinset i ↔ inMask (moduleMask i) a = true := by
  rw [p150_rowFinset,List.mem_toFinset,moduleMask,inMask_span]

theorem exists_moduleMask (M : Submodule (ZMod 2) (Fin 8 → ZMod 2))
    (hM : Stable finBlock M) :
    ∃ i : Fin 15, ∀ a : BitVec 8, vector a ∈ M ↔ inMask (moduleMask i) a = true := by
  classical
  let compatible := Finset.univ.filter fun i : Fin 15 =>
    ∀ a : BitVec 8, inMask (moduleMask i) a = true → vector a ∈ M
  have hzero : (orbitBasis (0 : BitVec 8).toFin).1 ∈ compatible := by
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_univ _,orbit_basis_mem M hM (by rw [vector_zero]; exact M.zero_mem)⟩
  obtain ⟨i,hi,hmax⟩ := Finset.exists_max_image compatible (fun j => (p150_rowFinset j).card) ⟨_,hzero⟩
  have hi' := (Finset.mem_filter.mp hi).2
  refine ⟨i,fun a => ⟨fun ha => ?_,hi' a⟩⟩
  by_contra hnot
  let j := (orbitBasis a.toFin).1
  let k := (joinBasis i j).1
  have hj : ∀ a' : BitVec 8, inMask (moduleMask j) a' = true → vector a' ∈ M :=
    orbit_basis_mem M hM ha
  have hk : k ∈ compatible := Finset.mem_filter.mpr ⟨Finset.mem_univ _,join_basis_mem M i j hi' hj⟩
  obtain ⟨_,_,hik,hjk⟩ := p150_joinBasis_check i j
  have hsubset : p150_rowFinset i ⊆ p150_rowFinset k := fun v hv =>
    (p150_mem_rowFinset _ _).mpr (mask_transfer hik ((p150_mem_rowFinset _ _).mp hv))
  have haj : inMask (moduleMask j) a = true := by
    simpa using (p150_orbitBasis_check a.toFin).2.2
  have hak := (p150_mem_rowFinset k a).mpr (mask_transfer hjk haj)
  exact (Nat.not_lt_of_ge (hmax k hk))
    (Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsubset,fun he =>
      hnot ((p150_mem_rowFinset _ _).mp (he.symm ▸ hak))⟩))

end Erdos1162.ExtraspecialBinaryModule
end M150

section M159
open Equiv MulAction

namespace Erdos1162

private theorem eq_bot_of_card_le_one {X : Type*} [Finite X] (hX : Nat.card X ≤ 1)
    {U : Subgroup (Perm X)} (N : Subgroup U) : N = ⊥ := by
  have : Subsingleton X := Finite.card_le_one_iff_subsingleton.mp hX
  rw [Subgroup.eq_bot_iff_forall]
  intro x _
  ext y
  exact Subsingleton.elim _ _

private theorem normalGenerationNumber_le_card_div_four_of_card_le (n : ℕ) :
    ∀ (X : Type) [Finite X], Nat.card X ≤ n → ∀ U : Subgroup (Perm X), IsPretransitive U X →
      IsPGroup 2 U → ∀ (N : Subgroup U) [N.Normal], N ≤ commutator U →
        normalGenerationNumber N ≤ Nat.card X / 4 := by
  induction n with
  | zero =>
    intro X _ hX U _ _ N _ _
    rw [eq_bot_of_card_le_one (hX.trans zero_le_one) N, normalGenerationNumber_bot]
    exact Nat.zero_le _
  | succ n ih =>
    intro X _ hXn U hU hUp N _ hN
    rcases le_or_gt (Nat.card X) 1 with hX1 | hX1
    · rw [eq_bot_of_card_le_one hX1 N, normalGenerationNumber_bot]
      exact Nat.zero_le _

    let J := Fin (Nat.card X / 2)
    obtain ⟨C, hJ, hJp⟩ :=
      exists_cyclicBlockCoordinates_of_isPGroup hX1 hU hUp J (by simp [J])
    have : Finite J := C.finite_index
    have hXJ : Nat.card X = 2 * Nat.card J := C.card_eq

    have hρ := C.blockPerm.rangeRestrict_surjective
    have hNρ : N.map C.blockPerm.rangeRestrict ≤ commutator C.blockPerm.range := by
      rw [← map_commutator_of_surjective hρ]
      exact Subgroup.map_mono hN
    by_cases hsq : ∀ u : U, C.blockPerm u ^ 2 = 1
    · 
      have hdvd (σ : C.blockPerm.range) : orderOf σ ∣ 2 := by
        obtain ⟨_, u, rfl⟩ := σ
        rw [← Subgroup.orderOf_coe]
        exact orderOf_dvd_of_pow_eq_one (hsq u)
      have hcomm (u v : U) : C.blockPerm u * C.blockPerm v = C.blockPerm v * C.blockPerm u :=
        congrArg Subtype.val (Commute.of_orderOf_dvd_two hdvd ⟨_, u, rfl⟩ ⟨_, v, rfl⟩).eq
      have hbot : commutator C.blockPerm.range = ⊥ := by
        rw [commutator_def, Subgroup.commutator_eq_bot_iff_le_centralizer]
        rintro ⟨_, u, rfl⟩ -
        rw [Subgroup.mem_centralizer_iff]
        rintro ⟨_, v, rfl⟩ -
        exact Subtype.ext (hcomm v u)
      have hNK : N ≤ C.blockKernel := by
        intro x hx
        have h1 := hNρ (Subgroup.mem_map_of_mem C.blockPerm.rangeRestrict hx)
        rw [hbot, Subgroup.mem_bot] at h1
        change x ∈ C.blockPerm.ker
        rw [← MonoidHom.ker_rangeRestrict]
        exact MonoidHom.mem_ker.mpr h1
      rcases le_or_gt (Nat.card J) 1 with hJ1 | hJ1
      · 
        have : Subsingleton J := Finite.card_le_one_iff_subsingleton.mp hJ1
        have hUK (u : U) : u ∈ C.blockKernel :=
          C.mem_blockKernel.mpr fun _ => Subsingleton.elim _ _
        have hU1 : commutator U = ⊥ := by
          rw [commutator_def, Subgroup.commutator_eq_bot_iff_le_centralizer]
          intro u _
          rw [Subgroup.mem_centralizer_iff]
          intro v _
          exact congrArg Subtype.val
            (C.blockKernel_isMulCommutative.is_comm.comm ⟨v, hUK v⟩ ⟨u, hUK u⟩)
        rw [le_bot_iff.mp (hN.trans hU1.le), normalGenerationNumber_bot]
        exact Nat.zero_le _

      have : Nontrivial J := Finite.one_lt_card_iff_nontrivial.mp hJ1
      obtain ⟨i, j, hij⟩ := exists_pair_ne J
      obtain ⟨⟨σ, hσ⟩, hσij⟩ := hJ.exists_smul_eq i j
      obtain ⟨g, rfl⟩ := MonoidHom.mem_range.mp hσ
      have hg1 : C.blockPerm g ≠ 1 := by
        intro h
        apply hij
        have hgij : C.blockPerm g i = j := hσij
        rwa [h, Perm.one_apply] at hgij
      have hfree (k : J) : C.blockPerm g k ≠ k := by
        intro hk
        refine hg1 (eq_one_of_mem_centralizer_of_apply_eq hJ ?_ hk)
        rw [Subgroup.mem_centralizer_iff]
        intro τ hτ
        obtain ⟨v, rfl⟩ := MonoidHom.mem_range.mp hτ
        exact hcomm v g
      calc normalGenerationNumber N ≤ Nat.card J / 2 :=
            C.normalGen_le_div_of_free_top N hNK g (orderOf_eq_prime (hsq g) hg1) hfree
        _ = Nat.card X / 4 := by omega
    · 
      have hK : normalGenerationNumber (N ⊓ C.blockPerm.rangeRestrict.ker) ≤ Nat.card J / 4 := by
        rw [MonoidHom.ker_rangeRestrict]
        exact C.normalGenerationNumber_le_card_div_four hUp hJ hsq inf_le_right
      have : (N.map C.blockPerm.rangeRestrict).Normal := Subgroup.Normal.map inferInstance _ hρ
      have hQ : normalGenerationNumber (N.map C.blockPerm.rangeRestrict) ≤ Nat.card J / 4 :=
        ih J (by omega) C.blockPerm.range hJ hJp _ hNρ
      have := normalGenerationNumber_le_add_of_le _ hρ N hK hQ
      omega

theorem normalGenerationNumber_le_card_div_four_of_le_commutator {X : Type} [Finite X]
    {U : Subgroup (Perm X)} (hU : IsPretransitive U X) (hUp : IsPGroup 2 U) {N : Subgroup U}
    [N.Normal] (hN : N ≤ commutator U) : normalGenerationNumber N ≤ Nat.card X / 4 :=
  normalGenerationNumber_le_card_div_four_of_card_le (Nat.card X) X le_rfl U hU hUp N hN

end Erdos1162
end M159

section M167
open Equiv

namespace Erdos1162.TreeSylowEight

theorem finBlock_of_exceptional_mask {G : Subgroup Element}
    (h : maskRow exceptionalSectionMask = IndexTwoCensus.members G) :
    G.map elementPermutation = ExtraspecialBlock.finBlock := by
  have hm (g : Element) : g ∈ G ↔
      ExtraspecialBlock.blockWordMask.testBit g.val.val = true := by
    rw [← IndexTwoCensus.mem_members,← h,mem_maskRow]
    have hi := g.val.isLt
    unfold maskHas exceptionalSectionMask ExtraspecialBlock.blockWordMask
    change ((BitVec.ofNat 128 259199474627786946894132321794119434435).getLsbD g.val.val = true) ↔ _
    rw [BitVec.getLsbD_ofNat]
    simp only [hi,decide_true,Bool.true_and]
  ext p
  rw [ExtraspecialBlock.mem_finBlock_iff_exists_masked_word]
  constructor
  · rintro ⟨g,hg,rfl⟩
    exact ⟨g.val,(hm g).mp hg,rfl⟩
  · rintro ⟨w,hw,rfl⟩
    exact ⟨⟨w⟩,(hm ⟨w⟩).mpr hw,rfl⟩

theorem normal_eq_top_of_same_mask {G : Subgroup Element} (N : Subgroup G) {m : Mask}
    (hG : maskRow m = IndexTwoCensus.members G)
    (hN : maskRow m = IndexTwoCensus.members (N.map G.subtype)) : N = ⊤ := by
  apply Subgroup.map_injective G.subtype_injective
  rw [← MonoidHom.range_eq_map,G.range_subtype]
  ext g
  rw [← IndexTwoCensus.mem_members,← hN,← IndexTwoCensus.mem_members,← hG]

set_option maxHeartbeats 1000000 in
theorem map_eq_conj_of_transport {K : Subgroup (Perm (Fin 8))} {G : Subgroup Element}
    {p : Perm (Fin 8)} (e : K ≃* G)
    (h : ∀ k : K, elementPermutation (e k).val = MulAut.conj p k.val) :
    G.map elementPermutation = K.map (MulAut.conj p).toMonoidHom := by
  apply le_antisymm
  · intro g hg
    obtain ⟨x,hx,hxg⟩ := Subgroup.mem_map.mp hg
    obtain ⟨k,hk⟩ := e.surjective ⟨x,hx⟩
    have hval : (e k).val = x := congrArg Subtype.val hk
    refine Subgroup.mem_map.mpr ⟨k.val,k.property,?_⟩
    calc
      MulAut.conj p k.val = elementPermutation (e k).val := (h k).symm
      _ = elementPermutation x := congrArg elementPermutation hval
      _ = g := hxg
  · intro g hg
    obtain ⟨k,hk,hkg⟩ := Subgroup.mem_map.mp hg
    exact Subgroup.mem_map.mpr ⟨(e ⟨k,hk⟩).val,(e ⟨k,hk⟩).property,(h ⟨k,hk⟩).trans hkg⟩

end Erdos1162.TreeSylowEight
end M167

section M179
namespace Erdos1162.TreeSylowEight

private theorem layer_certificates (s : List Mask) (hs : s ∈ fastMaskLayers) :
    ∃ rs : List FastRow, rs.map FastRow.mask = s ∧ List.Forall (fun r => r.checked ∧
      ∀ entry ∈ r.extensions, entry.2 ∈ fastMasks) rs := by
  simp only [fastMaskLayers,List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨_,fastRows0_masks,fastRows0_checks⟩
  · exact ⟨_,fastRows1_masks,fastRows1_checks⟩
  · exact ⟨_,fastRows2_masks,fastRows2_checks⟩
  · exact ⟨_,fastRows3_masks,fastRows3_checks⟩
  · exact ⟨_,fastRows4_masks,fastRows4_checks⟩
  · exact ⟨_,fastRows5_masks,fastRows5_checks⟩
  · exact ⟨_,fastRows6_masks,fastRows6_checks⟩
  · exact ⟨_,fastRows7_masks,fastRows7_checks⟩

theorem fast_census_complete (N : Subgroup Element) :
    ∃ m ∈ fastMasks, IndexTwoCensus.members N = maskRow m := by
  refine mask_complete_of_local fastMasks (fastMasks0_subset (by decide +kernel)) ?_ N
  intro m hm ⟨H,hH⟩
  obtain ⟨s,hs,hms⟩ := List.mem_flatten.mp hm
  obtain ⟨rs,hrs,hchecks⟩ := layer_certificates s hs
  rw [← hrs] at hms
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hms
  have hrcheck := List.forall_iff_forall_mem.mp hchecks r hr
  exact r.closesAt hrcheck.1 hH fastMasks hrcheck.2

end Erdos1162.TreeSylowEight
end M179

section M182
namespace Erdos1162.TreeSylowEight

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def largeSectionMasks : List Mask :=
  [fastMasks4, fastMasks5, fastMasks6, fastMasks7].flatten

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def transitiveSectionMasks : List Mask := [
  1329228154319216616833724994933489665,
  1329228154396285637816213575055704065,
  1329233066390339100406480617145892865,
  1329233066397139308114797905559158785,
  1329233066426040190983231123104989185,
  1329233066542068735465755009261502465,
  1329238136992437781851168549229297665,
  1329238137067098395927954361222692865,
  1329390265042636653005647610848477185,
  1329877032892535105980704770106589185,
  1370766370730566338989111034758825985,
  1370928719139380612372800598765471745,
  1371101031726976075570015147876419585,
  1412477155984005239706082888122896385,
  1412953942478099920762061462425309185,
  1495381497734212667060461582776541185,
  1495706174898938701301939868760285185,
  1496030614147063435384185466285727745,
  3987683987355654313130175348250509315,
  3987683987586861376077641088617152515,
  3987684225272255613289408036708810755,
  3987699199161950357464239144500723715,
  3987699199166483829341840497969201155,
  3987699199394078281930752086142615555,
  3988657543016629815536144829285138435,
  4050235191345198725203904916502612995,
  4236914240279146157155780048290066435,
  4237888033856722959720982217782996995,
  4988499503946589572771001576225554435,
  5316917053745086719084157785325174785,
  5316917053780787809728396314997161985,
  6646146317219326225412928430176993285,
  6646146317342154977603769604746772485,
  21267648249473872990920982019843293185,
  21267648249481579892993997085998055425,
  22596881315871465646218128813266567185,
  22596881316052096164145836422928007185,
  79753679747094952374228423616820674755,
  86399819726020145646426823719072563265,
  86399819726176692095297503647445811265,
  86399822895146032309320962660651499585,
  86399824875898641093384605432000020545,
  86399824876007869430158812029743267905,
  86399830025680658593111346081116979265,
  86399830025759852679065733246578851905,
  86399830025838125903501073210765475905,
  86608328059033922603608154638618470465,
  87077460221020038291127261229920453185,
  87729050574018298125167419346487607425,
  112984386376317983100976908038895042645,
  112984393110505476621760991029152972885,
  113870524904410819303781803146819054165,
  139568939557416166654899741329436180585,
  139568947876373230652655188653312573545,
  139568947876500663712225096350679695465,
  139568947876555277880612199649551319145,
  139568951441640543794550380363545313385,
  140116268732151132014330720707198675305,
  140350834813144189858090274002849666665,
  171470411456254459280797557521211457665,
  171470411456333936708685748869462491265,
  171470416685312873546037391951172468865,
  171470416685393271835444630500698751105,
  171470416685469136652974267696756555905,
  171470421676767212724991745183843352705,
  171470898245305884702344346232205869185,
  171595026580938773238447340820273043585,
  171595523590343997248411934497397282945,
  171658074537847838659917626931157410945,
  171814451928966824064914367969218413185,
  199384199367737380935571059042051686505,
  255211776141441797768703006697158868995,
  259199459178058595216242376754667192515,
  259199459178059516077761423955942441155,
  259199459178294335751067443848502313155,
  259199463931748346072102632368310845635,
  259199474627550285497788207499009065155,
  259199474627623104388971011897504563395,
  259199474627786946894132321794119434435,
  259512229402444357352478392854987422915,
  260215927645423530883757052741940396995,
  338953138925153547590470800371487867135,
  338953159128334988727876886729473392895,
  338953159128644469015403805423079260415,
  340282366920938463463374607431768211455]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem fastMasks0_card_le_eight :
    ∀ m ∈ fastMasks0, (maskRow m).card ≤ 8 := by
  apply all_decide_sound
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem fastMasks1_card_le_eight :
    ∀ m ∈ fastMasks1, (maskRow m).card ≤ 8 := by
  apply all_decide_sound
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem fastMasks2_card_le_eight :
    ∀ m ∈ fastMasks2, (maskRow m).card ≤ 8 := by
  apply all_decide_sound
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem fastMasks3_card_le_eight :
    ∀ m ∈ fastMasks3, (maskRow m).card ≤ 8 := by
  apply all_decide_sound
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem fastMasks0_transitive_covered :
    ∀ m ∈ fastMasks0, TransitiveMask m → m ∈ transitiveSectionMasks := by
  apply all_decide_sound
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem fastMasks1_transitive_covered :
    ∀ m ∈ fastMasks1, TransitiveMask m → m ∈ transitiveSectionMasks := by
  apply all_decide_sound
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem fastMasks2_transitive_covered :
    ∀ m ∈ fastMasks2, TransitiveMask m → m ∈ transitiveSectionMasks := by
  apply all_decide_sound
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem fastMasks3_transitive_covered :
    ∀ m ∈ fastMasks3, TransitiveMask m → m ∈ transitiveSectionMasks := by
  apply all_decide_sound
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem fastMasks4_transitive_covered :
    ∀ m ∈ fastMasks4, TransitiveMask m → m ∈ transitiveSectionMasks := by
  apply all_decide_sound
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem fastMasks5_transitive_covered :
    ∀ m ∈ fastMasks5, TransitiveMask m → m ∈ transitiveSectionMasks := by
  apply all_decide_sound
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem fastMasks6_transitive_covered :
    ∀ m ∈ fastMasks6, TransitiveMask m → m ∈ transitiveSectionMasks := by
  apply all_decide_sound
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem fastMasks7_transitive_covered :
    ∀ m ∈ fastMasks7, TransitiveMask m → m ∈ transitiveSectionMasks := by
  apply all_decide_sound
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem fastMasks_large_covered :
    ∀ m ∈ fastMasks, m ∈ largeSectionMasks ∨ (maskRow m).card ≤ 8 := by
  intro m hm
  obtain ⟨layer, hl, hml⟩ := List.mem_flatten.mp hm
  simp only [fastMaskLayers, List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inr (fastMasks0_card_le_eight m hml)
  · exact Or.inr (fastMasks1_card_le_eight m hml)
  · exact Or.inr (fastMasks2_card_le_eight m hml)
  · exact Or.inr (fastMasks3_card_le_eight m hml)
  all_goals
    left
    exact List.mem_flatten.mpr ⟨_, by simp, hml⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem fastMasks_transitive_covered :
    ∀ m ∈ fastMasks, TransitiveMask m → m ∈ transitiveSectionMasks := by
  intro m hm ht
  obtain ⟨layer, hl, hml⟩ := List.mem_flatten.mp hm
  simp only [fastMaskLayers, List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact fastMasks0_transitive_covered m hml ht
  · exact fastMasks1_transitive_covered m hml ht
  · exact fastMasks2_transitive_covered m hml ht
  · exact fastMasks3_transitive_covered m hml ht
  · exact fastMasks4_transitive_covered m hml ht
  · exact fastMasks5_transitive_covered m hml ht
  · exact fastMasks6_transitive_covered m hml ht
  · exact fastMasks7_transitive_covered m hml ht

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def sectionBlock0 : SectionBlock := ⟨1329228154319216616833724994933489665, []⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def sectionBlock1 : SectionBlock := ⟨1329228154396285637816213575055704065, []⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def sectionBlock2 : SectionBlock := ⟨1329233066390339100406480617145892865, []⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def sectionBlock3 : SectionBlock := ⟨1329233066397139308114797905559158785, []⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def sectionBlock4 : SectionBlock := ⟨1329233066426040190983231123104989185, []⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def sectionBlock5 : SectionBlock := ⟨1329233066542068735465755009261502465, []⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def sectionBlock6 : SectionBlock := ⟨1329238136992437781851168549229297665, []⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def sectionBlock7 : SectionBlock := ⟨1329238137067098395927954361222692865, []⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def sectionBlock8 : SectionBlock := ⟨1329390265042636653005647610848477185, []⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def sectionBlock9 : SectionBlock := ⟨1329877032892535105980704770106589185, []⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def sectionBlock10 : SectionBlock := ⟨1370766370730566338989111034758825985, []⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def sectionBlock11 : SectionBlock := ⟨1370928719139380612372800598765471745, [
  (1370928719139380612372800598765471745, .rank rankRow0 rankRow0_checked)]⟩

set_option maxRecDepth 60000 in
set_option maxHeartbeats 100000000 in
private theorem dk_b182_0 :
    (sectionBlock0.checked largeSectionMasks) ∧
    (sectionBlock1.checked largeSectionMasks) ∧
    (sectionBlock2.checked largeSectionMasks) ∧
    (sectionBlock3.checked largeSectionMasks) ∧
    (sectionBlock4.checked largeSectionMasks) ∧
    (sectionBlock5.checked largeSectionMasks) ∧
    (sectionBlock6.checked largeSectionMasks) ∧
    (sectionBlock7.checked largeSectionMasks) ∧
    (sectionBlock8.checked largeSectionMasks) ∧
    (sectionBlock9.checked largeSectionMasks) ∧
    (sectionBlock10.checked largeSectionMasks) ∧
    (sectionBlock11.checked largeSectionMasks) :=
  ⟨(by
    apply SectionBlock.check_sound
    decide +kernel),
  (by
    apply SectionBlock.check_sound
    decide +kernel),
  (by
    apply SectionBlock.check_sound
    decide +kernel),
  (by
    apply SectionBlock.check_sound
    decide +kernel),
  (by
    apply SectionBlock.check_sound
    decide +kernel),
  (by
    apply SectionBlock.check_sound
    decide +kernel),
  (by
    apply SectionBlock.check_sound
    decide +kernel),
  (by
    apply SectionBlock.check_sound
    decide +kernel),
  (by
    apply SectionBlock.check_sound
    decide +kernel),
  (by
    apply SectionBlock.check_sound
    decide +kernel),
  (by
    apply SectionBlock.check_sound
    decide +kernel),
  (by
    apply SectionBlock.check_sound
    decide +kernel)⟩
abbrev sectionBlock0_checked : sectionBlock0.checked largeSectionMasks := dk_b182_0.1
abbrev sectionBlock1_checked : sectionBlock1.checked largeSectionMasks := dk_b182_0.2.1
abbrev sectionBlock2_checked : sectionBlock2.checked largeSectionMasks := dk_b182_0.2.2.1
abbrev sectionBlock3_checked : sectionBlock3.checked largeSectionMasks := dk_b182_0.2.2.2.1
abbrev sectionBlock4_checked : sectionBlock4.checked largeSectionMasks := dk_b182_0.2.2.2.2.1
abbrev sectionBlock5_checked : sectionBlock5.checked largeSectionMasks := dk_b182_0.2.2.2.2.2.1
abbrev sectionBlock6_checked : sectionBlock6.checked largeSectionMasks := dk_b182_0.2.2.2.2.2.2.1
abbrev sectionBlock7_checked : sectionBlock7.checked largeSectionMasks := dk_b182_0.2.2.2.2.2.2.2.1
abbrev sectionBlock8_checked : sectionBlock8.checked largeSectionMasks := dk_b182_0.2.2.2.2.2.2.2.2.1
abbrev sectionBlock9_checked : sectionBlock9.checked largeSectionMasks := dk_b182_0.2.2.2.2.2.2.2.2.2.1
abbrev sectionBlock10_checked : sectionBlock10.checked largeSectionMasks := dk_b182_0.2.2.2.2.2.2.2.2.2.2.1
abbrev sectionBlock11_checked : sectionBlock11.checked largeSectionMasks := dk_b182_0.2.2.2.2.2.2.2.2.2.2.2


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def sectionBlock12 : SectionBlock := ⟨1371101031726976075570015147876419585, [
  (1371101031726976075570015147876419585, .rank rankRow1 rankRow1_checked)]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def sectionBlock13 : SectionBlock := ⟨1412477155984005239706082888122896385, [
  (1412477155984005239706082888122896385, .rank rankRow2 rankRow2_checked)]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def sectionBlock14 : SectionBlock := ⟨1412953942478099920762061462425309185, [
  (1412953942478099920762061462425309185, .rank rankRow3 rankRow3_checked)]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def sectionBlock15 : SectionBlock := ⟨1495381497734212667060461582776541185, []⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def sectionBlock16 : SectionBlock := ⟨1495706174898938701301939868760285185, [
  (1495706174898938701301939868760285185, .rank rankRow4 rankRow4_checked)]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def sectionBlock17 : SectionBlock := ⟨1496030614147063435384185466285727745, [
  (1496030614147063435384185466285727745, .rank rankRow5 rankRow5_checked)]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def sectionBlock18 : SectionBlock := ⟨3987683987355654313130175348250509315, []⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def sectionBlock19 : SectionBlock := ⟨3987683987586861376077641088617152515, []⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def sectionBlock20 : SectionBlock := ⟨3987684225272255613289408036708810755, [
  (3987684225272255613289408036708810755, .rank rankRow6 rankRow6_checked)]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def sectionBlock21 : SectionBlock := ⟨3987699199161950357464239144500723715, []⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def sectionBlock22 : SectionBlock := ⟨3987699199166483829341840497969201155, [
  (3987699199166483829341840497969201155, .rank rankRow7 rankRow7_checked)]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def sectionBlock23 : SectionBlock := ⟨3987699199394078281930752086142615555, [
  (3987699199394078281930752086142615555, .rank rankRow8 rankRow8_checked)]⟩

set_option maxRecDepth 60000 in
set_option maxHeartbeats 100000000 in
private theorem dk_b182_1 :
    (sectionBlock12.checked largeSectionMasks) ∧
    (sectionBlock13.checked largeSectionMasks) ∧
    (sectionBlock14.checked largeSectionMasks) ∧
    (sectionBlock15.checked largeSectionMasks) ∧
    (sectionBlock16.checked largeSectionMasks) ∧
    (sectionBlock17.checked largeSectionMasks) ∧
    (sectionBlock18.checked largeSectionMasks) ∧
    (sectionBlock19.checked largeSectionMasks) ∧
    (sectionBlock20.checked largeSectionMasks) ∧
    (sectionBlock21.checked largeSectionMasks) ∧
    (sectionBlock22.checked largeSectionMasks) ∧
    (sectionBlock23.checked largeSectionMasks) :=
  ⟨(by
    apply SectionBlock.check_sound
    decide +kernel),
  (by
    apply SectionBlock.check_sound
    decide +kernel),
  (by
    apply SectionBlock.check_sound
    decide +kernel),
  (by
    apply SectionBlock.check_sound
    decide +kernel),
  (by
    apply SectionBlock.check_sound
    decide +kernel),
  (by
    apply SectionBlock.check_sound
    decide +kernel),
  (by
    apply SectionBlock.check_sound
    decide +kernel),
  (by
    apply SectionBlock.check_sound
    decide +kernel),
  (by
    apply SectionBlock.check_sound
    decide +kernel),
  (by
    apply SectionBlock.check_sound
    decide +kernel),
  (by
    apply SectionBlock.check_sound
    decide +kernel),
  (by
    apply SectionBlock.check_sound
    decide +kernel)⟩
abbrev sectionBlock12_checked : sectionBlock12.checked largeSectionMasks := dk_b182_1.1
abbrev sectionBlock13_checked : sectionBlock13.checked largeSectionMasks := dk_b182_1.2.1
abbrev sectionBlock14_checked : sectionBlock14.checked largeSectionMasks := dk_b182_1.2.2.1
abbrev sectionBlock15_checked : sectionBlock15.checked largeSectionMasks := dk_b182_1.2.2.2.1
abbrev sectionBlock16_checked : sectionBlock16.checked largeSectionMasks := dk_b182_1.2.2.2.2.1
abbrev sectionBlock17_checked : sectionBlock17.checked largeSectionMasks := dk_b182_1.2.2.2.2.2.1
abbrev sectionBlock18_checked : sectionBlock18.checked largeSectionMasks := dk_b182_1.2.2.2.2.2.2.1
abbrev sectionBlock19_checked : sectionBlock19.checked largeSectionMasks := dk_b182_1.2.2.2.2.2.2.2.1
abbrev sectionBlock20_checked : sectionBlock20.checked largeSectionMasks := dk_b182_1.2.2.2.2.2.2.2.2.1
abbrev sectionBlock21_checked : sectionBlock21.checked largeSectionMasks := dk_b182_1.2.2.2.2.2.2.2.2.2.1
abbrev sectionBlock22_checked : sectionBlock22.checked largeSectionMasks := dk_b182_1.2.2.2.2.2.2.2.2.2.2.1
abbrev sectionBlock23_checked : sectionBlock23.checked largeSectionMasks := dk_b182_1.2.2.2.2.2.2.2.2.2.2.2


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def sectionBlock24 : SectionBlock := ⟨3988657543016629815536144829285138435, [
  (3988657543016629815536144829285138435, .rank rankRow9 rankRow9_checked)]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def sectionBlock25 : SectionBlock := ⟨4050235191345198725203904916502612995, [
  (1350078397115066241734634972167537665, .rank rankRow10 rankRow10_checked),
  (1370928719139380612372800598765471745, .rank rankRow11 rankRow11_checked),
  (3987684225272255613289408036708810755, .rank rankRow12 rankRow12_checked),
  (4050235191345198725203904916502612995, .rank rankRow13 rankRow13_checked)]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def sectionBlock26 : SectionBlock := ⟨4236914240279146157155780048290066435, [
  (4236914240279146157155780048290066435, .rank rankRow14 rankRow14_checked)]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def sectionBlock27 : SectionBlock := ⟨4237888033856722959720982217782996995, [
  (1412629344618907653240327405927665665, .rank rankRow15 rankRow15_checked),
  (1412953942478099920762061462425309185, .rank rankRow16 rankRow16_checked),
  (1495706174898938701301939868760285185, .rank rankRow17 rankRow17_checked),
  (1496030614147063435384185466285727745, .rank rankRow18 rankRow18_checked),
  (3987684225272255613289408036708810755, .rank rankRow19 rankRow19_checked),
  (3988657543016629815536144829285138435, .rank rankRow20 rankRow20_checked),
  (4236914240279146157155780048290066435, .rank rankRow21 rankRow21_checked),
  (4237888033856722959720982217782996995, .rank rankRow22 rankRow22_checked)]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def sectionBlock28 : SectionBlock := ⟨4988499503946589572771001576225554435, [
  (1662833167982196524257000525408518145, .rank rankRow23 rankRow23_checked),
  (1996438260950101013159476323667705857, .rank rankRow24 rankRow24_checked),
  (3987684225042876106063574181447991299, .rank rankRow25 rankRow25_checked),
  (4988499503946589572771001576225554435, .rank rankRow26 rankRow26_checked)]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def sectionBlock29 : SectionBlock := ⟨5316917053745086719084157785325174785, []⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def sectionBlock30 : SectionBlock := ⟨5316917053780787809728396314997161985, []⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def sectionBlock31 : SectionBlock := ⟨6646146317219326225412928430176993285, [
  (6646146317219326225412928430176993285, .rank rankRow27 rankRow27_checked)]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def sectionBlock32 : SectionBlock := ⟨6646146317342154977603769604746772485, [
  (6646146317342154977603769604746772485, .rank rankRow28 rankRow28_checked)]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def sectionBlock33 : SectionBlock := ⟨21267648249473872990920982019843293185, []⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def sectionBlock34 : SectionBlock := ⟨21267648249481579892993997085998055425, []⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def sectionBlock35 : SectionBlock := ⟨22596881315871465646218128813266567185, [
  (22596881315871465646218128813266567185, .rank rankRow29 rankRow29_checked)]⟩

set_option maxRecDepth 60000 in
set_option maxHeartbeats 100000000 in
private theorem dk_b182_2 :
    (sectionBlock24.checked largeSectionMasks) ∧
    (sectionBlock25.checked largeSectionMasks) ∧
    (sectionBlock26.checked largeSectionMasks) ∧
    (sectionBlock27.checked largeSectionMasks) ∧
    (sectionBlock28.checked largeSectionMasks) ∧
    (sectionBlock29.checked largeSectionMasks) ∧
    (sectionBlock30.checked largeSectionMasks) ∧
    (sectionBlock31.checked largeSectionMasks) ∧
    (sectionBlock32.checked largeSectionMasks) ∧
    (sectionBlock33.checked largeSectionMasks) ∧
    (sectionBlock34.checked largeSectionMasks) ∧
    (sectionBlock35.checked largeSectionMasks) :=
  ⟨(by
    apply SectionBlock.check_sound
    decide +kernel),
  (by
    apply SectionBlock.check_sound
    decide +kernel),
  (by
    apply SectionBlock.check_sound
    decide +kernel),
  (by
    apply SectionBlock.check_sound
    decide +kernel),
  (by
    apply SectionBlock.check_sound
    decide +kernel),
  (by
    apply SectionBlock.check_sound
    decide +kernel),
  (by
    apply SectionBlock.check_sound
    decide +kernel),
  (by
    apply SectionBlock.check_sound
    decide +kernel),
  (by
    apply SectionBlock.check_sound
    decide +kernel),
  (by
    apply SectionBlock.check_sound
    decide +kernel),
  (by
    apply SectionBlock.check_sound
    decide +kernel),
  (by
    apply SectionBlock.check_sound
    decide +kernel)⟩
abbrev sectionBlock24_checked : sectionBlock24.checked largeSectionMasks := dk_b182_2.1
abbrev sectionBlock25_checked : sectionBlock25.checked largeSectionMasks := dk_b182_2.2.1
abbrev sectionBlock26_checked : sectionBlock26.checked largeSectionMasks := dk_b182_2.2.2.1
abbrev sectionBlock27_checked : sectionBlock27.checked largeSectionMasks := dk_b182_2.2.2.2.1
abbrev sectionBlock28_checked : sectionBlock28.checked largeSectionMasks := dk_b182_2.2.2.2.2.1
abbrev sectionBlock29_checked : sectionBlock29.checked largeSectionMasks := dk_b182_2.2.2.2.2.2.1
abbrev sectionBlock30_checked : sectionBlock30.checked largeSectionMasks := dk_b182_2.2.2.2.2.2.2.1
abbrev sectionBlock31_checked : sectionBlock31.checked largeSectionMasks := dk_b182_2.2.2.2.2.2.2.2.1
abbrev sectionBlock32_checked : sectionBlock32.checked largeSectionMasks := dk_b182_2.2.2.2.2.2.2.2.2.1
abbrev sectionBlock33_checked : sectionBlock33.checked largeSectionMasks := dk_b182_2.2.2.2.2.2.2.2.2.2.1
abbrev sectionBlock34_checked : sectionBlock34.checked largeSectionMasks := dk_b182_2.2.2.2.2.2.2.2.2.2.2.1
abbrev sectionBlock35_checked : sectionBlock35.checked largeSectionMasks := dk_b182_2.2.2.2.2.2.2.2.2.2.2.2


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def sectionBlock36 : SectionBlock := ⟨22596881316052096164145836422928007185, [
  (22596881316052096164145836422928007185, .rank rankRow30 rankRow30_checked)]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def sectionBlock37 : SectionBlock := ⟨79753679747094952374228423616820674755, []⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def sectionBlock38 : SectionBlock := ⟨86399819726020145646426823719072563265, []⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def sectionBlock39 : SectionBlock := ⟨86399819726176692095297503647445811265, []⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def sectionBlock40 : SectionBlock := ⟨86399822895146032309320962660651499585, []⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def sectionBlock41 : SectionBlock := ⟨86399824875898641093384605432000020545, [
  (86399824875898641093384605432000020545, .rank rankRow31 rankRow31_checked)]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def sectionBlock42 : SectionBlock := ⟨86399824876007869430158812029743267905, [
  (86399824876007869430158812029743267905, .rank rankRow32 rankRow32_checked)]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def sectionBlock43 : SectionBlock := ⟨86399830025680658593111346081116979265, []⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def sectionBlock44 : SectionBlock := ⟨86399830025759852679065733246578851905, [
  (86399830025759852679065733246578851905, .rank rankRow33 rankRow33_checked)]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def sectionBlock45 : SectionBlock := ⟨86399830025838125903501073210765475905, [
  (86399830025838125903501073210765475905, .rank rankRow34 rankRow34_checked)]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def sectionBlock46 : SectionBlock := ⟨86608328059033922603608154638618470465, [
  (1370928719139380612372800598765471745, .rank rankRow35 rankRow35_checked),
  (1496030614147063435384185466285727745, .rank rankRow36 rankRow36_checked),
  (86399824875928982298044107264706478145, .rank rankRow37 rankRow37_checked),
  (86608328059033922603608154638618470465, .rank rankRow38 rankRow38_checked)]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def sectionBlock47 : SectionBlock := ⟨87077460221020038291127261229920453185, [
  (1339653234169539050632727095844930049, .rank rankRow39 rankRow39_checked),
  (1996438260950101013159476323667705857, .rank rankRow40 rankRow40_checked),
  (86399824875928982298044107264706478145, .rank rankRow41 rankRow41_checked),
  (87077460221020038291127261229920453185, .rank rankRow42 rankRow42_checked)]⟩

set_option maxRecDepth 60000 in
set_option maxHeartbeats 100000000 in
private theorem dk_b182_3 :
    (sectionBlock36.checked largeSectionMasks) ∧
    (sectionBlock37.checked largeSectionMasks) ∧
    (sectionBlock38.checked largeSectionMasks) ∧
    (sectionBlock39.checked largeSectionMasks) ∧
    (sectionBlock40.checked largeSectionMasks) ∧
    (sectionBlock41.checked largeSectionMasks) ∧
    (sectionBlock42.checked largeSectionMasks) ∧
    (sectionBlock43.checked largeSectionMasks) ∧
    (sectionBlock44.checked largeSectionMasks) ∧
    (sectionBlock45.checked largeSectionMasks) ∧
    (sectionBlock46.checked largeSectionMasks) ∧
    (sectionBlock47.checked largeSectionMasks) :=
  ⟨(by
    apply SectionBlock.check_sound
    decide +kernel),
  (by
    apply SectionBlock.check_sound
    decide +kernel),
  (by
    apply SectionBlock.check_sound
    decide +kernel),
  (by
    apply SectionBlock.check_sound
    decide +kernel),
  (by
    apply SectionBlock.check_sound
    decide +kernel),
  (by
    apply SectionBlock.check_sound
    decide +kernel),
  (by
    apply SectionBlock.check_sound
    decide +kernel),
  (by
    apply SectionBlock.check_sound
    decide +kernel),
  (by
    apply SectionBlock.check_sound
    decide +kernel),
  (by
    apply SectionBlock.check_sound
    decide +kernel),
  (by
    apply SectionBlock.check_sound
    decide +kernel),
  (by
    apply SectionBlock.check_sound
    decide +kernel)⟩
abbrev sectionBlock36_checked : sectionBlock36.checked largeSectionMasks := dk_b182_3.1
abbrev sectionBlock37_checked : sectionBlock37.checked largeSectionMasks := dk_b182_3.2.1
abbrev sectionBlock38_checked : sectionBlock38.checked largeSectionMasks := dk_b182_3.2.2.1
abbrev sectionBlock39_checked : sectionBlock39.checked largeSectionMasks := dk_b182_3.2.2.2.1
abbrev sectionBlock40_checked : sectionBlock40.checked largeSectionMasks := dk_b182_3.2.2.2.2.1
abbrev sectionBlock41_checked : sectionBlock41.checked largeSectionMasks := dk_b182_3.2.2.2.2.2.1
abbrev sectionBlock42_checked : sectionBlock42.checked largeSectionMasks := dk_b182_3.2.2.2.2.2.2.1
abbrev sectionBlock43_checked : sectionBlock43.checked largeSectionMasks := dk_b182_3.2.2.2.2.2.2.2.1
abbrev sectionBlock44_checked : sectionBlock44.checked largeSectionMasks := dk_b182_3.2.2.2.2.2.2.2.2.1
abbrev sectionBlock45_checked : sectionBlock45.checked largeSectionMasks := dk_b182_3.2.2.2.2.2.2.2.2.2.1
abbrev sectionBlock46_checked : sectionBlock46.checked largeSectionMasks := dk_b182_3.2.2.2.2.2.2.2.2.2.2.1
abbrev sectionBlock47_checked : sectionBlock47.checked largeSectionMasks := dk_b182_3.2.2.2.2.2.2.2.2.2.2.2


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def sectionBlock48 : SectionBlock := ⟨87729050574018298125167419346487607425, []⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def sectionBlock49 : SectionBlock := ⟨112984386376317983100976908038895042645, [
  (6646146317219326225412928430176993285, .rank rankRow43 rankRow43_checked),
  (6646146317342154977603769604746772485, .rank rankRow44 rankRow44_checked),
  (22596881315871465646218128813266567185, .rank rankRow45 rankRow45_checked),
  (22596881316052096164145836422928007185, .rank rankRow46 rankRow46_checked),
  (86399824875898641093384605432000020545, .rank rankRow47 rankRow47_checked),
  (86399824876007869430158812029743267905, .rank rankRow48 rankRow48_checked),
  (112984386376111662909292295576491130965, .rank rankRow49 rankRow49_checked),
  (112984386376317983100976908038895042645, .rank rankRow50 rankRow50_checked)]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def sectionBlock50 : SectionBlock := ⟨112984393110505476621760991029152972885, [
  (112984393110505476621760991029152972885, .rank rankRow51 rankRow51_checked)]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def sectionBlock51 : SectionBlock := ⟨113870524904410819303781803146819054165, [
  (1339653234169539050632727095844930049, .nonnormal ⟨2⟩ ⟨9⟩),
  (1370928719139380612372800598765471745, .nonnormal ⟨2⟩ ⟨11⟩),
  (1496030614147063435384185466285727745, .nonnormal ⟨2⟩ ⟨13⟩),
  (1996438260950101013159476323667705857, .nonnormal ⟨2⟩ ⟨15⟩),
  (6646140375071460176772623635746652165, .nonnormal ⟨9⟩ ⟨2⟩),
  (6646140375162483790751129133866024965, .nonnormal ⟨9⟩ ⟨2⟩),
  (22596877275242964601026920361538617361, .nonnormal ⟨9⟩ ⟨4⟩),
  (22596877275304860658532304100259790865, .nonnormal ⟨9⟩ ⟨4⟩),
  (86399824875874368129657003965834854465, .rank rankRow52 rankRow52_checked),
  (86399824875928982298044107264706478145, .rank rankRow53 rankRow53_checked),
  (112984386376111662909292295576491130965, .rank rankRow56 rankRow56_checked),
  (86608328059033922603608154638618470465, .rank rankRow54 rankRow54_checked),
  (87077460221020038291127261229920453185, .rank rankRow55 rankRow55_checked),
  (112984386376214823005134601807693086805, .rank rankRow57 rankRow57_checked),
  (113870524904410819303781803146819054165, .rank rankRow58 rankRow58_checked)]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def sectionBlock52 : SectionBlock := ⟨139568939557416166654899741329436180585, []⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def sectionBlock53 : SectionBlock := ⟨139568947876373230652655188653312573545, [
  (139568947876373230652655188653312573545, .rank rankRow59 rankRow59_checked)]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def sectionBlock54 : SectionBlock := ⟨139568947876500663712225096350679695465, [
  (86399824875898641093384605432000020545, .rank rankRow60 rankRow60_checked),
  (86399824875928982298044107264706478145, .rank rankRow61 rankRow61_checked),
  (139568947876373230652655188653312573545, .rank rankRow62 rankRow62_checked),
  (139568947876500663712225096350679695465, .rank rankRow63 rankRow63_checked)]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def sectionBlock55 : SectionBlock := ⟨139568947876555277880612199649551319145, [
  (86399824875874368129657003965834854465, .rank rankRow64 rankRow64_checked),
  (86399824876007869430158812029743267905, .rank rankRow65 rankRow65_checked),
  (139568947876373230652655188653312573545, .rank rankRow66 rankRow66_checked),
  (139568947876555277880612199649551319145, .rank rankRow67 rankRow67_checked)]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def sectionBlock56 : SectionBlock := ⟨139568951441640543794550380363545313385, [
  (139568951441640543794550380363545313385, .rank rankRow68 rankRow68_checked)]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def sectionBlock57 : SectionBlock := ⟨140116268732151132014330720707198675305, [
  (1334440654591915542993625911497130241, .rank rankRow69 rankRow69_checked),
  (1334440674165932164164815198252761345, .nonnormal ⟨3⟩ ⟨8⟩),
  (1370928719139380612372800598765471745, .nonnormal ⟨3⟩ ⟨11⟩),
  (1496030614147063435384185466285727745, .nonnormal ⟨3⟩ ⟨13⟩),
  (1662833148561099574569700475493433345, .nonnormal ⟨3⟩ ⟨14⟩),
  (1662833167982196524257000525408518145, .rank rankRow70 rankRow70_checked),
  (86399824875898641093384605432000020545, .nonnormal ⟨8⟩ ⟨43⟩),
  (86399824875928982298044107264706478145, .rank rankRow71 rankRow71_checked),
  (86399824895966622008038940649539502145, .nonnormal ⟨3⟩ ⟨32⟩),
  (86738642528279096320361441332406862145, .nonnormal ⟨3⟩ ⟨8⟩),
  (139568947876373230652655188653312573545, .nonnormal ⟨8⟩ ⟨3⟩),
  (86608328059033922603608154638618470465, .rank rankRow72 rankRow72_checked),
  (86738642548474510294585684247313465665, .rank rankRow73 rankRow73_checked),
  (139568947876500663712225096350679695465, .rank rankRow74 rankRow74_checked),
  (140116268732151132014330720707198675305, .rank rankRow75 rankRow75_checked)]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def sectionBlock58 : SectionBlock := ⟨140350834813144189858090274002849666665, [
  (1339653234169539050632727095844930049, .nonnormal ⟨3⟩ ⟨9⟩),
  (1350078393324786065910929464540529665, .nonnormal ⟨3⟩ ⟨10⟩),
  (1350078397115066241734634972167537665, .rank rankRow76 rankRow76_checked),
  (1412629344618907653240327405927665665, .rank rankRow77 rankRow77_checked),
  (1412629348256268157580143676714127361, .nonnormal ⟨3⟩ ⟨12⟩),
  (1996438260950101013159476323667705857, .nonnormal ⟨3⟩ ⟨15⟩),
  (86399824875898641093384605432000020545, .nonnormal ⟨9⟩ ⟨43⟩),
  (86399824875928982298044107264706478145, .rank rankRow78 rankRow78_checked),
  (86399824882039795732732337315014246465, .nonnormal ⟨3⟩ ⟨34⟩),
  (86504076461212864751908491371281126465, .nonnormal ⟨3⟩ ⟨10⟩),
  (139568947876373230652655188653312573545, .nonnormal ⟨9⟩ ⟨3⟩),
  (86504076467481452450826130951662474305, .rank rankRow79 rankRow79_checked),
  (87077460221020038291127261229920453185, .rank rankRow80 rankRow80_checked),
  (139568947876500663712225096350679695465, .rank rankRow81 rankRow81_checked),
  (140350834813144189858090274002849666665, .rank rankRow82 rankRow82_checked)]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def sectionBlock59 : SectionBlock := ⟨171470411456254459280797557521211457665, []⟩

set_option maxRecDepth 60000 in
set_option maxHeartbeats 100000000 in
private theorem dk_b182_4 :
    (sectionBlock48.checked largeSectionMasks) ∧
    (sectionBlock49.checked largeSectionMasks) ∧
    (sectionBlock50.checked largeSectionMasks) ∧
    (sectionBlock51.checked largeSectionMasks) ∧
    (sectionBlock52.checked largeSectionMasks) ∧
    (sectionBlock53.checked largeSectionMasks) ∧
    (sectionBlock54.checked largeSectionMasks) ∧
    (sectionBlock55.checked largeSectionMasks) ∧
    (sectionBlock56.checked largeSectionMasks) ∧
    (sectionBlock57.checked largeSectionMasks) ∧
    (sectionBlock58.checked largeSectionMasks) ∧
    (sectionBlock59.checked largeSectionMasks) :=
  ⟨(by
    apply SectionBlock.check_sound
    decide +kernel),
  (by
    apply SectionBlock.check_sound
    decide +kernel),
  (by
    apply SectionBlock.check_sound
    decide +kernel),
  (by
    apply SectionBlock.check_sound
    decide +kernel),
  (by
    apply SectionBlock.check_sound
    decide +kernel),
  (by
    apply SectionBlock.check_sound
    decide +kernel),
  (by
    apply SectionBlock.check_sound
    decide +kernel),
  (by
    apply SectionBlock.check_sound
    decide +kernel),
  (by
    apply SectionBlock.check_sound
    decide +kernel),
  (by
    apply SectionBlock.check_sound
    decide +kernel),
  (by
    apply SectionBlock.check_sound
    decide +kernel),
  (by
    apply SectionBlock.check_sound
    decide +kernel)⟩
abbrev sectionBlock48_checked : sectionBlock48.checked largeSectionMasks := dk_b182_4.1
abbrev sectionBlock49_checked : sectionBlock49.checked largeSectionMasks := dk_b182_4.2.1
abbrev sectionBlock50_checked : sectionBlock50.checked largeSectionMasks := dk_b182_4.2.2.1
abbrev sectionBlock51_checked : sectionBlock51.checked largeSectionMasks := dk_b182_4.2.2.2.1
abbrev sectionBlock52_checked : sectionBlock52.checked largeSectionMasks := dk_b182_4.2.2.2.2.1
abbrev sectionBlock53_checked : sectionBlock53.checked largeSectionMasks := dk_b182_4.2.2.2.2.2.1
abbrev sectionBlock54_checked : sectionBlock54.checked largeSectionMasks := dk_b182_4.2.2.2.2.2.2.1
abbrev sectionBlock55_checked : sectionBlock55.checked largeSectionMasks := dk_b182_4.2.2.2.2.2.2.2.1
abbrev sectionBlock56_checked : sectionBlock56.checked largeSectionMasks := dk_b182_4.2.2.2.2.2.2.2.2.1
abbrev sectionBlock57_checked : sectionBlock57.checked largeSectionMasks := dk_b182_4.2.2.2.2.2.2.2.2.2.1
abbrev sectionBlock58_checked : sectionBlock58.checked largeSectionMasks := dk_b182_4.2.2.2.2.2.2.2.2.2.2.1
abbrev sectionBlock59_checked : sectionBlock59.checked largeSectionMasks := dk_b182_4.2.2.2.2.2.2.2.2.2.2.2


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def sectionBlock60 : SectionBlock := ⟨171470411456333936708685748869462491265, []⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def sectionBlock61 : SectionBlock := ⟨171470416685312873546037391951172468865, []⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def sectionBlock62 : SectionBlock := ⟨171470416685393271835444630500698751105, [
  (171470416685393271835444630500698751105, .rank rankRow83 rankRow83_checked)]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def sectionBlock63 : SectionBlock := ⟨171470416685469136652974267696756555905, [
  (171470416685469136652974267696756555905, .rank rankRow84 rankRow84_checked)]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def sectionBlock64 : SectionBlock := ⟨171470421676767212724991745183843352705, [
  (171470421676767212724991745183843352705, .rank rankRow85 rankRow85_checked)]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def sectionBlock65 : SectionBlock := ⟨171470898245305884702344346232205869185, [
  (171470898245305884702344346232205869185, .rank rankRow86 rankRow86_checked)]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def sectionBlock66 : SectionBlock := ⟨171595026580938773238447340820273043585, [
  (171595026580938773238447340820273043585, .rank rankRow87 rankRow87_checked)]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def sectionBlock67 : SectionBlock := ⟨171595523590343997248411934497397282945, [
  (1370928719139380612372800598765471745, .rank rankRow88 rankRow88_checked),
  (1371101031726976075570015147876419585, .rank rankRow89 rankRow89_checked),
  (1412477155984005239706082888122896385, .rank rankRow90 rankRow90_checked),
  (1412629344618907653240327405927665665, .rank rankRow91 rankRow91_checked),
  (171470421676767212724991745183843352705, .rank rankRow92 rankRow92_checked),
  (171470898245305884702344346232205869185, .rank rankRow93 rankRow93_checked),
  (171595026580938773238447340820273043585, .rank rankRow94 rankRow94_checked),
  (171595523590343997248411934497397282945, .rank rankRow95 rankRow95_checked)]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def sectionBlock68 : SectionBlock := ⟨171658074537847838659917626931157410945, [
  (1350078397115066241734634972167537665, .rank rankRow96 rankRow96_checked),
  (1496030614147063435384185466285727745, .rank rankRow97 rankRow97_checked),
  (171470421676767212724991745183843352705, .rank rankRow98 rankRow98_checked),
  (171658074537847838659917626931157410945, .rank rankRow99 rankRow99_checked)]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def sectionBlock69 : SectionBlock := ⟨171814451928966824064914367969218413185, [
  (1339653234169539050632727095844930049, .rank rankRow100 rankRow100_checked),
  (1662833167982196524257000525408518145, .rank rankRow101 rankRow101_checked),
  (171470421676843672560733689802263625857, .rank rankRow102 rankRow102_checked),
  (171814451928966824064914367969218413185, .rank rankRow103 rankRow103_checked)]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def sectionBlock70 : SectionBlock := ⟨199384199367737380935571059042051686505, []⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def sectionBlock71 : SectionBlock := ⟨255211776141441797768703006697158868995, []⟩

set_option maxRecDepth 60000 in
set_option maxHeartbeats 100000000 in
private theorem dk_b182_5 :
    (sectionBlock60.checked largeSectionMasks) ∧
    (sectionBlock61.checked largeSectionMasks) ∧
    (sectionBlock62.checked largeSectionMasks) ∧
    (sectionBlock63.checked largeSectionMasks) ∧
    (sectionBlock64.checked largeSectionMasks) ∧
    (sectionBlock65.checked largeSectionMasks) ∧
    (sectionBlock66.checked largeSectionMasks) ∧
    (sectionBlock67.checked largeSectionMasks) ∧
    (sectionBlock68.checked largeSectionMasks) ∧
    (sectionBlock69.checked largeSectionMasks) ∧
    (sectionBlock70.checked largeSectionMasks) ∧
    (sectionBlock71.checked largeSectionMasks) :=
  ⟨(by
    apply SectionBlock.check_sound
    decide +kernel),
  (by
    apply SectionBlock.check_sound
    decide +kernel),
  (by
    apply SectionBlock.check_sound
    decide +kernel),
  (by
    apply SectionBlock.check_sound
    decide +kernel),
  (by
    apply SectionBlock.check_sound
    decide +kernel),
  (by
    apply SectionBlock.check_sound
    decide +kernel),
  (by
    apply SectionBlock.check_sound
    decide +kernel),
  (by
    apply SectionBlock.check_sound
    decide +kernel),
  (by
    apply SectionBlock.check_sound
    decide +kernel),
  (by
    apply SectionBlock.check_sound
    decide +kernel),
  (by
    apply SectionBlock.check_sound
    decide +kernel),
  (by
    apply SectionBlock.check_sound
    decide +kernel)⟩
abbrev sectionBlock60_checked : sectionBlock60.checked largeSectionMasks := dk_b182_5.1
abbrev sectionBlock61_checked : sectionBlock61.checked largeSectionMasks := dk_b182_5.2.1
abbrev sectionBlock62_checked : sectionBlock62.checked largeSectionMasks := dk_b182_5.2.2.1
abbrev sectionBlock63_checked : sectionBlock63.checked largeSectionMasks := dk_b182_5.2.2.2.1
abbrev sectionBlock64_checked : sectionBlock64.checked largeSectionMasks := dk_b182_5.2.2.2.2.1
abbrev sectionBlock65_checked : sectionBlock65.checked largeSectionMasks := dk_b182_5.2.2.2.2.2.1
abbrev sectionBlock66_checked : sectionBlock66.checked largeSectionMasks := dk_b182_5.2.2.2.2.2.2.1
abbrev sectionBlock67_checked : sectionBlock67.checked largeSectionMasks := dk_b182_5.2.2.2.2.2.2.2.1
abbrev sectionBlock68_checked : sectionBlock68.checked largeSectionMasks := dk_b182_5.2.2.2.2.2.2.2.2.1
abbrev sectionBlock69_checked : sectionBlock69.checked largeSectionMasks := dk_b182_5.2.2.2.2.2.2.2.2.2.1
abbrev sectionBlock70_checked : sectionBlock70.checked largeSectionMasks := dk_b182_5.2.2.2.2.2.2.2.2.2.2.1
abbrev sectionBlock71_checked : sectionBlock71.checked largeSectionMasks := dk_b182_5.2.2.2.2.2.2.2.2.2.2.2


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def sectionBlock72 : SectionBlock := ⟨259199459178058595216242376754667192515, []⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def sectionBlock73 : SectionBlock := ⟨259199459178059516077761423955942441155, [
  (259199459178059516077761423955942441155, .rank rankRow104 rankRow104_checked)]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def sectionBlock74 : SectionBlock := ⟨259199459178294335751067443848502313155, [
  (259199459178294335751067443848502313155, .rank rankRow105 rankRow105_checked)]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def sectionBlock75 : SectionBlock := ⟨259199463931748346072102632368310845635, [
  (259199463931748346072102632368310845635, .rank rankRow106 rankRow106_checked)]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def sectionBlock76 : SectionBlock := ⟨259199474627550285497788207499009065155, [
  (259199474627550285497788207499009065155, .rank rankRow107 rankRow107_checked)]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def sectionBlock77 : SectionBlock := ⟨259199474627623104388971011897504563395, [
  (86399824875874368129657003965834854465, .rank rankRow108 rankRow108_checked),
  (86399824875898641093384605432000020545, .rank rankRow109 rankRow109_checked),
  (259199474627550285497788207499009065155, .rank rankRow110 rankRow110_checked),
  (259199474627623104388971011897504563395, .rank rankRow111 rankRow111_checked)]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def sectionBlock78 : SectionBlock := ⟨259199474627786946894132321794119434435, [
  (3987684225042876106063574181447991299, .rank rankRow112 rankRow112_checked),
  (3987684225272255613289408036708810755, .rank rankRow113 rankRow113_checked),
  (3987699199166483829341840497969201155, .rank rankRow114 rankRow114_checked),
  (3987699199394078281930752086142615555, .rank rankRow115 rankRow115_checked),
  (86399824875928982298044107264706478145, .rank rankRow116 rankRow116_checked),
  (86399824876007869430158812029743267905, .rank rankRow117 rankRow117_checked),
  (86399830025759852679065733246578851905, .rank rankRow118 rankRow118_checked),
  (86399830025838125903501073210765475905, .rank rankRow119 rankRow119_checked),
  (171470416685393271835444630500698751105, .rank rankRow120 rankRow120_checked),
  (171470416685469136652974267696756555905, .rank rankRow121 rankRow121_checked),
  (171470421676767212724991745183843352705, .rank rankRow122 rankRow122_checked),
  (171470421676843672560733689802263625857, .rank rankRow123 rankRow123_checked),
  (259199459178059516077761423955942441155, .rank rankRow124 rankRow124_checked),
  (259199459178294335751067443848502313155, .rank rankRow125 rankRow125_checked),
  (259199474627550285497788207499009065155, .rank rankRow126 rankRow126_checked),
  (259199474627786946894132321794119434435, .exception)]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def sectionBlock79 : SectionBlock := ⟨259512229402444357352478392854987422915, [
  (1350078393324786065910929464540529665, .nonnormal ⟨1⟩ ⟨10⟩),
  (1350078397115066241734634972167537665, .rank rankRow127 rankRow127_checked),
  (1370928719139380612372800598765471745, .rank rankRow128 rankRow128_checked),
  (1371101031726976075570015147876419585, .nonnormal ⟨1⟩ ⟨11⟩),
  (1412477155984005239706082888122896385, .nonnormal ⟨1⟩ ⟨12⟩),
  (1412629344618907653240327405927665665, .rank rankRow129 rankRow129_checked),
  (1412629348256268157580143676714127361, .nonnormal ⟨1⟩ ⟨12⟩),
  (1412953942478099920762061462425309185, .nonnormal ⟨6⟩ ⟨12⟩),
  (1495706174898938701301939868760285185, .nonnormal ⟨6⟩ ⟨13⟩),
  (1496030614147063435384185466285727745, .rank rankRow130 rankRow130_checked),
  (3987684225042876106063574181447991299, .nonnormal ⟨10⟩ ⟨1⟩),
  (3987684225272255613289408036708810755, .rank rankRow131 rankRow131_checked),
  (3987699199166483829341840497969201155, .nonnormal ⟨10⟩ ⟨30⟩),
  (3987699199394078281930752086142615555, .nonnormal ⟨10⟩ ⟨1⟩),
  (3988657543016629815536144829285138435, .nonnormal ⟨6⟩ ⟨20⟩),
  (4236914240279146157155780048290066435, .nonnormal ⟨6⟩ ⟨12⟩),
  (86399824875928982298044107264706478145, .rank rankRow134 rankRow134_checked),
  (86399824876007869430158812029743267905, .nonnormal ⟨10⟩ ⟨41⟩),
  (86399824882039795732732337315014246465, .nonnormal ⟨1⟩ ⟨34⟩),
  (86399830025759852679065733246578851905, .nonnormal ⟨10⟩ ⟨6⟩),
  (86399830025838125903501073210765475905, .nonnormal ⟨10⟩ ⟨6⟩),
  (86504076461212864751908491371281126465, .nonnormal ⟨1⟩ ⟨10⟩),
  (171470416685393271835444630500698751105, .nonnormal ⟨10⟩ ⟨25⟩),
  (171470416685469136652974267696756555905, .nonnormal ⟨10⟩ ⟨7⟩),
  (171470421676767212724991745183843352705, .rank rankRow137 rankRow137_checked),
  (171470421676843672560733689802263625857, .nonnormal ⟨10⟩ ⟨7⟩),
  (171470898245305884702344346232205869185, .nonnormal ⟨1⟩ ⟨19⟩),
  (171595026580938773238447340820273043585, .nonnormal ⟨1⟩ ⟨11⟩),
  (259199459178059516077761423955942441155, .nonnormal ⟨10⟩ ⟨6⟩),
  (259199459178294335751067443848502313155, .nonnormal ⟨10⟩ ⟨1⟩),
  (259199474627550285497788207499009065155, .nonnormal ⟨10⟩ ⟨1⟩),
  (4050235191345198725203904916502612995, .rank rankRow132 rankRow132_checked),
  (4237888033856722959720982217782996995, .rank rankRow133 rankRow133_checked),
  (86504076467481452450826130951662474305, .rank rankRow135 rankRow135_checked),
  (86608328059033922603608154638618470465, .rank rankRow136 rankRow136_checked),
  (171595523590343997248411934497397282945, .rank rankRow138 rankRow138_checked),
  (171658074537847838659917626931157410945, .rank rankRow139 rankRow139_checked),
  (259199474627786946894132321794119434435, .rank rankRow140 rankRow140_checked),
  (259512229402444357352478392854987422915, .rank rankRow141 rankRow141_checked)]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def sectionBlock80 : SectionBlock := ⟨260215927645423530883757052741940396995, [
  (1334440654591915542993625911497130241, .rank rankRow142 rankRow142_checked),
  (1334440674165932164164815198252761345, .nonnormal ⟨1⟩ ⟨8⟩),
  (1334461016229686449813953464678613249, .nonnormal ⟨6⟩ ⟨8⟩),
  (1337026622046348443110363411303629057, .nonnormal ⟨1⟩ ⟨8⟩),
  (1339633030988102617074603419028750849, .nonnormal ⟨6⟩ ⟨9⟩),
  (1339653234169539050632727095844930049, .rank rankRow143 rankRow143_checked),
  (1662833148561099574569700475493433345, .nonnormal ⟨1⟩ ⟨14⟩),
  (1662833167982196524257000525408518145, .rank rankRow144 rankRow144_checked),
  (1993872417756013894366882674614829057, .nonnormal ⟨1⟩ ⟨15⟩),
  (1996438260950101013159476323667705857, .rank rankRow145 rankRow145_checked),
  (3987684225042876106063574181447991299, .rank rankRow146 rankRow146_checked),
  (3987684225272255613289408036708810755, .nonnormal ⟨8⟩ ⟨1⟩),
  (3987699199166483829341840497969201155, .nonnormal ⟨8⟩ ⟨30⟩),
  (3987699199394078281930752086142615555, .nonnormal ⟨8⟩ ⟨1⟩),
  (3987744834587185406737945211896528899, .nonnormal ⟨6⟩ ⟨16⟩),
  (4003260878862433908519895074946941699, .nonnormal ⟨6⟩ ⟨8⟩),
  (86399824875928982298044107264706478145, .rank rankRow149 rankRow149_checked),
  (86399824876007869430158812029743267905, .nonnormal ⟨8⟩ ⟨41⟩),
  (86399824895966622008038940649539502145, .nonnormal ⟨1⟩ ⟨32⟩),
  (86399830025759852679065733246578851905, .nonnormal ⟨8⟩ ⟨6⟩),
  (86399830025838125903501073210765475905, .nonnormal ⟨8⟩ ⟨6⟩),
  (86738642528279096320361441332406862145, .nonnormal ⟨1⟩ ⟨8⟩),
  (171470416685393271835444630500698751105, .nonnormal ⟨8⟩ ⟨25⟩),
  (171470416685469136652974267696756555905, .nonnormal ⟨8⟩ ⟨7⟩),
  (171470421676767212724991745183843352705, .nonnormal ⟨8⟩ ⟨7⟩),
  (171470421676843672560733689802263625857, .rank rankRow152 rankRow152_checked),
  (171473027927017194122341914847364579457, .nonnormal ⟨1⟩ ⟨16⟩),
  (172140217751005751942909560398286979457, .nonnormal ⟨1⟩ ⟨8⟩),
  (259199459178059516077761423955942441155, .nonnormal ⟨8⟩ ⟨1⟩),
  (259199459178294335751067443848502313155, .nonnormal ⟨8⟩ ⟨6⟩),
  (259199474627550285497788207499009065155, .nonnormal ⟨8⟩ ⟨1⟩),
  (4003321963775746628980877734491390723, .rank rankRow147 rankRow147_checked),
  (4988499503946589572771001576225554435, .rank rankRow148 rankRow148_checked),
  (86738642548474510294585684247313465665, .rank rankRow150 rankRow150_checked),
  (87077460221020038291127261229920453185, .rank rankRow151 rankRow151_checked),
  (171814451928966824064914367969218413185, .rank rankRow153 rankRow153_checked),
  (172142844442357105046177742583129801089, .rank rankRow154 rankRow154_checked),
  (259199474627786946894132321794119434435, .rank rankRow155 rankRow155_checked),
  (260215927645423530883757052741940396995, .rank rankRow156 rankRow156_checked)]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def sectionBlock81 : SectionBlock := ⟨338953138925153547590470800371487867135, [
  (338953138925153547590470800371487867135, .rank rankRow157 rankRow157_checked)]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def sectionBlock82 : SectionBlock := ⟨338953159128334988727876886729473392895, [
  (112984386376111662909292295576491130965, .rank rankRow158 rankRow158_checked),
  (112984393110505476621760991029152972885, .rank rankRow159 rankRow159_checked),
  (139568947876373230652655188653312573545, .rank rankRow160 rankRow160_checked),
  (139568951441640543794550380363545313385, .rank rankRow161 rankRow161_checked),
  (259199463931748346072102632368310845635, .rank rankRow162 rankRow162_checked),
  (259199474627550285497788207499009065155, .rank rankRow163 rankRow163_checked),
  (338953138925153547590470800371487867135, .rank rankRow164 rankRow164_checked),
  (338953159128334988727876886729473392895, .rank rankRow165 rankRow165_checked)]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def sectionBlock83 : SectionBlock := ⟨338953159128644469015403805423079260415, [
  (3987684225042876106063574181447991299, .nonnormal ⟨2⟩ ⟨1⟩),
  (3987684225272255613289408036708810755, .nonnormal ⟨2⟩ ⟨1⟩),
  (3987699199166483829341840497969201155, .nonnormal ⟨2⟩ ⟨1⟩),
  (3987699199394078281930752086142615555, .nonnormal ⟨2⟩ ⟨1⟩),
  (6646140375071460176772623635746652165, .nonnormal ⟨1⟩ ⟨2⟩),
  (6646140375162483790751129133866024965, .nonnormal ⟨1⟩ ⟨2⟩),
  (6646146317219326225412928430176993285, .nonnormal ⟨1⟩ ⟨2⟩),
  (6646146317342154977603769604746772485, .nonnormal ⟨1⟩ ⟨2⟩),
  (22596877275242964601026920361538617361, .nonnormal ⟨1⟩ ⟨4⟩),
  (22596877275304860658532304100259790865, .nonnormal ⟨1⟩ ⟨4⟩),
  (22596881315871465646218128813266567185, .nonnormal ⟨1⟩ ⟨4⟩),
  (22596881316052096164145836422928007185, .nonnormal ⟨1⟩ ⟨4⟩),
  (86399824875874368129657003965834854465, .rank rankRow166 rankRow166_checked),
  (86399824875898641093384605432000020545, .rank rankRow167 rankRow167_checked),
  (86399824875928982298044107264706478145, .rank rankRow168 rankRow168_checked),
  (86399824876007869430158812029743267905, .rank rankRow169 rankRow169_checked),
  (86399830025759852679065733246578851905, .nonnormal ⟨2⟩ ⟨40⟩),
  (86399830025838125903501073210765475905, .nonnormal ⟨2⟩ ⟨41⟩),
  (112984386376111662909292295576491130965, .rank rankRow170 rankRow170_checked),
  (112984393110505476621760991029152972885, .nonnormal ⟨40⟩ ⟨2⟩),
  (139568947876373230652655188653312573545, .rank rankRow173 rankRow173_checked),
  (139568951441640543794550380363545313385, .nonnormal ⟨40⟩ ⟨3⟩),
  (171470416685393271835444630500698751105, .nonnormal ⟨2⟩ ⟨7⟩),
  (171470416685469136652974267696756555905, .nonnormal ⟨2⟩ ⟨7⟩),
  (171470421676767212724991745183843352705, .nonnormal ⟨2⟩ ⟨7⟩),
  (171470421676843672560733689802263625857, .nonnormal ⟨2⟩ ⟨7⟩),
  (259199459178059516077761423955942441155, .nonnormal ⟨2⟩ ⟨48⟩),
  (259199459178294335751067443848502313155, .nonnormal ⟨2⟩ ⟨40⟩),
  (259199463931748346072102632368310845635, .nonnormal ⟨40⟩ ⟨26⟩),
  (259199474627550285497788207499009065155, .rank rankRow176 rankRow176_checked),
  (338953138925153547590470800371487867135, .nonnormal ⟨40⟩ ⟨2⟩),
  (112984386376214823005134601807693086805, .rank rankRow171 rankRow171_checked),
  (112984386376317983100976908038895042645, .rank rankRow172 rankRow172_checked),
  (139568947876500663712225096350679695465, .rank rankRow174 rankRow174_checked),
  (139568947876555277880612199649551319145, .rank rankRow175 rankRow175_checked),
  (259199474627623104388971011897504563395, .rank rankRow177 rankRow177_checked),
  (259199474627786946894132321794119434435, .rank rankRow178 rankRow178_checked),
  (338953159128334988727876886729473392895, .rank rankRow179 rankRow179_checked),
  (338953159128644469015403805423079260415, .rank rankRow180 rankRow180_checked)]⟩

set_option maxRecDepth 60000 in
set_option maxHeartbeats 100000000 in
private theorem dk_b182_6 :
    (sectionBlock72.checked largeSectionMasks) ∧
    (sectionBlock73.checked largeSectionMasks) ∧
    (sectionBlock74.checked largeSectionMasks) ∧
    (sectionBlock75.checked largeSectionMasks) ∧
    (sectionBlock76.checked largeSectionMasks) ∧
    (sectionBlock77.checked largeSectionMasks) ∧
    (sectionBlock78.checked largeSectionMasks) ∧
    (sectionBlock79.checked largeSectionMasks) ∧
    (sectionBlock80.checked largeSectionMasks) ∧
    (sectionBlock81.checked largeSectionMasks) ∧
    (sectionBlock82.checked largeSectionMasks) ∧
    (sectionBlock83.checked largeSectionMasks) :=
  ⟨(by
    apply SectionBlock.check_sound
    decide +kernel),
  (by
    apply SectionBlock.check_sound
    decide +kernel),
  (by
    apply SectionBlock.check_sound
    decide +kernel),
  (by
    apply SectionBlock.check_sound
    decide +kernel),
  (by
    apply SectionBlock.check_sound
    decide +kernel),
  (by
    apply SectionBlock.check_sound
    decide +kernel),
  (by
    apply SectionBlock.check_sound
    decide +kernel),
  (by
    apply SectionBlock.check_sound
    decide +kernel),
  (by
    apply SectionBlock.check_sound
    decide +kernel),
  (by
    apply SectionBlock.check_sound
    decide +kernel),
  (by
    apply SectionBlock.check_sound
    decide +kernel),
  (by
    apply SectionBlock.check_sound
    decide +kernel)⟩
abbrev sectionBlock72_checked : sectionBlock72.checked largeSectionMasks := dk_b182_6.1
abbrev sectionBlock73_checked : sectionBlock73.checked largeSectionMasks := dk_b182_6.2.1
abbrev sectionBlock74_checked : sectionBlock74.checked largeSectionMasks := dk_b182_6.2.2.1
abbrev sectionBlock75_checked : sectionBlock75.checked largeSectionMasks := dk_b182_6.2.2.2.1
abbrev sectionBlock76_checked : sectionBlock76.checked largeSectionMasks := dk_b182_6.2.2.2.2.1
abbrev sectionBlock77_checked : sectionBlock77.checked largeSectionMasks := dk_b182_6.2.2.2.2.2.1
abbrev sectionBlock78_checked : sectionBlock78.checked largeSectionMasks := dk_b182_6.2.2.2.2.2.2.1
abbrev sectionBlock79_checked : sectionBlock79.checked largeSectionMasks := dk_b182_6.2.2.2.2.2.2.2.1
abbrev sectionBlock80_checked : sectionBlock80.checked largeSectionMasks := dk_b182_6.2.2.2.2.2.2.2.2.1
abbrev sectionBlock81_checked : sectionBlock81.checked largeSectionMasks := dk_b182_6.2.2.2.2.2.2.2.2.2.1
abbrev sectionBlock82_checked : sectionBlock82.checked largeSectionMasks := dk_b182_6.2.2.2.2.2.2.2.2.2.2.1
abbrev sectionBlock83_checked : sectionBlock83.checked largeSectionMasks := dk_b182_6.2.2.2.2.2.2.2.2.2.2.2


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def sectionBlock84 : SectionBlock := ⟨340282366920938463463374607431768211455, [
  (1431655765, .nonnormal ⟨1⟩ ⟨8⟩),
  (361700864190383365, .nonnormal ⟨1⟩ ⟨2⟩),
  (1553493382270933206355477765, .nonnormal ⟨1⟩ ⟨2⟩),
  (6734393815280441942081619886165, .nonnormal ⟨1⟩ ⟨32⟩),
  (6760700039553407921786066042965, .nonnormal ⟨1⟩ ⟨56⟩),
  (346147842105414715822995262148881, .nonnormal ⟨1⟩ ⟨4⟩),
  (346153123821728017025231059161361, .nonnormal ⟨1⟩ ⟨4⟩),
  (26062896346760637785547703750492165, .nonnormal ⟨1⟩ ⟨2⟩),
  (26062897888117537836630802599772165, .nonnormal ⟨1⟩ ⟨2⟩),
  (88270393494406864711640624495919121, .nonnormal ⟨1⟩ ⟨4⟩),
  (88270398735180260596830270477369361, .nonnormal ⟨1⟩ ⟨4⟩),
  (443069237791770740411127705769082965, .nonnormal ⟨1⟩ ⟨24⟩),
  (1334440654591915542993625911497130241, .rank rankRow181 rankRow181_checked),
  (1334440655524011572573206353723588865, .nonnormal ⟨1⟩ ⟨8⟩),
  (1334440659252395690891528122629423361, .nonnormal ⟨1⟩ ⟨8⟩),
  (1334440674165932164164815198252761345, .nonnormal ⟨1⟩ ⟨8⟩),
  (1334461016229686449813953464678613249, .nonnormal ⟨2⟩ ⟨8⟩),
  (1337026622046348443110363411303629057, .nonnormal ⟨1⟩ ⟨8⟩),
  (1339633030988102617074603419028750849, .nonnormal ⟨2⟩ ⟨9⟩),
  (1339653234169539050632727095844930049, .nonnormal ⟨2⟩ ⟨9⟩),
  (1350078392399971925449629462163620865, .nonnormal ⟨1⟩ ⟨10⟩),
  (1350078393324786065910929464540529665, .nonnormal ⟨1⟩ ⟨10⟩),
  (1350078397115066241734634972167537665, .rank rankRow182 rankRow182_checked),
  (1350078411912092489115435010198078465, .nonnormal ⟨1⟩ ⟨10⟩),
  (1370928719139380612372800598765471745, .nonnormal ⟨2⟩ ⟨11⟩),
  (1371101031726976075570015147876419585, .nonnormal ⟨1⟩ ⟨11⟩),
  (1412477155984005239706082888122896385, .nonnormal ⟨1⟩ ⟨12⟩),
  (1412629343632197455273643664829583361, .nonnormal ⟨1⟩ ⟨12⟩),
  (1412629344618907653240327405927665665, .rank rankRow183 rankRow183_checked),
  (1412629348256268157580143676714127361, .nonnormal ⟨1⟩ ⟨12⟩),
  (1412629363115190462466327453465841665, .nonnormal ⟨1⟩ ⟨12⟩),
  (1412953942478099920762061462425309185, .nonnormal ⟨2⟩ ⟨12⟩),
  (1495706174898938701301939868760285185, .nonnormal ⟨2⟩ ⟨13⟩),
  (1496030614147063435384185466285727745, .nonnormal ⟨2⟩ ⟨13⟩),
  (1662833148561099574569700475493433345, .nonnormal ⟨1⟩ ⟨14⟩),
  (1662833149431299546643897178998718465, .nonnormal ⟨1⟩ ⟨14⟩),
  (1662833153130556108489097188506353665, .nonnormal ⟨1⟩ ⟨14⟩),
  (1662833167982196524257000525408518145, .rank rankRow184 rankRow184_checked),
  (1993872417756013894366882674614829057, .nonnormal ⟨1⟩ ⟨15⟩),
  (1996438260950101013159476323667705857, .nonnormal ⟨2⟩ ⟨15⟩),
  (3987684225042876106063574181447991299, .nonnormal ⟨2⟩ ⟨1⟩),
  (3987684225272255613289408036708810755, .nonnormal ⟨2⟩ ⟨1⟩),
  (3987699199166483829341840497969201155, .nonnormal ⟨2⟩ ⟨1⟩),
  (3987699199394078281930752086142615555, .nonnormal ⟨2⟩ ⟨1⟩),
  (3987744834587185406737945211896528899, .nonnormal ⟨2⟩ ⟨1⟩),
  (3988657543016629815536144829285138435, .nonnormal ⟨2⟩ ⟨1⟩),
  (4003260878862433908519895074946941699, .nonnormal ⟨2⟩ ⟨1⟩),
  (4236914240279146157155780048290066435, .nonnormal ⟨2⟩ ⟨1⟩),
  (5322124879634791649272525164428657665, .nonnormal ⟨1⟩ ⟨10⟩),
  (5322124880559605789303175023738225665, .nonnormal ⟨1⟩ ⟨10⟩),
  (5337762617435566142611943722175234305, .nonnormal ⟨1⟩ ⟨8⟩),
  (5337762618367662171757483127474290945, .nonnormal ⟨1⟩ ⟨16⟩),
  (6646140375071460176772623635746652165, .nonnormal ⟨1⟩ ⟨2⟩),
  (6646140375162483790751129133866024965, .nonnormal ⟨1⟩ ⟨2⟩),
  (6646140376612817077541456973041500165, .nonnormal ⟨1⟩ ⟨2⟩),
  (6646140399824194203052462530583592965, .nonnormal ⟨1⟩ ⟨2⟩),
  (6646146317219326225412928430176993285, .nonnormal ⟨1⟩ ⟨2⟩),
  (6646146317342154977603769604746772485, .nonnormal ⟨1⟩ ⟨2⟩),
  (6672203271406084332335495487108220165, .nonnormal ⟨1⟩ ⟨2⟩),
  (7063146716516470279757078755651112965, .nonnormal ⟨1⟩ ⟨2⟩),
  (21273164827527842575606693757062287361, .nonnormal ⟨1⟩ ⟨12⟩),
  (21273164832152054395505390503516508161, .nonnormal ⟨1⟩ ⟨12⟩),
  (21350745044243747163177109968313647361, .nonnormal ⟨1⟩ ⟨8⟩),
  (21350745048904085086678170764605128961, .nonnormal ⟨1⟩ ⟨20⟩),
  (22596877275242964601026920361538617361, .nonnormal ⟨1⟩ ⟨4⟩),
  (22596877275304860658532304100259790865, .nonnormal ⟨1⟩ ⟨4⟩),
  (22596877280483578063640953708341100561, .nonnormal ⟨1⟩ ⟨4⟩),
  (22596877296267314508988437487469723665, .nonnormal ⟨1⟩ ⟨4⟩),
  (22596881315871465646218128813266567185, .nonnormal ⟨1⟩ ⟨4⟩),
  (22596881316052096164145836422928007185, .nonnormal ⟨1⟩ ⟨4⟩),
  (22685491122780686729940684656167948561, .nonnormal ⟨1⟩ ⟨4⟩),
  (22951332665455749174187361278777115665, .nonnormal ⟨1⟩ ⟨4⟩),
  (26584565071718582282164503111847116865, .nonnormal ⟨1⟩ ⟨26⟩),
  (26584565085645406897264139425965670465, .nonnormal ⟨1⟩ ⟨26⟩),
  (26688813085624337329341981949190816065, .nonnormal ⟨1⟩ ⟨8⟩),
  (26923379152690568897794931910310630465, .nonnormal ⟨1⟩ ⟨10⟩),
  (86399824875874368129657003965834854465, .rank rankRow185 rankRow185_checked),
  (86399824875898641093384605432000020545, .nonnormal ⟨8⟩ ⟨43⟩),
  (86399824875928982298044107264706478145, .rank rankRow186 rankRow186_checked),
  (86399824876007869430158812029743267905, .nonnormal ⟨8⟩ ⟨41⟩),
  (86399824882039795732732337315014246465, .nonnormal ⟨1⟩ ⟨34⟩),
  (86399824895966622008038940649539502145, .nonnormal ⟨1⟩ ⟨32⟩),
  (86399830025759852679065733246578851905, .nonnormal ⟨2⟩ ⟨40⟩),
  (86399830025838125903501073210765475905, .nonnormal ⟨2⟩ ⟨41⟩),
  (86504076461212864751908491371281126465, .nonnormal ⟨1⟩ ⟨10⟩),
  (86738642528279096320361441332406862145, .nonnormal ⟨1⟩ ⟨8⟩),
  (90387505065514288522519061761724776465, .nonnormal ⟨1⟩ ⟨4⟩),
  (90387505081298023086298649584392470545, .nonnormal ⟨1⟩ ⟨4⟩),
  (90476122948447684475516062001210344465, .nonnormal ⟨1⟩ ⟨4⟩),
  (90741964491122746919762738623812800785, .nonnormal ⟨1⟩ ⟨4⟩),
  (106338240060481508928832792345664552965, .nonnormal ⟨1⟩ ⟨2⟩),
  (106338240083692883287332186202528808965, .nonnormal ⟨1⟩ ⟨2⟩),
  (106364308897386963369946344523935272965, .nonnormal ⟨1⟩ ⟨2⟩),
  (106755252342497349317367927792468296965, .nonnormal ⟨1⟩ ⟨2⟩),
  (112984386376111662909292295576491130965, .rank rankRow191 rankRow191_checked),
  (112984393110505476621760991029152972885, .nonnormal ⟨8⟩ ⟨2⟩),
  (139568947876373230652655188653312573545, .nonnormal ⟨8⟩ ⟨3⟩),
  (139568951441640543794550380363545313385, .nonnormal ⟨8⟩ ⟨3⟩),
  (171470416685393271835444630500698751105, .nonnormal ⟨2⟩ ⟨7⟩),
  (171470416685469136652974267696756555905, .nonnormal ⟨2⟩ ⟨7⟩),
  (171470421676767212724991745183843352705, .nonnormal ⟨2⟩ ⟨7⟩),
  (171470421676843672560733689802263625857, .nonnormal ⟨2⟩ ⟨7⟩),
  (171470898245305884702344346232205869185, .nonnormal ⟨1⟩ ⟨19⟩),
  (171473027927017194122341914847364579457, .nonnormal ⟨1⟩ ⟨16⟩),
  (171595026580938773238447340820273043585, .nonnormal ⟨1⟩ ⟨11⟩),
  (172140217751005751942909560398286979457, .nonnormal ⟨1⟩ ⟨8⟩),
  (259199459178059516077761423955942441155, .nonnormal ⟨2⟩ ⟨48⟩),
  (259199459178294335751067443848502313155, .nonnormal ⟨2⟩ ⟨40⟩),
  (259199463931748346072102632368310845635, .nonnormal ⟨8⟩ ⟨1⟩),
  (259199474627550285497788207499009065155, .nonnormal ⟨8⟩ ⟨1⟩),
  (338953138925153547590470800371487867135, .nonnormal ⟨8⟩ ⟨1⟩),
  (4003321963775746628980877734491390723, .nonnormal ⟨2⟩ ⟨1⟩),
  (4050235191345198725203904916502612995, .nonnormal ⟨2⟩ ⟨1⟩),
  (4237888033856722959720982217782996995, .nonnormal ⟨2⟩ ⟨1⟩),
  (4988499503946589572771001576225554435, .nonnormal ⟨2⟩ ⟨1⟩),
  (6672203272959577714968129557485651205, .nonnormal ⟨1⟩ ⟨2⟩),
  (6672203296261978454457640613147116805, .nonnormal ⟨1⟩ ⟨2⟩),
  (7063146718160987276368218324147916805, .nonnormal ⟨1⟩ ⟨2⟩),
  (7063146741281340787900718383570636805, .nonnormal ⟨1⟩ ⟨2⟩),
  (22685491128062564230891640495451214097, .nonnormal ⟨1⟩ ⟨4⟩),
  (22685491143908196733744508013301010705, .nonnormal ⟨1⟩ ⟨4⟩),
  (22951332670799522732643700856781554705, .nonnormal ⟨1⟩ ⟨4⟩),
  (22951332686521363120485800897189004305, .nonnormal ⟨1⟩ ⟨4⟩),
  (86504076467481452450826130951662474305, .rank rankRow187 rankRow187_checked),
  (86504076481353664557745630987316106305, .nonnormal ⟨1⟩ ⟨10⟩),
  (86608328059033922603608154638618470465, .rank rankRow188 rankRow188_checked),
  (86738642534493069850891977613916586305, .nonnormal ⟨1⟩ ⟨8⟩),
  (86738642548474510294585684247313465665, .rank rankRow189 rankRow189_checked),
  (87077460221020038291127261229920453185, .rank rankRow190 rankRow190_checked),
  (112984386376214823005134601807693086805, .rank rankRow192 rankRow192_checked),
  (112984386376317983100976908038895042645, .nonnormal ⟨8⟩ ⟨41⟩),
  (112984386402417890318204768541705502805, .nonnormal ⟨1⟩ ⟨32⟩),
  (113427455613903433649703423280839742805, .nonnormal ⟨1⟩ ⟨8⟩),
  (139568947876500663712225096350679695465, .rank rankRow195 rankRow195_checked),
  (139568947876555277880612199649551319145, .nonnormal ⟨8⟩ ⟨3⟩),
  (171595523590343997248411934497397282945, .nonnormal ⟨2⟩ ⟨7⟩),
  (171658074537847838659917626931157410945, .nonnormal ⟨2⟩ ⟨7⟩),
  (171814451928966824064914367969218413185, .nonnormal ⟨2⟩ ⟨7⟩),
  (172142844442357105046177742583129801089, .nonnormal ⟨2⟩ ⟨7⟩),
  (259199474627623104388971011897504563395, .nonnormal ⟨8⟩ ⟨1⟩),
  (259199474627786946894132321794119434435, .rank rankRow198 rankRow198_checked),
  (338953159128334988727876886729473392895, .nonnormal ⟨8⟩ ⟨1⟩),
  (113427455640312821154458202477256070485, .rank rankRow193 rankRow193_checked),
  (113870524904410819303781803146819054165, .rank rankRow194 rankRow194_checked),
  (140116268732151132014330720707198675305, .rank rankRow196 rankRow196_checked),
  (140350834813144189858090274002849666665, .rank rankRow197 rankRow197_checked),
  (259512229402444357352478392854987422915, .rank rankRow199 rankRow199_checked),
  (260215927645423530883757052741940396995, .rank rankRow200 rankRow200_checked),
  (338953159128644469015403805423079260415, .rank rankRow201 rankRow201_checked),
  (340282366920938463463374607431768211455, .rank rankRow202 rankRow202_checked)]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem sectionBlock84_checked : sectionBlock84.checked largeSectionMasks := by
  apply SectionBlock.check_sound
  decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def checkedSectionBlocks : List {block : SectionBlock // block.checked largeSectionMasks} :=
  [⟨sectionBlock0, sectionBlock0_checked⟩,
  ⟨sectionBlock1, sectionBlock1_checked⟩,
  ⟨sectionBlock2, sectionBlock2_checked⟩,
  ⟨sectionBlock3, sectionBlock3_checked⟩,
  ⟨sectionBlock4, sectionBlock4_checked⟩,
  ⟨sectionBlock5, sectionBlock5_checked⟩,
  ⟨sectionBlock6, sectionBlock6_checked⟩,
  ⟨sectionBlock7, sectionBlock7_checked⟩,
  ⟨sectionBlock8, sectionBlock8_checked⟩,
  ⟨sectionBlock9, sectionBlock9_checked⟩,
  ⟨sectionBlock10, sectionBlock10_checked⟩,
  ⟨sectionBlock11, sectionBlock11_checked⟩,
  ⟨sectionBlock12, sectionBlock12_checked⟩,
  ⟨sectionBlock13, sectionBlock13_checked⟩,
  ⟨sectionBlock14, sectionBlock14_checked⟩,
  ⟨sectionBlock15, sectionBlock15_checked⟩,
  ⟨sectionBlock16, sectionBlock16_checked⟩,
  ⟨sectionBlock17, sectionBlock17_checked⟩,
  ⟨sectionBlock18, sectionBlock18_checked⟩,
  ⟨sectionBlock19, sectionBlock19_checked⟩,
  ⟨sectionBlock20, sectionBlock20_checked⟩,
  ⟨sectionBlock21, sectionBlock21_checked⟩,
  ⟨sectionBlock22, sectionBlock22_checked⟩,
  ⟨sectionBlock23, sectionBlock23_checked⟩,
  ⟨sectionBlock24, sectionBlock24_checked⟩,
  ⟨sectionBlock25, sectionBlock25_checked⟩,
  ⟨sectionBlock26, sectionBlock26_checked⟩,
  ⟨sectionBlock27, sectionBlock27_checked⟩,
  ⟨sectionBlock28, sectionBlock28_checked⟩,
  ⟨sectionBlock29, sectionBlock29_checked⟩,
  ⟨sectionBlock30, sectionBlock30_checked⟩,
  ⟨sectionBlock31, sectionBlock31_checked⟩,
  ⟨sectionBlock32, sectionBlock32_checked⟩,
  ⟨sectionBlock33, sectionBlock33_checked⟩,
  ⟨sectionBlock34, sectionBlock34_checked⟩,
  ⟨sectionBlock35, sectionBlock35_checked⟩,
  ⟨sectionBlock36, sectionBlock36_checked⟩,
  ⟨sectionBlock37, sectionBlock37_checked⟩,
  ⟨sectionBlock38, sectionBlock38_checked⟩,
  ⟨sectionBlock39, sectionBlock39_checked⟩,
  ⟨sectionBlock40, sectionBlock40_checked⟩,
  ⟨sectionBlock41, sectionBlock41_checked⟩,
  ⟨sectionBlock42, sectionBlock42_checked⟩,
  ⟨sectionBlock43, sectionBlock43_checked⟩,
  ⟨sectionBlock44, sectionBlock44_checked⟩,
  ⟨sectionBlock45, sectionBlock45_checked⟩,
  ⟨sectionBlock46, sectionBlock46_checked⟩,
  ⟨sectionBlock47, sectionBlock47_checked⟩,
  ⟨sectionBlock48, sectionBlock48_checked⟩,
  ⟨sectionBlock49, sectionBlock49_checked⟩,
  ⟨sectionBlock50, sectionBlock50_checked⟩,
  ⟨sectionBlock51, sectionBlock51_checked⟩,
  ⟨sectionBlock52, sectionBlock52_checked⟩,
  ⟨sectionBlock53, sectionBlock53_checked⟩,
  ⟨sectionBlock54, sectionBlock54_checked⟩,
  ⟨sectionBlock55, sectionBlock55_checked⟩,
  ⟨sectionBlock56, sectionBlock56_checked⟩,
  ⟨sectionBlock57, sectionBlock57_checked⟩,
  ⟨sectionBlock58, sectionBlock58_checked⟩,
  ⟨sectionBlock59, sectionBlock59_checked⟩,
  ⟨sectionBlock60, sectionBlock60_checked⟩,
  ⟨sectionBlock61, sectionBlock61_checked⟩,
  ⟨sectionBlock62, sectionBlock62_checked⟩,
  ⟨sectionBlock63, sectionBlock63_checked⟩,
  ⟨sectionBlock64, sectionBlock64_checked⟩,
  ⟨sectionBlock65, sectionBlock65_checked⟩,
  ⟨sectionBlock66, sectionBlock66_checked⟩,
  ⟨sectionBlock67, sectionBlock67_checked⟩,
  ⟨sectionBlock68, sectionBlock68_checked⟩,
  ⟨sectionBlock69, sectionBlock69_checked⟩,
  ⟨sectionBlock70, sectionBlock70_checked⟩,
  ⟨sectionBlock71, sectionBlock71_checked⟩,
  ⟨sectionBlock72, sectionBlock72_checked⟩,
  ⟨sectionBlock73, sectionBlock73_checked⟩,
  ⟨sectionBlock74, sectionBlock74_checked⟩,
  ⟨sectionBlock75, sectionBlock75_checked⟩,
  ⟨sectionBlock76, sectionBlock76_checked⟩,
  ⟨sectionBlock77, sectionBlock77_checked⟩,
  ⟨sectionBlock78, sectionBlock78_checked⟩,
  ⟨sectionBlock79, sectionBlock79_checked⟩,
  ⟨sectionBlock80, sectionBlock80_checked⟩,
  ⟨sectionBlock81, sectionBlock81_checked⟩,
  ⟨sectionBlock82, sectionBlock82_checked⟩,
  ⟨sectionBlock83, sectionBlock83_checked⟩,
  ⟨sectionBlock84, sectionBlock84_checked⟩]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def sectionBlocks : List SectionBlock := checkedSectionBlocks.map Subtype.val

set_option maxRecDepth 30000 in
theorem sectionBlock_ambient_exact :
    sectionBlocks.map SectionBlock.ambient = transitiveSectionMasks := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem sectionBlock_checked (block : SectionBlock) (hb : block ∈ sectionBlocks) :
    block.checked largeSectionMasks := by
  obtain ⟨⟨_, hc⟩, _, rfl⟩ := List.mem_map.mp hb
  exact hc

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem normalGen_le_three_or_exceptionalMask_of_members
    {G : Subgroup Element} (N : Subgroup G) [N.Normal]
    (hG : ReachesAllLeaves G) {gm nm : Mask}
    (hgm : maskRow gm = IndexTwoCensus.members G)
    (hnm : maskRow nm = IndexTwoCensus.members (N.map G.subtype))
    (hgm_mem : gm ∈ fastMasks) (hnm_mem : nm ∈ fastMasks) :
    normalGenerationNumber N ≤ 3 ∨ (gm = exceptionalSectionMask ∧ nm = exceptionalSectionMask) :=
  section_coverage fastMasks_large_covered
    (fun m hm ht => sectionBlock_ambient_exact ▸ fastMasks_transitive_covered m hm ht)
    sectionBlock_checked N hG hgm hnm hgm_mem hnm_mem

end Erdos1162.TreeSylowEight
end M182

section M206
open scoped commutatorElement

namespace Erdos1162.TreeSylowEight

private theorem relIndex_le_of_defect_products {a k : ℕ} (D N : Subgroup Element) (hDN : D ≤ N)
    (words : Fin k → List Element) (hmem : ∀ i, ∀ g ∈ words i, g ∈ D)
    (hwords : Function.Injective (fun i => (words i).prod))
    (hsize : Nat.card N ≤ a*k) : D.relIndex N ≤ a := by
  have hc : k ≤ Nat.card D := by
    let f (i : Fin k) : D := ⟨(words i).prod,D.list_prod_mem (hmem i)⟩
    simpa only [Nat.card_fin] using Nat.card_le_card_of_injective f
      (fun _ _ eq => hwords (congrArg Subtype.val eq))
  have hi := D.relIndex_mul_card (K := N)
  rw [inf_eq_left.mpr hDN] at hi
  have hb : D.relIndex N * Nat.card D ≤ a * Nat.card D := by
    rw [hi]
    exact hsize.trans (Nat.mul_le_mul_left _ hc)
  exact Nat.le_of_mul_le_mul_right hb Nat.card_pos

private theorem card_subgroup_members (H : Subgroup Element) :
    (IndexTwoCensus.members H).card = Nat.card H := by
  classical
  rw [Nat.card_eq_fintype_card]
  exact (Fintype.card_of_subtype (IndexTwoCensus.members H)
    (fun _ => IndexTwoCensus.mem_members)).symm

private theorem defect_mem_mapped_closure {G : Subgroup Element} (N : Subgroup G)
    {gm nm : Mask} (hgm : maskRow gm = IndexTwoCensus.members G)
    (hnm : maskRow nm = IndexTwoCensus.members (N.map G.subtype))
    (d : Defect) (hd : d.valid gm nm) :
    d.eval ∈ (Subgroup.normalClosure (relativeBurnsideDefects N)).map G.subtype := by
  have hg (x : Element) (hx : maskHas gm x) : x ∈ G :=
    IndexTwoCensus.mem_members.mp (hgm ▸ mem_maskRow.mpr hx)
  have hn (x : Element) (hx : maskHas nm x) : x ∈ N.map G.subtype :=
    IndexTwoCensus.mem_members.mp (hnm ▸ mem_maskRow.mpr hx)
  cases d with
  | square x =>
    obtain ⟨y,hy,rfl⟩ := hn x hd
    refine ⟨y ^ 2,Subgroup.subset_normalClosure (Or.inr ⟨⟨y,hy⟩,rfl⟩),?_⟩
    simp [Defect.eval,pow_two]
  | comm g n =>
    obtain ⟨y,hy,rfl⟩ := hn n hd.2
    let x : G := ⟨g,hg g hd.1⟩
    refine ⟨⁅x,y⁆,Subgroup.subset_normalClosure (Or.inl ⟨⟨x,⟨y,hy⟩⟩,rfl⟩),?_⟩
    simp [Defect.eval,commutatorElement_def,x]

theorem normalGen_le_of_defect_products {G : Subgroup Element} (N : Subgroup G) [N.Normal]
    {gm nm : Mask} (hgm : maskRow gm = IndexTwoCensus.members G)
    (hnm : maskRow nm = IndexTwoCensus.members (N.map G.subtype)) {b k : ℕ}
    (words : Fin k → List Defect) (hvalid : ∀ i, ∀ d ∈ words i, d.valid gm nm)
    (hdistinct : Function.Injective (fun i => ((words i).map Defect.eval).prod))
    (hsize : (maskRow nm).card ≤ 2^b*k) : normalGenerationNumber N ≤ b := by
  apply normalGen_le_of_relativeBurnside_relIndex (element_isPGroup.to_subgroup G)
  let D := Subgroup.normalClosure (relativeBurnsideDefects N)
  have hDN : D ≤ N := Subgroup.normalClosure_le_normal (relativeBurnsideDefects_subset N)
  change D.relIndex N ≤ 2^b
  rw [← Subgroup.relIndex_map_map_of_injective D N G.subtype_injective]
  have hcard : Nat.card (N.map G.subtype) ≤ 2^b*k := by
    simpa only [hnm,card_subgroup_members] using hsize
  refine relIndex_le_of_defect_products _ _ (Subgroup.map_mono hDN)
    (fun i => (words i).map Defect.eval) ?_ hdistinct hcard
  intro i d hd
  obtain ⟨letter, hm, rfl⟩ := List.mem_map.mp hd
  exact defect_mem_mapped_closure N hgm hnm letter (hvalid i letter hm)

def RankRow.checkedTwo (r : RankRow) : Prop :=
  (∀ i, ∀ d ∈ r.word i, d.valid r.ambient r.normal) ∧
  Function.Injective (fun i => ((r.word i).map Defect.eval).prod) ∧
  (maskRow r.normal).card ≤ 4*r.words.length

instance instDecidableRankRowCheckedTwo (r : RankRow) : Decidable r.checkedTwo := by
  unfold RankRow.checkedTwo Function.Injective
  infer_instance

theorem RankRow.normalGen_le_two (r : RankRow) (h : r.checkedTwo)
    {G : Subgroup Element} (N : Subgroup G) [N.Normal]
    (hgm : maskRow r.ambient = IndexTwoCensus.members G)
    (hnm : maskRow r.normal = IndexTwoCensus.members (N.map G.subtype)) : normalGenerationNumber N ≤ 2 :=
  normalGen_le_of_defect_products N hgm hnm r.word h.1 h.2.1 h.2.2

inductive ProperSectionOutcome where
  | rank (row : RankRow) (sound : row.checkedTwo)
  | nonnormal (ambientElement normalElement : Element)

def ProperSectionOutcome.checked (gm nm : Mask) : ProperSectionOutcome → Prop
  | .rank row _ => row.ambient = gm ∧ row.normal = nm
  | .nonnormal g n => (SectionOutcome.nonnormal g n).checked gm nm

instance instDecidableProperSectionOutcomeChecked (gm nm : Mask) (outcome : ProperSectionOutcome) :
    Decidable (outcome.checked gm nm) := by
  cases outcome <;> unfold ProperSectionOutcome.checked <;> infer_instance

theorem ProperSectionOutcome.sound {G : Subgroup Element} (N : Subgroup G) [N.Normal]
    {gm nm : Mask} (hgm : maskRow gm = IndexTwoCensus.members G)
    (hnm : maskRow nm = IndexTwoCensus.members (N.map G.subtype))
    (outcome : ProperSectionOutcome) (h : outcome.checked gm nm) : normalGenerationNumber N ≤ 2 := by
  cases outcome with
  | rank row hc =>
    exact row.normalGen_le_two hc N (h.1 ▸ hgm) (h.2 ▸ hnm)
  | nonnormal g n =>
    exfalso
    have hg : g ∈ G := IndexTwoCensus.mem_members.mp (hgm ▸ mem_maskRow.mpr h.1)
    have hn := IndexTwoCensus.mem_members.mp (hnm ▸ mem_maskRow.mpr h.2.1)
    obtain ⟨y,hy,rfl⟩ := hn
    let x : G := ⟨g,hg⟩
    have hc : g * y.val * g⁻¹ ∈ N.map G.subtype :=
      ⟨x*y*x⁻¹,Subgroup.Normal.conj_mem y hy x,rfl⟩
    have hh := mem_maskRow.mp (hnm.symm ▸ IndexTwoCensus.mem_members.mpr hc)
    have hf : maskHas nm (g * y.val * g⁻¹) = false := h.2.2
    change maskHas nm (g * y.val * g⁻¹) = true at hh
    rw [hf] at hh
    contradiction

structure ProperSectionBlock where
  ambient : Mask
  outcomes : List (Mask × ProperSectionOutcome)

def ProperSectionBlock.checked (masks : List Mask) (block : ProperSectionBlock) : Prop :=
  (∀ c ∈ block.outcomes, c.2.checked block.ambient c.1) ∧
  ∀ nm ∈ masks, nm ≠ block.ambient → nm &&& block.ambient = nm →
    nm ∈ block.outcomes.map Prod.fst

def ProperSectionBlock.check (masks : List Mask) (block : ProperSectionBlock) : Bool :=
  block.outcomes.all (fun c => decide (c.2.checked block.ambient c.1)) &&
    masks.all (fun nm =>
      (nm == block.ambient) || (nm &&& block.ambient != nm) ||
      block.outcomes.any (fun c => c.1 == nm))

theorem ProperSectionBlock.check_sound (masks : List Mask) (block : ProperSectionBlock)
    (h : block.check masks = true) : block.checked masks := by
  simp only [ProperSectionBlock.check,Bool.and_eq_true] at h
  obtain ⟨hlocal,hcover⟩ := h
  refine ⟨all_decide_sound hlocal,?_⟩
  intro nm hn hproper hsub
  have hh := (List.all_eq_true.mp hcover) nm hn
  have he : block.outcomes.any (fun c => c.1 == nm) = true := by
    simpa [hproper,hsub] using hh
  obtain ⟨candidate,hc,heq⟩ := List.any_eq_true.mp he
  exact List.mem_map.mpr ⟨candidate,hc,beq_iff_eq.mp heq⟩

theorem proper_section_coverage {masks largeMasks : List Mask} {blocks : List ProperSectionBlock}
    (hlarge : ∀ nm ∈ masks, nm ∈ largeMasks ∨ (maskRow nm).card ≤ 4)
    (htrans : ∀ gm ∈ masks, TransitiveMask gm → gm ≠ exceptionalSectionMask →
      gm ∈ blocks.map ProperSectionBlock.ambient)
    (hblocks : ∀ block ∈ blocks, block.checked largeMasks)
    {G : Subgroup Element} (N : Subgroup G) [N.Normal]
    (hG : ReachesAllLeaves G) {gm nm : Mask}
    (hgm : maskRow gm = IndexTwoCensus.members G)
    (hnm : maskRow nm = IndexTwoCensus.members (N.map G.subtype))
    (hgm_mem : gm ∈ masks) (hnm_mem : nm ∈ masks) (hproper : nm ≠ gm)
    (hnonexceptional : gm ≠ exceptionalSectionMask) : normalGenerationNumber N ≤ 2 := by
  rcases hlarge nm hnm_mem with hnlarge | hnsmall
  · obtain ⟨block,hb,rfl⟩ := List.mem_map.mp
      (htrans gm hgm_mem (transitiveMask_of_reachesAllLeaves hgm hG) hnonexceptional)
    have hsub : maskRow nm ⊆ maskRow block.ambient := by
      intro x hx
      rw [hnm,IndexTwoCensus.mem_members] at hx
      rw [hgm,IndexTwoCensus.mem_members]
      obtain ⟨y,_,rfl⟩ := hx
      exact y.property
    have hm := (hblocks block hb).2 nm hnlarge hproper (and_eq_of_maskRow_subset hsub)
    obtain ⟨⟨m,outcome⟩,ho,rfl⟩ := List.mem_map.mp hm
    exact outcome.sound N hgm hnm ((hblocks block hb).1 (m,outcome) ho)
  · apply normalGen_le_of_defect_products (k := 1) N hgm hnm (fun _ => [])
    · simp
    · intro i j _
      exact Subsingleton.elim i j
    · simpa using hnsmall

end Erdos1162.TreeSylowEight
end M206

section M232
namespace Erdos1162.ElementaryEightModule

structure SaturationWitness where
  actor : BitVec 3
  vector : Word
  functional : Word

def SaturationWitness.check (w : SaturationWitness) (annihilators : List Word) (e : SeedRow) : Bool :=
  maskHas e.mask w.vector && annihilators.contains w.functional &&
    decide (dot w.functional (decode (displacement w.actor w.vector)) = 1)

theorem SaturationWitness.sound (w : SaturationWitness) (b e : SeedRow) (annihilators : List Word)
    (hc : w.check annihilators e = true) (hb : b.check = true)
    (ha : annihilators.all (annihilatorCheck b) = true) {B E : Submodule K V}
    (hB : ∀ a, maskHas b.mask a ↔ decode a ∈ B) (hE : ∀ a, maskHas e.mask a ↔ decode a ∈ E) :
    ∃ v ∈ E, (fun i => v (w.actor ^^^ i) + v i) ∉ augmentation B := by
  simp only [SaturationWitness.check,Bool.and_eq_true,decide_eq_true_eq,and_assoc] at hc
  refine ⟨decode w.vector,(hE _).mp hc.1,?_⟩
  intro hv
  rw [← decode_displacement] at hv
  have hm : w.functional ∈ annihilators := by simpa using hc.2.1
  have hz := annihilatorCheck_sound b w.functional hb (List.all_eq_true.mp ha _ hm) hB hv
  rw [LinearMap.mem_ker,hc.2.2] at hz
  exact one_ne_zero hz

structure SaturationPair (n : ℕ) where
  upper : Fin n
  allowed : List (BitVec 3)
  obstructions : List SaturationWitness

def SaturationPair.check {n : ℕ} (p : SaturationPair n) (rows : Fin n → SeedRow)
    (annihilators : List Word) : Bool :=
  decide (p.allowed.length ≤ 2) && p.obstructions.all (fun w => w.check annihilators (rows p.upper)) &&
    (List.finRange 8).all fun g => p.allowed.contains (BitVec.ofNat 3 g.val) ||
      p.obstructions.any (fun w => w.actor == BitVec.ofNat 3 g.val)

theorem SaturationPair.sound {n : ℕ} (p : SaturationPair n) (rows : Fin n → SeedRow) (i : Fin n)
    (annihilators : List Word) (hc : p.check rows annihilators = true) (hb : (rows i).check = true)
    (ha : annihilators.all (annihilatorCheck (rows i)) = true) {B E : Submodule K V}
    (hB : ∀ a, maskHas (rows i).mask a ↔ decode a ∈ B)
    (hE : ∀ a, maskHas (rows p.upper).mask a ↔ decode a ∈ E)
    (D : Set (BitVec 3)) (hD : 4 ≤ Nat.card D)
    (haug : ∀ g ∈ D, ∀ v ∈ E, (fun j => v (g ^^^ j) + v j) ∈ augmentation B) : False := by
  simp only [SaturationPair.check,Bool.and_eq_true,decide_eq_true_eq,and_assoc] at hc
  have hAllowed (g : BitVec 3) (hg : g ∈ D) : g ∈ p.allowed := by
    have h := List.all_eq_true.mp hc.2.2 ⟨g.toNat,g.isLt⟩ (List.mem_finRange _)
    simp only [BitVec.ofNat_toNat,BitVec.setWidth_eq,Bool.or_eq_true] at h
    rcases h with h | h
    · simpa using h
    · obtain ⟨w,hw,hg'⟩ := List.any_eq_true.mp h
      have he : w.actor = g := beq_iff_eq.mp hg'
      obtain ⟨v,hv,hbad⟩ := w.sound _ _ annihilators (List.all_eq_true.mp hc.2.1 w hw) hb ha hB hE
      exact (hbad (he.symm ▸ haug g hg v hv)).elim
  let f : D → ↥p.allowed.toFinset := fun g => ⟨g.val,List.mem_toFinset.mpr (hAllowed g.val g.property)⟩
  have hf : Function.Injective f := by
    intro x y h
    have he := congrArg Subtype.val h
    exact Subtype.ext he
  have hcard := Nat.card_le_card_of_injective f hf
  have hfin : Nat.card ↥p.allowed.toFinset = p.allowed.toFinset.card := by
    rw [Nat.card_eq_fintype_card,Fintype.card_coe]
  rw [hfin] at hcard
  have hlen := List.toFinset_card_le p.allowed
  omega

inductive HeadCertificate (n : ℕ) where
  | low (generators : List (BitVec 3 × Word))
  | high (annihilators : List Word) (pairs : List (SaturationPair n))

def HeadCertificate.check {n : ℕ} (rows : Fin n → SeedRow) (i : Fin n) : HeadCertificate n → Bool
  | .low gs => lowHeadCheck (rows i) gs
  | .high annihilators ps => annihilators.all (annihilatorCheck (rows i)) &&
    ps.all (fun p => p.check rows annihilators) &&
    (List.finRange n).all fun j => (i == j) || !maskLe (rows i).mask (rows j).mask ||
      ps.any fun p => p.upper == j

private theorem p232_maskLe_complete {m n : Mask} (h : ∀ w, maskHas m w → maskHas n w) : maskLe m n = true := by
  apply beq_iff_eq.mpr
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  let w := BitVec.ofNat 8 i
  have hw : w.toNat = i := by simp [w, Nat.mod_eq_of_lt hi]
  rw [← hw, BitVec.getLsbD_and]
  change (maskHas m w && maskHas n w) = maskHas m w
  by_cases hm : maskHas m w
  · simp [hm,h _ hm]
  · simp [hm]

theorem saturation_of_checked_heads {n : ℕ} (rows : Fin n → CertifiedRow)
    (i j : Fin n) (cert : HeadCertificate n)
    (hc : cert.check (fun k => (rows k).val) i = true)
    {B E : Submodule K V} (hBE : B ≤ E) (hhead : Nat.card B = 8*Nat.card (augmentation B))
    (hB : ∀ v, maskHas (rows i).val.mask v ↔ decode v ∈ B)
    (hE : ∀ v, maskHas (rows j).val.mask v ↔ decode v ∈ E)
    (D : Set (BitVec 3)) (hD : 4 ≤ Nat.card D)
    (haug : ∀ g ∈ D, ∀ v ∈ E, (fun k => v (g ^^^ k) + v k) ∈ augmentation B) : B = E := by
  by_cases h : i = j
  · subst j
    apply le_antisymm hBE
    intro v hv
    have hm := (hE (encode v)).mpr (by simpa only [decode_encode] using hv)
    simpa only [decode_encode] using (hB _).mp hm
  · cases cert with
    | low gs =>
      exact False.elim ((Nat.ne_of_lt (lowHeadCheck_sound _ _ hc hB)) hhead)
    | high annihilators ps =>
      have hle : maskLe (rows i).val.mask (rows j).val.mask = true :=
        p232_maskLe_complete (fun v hv => (hE v).mpr (hBE ((hB v).mp hv)))
      simp only [HeadCertificate.check,Bool.and_eq_true,and_assoc] at hc
      have hcovered := List.all_eq_true.mp hc.2.2 j (List.mem_finRange _)
      have hAny : (ps.any fun p => p.upper == j) = true := by simpa [h,hle] using hcovered
      obtain ⟨p,hp,hj⟩ := List.any_eq_true.mp hAny
      have he : p.upper = j := beq_iff_eq.mp hj
      have hp' := List.all_eq_true.mp hc.2.1 p hp
      exact (p.sound _ i annihilators hp' (rows i).property hc.1 hB (he.symm ▸ hE) D hD haug).elim

end Erdos1162.ElementaryEightModule
end M232

section M247
namespace Erdos1162.ExtraspecialBinaryModule

def carryMaskMem (m : BitVec 256) (v : Fin 8 → ZMod 2) : Prop :=
  ∃ a : BitVec 8, vector a = v ∧ inMask m a = true

theorem carryMaskMem_iff {M : Submodule (ZMod 2) (Fin 8 → ZMod 2)}
    {m : BitVec 256} {v : Fin 8 → ZMod 2}
    (hM : ∀ a, vector a ∈ M ↔ inMask m a = true) :
    carryMaskMem m v ↔ v ∈ M := by
  obtain ⟨a,rfl⟩ := vector_surjective v
  constructor
  · rintro ⟨b,he,hb⟩
    rw [← he]
    exact (hM b).mpr hb
  · intro ha
    exact ⟨a,rfl,(hM a).mp ha⟩

private abbrev p247_Vector := Fin 8 → ZMod 2
private abbrev p247_Offsets := Fin 4 → p247_Vector
private abbrev p247_Constraint := p247_Offsets →ₗ[ZMod 2] ZMod 2

private def p247_maskRow (i : Fin 3) : BitVec 256 × BitVec 256 :=
  headTwoMasks[i.val]'(by exact i.isLt)

private def p247_kernelRows (i : Fin 3) : List (BitVec 8) :=
  ![[3,149,85,48,12], [15,204,60], [255]] i

private def p247_augmentationRows (i : Fin 3) : List (BitVec 8) :=
  ![[3,129,65,33,17,9,5], [3,149,85,48,12], [15,204,60]] i

private def p247_witnesses (i : Fin 3) : List (BitVec 97) :=
  ![
    [64721959373253498468950867968, 39614081257132168796771975168,
      39963158587545892970968383488, 39614081257132168796771975168,
      39963158587545892970968383488, 0, 64721959373253498468950867968,
      30078981086376684838570688512, 9903520314283042199192993792,
      114258903757782543531711135744, 0, 30078981086376684838570688512,
      9903520314283042199192993792, 114258903757782543531711135744, 0, 0, 0,
      104299470774798581084381511680, 104299470774798581084381511680,
      104357499214140083284767408128, 104357499214140083284767408128, 0,
      104357499359408192865230127104, 104357499359408192865230127104, 0, 0,
      104357499211834240275553714176, 104357499211834240275553714176],
    [95170067325593321472, 92233720368547758080, 95170067325593321472, 2936346957045563392,
      95170067325593321472, 40118065480616378368, 55340232221128654848, 40118065480616378368,
      40118065480616378368, 21671321406906826752, 0, 864691128455135232, 864691128455135232, 0,
      0, 0, 70368744177664, 70368744177664, 0, 0],
    [0, 103079215104, 103079215104, 34359738368, 0, 34359738368, 0, 0, 0, 0, 0, 0]] i

private def p247_rowFunctional (r : BitVec 8) : p247_Vector →ₗ[ZMod 2] ZMod 2 where
  toFun v := ∑ j, vector r j * v j
  map_add' a b := by simp [mul_add,Finset.sum_add_distrib]
  map_smul' a b := by simp [smul_eq_mul,Finset.mul_sum,mul_left_comm]

private def p247_annihilatedBy (rows : List (BitVec 8)) (v : p247_Vector) : Bool :=
  rows.all fun r => decide (p247_rowFunctional r v = 0)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem annihilator_masks_checked : ∀ i : Fin 3, ∀ a : Fin 256,
    let v := BitVec.ofFin a
    (inMask (p247_maskRow i).1 v = p247_annihilatedBy (p247_kernelRows i) (vector v)) ∧
      (inMask (p247_maskRow i).2 v = p247_annihilatedBy (p247_augmentationRows i) (vector v)) := by
  decide +kernel

private theorem carryMaskMem_iff_annihilatedBy {m : BitVec 256} (rows : List (BitVec 8))
    (hm : ∀ a, inMask m a = p247_annihilatedBy rows (vector a)) (v : p247_Vector) :
    carryMaskMem m v ↔ ∀ r ∈ rows, p247_rowFunctional r v = 0 := by
  obtain ⟨a,rfl⟩ := vector_surjective v
  have hs : carryMaskMem m (vector a) ↔ inMask m a = true := by
    constructor
    · rintro ⟨b,hb,hh⟩
      exact (vector_injective hb) ▸ hh
    · intro ha
      exact ⟨a,rfl,ha⟩
  rw [hs,hm]
  simp [p247_annihilatedBy,List.all_eq_true]

private def p247_squareConstraint (j : Fin 4) (r : BitVec 8) : p247_Constraint :=
  (p247_rowFunctional r).comp (carryOffsets (squareLetters j))

private def p247_relatorConstraint (j : Fin 11) (r : BitVec 8) : p247_Constraint :=
  (p247_rowFunctional r).comp (carryOffsets (carryRelator j))

private def inputs (i : Fin 3) : List p247_Constraint :=
  ((List.finRange 4).flatMap fun j => (p247_kernelRows i).map (p247_squareConstraint j)) ++
    (List.finRange 11).flatMap fun j => (p247_augmentationRows i).map (p247_relatorConstraint j)

private def p247_terms (i : Fin 3) (mask : BitVec 97) : List p247_Constraint :=
  (inputs i).zipIdx.filterMap fun (f,n) => if mask.getLsbD n then some f else none

private theorem terms_subset_inputs (i : Fin 3) (mask : BitVec 97) {f : p247_Constraint}
    (hf : f ∈ p247_terms i mask) : f ∈ inputs i := by
  obtain ⟨⟨g,n⟩,hg,hf⟩ := List.mem_filterMap.mp hf
  cases h : mask.getLsbD n
  · simp [h] at hf
  · have he : g = f := by simpa [h] using hf
    obtain ⟨hn,hg'⟩ := List.mem_zipIdx' hg
    rw [← he,hg']
    exact List.getElem_mem hn

private def offsetBasis (i : Fin 4) (j : Fin 8) : p247_Offsets := Pi.single i (Pi.single j 1)

private def targetSum (i : Fin 3) (j : Fin 4) (k : Fin (p247_augmentationRows i).length) : p247_Constraint :=
  (p247_terms i ((p247_witnesses i)[j.val * (p247_augmentationRows i).length + k.val]?.getD 0)).sum

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private theorem constraints_checked : ∀ (i : Fin 3) (j : Fin 4)
    (k : Fin (p247_augmentationRows i).length) (u : Fin 4) (v : Fin 8),
    p247_squareConstraint j ((p247_augmentationRows i).get k) (offsetBasis u v) =
      targetSum i j k (offsetBasis u v) := by
  decide +kernel

private theorem p247_constraint_eq_of_basis {f g : p247_Constraint}
    (h : ∀ i j, f (offsetBasis i j) = g (offsetBasis i j)) : f = g := by
  apply LinearMap.ext
  intro x
  have he : x = ∑ i : Fin 4, ∑ j : Fin 8, x i j • offsetBasis i j := by
    funext i j
    simp only [Finset.sum_apply,Pi.smul_apply]
    rw [Finset.sum_eq_single i]
    · rw [Finset.sum_eq_single j]
      · simp [offsetBasis]
      · intro l _ hl
        simp [offsetBasis,Pi.single_eq_of_ne (Ne.symm hl)]
      · simp
    · intro l _ hl
      simp [offsetBasis,Pi.single_eq_of_ne (Ne.symm hl)]
    · simp
  calc
    f x = f (∑ i : Fin 4, ∑ j : Fin 8, x i j • offsetBasis i j) := congrArg f he
    _ = ∑ i : Fin 4, ∑ j : Fin 8, x i j • f (offsetBasis i j) := by
      simp only [map_sum,map_smul]
    _ = ∑ i : Fin 4, ∑ j : Fin 8, x i j • g (offsetBasis i j) := by
      simp only [h]
    _ = g (∑ i : Fin 4, ∑ j : Fin 8, x i j • offsetBasis i j) := by
      simp only [map_sum,map_smul]
    _ = g x := congrArg g he.symm

private theorem targetSum_eq_zero_of_inputs (i : Fin 3) (j : Fin 4)
    (k : Fin (p247_augmentationRows i).length) (x : p247_Offsets)
    (hin : ∀ f ∈ inputs i, f x = 0) : targetSum i j k x = 0 := by
  let L := p247_terms i ((p247_witnesses i)[j.val * (p247_augmentationRows i).length + k.val]?.getD 0)
  have hL : ∀ f ∈ L, f x = 0 := fun f hf => hin f (terms_subset_inputs _ _ hf)
  suffices hs : ∀ l : List p247_Constraint, (∀ f ∈ l, f x = 0) → l.sum x = 0 from hs L hL
  intro l
  induction l with
  | nil => intro _; rfl
  | cons f l ih =>
    intro hl
    rw [List.sum_cons,LinearMap.add_apply,hl f List.mem_cons_self,zero_add]
    exact ih (fun g hg => hl g (List.mem_cons_of_mem _ hg))

theorem carry_squares_mem_augmentation_of_constraints
    (row : BitVec 256 × BitVec 256) (hrow : row ∈ headTwoMasks) (x : Fin 4 → Fin 8 → ZMod 2)
    (hsq : ∀ j, carryMaskMem row.1 (carryOffsets (squareLetters j) x))
    (hrel : ∀ j, carryMaskMem row.2 (carryOffsets (carryRelator j) x)) :
    ∀ j, carryMaskMem row.2 (carryOffsets (squareLetters j) x) := by
  obtain ⟨n,hn,rfl⟩ := List.mem_iff_getElem.mp hrow
  let i : Fin 3 := ⟨n,hn⟩
  let hK := carryMaskMem_iff_annihilatedBy (p247_kernelRows i) (m := (p247_maskRow i).1)
    (fun a => by simpa using (annihilator_masks_checked i a.toFin).1)
  let hA := carryMaskMem_iff_annihilatedBy (p247_augmentationRows i) (m := (p247_maskRow i).2)
    (fun a => by simpa using (annihilator_masks_checked i a.toFin).2)
  have hin (f : p247_Constraint) (hf : f ∈ inputs i) : f x = 0 := by
    rcases List.mem_append.mp hf with hf | hf
    · obtain ⟨j,_,hf⟩ := List.mem_flatMap.mp hf
      obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hf
      exact (hK _).mp (hsq j) r hr
    · obtain ⟨j,_,hf⟩ := List.mem_flatMap.mp hf
      obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hf
      exact (hA _).mp (hrel j) r hr
  intro j
  apply (hA _).mpr
  intro r hr
  obtain ⟨k,rfl⟩ := List.mem_iff_get.mp hr
  have hEq := p247_constraint_eq_of_basis (constraints_checked i j k)
  change p247_squareConstraint j ((p247_augmentationRows i).get k) x = 0
  rw [hEq]
  exact targetSum_eq_zero_of_inputs i j k x hin

end Erdos1162.ExtraspecialBinaryModule
end M247

section M248
open scoped commutatorElement

namespace Erdos1162.ExtraspecialBinaryModule

open ExtraspecialBlock TreeSylowEight

private def lettersWord (l : List (Fin 4)) : Fin 128 :=
  l.foldr (fun i acc => product (carryGenerator i) acc) 0

private def monomialLetters (a b c d e : Bool) : List (Fin 4) :=
  (if e then [0, 2, 0, 2] else []) ++ (if a then [0] else []) ++ (if b then [1] else []) ++
    (if c then [2] else []) ++ (if d then [3] else [])

private theorem masked_word_eq_monomial : ∀ w : Fin 128, blockWordMask.testBit w.val = true →
    ∃ a b c d e : Bool, lettersWord (monomialLetters a b c d e) = w := by
  decide +kernel

private theorem carryGenerator_masked : ∀ i : Fin 4,
    blockWordMask.testBit (carryGenerator i).val = true := by
  decide +kernel

private theorem action_lettersWord_mem (l : List (Fin 4)) :
    action (word (lettersWord l)) ∈
      Subgroup.closure (Set.range fun i : Fin 4 => action (word (carryGenerator i))) := by
  induction l with
  | nil =>
    rw [show lettersWord [] = 0 from rfl, word_zero, map_one]
    exact Subgroup.one_mem _
  | cons i l ih =>
    rw [show lettersWord (i :: l) = product (carryGenerator i) (lettersWord l) from rfl,
      word_product, map_mul]
    exact Subgroup.mul_mem _ (Subgroup.subset_closure ⟨i, rfl⟩) ih

theorem closure_carryGenerator_actions_eq_finBlock :
    Subgroup.closure (Set.range fun i : Fin 4 => action (word (carryGenerator i))) = finBlock := by
  apply le_antisymm
  · rw [Subgroup.closure_le]
    rintro _ ⟨i, rfl⟩
    exact mem_finBlock_iff_exists_masked_word.mpr ⟨_, carryGenerator_masked i, rfl⟩
  · intro g hg
    obtain ⟨w, hw, rfl⟩ := mem_finBlock_iff_exists_masked_word.mp hg
    obtain ⟨a, b, c, d, e, rfl⟩ := masked_word_eq_monomial w hw
    exact action_lettersWord_mem _

end Erdos1162.ExtraspecialBinaryModule

namespace Erdos1162

theorem abelianization_sq_eq_one_of_lifts {G H J : Type*} [Group G] [Group H]
    (φ : G →* H) (lift : J → G)
    (hspan : Subgroup.closure (Set.range fun j => φ (lift j)) = φ.range)
    (hkerSq : ∀ k : φ.ker, k ^ 2 = 1) (hliftSq : ∀ j, lift j ^ 2 ∈ commutator G) :
    ∀ a : Group.Abelianization G, a ^ 2 = 1 := by
  let square : G →* Group.Abelianization G := (powMonoidHom 2).comp Group.Abelianization.of
  have hkernel : φ.ker ≤ square.ker := by
    intro g hg
    change Group.Abelianization.of g ^ 2 = 1
    have hsq : g ^ 2 = 1 := congrArg Subtype.val (hkerSq ⟨g, hg⟩)
    rw [← map_pow, hsq, map_one]
  have himage : φ.range ≤ square.ker.map φ := by
    rw [← hspan, Subgroup.closure_le]
    rintro _ ⟨j, rfl⟩
    refine Subgroup.mem_map.mpr ⟨lift j, ?_, rfl⟩
    change Group.Abelianization.of (lift j) ^ 2 = 1
    rw [← map_pow]
    exact MonoidHom.mem_ker.mp (by simpa only [Group.Abelianization.ker_of] using hliftSq j)
  intro a
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective a
  change g ∈ square.ker
  rw [← Subgroup.comap_map_eq_self hkernel]
  exact himage ⟨g, rfl⟩

end Erdos1162
end M248
