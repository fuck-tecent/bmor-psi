import Conjectures.Erdos.P1162.P02
import Conjectures.Erdos.P1162.P06
import Conjectures.Erdos.P1162.P10
import Conjectures.Erdos.P1162.P12
import Conjectures.Erdos.P1162.P15
import Conjectures.Erdos.P1162.P17
import Conjectures.Erdos.P1162.P21
import Conjectures.Erdos.P1162.P24
import Conjectures.Erdos.P1162.P26
import Conjectures.Erdos.P1162.P30
import Conjectures.Erdos.P1162.P32
import Conjectures.Erdos.P1162.P35
import Conjectures.Erdos.P1162.P37
import Conjectures.Erdos.P1162.P40
import Conjectures.Erdos.P1162.P41
import Conjectures.Erdos.P1162.P43
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic
import Mathlib.Tactic.Ring

/-
Adapted from plasma-ai/erdos-1162 (Apache-2.0 License).
-/

section M128
namespace Erdos1162

open Equiv WreathProduct

private theorem prime_character_product_le_affine_wreath_order_budget (n r b : ℕ) :
    (((n.primeFactorsList.map (fun p => (p^(b/p))^r)).prod:ℕ):ℝ) ≤
      (2:ℝ)^((r:ℝ)*affineWreathOrderBudget n*b) := by
  have listBound (l : List ℕ) (hl : ∀ p ∈ l, p.Prime) :
      (((l.map (fun p => (p^(b/p))^r)).prod:ℕ):ℝ) ≤
        (2:ℝ)^((r:ℝ)*(l.map affinePrimeFactorWeight).sum*b) := by
    induction l with
    | nil => simp
    | cons p l ih =>
      have hp := hl p (by simp)
      have h₁ : (((p^(b/p))^r:ℕ):ℝ) ≤ (2:ℝ)^((r:ℝ)*affinePrimeFactorWeight p*b) := by
        rw [← pow_mul,Nat.cast_pow]
        convert prime_character_power_le_of_logb_slope p b r hp.one_lt.le _
          (affinePrimeFactorWeight_nonneg p) (prime_character_slope_le_affine_weight hp) using 2
        ring
      have h₂ := ih (fun q hq => hl q (List.mem_cons_of_mem _ hq))
      simp only [List.map_cons,List.prod_cons,List.sum_cons,Nat.cast_mul]
      refine (mul_le_mul h₁ h₂ (Nat.cast_nonneg _) (Real.rpow_nonneg (by norm_num) _)).trans_eq ?_
      rw [← Real.rpow_add (by norm_num : (0:ℝ) < 2)]
      congr 1
      ring
  exact listBound _ (fun _ => Nat.prime_of_mem_primeFactorsList)

theorem weighted_wreath_top_comparison_of_cycle_cover
    {A D Q I : Type} [Group A] [Finite A] [Group D] [Finite D]
    [Group Q] [MulAction Q I] [Fintype I] [DecidableEq I]
    (ρ : A →* WreathProduct D Q I) (hρ : Function.Injective ρ)
    (htop : Function.Surjective (rightHom.comp ρ)) (hfull : WreathProduct.SurjectiveOnBlockStabilizers ρ)
    (g : A) {r : ℕ} (seeds : Fin r → I)
    (hcover : ∀ i, ∃ j : Fin r, ∃ n : ℕ, (ρ g).right^n • seeds j = i) :
    ∃ (C : ℝ) (k : ℕ), 0 ≤ C ∧ ∀ (b : ℕ) (J : Subgroup (Perm (Fin b))),
      (Nat.card (OrbitQuotientMap J A):ℝ) ≤ C*((b+1:ℕ):ℝ)^k*
        (2:ℝ)^((r:ℝ)*affineWreathOrderBudget (Nat.card D)*b)*Nat.card (OrbitQuotientMap J Q) := by
  obtain ⟨C,k,hbound⟩ := symbolic_wreath_top_comparison_of_cycle_cover ρ hρ htop hfull g seeds hcover
  refine ⟨C,k,Nat.cast_nonneg _,fun b J => ?_⟩
  let M (p : ℕ) := p^(b/p)
  have hM (p : ℕ) : 1 ≤ M p := by
    by_cases hp : p = 0
    · simp [M,hp]
    · exact Nat.one_le_pow _ _ (by omega)
  have h := hbound b J M hM (fun p F hp _ _ => permutation_prime_character_card_le hp F)
  have hcast : (Nat.card (OrbitQuotientMap J A):ℝ) ≤ (C:ℝ)*((b+1:ℕ):ℝ)^k*
      (((Nat.card D).primeFactorsList.map (fun p => M p^r)).prod:ℕ)*
        Nat.card (OrbitQuotientMap J Q) := by exact_mod_cast h
  exact hcast.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (prime_character_product_le_affine_wreath_order_budget (Nat.card D) r b) (by positivity)) (Nat.cast_nonneg _))

end Erdos1162
end M128

section M201
namespace Erdos1162.ExtraspecialBinaryModule

open ExtraspecialBlock TreeSylowEight BinaryPermutationGeneration

theorem card_code_list {C : Type*} {α : Type*} [DecidableEq α]
    (l : List α) (f : C → {a : α // a ∈ l}) (hf : Function.Injective f) :
    Nat.card C ≤ l.length := by
  apply (Nat.card_le_card_of_injective f hf).trans
  rw [Nat.card_congr (Equiv.subtypeEquivRight (fun _ => List.mem_toFinset.symm))]
  rw [Nat.card_eq_fintype_card,Fintype.card_coe]
  exact List.toFinset_card_le l

theorem vector_word_difference {g : finBlock} {w : Fin 128}
    (hg : g.val = action (word w)) (a : BitVec 8) :
    vector (actWord w a ^^^ a) = shift g⁻¹ (vector a) + vector a := by
  funext i
  rw [vector_xor,Pi.add_apply,Pi.add_apply,vector_actWord,shift_apply,inv_inv]
  change vector a (action (word w) i) + vector a i = vector a (g.val i) + vector a i
  rw [hg]

variable {K A : Submodule (ZMod 2) (Fin 8 → ZMod 2)} {k a : Fin 15}

theorem fixed_axis_le (hk : ∀ v, vector v ∈ K ↔ inMask (moduleMask k) v = true)
    (ha : ∀ v, vector v ∈ A ↔ inMask (moduleMask a) v = true) :
    Nat.card {v : Fin 8 → ZMod 2 // fixedAxis K A v} ≤ (carryFixedCodes k a).length := by
  classical
  let e := Equiv.ofBijective vector ⟨vector_injective,vector_surjective⟩
  let f (v : {v : Fin 8 → ZMod 2 // fixedAxis K A v}) : {b : BitVec 8 // b ∈ carryFixedCodes k a} := by
    let b := e.symm v.val
    have hb : vector b = v.val := e.apply_symm_apply v.val
    refine ⟨b,List.mem_filter.mpr ⟨?_,?_⟩⟩
    · exact (inMask_span b _).mp ((hk b).mp (hb.symm ▸ v.property.1))
    · apply List.all_eq_true.mpr
      intro j _
      have hw : carryGenerator j ∈ actionWords := by
        apply List.mem_filter.mpr
        exact ⟨List.mem_finRange _,(show ∀ j : Fin 4,
          blockWordMask.testBit (carryGenerator j).val = true by decide +kernel) j⟩
      let g : finBlock := ⟨action (word (carryGenerator j)),(mem_actionWords _).mp hw⟩
      apply (ha _).mp
      rw [vector_word_difference (g := g) rfl,hb]
      exact v.property.2 g
  apply card_code_list _ f
  intro v w h
  apply Subtype.ext
  exact e.symm.injective (congrArg Subtype.val h)

private noncomputable def wordFor (g : finBlock) : Fin 128 :=
  (mem_finBlock_iff_exists_masked_word.mp g.property).choose

private theorem wordFor_spec (g : finBlock) :
    wordFor g ∈ actionWords ∧ g.val = action (word (wordFor g)) := by
  obtain ⟨hw,he⟩ := (mem_finBlock_iff_exists_masked_word.mp g.property).choose_spec
  exact ⟨List.mem_filter.mpr ⟨List.mem_finRange _,hw⟩,he⟩

private theorem wordFor_injective : Function.Injective wordFor := by
  intro g h he
  apply Subtype.ext
  rw [(wordFor_spec g).2,(wordFor_spec h).2,he]

private theorem wordFor_mem_admissible (hk : ∀ v, vector v ∈ K ↔ inMask (moduleMask k) v = true)
    (ha : ∀ v, vector v ∈ A ↔ inMask (moduleMask a) v = true) (g : finBlock)
    (hg : topAxis K A g) : wordFor g ∈ axisTrivialWords k a := by
  apply List.mem_filter.mpr
  refine ⟨(wordFor_spec g).1,List.all_eq_true.mpr ?_⟩
  intro v hv
  apply (ha _).mp
  rw [vector_word_difference (wordFor_spec g).2]
  exact hg (vector v) ((hk v).mpr
    ((inMask_span v _).mpr (basis_mem_codedSpan hv)))

theorem top_axis_le (hk : ∀ v, vector v ∈ K ↔ inMask (moduleMask k) v = true)
    (ha : ∀ v, vector v ∈ A ↔ inMask (moduleMask a) v = true) :
    Nat.card {g : finBlock // topAxis K A g} ≤ (axisTrivialWords k a).length := by
  apply card_code_list _ (fun g => ⟨wordFor g.val,wordFor_mem_admissible hk ha g.val g.property⟩)
  intro g h he
  exact Subtype.ext (wordFor_injective (congrArg Subtype.val he))

theorem central_axis_le (hk : ∀ v, vector v ∈ K ↔ inMask (moduleMask k) v = true)
    (ha : ∀ v, vector v ∈ A ↔ inMask (moduleMask a) v = true) :
    Nat.card {g : finBlock // centralTopAxis K A g} ≤ (axisTrivialCentralWords k a).length := by
  let f (g : {g : finBlock // centralTopAxis K A g}) :
      {w : Fin 128 // w ∈ axisTrivialCentralWords k a} := by
    refine ⟨wordFor g.val,List.mem_filter.mpr
      ⟨wordFor_mem_admissible hk ha g.val g.property.2,?_⟩⟩
    have hc : (⟨action (word (wordFor g.val)),(mem_actionWords _).mp (wordFor_spec g.val).1⟩ :
        finBlock) = g.val := Subtype.ext (wordFor_spec g.val).2.symm
    have hw := eq_zero_or_eq_120_of_mem_center (wordFor_spec g.val).1 (hc.symm ▸ g.property.1)
    simpa only [Bool.or_eq_true_iff,beq_iff_eq] using hw
  apply card_code_list _ f
  intro g h he
  exact Subtype.ext (wordFor_injective (congrArg Subtype.val he))

theorem mask_join_of_subspace_le {P Q : Submodule (ZMod 2) (Fin 8 → ZMod 2)}
    {m n : BitVec 256} (hm : ∀ b, vector b ∈ P ↔ inMask m b = true)
    (hn : ∀ b, vector b ∈ Q ↔ inMask n b = true) (hpq : P ≤ Q) :
    m ||| n = n := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_or]
  cases h : m.getLsbD i
  · simp
  · have he := (hn (BitVec.ofFin ⟨i,hi⟩)).mp (hpq ((hm _).mpr h))
    change n.getLsbD i = true at he
    rw [he,Bool.true_or]

private theorem card_intersectionCodes {R : Submodule (ZMod 2) (Fin 8 → ZMod 2)}
    (hr : ∀ v, vector v ∈ R ↔ inMask (augmentationMask k) v = true)
    (ha : ∀ v, vector v ∈ A ↔ inMask (moduleMask a) v = true) :
    Nat.card (A ⊓ R : Submodule (ZMod 2) (Fin 8 → ZMod 2)) = (axisAugmentationCodes k a).length := by
  classical
  let f (v : {v : BitVec 8 // v ∈ axisAugmentationCodes k a}) :
      (A ⊓ R : Submodule (ZMod 2) (Fin 8 → ZMod 2)) := by
    have h := List.mem_filter.mp v.property
    exact ⟨vector v.val,(ha _).mpr ((inMask_span _ _).mpr h.1),(hr _).mpr h.2⟩
  let e := Equiv.ofBijective f (by
    constructor
    · intro x y h
      exact Subtype.ext (vector_injective (congrArg Subtype.val h))
    · intro v
      obtain ⟨b,hb⟩ := vector_surjective v.val
      have he : vector b ∈ A ⊓ R := hb.symm ▸ v.property
      exact ⟨⟨b,List.mem_filter.mpr ⟨(inMask_span _ _).mp ((ha _).mp he.1),
        (hr _).mp he.2⟩⟩,Subtype.ext hb⟩)
  rw [← Nat.card_congr e]
  rw [Nat.card_congr (Equiv.subtypeEquivRight (fun _ => List.mem_toFinset.symm))]
  have hn : (axisAugmentationCodes k a).Nodup := (axis_codedSpan_nodup a).1.filter _
  rw [Nat.card_eq_fintype_card,Fintype.card_coe,List.toFinset_card_of_nodup hn]

theorem normalF_axis_envelope (hK : Stable finBlock K) (hA : Stable finBlock A) (hAK : A ≤ K)
    (hcard : Nat.card K = 4 * Nat.card (binaryAugmentation finBlock K)) :
    let R := binaryAugmentation finBlock K
    ∃ d z : ℕ,
      2 * Nat.card R ≤ Nat.card (A ⊓ R : Submodule (ZMod 2) (Fin 8 → ZMod 2)) * 2^d ∧
      Nat.card {v : Fin 8 → ZMod 2 // fixedAxis K A v} *
        Nat.card {g : finBlock // centralTopAxis K A g} ≤ Nat.card A * 2^z ∧
      4*d + 5*z ≤ 32 ∧ z ≤ 4 ∧
      (R ≤ A ∨ ∃ zn : ℕ,
        Nat.card {v : Fin 8 → ZMod 2 // fixedAxis K A v} *
          Nat.card {g : finBlock // topAxis K A g} ≤ 2 * Nat.card A * 2^zn ∧
        4*d + 5*zn ≤ 32 ∧ zn ≤ 4) := by
  let R := binaryAugmentation finBlock K
  obtain ⟨k,hk⟩ := exists_moduleMask K hK
  obtain ⟨a,ha⟩ := exists_moduleMask A hA
  have hr (b : BitVec 8) : vector b ∈ R ↔ inMask (augmentationMask k) b = true := by
    rw [show R = binaryAugmentation finBlock K from rfl,augmentation_eq_submoduleOfCodes K k hk,
      mem_submoduleOfCodes,augmentationMask,inMask_span]
  have hks : Nat.card K = axisCodeCount k := card_of_codedSpan K (moduleBasis k)
    (axis_codedSpan_nodup k).1 (fun v => (hk v).trans (inMask_span _ _))
  have has : Nat.card A = axisCodeCount a := card_of_codedSpan A (moduleBasis a)
    (axis_codedSpan_nodup a).1 (fun v => (ha v).trans (inMask_span _ _))
  have hrs : Nat.card R = axisAugmentationCount k := card_of_codedSpan R (augmentationBasis k)
    (axis_codedSpan_nodup k).2 (fun v => (hr v).trans (inMask_span _ _))
  have his := card_intersectionCodes hr ha
  have hhead : axisCodeCount k = 4 * axisAugmentationCount k := by
    rw [← hks,← hrs]
    exact hcard
  obtain ⟨d,z,hd,hz,hcost,hzle,hother⟩ :=
    exists_axis_exponents k a hhead (mask_join_of_subspace_le ha hk hAK)
  refine ⟨d.val,z.val,?_,?_,hcost,hzle,?_⟩
  · rwa [hrs,his]
  · rw [has]
    exact (Nat.mul_le_mul (fixed_axis_le hk ha) (central_axis_le hk ha)).trans hz
  · rcases hother with hRA | ⟨zn,hn,hcost⟩
    · left
      intro v hv
      obtain ⟨w,rfl⟩ := vector_surjective v
      exact (ha w).mpr (mask_transfer hRA ((hr w).mp hv))
    · right
      refine ⟨zn.val,?_,hcost,Nat.le_of_lt_succ zn.isLt⟩
      rw [has]
      exact (Nat.mul_le_mul (fixed_axis_le hk ha) (top_axis_le hk ha)).trans hn

end Erdos1162.ExtraspecialBinaryModule
end M201

section M238
open Equiv MulAction

namespace Erdos1162

theorem exists_normal_subgroup_log_bound_of_card_bounds {Q : Type*} [Group Q] [Finite Q]
    {d z : ℕ} (hd : Nat.card (commutator Q) ≤ 2 ^ d)
    (hz : Nat.card (Subgroup.center Q) ≤ 2 ^ z) (hsum : d + z ≤ 8) (hz4 : z ≤ 4) :
    ∃ V : Subgroup Q, V.Normal ∧
      commutatorLog V + centralizerLog V ≤ 8 ∧ centralizerLog V ≤ 4 := by
  have hg : commutatorLog (⊤ : Subgroup Q) ≤ (d : ℝ) := by
    rw [commutatorLog_le_iff, ← commutator_def]
    exact hd
  have hc : centralizerLog (⊤ : Subgroup Q) ≤ (z : ℝ) := by
    rw [centralizerLog_le_iff, Subgroup.coe_top, Subgroup.centralizer_univ]
    exact hz
  exact ⟨⊤, inferInstance, (add_le_add hg hc).trans (by exact_mod_cast hsum),
    hc.trans (by exact_mod_cast hz4)⟩

namespace CyclicBlockCoordinates

open ElementaryEightModule BinaryNormalF

variable {X : Type} [Finite X] {U : Subgroup (Perm X)}
  (F : CyclicBlockCoordinates U 2 (Fin 8))

theorem regular_rank_five_normalF_packet [IsPretransitive U X]
    [IsPretransitive F.blockPerm.range (Fin 8)]
    (hU : IsPGroup 2 U) (hsq : ∀ g : U, (F.blockPerm g)^2 = 1) (hrank : Group.rank U = 5)
    (hexp : ∀ a : Group.Abelianization U, a^2 = 1) (N : Subgroup U) [N.Normal]
    (hnonab : ¬ ∀ x y : U ⧸ N, x*y = y*x) (hquot : Group.rank (U ⧸ N) = Group.rank U) :
    ∃ V : Subgroup (U ⧸ N), V.Normal ∧ commutatorLog V + centralizerLog V ≤ 8 ∧ centralizerLog V ≤ 4 := by
  let f := F.blockPerm.rangeRestrict
  have hf := F.blockPerm.rangeRestrict_surjective
  have ht (t : F.blockPerm.range) : t^2 = 1 := by
    obtain ⟨u,rfl⟩ := hf t
    exact Subtype.ext (hsq u)
  obtain ⟨e,c,hc,he⟩ := elementaryEight_xor_chart (0 : Fin 8) (by simp) ht
  let E := elementaryEightLabelMap e
  let B := (F.normalSpace F.blockKernel le_rfl).map E.toLinearMap
  have hB : Stable B := elementaryEightLabelMap_stable e c hc he
    (F.normalSpace_stable F.blockKernel le_rfl)
  have hcardChart (L : Subgroup U) (hL : L ≤ F.blockKernel) :
      Nat.card ((F.normalSpace L hL).map E.toLinearMap) = Nat.card L := by
    exact (Nat.card_congr (E.submoduleMap (F.normalSpace L hL)).toEquiv).symm.trans
      (F.card_normalSpace_eq L hL)
  have hUCard := Subgroup.card_ker_mul_card_range F.blockPerm
  rw [F.card_top_eq_eight_of_elementary hsq,← hcardChart F.blockKernel le_rfl] at hUCard
  change Nat.card B * 8 = Nat.card U at hUCard
  have hcases := regular_kernel_card_cases hB
  by_cases hBsmall : Nat.card B ≤ 16
  · have hdegree : Nat.card X = 16 := by
      rw [← Nat.card_congr F.coordinateEquiv,Nat.card_prod,Nat.card_fin,Nat.card_zmod]
    have hn : ¬ IsMulCommutative (U ⧸ N) := fun h => hnonab h.is_comm.comm
    obtain ⟨V,hV,hd,hz⟩ := exists_commutatorLog_add_mul_centralizerLog_le hdegree hU
      (by omega) hrank.ge N hn (e := 1) (by norm_num)
    exact ⟨V,hV,by simpa only [one_mul] using hd,hz⟩
  have hBmid : Nat.card B = 32 ∨ Nat.card B = 64 ∨ Nat.card B = 128 := by
    rcases hcases.resolve_left hBsmall with h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
    · have hr := F.rank_le_four_of_full_regular_eight_kernel e hU hsq h
      omega
  let : IsMulCommutative F.blockPerm.range := IsMulCommutative.of_comm (fun t s =>
    (Commute.of_orderOf_dvd_two (fun g => orderOf_dvd_iff_pow_eq_one.mpr (ht g)) t s).eq)
  have hfker : f.ker = F.blockKernel := F.blockPerm.ker_rangeRestrict
  have hCommKer : commutator U ≤ F.blockKernel := by
    rw [← hfker]
    exact Group.Abelianization.commutator_le_ker f
  have hND : N ≤ commutator U := by
    simpa only [QuotientGroup.ker_mk'] using
      ker_le_commutator_of_rank_eq hU
        (QuotientGroup.mk' N) (QuotientGroup.mk'_surjective N) hexp hquot
  have hNker := hND.trans hCommKer
  let L := (F.normalSpace N hNker).map E.toLinearMap
  have hL : Stable L := elementaryEightLabelMap_stable e c hc he
    (F.normalSpace_stable N hNker)
  have hLCard : Nat.card L = Nat.card N := hcardChart N hNker
  let Q := U ⧸ N
  have hCardQ : Nat.card Q ≤ Nat.card U :=
    Nat.card_le_card_of_surjective (QuotientGroup.mk' N) (QuotientGroup.mk'_surjective N)
  have hAbQ : 32 ≤ Nat.card (Group.Abelianization Q) := by
    let : Finite (Group.Abelianization Q) := Finite.of_surjective Group.Abelianization.of
      (QuotientGroup.mk'_surjective (commutator Q))
    have hCard := card_abelianization_sq_ker (hU.to_quotient N)
    rw [hquot,hrank] at hCard
    exact hCard.symm.trans_le (Subgroup.card_le_card_group _)
  have hD_bound (m : ℕ) (hm : Nat.card Q ≤ 32*m) : Nat.card (commutator Q) ≤ m := by
    have hprod := (commutator Q).card_eq_card_quotient_mul_card_subgroup
    change Nat.card Q = Nat.card (Group.Abelianization Q) * Nat.card (commutator Q) at hprod
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 32 by decide)
    exact ((Nat.mul_le_mul_right (Nat.card (commutator Q)) hAbQ).trans_eq hprod.symm).trans hm
  by_cases hLarge : Nat.card B ≤ 8 * Nat.card L
  · have hq : Nat.card Q ≤ 64 := by
      have hprod := N.card_eq_card_quotient_mul_card_subgroup
      change Nat.card U = Nat.card Q * Nat.card N at hprod
      rw [hLCard] at hLarge
      apply Nat.le_of_mul_le_mul_right _ (Nat.card_pos (α := N))
      rw [← hprod,← hUCard]
      exact (Nat.mul_le_mul_right 8 hLarge).trans_eq (by omega)
    have hn : ¬ IsMulCommutative Q := fun h => hnonab h.is_comm.comm
    have hz : Nat.card (Subgroup.center Q) ≤ 16 := by
      have hidx := four_le_index_center_of_not_isMulCommutative hn
      have hz4 := Nat.mul_le_mul_right (Nat.card (Subgroup.center Q)) hidx
      rw [(Subgroup.center Q).index_mul_card] at hz4
      omega
    exact exists_normal_subgroup_log_bound_of_card_bounds (d := 1) (z := 4)
      (hD_bound 2 hq) hz (by decide) (by decide)
  · have hCenter := F.elementaryEight_quotient_center_card_mul_le e c hc he N hNker
    change Nat.card (Subgroup.center Q) * Nat.card L ≤
      Nat.card (centerActors B L) * Nat.card (centerFixed B L) at hCenter
    have hCap := regular_rank_five_center_capacity hB hL hBmid (lt_of_not_ge hLarge)
    let : Finite Word := Finite.of_injective BitVec.toFin (fun _ _ h =>
      BitVec.eq_of_toNat_eq (congrArg Fin.val h))
    let : Finite V := Finite.of_injective encode (Function.LeftInverse.injective decode_encode)
    have hz := Nat.le_of_mul_le_mul_right (hCenter.trans hCap) (Nat.card_pos (α := L))
    by_cases hJ : Nat.card B = 128
    · rw [ite_eq_left hJ] at hz
      have hq : Nat.card Q ≤ 1024 := hCardQ.trans (by omega)
      exact exists_normal_subgroup_log_bound_of_card_bounds (d := 5) (z := 3)
        (hD_bound 32 hq) hz (by decide) (by decide)
    · rw [ite_eq_right hJ] at hz
      have hq : Nat.card Q ≤ 512 := hCardQ.trans (by rcases hBmid with h | h | h <;> omega)
      exact exists_normal_subgroup_log_bound_of_card_bounds (d := 4) (z := 4)
        (hD_bound 16 hq) hz (by decide) (by decide)

theorem regular_excess_one_normalF_packet [IsPretransitive U X]
    [IsPretransitive F.blockPerm.range (Fin 8)] (hU : IsPGroup 2 U)
    (hsq : ∀ g : U, (F.blockPerm g)^2 = 1) (hexcess : HasExcess U 16 1)
    (honly : ∀ N : Subgroup U, N.Normal → (16 : ℝ)/4 < normalGenerationNumber N → N = ⊤)
    (N : Subgroup U) [N.Normal] (hnonab : ¬ ∀ x y : U ⧸ N, x*y = y*x)
    (hquot : Group.rank (U ⧸ N) = Group.rank U) :
    ∃ V : Subgroup (U ⧸ N), V.Normal ∧ commutatorLog V + centralizerLog V ≤ 8 ∧ centralizerLog V ≤ 4 := by
  let : Group.IsNilpotent U := hU.isNilpotent
  obtain ⟨W,hW,hprice⟩ := hexcess.1
  have hbig : (16 : ℝ)/4 < normalGenerationNumber W := by rw [hprice]; norm_num
  rw [honly W hW hbig,normalGenerationNumber_top_eq_rank] at hprice
  norm_num at hprice
  have hrank : Group.rank U = 5 := by exact_mod_cast hprice
  exact F.regular_rank_five_normalF_packet hU hsq hrank
    (abelianization_sq_eq_one_of_excess_one hU hexcess honly) N hnonab hquot

end CyclicBlockCoordinates

end Erdos1162
end M238

section M242
open Equiv
open scoped commutatorElement

namespace Erdos1162.CyclicBlockCoordinates

open BinaryPermutationGeneration ExtraspecialBinaryModule

variable {X : Type} {U : Subgroup (Perm X)} (F : CyclicBlockCoordinates U 2 (Fin 8))

private abbrev p242_Flip := Fin 8 → ZMod 2

private def p242_topLabel (htop : F.blockPerm.range = ExtraspecialBlock.finBlock) (u : U) :
    ExtraspecialBlock.finBlock :=
  ⟨F.blockPerm u, htop ▸ ⟨u,rfl⟩⟩

private theorem p242_shift_label_inv (htop : F.blockPerm.range = ExtraspecialBlock.finBlock)
    (u : U) (v : p242_Flip) :
    shift (F.p242_topLabel htop u)⁻¹ v = shift (F.blockPerm.rangeRestrict u⁻¹) v := by
  funext i
  change v (F.blockPerm u i) = v ((F.blockPerm u⁻¹)⁻¹ i)
  rw [map_inv,inv_inv]

private theorem p242_shift_lift_inv (z : ExtraspecialBlock.finBlock) (l : U)
    (hl : F.blockPerm l = z.val) (v : p242_Flip) :
    shift z⁻¹ v = shift (F.blockPerm.rangeRestrict l⁻¹) v := by
  funext i
  change v (z.val i) = v ((F.blockPerm l⁻¹)⁻¹ i)
  rw [map_inv,inv_inv,hl]

private theorem exists_bits (hfull : F.normalSpace F.blockKernel le_rfl = ⊤) (v : p242_Flip) :
    ∃ k : F.blockKernel, F.displacement k = v := by
  have hv : v ∈ F.normalSpace F.blockKernel le_rfl := hfull.symm ▸ Submodule.mem_top
  exact hv

private theorem exists_zeroOffset_lift (htop : F.blockPerm.range = ExtraspecialBlock.finBlock)
    (hfull : F.normalSpace F.blockKernel le_rfl = ⊤) (z : ExtraspecialBlock.finBlock) :
    ∃ l : U, F.blockPerm l = z.val ∧ F.displacement l = 0 := by
  have hz : z.val ∈ F.blockPerm.range := htop.symm ▸ z.property
  obtain ⟨u,hu⟩ := hz
  obtain ⟨k,hk⟩ := F.exists_bits hfull (F.displacement u)
  have hker : F.blockPerm k.val = 1 := k.property
  refine ⟨u*k.val,by rw [map_mul,hker,mul_one,hu],?_⟩
  funext i
  rw [F.displacement_mul,hker]
  change F.displacement k i + F.displacement u i = 0
  rw [hk]
  exact CharTwo.add_self_eq_zero _

private def p242_flipGroup (C : Submodule (ZMod 2) p242_Flip) : Subgroup U :=
  (C.toAddSubgroup.toSubgroup.comap F.displacementVector).map F.blockKernel.subtype

private theorem p242_flipGroup_le_ker (C : Submodule (ZMod 2) p242_Flip) : F.p242_flipGroup C ≤ F.blockKernel := by
  rintro _ ⟨k,_,rfl⟩
  exact k.property

private theorem p242_mem_flipGroup (C : Submodule (ZMod 2) p242_Flip) (k : F.blockKernel) :
    k.val ∈ F.p242_flipGroup C ↔ F.displacement k ∈ C := by
  constructor
  · rintro ⟨l,hl,he⟩
    change F.displacement l ∈ C at hl
    exact Subtype.ext he ▸ hl
  · exact fun hk => ⟨k,hk,rfl⟩

private theorem p242_flipGroup_normal (C : Submodule (ZMod 2) p242_Flip)
    (htop : F.blockPerm.range = ExtraspecialBlock.finBlock) (hC : Stable ExtraspecialBlock.finBlock C) :
    (F.p242_flipGroup C).Normal := by
  refine ⟨?_⟩
  rintro _ ⟨k,hk,rfl⟩ u
  refine ⟨MulAut.conjNormal u k,?_,rfl⟩
  change F.displacement (MulAut.conjNormal u k) ∈ C
  have he : F.displacement (MulAut.conjNormal u k) = shift (F.p242_topLabel htop u) (F.displacement k) := by
    funext i
    change F.displacement (MulAut.conjNormal u k) i = F.displacement k ((F.blockPerm u)⁻¹ i)
    rw [MulAut.conjNormal_apply]
    exact F.displacement_conj u k.property i
  rw [he]
  exact hC _ _ hk

private theorem p242_normalSpace_flipGroup (C : Submodule (ZMod 2) p242_Flip)
    (hfull : F.normalSpace F.blockKernel le_rfl = ⊤) :
    F.normalSpace (F.p242_flipGroup C) (F.p242_flipGroup_le_ker C) = C := by
  apply le_antisymm
  · rintro _ ⟨v,rfl⟩
    exact (F.p242_mem_flipGroup C ⟨v.val,F.p242_flipGroup_le_ker C v.property⟩).mp v.property
  · intro v hv
    obtain ⟨k,rfl⟩ := F.exists_bits hfull v
    exact ⟨⟨k.val,(F.p242_mem_flipGroup C k).mpr hv⟩,rfl⟩

private theorem p242_comm_left_in_flipGroup (C : Submodule (ZMod 2) p242_Flip) (u : U)
    (k : F.blockKernel) (h : shift (F.blockPerm.rangeRestrict u) (F.displacement k) + F.displacement k ∈ C) :
    ⁅u,k.val⁆ ∈ F.p242_flipGroup C := by
  let d : F.blockKernel := MulAut.conjNormal u k * k⁻¹
  apply (F.p242_mem_flipGroup C d).mpr
  rw [show d = MulAut.conjNormal u k * k⁻¹ from rfl,F.bits_commutator_eq_top_difference]
  exact h

private theorem p242_comm_zeroOffset_in_flipGroup (htop : F.blockPerm.range = ExtraspecialBlock.finBlock)
    (z : ExtraspecialBlock.finBlock) (hz : z ∈ Subgroup.center ExtraspecialBlock.finBlock)
    (l : U) (hl : F.blockPerm l = z.val) (hl0 : F.displacement l = 0)
    (C : Submodule (ZMod 2) p242_Flip) (hC : Stable ExtraspecialBlock.finBlock C)
    (hzdisp : ∀ v : p242_Flip, shift z⁻¹ v + v ∈ C) (u : U) :
    ⁅u,l⁆ ∈ F.p242_flipGroup C := by
  have hk : ⁅u,l⁆ ∈ F.blockKernel := by
    rw [MonoidHom.mem_ker,map_commutatorElement,commutatorElement_eq_one_iff_mul_comm,hl]
    exact congrArg Subtype.val (Subgroup.mem_center_iff.mp hz (F.p242_topLabel htop u))
  let k : F.blockKernel := ⟨⁅u,l⁆,hk⟩
  apply (F.p242_mem_flipGroup C k).mpr
  let p := F.p242_topLabel htop (l*u)
  have he : F.displacement k = shift p (shift z⁻¹ (F.displacement u) + F.displacement u) := by
    funext j
    let i := (F.blockPerm (l*u))⁻¹ j
    have hi : F.blockPerm (l*u) i = j := Equiv.apply_symm_apply (F.blockPerm (l*u)) j
    have hg : ⁅u,l⁆ * (l*u) = u*l := by rw [commutatorElement_def]; group
    have ho := F.displacement_mul (⁅u,l⁆) (l*u) i
    rw [hg,hi,F.displacement_mul u l,F.displacement_mul l u,hl0,hl] at ho
    have hcancel : F.displacement ⁅u,l⁆ j = F.displacement u (z.val i) + F.displacement u i := by
      simp only [Pi.zero_apply,zero_add,add_zero] at ho
      calc
        F.displacement ⁅u,l⁆ j = (F.displacement u i + F.displacement ⁅u,l⁆ j) + F.displacement u i := by
          rw [add_comm (F.displacement u i) _,add_assoc,CharTwo.add_self_eq_zero,add_zero]
        _ = _ := by rw [← ho]
    exact hcancel
  rw [he]
  exact hC p _ (hzdisp _)

private theorem p242_card_comap_quotient (N : Subgroup U) [N.Normal] (S : Subgroup (U ⧸ N)) :
    Nat.card (S.comap (QuotientGroup.mk' N)) = Nat.card S * Nat.card N := by
  let q := QuotientGroup.mk' N
  let P := S.comap q
  have h := q.ker.relIndex_mul_card (K := P)
  rw [Subgroup.relIndex_ker,QuotientGroup.ker_mk'] at h
  have hN : N ≤ P := by
    intro n hn
    change (n : U ⧸ N) ∈ S
    rw [(QuotientGroup.eq_one_iff n).mpr hn]
    exact S.one_mem
  rw [inf_eq_left.mpr hN] at h
  change Nat.card ((S.comap q).map q) * Nat.card N = _ at h
  rw [Subgroup.map_comap_eq_self_of_surjective (QuotientGroup.mk'_surjective N)] at h
  exact h.symm

private theorem p242_bits_mem_denominator_axis (N : Subgroup U) (u : U) (k : F.blockKernel)
    (h : ⁅u,k.val⁆ ∈ N) :
    shift (F.blockPerm.rangeRestrict u) (F.displacement k) + F.displacement k ∈
      F.normalSpace (N ⊓ F.blockKernel) inf_le_right := by
  let d : F.blockKernel := MulAut.conjNormal u k * k⁻¹
  have hd : d.val ∈ N ⊓ F.blockKernel := ⟨h,d.property⟩
  rw [← F.bits_commutator_eq_top_difference]
  exact ⟨⟨d.val,hd⟩,rfl⟩

theorem extraspecial_full_properF_packet [Finite X]
    (htop : F.blockPerm.range = ExtraspecialBlock.finBlock)
    (hfull : F.normalSpace F.blockKernel le_rfl = ⊤)
    (N : Subgroup U) [N.Normal]
    (z : ExtraspecialBlock.finBlock) (hz : z ∈ Subgroup.center ExtraspecialBlock.finBlock)
    (B C : Submodule (ZMod 2) (Fin 8 → ZMod 2))
    (hC : Stable ExtraspecialBlock.finBlock C)
    (hAC : F.normalSpace (N ⊓ F.blockKernel) inf_le_right ≤ C)
    (hzdisp : ∀ v : Fin 8 → ZMod 2, shift z⁻¹ v + v ∈ C)
    (hBdisp : ∀ g : ExtraspecialBlock.finBlock, ∀ v ∈ B, shift g⁻¹ v + v ∈ C)
    (hCcard : Nat.card C ≤ Nat.card (F.normalSpace (N ⊓ F.blockKernel) inf_le_right) * 16)
    (hcenter : Nat.card {v : Fin 8 → ZMod 2 // shift z⁻¹ v + v ∈ F.normalSpace (N ⊓ F.blockKernel) inf_le_right} *
      Nat.card {g : ExtraspecialBlock.finBlock // topAxis B (F.normalSpace (N ⊓ F.blockKernel) inf_le_right) g} ≤
        Nat.card (F.normalSpace (N ⊓ F.blockKernel) inf_le_right) * 16) :
    ∃ W : Subgroup (U ⧸ N),
      W.Normal ∧ commutatorLog W + centralizerLog W ≤ 8 ∧ centralizerLog W ≤ 4 := by
  let A := F.normalSpace (N ⊓ F.blockKernel) inf_le_right
  let D := F.p242_flipGroup C
  let : D.Normal := F.p242_flipGroup_normal C htop hC
  let qD := QuotientGroup.mk' D
  let V := (Subgroup.center (U ⧸ D)).comap qD
  let q := QuotientGroup.mk' N
  let W := V.map q
  let : W.Normal := Subgroup.Normal.map inferInstance q (QuotientGroup.mk'_surjective N)
  have hmemV (x : U) (hx : ∀ u : U, ⁅u,x⁆ ∈ D) : x ∈ V := by
    apply Subgroup.mem_center_iff.mpr
    intro y
    obtain ⟨u,rfl⟩ := QuotientGroup.mk'_surjective D y
    rw [← commutatorElement_eq_one_iff_mul_comm,← map_commutatorElement]
    exact (QuotientGroup.eq_one_iff _).mpr (hx u)
  obtain ⟨l,hl,hl0⟩ := F.exists_zeroOffset_lift htop hfull z
  have hlV : l ∈ V :=
    hmemV l (F.p242_comm_zeroOffset_in_flipGroup htop z hz l hl hl0 C hC hzdisp)
  have hbodyV (k : F.blockKernel) (hk : F.displacement k ∈ B) : k.val ∈ V := by
    apply hmemV
    intro u
    apply F.p242_comm_left_in_flipGroup
    have hd := hBdisp (F.p242_topLabel htop u⁻¹) (F.displacement k) hk
    rw [F.p242_shift_label_inv,inv_inv] at hd
    exact hd
  have hcomm : Nat.card (⁅W, (⊤ : Subgroup (U ⧸ N))⁆ : Subgroup (U ⧸ N)) ≤ 16 := by
    have hVD : ⁅V,(⊤ : Subgroup U)⁆ ≤ D := by
      apply Subgroup.commutator_le.mpr
      intro a ha b _
      change qD a ∈ Subgroup.center (U ⧸ D) at ha
      apply (QuotientGroup.eq_one_iff _).mp
      change qD ⁅a,b⁆ = 1
      rw [map_commutatorElement,commutatorElement_eq_one_iff_mul_comm]
      exact (Subgroup.mem_center_iff.mp ha (qD b)).symm
    have hWD := Subgroup.map_mono (f := q) hVD
    rw [Subgroup.map_commutator,Subgroup.map_top_of_surjective q (QuotientGroup.mk'_surjective N)] at hWD
    apply (Subgroup.card_le_of_le hWD).trans
    have hAD : N ⊓ F.blockKernel ≤ N ⊓ D :=
      le_inf inf_le_left (F.le_of_normalSpace_le _ (F.p242_flipGroup_le_ker C) (by
        rw [F.p242_normalSpace_flipGroup C hfull]
        exact hAC))
    have hAc : Nat.card A ≤ Nat.card (N ⊓ D : Subgroup U) := by
      change Nat.card (F.normalSpace (N ⊓ F.blockKernel) inf_le_right) ≤ _
      rw [F.card_normalSpace_eq]
      exact Subgroup.card_le_of_le hAD
    have hDc : Nat.card D = Nat.card C := by
      rw [← F.p242_normalSpace_flipGroup C hfull,F.card_normalSpace_eq]
    have hprod := q.ker.relIndex_mul_card (K := D)
    rw [Subgroup.relIndex_ker,QuotientGroup.ker_mk',hDc] at hprod
    have hbound := hprod.trans_le (hCcard.trans (Nat.mul_le_mul_right 16 hAc))
    exact Nat.le_of_mul_le_mul_right (hbound.trans_eq (Nat.mul_comm _ _)) Nat.card_pos
  let S := Subgroup.centralizer (W : Set (U ⧸ N))
  let P := S.comap q
  have hcommN (p x : U) (hp : p ∈ P) (hx : x ∈ V) : ⁅p,x⁆ ∈ N := by
    have hqx : q x ∈ W := ⟨x,hx,rfl⟩
    apply (QuotientGroup.eq_one_iff _).mp
    change q ⁅p,x⁆ = 1
    rw [map_commutatorElement,commutatorElement_eq_one_iff_mul_comm]
    exact (Subgroup.mem_centralizer_iff.mp hp _ hqx).symm
  have hkernel : Nat.card (F.blockKernel ⊓ P : Subgroup U) ≤
      Nat.card {v : p242_Flip // shift z⁻¹ v + v ∈ A} := by
    let f (x : (F.blockKernel ⊓ P : Subgroup U)) : {v : p242_Flip // shift z⁻¹ v + v ∈ A} := by
      let k : F.blockKernel := ⟨x.val,x.property.1⟩
      refine ⟨F.displacement k,?_⟩
      rw [F.p242_shift_lift_inv z l hl]
      have h : ⁅x.val,l⁻¹⁆ ∈ N := hcommN x.val l⁻¹ x.property.2 (V.inv_mem hlV)
      have h' : ⁅l⁻¹,x.val⁆ ∈ N := by
        rw [← commutatorElement_inv]
        exact N.inv_mem h
      exact F.p242_bits_mem_denominator_axis N l⁻¹ k h'
    refine Nat.card_le_card_of_injective f ?_
    intro a b he
    apply Subtype.ext
    have hb : F.displacement (⟨a.val,a.property.1⟩ : F.blockKernel) =
        F.displacement (⟨b.val,b.property.1⟩ : F.blockKernel) :=
      congrArg Subtype.val he
    exact congrArg (fun k : F.blockKernel => k.val) (F.displacementVector_injective (congrArg Multiplicative.ofAdd hb))
  have htopCount : Nat.card (P.map F.blockPerm) ≤
      Nat.card {g : ExtraspecialBlock.finBlock // topAxis B A g} := by
    let topImage (x : P.map F.blockPerm) : ExtraspecialBlock.finBlock :=
      ⟨x.val,htop ▸ Subgroup.map_le_range F.blockPerm P x.property⟩
    let f (x : P.map F.blockPerm) : {g : ExtraspecialBlock.finBlock // topAxis B A g} := by
      refine ⟨topImage x,?_⟩
      intro v hv
      obtain ⟨k,rfl⟩ := F.exists_bits hfull v
      obtain ⟨u,hu,he⟩ := x.property
      have hlabel : F.p242_topLabel htop u = topImage x := Subtype.ext he
      rw [← hlabel,F.p242_shift_label_inv htop u]
      exact F.p242_bits_mem_denominator_axis N u⁻¹ k
        (hcommN u⁻¹ k.val (P.inv_mem hu) (hbodyV k hv))
    exact Nat.card_le_card_of_injective f
      (fun _ _ he => Subtype.ext (congrArg (fun x => x.val.val) he))
  have hcS : Nat.card S ≤ 16 := by
    have hprod := F.blockKernel.relIndex_mul_card (K := P)
    rw [Subgroup.relIndex_ker] at hprod
    change _ = Nat.card (S.comap (QuotientGroup.mk' N)) at hprod
    rw [p242_card_comap_quotient N S] at hprod
    have hm := (Nat.mul_le_mul hkernel htopCount).trans hcenter
    rw [Nat.mul_comm (Nat.card (F.blockKernel ⊓ P : Subgroup U)),hprod] at hm
    have hAc : Nat.card A ≤ Nat.card N := by
      change Nat.card (F.normalSpace (N ⊓ F.blockKernel) inf_le_right) ≤ _
      rw [F.card_normalSpace_eq]
      exact Subgroup.card_le_of_le inf_le_left
    exact Nat.le_of_mul_le_mul_right
      ((hm.trans (Nat.mul_le_mul_right 16 hAc)).trans_eq (Nat.mul_comm _ _)) Nat.card_pos
  have hL : commutatorLog W ≤ 4 := (commutatorLog_le_iff W 4).mpr hcomm
  have hzL : centralizerLog W ≤ 4 := (centralizerLog_le_iff W 4).mpr hcS
  exact ⟨W,inferInstance,by linarith,hzL⟩

end Erdos1162.CyclicBlockCoordinates
end M242

section M249
open Equiv

namespace Erdos1162.CyclicBlockCoordinates

open ExtraspecialBinaryModule TreeSylowEight

variable {X : Type} {U : Subgroup (Perm X)} (F : CyclicBlockCoordinates U 2 (Fin 8))

variable (u : Fin 4 → U)
  (hu : ∀ j, F.blockPerm (u j) = action (word (carryGenerator j)))

include hu in
theorem top_square_mem_ker (j : Fin 4) : (u j)^2 ∈ F.blockKernel := by
  rw [MonoidHom.mem_ker,map_pow,hu]
  exact carryGenerator_square j

include hu in
private theorem top_inv_lift (j : Fin 4) : F.blockPerm (u j)⁻¹ = F.blockPerm (u j) := by
  rw [map_inv]
  have h : F.blockPerm (u j) * F.blockPerm (u j) = 1 := by
    rw [← pow_two,hu]
    exact carryGenerator_square j
  exact (eq_inv_of_mul_eq_one_right h).symm

include hu in
private theorem top_signed_carry_letter (a : Fin 4 × Bool) :
    F.blockPerm (if a.2 then u a.1 else (u a.1)⁻¹) = action (word (carryGenerator a.1)) := by
  obtain ⟨j,s⟩ := a
  cases s
  · change F.blockPerm (u j)⁻¹ = _
    rw [F.top_inv_lift u hu j,hu]
  · exact hu j

include hu in
private theorem offset_signed_carry_letter (a : Fin 4 × Bool) (i : Fin 8) :
    F.displacement (if a.2 then u a.1 else (u a.1)⁻¹) i =
      F.displacement (u a.1) (carryLetterPoint a i) := by
  obtain ⟨j,s⟩ := a
  cases s
  · change F.displacement (u j)⁻¹ i = F.displacement (u j) (bitAction (carryGenerator j) i)
    rw [F.displacement_inv,← map_inv F.blockPerm,F.top_inv_lift u hu j,hu,
      action_word_eq_bitAction,ZMod.neg_eq_self_mod_two]
  · rfl

include hu in
theorem top_evalCarryLetters (l : List (Fin 4 × Bool)) (i : Fin 8) :
    F.blockPerm (evalCarryLetters u l) i = carryPoint l i := by
  induction l with
  | nil =>
    change F.blockPerm 1 i = i
    rw [map_one]
    rfl
  | cons a t ih =>
    obtain ⟨j,s⟩ := a
    rw [evalCarryLetters,map_mul,Perm.mul_apply,F.top_signed_carry_letter u hu (j,s),
      ih,action_word_eq_bitAction]
    rfl

include hu in
theorem offset_evalCarryLetters (l : List (Fin 4 × Bool)) (i : Fin 8) :
    F.displacement (evalCarryLetters u l) i = carryOffsets l (fun j => F.displacement (u j)) i := by
  induction l with
  | nil => exact congrFun F.displacement_one i
  | cons a t ih =>
    rw [evalCarryLetters,F.displacement_mul,ih,F.offset_signed_carry_letter u hu a,
      F.top_evalCarryLetters u hu]
    rfl

include hu in
theorem carryRelator_mem_ker (r : Fin 11) : evalCarryLetters u (carryRelator r) ∈ F.blockKernel := by
  rw [MonoidHom.mem_ker]
  ext i
  rw [F.top_evalCarryLetters u hu,carryPoint_relator]
  rfl

include hu in
theorem bits_carryRelator (r : Fin 11) :
    F.displacement (⟨evalCarryLetters u (carryRelator r),F.carryRelator_mem_ker u hu r⟩ :
      F.blockKernel) =
      carryOffsets (carryRelator r) (fun j => F.displacement (u j)) :=
  funext (F.offset_evalCarryLetters u hu (carryRelator r))

include hu in
theorem bits_carrySquare (j : Fin 4) :
    F.displacement (⟨(u j)^2,F.top_square_mem_ker u hu j⟩ : F.blockKernel) =
      carryOffsets (squareLetters j) (fun i => F.displacement (u i)) := by
  funext i
  have h := F.offset_evalCarryLetters u hu (squareLetters j) i
  rwa [show evalCarryLetters u (squareLetters j) = (u j)^2 by
    rw [pow_two]; simp [squareLetters,evalCarryLetters]] at h

end Erdos1162.CyclicBlockCoordinates
end M249

section M255
open Equiv MulAction
open scoped commutatorElement

namespace Erdos1162.CyclicBlockCoordinates

variable {X : Type} [Finite X] {U : Subgroup (Perm X)} (F : CyclicBlockCoordinates U 2 (Fin 8))
  [IsPretransitive F.blockPerm.range (Fin 8)]

theorem extraspecial_relativeDenominator_ker_eq_inf_commutator
    (hU : IsPGroup 2 U) (htop : F.blockPerm.range = ExtraspecialBlock.finBlock)
    (hrank : Group.rank U ≤ 5) (N : Subgroup U) [N.Normal] (hN : N ≠ ⊤)
    (hfive : 5 ≤ normalGenerationNumber N) :
    relativeBurnsideDenominator F.blockKernel = F.blockKernel ⊓ commutator U := by
  let e : F.blockPerm.range ≃* ExtraspecialBlock.finBlock := MulEquiv.subgroupCongr htop
  have hK := F.proper_rank_five_extraspecial_top_contains_kernel hU htop hrank N hN hfive
  have hidx := F.proper_rank_five_index_two_of_extraspecial_top_of_kernel_le hU e hrank N hN hfive hK
  obtain ⟨_,hker,himage,_⟩ := F.proper_rank_five_extraspecial_top_profile hU e hrank N hN hfive
  let f := F.blockPerm.rangeRestrict
  have hfk : f.ker = F.blockKernel := MonoidHom.ker_rangeRestrict _
  have hk : normalGenerationNumber (N ⊓ f.ker) ≤ 2 := by rw [hfk,hker]
  have hi : normalGenerationNumber (N.map f) ≤ 3 := himage.le
  have hs := (relativeBurnside_saturation_of_intersection_image f F.blockPerm.rangeRestrict_surjective
    hU N 2 3 (by omega) hk hi).2.2.1
  rw [hfk,inf_eq_right.mpr hK] at hs
  apply le_antisymm
  · apply le_inf (relativeBurnsideDenominator_le F.blockKernel)
    apply Subgroup.normalClosure_le_normal
    rintro _ (⟨⟨u,k⟩,rfl⟩ | ⟨k,rfl⟩)
    · exact Subgroup.commutator_mem_commutator (Subgroup.mem_top u) (Subgroup.mem_top k.val)
    · have h : k.val^2 = 1 := congrArg Subtype.val (F.bits_square_eq_one k)
      change k.val^2 ∈ commutator U
      rw [h]
      exact (commutator U).one_mem
  · rw [hs,inf_comm F.blockKernel]
    exact inf_le_inf_right _ (commutator_le_relativeBurnside_of_index_two N hidx)

theorem extraspecial_card_abelianization_eq_sixty_four
    (hU : IsPGroup 2 U) (htop : F.blockPerm.range = ExtraspecialBlock.finBlock)
    (hrank : Group.rank U ≤ 5) (N : Subgroup U) [N.Normal] (hN : N ≠ ⊤)
    (hfive : 5 ≤ normalGenerationNumber N) : Nat.card (Group.Abelianization U) = 64 := by
  let e : F.blockPerm.range ≃* ExtraspecialBlock.finBlock := MulEquiv.subgroupCongr htop
  have hK := F.proper_rank_five_extraspecial_top_contains_kernel hU htop hrank N hN hfive
  exact (F.proper_rank_five_extraspecial_saturates_abelianization_of_kernel_le
    hU e hrank N hN hfive hK).1

end Erdos1162.CyclicBlockCoordinates
end M255

section M260
open Equiv MulAction

namespace Erdos1162.BinaryNormalF

theorem excessProfile_of_proper_saving {n q : ℕ} (hn : n = 16 ∨ n = 32) (hq : n = 4*q)
    (hceiling : ∀ (G : Subgroup (Perm (Fin n))), IsPGroup 2 G →
      IsPretransitive G (Fin n) → ∀ (N : Subgroup G) [N.Normal], normalGenerationNumber N ≤ q+2)
    (hsave : ∀ (G : Subgroup (Perm (Fin n))), IsPGroup 2 G →
      IsPretransitive G (Fin n) → ∀ (N : Subgroup G) [N.Normal],
      N ≠ ⊤ → q+1 ≤ normalGenerationNumber N → q+2 ≤ Group.rank G) : ExcessClassificationAtDegree n := by
  intro G hG htrans hhigh
  let hpre : IsPretransitive G (Fin n) := ⟨htrans⟩
  let : Group.IsNilpotent G := hG.isNilpotent
  have hquarter : (n : ℝ)/4 = q := by rw [hq,Nat.cast_mul]; norm_num
  have hn32 : n ≤ 32 := by omega
  have he2 : n = 8 ∨ n = 16 ∨ n = 32 := Or.inr hn
  by_cases htwo : ∃ N : Subgroup G, N.Normal ∧ normalGenerationNumber N = q+2
  · refine ⟨2,Or.inr rfl,⟨?_,?_⟩,hn32,by intro h; omega,fun _ => he2⟩
    · obtain ⟨N,hN,hNrank⟩ := htwo
      exact ⟨N,hN,by rw [hquarter,hNrank,Nat.cast_add]⟩
    · intro N hN
      let : N.Normal := hN
      rw [hquarter]
      exact_mod_cast hceiling G hG hpre N
  · have hOne (N : Subgroup G) [N.Normal] : normalGenerationNumber N ≤ q+1 := by
      have hup := hceiling G hG hpre N
      have hne : normalGenerationNumber N ≠ q+2 := fun h => htwo ⟨N,inferInstance,h⟩
      omega
    refine ⟨1,Or.inl rfl,⟨?_,?_⟩,hn32,?_,fun _ => he2⟩
    · obtain ⟨N,hN,hNrank⟩ := hhigh
      let : N.Normal := hN
      rw [hquarter] at hNrank
      have hlo : q < normalGenerationNumber N := by exact_mod_cast hNrank
      have hup := hOne N
      have he : normalGenerationNumber N = q+1 := by omega
      exact ⟨N,hN,by rw [hquarter,he,Nat.cast_add]⟩
    · intro N hN
      let : N.Normal := hN
      rw [hquarter]
      exact_mod_cast hOne N
    · intro _ N hN hNrank
      let : N.Normal := hN
      by_contra hproper
      rw [hquarter] at hNrank
      have hlo : q < normalGenerationNumber N := by exact_mod_cast hNrank
      have hwhole := hOne (⊤ : Subgroup G)
      rw [normalGenerationNumber_top_eq_rank] at hwhole
      have hsix := hsave G hG hpre N hproper hlo
      omega

end Erdos1162.BinaryNormalF
end M260

section M265
open Equiv MulAction
open scoped commutatorElement

namespace Erdos1162.CyclicBlockCoordinates

open ElementaryEightCarry

variable {X : Type} [Finite X] {U : Subgroup (Perm X)}
  (F : CyclicBlockCoordinates U 2 (Fin 8)) [IsPretransitive F.blockPerm.range (Fin 8)]

theorem six_le_rank_of_elementary_top_of_proper_rank_five
    (hU : IsPGroup 2 U) (hsq : ∀ g : U, (F.blockPerm g)^2 = 1)
    (N : Subgroup U) [N.Normal] (hproper : N ≠ ⊤) (hfive : 5 ≤ normalGenerationNumber N) : 6 ≤ Group.rank U := by
  by_contra! hrank
  obtain ⟨hKN,hindex,hKrank,hDen⟩ :=
    F.elementary_top_kernel_le_of_proper_rank_five hU hsq (by omega) N hproper hfive
  let f := F.blockPerm.rangeRestrict
  have hf : Function.Surjective f := F.blockPerm.rangeRestrict_surjective
  have hker : f.ker = F.blockKernel := MonoidHom.ker_rangeRestrict _
  let K := F.blockKernel
  let D := relativeBurnsideDenominator K
  let : D.Normal := inferInstanceAs (Subgroup.normalClosure (relativeBurnsideDefects K)).Normal
  have hDK : D ≤ K := relativeBurnsideDenominator_le K
  have hsquare (g : U) : g^2 ∈ K := by
    change F.blockPerm (g^2) = 1
    rw [map_pow,hsq]
  have htop (t : F.blockPerm.range) : t^2 = 1 := by
    obtain ⟨g,rfl⟩ := hf t
    exact Subtype.ext (hsq g)
  obtain ⟨e,c,hcs,he⟩ := elementaryEight_xor_chart (0 : Fin 8) (by simp) htop
  have hci := injective_xor_actor e.injective he
  have hcmul := xor_actor_mul he
  have hcomm (g h : U) : ⁅g,h⁆ ∈ D := by
    rw [show D = relativeBurnsideDenominator N ⊓ K from hDen]
    refine ⟨commutator_le_relativeBurnside_of_index_two N hindex
      (Subgroup.commutator_mem_commutator (Subgroup.mem_top g) (Subgroup.mem_top h)),?_⟩
    change ⁅g,h⁆ ∈ F.blockKernel
    rw [← hker,MonoidHom.mem_ker,map_commutatorElement,commutatorElement_eq_one_iff_mul_comm]
    apply hci
    rw [hcmul,hcmul,BitVec.xor_comm]
  let L := elementaryEightLabelMap e
  let M := F.normalSpace K le_rfl
  let B := M.map L.toLinearMap
  have hB : ElementaryEightModule.Stable B :=
    elementaryEightLabelMap_stable e c hcs he (F.normalSpace_stable K le_rfl)
  have hAug : (F.normalSpace D hDK).map L.toLinearMap = ElementaryEightModule.augmentation B := by
    change (F.normalSpace (relativeBurnsideDenominator K) hDK).map L.toLinearMap = _
    rw [F.normalSpace_relativeDenominator_eq_augmentation K le_rfl]
    exact elementaryEightLabelMap_augmentation e c hcs he M
  have hhead : Nat.card B = 8 * Nat.card (ElementaryEightModule.augmentation B) := by
    have hrel := relativeBurnside_relIndex_eq_pow_normalGen hU K
    change D.relIndex K = 2^normalGenerationNumber F.blockKernel at hrel
    rw [hKrank] at hrel
    have hcard := D.relIndex_mul_card K
    rw [hrel,inf_of_le_left hDK] at hcard
    rw [← hAug, ← Nat.card_congr (L.submoduleMap M).toEquiv,
      ← Nat.card_congr (L.submoduleMap (F.normalSpace D hDK)).toEquiv,
      F.card_normalSpace_eq K le_rfl,F.card_normalSpace_eq D hDK]
    exact hcard.symm
  let P := N.map f
  have hPindex : P.index = 2 := (N.index_map_eq hf (hker.symm ▸ hKN)).trans hindex
  have hPcard : Nat.card P = 4 := by
    have hcard := P.index_mul_card
    rw [hPindex,F.card_top_eq_eight_of_elementary hsq] at hcard
    omega
  obtain ⟨t,p,q,ht,_,_,ha,hb,hc,hab,hac,hbc,habc⟩ :=
    exists_three_xor_directions P hPcard c hci hcs hcmul
  obtain ⟨u,hu⟩ := hf t
  obtain ⟨v,hv⟩ := hf p
  obtain ⟨w,hw⟩ := hf q
  have hs (g : U) : delta (c (f g)) (L (F.displacement g)) ∈ B := by
    rw [← F.bits_square_eq_delta e c he g (hsquare g)]
    exact Submodule.mem_map.mpr ⟨_,⟨⟨g^2,hsquare g⟩,rfl⟩,rfl⟩
  have hm (g h : U) :
      delta (c (f h)) (L (F.displacement g)) + delta (c (f g)) (L (F.displacement h)) ∈
        ElementaryEightModule.augmentation B := by
    rw [← hAug]
    exact F.mixed_delta_mem_of_commutator_mem e c he D hDK g h (hcomm g h)
  have hsu : delta (c (f u)) (L (F.displacement u)) ∈ ElementaryEightModule.augmentation B := by
    exact ElementaryEightModule.square_mem_augmentation_of_head_three_row B
      (ElementaryEightModule.head_three_rows B hB hhead) hhead
      (c (f u)) (c (f v)) (c (f w))
      (by simpa only [hu] using ha) (by simpa only [hv] using hb) (by simpa only [hw] using hc)
      (by simpa only [hu,hv] using hab) (by simpa only [hu,hw] using hac)
      (by simpa only [hv,hw] using hbc) (by simpa only [hu,hv,hw] using habc)
      (L (F.displacement u)) (L (F.displacement v)) (L (F.displacement w))
      (hs u) (hs v) (hs w) (hm u v) (hm u w)
  rw [← hAug,← F.bits_square_eq_delta e c he u (hsquare u)] at hsu
  obtain ⟨x,hx,hxu⟩ := Submodule.mem_map.mp hsu
  have hDu : u^2 ∈ D := by
    obtain ⟨d,hd⟩ := hx
    have hdisplacement : F.displacement d.val = F.displacement (u^2) :=
      hd.trans (L.injective hxu)
    have heq : (⟨d.val,hDK d.property⟩ : F.blockKernel) = ⟨u^2,hsquare u⟩ :=
      F.displacementVector_injective (congrArg Multiplicative.ofAdd hdisplacement)
    have hval : d.val = u^2 := congrArg Subtype.val heq
    exact hval ▸ d.property
  change u^2 ∈ relativeBurnsideDenominator F.blockKernel at hDu
  rw [hDen] at hDu
  have huN : u ∉ N := fun h => ht (hu ▸ N.mem_map_of_mem f h)
  have h := normalGen_succ_le_rank_of_index_two hU N hindex huN hDu.1
  omega

end Erdos1162.CyclicBlockCoordinates
end M265

section M287
open Equiv
open scoped BigOperators commutatorElement

namespace Erdos1162.CyclicBlockCoordinates

open BinaryPermutationGeneration

variable {X : Type} {U : Subgroup (Perm X)} (F : CyclicBlockCoordinates U 2 (Fin 8))

private abbrev p287_Flip := Fin 8 → ZMod 2

variable {H : Subgroup (Perm (Fin 8))}

private def p287_topLabel (htop : F.blockPerm.range = H) (u : U) :
    H :=
  ⟨F.blockPerm u, htop ▸ ⟨u,rfl⟩⟩

private theorem p287_shift_label_inv (htop : F.blockPerm.range = H)
    (u : U) (v : p287_Flip) :
    shift (F.p287_topLabel htop u)⁻¹ v = shift (F.blockPerm.rangeRestrict u⁻¹) v := by
  funext i
  change v (F.blockPerm u i) = v ((F.blockPerm u⁻¹)⁻¹ i)
  rw [map_inv,inv_inv]

private theorem p287_shift_lift_inv (z : H) (l : U)
    (hl : F.blockPerm l = z.val) (v : p287_Flip) :
    shift z⁻¹ v = shift (F.blockPerm.rangeRestrict l⁻¹) v := by
  funext i
  change v (z.val i) = v ((F.blockPerm l⁻¹)⁻¹ i)
  rw [map_inv,inv_inv,hl]

private def p287_offsetParity : U →* Multiplicative (ZMod 2) where
  toFun u := Multiplicative.ofAdd (∑ i, F.displacement u i)
  map_one' := by
    apply Multiplicative.ofAdd.injective
    change (∑ i, (F.coordinateEquiv.symm (F.coordinateEquiv (i,0))).2) = 0
    simp
  map_mul' u v := by
    apply Multiplicative.ofAdd.injective
    change (∑ i, F.displacement (u*v) i) = (∑ i, F.displacement u i) + (∑ i, F.displacement v i)
    simp only [F.displacement_mul,Finset.sum_add_distrib]
    rw [Fintype.sum_equiv (F.blockPerm v) (fun i => F.displacement u (F.blockPerm v i)) (F.displacement u)
      (fun _ => rfl),add_comm]

theorem exists_zeroOffset_derived_lift (htop : F.blockPerm.range = H)
    (z : H) (hz : z ∈ commutator H)
    (hEven : ∀ v : Fin 8 → ZMod 2, (∑ i, v i) = 0 → v ∈ F.normalSpace F.blockKernel le_rfl) :
    ∃ l : U, F.blockPerm l = z.val ∧ F.displacement l = 0 := by
  subst H
  have hzmap : z ∈ (commutator U).map F.blockPerm.rangeRestrict := by
    rwa [map_commutator_of_surjective F.blockPerm.rangeRestrict_surjective]
  obtain ⟨u,hu,huz⟩ := hzmap
  have hparity : (∑ i, F.displacement u i) = 0 := by
    have hker := Group.Abelianization.commutator_le_ker F.p287_offsetParity hu
    exact congrArg Multiplicative.toAdd (MonoidHom.mem_ker.mp hker)
  obtain ⟨k,hk⟩ : ∃ k : F.blockKernel, F.displacement k = F.displacement u :=
    hEven (F.displacement u) hparity
  have hkv : F.blockPerm k.val = 1 := k.property
  refine ⟨u*k.val,by rw [map_mul,hkv,mul_one]; exact congrArg Subtype.val huz,?_⟩
  funext i
  rw [F.displacement_mul,hkv]
  change F.displacement k i + F.displacement u i = 0
  rw [hk]
  exact CharTwo.add_self_eq_zero _

private def p287_flipGroup (C : Submodule (ZMod 2) p287_Flip) : Subgroup U :=
  (C.toAddSubgroup.toSubgroup.comap F.displacementVector).map F.blockKernel.subtype

private theorem p287_flipGroup_le_ker (C : Submodule (ZMod 2) p287_Flip) : F.p287_flipGroup C ≤ F.blockKernel := by
  rintro _ ⟨k,_,rfl⟩
  exact k.property

private theorem p287_mem_flipGroup (C : Submodule (ZMod 2) p287_Flip) (k : F.blockKernel) :
    k.val ∈ F.p287_flipGroup C ↔ F.displacement k ∈ C := by
  constructor
  · rintro ⟨l,hl,he⟩
    change F.displacement l ∈ C at hl
    exact Subtype.ext he ▸ hl
  · exact fun hk => ⟨k,hk,rfl⟩

private theorem p287_flipGroup_normal (C : Submodule (ZMod 2) p287_Flip)
    (htop : F.blockPerm.range = H) (hC : Stable H C) :
    (F.p287_flipGroup C).Normal := by
  refine ⟨?_⟩
  rintro _ ⟨k,hk,rfl⟩ u
  refine ⟨MulAut.conjNormal u k,?_,rfl⟩
  change F.displacement (MulAut.conjNormal u k) ∈ C
  have he : F.displacement (MulAut.conjNormal u k) = shift (F.p287_topLabel htop u) (F.displacement k) := by
    funext i
    change F.displacement (MulAut.conjNormal u k) i = F.displacement k ((F.blockPerm u)⁻¹ i)
    rw [MulAut.conjNormal_apply]
    exact F.displacement_conj u k.property i
  rw [he]
  exact hC _ _ hk

private theorem p287_normalSpace_flipGroup (C : Submodule (ZMod 2) p287_Flip)
    (hCker : C ≤ F.normalSpace F.blockKernel le_rfl) :
    F.normalSpace (F.p287_flipGroup C) (F.p287_flipGroup_le_ker C) = C := by
  apply le_antisymm
  · rintro _ ⟨v,rfl⟩
    exact (F.p287_mem_flipGroup C ⟨v.val,F.p287_flipGroup_le_ker C v.property⟩).mp v.property
  · intro v hv
    obtain ⟨k,rfl⟩ := hCker hv
    exact ⟨⟨k.val,(F.p287_mem_flipGroup C k).mpr hv⟩,rfl⟩

private theorem p287_comm_left_in_flipGroup (C : Submodule (ZMod 2) p287_Flip) (u : U)
    (k : F.blockKernel) (h : shift (F.blockPerm.rangeRestrict u) (F.displacement k) + F.displacement k ∈ C) :
    ⁅u,k.val⁆ ∈ F.p287_flipGroup C := by
  let d : F.blockKernel := MulAut.conjNormal u k * k⁻¹
  apply (F.p287_mem_flipGroup C d).mpr
  rw [show d = MulAut.conjNormal u k * k⁻¹ from rfl,F.bits_commutator_eq_top_difference]
  exact h

private theorem p287_comm_zeroOffset_in_flipGroup (htop : F.blockPerm.range = H)
    (z : H) (hz : z ∈ Subgroup.center H)
    (l : U) (hl : F.blockPerm l = z.val) (hl0 : F.displacement l = 0)
    (C : Submodule (ZMod 2) p287_Flip) (hC : Stable H C)
    (hzdisp : ∀ v : p287_Flip, shift z⁻¹ v + v ∈ C) (u : U) :
    ⁅u,l⁆ ∈ F.p287_flipGroup C := by
  have hk : ⁅u,l⁆ ∈ F.blockKernel := by
    rw [MonoidHom.mem_ker,map_commutatorElement,commutatorElement_eq_one_iff_mul_comm,hl]
    exact congrArg Subtype.val (Subgroup.mem_center_iff.mp hz (F.p287_topLabel htop u))
  let k : F.blockKernel := ⟨⁅u,l⁆,hk⟩
  apply (F.p287_mem_flipGroup C k).mpr
  let p := F.p287_topLabel htop (l*u)
  have he : F.displacement k = shift p (shift z⁻¹ (F.displacement u) + F.displacement u) := by
    funext j
    let i := (F.blockPerm (l*u))⁻¹ j
    have hi : F.blockPerm (l*u) i = j := Equiv.apply_symm_apply (F.blockPerm (l*u)) j
    have hg : ⁅u,l⁆ * (l*u) = u*l := by rw [commutatorElement_def]; group
    have ho := F.displacement_mul (⁅u,l⁆) (l*u) i
    rw [hg,hi,F.displacement_mul u l,F.displacement_mul l u,hl0,hl] at ho
    have hcancel : F.displacement ⁅u,l⁆ j = F.displacement u (z.val i) + F.displacement u i := by
      simp only [Pi.zero_apply,zero_add,add_zero] at ho
      calc
        F.displacement ⁅u,l⁆ j = (F.displacement u i + F.displacement ⁅u,l⁆ j) + F.displacement u i := by
          rw [add_comm (F.displacement u i) _,add_assoc,CharTwo.add_self_eq_zero,add_zero]
        _ = _ := by rw [← ho]
    exact hcancel
  rw [he]
  exact hC p _ (hzdisp _)

private theorem p287_card_comap_quotient (N : Subgroup U) [N.Normal] (S : Subgroup (U ⧸ N)) :
    Nat.card (S.comap (QuotientGroup.mk' N)) = Nat.card S * Nat.card N := by
  let q := QuotientGroup.mk' N
  let P := S.comap q
  have h := q.ker.relIndex_mul_card (K := P)
  rw [Subgroup.relIndex_ker,QuotientGroup.ker_mk'] at h
  have hN : N ≤ P := by
    intro n hn
    change (n : U ⧸ N) ∈ S
    rw [(QuotientGroup.eq_one_iff n).mpr hn]
    exact S.one_mem
  rw [inf_eq_left.mpr hN] at h
  change Nat.card ((S.comap q).map q) * Nat.card N = _ at h
  rw [Subgroup.map_comap_eq_self_of_surjective (QuotientGroup.mk'_surjective N)] at h
  exact h.symm

private theorem p287_bits_mem_denominator_axis (N : Subgroup U) (u : U) (k : F.blockKernel)
    (h : ⁅u,k.val⁆ ∈ N) :
    shift (F.blockPerm.rangeRestrict u) (F.displacement k) + F.displacement k ∈
      F.normalSpace (N ⊓ F.blockKernel) inf_le_right := by
  let d : F.blockKernel := MulAut.conjNormal u k * k⁻¹
  have hd : d.val ∈ N ⊓ F.blockKernel := ⟨h,d.property⟩
  rw [← F.bits_commutator_eq_top_difference]
  exact ⟨⟨d.val,hd⟩,rfl⟩

theorem binary_top_properF_packet [Finite X]
    (htop : F.blockPerm.range = H)
    (N : Subgroup U) [N.Normal]
    (z : H) (hz : z ∈ Subgroup.center H)
    (l : U) (hl : F.blockPerm l = z.val) (hl0 : F.displacement l = 0)
    (B C : Submodule (ZMod 2) (Fin 8 → ZMod 2))
    (hBker : B ≤ F.normalSpace F.blockKernel le_rfl)
    (hCker : C ≤ F.normalSpace F.blockKernel le_rfl)
    (hC : Stable H C)
    (hAC : F.normalSpace (N ⊓ F.blockKernel) inf_le_right ≤ C)
    (hzdisp : ∀ v : Fin 8 → ZMod 2, shift z⁻¹ v + v ∈ C)
    (hBdisp : ∀ g : H, ∀ v ∈ B, shift g⁻¹ v + v ∈ C)
    (hCcard : Nat.card C ≤ Nat.card (F.normalSpace (N ⊓ F.blockKernel) inf_le_right) * 16)
    (hcenter : Nat.card {v : Fin 8 → ZMod 2 // v ∈ F.normalSpace F.blockKernel le_rfl ∧
        shift z⁻¹ v + v ∈ F.normalSpace (N ⊓ F.blockKernel) inf_le_right} *
      Nat.card {g : H // ∀ v ∈ B, shift g⁻¹ v + v ∈ F.normalSpace (N ⊓ F.blockKernel) inf_le_right} ≤
        Nat.card (F.normalSpace (N ⊓ F.blockKernel) inf_le_right) * 16) :
    ∃ W : Subgroup (U ⧸ N),
      W.Normal ∧ commutatorLog W + centralizerLog W ≤ 8 ∧ centralizerLog W ≤ 4 := by
  let A := F.normalSpace (N ⊓ F.blockKernel) inf_le_right
  let K := F.normalSpace F.blockKernel le_rfl
  let D := F.p287_flipGroup C
  let : D.Normal := F.p287_flipGroup_normal C htop hC
  let qD := QuotientGroup.mk' D
  let V := (Subgroup.center (U ⧸ D)).comap qD
  let q := QuotientGroup.mk' N
  let W := V.map q
  let : W.Normal := Subgroup.Normal.map inferInstance q (QuotientGroup.mk'_surjective N)
  have hmemV (x : U) (hx : ∀ u : U, ⁅u,x⁆ ∈ D) : x ∈ V := by
    apply Subgroup.mem_center_iff.mpr
    intro y
    obtain ⟨u,rfl⟩ := QuotientGroup.mk'_surjective D y
    rw [← commutatorElement_eq_one_iff_mul_comm,← map_commutatorElement]
    exact (QuotientGroup.eq_one_iff _).mpr (hx u)
  have hlV : l ∈ V :=
    hmemV l (F.p287_comm_zeroOffset_in_flipGroup htop z hz l hl hl0 C hC hzdisp)
  have hbodyV (k : F.blockKernel) (hk : F.displacement k ∈ B) : k.val ∈ V := by
    apply hmemV
    intro u
    apply F.p287_comm_left_in_flipGroup
    have hd := hBdisp (F.p287_topLabel htop u⁻¹) (F.displacement k) hk
    rw [F.p287_shift_label_inv,inv_inv] at hd
    exact hd
  have hcomm : Nat.card (⁅W, (⊤ : Subgroup (U ⧸ N))⁆ : Subgroup (U ⧸ N)) ≤ 16 := by
    have hVD : ⁅V,(⊤ : Subgroup U)⁆ ≤ D := by
      apply Subgroup.commutator_le.mpr
      intro a ha b _
      change qD a ∈ Subgroup.center (U ⧸ D) at ha
      apply (QuotientGroup.eq_one_iff _).mp
      change qD ⁅a,b⁆ = 1
      rw [map_commutatorElement,commutatorElement_eq_one_iff_mul_comm]
      exact (Subgroup.mem_center_iff.mp ha (qD b)).symm
    have hWD := Subgroup.map_mono (f := q) hVD
    rw [Subgroup.map_commutator,Subgroup.map_top_of_surjective q (QuotientGroup.mk'_surjective N)] at hWD
    apply (Subgroup.card_le_of_le hWD).trans
    have hAD : N ⊓ F.blockKernel ≤ N ⊓ D :=
      le_inf inf_le_left (F.le_of_normalSpace_le _ (F.p287_flipGroup_le_ker C) (by
        rw [F.p287_normalSpace_flipGroup C hCker]
        exact hAC))
    have hAc : Nat.card A ≤ Nat.card (N ⊓ D : Subgroup U) := by
      change Nat.card (F.normalSpace (N ⊓ F.blockKernel) inf_le_right) ≤ _
      rw [F.card_normalSpace_eq]
      exact Subgroup.card_le_of_le hAD
    have hDc : Nat.card D = Nat.card C := by
      rw [← F.p287_normalSpace_flipGroup C hCker,F.card_normalSpace_eq]
    have hprod := q.ker.relIndex_mul_card (K := D)
    rw [Subgroup.relIndex_ker,QuotientGroup.ker_mk',hDc] at hprod
    have hbound := hprod.trans_le (hCcard.trans (Nat.mul_le_mul_right 16 hAc))
    exact Nat.le_of_mul_le_mul_right (hbound.trans_eq (Nat.mul_comm _ _)) Nat.card_pos
  let S := Subgroup.centralizer (W : Set (U ⧸ N))
  let P := S.comap q
  have hcommN (p x : U) (hp : p ∈ P) (hx : x ∈ V) : ⁅p,x⁆ ∈ N := by
    have hqx : q x ∈ W := ⟨x,hx,rfl⟩
    apply (QuotientGroup.eq_one_iff _).mp
    change q ⁅p,x⁆ = 1
    rw [map_commutatorElement,commutatorElement_eq_one_iff_mul_comm]
    exact (Subgroup.mem_centralizer_iff.mp hp _ hqx).symm
  have hkernel : Nat.card (F.blockKernel ⊓ P : Subgroup U) ≤
      Nat.card {v : p287_Flip // v ∈ K ∧ shift z⁻¹ v + v ∈ A} := by
    let f (x : (F.blockKernel ⊓ P : Subgroup U)) : {v : p287_Flip // v ∈ K ∧ shift z⁻¹ v + v ∈ A} := by
      let k : F.blockKernel := ⟨x.val,x.property.1⟩
      refine ⟨F.displacement k,⟨k,rfl⟩,?_⟩
      rw [F.p287_shift_lift_inv z l hl]
      have h : ⁅x.val,l⁻¹⁆ ∈ N := hcommN x.val l⁻¹ x.property.2 (V.inv_mem hlV)
      have h' : ⁅l⁻¹,x.val⁆ ∈ N := by
        rw [← commutatorElement_inv]
        exact N.inv_mem h
      exact F.p287_bits_mem_denominator_axis N l⁻¹ k h'
    refine Nat.card_le_card_of_injective f ?_
    intro a b he
    apply Subtype.ext
    have hb : F.displacement (⟨a.val,a.property.1⟩ : F.blockKernel) =
        F.displacement (⟨b.val,b.property.1⟩ : F.blockKernel) :=
      congrArg Subtype.val he
    exact congrArg (fun k : F.blockKernel => k.val) (F.displacementVector_injective (congrArg Multiplicative.ofAdd hb))
  have htopCount : Nat.card (P.map F.blockPerm) ≤
      Nat.card {g : H // ∀ v ∈ B, shift g⁻¹ v + v ∈ A} := by
    let topImage (x : P.map F.blockPerm) : H :=
      ⟨x.val,htop ▸ Subgroup.map_le_range F.blockPerm P x.property⟩
    let f (x : P.map F.blockPerm) : {g : H // ∀ v ∈ B, shift g⁻¹ v + v ∈ A} := by
      refine ⟨topImage x,?_⟩
      intro v hv
      obtain ⟨k,rfl⟩ := hBker hv
      obtain ⟨u,hu,he⟩ := x.property
      have hlabel : F.p287_topLabel htop u = topImage x := Subtype.ext he
      rw [← hlabel,F.p287_shift_label_inv htop u]
      exact F.p287_bits_mem_denominator_axis N u⁻¹ k
        (hcommN u⁻¹ k.val (P.inv_mem hu) (hbodyV k hv))
    exact Nat.card_le_card_of_injective f
      (fun _ _ he => Subtype.ext (congrArg (fun x => x.val.val) he))
  have hcS : Nat.card S ≤ 16 := by
    have hprod := F.blockKernel.relIndex_mul_card (K := P)
    rw [Subgroup.relIndex_ker] at hprod
    change _ = Nat.card (S.comap (QuotientGroup.mk' N)) at hprod
    rw [p287_card_comap_quotient N S] at hprod
    have hm := (Nat.mul_le_mul hkernel htopCount).trans hcenter
    rw [Nat.mul_comm (Nat.card (F.blockKernel ⊓ P : Subgroup U)),hprod] at hm
    have hAc : Nat.card A ≤ Nat.card N := by
      change Nat.card (F.normalSpace (N ⊓ F.blockKernel) inf_le_right) ≤ _
      rw [F.card_normalSpace_eq]
      exact Subgroup.card_le_of_le inf_le_left
    exact Nat.le_of_mul_le_mul_right
      ((hm.trans (Nat.mul_le_mul_right 16 hAc)).trans_eq (Nat.mul_comm _ _)) Nat.card_pos
  have hL : commutatorLog W ≤ 4 := (commutatorLog_le_iff W 4).mpr hcomm
  have hzL : centralizerLog W ≤ 4 := (centralizerLog_le_iff W 4).mpr hcS
  exact ⟨W,inferInstance,by linarith,hzL⟩

end Erdos1162.CyclicBlockCoordinates
end M287

section M298
open Equiv MulAction

namespace Erdos1162.CyclicBlockCoordinates

open BinaryNormalF

variable {X : Type} [Finite X] {U : Subgroup (Perm X)}
  (F : CyclicBlockCoordinates U 2 (Fin 8))

private theorem abelianization_map_surjective {A B : Type*} [Group A] [Group B]
    (f : A →* B) (hf : Function.Surjective f) : Function.Surjective (Group.Abelianization.map f) := by
  intro b
  obtain ⟨y,rfl⟩ := QuotientGroup.mk'_surjective (commutator B) b
  obtain ⟨x,rfl⟩ := hf y
  exact ⟨Group.Abelianization.of x,Group.Abelianization.map_of _ _⟩

private theorem abelianization_square_one_of_surjective {A B : Type*} [Group A] [Group B]
    (f : A →* B) (hf : Function.Surjective f) (h : ∀ a : Group.Abelianization A, a^2 = 1) :
    ∀ a : Group.Abelianization B, a^2 = 1 := by
  intro a
  obtain ⟨x,rfl⟩ := abelianization_map_surjective f hf a
  rw [← map_pow,h,map_one]

private theorem kernel_card_le_128_of_rank_five [IsPretransitive F.blockPerm.range (Fin 8)]
    (hU : IsPGroup 2 U) (hrank : 5 ≤ Group.rank U)
    (htoprank : Group.rank F.blockPerm.range ≤ 3) : Nat.card F.blockKernel ≤ 128 := by
  let f := F.blockPerm.rangeRestrict
  have hf := F.blockPerm.rangeRestrict_surjective
  let : Group.IsNilpotent U := hU.isNilpotent
  let : Group.IsNilpotent F.blockPerm.range := (hU.of_surjective f hf).isNilpotent
  have hn : F.normalSpace F.blockKernel le_rfl ≠ ⊤ := by
    intro hfull
    have hK := F.normalGen_le_one_of_full_eight_kernel hfull
    have hsum := normalGenerationNumber_le_inf_ker_add_map f hf (⊤ : Subgroup U)
    rw [normalGenerationNumber_top_eq_rank,top_inf_eq,F.blockPerm.ker_rangeRestrict,
      Subgroup.map_top_of_surjective f hf,normalGenerationNumber_top_eq_rank] at hsum
    change Group.rank U ≤ normalGenerationNumber F.blockKernel + Group.rank F.blockPerm.range at hsum
    omega
  have hdim := Submodule.finrank_lt hn
  rw [show Module.finrank (ZMod 2) (Fin 8 → ZMod 2) = 8 by simp] at hdim
  rw [← F.card_normalSpace_eq F.blockKernel le_rfl,
    Module.natCard_eq_pow_finrank (K := ZMod 2),Nat.card_zmod]
  exact Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (by omega : Module.finrank (ZMod 2)
    (F.normalSpace F.blockKernel le_rfl) ≤ 7)

private theorem unit_packet_of_card_bounds {Q : Type*} [Group Q] [Finite Q] {d z : ℕ}
    (hD : Nat.card (commutator Q) ≤ 2^d) (hZ : Nat.card (Subgroup.center Q) ≤ 2^z)
    (hBudget : d+z ≤ 8) (hz : z ≤ 4) :
    ∃ V : Subgroup Q, V.Normal ∧ commutatorLog V + centralizerLog V ≤ 8 ∧ centralizerLog V ≤ 4 := by
  have hprod : Nat.card (commutator Q) * Nat.card (Subgroup.center Q) ≤ 2^8 := by
    calc
      _ ≤ 2^d * 2^z := Nat.mul_le_mul hD hZ
      _ = 2^(d+z) := (pow_add ..).symm
      _ ≤ 2^8 := Nat.pow_le_pow_right (by decide) hBudget
  have hcenter := hZ.trans (Nat.pow_le_pow_right (by decide) hz)
  have h := commutatorLog_top_add_centralizerLog_top_le_of_card_mul_le (b := 8) (c := 4) hprod hcenter
  exact ⟨⊤,inferInstance,by simpa only [Nat.cast_ofNat] using h⟩

theorem small_pair_top_rank_five_normalF_packet [IsPretransitive F.blockPerm.range (Fin 8)]
    (hU : IsPGroup 2 U) (hnon : ¬ ∀ u : U, (F.blockPerm u)^2 = 1)
    (htop : Nat.card F.blockPerm.range ≤ 32) (htoprank : Group.rank F.blockPerm.range ≤ 3)
    (hrank : Group.rank U = 5) (hexp : ∀ a : Group.Abelianization U, a^2 = 1)
    (N : Subgroup U) [N.Normal] (hQrank : Group.rank (U ⧸ N) = 5)
    (hnonab : ¬ ∀ x y : U ⧸ N, x*y = y*x) :
    ∃ V : Subgroup (U ⧸ N), V.Normal ∧ commutatorLog V + centralizerLog V ≤ 8 ∧ centralizerLog V ≤ 4 := by
  let Q := U ⧸ N
  let q := QuotientGroup.mk' N
  let R := U ⧸ (F.blockKernel ⊔ N)
  let f := F.blockPerm.rangeRestrict
  have hf := F.blockPerm.rangeRestrict_surjective
  have hTop := hU.of_surjective f hf
  have hQ := hU.to_quotient N
  have hR := hU.to_quotient (F.blockKernel ⊔ N)
  have hQAb : Nat.card (Group.Abelianization Q) = 32 := by
    rw [card_abelianization_of_sq_eq_one hQ
      (abelianization_square_one_of_surjective q (QuotientGroup.mk'_surjective N) hexp),hQrank]
    decide
  have hTopAb : Nat.card (Group.Abelianization F.blockPerm.range) ≤ 8 := by
    rw [card_abelianization_of_sq_eq_one hTop (abelianization_square_one_of_surjective f hf hexp)]
    exact Nat.pow_le_pow_right (by decide) htoprank
  have hRcard : Nat.card R ≤ 32 := (Nat.card_le_card_of_surjective _ (F.blockSectionMap_surjective N)).trans htop
  let : Finite (Group.Abelianization F.blockPerm.range) := Finite.of_surjective Group.Abelianization.of
    (QuotientGroup.mk'_surjective (commutator F.blockPerm.range))
  have hRAb : Nat.card (Group.Abelianization R) ≤ 8 := (Nat.card_le_card_of_surjective _
    (abelianization_map_surjective _ (F.blockSectionMap_surjective N))).trans hTopAb
  have hQnon : ¬ IsMulCommutative Q := fun h => hnonab h.is_comm.comm
  have hsize : Nat.card Q = N.relIndex F.blockKernel * Nat.card R := by
    change N.index = N.relIndex F.blockKernel * (F.blockKernel ⊔ N).index
    rw [F.index_eq_relIndex_blockKernel_mul N, Subgroup.inf_relIndex_right]
  have hnon' : ∃ u : U, F.blockPerm u * F.blockPerm u ≠ 1 := by
    simpa only [pow_two, not_forall] using hnon
  have hcenter := F.card_center_quotient_le_four_mul_card_center_blockSection N hU hnon'
  have hD_bound (m : ℕ) (hm : Nat.card Q ≤ 32*m) : Nat.card (commutator Q) ≤ m := by
    have hprod := (commutator Q).card_eq_card_quotient_mul_card_subgroup
    change Nat.card Q = Nat.card (Group.Abelianization Q) * Nat.card (commutator Q) at hprod
    rw [hQAb] at hprod
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 32 by decide)
    rwa [← hprod]
  by_cases hsmall : N.relIndex F.blockKernel ≤ 16
  · have hq : Nat.card Q ≤ 512 := hsize.trans_le (Nat.mul_le_mul hsmall hRcard)
    have hz : Nat.card (Subgroup.center Q) ≤ 16 := by
      by_cases hRcomm : IsMulCommutative R
      · let : IsMulCommutative R := hRcomm
        have hr8 : Nat.card R ≤ 8 := by
          change Nat.card (R ⧸ commutator R) ≤ 8 at hRAb
          rw [commutator_eq_bot,Nat.card_congr (QuotientGroup.quotientBot (G := R)).toEquiv] at hRAb
          exact hRAb
        exact card_center_le_16_of_card_le_128 hQ
          (hsize.trans_le (Nat.mul_le_mul hsmall hr8)) hQAb hQnon
      · have hRz := card_center_le_4_of_card_le_32 hR hRcard hRAb hRcomm
        exact hcenter.trans (Nat.mul_le_mul_left 4 hRz)
    exact unit_packet_of_card_bounds (d := 4) (z := 4) (hD_bound 16 hq) hz (by decide) (by decide)
  · have hKsize := F.kernel_card_le_128_of_rank_five hU hrank.ge htoprank
    let B := N ⊓ F.blockKernel
    have hK := N.relIndex_mul_card (K := F.blockKernel)
    have hLarge : 16 * Nat.card B < Nat.card F.blockKernel :=
      (Nat.mul_lt_mul_of_pos_right (lt_of_not_ge hsmall) Nat.card_pos).trans_eq hK
    have hCK := F.center_preimage_le_kernel_of_large_section hU N hLarge
    by_cases hmedium : N.relIndex F.blockKernel ≤ 64
    · have hq : Nat.card Q ≤ 2048 := hsize.trans_le (Nat.mul_le_mul hmedium hRcard)
      exact unit_packet_of_card_bounds (d := 6) (z := 2)
        (hD_bound 64 hq) (F.card_center_quotient_le_four_of_preimage_le_blockKernel N hU hnon' hCK) (by decide) (by decide)
    · have hNK : N ≤ F.blockKernel := by
        intro u hu
        apply hCK
        change q u ∈ Subgroup.center Q
        rw [show q u = 1 from (QuotientGroup.eq_one_iff _).mpr hu]
        exact Subgroup.one_mem _
      obtain ⟨k,hk⟩ := (hU.to_subgroup F.blockKernel).index (N.subgroupOf F.blockKernel)
      change N.relIndex F.blockKernel = 2^k at hk
      have hkge : 7 ≤ k := by
        by_contra! hn
        have hs := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (show k ≤ 6 by omega)
        rw [hk] at hmedium
        exact hmedium hs
      have h128 : 128 ≤ N.relIndex F.blockKernel :=
        (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hkge).trans_eq hk.symm
      have hSizeB : Nat.card B = 1 := by
        have hc := (Nat.mul_le_mul_right (Nat.card B) h128).trans (hK.trans_le hKsize)
        have hp : 1 ≤ Nat.card B := Nat.card_pos
        omega
      have hNbot : N = ⊥ := by
        change Nat.card (N ⊓ F.blockKernel : Subgroup U) = 1 at hSizeB
        rw [inf_eq_left.mpr hNK] at hSizeB
        exact N.eq_bot_of_card_eq hSizeB
      have hZK : Subgroup.center U ≤ F.blockKernel := by
        intro u hu
        apply hCK
        change q u ∈ Subgroup.center Q
        apply Subgroup.mem_center_iff.mpr
        intro y
        obtain ⟨v,rfl⟩ := QuotientGroup.mk'_surjective N y
        change q v * q u = q u * q v
        simpa only [map_mul] using congrArg q (Subgroup.mem_center_iff.mp hu v)
      let e : Q ≃* U :=
        (QuotientGroup.quotientMulEquivOfEq hNbot).trans QuotientGroup.quotientBot
      have hz := (Nat.card_congr (Subgroup.centerCongr e).toEquiv).trans_le
        (F.card_center_le_two_of_le_blockKernel hZK)
      have hq : Nat.card Q ≤ 4096 := (Nat.card_le_card_of_surjective q
        (QuotientGroup.mk'_surjective N)).trans ((Subgroup.card_ker_mul_card_range F.blockPerm).symm.trans_le
          (Nat.mul_le_mul hKsize htop))
      exact unit_packet_of_card_bounds (d := 7) (z := 1) (hD_bound 128 hq) hz (by decide) (by decide)

theorem small_pair_top_excess_one_normalF_packet [IsPretransitive F.blockPerm.range (Fin 8)]
    (hU : IsPGroup 2 U) (hnon : ¬ ∀ u : U, (F.blockPerm u)^2 = 1)
    (htop : Nat.card F.blockPerm.range ≤ 32) (htoprank : Group.rank F.blockPerm.range ≤ 3)
    (hexcess : HasExcess U 16 1)
    (honly : ∀ N : Subgroup U, N.Normal → (16 : ℝ)/4 < normalGenerationNumber N → N = ⊤)
    (N : Subgroup U) [N.Normal] (hquot : Group.rank (U ⧸ N) = Group.rank U)
    (hnonab : ¬ ∀ x y : U ⧸ N, x*y = y*x) :
    ∃ V : Subgroup (U ⧸ N), V.Normal ∧ commutatorLog V + centralizerLog V ≤ 8 ∧ centralizerLog V ≤ 4 := by
  let : Group.IsNilpotent U := hU.isNilpotent
  obtain ⟨W,hW,hprice⟩ := hexcess.1
  have hbig : (16 : ℝ)/4 < normalGenerationNumber W := by rw [hprice]; norm_num
  rw [honly W hW hbig,normalGenerationNumber_top_eq_rank] at hprice
  norm_num at hprice
  have hRank : Group.rank U = 5 := by exact_mod_cast hprice
  exact F.small_pair_top_rank_five_normalF_packet hU hnon htop htoprank hRank
    (abelianization_sq_eq_one_of_excess_one hU hexcess honly) N (hquot.trans hRank) hnonab

end Erdos1162.CyclicBlockCoordinates
end M298

section M301
open Equiv MulAction

namespace Erdos1162.CyclicBlockCoordinates

variable {X : Type} [Finite X] {U : Subgroup (Perm X)} (F : CyclicBlockCoordinates U 2 (Fin 8))
  [IsPretransitive F.blockPerm.range (Fin 8)]

theorem proper_rank_five_extraspecial_top_profile_of_proper_image
    (hU : IsPGroup 2 U) (e : F.blockPerm.range ≃* ExtraspecialBlock.finBlock)
    (N : Subgroup U) [N.Normal] (hproper : N.map F.blockPerm.rangeRestrict ≠ ⊤)
    (hfive : 5 ≤ normalGenerationNumber N) :
    normalGenerationNumber N = 5 ∧ normalGenerationNumber (N ⊓ F.blockKernel) = 2 ∧
      normalGenerationNumber (N.map F.blockPerm.rangeRestrict) = 3 ∧ (N.map F.blockPerm.rangeRestrict).index = 2 := by
  let f := F.blockPerm.rangeRestrict
  have hf := F.blockPerm.rangeRestrict_surjective
  let : (N.map f).Normal := Subgroup.Normal.map inferInstance f hf
  let Y := (N.map f).map e.toMonoidHom
  let : Y.Normal := Subgroup.Normal.map inferInstance _ e.surjective
  have hY : Y ≠ ⊤ := by
    intro ht
    exact hproper (Subgroup.map_injective e.injective
      (ht.trans (Subgroup.map_top_of_surjective _ e.surjective).symm))
  have hy := ExtraspecialBlock.proper_normalGen_finBlock_profile Y hY
  change normalGenerationNumber ((N.map f).map e.toMonoidHom) ≤ 3 ∧
    (3 ≤ normalGenerationNumber ((N.map f).map e.toMonoidHom) →
      ((N.map f).map e.toMonoidHom).index = 2) at hy
  have hi : ((N.map f).map e.toMonoidHom).index = (N.map f).index :=
    Subgroup.index_map_equiv (N.map f) e
  have hn : normalGenerationNumber ((N.map f).map e.toMonoidHom) = normalGenerationNumber (N.map f) :=
    normalGenerationNumber_map_equiv e (N.map f)
  rw [hn,hi] at hy
  have hker : normalGenerationNumber (N ⊓ F.blockKernel) ≤ 2 := by
    have h := F.normalGenerationNumber_le_card_div_four (N := N ⊓ F.blockKernel) hU inferInstance
      (F.exists_nontrivial_square_of_extraspecial_top e) inf_le_right
    simpa only [Nat.card_fin] using h
  have h := normalGenerationNumber_le_add_of_le f hf N le_rfl le_rfl
  rw [show f.ker = F.blockKernel from MonoidHom.ker_rangeRestrict _] at h
  change normalGenerationNumber N = 5 ∧ normalGenerationNumber (N ⊓ F.blockKernel) = 2 ∧
    normalGenerationNumber (N.map f) = 3 ∧ (N.map f).index = 2
  exact ⟨by omega,by omega,by omega,hy.2 (by omega)⟩

theorem proper_rank_five_extraspecial_top_contains_kernel_of_proper_image
    (hU : IsPGroup 2 U) (htop : F.blockPerm.range = ExtraspecialBlock.finBlock)
    (N : Subgroup U) [N.Normal] (hproper : N.map F.blockPerm.rangeRestrict ≠ ⊤)
    (hfive : 5 ≤ normalGenerationNumber N) : F.blockKernel ≤ N := by
  let e : F.blockPerm.range ≃* ExtraspecialBlock.finBlock := MulEquiv.subgroupCongr htop
  obtain ⟨_,hker,himage,hindex⟩ := F.proper_rank_five_extraspecial_top_profile_of_proper_image
    hU e N hproper hfive
  let f := F.blockPerm.rangeRestrict
  have hfk : f.ker = F.blockKernel := MonoidHom.ker_rangeRestrict _
  have hk : normalGenerationNumber (N ⊓ f.ker) ≤ 2 := by rw [hfk,hker]
  have hi : normalGenerationNumber (N.map f) ≤ 3 := himage.le
  have hs := relativeBurnside_saturation_of_intersection_image f F.blockPerm.rangeRestrict_surjective
    hU N 2 3 (by omega) hk hi
  have hlarge : 8 < Nat.card (N.map F.blockPerm) := by
    let Y := N.map f
    let eY := Subgroup.equivMapOfInjective Y F.blockPerm.range.subtype Subtype.val_injective
    have hcard := Nat.card_congr eY.toEquiv
    rw [Subgroup.map_map] at hcard
    change Nat.card Y = Nat.card (N.map F.blockPerm) at hcard
    have h := Y.index_mul_card
    change Y.index * Nat.card Y = Nat.card F.blockPerm.range at h
    rw [hindex,Nat.card_congr e.toEquiv,ExtraspecialBlock.card_finBlock,hcard] at h
    omega
  apply F.kernel_le_of_extraspecial_augmentation hU htop N hker hlarge
  simpa only [hfk] using hs.2.2.2

theorem proper_rank_five_extraspecial_top_index_two_of_proper_image
    (hU : IsPGroup 2 U) (htop : F.blockPerm.range = ExtraspecialBlock.finBlock)
    (N : Subgroup U) [N.Normal] (hproper : N.map F.blockPerm.rangeRestrict ≠ ⊤)
    (hfive : 5 ≤ normalGenerationNumber N) : N.index = 2 := by
  let e : F.blockPerm.range ≃* ExtraspecialBlock.finBlock := MulEquiv.subgroupCongr htop
  have h := (F.proper_rank_five_extraspecial_top_profile_of_proper_image hU e N hproper hfive).2.2.2
  have hker := F.proper_rank_five_extraspecial_top_contains_kernel_of_proper_image hU htop N hproper hfive
  rw [N.index_map_eq F.blockPerm.rangeRestrict_surjective
    (by simpa only [MonoidHom.ker_rangeRestrict] using hker)] at h
  exact h

end Erdos1162.CyclicBlockCoordinates
end M301

section M306
open Equiv MulAction
open scoped commutatorElement

namespace Erdos1162

theorem exists_normal_subgroup_log_bound_of_card_center_le_eight {G : Type*} [Group G] [Finite G]
    (hd : Nat.card (commutator G) ≤ 16) (hz : Nat.card (Subgroup.center G) ≤ 8) :
    ∃ V : Subgroup G, V.Normal ∧
      commutatorLog V + (5 / 4 : ℝ) * centralizerLog V ≤ 8 ∧ centralizerLog V ≤ 4 := by
  have hg : commutatorLog (⊤ : Subgroup G) ≤ (4 : ℕ) := by
    rw [commutatorLog_le_iff, ← commutator_def]
    exact hd
  have hc : centralizerLog (⊤ : Subgroup G) ≤ (3 : ℕ) := by
    rw [centralizerLog_le_iff, Subgroup.coe_top, Subgroup.centralizer_univ]
    exact hz
  rw [Nat.cast_ofNat] at hg hc
  exact ⟨⊤, inferInstance, by linarith, hc.trans (by norm_num)⟩

namespace CyclicBlockCoordinates

open ElementaryEightModule

variable {X : Type} [Finite X] {U : Subgroup (Perm X)}
  (F : CyclicBlockCoordinates U 2 (Fin 8))

omit [Finite X] in
private theorem kernel_denominator_le_commutator :
    relativeBurnsideDenominator F.blockKernel ≤ commutator U := by
  apply Subgroup.normalClosure_le_normal
  rintro _ (⟨⟨g,k⟩,rfl⟩ | ⟨k,rfl⟩)
  · exact Subgroup.commutator_mem_commutator (Subgroup.mem_top g) (Subgroup.mem_top k.val)
  · change k.val^2 ∈ commutator U
    rw [show k.val^2 = 1 from congrArg Subtype.val (F.bits_square_eq_one k)]
    exact Subgroup.one_mem _

theorem regular_rank_six_normalF_packet [IsPretransitive U X]
    [IsPretransitive F.blockPerm.range (Fin 8)]
    (hU : IsPGroup 2 U) (hsq : ∀ g : U, (F.blockPerm g)^2 = 1)
    (hrank : 6 ≤ Group.rank U) (N : Subgroup U) [N.Normal]
    (hnonab : ¬ ∀ x y : U ⧸ N, x*y = y*x) :
    ∃ V : Subgroup (U ⧸ N), V.Normal ∧
      commutatorLog V + (5/4 : ℝ)*centralizerLog V ≤ 8 ∧ centralizerLog V ≤ 4 := by
  let : Group.IsNilpotent U := hU.isNilpotent
  let f := F.blockPerm.rangeRestrict
  have hf := F.blockPerm.rangeRestrict_surjective
  have hfker : f.ker = F.blockKernel := F.blockPerm.ker_rangeRestrict
  have htop := F.card_top_eq_eight_of_elementary hsq
  have hsum := normalGenerationNumber_le_inf_ker_add_map f hf (⊤ : Subgroup U)
  rw [normalGenerationNumber_top_eq_rank,top_inf_eq,hfker,Subgroup.map_top_of_surjective f hf] at hsum
  have htopGen : normalGenerationNumber (⊤ : Subgroup F.blockPerm.range) ≤ 3 := by
    apply normalGen_le_of_binary_card_le_pow (hU.of_surjective f hf)
    rw [Subgroup.card_top,htop]
    decide
  have hkGen := F.normalGen_le_three_of_elementary_eight_top regular_three_seeds hsq
    F.blockKernel le_rfl
  have hkRank : normalGenerationNumber F.blockKernel = 3 := by omega
  have hrankEq : Group.rank U = 6 := by omega
  have ht (t : F.blockPerm.range) : t^2 = 1 := by
    obtain ⟨u,rfl⟩ := hf t
    exact Subtype.ext (hsq u)
  obtain ⟨e,c,hc,he⟩ := elementaryEight_xor_chart (0 : Fin 8) (by simp) ht
  let E := elementaryEightLabelMap e
  let B := (F.normalSpace F.blockKernel le_rfl).map E.toLinearMap
  let A := relativeBurnsideDenominator F.blockKernel
  have hAker : A ≤ F.blockKernel := relativeBurnsideDenominator_le _
  have hcardChart (M : Subgroup U) (hM : M ≤ F.blockKernel) :
      Nat.card ((F.normalSpace M hM).map E.toLinearMap) = Nat.card M := by
    exact (Nat.card_congr (E.submoduleMap (F.normalSpace M hM)).toEquiv).symm.trans
      (F.card_normalSpace_eq M hM)
  have hAug : (F.normalSpace A hAker).map E.toLinearMap = augmentation B := by
    rw [F.normalSpace_relativeDenominator_eq_augmentation F.blockKernel le_rfl]
    exact elementaryEightLabelMap_augmentation e c hc he _
  have hStable : Stable B := elementaryEightLabelMap_stable e c hc he
    (F.normalSpace_stable F.blockKernel le_rfl)
  have hAidx : A.relIndex F.blockKernel = 8 := by
    rw [relativeBurnside_relIndex_eq_pow_normalGen hU F.blockKernel,hkRank]
    decide
  have hkCard := A.relIndex_mul_card (K := F.blockKernel)
  rw [hAidx,inf_eq_left.mpr hAker] at hkCard
  have hhead : Nat.card B = 8 * Nat.card (augmentation B) := by
    rw [hcardChart F.blockKernel le_rfl,← hAug,hcardChart A hAker]
    exact hkCard.symm
  obtain ⟨i,hi,hB⟩ := head_three_rows B hStable hhead
  have hUCard := Subgroup.card_ker_mul_card_range F.blockPerm
  rw [htop,← hcardChart F.blockKernel le_rfl] at hUCard
  change Nat.card B * 8 = Nat.card U at hUCard
  have hdegree : Nat.card X = 16 := by
    rw [← Nat.card_congr F.coordinateEquiv,Nat.card_prod,Nat.card_fin,Nat.card_zmod]
  rcases hi with rfl | rfl
  · have hBcard := card_mask_matches hB
    rw [regular_row27_mask_card] at hBcard
    rw [← hBcard] at hUCard
    have hQ : ¬ IsMulCommutative (U ⧸ N) := by
      intro h
      let : IsMulCommutative (U ⧸ N) := h
      exact hnonab mul_comm'
    exact exists_commutatorLog_add_mul_centralizerLog_le hdegree hU hUCard.ge
      (by omega) N hQ le_rfl
  · have hBcard := card_mask_matches hB
    rw [regular_row45_mask_card] at hBcard
    rw [← hBcard] at hUCard
    have hAcard : Nat.card A = 16 := by
      rw [← hcardChart A hAker,hAug]
      have hSize := hhead
      rw [← hBcard] at hSize
      omega
    let D := relativeBurnsideDenominator (⊤ : Subgroup U)
    have hDidx : D.index = 64 := by
      rw [← Subgroup.relIndex_top_right,relativeBurnside_relIndex_eq_pow_normalGen hU,
        normalGenerationNumber_top_eq_rank,hrankEq]
      decide
    have hDcard : Nat.card D = 16 := by
      have h := D.card_mul_index
      rw [hDidx,← hUCard] at h
      omega
    have hCommD : commutator U ≤ D := by
      rw [commutator_def]
      exact commutator_le_relativeBurnsideDenominator ⊤ ⊤
    have hAC : A = commutator U := Subgroup.eq_of_le_of_card_ge
      (F.kernel_denominator_le_commutator) ((Subgroup.card_le_of_le hCommD).trans_eq
        (hDcard.trans hAcard.symm))
    let L := N ⊓ commutator U
    let : L.Normal := inferInstanceAs (N ⊓ commutator U).Normal
    have hLA : L ≤ A := by rw [hAC]; exact inf_le_right
    have hLker : L ≤ F.blockKernel := hLA.trans hAker
    let C := (F.normalSpace L hLker).map E.toLinearMap
    have hCL : Stable C := elementaryEightLabelMap_stable e c hc he (F.normalSpace_stable L hLker)
    have hCA : C ≤ augmentation B := by
      rw [← hAug]
      exact Submodule.map_mono (F.normalSpace_mono hLker hAker hLA)
    have hProper : C ≠ augmentation B := by
      intro h
      have heq : F.normalSpace L hLker = F.normalSpace A hAker :=
        Submodule.map_injective_of_injective (f := E.toLinearMap) E.injective (h.trans hAug.symm)
      have hAL := F.le_of_normalSpace_le hAker hLker heq.ge
      have hDle : commutator U ≤ N := by rw [← hAC]; exact hAL.trans inf_le_left
      let : IsMulCommutative (U ⧸ N) :=
        Subgroup.Normal.quotient_commutative_iff_commutator_le.mpr hDle
      exact hnonab mul_comm'
    have hCapacity := regular_row45_center_capacity hB hhead hCL hCA hProper
    have hCenter := F.elementaryEight_quotient_center_card_mul_le e c hc he L hLker
    change Nat.card (Subgroup.center (U ⧸ L)) * Nat.card C ≤
      Nat.card (centerActors B C) * Nat.card (centerFixed B C) at hCenter
    let : Finite Word := Finite.of_injective BitVec.toFin (fun _ _ h =>
      BitVec.eq_of_toNat_eq (congrArg Fin.val h))
    let : Finite V := Finite.of_injective encode (Function.LeftInverse.injective decode_encode)
    have hzL : Nat.card (Subgroup.center (U ⧸ L)) ≤ 8 :=
      Nat.le_of_mul_le_mul_right (hCenter.trans hCapacity) Nat.card_pos
    have hz := (card_center_quotient_le_card_center_quotient_inf_commutator N).trans hzL
    have hd : Nat.card (commutator (U ⧸ N)) ≤ 16 := by
      let q := QuotientGroup.mk' N
      rw [← map_commutator_of_surjective (QuotientGroup.mk'_surjective N)]
      exact (Nat.card_le_card_of_surjective (q.subgroupMap (commutator U))
        (q.subgroupMap_surjective (commutator U))).trans_eq (hAC ▸ hAcard)
    exact exists_normal_subgroup_log_bound_of_card_center_le_eight hd hz

end CyclicBlockCoordinates

end Erdos1162
end M306

section M310
open Equiv MulAction

namespace Erdos1162.BinaryNormalF

def HasUnitWitness {G : Type*} [Group G] (N : Subgroup G) [N.Normal]
    [Finite (G ⧸ N)] : Prop :=
  ∃ V : Subgroup (G ⧸ N), V.Normal ∧
    commutatorLog V + centralizerLog V ≤ 16 ∧ centralizerLog V ≤ 8

def ElementaryRankNineUnitWitness : Prop :=
  ∀ (G : Subgroup (Perm (Fin 32))), IsPGroup 2 G → IsPretransitive G (Fin 32) →
    Group.rank G = 9 →
    ∀ (C : CyclicBlockCoordinates G 2 (Fin 16)),
      IsPretransitive C.blockPerm.range (Fin 16) →
      (∀ u : G, C.blockPerm u ^ 2 = 1) →
      ∀ (N : Subgroup G) [N.Normal], N ≤ commutator G →
        (¬ ∀ a b : G ⧸ N, a * b = b * a) → HasUnitWitness N

def RankNineUnitWitness (h t : ℕ) : Prop :=
  ∀ (G : Subgroup (Perm (Fin 32))), IsPGroup 2 G → IsPretransitive G (Fin 32) →
    Group.rank G = 9 →
    ∀ (C : CyclicBlockCoordinates G 2 (Fin 16)),
      IsPretransitive C.blockPerm.range (Fin 16) →
      normalGenerationNumber C.blockKernel = h → Group.rank C.blockPerm.range = t →
      ∀ (N : Subgroup G) [N.Normal], N ≤ commutator G →
        (¬ ∀ a b : G ⧸ N, a * b = b * a) → HasUnitWitness N

theorem hasUnitWitness_of_rank_nine
    (helem : ElementaryRankNineUnitWitness) (h₄₆ : RankNineUnitWitness 4 6)
    (h₃₆ : RankNineUnitWitness 3 6) (h₄₅ : RankNineUnitWitness 4 5)
    (G : Subgroup (Perm (Fin 32))) (hG : IsPGroup 2 G) (htrans : IsPretransitive G (Fin 32))
    (hrank : Group.rank G = 9) (N : Subgroup G) [N.Normal] (hN : N ≤ commutator G)
    (hnonab : ¬ ∀ a b : G ⧸ N, a * b = b * a) : HasUnitWitness N := by
  by_contra hwitness
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨C, hC, hB⟩ := exists_cyclicBlockCoordinates_of_isPGroup
    (by norm_num [Nat.card_fin]) htrans hG (Fin 16) (by norm_num [Nat.card_fin])
  have hsq : ¬ ∀ u : G, C.blockPerm u ^ 2 = 1 :=
    fun he => hwitness (helem G hG htrans hrank C hC he N hN hnonab)
  have hnot₄₆ : ¬ (normalGenerationNumber C.blockKernel = 4 ∧ Group.rank C.blockPerm.range = 6) :=
    fun ⟨hh, ht⟩ => hwitness (h₄₆ G hG htrans hrank C hC hh ht N hN hnonab)
  have hnot₃₆ : ¬ (normalGenerationNumber C.blockKernel = 3 ∧ Group.rank C.blockPerm.range = 6) :=
    fun ⟨hh, ht⟩ => hwitness (h₃₆ G hG htrans hrank C hC hh ht N hN hnonab)
  have hnot₄₅ : ¬ (normalGenerationNumber C.blockKernel = 4 ∧ Group.rank C.blockPerm.range = 5) :=
    fun ⟨hh, ht⟩ => hwitness (h₄₅ G hG htrans hrank C hC hh ht N hN hnonab)
  let : Group.IsNilpotent G := hG.isNilpotent
  let : Group.IsNilpotent C.blockPerm.range := hB.isNilpotent
  have hker : normalGenerationNumber C.blockKernel ≤ 4 := by
    simpa only [Nat.card_fin] using C.normalGenerationNumber_le_card_div_four hG hC hsq
      (le_rfl : C.blockKernel ≤ C.blockKernel)
  have himage : Group.rank C.blockPerm.range ≤ 6 := by
    simpa only [normalGenerationNumber_top_eq_rank, Nat.card_fin] using
      normalGenerationNumber_le_card_div_four_add_two hB hC ⊤
  have hsum : 9 ≤ normalGenerationNumber C.blockKernel + Group.rank C.blockPerm.range := by
    simpa only [top_inf_eq, MonoidHom.ker_rangeRestrict,
      Subgroup.map_top_of_surjective _ C.blockPerm.rangeRestrict_surjective,
      normalGenerationNumber_top_eq_rank, hrank] using
      normalGenerationNumber_le_inf_ker_add_map C.blockPerm.rangeRestrict
        C.blockPerm.rangeRestrict_surjective (⊤ : Subgroup G)
  omega

theorem hasUnitWitness_of_excess_one
    (helem : ElementaryRankNineUnitWitness) (h₄₆ : RankNineUnitWitness 4 6)
    (h₃₆ : RankNineUnitWitness 3 6) (h₄₅ : RankNineUnitWitness 4 5)
    (hclass : ExcessClassificationAtDegree 32)
    (G : Subgroup (Perm (Fin 32))) (hG : IsPGroup 2 G) (htrans : IsPretransitive G (Fin 32))
    (hexcess : HasExcess G 32 1) (N : Subgroup G) [N.Normal]
    (hrank : Group.rank (G ⧸ N) = Group.rank G)
    (hnonab : ¬ ∀ a b : G ⧸ N, a * b = b * a) : HasUnitWitness N := by
  let : Group.IsNilpotent G := hG.isNilpotent
  obtain ⟨V, hV, hVgen⟩ := hexcess.1
  have hVlarge : (32 : ℝ) / 4 < normalGenerationNumber V := by
    rw [hVgen]
    norm_num
  obtain ⟨i, _, hi, _, honly, _⟩ :=
    hclass G hG (fun x y => htrans.exists_smul_eq x y) ⟨V, hV, hVlarge⟩
  have honly := honly (hi.unique hexcess)
  have htop := honly V hV hVlarge
  have hGrank : Group.rank G = 9 := by
    rw [htop, normalGenerationNumber_top_eq_rank] at hVgen
    norm_num at hVgen
    exact_mod_cast hVgen
  have hN := le_commutator_of_excess_one_rank_eq hG hexcess honly N hrank
  exact hasUnitWitness_of_rank_nine helem h₄₆ h₃₆ h₄₅ G hG htrans hGrank N hN hnonab

end Erdos1162.BinaryNormalF
end M310

section M323
open Equiv

namespace Erdos1162

namespace ExtraspecialBinaryModule

open BinaryPermutationGeneration ExtraspecialBlock

private abbrev p323_V := Fin 8 → ZMod 2
private noncomputable abbrev p323_dim (M : Submodule (ZMod 2) p323_V) := Module.finrank (ZMod 2) M

private def rowDim (j : Fin 15) : ℕ := (moduleBasis j).length

private def rowAugDim (j : Fin 15) : ℕ := (augmentationBasis j).length

private theorem p323_codedSpan_length (L : List (BitVec 8)) :
    (codedSpan L).length = 2^L.length := by
  induction L with
  | nil => rfl
  | cons a t ih =>
    change (codedSpan t ++ (codedSpan t).map (a ^^^ ·)).length = 2^(t.length+1)
    rw [List.length_append,List.length_map,ih,pow_succ]
    omega

private theorem p323_finrank_of_codes (M : Submodule (ZMod 2) p323_V) (L : List (BitVec 8))
    (hL : (codedSpan L).Nodup) (hM : ∀ a, vector a ∈ M ↔ a ∈ codedSpan L) :
    p323_dim M = L.length := by
  have h := card_of_codedSpan M L hL hM
  rw [Module.natCard_eq_pow_finrank (K := ZMod 2),Nat.card_zmod,p323_codedSpan_length] at h
  exact (Nat.pow_right_injective (by decide : 1 < (2 : ℕ))) h

private theorem finrank_matches_row (M : Submodule (ZMod 2) p323_V) (i : Fin 15)
    (hM : ∀ a, vector a ∈ M ↔ inMask (moduleMask i) a = true) :
    p323_dim M = rowDim i ∧ p323_dim (binaryAugmentation finBlock M) = rowAugDim i := by
  obtain ⟨hn,hna⟩ := axis_codedSpan_nodup i
  refine ⟨p323_finrank_of_codes M _ hn (fun a => (hM a).trans (inMask_span a _)),?_⟩
  apply p323_finrank_of_codes _ _ hna
  intro a
  rw [augmentation_eq_submoduleOfCodes M i hM,mem_submoduleOfCodes]

private theorem row_head_le_two (i : Fin 15) : rowDim i ≤ rowAugDim i+2 := by
  revert i
  decide +kernel

private def headTwoIndex (i : Fin 3) : Fin 15 := ![5,9,13] i

private theorem headTwoIndex_complete (i : Fin 15) (hi : rowDim i = rowAugDim i+2) :
    ∃ j, headTwoIndex j = i := by
  revert i
  decide +kernel

private def productsInAugmentation (j s l : Fin 15) : Bool :=
  (moduleBasis j).all fun a => (moduleBasis s).all fun b =>
    inMask (augmentationMask l) (a &&& b)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1500000 in
private theorem joint_dimension_check (j : Fin 15) (s l : Fin 3)
    (hp : productsInAugmentation j (headTwoIndex s) (headTwoIndex l) = true) :
    rowDim j ≤ 4 ∧ rowDim j + rowDim (headTwoIndex s) + rowDim (headTwoIndex l) ≤ 14 ∧
    (rowAugDim j + 2 ≤ rowDim j →
      rowDim j = 3 ∧ rowDim (headTwoIndex s) + rowDim (headTwoIndex l) ≤ 10) := by
  revert j s l
  decide +kernel

theorem joint_dimension_of_four_head
    (J S L D : Submodule (ZMod 2) (Fin 8 → ZMod 2))
    (hJ : Stable finBlock J) (hS : Stable finBlock S) (hL : Stable finBlock L)
    (hAug : binaryAugmentation finBlock L ≤ D)
    (hProd : ∀ a ∈ J, ∀ b ∈ S, a*b ∈ D)
    (hFour : 4 + Module.finrank (ZMod 2) (binaryAugmentation finBlock S) + Module.finrank (ZMod 2) D ≤ Module.finrank (ZMod 2) S + Module.finrank (ZMod 2) L) :
    Module.finrank (ZMod 2) J ≤ 4 ∧ Module.finrank (ZMod 2) J + Module.finrank (ZMod 2) S + Module.finrank (ZMod 2) L ≤ 14 ∧
      (Module.finrank (ZMod 2) (binaryAugmentation finBlock J) + 2 ≤ Module.finrank (ZMod 2) J →
        Module.finrank (ZMod 2) J = 3 ∧ Module.finrank (ZMod 2) S + Module.finrank (ZMod 2) L ≤ 10) := by
  obtain ⟨j,hj⟩ := exists_moduleMask J hJ
  obtain ⟨s,hs⟩ := exists_moduleMask S hS
  obtain ⟨l,hl⟩ := exists_moduleMask L hL
  obtain ⟨hj₀,hj₁⟩ := finrank_matches_row J j hj
  obtain ⟨hs₀,hs₁⟩ := finrank_matches_row S s hs
  obtain ⟨hl₀,hl₁⟩ := finrank_matches_row L l hl
  have hdim := Submodule.finrank_mono hAug
  change 4 + p323_dim (binaryAugmentation finBlock S) + p323_dim D ≤ p323_dim S + p323_dim L at hFour
  change p323_dim (binaryAugmentation finBlock L) ≤ p323_dim D at hdim
  rw [hs₀,hs₁,hl₀] at hFour
  rw [hl₁] at hdim
  have hSle := row_head_le_two s
  have hLle := row_head_le_two l
  obtain ⟨p,hp⟩ := headTwoIndex_complete s (by omega)
  obtain ⟨q,hq⟩ := headTwoIndex_complete l (by omega)
  have hD : binaryAugmentation finBlock L = D :=
    Submodule.eq_of_le_of_finrank_eq hAug (by
      change p323_dim (binaryAugmentation finBlock L) = p323_dim D
      rw [hl₁]
      omega)
  have htest : productsInAugmentation j s l = true := by
    apply List.all_eq_true.mpr
    intro a ha
    apply List.all_eq_true.mpr
    intro b hb
    have haJ := (hj a).mpr ((inMask_span _ _).mpr (basis_mem_codedSpan ha))
    have hbS := (hs b).mpr ((inMask_span _ _).mpr (basis_mem_codedSpan hb))
    have hmem : vector (a &&& b) ∈ binaryAugmentation finBlock L := by
      rw [vector_and,hD]
      exact hProd _ haJ _ hbS
    rw [augmentation_eq_submoduleOfCodes L l hl,mem_submoduleOfCodes] at hmem
    exact (inMask_span _ _).mpr hmem
  change p323_dim J ≤ 4 ∧ p323_dim J + p323_dim S + p323_dim L ≤ 14 ∧
    (p323_dim (binaryAugmentation finBlock J) + 2 ≤ p323_dim J → p323_dim J = 3 ∧ p323_dim S + p323_dim L ≤ 10)
  rw [hj₀,hj₁,hs₀,hl₀,← hp,← hq]
  exact joint_dimension_check j p q (by rwa [hp,hq])

end ExtraspecialBinaryModule

namespace CyclicBlockCoordinates

open BinaryPermutationGeneration ExtraspecialBinaryModule ExtraspecialBlock

variable {X : Type} [Finite X] {U : Subgroup (Perm X)} (F : CyclicBlockCoordinates U 2 (Fin 16))

private theorem stable_finBlock_of_le {T : Subgroup (Perm (Fin 8))}
    (hT : finBlock ≤ T) {M : Submodule (ZMod 2) (Fin 8 → ZMod 2)} (hM : Stable T M) :
    Stable finBlock M :=
  fun g v hv => hM ⟨g.val,hT g.property⟩ v hv

private theorem augmentation_finBlock_le_of_le {T : Subgroup (Perm (Fin 8))}
    (hT : finBlock ≤ T) (M : Submodule (ZMod 2) (Fin 8 → ZMod 2)) :
    binaryAugmentation finBlock M ≤ binaryAugmentation T M := by
  apply Submodule.span_le.mpr
  rintro _ ⟨⟨g,v⟩,rfl⟩
  exact Submodule.subset_span ⟨⟨⟨g.val,hT g.property⟩,v⟩,rfl⟩

theorem joint_kernel_dimension_of_extraspecial_inner_subgroup
    (E : CyclicBlockCoordinates F.blockPerm.range 2 (Fin 8))
    (hU : IsPGroup 2 U) (hT : finBlock ≤ E.blockPerm.range)
    (hwide : 4 ≤ normalGenerationNumber F.blockKernel) :
    let j := Module.finrank (ZMod 2) (E.normalSpace E.blockKernel le_rfl)
    let w := Module.finrank (ZMod 2) (F.normalSpace F.blockKernel le_rfl)
    j ≤ 4 ∧ j+w ≤ 14 ∧
      (2 ≤ normalGenerationNumber E.blockKernel → j = 3 ∧ w ≤ 10) := by
  let W := F.normalSpace F.blockKernel le_rfl
  let J := E.normalSpace E.blockKernel le_rfl
  let S := E.pairSumLayer W
  let L := E.pairConstantLayer W
  let D := E.pairConstantLayer (binaryAugmentation F.blockPerm.range W)
  have hW : Stable F.blockPerm.range W := F.normalSpace_stable _ _
  have hJ : Stable finBlock J := stable_finBlock_of_le hT (E.normalSpace_stable _ _)
  have hS : Stable finBlock S := stable_finBlock_of_le hT (E.pairSumLayer_stable hW)
  have hL : Stable finBlock L := stable_finBlock_of_le hT (E.pairConstantLayer_stable hW)
  have hAug : binaryAugmentation finBlock L ≤ D :=
    (augmentation_finBlock_le_of_le hT L).trans (E.augmentation_pairConstantLayer_le W)
  have hProd (a) (ha : a ∈ J) (b) (hb : b ∈ S) : a*b ∈ D :=
    E.pair_product_mem_constant_augmentation W ha hb
  have hExact := F.normalGen_add_pair_augmentation_finrank E hU F.blockKernel le_rfl
  have hSdim := Submodule.finrank_mono (augmentation_finBlock_le_of_le hT S)
  obtain ⟨hj,hdim,hsmall⟩ := joint_dimension_of_four_head J S L D hJ hS hL hAug hProd (by
    change normalGenerationNumber F.blockKernel + Module.finrank (ZMod 2) (binaryAugmentation E.blockPerm.range S) +
      Module.finrank (ZMod 2) D = Module.finrank (ZMod 2) S + Module.finrank (ZMod 2) L at hExact
    omega)
  change Module.finrank (ZMod 2) J ≤ 4 ∧
    Module.finrank (ZMod 2) J + Module.finrank (ZMod 2) W ≤ 14 ∧ _
  have hWdim := E.finrank_eq_pairSumLayer_add_pairConstantLayer W
  change Module.finrank (ZMod 2) W = Module.finrank (ZMod 2) S + Module.finrank (ZMod 2) L at hWdim
  rw [hWdim]
  refine ⟨hj,by omega,fun h => hsmall ?_⟩
  have hInner := F.blockPerm.rangeRestrict_surjective
  have hJdim := E.normalGen_add_finrank_augmentation
    (hU.of_surjective F.blockPerm.rangeRestrict hInner) E.blockKernel le_rfl
  have hAugJ := Submodule.finrank_mono (augmentation_finBlock_le_of_le hT J)
  change normalGenerationNumber E.blockKernel + Module.finrank (ZMod 2) (binaryAugmentation E.blockPerm.range J) =
    Module.finrank (ZMod 2) J at hJdim
  omega

end CyclicBlockCoordinates

end Erdos1162
end M323

section M326
open Equiv MulAction
open scoped BigOperators

namespace Erdos1162.BinaryPermutationGeneration

private abbrev p326_V := Fin 8 → ZMod 2

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

private theorem sum_eq_zero_of_proper_stable {G : Type} [Group G] [MulAction G (Fin 8)]
    [IsPretransitive G (Fin 8)] (hG : IsPGroup 2 G) {P : Submodule (ZMod 2) p326_V}
    (hP : Stable G P) (hproper : P ≠ ⊤) (v : p326_V) (hv : v ∈ P) :
    (∑ i, v i) = 0 := by
  classical
  let D := P.dualAnnihilator
  let : Finite (Module.Dual (ZMod 2) p326_V) := Module.finite_of_finite (ZMod 2)
  have hd : D ≠ ⊥ := by
    intro he
    have hdual := Subspace.finrank_add_finrank_dualAnnihilator_eq P
    have hlt := Submodule.finrank_lt hproper
    change Module.finrank (ZMod 2) P + Module.finrank (ZMod 2) D =
      Module.finrank (ZMod 2) p326_V at hdual
    rw [he,finrank_bot,add_zero] at hdual
    omega
  let : Nontrivial D := Submodule.nontrivial_iff_ne_bot.mpr hd
  let action (g : G) : D →ₗ[ZMod 2] D :=
    { toFun := fun f => ⟨f.val.comp (shift g⁻¹),
        (Submodule.mem_dualAnnihilator _).mpr fun x hx =>
          (Submodule.mem_dualAnnihilator _).mp f.property _ (hP _ _ hx)⟩
      map_add' := by intro f l; apply Subtype.ext; ext x; rfl
      map_smul' := by intro a f; apply Subtype.ext; ext x; rfl }
  let ρ : Representation (ZMod 2) G D :=
    { toFun := action
      map_one' := by
        apply LinearMap.ext
        intro f
        apply Subtype.ext
        apply LinearMap.ext
        intro x
        change f.val (shift (1 : G)⁻¹ x) = f.val x
        have he : shift (1 : G)⁻¹ x = x := by ext j; simp
        rw [he]
      map_mul' := by
        intro g h
        apply LinearMap.ext
        intro f
        apply Subtype.ext
        apply LinearMap.ext
        intro x
        change f.val (shift (g*h)⁻¹ x) = f.val (shift h⁻¹ (shift g⁻¹ x))
        apply congrArg f.val
        funext j
        simp only [shift_apply,inv_inv,mul_smul] }
  obtain ⟨f,hf,hfixed⟩ := exists_ne_zero_forall_apply_eq_self_of_isPGroup (V := D) hG ρ
  have hinv (g : G) (x : p326_V) : f.val (shift g x) = f.val x := by
    have he := congrArg Subtype.val (hfixed g⁻¹)
    change f.val.comp (shift (g⁻¹)⁻¹) = f.val at he
    rw [inv_inv] at he
    exact LinearMap.congr_fun he x
  let δ (i : Fin 8) : p326_V := Pi.single i 1
  have hcoeff (j : Fin 8) : f.val (δ j) = f.val (δ 0) := by
    obtain ⟨g,hg⟩ := MulAction.exists_smul_eq G (0 : Fin 8) j
    have he : shift g (δ 0) = δ j := by
      ext i
      simp only [δ,shift_apply,Pi.single_apply,inv_smul_eq_iff,hg]
    rw [← he,hinv]
  have hform (x : p326_V) : f.val x = (∑ i, x i) * f.val (δ 0) := by
    calc
      _ = ∑ i, f.val (x i • δ i) :=
        (congrArg f.val (pi_eq_sum_univ' x)).trans (map_sum f.val _ _)
      _ = _ := by simp only [map_smul,hcoeff,smul_eq_mul,Finset.sum_mul]
  have hn : f.val (δ 0) ≠ 0 := by
    intro he
    apply hf
    apply Subtype.ext
    apply LinearMap.ext
    intro x
    change f.val x = 0
    rw [hform,he,mul_zero]
  have hzero := (Submodule.mem_dualAnnihilator _).mp f.property v hv
  rw [hform] at hzero
  exact (mul_eq_zero.mp hzero).resolve_right hn

theorem pointwise_product_span_top_of_finrank_sum {G : Type} [Group G] [MulAction G (Fin 8)]
    [IsPretransitive G (Fin 8)] (hG : IsPGroup 2 G)
    {J S : Submodule (ZMod 2) (Fin 8 → ZMod 2)}
    (hJ : Stable G J) (hS : Stable G S)
    (hdim : 8 < Module.finrank (ZMod 2) J + Module.finrank (ZMod 2) S) :
    Submodule.span (ZMod 2) {q | ∃ k ∈ J, ∃ s ∈ S, q = k*s} = ⊤ := by
  let P := Submodule.span (ZMod 2) {q | ∃ k ∈ J, ∃ s ∈ S, q = k*s}
  change P = ⊤
  by_contra hp
  have hs : Stable G P := by
    intro g
    have hle : P ≤ P.comap (shift g) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨k,hk,s,hs,rfl⟩
      change shift g (k*s) ∈ P
      exact Submodule.subset_span ⟨_,hJ g k hk,_,hS g s hs,rfl⟩
    exact fun _ hx => hle hx
  let dot : p326_V →ₗ[ZMod 2] Module.Dual (ZMod 2) p326_V := dotProductBilin (ZMod 2) (ZMod 2)
  let f : J →ₗ[ZMod 2] S.dualAnnihilator :=
    (dot.comp J.subtype).codRestrict S.dualAnnihilator (by
      intro k
      apply (Submodule.mem_dualAnnihilator _).mpr
      intro s hs'
      change dotProduct k.val s = 0
      exact sum_eq_zero_of_proper_stable hG hs hp _ (Submodule.subset_span
        ⟨k.val,k.property,s,hs',rfl⟩))
  have hinj : Function.Injective f := by
    intro k l he
    apply Subtype.ext
    apply dotProduct_eq
    intro x
    exact LinearMap.congr_fun (congrArg Subtype.val he) x
  have hle := f.finrank_le_finrank_of_injective hinj
  have htotal := Subspace.finrank_add_finrank_dualAnnihilator_eq S
  change Module.finrank (ZMod 2) S + Module.finrank (ZMod 2) S.dualAnnihilator =
    Module.finrank (ZMod 2) p326_V at htotal
  have h8 : Module.finrank (ZMod 2) p326_V = 8 := by simp [p326_V]
  rw [h8] at htotal
  omega

theorem generated_of_finrank_eight {G : Type} [Group G] [MulAction G (Fin 8)]
    (M : Submodule (ZMod 2) (Fin 8 → ZMod 2)) (hM : Stable G M) :
    Generated G M (Module.finrank (ZMod 2) M) := by
  classical
  let b := Module.finBasis (ZMod 2) M
  let P := Submodule.span (ZMod 2) (Set.range fun gi : G × Fin (Module.finrank (ZMod 2) M) =>
    shift gi.1 (b gi.2).val)
  refine ⟨b,le_antisymm (Submodule.span_le.mpr ?_) ?_⟩
  · rintro _ ⟨⟨g,i⟩,rfl⟩
    exact hM g _ (b i).property
  · have hspan : Submodule.span (ZMod 2) (Set.range fun i => (b i).val) = M := by
      rw [show (fun i => (b i).val) = M.subtype ∘ b from rfl,Set.range_comp,
        ← Submodule.map_span,b.span_eq,Submodule.map_top,Submodule.range_subtype]
    have hle : Submodule.span (ZMod 2) (Set.range fun i => (b i).val) ≤ P := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      exact Submodule.subset_span ⟨((1 : G),i),by ext j; simp⟩
    change M ≤ P
    exact hspan.ge.trans hle

theorem generated_full_eight_one {G : Type} [Group G] [MulAction G (Fin 8)]
    [IsPretransitive G (Fin 8)] :
    Generated G (⊤ : Submodule (ZMod 2) (Fin 8 → ZMod 2)) 1 := by
  let a : Fin 1 → (⊤ : Submodule (ZMod 2) p326_V) :=
    fun _ => ⟨Pi.single (0 : Fin 8) 1,Submodule.mem_top⟩
  let P := Submodule.span (ZMod 2) (Set.range fun gi : G × Fin 1 => shift gi.1 (a gi.2).val)
  refine ⟨a,top_unique ?_⟩
  have hd (i : Fin 8) : (Pi.single i 1 : p326_V) ∈ P := by
    obtain ⟨g,hg⟩ := MulAction.exists_smul_eq G (0 : Fin 8) i
    apply Submodule.subset_span
    refine ⟨(g,0),?_⟩
    funext j
    simp only [a,shift_apply,Pi.single_apply,inv_smul_eq_iff,hg]
  intro v _
  rw [pi_eq_sum_univ' v]
  exact P.sum_mem fun i _ => P.smul_mem _ (hd i)

end Erdos1162.BinaryPermutationGeneration

namespace Erdos1162.CyclicBlockCoordinates

open BinaryPermutationGeneration

variable {X I : Type} [Finite I] {U : Subgroup (Perm X)}
  (F : CyclicBlockCoordinates U 2 I) (E : CyclicBlockCoordinates F.blockPerm.range 2 (Fin 8))
  [IsPretransitive E.blockPerm.range (Fin 8)]

theorem small_inner_wide_layer_dimensions (hH : IsPGroup 2 E.blockPerm.range)
    (hwide : 4 ≤ normalGenerationNumber F.blockKernel) {c : ℕ} (hc : c < 4)
    (hcap : ∀ M : Submodule (ZMod 2) (Fin 8 → ZMod 2),
      Stable E.blockPerm.range M → Generated E.blockPerm.range M c) :
    let J := E.normalSpace E.blockKernel le_rfl
    let W := F.normalSpace F.blockKernel le_rfl
    Module.finrank (ZMod 2) J + 4 ≤ 8 + c ∧
      Module.finrank (ZMod 2) J + Module.finrank (ZMod 2) W ≤ 16 ∧
      (c ≤ 2 → Module.finrank (ZMod 2) J + Module.finrank (ZMod 2) W ≤ 15) := by
  let J := E.normalSpace E.blockKernel le_rfl
  let W := F.normalSpace F.blockKernel le_rfl
  let S := E.pairSumLayer W
  let L := E.pairConstantLayer W
  have hJ : Stable E.blockPerm.range J := E.normalSpace_stable E.blockKernel le_rfl
  have hW : Stable F.blockPerm.range W := F.normalSpace_stable F.blockKernel le_rfl
  have hS : Stable E.blockPerm.range S := E.pairSumLayer_stable hW
  have hL : Stable E.blockPerm.range L := E.pairConstantLayer_stable hW
  have hgenS := hcap S hS
  have hgenL := hcap L hL
  have hsDim : 4 ≤ Module.finrank (ZMod 2) S + c := hwide.trans <|
    F.normalGen_le_of_top_module_seeds F.blockKernel le_rfl <|
      E.generated_of_pair_layers W hW (generated_of_finrank_eight S hS) hgenL
  have hdim : Module.finrank (ZMod 2) J + Module.finrank (ZMod 2) S ≤ 8 := by
    by_contra! h
    have hp : Submodule.span (ZMod 2) (E.pairProducts W) = ⊤ :=
      pointwise_product_span_top_of_finrank_sum hH hJ hS h
    have hgen := E.generated_of_pair_layers_with_products W hW (a := c) (b := 0)
      hgenS ⟨Fin.elim0,(show L ≤ Submodule.span (ZMod 2) (E.pairProducts W) from hp.symm ▸ le_top).trans
        le_sup_right⟩
    have hsmall := F.normalGen_le_of_top_module_seeds F.blockKernel le_rfl
      (by simpa only [Nat.add_zero] using hgen : Generated F.blockPerm.range W c)
    omega
  have hWdim := E.finrank_eq_pairSumLayer_add_pairConstantLayer W
  change Module.finrank (ZMod 2) W = Module.finrank (ZMod 2) S +
    Module.finrank (ZMod 2) L at hWdim
  change Module.finrank (ZMod 2) J + 4 ≤ 8 + c ∧
    Module.finrank (ZMod 2) J + Module.finrank (ZMod 2) W ≤ 16 ∧
    (c ≤ 2 → Module.finrank (ZMod 2) J + Module.finrank (ZMod 2) W ≤ 15)
  have h8 : Module.finrank (ZMod 2) (Fin 8 → ZMod 2) = 8 := by simp
  have hLdim := Submodule.finrank_le L
  rw [h8] at hLdim
  refine ⟨by omega,by omega,?_⟩
  intro hc'
  have hproper : L ≠ ⊤ := by
    intro h
    have hgen : Generated E.blockPerm.range L 1 := h.symm ▸ generated_full_eight_one
    have hsmall := F.normalGen_le_of_top_module_seeds F.blockKernel le_rfl
      (E.generated_of_pair_layers W hW hgenS hgen)
    omega
  have hLt := Submodule.finrank_lt hproper
  rw [h8] at hLt
  omega

theorem small_inner_wide_cards [Finite X] (hH : IsPGroup 2 E.blockPerm.range)
    (hwide : 4 ≤ normalGenerationNumber F.blockKernel) {c : ℕ} (hc : c < 4)
    (hcap : ∀ M : Submodule (ZMod 2) (Fin 8 → ZMod 2),
      Stable E.blockPerm.range M → Generated E.blockPerm.range M c) :
    Nat.card F.blockPerm.range ≤ 2^(4+c) * Nat.card E.blockPerm.range ∧
      Nat.card U ≤ 2^16 * Nat.card E.blockPerm.range ∧
      (c ≤ 2 → Nat.card U ≤ 2^15 * Nat.card E.blockPerm.range) := by
  let J := E.normalSpace E.blockKernel le_rfl
  let W := F.normalSpace F.blockKernel le_rfl
  rcases F.small_inner_wide_layer_dimensions E hH hwide hc hcap with ⟨hj,hjoint,hstrict⟩
  change Module.finrank (ZMod 2) J + 4 ≤ 8+c at hj
  change Module.finrank (ZMod 2) J + Module.finrank (ZMod 2) W ≤ 16 at hjoint
  have hcJ : Nat.card E.blockKernel = 2^Module.finrank (ZMod 2) J := by
    rw [← E.card_normalSpace_eq E.blockKernel le_rfl]
    simpa only [Nat.card_zmod] using Module.natCard_eq_pow_finrank (K := ZMod 2) (V := J)
  have hcW : Nat.card F.blockKernel = 2^Module.finrank (ZMod 2) W := by
    rw [← F.card_normalSpace_eq F.blockKernel le_rfl]
    simpa only [Nat.card_zmod] using Module.natCard_eq_pow_finrank (K := ZMod 2) (V := W)
  have ht : Nat.card F.blockPerm.range =
      2^Module.finrank (ZMod 2) J * Nat.card E.blockPerm.range := by
    rw [← hcJ,Subgroup.card_ker_mul_card_range]
  have hU : Nat.card U =
      2^(Module.finrank (ZMod 2) J + Module.finrank (ZMod 2) W) * Nat.card E.blockPerm.range := by
    calc
      Nat.card U = Nat.card F.blockKernel * Nat.card F.blockPerm.range :=
        (Subgroup.card_ker_mul_card_range F.blockPerm).symm
      _ = _ := by rw [hcW,ht,pow_add]; ac_rfl
  refine ⟨?_,?_,?_⟩
  · rw [ht]
    exact Nat.mul_le_mul_right _
      (Nat.pow_le_pow_right (by decide +kernel : 0 < (2 : ℕ)) (by omega))
  · rw [hU]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide +kernel : 0 < (2 : ℕ)) hjoint)
  · intro hc'
    rw [hU]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide +kernel : 0 < (2 : ℕ)) (hstrict hc'))

theorem small_inner_wide_orders [Finite X] (hU : IsPGroup 2 U)
    (hwide : 4 ≤ normalGenerationNumber F.blockKernel) (hsmall : Nat.card E.blockPerm.range ≤ 16) :
    Nat.card F.blockPerm.range ≤ 1024 ∧ Nat.card U ≤ 2^19 := by
  have hT := hU.of_surjective F.blockPerm.rangeRestrict F.blockPerm.rangeRestrict_surjective
  have hH := hT.of_surjective E.blockPerm.rangeRestrict E.blockPerm.rangeRestrict_surjective
  by_cases hsq : ∀ t : F.blockPerm.range, (E.blockPerm t)^2 = 1
  · have hcap (M : Submodule (ZMod 2) (Fin 8 → ZMod 2)) (hM : Stable E.blockPerm.range M) :
        Generated E.blockPerm.range M 3 := by
      exact Generated.mono hM (by decide +kernel : Nat.choose 3 (3/2) ≤ 3)
        (generated_choose_half_of_isPGroup hH 3
          (by rw [Nat.card_fin]; decide +kernel : Nat.card (Fin 8) = 2^3) hM)
    have hcard := E.card_top_eq_eight_of_elementary hsq
    obtain ⟨ht,hUcard,_⟩ := F.small_inner_wide_cards E hH hwide (by decide +kernel) hcap
    rw [hcard] at ht hUcard
    exact ⟨ht,hUcard⟩
  · obtain ⟨t,ht⟩ := not_forall.mp hsq
    let s := E.blockPerm.rangeRestrict t
    have hmove : ∃ (g : E.blockPerm.range) (i : Fin 8), g^2 • i ≠ i := by
      refine ⟨s,?_⟩
      by_contra! h
      apply ht
      apply Equiv.ext
      intro i
      exact h i
    have hcap (M : Submodule (ZMod 2) (Fin 8 → ZMod 2)) (hM : Stable E.blockPerm.range M) :
        Generated E.blockPerm.range M 2 := by
      obtain ⟨g,i,hi⟩ := hmove
      simpa only [Nat.card_fin,show (8 : ℕ)/4 = 2 by decide +kernel] using
        generated_le_quarter_of_isPGroup hH hi M hM
    obtain ⟨ht,_,hUcard⟩ := F.small_inner_wide_cards E hH hwide (by decide +kernel) hcap
    exact ⟨ht.trans (Nat.mul_le_mul_left _ hsmall),
      (hUcard (by decide +kernel)).trans (Nat.mul_le_mul_left _ hsmall)⟩

end Erdos1162.CyclicBlockCoordinates
end M326
