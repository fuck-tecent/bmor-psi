import Conjectures.Erdos.P1162.P02
import Conjectures.Erdos.P1162.P04
import Conjectures.Erdos.P1162.P06
import Conjectures.Erdos.P1162.P08
import Conjectures.Erdos.P1162.P12
import Conjectures.Erdos.P1162.P14
import Conjectures.Erdos.P1162.P16
import Conjectures.Erdos.P1162.P24
import Conjectures.Erdos.P1162.P26
import Conjectures.Erdos.P1162.P29
import Conjectures.Erdos.P1162.P31
import Conjectures.Erdos.P1162.P33
import Conjectures.Erdos.P1162.P35
import Conjectures.Erdos.P1162.P36
import Conjectures.Erdos.P1162.P41
import Conjectures.Erdos.P1162.P42
import Conjectures.Erdos.P1162.P44
import Conjectures.Erdos.P1162.P45
import Conjectures.Erdos.P1162.P47
import Conjectures.Erdos.P1162.P49
import Conjectures.Erdos.P1162.P50
import Conjectures.Erdos.P1162.P51
import Conjectures.Erdos.P1162.P52
import Conjectures.Erdos.P1162.P53
import Mathlib.Tactic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-
Adapted from plasma-ai/erdos-1162 (Apache-2.0 License).
-/

section M417
open Equiv MulAction

namespace Erdos1162.CyclicBlockCoordinates

theorem exists_zeroLiftTop_reorient_of_regular_j2 {X : Type} [Finite X]
    {U : Subgroup (Perm X)} (F : CyclicBlockCoordinates U 2 (Fin 8))
    [IsPretransitive F.blockPerm.range (Fin 8)] (hU : IsPGroup 2 U)
    (hrank : 6 ≤ Group.rank U) (hsq : ∀ g : U, (F.blockPerm g)^2 = 1)
    (horder : Nat.card U = 128) :
    ∃ a : Fin 8 → ZMod 2, (F.reorient a).zeroLiftTop = ⊤ := by
  obtain ⟨_,_,u,a,_,_,_,_,hgen,ha⟩ :=
    F.exists_source_orientation_of_regular_rank_six_order128 hU hrank hsq horder
  let E := F.reorient a
  have hker : E.blockKernel = F.blockKernel := F.moveBasePoints_blockKernel a
  have hspace : E.normalSpace E.blockKernel le_rfl = F.normalSpace F.blockKernel le_rfl := by
    simpa only [hker] using F.normalSpace_reorient a F.blockKernel le_rfl
  refine ⟨a,E.zeroLiftTop_eq_top_of_lifts u ?_ ?_⟩
  · apply Subgroup.map_injective E.blockPerm.range.subtype_injective
    rw [MonoidHom.map_closure,Subgroup.map_top,Subgroup.range_subtype,← Set.range_comp']
    change Subgroup.closure (Set.range fun i => E.blockPerm (u i)) = E.blockPerm.range
    rwa [show E.blockPerm = F.blockPerm from F.top_reorient a]
  · intro i
    rw [hspace]
    have hoff : (F.reorient a).displacement (u i) = F.displacement (u i) + (fun x => a (F.blockPerm (u i) x)) + a := by
      funext j
      rw [F.offset_reorient]
      exact add_right_comm _ _ _
    rw [hoff]
    exact ha i

end Erdos1162.CyclicBlockCoordinates
end M417

section M462
open Equiv MulAction
open scoped commutatorElement

namespace Erdos1162.BinaryNormalF

theorem binary_quotient_center_le_256_of_rank_six_top_containment {G : Type} [Group G] [Finite G]
    (H : Subgroup (Perm (Fin 16))) [IsPretransitive H (Fin 16)]
    (hG : IsPGroup 2 G) (beta : G →* H) (hbeta : Function.Surjective beta)
    [IsMulCommutative beta.ker] (hpow : ∀ k : beta.ker, (k : G)^2 = 1)
    (hrank : Group.rank H = 6)
    (hbound : ∀ (A : Subgroup G) [A.Normal], A ≤ beta.ker → normalGenerationNumber A ≤ 4)
    (hcontain : ∀ (C : Subgroup G) [C.Normal], (C.map beta).index = 2 →
      normalGenerationNumber (C ⊓ beta.ker) = 4 →
      ⁅beta.ker, C⁆ ≤ relativeBurnsideDenominator (C ⊓ beta.ker) → beta.ker ≤ C)
    (N : Subgroup G) [N.Normal] (hnonab : ¬ IsMulCommutative (G ⧸ N)) :
    Nat.card (Subgroup.center (G ⧸ N)) ≤ 256 := by
  let q := QuotientGroup.mk' N
  let M := N.map beta
  let : M.Normal := Subgroup.Normal.map inferInstance beta hbeta
  let Q := G ⧸ N
  let B := H ⧸ M
  let f : Q →* B := binaryRetainedTopMap beta N
  let Z := Subgroup.center Q
  let I := Z.map f
  let C := Z.comap q
  let J := C.map beta
  have hf : Function.Surjective f := binaryRetainedTopMap_surjective beta hbeta N
  have hker : f.ker = beta.ker.map q := binaryRetainedTopMap_ker beta N
  have hH := hG.of_surjective beta hbeta
  have hCenter := binary_quotient_center_card_le_map_mul_pow hG beta hpow N f hker 4 hbound
  by_cases hB : IsMulCommutative B
  · have hBCard : Nat.card B ≤ 64 := by
      let a := Group.Abelianization.map (QuotientGroup.mk' M)
      have ha : Function.Surjective a := by
        intro b
        obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective (commutator B) b
        obtain ⟨y,rfl⟩ := QuotientGroup.mk'_surjective M x
        exact ⟨Group.Abelianization.of y, Group.Abelianization.map_of _ _⟩
      let : Finite (Group.Abelianization H) := inferInstanceAs (Finite (H ⧸ commutator H))
      have h := Nat.card_le_card_of_surjective a ha
      rw [degreeSixteen_rank_six_abelianization_card H hH hrank] at h
      have hCard := (commutator B).card_mul_index
      change Nat.card (commutator B) * Nat.card (Group.Abelianization B) = Nat.card B at hCard
      rw [(commutator_eq_bot_iff B).mpr hB,Subgroup.card_bot,one_mul] at hCard
      exact hCard ▸ h
    have hNC : N ≤ C := by
      intro g hg
      change q g ∈ Z
      rw [show q g = 1 from (QuotientGroup.eq_one_iff g).mpr hg]
      exact Z.one_mem
    have hM : M ≤ J := Subgroup.map_mono hNC
    have hIMap : I = J.map (QuotientGroup.mk' M) := binaryRetainedTopMap_center_image beta N
    have hIJ : I.index = J.index := by
      rw [hIMap,Subgroup.index_map,QuotientGroup.range_mk',Subgroup.index_top,mul_one,
        QuotientGroup.ker_mk',sup_eq_left.mpr hM]
    have hI : I ≠ ⊤ := by
      intro hfull
      have hJ : J = ⊤ := Subgroup.index_eq_one.mp (hIJ ▸ (Subgroup.index_eq_one.mpr hfull))
      exact hnonab (IsMulCommutative.of_comm (quotient_commutes_of_center_preimage_maps_top beta N hJ))
    have hi := I.one_lt_index_of_ne_top hI
    have hiCard := I.index_mul_card
    by_cases hTwo : I.index = 2
    · by_contra! hLarge
      let A := C ⊓ beta.ker
      let L := q.ker ⊓ beta.ker
      let D := relativeBurnsideDenominator A
      let T := Z ⊓ f.ker
      have hAmap : A.map q = T := map_center_preimage_inf_ker beta N f hker
      have hqC : q.ker ≤ C := (QuotientGroup.ker_mk' N).symm ▸ hNC
      have hMatch : q.ker ⊓ A = L := by
        rw [show A = C ⊓ beta.ker from rfl,←inf_assoc,inf_eq_left.mpr hqC]
      have hL : L ≤ A := inf_le_inf hqC le_rfl
      have hD : D ≤ L := le_inf (relativeBurnsideDenominator_center_inf_ker_le beta hpow N)
        ((relativeBurnsideDenominator_le A).trans inf_le_right)
      have hLA : L.relIndex A = Nat.card T := by
        rw [←hMatch,Subgroup.inf_relIndex_right,Subgroup.relIndex_ker,hAmap]
      have hDA : D.relIndex A = 2^normalGenerationNumber A := relativeBurnside_relIndex_eq_pow_normalGen hG A
      have hDvd : Nat.card T ∣ 2^4 := by
        rw [←hLA]
        refine (Subgroup.relIndex_dvd_of_le_left A hD).trans ?_
        rw [hDA]
        exact Nat.pow_dvd_pow _ (hbound A inf_le_right)
      have hTC : Nat.card T = 16 := by
        have hZ := f.ker.relIndex_mul_card (K := Z)
        rw [Subgroup.relIndex_ker,inf_comm] at hZ
        change Nat.card I * Nat.card T = Nat.card Z at hZ
        rw [hTwo] at hiCard
        have hI32 : Nat.card I ≤ 32 := by omega
        have hT8 : 8 < Nat.card T := by
          by_contra! hSmall
          have hProd := Nat.mul_le_mul hI32 hSmall
          change 256 < Nat.card Z at hLarge
          rw [hZ] at hProd
          omega
        obtain ⟨k,hk,hTk⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hDvd
        interval_cases k <;> simp_all
      have hBoth : D = L ∧ normalGenerationNumber A = 4 := by
        have hTower := Subgroup.relIndex_mul_relIndex D L A hD hL
        rw [hDA,hLA,hTC] at hTower
        have hTop : normalGenerationNumber A = 4 := by
          have hBound := hbound A inf_le_right
          have hPrice := Nat.le_of_dvd (show 0 < D.relIndex A from by rw [hDA]; positivity)
            (Subgroup.relIndex_dvd_of_le_left A hD)
          rw [hLA,hTC,hDA] at hPrice
          exact le_antisymm hBound ((pow_le_pow_iff_right₀ (by decide : 1 < (2 : ℕ))).mp hPrice)
        rw [hTop] at hTower
        have hOne : D.relIndex L = 1 := by omega
        exact ⟨le_antisymm hD (Subgroup.relIndex_eq_one.mp hOne),hTop⟩
      have hMixed : ⁅beta.ker,C⁆ ≤ D := by
        rw [hBoth.1]
        refine le_inf (Subgroup.commutator_le.mpr ?_) (Subgroup.commutator_le_left _ _)
        intro k _ c hc
        change q ⁅k,c⁆ = 1
        rw [map_commutatorElement]
        exact commutatorElement_eq_one_iff_mul_comm.mpr ((Subgroup.mem_center_iff.mp hc) (q k))
      have hK : beta.ker ≤ C := hcontain C (hIJ.symm ▸ hTwo) hBoth.2 hMixed
      have hC : C.index = 2 := (C.index_map_eq hbeta hK).symm.trans (hIJ.symm.trans hTwo)
      have hZ : C.index = Z.index := Z.index_comap_of_surjective (QuotientGroup.mk'_surjective N)
      have h4 := four_le_index_center_of_not_isMulCommutative hnonab
      rw [←hZ,hC] at h4
      omega
    · let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      obtain ⟨r,hr⟩ := (hH.of_surjective (QuotientGroup.mk' M) (QuotientGroup.mk'_surjective M)).exists_card_eq
      have hDvd : I.index ∣ 2^r := hr ▸ I.index_dvd_card
      obtain ⟨k,_,hk⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hDvd
      have hk2 : 2 ≤ k := by
        by_contra! h
        interval_cases k <;> simp_all
      have hi4 : 4 ≤ I.index := hk ▸ Nat.pow_le_pow_right (by decide : 0 < 2) hk2
      have hI16 : Nat.card I ≤ 16 := by
        have h := Nat.mul_le_mul_right (Nat.card I) hi4
        omega
      exact hCenter.trans (Nat.mul_le_mul_right _ hI16)
  · have hZ := degreeSixteen_rank_six_quotient_center_card_le_sixteen H hH hrank M hB
    have hI : Nat.card I ≤ 16 := (Subgroup.card_le_of_le (Subgroup.map_center_le_center hf)).trans hZ
    exact hCenter.trans (Nat.mul_le_mul_right _ hI)

end Erdos1162.BinaryNormalF
end M462

section M669
open Equiv Filter MulAction
open scoped BigOperators Pointwise

namespace Erdos1162

theorem mixed_block_rank_increment_of_commutative_layers
    (hComm : BoundedCommutativeWreathRankIncrement) {q : ℕ → ℕ}
    (hq : BlockOrderLogSublinear q) : MixedBlockRankIncrement q := by
  unfold MixedBlockRankIncrement
  intro ε hε
  have hOrder : ∀ δ : ℝ, 0 < δ → ∀ᶠ r : ℕ in atTop, (q r:ℝ) ≤ δ*r := by
    intro δ hδ
    filter_upwards [hq δ hδ] with r hr
    exact (le_mul_of_one_le_right (Nat.cast_nonneg _) (by linarith [Nat.cast_nonneg (α := ℝ) (Nat.log 2 r)])).trans hr
  filter_upwards [sparse_block_order_rank_increment q hOrder
    (bounded_original_block_rank_increment_of_commutative_layers hComm) ε hε,
    natural_alternating_block_rank_increment_of_commutative_layers hComm ε hε] with w hs ha
  intro U ht x B hB hBudget
  rcases hBudget with h | ⟨hr,hAlt⟩
  · have hc : Nat.card (inducedGroup (stabilizer U B) B) ≤ 2^(q (Nat.card B)) :=
      hB.card_finBaseGroup.symm.trans_le h
    exact hs U ht x B hB hc
  · exact ha U hB hr hAlt

theorem large_transitive_recurrence_of_bounded_commutative_and_fibre_comparison
    (hComm : BoundedCommutativeWreathRankIncrement)
    (hBounded : BoundedFibreWreathComparison) :
    ∃ W : ℕ, ∀ᶠ n : ℕ in atTop,
      subgroupFamilyRatio n (fun H => ∃ w ∈ Finset.Icc W n, HasTransitiveOrbit w H) ≤
        3*(2:ℝ)^(-(n:ℝ)/256)/n * ∑ m ∈ Finset.range n, subgroupFamilyRatio m (fun _ => True) := by
  apply large_transitive_recurrence_of_mixed_rank_and_comparison
    (fun _ hq => mixed_block_rank_increment_of_commutative_layers hComm hq)
  intro q hq P hRank
  exact mixed_block_comparison_of_bounded_fibres hq
    (mixed_block_rank_increment_of_commutative_layers hComm hq) hRank hBounded

end Erdos1162
end M669

section M761
open Equiv MulAction

namespace Erdos1162

def HasBoundedWideBinaryOrbit (W : ℕ) {n : ℕ} (H : Subgroup (Perm (Fin n))) : Prop :=
  ∃ (w : Fin W) (U : Subgroup (Perm (Fin w.val))) (u : Fin w.val ↪ Fin n),
    16 ≤ w.val ∧ IsPretransitive U (Fin w.val) ∧ IsPGroup 2 U ∧ InducesLocalAction H u U

theorem direct_bounded_binary_has_eight_or_wide_of_not_cover {n W : ℕ}
    {H : Subgroup (Perm (Fin n))} (hH : DirectBoundedBinaryError W H)
    (hcover : ¬ HasCyclicFourOrEvenCriticalOrbitCover H) :
    HasNoncriticalBinaryEightOrbit H ∨ HasBoundedWideBinaryOrbit W H := by
  rcases hH.2.1.hasNoncriticalEightOrWideOrbit_of_not_cover hcover with h8 | ⟨w,U,u,hw,ht,hb,hu⟩
  · exact Or.inl h8
  · let x : Fin w := ⟨0,by omega⟩
    have hW := induced_transitive_width_lt_cutoff u x hu ht hH.1
    exact Or.inr ⟨⟨w,hW⟩,U,u,hw,ht,hb,hu⟩

theorem direct_bounded_binary_polynomial_of_marked_orbit_rows (W : ℕ)
    (height : EvenFamilyPolynomialForwardBound (fun _ H => DirectBoundedBinaryError W H ∧
      HasNoncriticalBinaryEightOrbit H ∧ ¬ HasShortAxisEight H ∧ ¬ HasCentralBinaryAxisEight H))
    (hwide : EvenFamilyPolynomialForwardBound (fun _ H => HasBoundedWideBinaryOrbit W H)) :
    EvenFamilyPolynomialForwardBound (fun _ H => DirectBoundedBinaryError W H) := by
  have hEight : EvenFamilyPolynomialForwardBound (fun _ H =>
      DirectBoundedBinaryError W H ∧ HasNoncriticalBinaryEightOrbit H) := by
    apply ((degree_eight_short_axis_even_polynomial.union central_binary_axis_eight_even_polynomial).union height).mono
    intro n _ H hH
    by_cases hs : HasShortAxisEight H ∨ HasCentralBinaryAxisEight H
    · exact Or.inl hs
    · exact Or.inr ⟨hH.1,hH.2,(not_or.mp hs).1,(not_or.mp hs).2⟩
  have hCyclic := large_cyclic_four_packet_even_polynomial.union
    small_cyclicFour_or_evenCritical_cover_even_polynomial
  apply ((hEight.union hwide).union hCyclic).mono
  intro n _ H hH
  by_cases hc : HasCyclicFourOrEvenCriticalOrbitCover H
  · apply Or.inr
    by_cases hLarge : HasLargeCyclicFourPacket H
    · exact Or.inl hLarge
    · exact Or.inr ⟨hc,hH.2.2,hLarge⟩
  · rcases direct_bounded_binary_has_eight_or_wide_of_not_cover hH hc with h8 | hWide
    · exact Or.inl (Or.inl ⟨hH,h8⟩)
    · exact Or.inl (Or.inr hWide)

end Erdos1162
end M761

section M772
open Equiv Filter
open scoped BigOperators

namespace Erdos1162

def BinaryPermutationClassSquareBound : Prop :=
  ∀ b : ℕ, ∀ T : Subgroup (Perm (Fin b)), IsPGroup 2 T → Nat.card (ConjClasses T)^2 ≤ 3^b

def HasUniqueCentralBinaryInvolution (Q : Type) [Group Q] : Prop :=
  IsPGroup 2 Q ∧ ∃ z : Q, z ∈ Subgroup.center Q ∧ z^2 = 1 ∧ z ≠ 1 ∧
    ∀ x : Q, x ∈ Subgroup.center Q → x^2 = 1 → x ≠ 1 → x = z

private theorem class_square_slope {c b : ℕ} (hc : 0 < c) (hle : c^2 ≤ 3^b) :
    (c : ℝ) ≤ (2:ℝ)^((4/5:ℝ)*b) := by
  have h₃ := Real.logb_le_logb_of_le (b := 2) (by norm_num)
    (by positivity : 0 < (3:ℝ)^5) (by norm_num : (3:ℝ)^5 ≤ (2:ℝ)^8)
  simp only [Real.logb_pow,Real.logb_self_eq_one (by norm_num : (1:ℝ) < 2),Nat.cast_ofNat,mul_one] at h₃
  have h := Real.logb_le_logb_of_le (b := 2) (by norm_num)
    (by positivity : 0 < (c:ℝ)^2) (by exact_mod_cast hle : (c:ℝ)^2 ≤ (3:ℝ)^b)
  simp only [Real.logb_pow,Nat.cast_ofNat] at h
  calc
    _ = (2:ℝ)^(Real.logb 2 c) := (Real.rpow_logb (by norm_num) (by norm_num) (by positivity)).symm
    _ ≤ _ := by
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      linarith [mul_le_mul_of_nonneg_left (show Real.logb 2 3 ≤ 8/5 by linarith) (Nat.cast_nonneg (α := ℝ) b)]

theorem card_surjective_hom_le_of_binary_class_square_bound
    (hclass : BinaryPermutationClassSquareBound) {b : ℕ} (J : Subgroup (Perm (Fin b)))
    (Q : Type) [Group Q] [Finite Q] (hQ : HasUniqueCentralBinaryInvolution Q) :
    (Nat.card {f : J →* Q // Function.Surjective f} : ℝ) ≤
      Nat.card (Q ≃* Q) * (2 : ℝ) ^ ((4 / 5 : ℝ) * b) := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨P⟩ : Nonempty (Sylow 2 J) := inferInstance
  obtain ⟨hQ, z, hz, hz2, hz1, hunique⟩ := hQ
  let T := (P : Subgroup J).map J.subtype
  let e : (P : Subgroup J) ≃* T := (P : Subgroup J).equivMapOfInjective J.subtype J.subtype_injective
  have hclasses : Nat.card (ConjClasses (P : Subgroup J)) ≤ Nat.card (ConjClasses T) := by
    apply Nat.card_le_card_of_injective (ConjClasses.map e.toMonoidHom)
    refine Function.LeftInverse.injective (g := ConjClasses.map e.symm.toMonoidHom) ?_
    intro c
    obtain ⟨x, rfl⟩ := ConjClasses.mk_surjective c
    change ConjClasses.mk (e.symm (e x)) = ConjClasses.mk x
    rw [MulEquiv.symm_apply_apply]
  have hsquare : Nat.card (ConjClasses (P : Subgroup J)) ^ 2 ≤ 3 ^ b :=
    (Nat.pow_le_pow_left hclasses 2).trans (hclass b T (P.isPGroup'.map J.subtype))
  have hcount := (card_surjective_hom_le_card_surjective_hom_sylow hQ P).trans
    (CyclicCenterEpimorphismCount.card_epimorphisms_le_card_conjClasses_mul_card_aut_of_unique_central_involution
      (J := (P : Subgroup J)) hQ z hz hz2 hz1 hunique)
  calc
    _ ≤ (Nat.card (Q ≃* Q) : ℝ) * Nat.card (ConjClasses (P : Subgroup J)) := by
      rw [mul_comm]
      exact_mod_cast hcount
    _ ≤ _ := mul_le_mul_of_nonneg_left (class_square_slope Nat.card_pos hsquare) (Nat.cast_nonneg _)

private theorem card_pointed_exact_eight_axis_le_of_class_bound
    (hclass : BinaryPermutationClassSquareBound) {b : ℕ}
    (U : Subgroup (Perm (Fin 8))) (N : Subgroup U) [N.Normal]
    (hQ : HasUniqueCentralBinaryInvolution (U ⧸ N)) :
    (Nat.card {H : Subgroup (Perm (Fin (b+8))) //
      ∃ u, InducesLocalAction H u U ∧ localKernel H u U = N} : ℝ) ≤
        ((b+8).descFactorial 8:ℝ) * (Nat.card ((U ⧸ N) ≃* (U ⧸ N)) * (2:ℝ)^((4/5:ℝ)*b)) *
          Nat.card (Subgroup (Perm (Fin b))) := by
  classical
  let Src := {H : Subgroup (Perm (Fin (b+8))) //
    ∃ u, InducesLocalAction H u U ∧ localKernel H u U = N}
  let Rows (u : Fin 8 ↪ Fin (b+8)) := {H : Subgroup (Perm (Fin (b+8))) //
    InducesLocalAction H u U ∧ localKernel H u U = N}
  let mark (x : Src) : Σ u : Fin 8 ↪ Fin (b+8), Rows u :=
    ⟨x.property.choose,x.val,x.property.choose_spec⟩
  have hc := Nat.card_le_card_of_injective mark (fun _ _ h => Subtype.ext
    (congrArg (fun y : Σ u : Fin 8 ↪ Fin (b+8), Rows u => y.2.val) h))
  rw [Nat.card_sigma] at hc
  have hreal : (Nat.card Src : ℝ) ≤ ∑ u, (Nat.card (Rows u) : ℝ) := by exact_mod_cast hc
  apply hreal.trans
  calc
    _ ≤ ∑ _ : Fin 8 ↪ Fin (b+8), ∑ _ : Subgroup (Perm (Fin b)),
        (Nat.card ((U ⧸ N) ≃* (U ⧸ N)) * (2:ℝ)^((4/5:ℝ)*b)) := by
      apply Finset.sum_le_sum
      intro u _
      apply (show (Nat.card (Rows u):ℝ) ≤ ∑ J : Subgroup (Perm (Fin b)),
        (Nat.card {f : J →* U ⧸ N // Function.Surjective f}:ℝ) by
          exact_mod_cast card_inducesLocalAction_exact_axis_le u U N).trans
      exact Finset.sum_le_sum (fun J _ => card_surjective_hom_le_of_binary_class_square_bound hclass J _ hQ)
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card]
      rw [Nat.card_eq_fintype_card (α := Fin 8 ↪ Fin (b+8)), Fintype.card_embedding_eq,
        Fintype.card_fin, Fintype.card_fin]
      ring

theorem unique_central_involution_exact_axis_even_polynomial
    (hclass : BinaryPermutationClassSquareBound)
    (U : Subgroup (Perm (Fin 8))) (N : Subgroup U) [N.Normal]
    (hQ : HasUniqueCentralBinaryInvolution (U ⧸ N)) :
    EvenFamilyPolynomialForwardBound (fun _ H =>
      ∃ u, InducesLocalAction H u U ∧ localKernel H u U = N) := by
  let P (n : ℕ) (H : Subgroup (Perm (Fin n))) :=
    ∃ u, InducesLocalAction H u U ∧ localKernel H u U = N
  let D : ℝ := Nat.card ((U ⧸ N) ≃* (U ⧸ N))
  obtain ⟨K,hK,hrow⟩ := strict_width_cold_budget 8 D (4/5) (by dsimp [D]; positivity) (by norm_num)
  have hrec : ∀ᶠ b : ℕ in atTop, subgroupFamilyRatio (b+8) (P (b+8)) ≤
      K*(2:ℝ)^(-(1/10:ℝ)*b)*subgroupFamilyRatio b (fun _ => True) := by
    filter_upwards [hrow] with b hb
    have hc := card_pointed_exact_eight_axis_le_of_class_bound (b := b) hclass U N hQ
    apply (div_le_div_of_nonneg_right hc (subgroupCountBenchmark_pos _).le).trans
    simpa only [D,subgroupFamilyRatio,Nat.card_subtype_true,Nat.reduceDiv,Nat.cast_ofNat,
      show ((4:ℝ)/4-4/5)/2 = 1/10 by norm_num,mul_div_assoc] using hb
  intro k
  refine ⟨K*(2:ℝ)^k,by positivity,?_⟩
  filter_upwards [(tendsto_sub_atTop_nat 8).eventually hrec, eventually_ge_atTop 16,
    eventually_shifted_pow_le_mul_two_rpow 1 k (by norm_num : 0 < (1/20:ℝ))]
    with n hn hsize hpoly
  intro _
  replace hpoly : ((n+1:ℕ):ℝ)^k*(2:ℝ)^(-(1/20:ℝ)*n) ≤
      ((1+1:ℕ):ℝ)^k*(2:ℝ)^(-((1/20:ℝ)/2)*n) := by
    have h := mul_le_mul_of_nonneg_right hpoly (by positivity : (0:ℝ) ≤ (2:ℝ)^(-(1/20:ℝ)*n))
    rwa [mul_assoc,← Real.rpow_add (by norm_num),
      show (1/20:ℝ)*n/2+-(1/20)*n = -((1/20)/2)*n by ring] at h
  let b := n-8
  have hnb : b+8 = n := by dsimp [b]; omega
  have hb : n ≤ 2*b := by dsimp [b]; omega
  have hsum : subgroupFamilyRatio b (fun _ => True) ≤ evenForwardSum n :=
    (Finset.single_le_sum (f := fun m => subgroupFamilyRatio m (fun _ => True))
      (fun m _ => familyRatio_nonneg m _) (Finset.mem_range.mpr (by dsimp [b]; omega))).trans
      (le_add_of_nonneg_left zero_le_one)
  have hexp : (2:ℝ)^(-(1/10:ℝ)*b) ≤ (2:ℝ)^(-(1/20:ℝ)*n) := by
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    linarith [show (n:ℝ) ≤ 2*(b:ℝ) by exact_mod_cast hb]
  have hhalf : (2:ℝ)^(-((1/20:ℝ)/2)*n) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
      (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (Nat.cast_nonneg _))
  have hrate : (2:ℝ)^(-(1/20:ℝ)*n) ≤ (2:ℝ)^k/((n+1:ℕ):ℝ)^k := by
    apply (le_div_iff₀ (by positivity)).mpr
    rw [mul_comm]
    apply hpoly.trans
    simpa using mul_le_of_le_one_right (show 0 ≤ (2:ℝ)^k by positivity) hhalf
  change subgroupFamilyRatio (b+8) (P (b+8)) ≤ _ at hn
  rw [hnb] at hn
  apply hn.trans
  rw [mul_div_assoc]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (hexp.trans hrate) hK) hsum
    (familyRatio_nonneg ..) (by positivity)

def HasBinaryCharacterAxisEight {n : ℕ} (H : Subgroup (Perm (Fin n))) : Prop :=
  ∃ (U : Subgroup (Perm (Fin 8))) (u : Fin 8 ↪ Fin n), InducesLocalAction H u U ∧
    ∃ N : {N : Subgroup U // N.Normal}, localKernel H u U = N.val ∧
      (letI := N.property; HasUniqueCentralBinaryInvolution (U ⧸ N.val))

theorem binary_character_axis_eight_even_polynomial_of_class_bound
    (hclass : BinaryPermutationClassSquareBound) :
    EvenFamilyPolynomialForwardBound (fun _ H => HasBinaryCharacterAxisEight H) := by
  let T := Σ U : Subgroup (Perm (Fin 8)),
    {N : {N : Subgroup U // N.Normal} // letI := N.property; HasUniqueCentralBinaryInvolution (U ⧸ N.val)}
  let P (t : T) (n : ℕ) (H : Subgroup (Perm (Fin n))) : Prop :=
    ∃ u, InducesLocalAction H u t.1 ∧ localKernel H u t.1 = t.2.val.val
  have hrow (t : T) : EvenFamilyPolynomialForwardBound (P t) := by
    let := t.2.val.property
    exact unique_central_involution_exact_axis_even_polynomial hclass t.1 t.2.val.val t.2.property
  apply (even_family_polynomial_exists_finite P hrow).mono
  rintro n _ H ⟨U,u,hu,N,hN,hc⟩
  exact ⟨⟨U,⟨N,hc⟩⟩,u,hu,hN⟩

end Erdos1162
end M772

section M782
open Equiv

namespace Erdos1162.TreeSylowEight

def centralCosetCheck (gm nm mm sm : Mask) : Bool :=
  maskSubgroupCheck sm && maskLe sm gm && maskLe mm sm && maskLe nm mm &&
    (packetElements sm).all (fun x =>
      maskHas mm x == (packetElements gm).all (fun y => maskHas sm (y*x*y⁻¹))) &&
    decide ((maskRow mm).card ≤ 2 * (maskRow nm).card) &&
    decide ((maskRow gm).card / (maskRow sm).card = 4)

theorem centralCosetCheck_core {G : Subgroup Element} (N : Subgroup G)
    {gm nm mm sm : Mask} (hg : Matches gm G) (hn : Matches nm (N.map G.subtype))
    (hc : centralCosetCheck gm nm mm sm = true) :
    ∃ S : Subgroup G, Matches mm (S.normalCore.map G.subtype) ∧ S.index = 4 ∧
      N ≤ S.normalCore ∧ Nat.card S.normalCore ≤ 2 * Nat.card N := by
  simp only [centralCosetCheck, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨hS, hSG⟩, hmS⟩, hnm⟩, hcheck⟩, hsize⟩, hindex⟩ := hc
  let S := maskSubgroup sm hS
  let T := S.comap G.subtype
  have hs : Matches sm S := maskSubgroup_matches sm hS
  have hSG' : S ≤ G := maskLe_matches hs hg hSG
  have hrow (x : G) (hx : x ∈ T) :
      maskHas mm x.val = (packetElements gm).all (fun y => maskHas sm (y*x.val*y⁻¹)) :=
    beq_iff_eq.mp (List.all_eq_true.mp hcheck x.val
      ((mem_packetElements sm x.val).mpr ((hs _).mpr hx)))
  have hcore (x : G) : maskHas mm x.val ↔ x ∈ T.normalCore := by
    constructor
    · intro hx
      have hxT : x ∈ T := (hs _).mp (maskLe_sound hmS hx)
      have hconj : (packetElements gm).all (fun y => maskHas sm (y*x.val*y⁻¹)) = true :=
        (hrow x hxT).symm.trans hx
      intro y
      exact (hs _).mp (List.all_eq_true.mp hconj y.val
        ((mem_packetElements gm y.val).mpr ((hg _).mpr y.property)))
    · intro hx
      have hconj : (packetElements gm).all (fun y => maskHas sm (y*x.val*y⁻¹)) = true := by
        apply List.all_eq_true.mpr
        intro y hy
        let a : G := ⟨y, (hg _).mp ((mem_packetElements gm y).mp hy)⟩
        exact (hs _).mpr (hx a)
      exact (hrow x (T.normalCore_le hx)).trans hconj
  have hm : Matches mm (T.normalCore.map G.subtype) := by
    intro x
    constructor
    · intro hx
      let y : G := ⟨x, hSG' ((hs _).mp (maskLe_sound hmS hx))⟩
      exact ⟨y, (hcore y).mp hx, rfl⟩
    · rintro ⟨y, hy, rfl⟩
      exact (hcore y).mpr hy
  refine ⟨T, hm, (index_comap_eq_mask_div hg hs hSG').trans hindex, ?_, ?_⟩
  · intro x hx
    apply (hcore x).mp
    exact maskLe_sound hnm ((hn _).mpr (N.mem_map_of_mem G.subtype hx))
  · rwa [matches_card hm, T.normalCore.card_map_of_injective G.subtype_injective,
      matches_card hn, N.card_map_of_injective G.subtype_injective] at hsize

private theorem centralQuotient_of_coset {U : Type} [Group U] [Finite U]
    {G : Subgroup Element} (e : U ≃* G) (N : Subgroup U) [N.Normal]
    (S : Subgroup G) (hindex : S.index = 4)
    (haxis : N.map e.toMonoidHom ≤ S.normalCore)
    (hsize : Nat.card S.normalCore ≤ 2 * Nat.card (N.map e.toMonoidHom)) :
    HasFourLabelCentralQuotient (U ⧸ N) := by
  let label := (Finite.equivFin (G ⧸ S)).trans (finCongr ((Subgroup.index_eq_card S).symm.trans hindex))
  let f := label.permCongrHom.toMonoidHom.comp (MulAction.toPermHom G (G ⧸ S))
  have hf : f.ker = S.normalCore := by
    dsimp only [f]
    rw [MonoidHom.ker_comp_of_injective _ _ label.permCongrHom.injective,
      ← Subgroup.normalCore_eq_ker]
  let p := f.comp e.toMonoidHom
  have hp : p.ker = S.normalCore.map e.symm.toMonoidHom := by
    have h := MonoidHom.ker_comp_mulEquiv f e
    change (f.comp e.toMonoidHom).ker = f.ker.map e.symm.toMonoidHom at h
    rwa [hf] at h
  have hNp : N ≤ p.ker := by
    intro x hx
    rw [hp]
    exact ⟨e x, haxis (N.mem_map_of_mem e.toMonoidHom hx), e.symm_apply_apply x⟩
  have hpCard : Nat.card p.ker ≤ 2 * Nat.card N := by
    rw [hp, S.normalCore.card_map_of_injective e.symm.injective]
    have hcardN : Nat.card (N.map e.toMonoidHom) = Nat.card N :=
      Subgroup.card_map_of_injective (K := N) (f := e.toMonoidHom) e.injective
    simpa only [hcardN] using hsize
  let q := QuotientGroup.lift N p hNp
  have hqCard : Nat.card q.ker * Nat.card N = Nat.card p.ker := by
    have h := (QuotientGroup.mk' N).ker.relIndex_mul_card (K := p.ker)
    rw [Subgroup.relIndex_ker, QuotientGroup.ker_mk', inf_eq_left.mpr hNp] at h
    simpa only [q, QuotientGroup.ker_lift] using h
  have hkernel : Nat.card q.ker ≤ 2 :=
    Nat.le_of_mul_le_mul_right (hqCard.trans_le hpCard) (Nat.card_pos (α := N))
  refine ⟨q.range, q.rangeRestrict, q.rangeRestrict_surjective, ?_⟩
  simpa only [MonoidHom.ker_rangeRestrict] using hkernel

def centralCosetRows : List (Mask × Mask × Mask × Mask) :=
[
  (1329228154396285637816213575055704065, 1, 1329227995784915872903807060280344577, 1329227995784915872903807060280344577),
  (1329238137067098395927954361222692865, 1, 1329227995784915872903807060280344577, 1329227995784915872903807060280344577),
  (1371101031726976075570015147876419585, 1, 1329227995784915872903807060280344577, 1329227995784925317637335749524193281),
  (1412477155984005239706082888122896385, 1, 1329227995784915872903807060280344577, 1329227995784915946979013731270262785),
  (1412953942478099920762061462425309185, 1, 1329227995784915872903807060280344577, 1329227995939658377814620332131090433),
  (1495706174898938701301939868760285185, 1, 1329227995784915872903807060280344577, 1329227995784915946979013731270262785),
  (3988657543016629815536144829285138435, 1, 1329227995784915872903807060280344577, 1329227995784915946979013731270262785),
  (4050235191345198725203904916502612995, 1329227995784915872903807060280344577, 1329228075013078387168144653841072129, 1329228075168425355024794037298135041),
  (4236914240279146157155780048290066435, 1, 1329227995784915872903807060280344577, 1329227995785520335849643171886661633),
  (4988499503946589572771001576225554435, 1329227995784915872903807060280344577, 1329228075013078387168144653841072129, 1329228075015505683540904800457588737),
  (6646146317342154977603769604746772485, 1, 1073741825, 1342177285),
  (22596881316052096164145836422928007185, 1, 5070602400912917605986812821505, 5070602400912919892970998595585),
  (86399824875898641093384605432000020545, 1, 1073741825, 1090519105),
  (86608328059033922603608154638618470465, 1329227995784915872903807060280344577, 1329227995862287125359213696205717505, 1329233066464692760643584028714205185),
  (87077460221020038291127261229920453185, 1329227995784915872903807060280344577, 1329227995786124798723422788966678529, 1329233066388827943113946832656400385),
  (112984393110505476621760991029152972885, 1, 1329227995784915872903807060280344577, 1329228154241240901432482247401799681),
  (113870524904410819303781803146819054165, 1329228075013078387168144653841072129, 1329228075014292035354524727149330433, 1339653234169539050632727095844930049),
  (139568947876373230652655188653312573545, 1, 65, 105),
  (139568947876500663712225096350679695465, 1329227995784915872903807060280344577, 86399819726019531738747458918222397505, 86399819726019838692587141318647480385),
  (139568947876555277880612199649551319145, 1329227995784915872903807060280344577, 86399819726019531738747458918222397505, 86399819726020145646426823719072563265),
  (139568951441640543794550380363545313385, 1, 65, 105),
  (140116268732151132014330720707198675305, 1329228075013078387168144653841072129, 86399824875850095165929402499669688385, 86399824875898641093384605432000020545),
  (140350834813144189858090274002849666665, 1329228075013078387168144653841072129, 86399824875850095165929402499669688385, 86399824875898641093384605432000020545),
  (171470898245305884702344346232205869185, 1, 1329227995784915872903807060280344577, 1329227995787333724543038517653012481),
  (171595026580938773238447340820273043585, 1, 1329227995784915872903807060280344577, 1329227995784915946979013731270262785),
  (171658074537847838659917626931157410945, 1329227995784915872903807060280344577, 1329228075013078387168144653841072129, 1329228075015505683540904800457588737),
  (171814451928966824064914367969218413185, 1329227995784915872903807060280344577, 1329228075013078387168144653841072129, 1329228075168425355024794037298135041),
  (259199474627623104388971011897504563395, 1329227995784915872903807060280344577, 1329228075013078387168144653841072129, 1329228075017932979913664947074105345)
]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 3000000 in
private theorem centralCosetRows_checked :
    centralCosetRows.all (fun row => centralCosetCheck row.1 row.2.1
      row.2.2.1 row.2.2.2) = true := by
  decide +kernel

theorem centralCosetRows_sound {U : Type} [Group U] [Finite U] {G : Subgroup Element}
    (e : U ≃* G) (N : Subgroup U) [N.Normal] {row : Mask × Mask × Mask × Mask}
    (hr : row ∈ centralCosetRows) (hg : Matches row.1 G)
    (hn : Matches row.2.1 ((N.map e.toMonoidHom).map G.subtype)) :
    HasFourLabelCentralQuotient (U ⧸ N) := by
  have hc := List.all_eq_true.mp centralCosetRows_checked row hr
  obtain ⟨S, _, hindex, haxis, hsize⟩ := centralCosetCheck_core (N.map e.toMonoidHom) hg hn hc
  exact centralQuotient_of_coset e N S hindex haxis hsize

theorem centralCosetRows_hasCentralAxisEight {n : ℕ}
    (H : Subgroup (Perm (Fin n))) (U : Subgroup (Perm (Fin 8))) (u : Fin 8 ↪ Fin n)
    (hu : InducesLocalAction H u U) (N : Subgroup U) [N.Normal]
    (hN : localKernel H u U = N) {G : Subgroup Element} (e : U ≃* G)
    {row : Mask × Mask × Mask × Mask} (hr : row ∈ centralCosetRows) (hg : Matches row.1 G)
    (hn : Matches row.2.1 ((N.map e.toMonoidHom).map G.subtype)) :
    HasCentralBinaryAxisEight H :=
  ⟨U, u, hu, ⟨N, inferInstance⟩, hN, centralCosetRows_sound e N hr hg hn⟩

end Erdos1162.TreeSylowEight
end M782

section M788
open Equiv

namespace Erdos1162.TreeSylowEight

structure ShortAxisWitness where
  axis : Mask
  first : Mask
  second : Mask
  tests : List Element

private def allNatLtSA (p : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | k + 1 => p k && allNatLtSA p k

private theorem allNatLtSA_eq_true {p : ℕ → Bool} {n : ℕ} :
    allNatLtSA p n = true ↔ ∀ k < n, p k = true := by
  induction n with
  | zero => simp [allNatLtSA]
  | succ k ih =>
    simp only [allNatLtSA, Bool.and_eq_true, ih]
    constructor
    · rintro ⟨hk, hlt⟩ i hi
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h | rfl
      · exact hlt i h
      · exact hk
    · intro h
      exact ⟨h k (Nat.lt_succ_self k), fun i hi => h i (Nat.lt_succ_of_lt hi)⟩

private def anyNatLt (p : ℕ → Bool) : ℕ → Bool
  | 0 => false
  | k + 1 => p k || anyNatLt p k

private theorem anyNatLt_eq_true {p : ℕ → Bool} {n : ℕ} :
    anyNatLt p n = true ↔ ∃ k < n, p k = true := by
  induction n with
  | zero => simp [anyNatLt]
  | succ k ih =>
    simp only [anyNatLt, Bool.or_eq_true, ih]
    constructor
    · rintro (hk | ⟨i, hi, hp⟩)
      · exact ⟨k, Nat.lt_succ_self k, hk⟩
      · exact ⟨i, Nat.lt_succ_of_lt hi, hp⟩
    · rintro ⟨i, hi, hp⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h | rfl
      · exact Or.inr ⟨i, h, hp⟩
      · exact Or.inl hp

private theorem maskLe_of_nat {a b : Mask} (h : ((a.toNat &&& b.toNat) == a.toNat) = true) :
    maskLe a b = true := by
  unfold maskLe
  exact beq_iff_eq.mpr (BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_and]; exact beq_iff_eq.mp h))

private theorem maskLe_to_nat {a b : Mask} (h : maskLe a b = true) :
    ((a.toNat &&& b.toNat) == a.toNat) = true := by
  unfold maskLe at h
  exact beq_iff_eq.mpr (by rw [← BitVec.toNat_and, beq_iff_eq.mp h])

private def maskSubgroupCheckNat (m : ℕ) : Bool :=
  m.testBit 0 &&
    allNatLtSA (fun x => !m.testBit x ||
      allNatLtSA (fun y => !m.testBit y || m.testBit (productFastNat x (inverseFastNat y))) 128) 128

private theorem maskSubgroupCheck_of_nat (m : Mask) (h : maskSubgroupCheckNat m.toNat = true) :
    maskSubgroupCheck m = true := by
  simp only [maskSubgroupCheckNat, Bool.and_eq_true, allNatLtSA_eq_true] at h
  obtain ⟨h0, hall⟩ := h
  simp only [maskSubgroupCheck, Bool.and_eq_true]
  refine ⟨h0, List.all_eq_true.mpr fun x hx => List.all_eq_true.mpr fun y hy => ?_⟩
  have hx' : m.toNat.testBit x.val.val = true := (mem_packetElements m x).mp hx
  have hy' : m.toNat.testBit y.val.val = true := (mem_packetElements m y).mp hy
  have h1 := hall x.val.val x.val.isLt
  simp only [hx', Bool.not_true, Bool.false_or, allNatLtSA_eq_true] at h1
  have h2 := h1 y.val.val y.val.isLt
  simp only [hy', Bool.not_true, Bool.false_or] at h2
  exact h2

def ShortAxisWitness.check (gm : Mask) (r : ShortAxisWitness) : Bool :=
  let gmn := gm.toNat
  let fn := r.first.toNat
  let sn := r.second.toNat
  let an := r.axis.toNat
  let gmc := maskCard gm
  (fn == gmn || maskSubgroupCheckNat fn) &&
    (sn == gmn || maskSubgroupCheckNat sn) &&
    ((fn &&& gmn) == fn) && ((sn &&& gmn) == sn) && r.tests.all (fun x => gmn.testBit x.val.val) &&
    allNatLtSA (fun x =>
      !gmn.testBit x || an.testBit x || r.tests.any fun y =>
        let c := productFastNat (productFastNat y.val.val x) (inverseFastNat y.val.val)
        !fn.testBit c || !sn.testBit c) 128 &&
    decide (gmc / maskCard r.first + gmc / maskCard r.second ≤ 7)

private theorem maskSubgroupCheck_of_matches {G : Subgroup Element} {gm : Mask}
    (hg : Matches gm G) : maskSubgroupCheck gm = true := by
  simp only [maskSubgroupCheck, Bool.and_eq_true]
  refine ⟨(hg _).mpr G.one_mem, ?_⟩
  apply List.all_eq_true.mpr
  intro x hx
  apply List.all_eq_true.mpr
  intro y hy
  exact (hg _).mpr (G.mul_mem ((hg _).mp ((mem_packetElements _ _).mp hx))
    (G.inv_mem ((hg _).mp ((mem_packetElements _ _).mp hy))))

theorem ShortAxisWitness.pairCheck {G : Subgroup Element} {gm : Mask} {r : ShortAxisWitness}
    (hg : Matches gm G) (hr : r.check gm = true) :
    shortCosetPairCheck gm r.axis r.first r.second = true := by
  unfold ShortAxisWitness.check at hr
  dsimp only at hr
  simp only [Bool.and_eq_true, allNatLtSA_eq_true, decide_eq_true_eq] at hr
  obtain ⟨⟨⟨⟨⟨⟨hS, hT⟩, hSG⟩, hTG⟩, hTest⟩, hShort⟩, hSize⟩ := hr
  have hSub (m : Mask) (h : (m.toNat == gm.toNat || maskSubgroupCheckNat m.toNat) = true) :
      maskSubgroupCheck m = true := by
    rcases Bool.or_eq_true_iff.mp h with he | he
    · rw [BitVec.eq_of_toNat_eq (beq_iff_eq.mp he)]
      exact maskSubgroupCheck_of_matches hg
    · exact maskSubgroupCheck_of_nat m he
  simp only [shortCosetPairCheck, Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨⟨⟨⟨⟨hSub _ hS, hSub _ hT⟩, maskLe_of_nat hSG⟩, maskLe_of_nat hTG⟩, ?_⟩, hSize⟩
  apply List.all_eq_true.mpr
  intro x hx
  have hx' : gm.toNat.testBit x.val.val = true := (mem_packetElements gm x).mp hx
  have h1 := hShort x.val.val x.val.isLt
  simp only [hx', Bool.not_true, Bool.false_or] at h1
  rcases Bool.or_eq_true_iff.mp h1 with hN | hCore
  · exact Bool.or_eq_true_iff.mpr (Or.inl hN)
  · apply Bool.or_eq_true_iff.mpr
    right
    obtain ⟨y, hy, hbad⟩ := List.any_eq_true.mp hCore
    exact List.any_eq_true.mpr ⟨y, (mem_packetElements gm y).mpr
      (List.all_eq_true.mp hTest y hy), hbad⟩

structure ShortAxisBlock where
  ambient : Mask
  tests : List Element
  short : List ShortAxisWitness
  remaining : List Mask

def shortAxisFailsNormal (tests : List Element) (nm : Mask) : Bool :=
  let nmn := nm.toNat
  tests.any fun x =>
    let xv := x.val.val
    let ixv := inverseFastNat xv
    anyNatLt (fun y => nmn.testBit y && !nmn.testBit (productFastNat (productFastNat xv y) ixv)) 128

private theorem shortAxisFailsNormal_eq_false {G : Subgroup Element} {gm nm : Mask}
    (N : Subgroup G) [N.Normal] (hg : Matches gm G) (hn : Matches nm (N.map G.subtype))
    {tests : List Element} (ht : tests.all (fun x => gm.toNat.testBit x.val.val) = true) :
    shortAxisFailsNormal tests nm = false := by
  apply Bool.eq_false_iff.mpr
  intro he
  unfold shortAxisFailsNormal at he
  dsimp only at he
  obtain ⟨x, hx, he⟩ := List.any_eq_true.mp he
  obtain ⟨y, hy, he⟩ := anyNatLt_eq_true.mp he
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at he
  let a : G := ⟨x, (hg _).mp (List.all_eq_true.mp ht x hx)⟩
  let ye : Element := ⟨⟨y, hy⟩⟩
  obtain ⟨b, hb, hbe⟩ := (hn ye).mp he.1
  have hc : x * ye * x⁻¹ ∈ N.map G.subtype :=
    ⟨a * b * a⁻¹, Subgroup.Normal.conj_mem b hb a, by rw [← hbe]; rfl⟩
  have hmem : nm.toNat.testBit (productFastNat (productFastNat x.val.val y) (inverseFastNat x.val.val)) = true :=
    (hn (x * ye * x⁻¹)).mpr hc
  rw [hmem] at he
  exact Bool.noConfusion he.2

def ShortAxisBlock.check (b : ShortAxisBlock) : Bool :=
  let amn := b.ambient.toNat
  let amc := maskCard b.ambient
  b.tests.all (fun x => amn.testBit x.val.val) &&
    b.short.all (fun r => r.check b.ambient) &&
    fastMasks.all (fun nm =>
      let nmn := nm.toNat
      !((nmn &&& amn) == nmn) || decide (amc / maskCard nm ≤ 7) ||
      b.short.any (fun r => (r.axis.toNat &&& nmn) == r.axis.toNat) || b.remaining.contains nm ||
      shortAxisFailsNormal b.tests nm)

theorem ShortAxisBlock.sound (b : ShortAxisBlock) (hb : b.check = true)
    {G : Subgroup Element} (N : Subgroup G) [N.Normal] {nm : Mask}
    (hg : Matches b.ambient G) (hn : Matches nm (N.map G.subtype))
    (hnm : nm ∈ fastMasks) (hsub : maskLe nm b.ambient = true) :
    (∃ p : G →* Perm (Fin 7), p.ker ≤ N) ∨ nm ∈ b.remaining := by
  unfold ShortAxisBlock.check at hb
  dsimp only at hb
  simp only [Bool.and_eq_true] at hb
  obtain ⟨⟨hTests, hRows⟩, hCover⟩ := hb
  have hCov := List.all_eq_true.mp hCover nm hnm
  rw [maskLe_to_nat hsub, shortAxisFailsNormal_eq_false N hg hn hTests] at hCov
  simp only [Bool.not_true, Bool.false_or, Bool.or_false, Bool.or_eq_true, decide_eq_true_eq,
    List.contains_iff_mem, maskCard_eq] at hCov
  rcases hCov with (hSmall | hRow) | hRest
  · left
    have hCard : Nat.card (G ⧸ N) ≤ 7 := by
      rw [← Subgroup.index_eq_card, Subgroup.index_eq_card_div, ← matches_card hg,
        ← N.card_map_of_injective G.subtype_injective, ← matches_card hn]
      exact hSmall
    let Q := G ⧸ N
    let e := Finite.equivFin Q
    let j : Fin (Nat.card Q) ↪ Fin 7 := Fin.castLEEmb hCard
    let f := (Perm.viaEmbeddingHom j).comp (e.permCongrHom.toMonoidHom.comp (MulAction.toPermHom Q Q))
    have hf : Function.Injective f := (Perm.viaEmbeddingHom_injective j).comp
      (e.permCongrHom.injective.comp MulAction.toPerm_injective)
    refine ⟨f.comp (QuotientGroup.mk' N), ?_⟩
    rw [MonoidHom.ker_comp_of_injective _ _ hf, QuotientGroup.ker_mk']
  · left
    obtain ⟨r, hr, hrle⟩ := List.any_eq_true.mp hRow
    have hrCheck := ShortAxisWitness.pairCheck hg (List.all_eq_true.mp hRows r hr)
    have hc : shortCosetPairCheck b.ambient nm r.first r.second = true := by
      simp only [shortCosetPairCheck, Bool.and_eq_true, decide_eq_true_eq] at hrCheck ⊢
      obtain ⟨⟨⟨⟨⟨hS, hT⟩, hSG⟩, hTG⟩, hShort⟩, hSize⟩ := hrCheck
      refine ⟨⟨⟨⟨⟨hS, hT⟩, hSG⟩, hTG⟩, ?_⟩, hSize⟩
      apply List.all_eq_true.mpr
      intro x hx
      exact Bool.or_eq_true_iff.mpr ((Bool.or_eq_true_iff.mp
        (List.all_eq_true.mp hShort x hx)).imp (maskLe_sound (maskLe_of_nat hrle)) id)
    exact shortCosetPairCheck_sound N hg hn hc
  · exact Or.inr hRest

end Erdos1162.TreeSylowEight
end M788

section M882
open Equiv Filter
open scoped BigOperators

namespace Erdos1162

private theorem odd_critical_cover_forward_bound : OddFamilyPolynomialForwardBound
    (fun n H => HasOddCriticalOrbitCover H ∧ actualOrbitCount H 1 + actualOrbitCount H 3 = 1 ∧
      H ∉ Set.range (configurationEmbedding n)) := by
  intro k
  obtain ⟨C,hC,hrow⟩ := odd_noncanonical_orbit_cover_polynomial k
  refine ⟨C,hC,?_⟩
  filter_upwards [hrow] with n hrow
  intro hn
  exact (hrow hn).trans (le_mul_of_one_le_right
    (div_nonneg hC (by positivity))
    (le_add_of_nonneg_right (Finset.sum_nonneg fun m _ => familyRatio_nonneg m _)))

theorem odd_noncanonical_marker_polynomial (W : ℕ)
    (hEven : EvenRemainderHasPolynomialForwardBounds)
    (hBinary : EvenFamilyPolynomialForwardBound (fun _ H => DirectBoundedBinaryError W H)) :
    OddFamilyPolynomialForwardBound
      (fun n H => HasOrbitCutoff W H ∧ FitsDirectMarkerProfile H ∧
        H ∉ Set.range (configurationEmbedding n)) := by
  have hpositive := odd_positive_marker_defect_polynomial hEven
  have hzero := direct_odd_zeroDefect_binary_polynomial W hBinary
  apply (hpositive.union (hzero.union odd_critical_cover_forward_bound)).mono
  rintro n hn H ⟨hW,hfit,hrem⟩
  by_cases hdefect : HasDirectPositiveMarkerDefect H
  · exact Or.inl hdefect
  apply Or.inr
  by_cases hcover : HasOddCriticalOrbitCover H
  · have hone : actualOrbitCount H 1 + actualOrbitCount H 3 = 1 := by
      rcases direct_odd_zero_defect_marker_counts H hn hfit hdefect with h | h <;> omega
    exact Or.inr ⟨hcover,hone,hrem⟩
  · exact Or.inl ⟨hW,hfit,hdefect,hcover⟩

def OutsideDirectOddMarkerFrontier (W n : ℕ) (H : Subgroup (Perm (Fin n))) : Prop :=
  HasOrbitCutoff W H ∧ H ∉ Set.range (configurationEmbedding n) ∧
    ¬ HasCommonFixedPoint H ∧ ¬ FitsDirectMarkerProfile H

theorem odd_noncanonical_bounded_polynomial_of_outside_marker (W : ℕ)
    (hEven : EvenRemainderHasPolynomialForwardBounds)
    (hBinary : EvenFamilyPolynomialForwardBound (fun _ H => DirectBoundedBinaryError W H))
    (houtside : OddFamilyPolynomialForwardBound (OutsideDirectOddMarkerFrontier W)) :
    OddFamilyPolynomialForwardBound
      (fun n H => HasOrbitCutoff W H ∧ H ∉ Set.range (configurationEmbedding n)) := by
  apply ((odd_noncanonical_marker_polynomial W hEven hBinary).union
    ((odd_nonbinary_fixed_point_polynomial hEven).union houtside)).mono
  rintro n _ H ⟨hW,hrem⟩
  by_cases hfit : FitsDirectMarkerProfile H
  · exact Or.inl ⟨hW,hfit,hrem⟩
  apply Or.inr
  by_cases hfix : HasCommonFixedPoint H
  · exact Or.inl ⟨hfix,fun hbin => hfit (fun o =>
      Or.inl ((hasBinaryOrbitFactors_iff_isPGroup H).mpr hbin o))⟩
  · exact Or.inr ⟨hW,hrem,hfix,hfit⟩

end Erdos1162
end M882

section M939
open Equiv Filter MulAction
open scoped BigOperators

namespace Erdos1162

theorem exponential_average_odd_polynomial
    {P : (n : ℕ) → Subgroup (Perm (Fin n)) → Prop} {C c : ℝ}
    (hC : 0 ≤ C) (hc : 0 < c)
    (hrow : ∀ᶠ n : ℕ in atTop, Odd n → subgroupFamilyRatio n (P n) ≤
      C*(2:ℝ)^(-c*n)/n * ∑ m ∈ Finset.range n, (fun n : ℕ => subgroupFamilyRatio n (fun _ => True)) m) :
    OddFamilyPolynomialForwardBound P := by
  intro k
  refine ⟨C*(2:ℝ)^k,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop 1,hrow,eventually_shifted_pow_le_mul_two_rpow 1 k hc]
    with n hn hrow hpol
  intro ho
  replace hpol : ((n+1:ℕ):ℝ)^k*(2:ℝ)^(-c*n) ≤ ((1+1:ℕ):ℝ)^k*(2:ℝ)^(-(c/2)*n) := by
    have h := mul_le_mul_of_nonneg_right hpol (by positivity : (0:ℝ) ≤ (2:ℝ)^(-c*n))
    rwa [mul_assoc,← Real.rpow_add (by norm_num),show c*n/2+-c*n = -(c/2)*n by ring] at h
  have hnR : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hhalf : (2:ℝ)^(-(c/2)*n) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (Nat.cast_nonneg _))
  have hb : (2:ℝ)^(-c*n) ≤ (2:ℝ)^k/((n+1:ℕ):ℝ)^k := by
    apply (le_div_iff₀ (by positivity)).mpr
    rw [mul_comm]
    exact hpol.trans (by
      simpa using mul_le_of_le_one_right (show 0 ≤ (2:ℝ)^k by positivity) hhalf)
  have hsum : 0 ≤ ∑ m ∈ Finset.range n, (fun n : ℕ => subgroupFamilyRatio n (fun _ => True)) m :=
    Finset.sum_nonneg (fun m _ => familyRatio_nonneg m _)
  calc
    _ ≤ C*(2:ℝ)^(-c*n)/n * ∑ m ∈ Finset.range n, (fun n : ℕ => subgroupFamilyRatio n (fun _ => True)) m := hrow ho
    _ ≤ (C*((2:ℝ)^k/((n+1:ℕ):ℝ)^k))*(1+∑ m ∈ Finset.range n,(fun n : ℕ => subgroupFamilyRatio n (fun _ => True)) m) :=
      mul_le_mul ((div_le_self (by positivity) hnR).trans (mul_le_mul_of_nonneg_left hb hC))
        (le_add_of_nonneg_left zero_le_one) hsum (by positivity)
    _ = _ := by ring

theorem odd_family_polynomial_exists_finite {T : Type} [Finite T]
    (P : T → (n : ℕ) → Subgroup (Perm (Fin n)) → Prop)
    (hP : ∀ t, OddFamilyPolynomialForwardBound (P t)) :
    OddFamilyPolynomialForwardBound (fun n H => ∃ t, P t n H) := by
  classical
  let : Fintype T := Fintype.ofFinite _
  intro k
  choose K hK hrow using fun t => hP t k
  refine ⟨∑ t, K t,Finset.sum_nonneg (fun t _ => hK t),?_⟩
  filter_upwards [Filter.eventually_all.mpr hrow] with n hn
  intro ho
  let Src := {H : Subgroup (Perm (Fin n)) // ∃ t, P t n H}
  let Rows (t : T) := {H : Subgroup (Perm (Fin n)) // P t n H}
  let mark (H : Src) : Σ t : T, Rows t := ⟨H.property.choose,H.val,H.property.choose_spec⟩
  have hi : Function.Injective mark := fun _ _ h =>
    Subtype.ext (congrArg (fun x : Σ t : T, Rows t => x.2.val) h)
  have hcount := Nat.card_le_card_of_injective mark hi
  rw [Nat.card_sigma] at hcount
  have hreal : (Nat.card Src : ℝ) ≤ ∑ t, (Nat.card (Rows t) : ℝ) := by exact_mod_cast hcount
  rw [subgroupFamilyRatio]
  apply (div_le_div_of_nonneg_right hreal (subgroupCountBenchmark_pos n).le).trans
  rw [Finset.sum_div]
  simp only [subgroupFamilyRatio] at hn
  apply (Finset.sum_le_sum (fun t _ => hn t ho)).trans_eq
  rw [← Finset.sum_mul,← Finset.sum_div]
  rfl

private theorem cyclic_four_comparator_odd_polynomial
    (U : Subgroup (Perm (Fin 5))) (V : Subgroup (Perm (Fin 4)))
    [IsPretransitive V (Fin 4)] [IsCyclic V] (hV : Nat.card V = 4) (D : ℕ)
    (hcomp : ∀ (b : ℕ) (J : Subgroup (Perm (Fin b))),
      Nat.card (OrbitQuotientMap J U) ≤ D*5^(b/5) + Nat.card (OrbitQuotientMap J V))
    (heven : EvenRemainderHasPolynomialForwardBounds) :
    OddFamilyPolynomialForwardBound (fun _ H => ∃ u, InducesLocalAction H u U) := by
  let P (n : ℕ) (H : Subgroup (Perm (Fin n))) := ∃ u, InducesLocalAction H u V
  obtain ⟨K,hK,hbound⟩ := five_additive_quotient_comparison_marked_predecessor U V D 1 P
    (fun _ _ h => h) (fun b J => by simpa only [one_mul] using hcomp b J)
  let q (n : ℕ) : ℝ := 64*((n+1:ℕ):ℝ)^8*subgroupFamilyRatio (n-1) (P (n-1))
  have hq := odd_forward_row_of_even_predecessor (fun n : ℕ => subgroupFamilyRatio n (fun _ => True))
    (fun n => subgroupFamilyRatio n (P n)) q (fun n => familyRatio_nonneg n _)
    8 64 (by norm_num) (.of_forall fun _ _ => le_rfl) ?_
  swap
  · intro k
    obtain ⟨C,hC,hRow⟩ := heven k
    refine ⟨C,hC,?_⟩
    filter_upwards [hRow] with n hRow
    intro hn
    exact (familyRatio_mono n (fun H ⟨u,hu⟩ =>
      even_regular_cyclic_four_not_canonical hn V hV H u hu)).trans (hRow hn)
  intro k
  obtain ⟨C,hC,hCbound⟩ := hq k
  refine ⟨K*(2:ℝ)^k+C,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop 1,hbound,hCbound,
    eventually_shifted_pow_le_mul_two_rpow 1 k (show 0 < (1/256:ℝ) by norm_num)]
    with n hn hbound hCbound hpol
  intro ho
  have hparity : (n-1)%2 = 0 := by
    obtain ⟨i,hi⟩ := ho
    omega
  have hbound' : subgroupFamilyRatio n (fun H => ∃ u, InducesLocalAction H u U) ≤
      K*(2:ℝ)^(-(1/256:ℝ)*n)/n*(∑ m ∈ Finset.range n,(fun n : ℕ => subgroupFamilyRatio n (fun _ => True)) m) + q n := by
    simpa only [q,hparity,Nat.cast_zero,zero_div,neg_zero,zero_mul,Real.rpow_zero,mul_one,
      Nat.cast_one] using hbound
  have hnR : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hhalf : (2:ℝ)^(-((1/256:ℝ)/2)*n) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
      (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (Nat.cast_nonneg _))
  let d : ℝ := ((n+1:ℕ):ℝ)^k
  let S : ℝ := 1+∑ m ∈ Finset.range n,(fun n : ℕ => subgroupFamilyRatio n (fun _ => True)) m
  replace hpol : d*(2:ℝ)^(-(1/256:ℝ)*n) ≤ ((1+1:ℕ):ℝ)^k*(2:ℝ)^(-((1/256:ℝ)/2)*n) := by
    have h := mul_le_mul_of_nonneg_right hpol (by positivity : (0:ℝ) ≤ (2:ℝ)^(-(1/256:ℝ)*n))
    rwa [mul_assoc,← Real.rpow_add (by norm_num),
      show (1/256:ℝ)*n/2+-(1/256:ℝ)*n = -((1/256:ℝ)/2)*n by ring] at h
  have hb : (2:ℝ)^(-(1/256:ℝ)*n) ≤ (2:ℝ)^k/d := by
    apply (le_div_iff₀ (by dsimp [d]; positivity)).mpr
    rw [mul_comm]
    exact hpol.trans (by
      simpa using mul_le_of_le_one_right (show 0 ≤ (2:ℝ)^k by positivity) hhalf)
  have hs : 0 ≤ ∑ m ∈ Finset.range n,(fun n : ℕ => subgroupFamilyRatio n (fun _ => True)) m :=
    Finset.sum_nonneg (fun m _ => familyRatio_nonneg m _)
  calc
    _ ≤ K*(2:ℝ)^(-(1/256:ℝ)*n)/n * (∑ m ∈ Finset.range n,(fun n : ℕ => subgroupFamilyRatio n (fun _ => True)) m) + q n := hbound'
    _ ≤ (K*((2:ℝ)^k/d))*S+C/d*S := add_le_add
      (mul_le_mul ((div_le_self (by positivity) hnR).trans (mul_le_mul_of_nonneg_left hb hK))
        (le_add_of_nonneg_left zero_le_one) hs (by dsimp [d]; positivity)) (hCbound ho)
    _ = _ := by change _ = (K*(2:ℝ)^k+C)/d*S; ring

theorem normal_five_cycle_local_action_polynomial
    (U : Subgroup (Perm (Fin 5))) (P : Subgroup U) [P.Normal] (hP : Nat.card P = 5) :
    EvenFamilyPolynomialForwardBound (fun _ H => ∃ u, InducesLocalAction H u U) ∧
      (EvenRemainderHasPolynomialForwardBounds →
        OddFamilyPolynomialForwardBound (fun _ H => ∃ u, InducesLocalAction H u U)) := by
  let D := Nat.card (U ≃* U)+1
  obtain ⟨hcyclic,horder⟩ := five_cycle_normal_quotient_cyclic_and_card U P hP
  by_cases hQ : Nat.card (U ⧸ P) ≤ 2
  · obtain ⟨V,_,_,hV⟩ := normal_cycle_five_quotient_comparison U P hP hQ
    obtain ⟨K,hK,h⟩ := five_additive_quotient_comparison_forward_row U V D 1 (by decide)
      (fun b J => by simpa only [D,one_mul] using hV b J)
    exact ⟨EvenFamilyPolynomialForwardBound.of_exponential_average hK
      (by norm_num : 0 < (1/256:ℝ)) (h.mono fun _ h _ => h),
      fun _ => exponential_average_odd_polynomial hK
        (by norm_num : 0 < (1/256:ℝ)) (h.mono fun _ h _ => h)⟩
  have hQ' : Nat.card (U ⧸ P) = 4 := by
    rcases horder with h | h | h <;> omega
  obtain ⟨V,⟨e⟩,htrans,hV⟩ := normal_cycle_five_quotient_comparison U P hP hQ'.le
  let : IsPretransitive V (Fin 4) := htrans hQ'
  let : IsCyclic (U ⧸ P) := hcyclic
  let : IsCyclic V := isCyclic_of_surjective e.toMonoidHom e.surjective
  have hcard : Nat.card V = 4 := (Nat.card_congr e.toEquiv).symm.trans hQ'
  obtain ⟨K,hK,h⟩ := five_additive_quotient_comparison_even_forward_row U V D 1 (by decide)
    (fun b J => by simpa only [D,one_mul] using hV b J)
  exact ⟨EvenFamilyPolynomialForwardBound.of_exponential_average hK
      (by norm_num : 0 < (1/256:ℝ)) h,
    cyclic_four_comparator_odd_polynomial U V hcard D hV⟩

private theorem transitive_five_local_action_polynomial
    (U : Subgroup (Perm (Fin 5))) [IsPretransitive U (Fin 5)]
    (hcoarse : ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop,
      (Nat.card (Subgroup (Perm (Fin n))):ℝ) ≤ (2:ℝ)^((1/16+δ)*(n:ℝ)^2)) :
    EvenFamilyPolynomialForwardBound (fun _ H => ∃ u, InducesLocalAction H u U) ∧
      (EvenRemainderHasPolynomialForwardBounds →
        OddFamilyPolynomialForwardBound (fun _ H => ∃ u, InducesLocalAction H u U)) := by
  rcases prime_degree_normal_cycle_or_strict_cover (by decide : Nat.Prime 5) (by decide) U with h | h
  · obtain ⟨P,hP,hcard⟩ := h
    let := hP
    exact normal_five_cycle_local_action_polynomial U P hcard
  · obtain ⟨K,hK,h⟩ := strict_semisimple_cover_forward_row U h hcoarse
    exact ⟨EvenFamilyPolynomialForwardBound.of_exponential_average hK
      (by norm_num : 0 < (1/256:ℝ)) (h.mono fun _ h _ => h),
      fun _ => exponential_average_odd_polynomial hK
        (by norm_num : 0 < (1/256:ℝ)) (h.mono fun _ h _ => h)⟩

theorem transitive_five_even_polynomial
    (hcoarse : ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop,
      (Nat.card (Subgroup (Perm (Fin n))):ℝ) ≤ (2:ℝ)^((1/16+δ)*(n:ℝ)^2)) :
    EvenFamilyPolynomialForwardBound (fun _ H => HasTransitiveOrbit 5 H) := by
  let T := {U : Subgroup (Perm (Fin 5)) // IsPretransitive U (Fin 5)}
  let P (t : T) (n : ℕ) (H : Subgroup (Perm (Fin n))) := ∃ u, InducesLocalAction H u t.val
  have hrows := even_family_polynomial_exists_finite P (fun t => by
    let := t.property
    exact (transitive_five_local_action_polynomial t.val hcoarse).1)
  apply hrows.mono
  rintro n _ H ⟨U,ht,u,hu⟩
  exact ⟨⟨U,ht⟩,u,hu⟩

theorem transitive_five_odd_polynomial
    (hcoarse : ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop,
      (Nat.card (Subgroup (Perm (Fin n))):ℝ) ≤ (2:ℝ)^((1/16+δ)*(n:ℝ)^2))
    (heven : EvenRemainderHasPolynomialForwardBounds) :
    OddFamilyPolynomialForwardBound (fun _ H => HasTransitiveOrbit 5 H) := by
  let T := {U : Subgroup (Perm (Fin 5)) // IsPretransitive U (Fin 5)}
  let P (t : T) (n : ℕ) (H : Subgroup (Perm (Fin n))) := ∃ u, InducesLocalAction H u t.val
  have hrows := odd_family_polynomial_exists_finite P (fun t => by
    let := t.property
    exact (transitive_five_local_action_polynomial t.val hcoarse).2 heven)
  apply hrows.mono
  rintro n _ H ⟨U,ht,u,hu⟩
  exact ⟨⟨U,ht⟩,u,hu⟩

end Erdos1162
end M939

section M966
open Equiv MulAction

namespace Erdos1162

theorem transitive_six_actual_orbit_partition {n : ℕ} {H : Subgroup (Perm (Fin n))}
    (h : HasTransitiveOrbit 6 H) :
    HasPrimitiveSixAction H ∨ HasOriginalThreePairSixAction H ∨ HasOriginalTwoTripleSixAction H := by
  obtain ⟨U,hU,u,hu⟩ := h
  by_cases hp : IsPreprimitive U (Fin 6)
  · exact Or.inl ⟨U,hp,u,hu⟩
  let : IsPretransitive U (Fin 6) := hU
  let x : Fin 6 := 0
  obtain ⟨D,hD⟩ := exists_isMinimalBlock hp x
  have hf := hD.two_le_card
  have ht := hD.two_le_card_blockSystem
  have hprod : Nat.card D * Nat.card (blockSystem U D) = 6 := by
    simpa only [Nat.card_fin] using hD.card_mul_card_blockSystem
  have hd : Nat.card D ∣ 6 := ⟨Nat.card (blockSystem U D),hprod.symm⟩
  have hm := Nat.le_of_dvd (by decide : 0 < 6) hd
  have hcases : Nat.card D = 2 ∨
      (Nat.card D = 3 ∧ Nat.card (blockSystem U D) = 2) := by
    interval_cases Nat.card D <;> omega
  rcases hcases with h2 | ⟨h3,hb⟩
  · exact Or.inr (Or.inl ⟨U,⟨hU,x,D,hD,h2⟩,u,hu⟩)
  · exact Or.inr (Or.inr ⟨U,hU,⟨x,D,hD,h3,hb⟩,u,hu⟩)

theorem transitive_six_even_polynomial_of_three_pairs
    (hpair : EvenFamilyPolynomialForwardBound (fun _ H => HasOriginalThreePairSixAction H)) :
    EvenFamilyPolynomialForwardBound (fun _ H => HasTransitiveOrbit 6 H) :=
  (primitive_six_even_polynomial.union (hpair.union two_triple_six_even_polynomial)).mono
    (fun _ _ _ h => transitive_six_actual_orbit_partition h)

theorem transitive_six_even_polynomial :
    EvenFamilyPolynomialForwardBound (fun _ H => HasTransitiveOrbit 6 H) :=
  transitive_six_even_polynomial_of_three_pairs evenFamilyPolynomialForwardBound_hasOriginalThreePairSixAction

end Erdos1162
end M966

section M1039
open Equiv MulAction

namespace Erdos1162

theorem primitive_nine_affine_or_strict_cover_or_two_prime
    (U : Subgroup (Perm (Fin 9))) (hU : IsPreprimitive U (Fin 9)) :
    IsPrimitiveAffineNineAction U ∨ HasStrictSemisimpleCover U ∨
    ∃ M : Subgroup U, M.Normal ∧ ¬ IsMulCommutative M ∧
      (∀ N : Subgroup U, N.Normal → N ≤ M → N = ⊥ ∨ N = M) ∧
      ∃ a b : ℕ, Nat.card M = 2^a*3^b := by
  let := hU
  obtain ⟨g,hg⟩ := exists_smul_eq U (0 : Fin 9) 1
  have hg' : g ≠ 1 := by
    intro he
    rw [he,one_smul] at hg
    exact (by decide : (0 : Fin 9) ≠ 1) hg
  let : Nontrivial U := ⟨⟨g,1,hg'⟩⟩
  obtain ⟨M,hM,hne,hmin⟩ := exists_nontrivial_minimal_normal_subgroup U
  let := hM
  by_cases hc : IsMulCommutative M
  · exact Or.inl ⟨hU,M,hM,hc,hne,hmin⟩
  rcases hasStrictSemisimpleCover_or_card_two_three_of_primitive_nine U hU M hmin hc with h | h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr ⟨M,hM,hc,hmin,h⟩)

end Erdos1162
end M1039

section M308
open Equiv MulAction

namespace Erdos1162.BinaryNormalF

theorem degreeSixteen_excess_one_rank_and_only_whole
    (G : Subgroup (Perm (Fin 16))) [IsPretransitive G (Fin 16)]
    (hG : IsPGroup 2 G) (hexcess : HasExcess G 16 1) : Group.rank G = 5 ∧
      ∀ N : Subgroup G, N.Normal → (16 : ℝ)/4 < normalGenerationNumber N → N = ⊤ := by
  let : Group.IsNilpotent G := hG.isNilpotent
  have htop := hexcess.2 (⊤ : Subgroup G) inferInstance
  rw [normalGenerationNumber_top_eq_rank] at htop
  norm_num at htop
  have hRank : Group.rank G ≤ 5 := by exact_mod_cast htop
  have hOnly (N : Subgroup G) (hN : N.Normal) (hn : (16 : ℝ)/4 < normalGenerationNumber N) : N = ⊤ := by
    let : N.Normal := hN
    by_contra! hproper
    norm_num at hn
    have h := six_le_rank_of_five_le_normalGenerationNumber_of_card_eq_sixteen
      hG inferInstance (Nat.card_fin 16) N hproper hn
    omega
  obtain ⟨M,hM,hm⟩ := hexcess.1
  have hhigh : (16 : ℝ)/4 < normalGenerationNumber M := by rw [hm]; norm_num
  rw [hOnly M hM hhigh,normalGenerationNumber_top_eq_rank] at hm
  norm_num at hm
  exact ⟨by exact_mod_cast hm,hOnly⟩

theorem normalFTarget_degree_sixteen_of_large_top
    (hLarge : ∀ (G : Subgroup (Perm (Fin 16))) [IsPretransitive G (Fin 16)]
      (F : CyclicBlockCoordinates G 2 (Fin 8)) [IsPretransitive F.blockPerm.range (Fin 8)],
      IsPGroup 2 G → 32 < Nat.card F.blockPerm.range → Group.rank G = 5 →
      Nat.card (Group.Abelianization G) = 32 → ∀ (N : Subgroup G) [N.Normal],
      N ≤ commutator G → (¬ ∀ a b : G ⧸ N, a*b=b*a) →
      ∃ V : Subgroup (G ⧸ N), V.Normal ∧ commutatorLog V + centralizerLog V ≤ 8 ∧ centralizerLog V ≤ 4) :
    QuotientLogBoundAtDegree 16 := by
  intro G hG htrans i hi hexcess N hN hnonab hquot
  let : IsPretransitive G (Fin 16) := ⟨htrans⟩
  let : N.Normal := hN
  have hHalf : ((16 : ℕ) : ℝ)/2 = 8 := by norm_num
  have hQuarter : ((16 : ℕ) : ℝ)/4 = 4 := by norm_num
  rcases hi with rfl | rfl
  · obtain ⟨hr,hOnly⟩ := degreeSixteen_excess_one_rank_and_only_whole G hG hexcess
    obtain ⟨F,hF⟩ := exists_transitive_binary_frame_fin G hG 8 (by decide) (by simp)
    let : IsPretransitive F.blockPerm.range (Fin 8) := hF
    have hRank := hquot rfl
    have hExp := abelianization_sq_eq_one_of_excess_one hG hexcess hOnly
    have hPacket : ∃ V : Subgroup (G ⧸ N), V.Normal ∧ commutatorLog V + centralizerLog V ≤ 8 ∧ centralizerLog V ≤ 4 := by
      by_cases hsq : ∀ g : G, (F.blockPerm g)^2 = 1
      · exact F.regular_excess_one_normalF_packet hG hsq hexcess hOnly N hnonab hRank
      · by_cases htopRank : 4 ≤ Group.rank F.blockPerm.range
        · have hp := hG.of_surjective F.blockPerm.rangeRestrict F.blockPerm.rangeRestrict_surjective
          obtain ⟨e,he⟩ := degreeEight_four_le_rank_conj_finBlock F.blockPerm.range hp htopRank
          let E := F.reindex e
          let : IsPretransitive E.blockPerm.range (Fin 8) := (F.isPretransitive_reindex_iff e).mpr hF
          have hE : E.blockPerm.range = ExtraspecialBlock.finBlock := by
            change (F.reindex e).blockPerm.range = _
            rw [F.reindex_range_blockPerm]
            exact he
          exact E.extraspecial_rank_five_normalF_packet hG hE hr hExp N hRank hnonab
        · by_cases hTop : Nat.card F.blockPerm.range ≤ 32
          · exact F.small_pair_top_excess_one_normalF_packet hG hsq hTop (by omega) hexcess hOnly N hRank hnonab
          · have hAb := card_abelianization_of_sq_eq_one hG hExp
            rw [hr] at hAb
            have hND := le_commutator_of_excess_one_rank_eq hG hexcess hOnly N hRank
            exact hLarge G F hG (by omega) hr hAb N hND hnonab
    obtain ⟨V,hV,hC,hZ⟩ := hPacket
    exact ⟨V,1,hV,Or.inr (Or.inl ⟨rfl,rfl⟩),by rw [hHalf,one_mul]; exact hC,by rw [hQuarter]; exact hZ⟩
  · obtain ⟨V,hV,hC,hZ⟩ := quotientLogBound_of_hasExcess_two_of_degree_sixteen
      hG inferInstance hexcess N (fun h => hnonab h.is_comm.comm)
    exact ⟨V,5/4,hV,Or.inr (Or.inr ⟨rfl,rfl⟩),by rw [hHalf]; exact hC,by rw [hQuarter]; exact hZ⟩

theorem normalFTarget_degree_sixteen : QuotientLogBoundAtDegree 16 := by
  apply normalFTarget_degree_sixteen_of_large_top
  intro G htrans F hF hG hlarge hrank hAb N hN hND hnonab
  let : IsPretransitive G (Fin 16) := htrans
  let : IsPretransitive F.blockPerm.range (Fin 8) := hF
  let : N.Normal := hN
  exact F.large_top_rank_five_normalF_packet_of_abelianization_card hG hlarge hrank hAb N hND hnonab

end Erdos1162.BinaryNormalF
end M308

section M392
open Equiv MulAction

namespace Erdos1162.CyclicBlockCoordinates

open BinaryPermutationGeneration RegularOuterCarry

variable {X I : Type} [Finite X] [Finite I] {U : Subgroup (Perm X)}
  (F : CyclicBlockCoordinates U 2 I) [IsPretransitive F.blockPerm.range I]

theorem ten_le_rank_of_regular_full_constant
    (hcard : Nat.card I = 16) (hU : IsPGroup 2 U) (hsq : ¬ ∀ u : U, (F.blockPerm u)^2 = 1)
    (N : Subgroup U) [N.Normal] (hproper : N ≠ ⊤) (hnine : 9 ≤ normalGenerationNumber N)
    (E : CyclicBlockCoordinates F.blockPerm.range 2 (Fin 8)) (hzero : E.zeroLiftTop = ⊤)
    (hTop : E.blockPerm.range = Subgroup.closure (Set.range binaryCommonRegularTranslation))
    (hInnerK : E.normalSpace E.blockKernel le_rfl = BinaryRankTenSplitRows.Regular.innerKernel)
    (hState : (F.normalSpace (N ⊓ F.blockKernel) inf_le_right).map
      (LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2)
        (E.octetPointLabels.trans carryPointLabels).symm).toLinearMap = affinePairSumPointSpace)
    (hWitness : ∀ v : I → ZMod 2, v ∉ F.normalSpace (N ⊓ F.blockKernel) inf_le_right →
      ∃ t : Fin 3 → F.blockPerm.range, ∀ i j, i ≠ j →
        shift (t i) v + shift (t j) v ∉ binaryAugmentation F.blockPerm.range
          (F.normalSpace (N ⊓ F.blockKernel) inf_le_right)) : 10 ≤ Group.rank U := by
  let e := E.octetPointLabels.trans carryPointLabels
  let F' := F.relabelBlocks e
  let B := N ⊓ F.blockKernel
  let hB : B ≤ F.blockKernel := inf_le_right
  let hB' : B ≤ F'.blockKernel := (F.top_ker_reindexBlocks e).symm ▸ hB
  let D := relativeBurnsideDenominator B
  let M := F.normalSpace B hB
  let A := binaryAugmentation F.blockPerm.range M
  let L := LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) e.symm
  have hTop' : F'.blockPerm.range = affineFlipGeneratorGroup :=
    reindex_top_range_eq_affineFlipGeneratorGroup_of_canonical_top_kernel F E hzero hTop hInnerK
  have hState' : F'.normalSpace B hB' = affinePairSumPointSpace :=
    (F.normalSpace_reindexBlocks e B hB).trans hState
  have hLift (i : Fin 6) : ∃ u : U, F'.blockPerm u = affineFlipGeneratorPerm i :=
    F.exists_blockPerm_eq_affineFlipGeneratorPerm e hTop' i
  choose u hu using hLift
  have hGen : Subgroup.closure (Set.range fun i => F'.blockPerm.rangeRestrict (u i)) = ⊤ := by
    apply Subgroup.map_injective F'.blockPerm.range.subtype_injective
    rw [MonoidHom.map_closure,Subgroup.map_top,← Set.range_comp,Subgroup.range_subtype]
    change Subgroup.closure (Set.range fun i => F'.blockPerm (u i)) = F'.blockPerm.range
    rw [funext hu]
    exact hTop'.symm
  let hDB' : D ≤ F'.blockKernel := (relativeBurnsideDenominator_le B).trans hB'
  have hRadical' : F'.normalSpace D hDB' = constantPairSumPointSpace := by
    have hS := F'.normalSpace_stable B hB'
    rw [hState'] at hS
    rw [F'.normalSpace_relativeDenominator_eq_augmentation B hB',hState']
    exact binaryAugmentation_affinePairSumPointSpace_eq_radical_of_generators
      (fun j => F'.blockPerm.rangeRestrict (u j)) (fun j q => by
        change F'.blockPerm (u j) q = _
        rw [hu]
        rfl) hGen hS
  have hRadical : A.map L.toLinearMap = constantPairSumPointSpace := by
    have h := F.normalSpace_reindexBlocks e D ((relativeBurnsideDenominator_le B).trans hB)
    rw [F.normalSpace_relativeDenominator_eq_augmentation B hB] at h
    exact h.symm.trans hRadical'
  exact F.ten_le_rank_of_regular_outer_shape hcard hU hsq N hproper hnine e affineFlipGeneratorPerm
    (fun _ _ => rfl) hTop'.symm hWitness (Or.inr ⟨hState,hRadical⟩)

theorem ten_le_rank_of_regular_full_constant_of_layers
    (hcard : Nat.card I = 16) (hU : IsPGroup 2 U) (hsq : ¬ ∀ u : U, (F.blockPerm u)^2 = 1)
    (N : Subgroup U) [N.Normal] (hproper : N ≠ ⊤) (hnine : 9 ≤ normalGenerationNumber N)
    (E : CyclicBlockCoordinates F.blockPerm.range 2 (Fin 8)) (hzero : E.zeroLiftTop = ⊤)
    (hTop : E.blockPerm.range = Subgroup.closure (Set.range binaryCommonRegularTranslation))
    (hInnerK : E.normalSpace E.blockKernel le_rfl = BinaryRankTenSplitRows.Regular.innerKernel)
    (hL : E.pairConstantLayer (F.normalSpace (N ⊓ F.blockKernel) inf_le_right) = ⊤)
    (hS : E.pairSumLayer (F.normalSpace (N ⊓ F.blockKernel) inf_le_right) =
      BinaryRankTenSplitRows.Regular.innerKernel) : 10 ≤ Group.rank U := by
  let W := F.normalSpace (N ⊓ F.blockKernel) inf_le_right
  obtain ⟨e,c,hc,he,hrow⟩ := exists_regular_xor_chart_with_row27_of_canonical_top_kernel E hTop hInnerK
  have hh : E.pairSumLayer W = E.normalSpace E.blockKernel le_rfl := hS.trans hInnerK.symm
  have hW := E.regular_full_constant_three_orbit_witnesses_of_row27 e c hc he W hL
    (by rw [hh]; exact hrow)
  have hState := map_carryPointCoordinates_eq_affinePairSumPointSpace_of_pair_layers E W hL hS
  exact F.ten_le_rank_of_regular_full_constant hcard hU hsq N hproper hnine E hzero hTop hInnerK hState hW

end Erdos1162.CyclicBlockCoordinates
end M392

section M395
open Equiv MulAction

namespace Erdos1162.CyclicBlockCoordinates

open BinaryPermutationGeneration RegularOuterCarry
open BinaryRegularParityZeroOrbitWitness (carryRelabel carryRelabel_comp_layerCoordinateMap
  state state_comap_carryRelabel state_eq_carry_state)

variable {X I : Type} [Finite X] [Finite I] {U : Subgroup (Perm X)}
  (F : CyclicBlockCoordinates U 2 I) [IsPretransitive F.blockPerm.range I]

theorem ten_le_rank_of_regular_parity_zero
    (hcard : Nat.card I = 16) (hU : IsPGroup 2 U) (hsq : ¬ ∀ u : U, (F.blockPerm u)^2 = 1)
    (N : Subgroup U) [N.Normal] (hproper : N ≠ ⊤) (hnine : 9 ≤ normalGenerationNumber N)
    (E : CyclicBlockCoordinates F.blockPerm.range 2 (Fin 8)) (hzero : E.zeroLiftTop = ⊤)
    (hTop : E.blockPerm.range = Subgroup.closure (Set.range binaryCommonRegularTranslation))
    (hInnerK : E.normalSpace E.blockKernel le_rfl = BinaryRankTenSplitRows.Regular.innerKernel)
    (hFlat : (F.normalSpace (N ⊓ F.blockKernel) inf_le_right).map E.pairCoordinates =
      BinaryRegularParityZeroOrbitWitness.state) : 10 ≤ Group.rank U := by
  let e := E.octetPointLabels.trans carryPointLabels
  let F' := F.relabelBlocks e
  let B := N ⊓ F.blockKernel
  let hB : B ≤ F.blockKernel := inf_le_right
  let hB' : B ≤ F'.blockKernel := (F.top_ker_reindexBlocks e).symm ▸ hB
  let D := relativeBurnsideDenominator B
  let M := F.normalSpace B hB
  let A := binaryAugmentation F.blockPerm.range M
  let L := LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) e.symm
  have hL (v : I → ZMod 2) : L v = carryRelabel (E.octetPointCoordinates v) := rfl
  have hFlatIff (v : I → ZMod 2) : E.pairCoordinates v ∈ BinaryRegularParityZeroOrbitWitness.state ↔ v ∈ M := by
    rw [← hFlat]
    constructor
    · intro hv
      obtain ⟨w,hw,he⟩ := Submodule.mem_map.mp hv
      exact E.pairCoordinates_injective he ▸ hw
    · intro hv
      exact Submodule.mem_map.mpr ⟨v,hv,rfl⟩
  have hStateIff (v : I → ZMod 2) : L v ∈ constantPairSumPointSpace ↔ v ∈ M := by
    rw [← hFlatIff v, hL, E.pairCoordinates_eq_layerCoordinateMap]
    change layerCoordinateMap (carryRelabel (E.octetPointCoordinates v)) ∈ constantPairSumSpace ↔ _
    rw [← state_eq_carry_state]
    change (layerCoordinateMap.comp carryRelabel) (E.octetPointCoordinates v) ∈ state ↔ _
    rw [← carryRelabel_comp_layerCoordinateMap]
    change layerCoordinateMap (E.octetPointCoordinates v) ∈ state.comap carryRelabel ↔ _
    rw [state_comap_carryRelabel]
  have hState : M.map L.toLinearMap = constantPairSumPointSpace := by
    ext w
    obtain ⟨v,rfl⟩ := L.surjective w
    rw [hStateIff]
    constructor
    · intro hv
      obtain ⟨u,hu,he⟩ := Submodule.mem_map.mp hv
      exact L.injective he ▸ hu
    · intro hv
      exact Submodule.mem_map.mpr ⟨v,hv,rfl⟩
  have hTop' : F'.blockPerm.range = affineFlipGeneratorGroup :=
    reindex_top_range_eq_affineFlipGeneratorGroup_of_canonical_top_kernel F E hzero hTop hInnerK
  have hState' : F'.normalSpace B hB' = constantPairSumPointSpace :=
    (F.normalSpace_reindexBlocks e B hB).trans hState
  have hRadical' := normalSpace_relativeDenominator_eq_parityZeroPointRadical F' hTop' B hB' hState'
  have hRadical : A.map L.toLinearMap = parityZeroPointRadical := by
    have h := F.normalSpace_reindexBlocks e D ((relativeBurnsideDenominator_le B).trans hB)
    rw [F.normalSpace_relativeDenominator_eq_augmentation B hB] at h
    exact h.symm.trans hRadical'
  have hReg (i : Fin 3) : binaryCommonRegularTranslation i ∈ E.blockPerm.range := by
    rw [hTop]
    exact Subgroup.subset_closure (Set.mem_range_self i)
  have hWitness (v : I → ZMod 2) (hv : v ∉ M) :
      ∃ t : Fin 3 → F.blockPerm.range, ∀ i j, i ≠ j → shift (t i) v + shift (t j) v ∉ A := by
    obtain ⟨t,ht⟩ := E.exists_actual_parity_zero_three_orbit_witnesses hzero hReg hInnerK.ge v
      (fun he => hv ((hFlatIff _).mp he))
    refine ⟨t,fun i j hij hmem => ht i j hij ?_⟩
    apply (E.pairCoordinates_mem_radical_iff_point_radical _).mpr
    rw [← hL, ← hRadical]
    exact Submodule.mem_map.mpr ⟨_,hmem,rfl⟩
  exact F.ten_le_rank_of_regular_outer_shape hcard hU hsq N hproper hnine e affineFlipGeneratorPerm
    (fun j q => rfl) hTop'.symm hWitness (Or.inl ⟨hState,hRadical⟩)

end Erdos1162.CyclicBlockCoordinates
end M395

section M420
open Equiv MulAction

namespace Erdos1162

open ExtraspecialBinaryModule ElementaryEightModule BinaryPermutationGeneration

theorem exists_inner_width_four_zero_frame {X : Type} [Finite X]
    (H : Subgroup (Perm X)) [IsPretransitive H X] (hH : IsPGroup 2 H)
    (hcard : Nat.card X = 16) (hrank : 6 ≤ Group.rank H)
    (M : Submodule (ZMod 2) (X → ZMod 2)) (hM : Stable H M) (hwide : ¬ Generated H M 3) :
    ∃ E : CyclicBlockCoordinates H 2 (Fin 8), E.zeroLiftTop = ⊤ ∧
      ((∃ (e : Fin 8 ≃ BitVec 3) (c : E.blockPerm.range → BitVec 3),
        Function.Surjective c ∧ (∀ g i, e (g • i) = c g ^^^ e i) ∧
        ∀ w, maskHas (regularRows 27).mask w ↔
          decode w ∈ (E.normalSpace E.blockKernel le_rfl).map (elementaryEightLabelMap e).toLinearMap) ∨
      (E.blockPerm.range = ExtraspecialBlock.finBlock ∧ ∀ w,
        vector w ∈ E.normalSpace E.blockKernel le_rfl ↔ inMask k14Masks.1 w = true)) := by
  obtain ⟨F,hF⟩ := exists_transitive_binary_frame_fin H hH 8 (by decide) hcard
  let : IsPretransitive F.blockPerm.range (Fin 8) := hF
  by_cases hsq : ∀ u : H, (F.blockPerm u)^2 = 1
  · have ht (t : F.blockPerm.range) : t^2 = 1 := by
      obtain ⟨u,rfl⟩ := F.blockPerm.rangeRestrict_surjective t
      exact Subtype.ext (hsq u)
    obtain ⟨e,c,hc,he⟩ := elementaryEight_xor_chart (0 : Fin 8) (by simp) ht
    have hrow := F.regular_top_head_row27_of_not_generated_three hH hrank hsq e c hc he M hM hwide
    have horder := F.regular_top_card_eq_128_of_head_row27 hsq e hrow
    obtain ⟨a,hz⟩ := F.exists_zeroLiftTop_reorient_of_regular_j2 hH hrank hsq horder
    have hker : (F.reorient a).blockKernel = F.blockKernel := F.moveBasePoints_blockKernel a
    have hspace : (F.reorient a).normalSpace (F.reorient a).blockKernel le_rfl =
        F.normalSpace F.blockKernel le_rfl := by
      simpa only [hker] using F.normalSpace_reorient a F.blockKernel le_rfl
    refine ⟨F.reorient a,hz,Or.inl ?_⟩
    rw [F.top_reorient,hspace]
    exact ⟨e,c,hc,he,hrow⟩
  · obtain ⟨e,he⟩ := (F.nonelementary_top_rank_six_profile hH hrank hsq).2.2.2
    let D := F.reindex e
    let : IsPretransitive D.blockPerm.range (Fin 8) := (F.isPretransitive_reindex_iff e).mpr hF
    have hD : D.blockPerm.range = ExtraspecialBlock.finBlock := by
      change (F.reindex e).blockPerm.range = _
      rw [F.reindex_range_blockPerm]
      exact he
    obtain ⟨a,hz,hrow⟩ := D.extraspecial_k14_zero_frame_of_width_four hH hrank hD M hM hwide
    exact ⟨D.reorient a,hz,Or.inr ⟨by rwa [D.top_reorient],hrow⟩⟩

end Erdos1162
end M420

section M672
open Equiv Filter
open scoped BigOperators

namespace Erdos1162

theorem large_transitive_orbit_recurrence :
    ∃ W : ℕ, ∀ᶠ n : ℕ in atTop,
      subgroupFamilyRatio n (fun H => ∃ w ∈ Finset.Icc W n, HasTransitiveOrbit w H) ≤
        3*(2:ℝ)^(-(n:ℝ)/256)/n * ∑ m ∈ Finset.range n, subgroupFamilyRatio m (fun _ => True) :=
  large_transitive_recurrence_of_bounded_commutative_and_fibre_comparison
    bounded_commutative_wreath_rank_increment
    (bounded_fibre_wreath_comparison_of_commutative_steps
      (bounded_commutative_wreath_orbit_step_of_induced induced_uniform_eventually_small))

theorem ordinary_coarse_count_of_canonical_binary_words
    (hword : ∀ T : ℕ, ∃ A : ℝ, 0 ≤ A ∧ CanonicalBinaryFixedWordBound T A)
    (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, (Nat.card (Subgroup (Perm (Fin n))):ℝ) ≤
      (2:ℝ)^((1/16+δ)*(n:ℝ)^2) := by
  obtain ⟨W,hW⟩ := large_transitive_orbit_recurrence
  exact ordinary_coarse_count_of_large_orbit_row W 3 (by norm_num) hW
    (bounded_coarse_count_of_canonical_binary_words W (hword W)) δ hδ

end Erdos1162
end M672

section M770
open Equiv Filter MulAction

namespace Erdos1162

theorem HasBoundedWideBinaryOrbit.hasBoundedWidePairOrbit {n W : ℕ}
    {H : Subgroup (Perm (Fin n))} (hH : HasBoundedWideBinaryOrbit W H) : HasBoundedWidePairOrbit W H := by
  obtain ⟨w,U,u,hw,ht,hb,hu⟩ := hH
  let := ht
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let x : Fin w.val := ⟨0,by omega⟩
  obtain ⟨B,hB,hf⟩ := exists_prime_original_minimal_block hb x (by rw [Nat.card_fin]; omega)
  exact has_bounded_wide_pair_orbit_of_induced x hB hf (by omega) w.isLt u hu

theorem direct_bounded_binary_polynomial_of_eight_residue (W : ℕ)
    (height : EvenFamilyPolynomialForwardBound (fun _ H => DirectBoundedBinaryError W H ∧
      HasNoncriticalBinaryEightOrbit H ∧ ¬ HasShortAxisEight H ∧ ¬ HasCentralBinaryAxisEight H))
    (hcoarse : ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop,
      (Nat.card (Subgroup (Perm (Fin n))):ℝ) ≤ (2:ℝ)^((1/16+δ)*(n:ℝ)^2)) :
    EvenFamilyPolynomialForwardBound (fun _ H => DirectBoundedBinaryError W H) := by
  apply direct_bounded_binary_polynomial_of_marked_orbit_rows W height
  obtain ⟨K,hK,hrow⟩ := bounded_wide_pair_orbit_forward_row W hcoarse
  have hWide : EvenFamilyPolynomialForwardBound (fun _ H => HasBoundedWidePairOrbit W H) := by
    apply EvenFamilyPolynomialForwardBound.of_exponential_average (C := K) (c := 1/256)
      hK (by norm_num)
    filter_upwards [hrow] with n hrow
    exact fun _ => hrow
  exact hWide.mono fun _ _ _ h => h.hasBoundedWidePairOrbit

end Erdos1162
end M770

section M775
open Equiv MulAction

namespace Erdos1162

universe u v

private theorem card_conjClasses_eq_of_mulEquiv {G : Type u} {H : Type v}
    [Group G] [Group H] [Finite G] [Finite H] (e : G ≃* H) :
    Nat.card (ConjClasses G) = Nat.card (ConjClasses H) :=
  le_antisymm (Nat.card_le_card_of_surjective _ (ConjClasses.map_surjective (f := e.symm.toMonoidHom) e.symm.surjective))
    (Nat.card_le_card_of_surjective _ (ConjClasses.map_surjective (f := e.toMonoidHom) e.surjective))

theorem card_conjClasses_sq_le_three_pow_of_binary
    (hext : ∀ (G : Type u) [Group G] [Finite G] (N : Subgroup G) [N.Normal],
      Nat.card (ConjClasses G) ≤ Nat.card (ConjClasses N) * Nat.card (ConjClasses (G ⧸ N)))
    (hmass : ∀ (X : Type u) [Finite X] (V : Subgroup (Perm X)), IsPGroup 2 V →
      BinaryColouringWeight.mass (fun v : V => v.val) ≤ 3 ^ Nat.card X)
    {X : Type u} [Finite X] (U : Subgroup (Perm X)) (hU : IsPGroup 2 U) :
    Nat.card (ConjClasses U) ^ 2 ≤ 3 ^ Nat.card X := by
  suffices h : ∀ n : ℕ, ∀ (Y : Type u) [Finite Y], Nat.card Y = n →
      ∀ V : Subgroup (Perm Y), IsPGroup 2 V → Nat.card (ConjClasses V) ^ 2 ≤ 3 ^ Nat.card Y by
    exact h _ X rfl U hU
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro X _ hX U hU
    by_cases hsmall : Nat.card X ≤ 1
    · have hperm : Nat.card (Perm X) = 1 := by
        rw [Nat.card_perm]
        exact le_antisymm (Nat.factorial_le hsmall) (Nat.factorial_pos _)
      have hcard : Nat.card (ConjClasses U) ≤ 1 :=
        (Nat.card_le_card_of_surjective _ ConjClasses.mk_surjective).trans
          ((Nat.card_le_card_of_injective U.subtype U.subtype_injective).trans_eq hperm)
      exact (Nat.pow_le_pow_left hcard 2).trans (Nat.succ_le_of_lt (Nat.pow_pos (by decide)))
    by_cases htrans : IsPretransitive U X
    · let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      let I := ULift.{u} (Fin (Nat.card X / 2))
      have hI : Nat.card I = Nat.card X / 2 := by
        rw [Nat.card_ulift, Nat.card_fin]
      obtain ⟨C, _, hB⟩ := exists_cyclicBlockCoordinates_of_isPGroup (not_le.mp hsmall) htrans hU I hI
      have h := (C.card_conjClasses_le_pair_colouring_mass).trans (hmass _ _ hB)
      calc
        Nat.card (ConjClasses U) ^ 2 ≤ (3 ^ Nat.card I) ^ 2 :=
          Nat.pow_le_pow_left h 2
        _ = 3 ^ Nat.card X := by rw [← pow_mul, C.card_eq, Nat.mul_comm]
    · obtain ⟨Y, hY, hcompl⟩ := exists_subMulAction_of_not_isPretransitive htrans
      let : Nonempty Y := hY
      let : Nonempty ↥Yᶜ := hcompl
      let K := restrictionKernel U Y
      let π : K →* Perm ↥Yᶜ := MulAction.toPermHom K ↥Yᶜ
      have hπ : Function.Injective π := MulAction.toPerm_injective
      let e := MonoidHom.ofInjective hπ
      have hK := ih (Nat.card ↥Yᶜ) (hX ▸ card_compl_lt_card_of_nonempty Y) ↥Yᶜ rfl
        π.range ((hU.to_subgroup K).of_surjective e.toMonoidHom e.surjective)
      rw [← card_conjClasses_eq_of_mulEquiv e] at hK
      have hQ := ih (Nat.card Y) (hX ▸ card_lt_card_of_nonempty_compl Y) Y rfl
        (inducedGroup U Y) (hU.of_surjective _ toInducedGroup_surjective)
      rw [← card_conjClasses_eq_of_mulEquiv (quotientRestrictionKernelEquiv U Y)] at hQ
      calc
        Nat.card (ConjClasses U) ^ 2 ≤
            (Nat.card (ConjClasses K) * Nat.card (ConjClasses (U ⧸ K))) ^ 2 :=
          Nat.pow_le_pow_left (hext U K) 2
        _ ≤ 3 ^ Nat.card ↥Yᶜ * 3 ^ Nat.card Y := by
          rw [mul_pow]
          exact Nat.mul_le_mul hK hQ
        _ = 3 ^ Nat.card X := by rw [← pow_add, add_comm, card_add_card_compl Y]

theorem binaryPermutationClassSquareBound
    (hext : ∀ (G : Type) [Group G] [Finite G] (N : Subgroup G) [N.Normal],
      Nat.card (ConjClasses G) ≤ Nat.card (ConjClasses N) * Nat.card (ConjClasses (G ⧸ N)))
    (hmass : ∀ (X : Type) [Finite X] (V : Subgroup (Perm X)), IsPGroup 2 V →
      BinaryColouringWeight.mass (fun v : V => v.val) ≤ 3 ^ Nat.card X) :
    BinaryPermutationClassSquareBound := by
  intro b T hT
  simpa only [Nat.card_fin] using card_conjClasses_sq_le_three_pow_of_binary hext hmass T hT

end Erdos1162
end M775

section M783
open Equiv
open scoped commutatorElement

namespace Erdos1162.TreeSylowEight

private def centralModuloCheck (gm nm : Mask) (a : Element) : Bool :=
  (packetElements gm).all (fun b => maskHas nm ⁅b,a⁆)

private def characterCosetCheck (gm nm : Mask) (z : Element) : Bool :=
  maskHas gm z && !(maskHas nm z) && maskHas nm (z^2) &&
    centralModuloCheck gm nm z && (packetElements gm).all (fun a =>
      maskHas nm a || !(maskHas nm (a^2)) || !(centralModuloCheck gm nm a) ||
        maskHas nm (a*z⁻¹))

private theorem characterCosetCheck_sound {U : Type} [Group U] {G : Subgroup Element}
    (e : U ≃* G) (N : Subgroup U) [N.Normal] (hU : IsPGroup 2 U) {gm nm : Mask}
    {z : Element} (hg : Matches gm G) (hn : Matches nm ((N.map e.toMonoidHom).map G.subtype))
    (hc : characterCosetCheck gm nm z = true) : HasUniqueCentralBinaryInvolution (U ⧸ N) := by
  simp only [characterCosetCheck, Bool.and_eq_true] at hc
  obtain ⟨⟨⟨⟨hzG, hzN⟩, hz₂⟩, hzC⟩, hall⟩ := hc
  let q := (QuotientGroup.mk' N).comp e.symm.toMonoidHom
  have hq : Function.Surjective q := (QuotientGroup.mk'_surjective N).comp e.symm.surjective
  have hqker : q.ker = N.map e.toMonoidHom := by
    have h := MonoidHom.ker_comp_mulEquiv (QuotientGroup.mk' N) e.symm
    change q.ker = (QuotientGroup.mk' N).ker.map e.toMonoidHom at h
    rwa [QuotientGroup.ker_mk'] at h
  have htest (a : G) : maskHas nm a.val ↔ q a = 1 := by
    rw [hn a.val, ← MonoidHom.mem_ker, hqker]
    exact Subgroup.mem_map_iff_mem G.subtype_injective
  have hG (a : G) : a.val ∈ packetElements gm :=
    (mem_packetElements gm a.val).mpr ((hg _).mpr a.property)
  have hcent (a : G) : centralModuloCheck gm nm a.val = true ↔
      q a ∈ Subgroup.center (U ⧸ N) := by
    unfold centralModuloCheck
    constructor
    · intro ha
      apply Subgroup.mem_center_iff.mpr
      intro y
      obtain ⟨b, rfl⟩ := hq y
      have h : q ⁅b,a⁆ = 1 := (htest ⁅b,a⁆).mp (List.all_eq_true.mp ha b.val (hG b))
      rw [map_commutatorElement] at h
      exact (commutatorElement_eq_one_iff_commute.mp h).eq
    · intro ha
      apply List.all_eq_true.mpr
      intro y hy
      let b : G := ⟨y, (hg _).mp ((mem_packetElements gm y).mp hy)⟩
      apply (htest ⁅b,a⁆).mpr
      rw [map_commutatorElement]
      exact commutatorElement_eq_one_iff_commute.mpr (Subgroup.mem_center_iff.mp ha (q b))
  let z₀ : G := ⟨z, (hg _).mp hzG⟩
  refine ⟨hU.to_quotient N, q z₀, (hcent z₀).mp hzC, ?_, ?_, ?_⟩
  · rw [← map_pow]
    exact (htest (z₀^2)).mp hz₂
  · intro h
    have hz := (htest z₀).mpr h
    change maskHas nm z = true at hz
    simp [hz] at hzN
  · intro x hxC hx₂ hx₁
    obtain ⟨a, rfl⟩ := hq x
    have haN : maskHas nm a.val = false :=
      Bool.eq_false_of_not_eq_true (fun ha => hx₁ ((htest a).mp ha))
    have ha₂ : maskHas nm (a.val^2) = true :=
      (htest (a^2)).mpr (by rwa [map_pow])
    have haC := (hcent a).mpr hxC
    have haz : maskHas nm (a.val*z⁻¹) := by
      simpa [haN, ha₂, haC] using List.all_eq_true.mp hall a.val (hG a)
    have h := (htest (a*z₀⁻¹)).mp haz
    rw [map_mul, map_inv] at h
    exact mul_inv_eq_one.mp h

def characterCosetRows : List (Mask × Mask × Fin 128) :=
[
  (1370928719139380612372800598765471745, 1, 120),
  (1496030614147063435384185466285727745, 1, 120),
  (3987684225272255613289408036708810755, 1, 120),
  (3987699199394078281930752086142615555, 1, 120),
  (4050235191345198725203904916502612995, 1, 120),
  (4237888033856722959720982217782996995, 1, 120),
  (4988499503946589572771001576225554435, 1, 120),
  (86399830025759852679065733246578851905, 1, 120),
  (86399830025838125903501073210765475905, 1, 120),
  (86608328059033922603608154638618470465, 1, 120),
  (87077460221020038291127261229920453185, 1, 120),
  (113870524904410819303781803146819054165, 1, 120),
  (113870524904410819303781803146819054165, 1329227995784915872903807060280344577, 24),
  (139568947876500663712225096350679695465, 1, 120),
  (139568947876555277880612199649551319145, 1, 120),
  (140116268732151132014330720707198675305, 1, 120),
  (140116268732151132014330720707198675305, 1329227995784915872903807060280344577, 24),
  (140350834813144189858090274002849666665, 1, 120),
  (140350834813144189858090274002849666665, 1329227995784915872903807060280344577, 24),
  (171470416685469136652974267696756555905, 1, 120),
  (171470421676767212724991745183843352705, 1, 120),
  (171595523590343997248411934497397282945, 1, 120),
  (171658074537847838659917626931157410945, 1, 120),
  (171814451928966824064914367969218413185, 1, 120),
  (259199474627623104388971011897504563395, 1, 120),
  (259199474627786946894132321794119434435, 1, 120),
  (259512229402444357352478392854987422915, 1, 120),
  (260215927645423530883757052741940396995, 1, 120),
  (338953159128644469015403805423079260415, 1, 120),
  (340282366920938463463374607431768211455, 1, 120),
  (340282366920938463463374607431768211455, 1329227995784915872903807060280344577, 24)
]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 3000000 in
private theorem characterCosetRows_checked :
    characterCosetRows.all (fun row => characterCosetCheck row.1 row.2.1
      (Element.mk row.2.2)) = true := by
  decide +kernel

theorem characterCosetRows_sound {U : Type} [Group U] {G : Subgroup Element}
    (e : U ≃* G) (N : Subgroup U) [N.Normal] (hU : IsPGroup 2 U)
    {row : Mask × Mask × Fin 128} (hr : row ∈ characterCosetRows) (hg : Matches row.1 G)
    (hn : Matches row.2.1 ((N.map e.toMonoidHom).map G.subtype)) :
    HasUniqueCentralBinaryInvolution (U ⧸ N) :=
  characterCosetCheck_sound e N hU hg hn (List.all_eq_true.mp characterCosetRows_checked row hr)

theorem characterCosetRows_hasBinaryCharacterAxisEight {n : ℕ}
    (H : Subgroup (Perm (Fin n))) (U : Subgroup (Perm (Fin 8))) (u : Fin 8 ↪ Fin n)
    (hu : InducesLocalAction H u U) (N : Subgroup U) [N.Normal]
    (hN : localKernel H u U = N) (hU : IsPGroup 2 U)
    {G : Subgroup Element} (e : U ≃* G) {row : Mask × Mask × Fin 128}
    (hr : row ∈ characterCosetRows) (hg : Matches row.1 G)
    (hn : Matches row.2.1 ((N.map e.toMonoidHom).map G.subtype)) : HasBinaryCharacterAxisEight H :=
  ⟨U, u, hu, ⟨N, inferInstance⟩, hN, characterCosetRows_sound e N hU hr hg hn⟩

end Erdos1162.TreeSylowEight
end M783
