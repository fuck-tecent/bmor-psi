import Conjectures.Goldbach.Ogp14SecondUnion14.AffineKernel

open OAI.NumberTheory.Transcendence Arith.Prime.PIT FiniteLevel ArtinTwo Matrix
open scoped Classical Matrix
noncomputable section

namespace Conjectures.Goldbach.Ogp14SecondUnion14_aux

variable {prime : Nat.Primes} {ell : ℕ} [he : Fact ell.Prime]

def combinationLift (pt : curve.Point) (pair : ZMod ell × Vec ell) : geometric.Point :=
  torsionPoint ell pair.2 - pair.1.val • divisionPoint ell pt

lemma combination_multiple (pt : curve.Point) (pair : ZMod ell × Vec ell) :
    ell • combinationLift pt pair = -(pair.1.val • embedRat pt) := by
  rw [combinationLift,smul_sub,torsion_zero,zero_sub,smul_comm,division_spec]

lemma combination_fixed (pt : curve.Point) (elem : GQ) (pair : ZMod ell × Vec ell) :
    pair ∈ (obstructionMap (affineRep ell pt elem)).ker ↔
      galoisAct elem (combinationLift pt pair) = combinationLift pt pair := by
  rw [LinearMap.mem_ker,obstruction_eval,Matrix.sub_mulVec,Matrix.one_mulVec,sub_eq_zero]
  change (linearRep ell elem).val.mulVec pair.2 - pair.2 = pair.1 • difference ell pt elem ↔ _
  have scalar : pair.1 • difference ell pt elem = pair.1.val • difference ell pt elem := by
    rw [← Nat.cast_smul_eq_nsmul (ZMod ell),ZMod.natCast_zmod_val]
  rw [scalar,← torsion_inj.eq_iff,map_sub,linear_spec,map_nsmul,difference_spec,
    combinationLift,map_sub,map_nsmul,smul_sub]
  constructor <;> intro eq <;> linear_combination (norm := abel) eq

abbrev solutions (ell : ℕ) [Fact ell.Prime] (prime : Nat.Primes) (pt : curve.Point) :=
  {pair : FiniteLevel.Coeff 1 ell × Pt model prime.val //
    FiniteLevel.value (fun _ : Fin 1 => reduceAt prime.val pt) pair = 0}

lemma fails_size (pt : curve.Point) : FailsAt pt ell prime ↔ ell < Nat.card (solutions ell prime pt) := by
  let _ := Fintype.ofFinite (solutions ell prime pt)
  rw [FailsAt,FiniteLevel.fails_iff,Nat.card_eq_fintype_card]
  constructor
  · rintro ⟨family,inj,zero⟩
    have le := Fintype.card_le_of_injective (fun idx => (⟨family idx,zero idx⟩ : solutions ell prime pt))
      (fun _ _ eq => inj (congrArg Subtype.val eq))
    rw [Fintype.card_fin,pow_one] at le
    exact le
  · intro lt
    obtain ⟨family⟩ := Function.Embedding.nonempty_of_card_le (α := Fin (ell^1+1))
      (β := solutions ell prime pt) (by rw [Fintype.card_fin,pow_one]; exact lt)
    exact ⟨fun idx => (family idx).val,Subtype.val_injective.comp family.injective,
      fun idx => (family idx).property⟩

section
variable [(locModel (localEmb prime)).IsElliptic]

omit he [(locModel (localEmb prime)).IsElliptic] in
lemma solution_iff (pt : curve.Point) (pair : FiniteLevel.Coeff 1 ell × Pt model prime.val) :
    FiniteLevel.value (fun _ : Fin 1 => reduceAt prime.val pt) pair = 0 ↔
      ell • pair.2 = -((pair.1 0).val • reduceAt prime.val pt) := by
  rw [FiniteLevel.value,Fin.sum_univ_one,add_comm,← eq_neg_iff_add_eq_zero]

lemma combination_spec (out : prime.val ∉ badSet ell) (pt : curve.Point) (pair : ZMod ell × Vec ell) :
    ell • specMap prime (combinationLift pt pair) =
      finiteIncl prime (-(pair.1.val • reduceAt prime.val pt)) := by
  have disc := (valid_everywhere prime (fun mem => out (Finset.mem_insert_of_mem mem))).1
  rw [← map_nsmul,combination_multiple,map_neg,map_nsmul,map_neg,map_nsmul]
  exact congrArg (fun val => -(pair.1.val • val)) (rational_specialize (localEmb prime) disc pt)

lemma fixed_iff_solution (out : prime.val ∉ badSet ell) (pt : curve.Point) (pair : ZMod ell × Vec ell) :
    pair ∈ (obstructionMap (affineRep ell pt (Cyclic.F prime))).ker ↔
    ∃ val, finiteIncl prime val = specMap prime (combinationLift pt pair) := by
  rw [combination_fixed]
  exact fixed_specialization out _ (by rw [combination_multiple,map_neg,map_nsmul,act_fixed])

theorem solution_count (out : prime.val ∉ badSet ell) (pt : curve.Point) :
    Nat.card (solutions ell prime pt) = Nat.card (obstructionMap (affineRep ell pt (Cyclic.F prime))).ker := by
  let sub := (obstructionMap (affineRep ell pt (Cyclic.F prime))).ker
  choose val eq using fun pair : sub => (fixed_iff_solution out pt pair.val).mp pair.property
  have valid (pair : sub) : FiniteLevel.value (fun _ : Fin 1 => reduceAt prime.val pt)
      ((fun _ => pair.val.1),val pair) = (0 : Pt model prime.val) := by
    apply (solution_iff pt _).mpr
    apply residueIncl_inj (localEmb prime)
    change finiteIncl prime (ell • val pair) = _
    rw [map_nsmul,eq]
    exact combination_spec out pt pair.val
  let link : sub → solutions ell prime pt := fun pair => ⟨(_,val pair),valid pair⟩
  have inj : Function.Injective link := by
    intro left right same
    have first : left.val.1 = right.val.1 := congrArg (fun sol => sol.val.1 0) same
    have last : val left = val right := congrArg (fun sol => sol.val.2) same
    have equal : specMap prime (combinationLift pt left.val) = specMap prime (combinationLift pt right.val) := by
      rw [← eq,← eq,last]
    have uniq := specialize_inj (localEmb prime) out _ _
      (by rw [combination_multiple,combination_multiple,first]) equal
    rw [combinationLift,combinationLift,first,sub_left_inj] at uniq
    exact Subtype.ext (Prod.ext first (torsion_inj uniq))
  have sur : Function.Surjective link := by
    rintro ⟨⟨coeff,target⟩,ok⟩
    have zero : ell • (finiteIncl prime target + (coeff 0).val • specMap prime (divisionPoint ell pt)) = 0 := by
      have mult : ell • target = -((coeff 0).val • reduceAt prime.val pt) := (solution_iff pt _).mp ok
      have disc := (valid_everywhere prime (fun mem => out (Finset.mem_insert_of_mem mem))).1
      have cancel {group : Type} [AddCommGroup group] (amount count : ℕ) (left right base : group)
          (first : amount • left = -(count • base)) (last : amount • right = base) :
          amount • (left + count • right) = 0 := by
        rw [smul_add,first,smul_comm amount count,last,neg_add_cancel]
      refine cancel ell (coeff 0).val (finiteIncl prime target) (specMap prime (divisionPoint ell pt))
        (finiteIncl prime (reduceAt prime.val pt)) ?_ ?_
      · exact (map_nsmul (finiteIncl prime) ell target).symm.trans
          ((congrArg (finiteIncl prime) mult).trans (by rw [map_neg,map_nsmul]))
      · exact (map_nsmul (specMap prime) ell (divisionPoint ell pt)).symm.trans
          ((congrArg (specMap prime) (division_spec ell pt)).trans
            (rational_specialize (localEmb prime) disc pt))
    obtain ⟨vec,spec⟩ := torsion_lifts out _ zero
    let pair : ZMod ell × Vec ell := (coeff 0,vec)
    have equal : finiteIncl prime target = specMap prime (combinationLift pt pair) := by
      unfold combinationLift pair
      rw [map_sub,map_nsmul,spec,add_sub_cancel_right]
    let member : sub := ⟨pair,(fixed_iff_solution out pt pair).mpr ⟨target,equal⟩⟩
    refine ⟨member,Subtype.ext (Prod.ext ?_ ?_)⟩
    · funext idx
      rw [Subsingleton.elim idx 0]
    · exact residueIncl_inj (localEmb prime) ((eq member).trans equal.symm)
  exact (Nat.card_congr (Equiv.ofBijective link ⟨inj,sur⟩)).symm

end

theorem frobenius_tests : FrobeniusTests := by
  intro ell fact prime out
  let _ := locGood (localEmb prime) (fun mem => out (Finset.mem_insert_of_mem mem))
  refine ⟨linear_test out,fun pt => ?_⟩
  rw [fails_size,solution_count out,kernel_size]

end Conjectures.Goldbach.Ogp14SecondUnion14_aux
