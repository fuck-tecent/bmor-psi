import Conjectures.TwinPrimes.F3ChowlaSmallSlopeLinearFormsAndGcdStripping.SupportPeriodic

/- DiffGroup -/
namespace Chowla02
open Polynomial Finset
open scoped Classical

/-- Keep at least one block for differencing, even for an empty family of factors. -/
theorem diffGroup_pack {W k : ℕ} (hW : 0 < W) (T : Finset R3)
    (hd : ∀ P ∈ T, P.natDegree ≤ W) (ht : (∑ P ∈ T,P.natDegree) ≤ k*W) :
    ∃ C : Finset (Finset R3), C.Nonempty ∧ C.card ≤ k+1 ∧ C.biUnion id = T ∧
      Set.PairwiseDisjoint (↑C : Set (Finset R3)) id ∧
      (∀ U ∈ C, (∑ P ∈ U, P.natDegree) ≤ 2*W) := by
  by_cases hT : T = ∅
  · subst T
    exact ⟨{∅}, by simp, by simp, by simp, by simp, by simp⟩
  obtain ⟨C,hcov,hdis,hdeg,hcard⟩ := diffPack hW T hd
  have hn : C.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty.mp h, biUnion_empty] at hcov
    exact hT hcov.symm
  have hk : (∑ P ∈ T, P.natDegree)/W ≤ k :=
    (Nat.div_le_div_right ht).trans_eq (Nat.mul_div_cancel _ hW)
  exact ⟨C,hn,hcard.trans (Nat.add_le_add_right hk 1),hcov,hdis,hdeg⟩

/-- Group periodic factors into bounded-degree blocks while preserving the
pointwise product, the unit bound, coprimality and product periods. -/
theorem diffGroup {W k : ℕ} (hW : 0 < W) (S T : Finset R3)
    (hd : ∀ P ∈ T, P.natDegree ≤ W) (ht : (∑ P ∈ T,P.natDegree) ≤ k*W)
    (hcop : ∀ P ∈ S, ∀ Q ∈ T, IsCoprime P Q) (F : R3 → R3 → ℂ)
    (hb : ∀ P ∈ T, ∀ x, ‖F P x‖ ≤ 1)
    (hp : ∀ P ∈ T, ∀ x y, P ∣ x-y → F P x = F P y) :
    ∃ C : Finset (Finset R3), C.Nonempty ∧ C.card ≤ k+1 ∧
      (∀ U : C, (∏ P ∈ U.val,P).natDegree + W ≤ 3*W) ∧
      (∀ P ∈ S, ∀ U : C, IsCoprime P (∏ Q ∈ U.val,Q)) ∧
      (∀ U : C, ∀ x, ‖∏ P ∈ U.val, F P x‖ ≤ 1) ∧
      (∀ U : C, ∀ x y, (∏ P ∈ U.val, P) ∣ x-y →
        (∏ P ∈ U.val,F P x) = ∏ P ∈ U.val,F P y) ∧
      (∀ x, (∏ U : C, ∏ P ∈ U.val, F P x) = ∏ P ∈ T, F P x) := by
  obtain ⟨C,hn,hcard,hcov,hdis,hdeg⟩ := diffGroup_pack hW T hd ht
  have hsub (U : C) : U.val ⊆ T := by
    intro P hP
    rw [← hcov]
    exact mem_biUnion.mpr ⟨U.val,U.property,hP⟩
  refine ⟨C,hn,hcard,?_,?_,?_,?_,?_⟩
  · intro U
    have h := (natDegree_prod_le U.val (fun P => P)).trans (hdeg _ U.property)
    omega
  · exact fun P hP U => IsCoprime.prod_right fun Q hQ => hcop P hP Q (hsub U hQ)
  · intro U x
    rw [norm_prod]
    exact prod_le_one₀ (fun _ _ => norm_nonneg _) fun P hP => hb P (hsub U hP) x
  · intro U x y h
    exact prod_congr rfl fun P hP =>
      hp P (hsub U hP) x y ((dvd_prod_of_mem (fun Q => Q) hP).trans h)
  · intro x
    refine (prod_coe_sort C (fun U => ∏ P ∈ U, F P x)).trans ?_
    rw [← hcov, prod_biUnion hdis]
    rfl

end Chowla02

/- DiffGrouped -/
namespace Chowla02
open Finset Polynomial
open scoped Classical

variable (S : Finset R3) [∀ P : S, Fact (Irreducible P.val)]
  [∀ P : S, Fintype (AdjoinRoot P.val)] [∀ P : S, DecidableEq (AdjoinRoot P.val)]
  {m W k r : ℕ} [Fintype (V3 m)]

noncomputable def weightedRow (T : Finset R3) (F : R3 → R3 → ℂ)
    (χ : AddChar (V3 m) ℂ) (c : R3) (w : V3 m) : ℂ :=
  χ w * ((∏ P ∈ T, F P w.val) * shortSingle S c w)

/-- An arbitrary number of small periodic factors is allowed. The number
of stages depends on their total degree budget, including the empty case. -/
theorem diffGrouped (hW : 0 < W) (T : Finset R3)
    (hd : ∀ P ∈ T, P.natDegree ≤ W) (ht : (∑ P ∈ T,P.natDegree) ≤ k*W)
    (hcop : ∀ P ∈ S, ∀ Q ∈ T, IsCoprime P Q) (F : R3 → R3 → ℂ)
    (hb : ∀ P ∈ T, ∀ x, ‖F P x‖ ≤ 1)
    (hp : ∀ P ∈ T, ∀ x y, P ∣ x-y → F P x = F P y)
    (χ : AddChar (V3 m) ℂ) (c : R3)
    (hS : ∀ P ∈ S, P.Monic ∧ Irreducible P) (hne : S.Nonempty)
    (hWP : ∀ P ∈ S, W ≤ P.natDegree)
    (hr : 0 < r) (hm : 2*m ≤ r*W) (hw : 4*W ≤ m)
    (hu : (∏ P ∈ S,P).natDegree+7*W ≤ 4*m) :
    ‖∑ w : V3 m, weightedRow S T F χ c w‖ * 3^(m/(4*r*r)/2^(k+1)) ≤
      diffConstant r (k+1) * 3^m := by
  obtain ⟨C,hn,hcard,hdeg,hcop',hb',hp',hprod⟩ := diffGroup hW S T hd ht hcop F hb hp
  let _ : Nonempty C := hn.to_subtype
  have hj : Fintype.card C ≤ k+1 := by simpa only [Fintype.card_coe] using hcard
  have hl : W ≤ (∏ P ∈ S,P).natDegree := by
    obtain ⟨P,hP⟩ := hne
    rw [natDegree_prod _ _ (fun Q hQ => (hS Q hQ).1.ne_zero)]
    exact (hWP P hP).trans (single_le_sum (f := fun Q : R3 => Q.natDegree)
      (fun _ _ => Nat.zero_le _) hP)
  have h := diffFixedBound S hj (fun U : C => ∏ P ∈ U.val, P) hdeg
    (fun U : C => fun x => ∏ P ∈ U.val, F P x) hb' hp' χ c hS hne hcop' (by omega)
    hWP hr hm (by omega) hl (by omega)
  simpa only [diffWeighted, weightedRow, hprod] using h

end Chowla02

/- Local source credit: Chowla02, Task02Grouped.lean. The proof text is included here. -/
