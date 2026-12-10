import Mathlib
import Conjectures.Goldbach.KcTargetThm113Powers.Sources.KcTargetThm26BilinearV2Defs
import Conjectures.Goldbach.KcTargetThm113Powers.Sources.KcTargetThm26BilinearV2MinorRedMarks
import Conjectures.Goldbach.KcTargetThm113Powers.Sources.KcTargetThm26BilinearV2MinorContrStep

-- Adapted from lean/Conjectures/Goldbach/KcTargetThm26BilinearV2/Minor/Contr/Bridge.lean
-- in the Goldbach Proofs project, Apache-2.0, revision ab23f51302aa74b43b4d5486768e6b49b2c6d06f.
-- The module paths have been adjusted for this proof package.

/-! Block B-Min-A, part 5: dictionary between the `Fin k`-indexed marks of the frozen
statement and the `ℕ`-indexed intervals (`Jp = range k`) of the forked Chowla code. -/

namespace KcThm26.CM

noncomputable section

open ChowlaRUON ChowlaRMC Classical

/-- On the admissible indices the sanitized scale is the given one, and every interval
lies below `N`. -/
def GoodScale (N k : ℕ) (lam : ℕ → ℝ) : Prop :=
  (∀ j < k, sc lam j = lam (j + 1)) ∧ (∀ j < k, Real.exp (2 * lam (j + 1)) ≤ (N : ℝ))

variable {N k : ℕ} {lam : ℕ → ℝ}

theorem inInt_of_mem (hg : GoodScale N k lam) (i : Fin k) {p : ℕ}
    (hp : p ∈ markSet N k lam i) : inIntP lam N i p := by
  rw [MinRed.mem_markSet] at hp
  obtain ⟨_, hpr, hnd, hlo, hhi⟩ := hp
  have h := hg.1 i i.2
  exact ⟨hpr, hnd, by rw [h]; exact hlo, by rw [h]; exact hhi⟩

theorem mem_of_inInt (hg : GoodScale N k lam) (i : Fin k) {p : ℕ}
    (hp : inIntP lam N i p) : p ∈ markSet N k lam i := by
  obtain ⟨hpr, hnd, hlo, hhi⟩ := hp
  rw [hg.1 i i.2] at hlo hhi
  rw [MinRed.mem_markSet]
  refine ⟨⟨hpr.one_lt.le, ?_⟩, hpr, hnd, hlo, hhi⟩
  have : (p : ℝ) ≤ N := hhi.trans (hg.2 i i.2)
  exact_mod_cast this

theorem Pj_eq (hg : GoodScale N k lam) (i : Fin k) : Pj lam N i = markSet N k lam i := by
  ext p
  constructor
  · intro hp
    exact mem_of_inInt hg i (Finset.mem_filter.mp hp).2
  · intro hp
    have h1 : p ∈ Finset.Icc 1 N := by
      rw [MinRed.mem_markSet] at hp
      exact Finset.mem_Icc.mpr hp.1
    exact Finset.mem_filter.mpr ⟨h1, inInt_of_mem hg i hp⟩

theorem Vj_eq (hg : GoodScale N k lam) (i : Fin k) :
    Vj lam N i = ∑ p ∈ markSet N k lam i, (1 : ℝ) / (p : ℝ) := by
  unfold Vj
  rw [Pj_eq hg i]

theorem range_eq_map : (Finset.univ : Finset (Fin k)).map Fin.valEmbedding = Finset.range k := by
  ext j
  simp only [Finset.mem_map, Finset.mem_univ, true_and, Fin.valEmbedding_apply, Finset.mem_range]
  constructor
  · rintro ⟨i, rfl⟩
    exact i.2
  · intro h
    exact ⟨⟨j, h⟩, rfl⟩

theorem VV_map (hg : GoodScale N k lam) (U : Finset (Fin k)) :
    VV lam N (U.map Fin.valEmbedding) = ∏ i ∈ U, ∑ p ∈ markSet N k lam i, (1 : ℝ) / (p : ℝ) := by
  unfold VV
  rw [Finset.prod_map]
  exact Finset.prod_congr rfl (fun i _ => Vj_eq hg i)

theorem VV_eq (hg : GoodScale N k lam) : VV lam N (Finset.range k) = Vmass N k lam := by
  rw [← range_eq_map, VV_map hg]
  rfl

theorem prodOn_iff (hg : GoodScale N k lam) (U : Finset (Fin k)) (n : ℕ) :
    (∃ f : Fin k → ℕ, (∀ i ∈ U, f i ∈ markSet N k lam i) ∧ n = ∏ i ∈ U, f i) ↔
      IsActiveProd lam N (U.map Fin.valEmbedding) n := by
  constructor
  · rintro ⟨f, hf, rfl⟩
    refine ⟨fun j => if h : j < k then f ⟨j, h⟩ else 1, ?_, ?_⟩
    · intro j hj
      obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hj
      simp only [Fin.valEmbedding_apply, i.2, dite_true, Fin.eta]
      exact inInt_of_mem hg i (hf i hi)
    · rw [Finset.prod_map]
      refine Finset.prod_congr rfl (fun i _ => ?_)
      simp only [Fin.valEmbedding_apply, i.2, dite_true, Fin.eta]
  · rintro ⟨g, hg', rfl⟩
    refine ⟨fun i => g i, fun i hi => mem_of_inInt hg i (hg' i (Finset.mem_map_of_mem _ hi)), ?_⟩
    rw [Finset.prod_map]
    rfl

theorem prodCard_iff (hg : GoodScale N k lam) (m c : ℕ) :
    (∃ S : Fin k → Finset ℕ, (∀ i, S i ∈ (markSet N k lam i).powersetCard m) ∧
        c = ∏ i, ∏ p ∈ S i, p) ↔ IsProdCard lam N (Finset.range k) m c := by
  constructor
  · rintro ⟨S, hS, rfl⟩
    refine ⟨fun j => if h : j < k then S ⟨j, h⟩ else ∅, ?_, ?_⟩
    · intro j hj
      have hj' : j < k := Finset.mem_range.mp hj
      simp only [hj', dite_true]
      have h := hS ⟨j, hj'⟩
      rw [← Pj_eq hg ⟨j, hj'⟩] at h
      exact h
    · rw [← Fin.prod_univ_eq_prod_range]
      refine Finset.prod_congr rfl (fun i _ => ?_)
      simp only [i.2, dite_true, Fin.eta]
  · rintro ⟨S, hS, rfl⟩
    refine ⟨fun i => S i, fun i => ?_, ?_⟩
    · have h := hS i (Finset.mem_range.mpr i.2)
      rw [Pj_eq hg i] at h
      exact h
    · rw [← Fin.prod_univ_eq_prod_range (fun j => ∏ p ∈ S j, p)]

theorem AY_eq (hg : GoodScale N k lam)
    (hdisj : ∀ i j : Fin k, i ≠ j → Disjoint (markSet N k lam i) (markSet N k lam j)) (Y : ℕ) :
    KcThm26.AY N k lam Y = AY lam N (Finset.range k) Y := by
  ext a
  unfold KcThm26.AY AY
  simp only [Finset.mem_filter]
  apply and_congr_right
  intro _
  rw [MinRed.inA_iff_prod hdisj, ← range_eq_map, ← prodOn_iff hg]
  simp only [Finset.mem_univ, forall_const]

theorem max'_map_val (I : Finset (Fin k)) (hI : I.Nonempty)
    (hI' : (I.map Fin.valEmbedding).Nonempty) :
    (I.map Fin.valEmbedding).max' hI' = ((I.max' hI : Fin k) : ℕ) := by
  apply le_antisymm
  · apply Finset.max'_le
    intro j hj
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hj
    exact Fin.val_le_of_le (I.le_max' i hi)
  · exact (I.map Fin.valEmbedding).le_max' _ (Finset.mem_map_of_mem _ (I.max'_mem hI))

theorem sdiff_map (I : Finset (Fin k)) :
    (Finset.univ \ I).map Fin.valEmbedding = Finset.range k \ I.map Fin.valEmbedding := by
  rw [Finset.map_sdiff, range_eq_map]

theorem erase_map (I : Finset (Fin k)) (i : Fin k) :
    (I.erase i).map Fin.valEmbedding = (I.map Fin.valEmbedding).erase (i : ℕ) := by
  rw [Finset.map_erase]
  rfl

theorem forall_fin_subsets (Q : (I : Finset ℕ) → I.Nonempty → Prop) :
    (∀ I : Finset (Fin k), ∀ hI : I.Nonempty, Q (I.map Fin.valEmbedding) (hI.map)) ↔
      (∀ I ∈ (Finset.range k).powerset, ∀ hI : I.Nonempty, Q I hI) := by
  constructor
  · intro h I hIk hI
    have hsub := Finset.mem_powerset.mp hIk
    let J : Finset (Fin k) := Finset.univ.filter (fun i => (i : ℕ) ∈ I)
    have hJ : J.map Fin.valEmbedding = I := by
      ext j
      simp only [J, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
        Fin.valEmbedding_apply]
      constructor
      · rintro ⟨i, hi, rfl⟩
        exact hi
      · intro hj
        exact ⟨⟨j, Finset.mem_range.mp (hsub hj)⟩, hj, rfl⟩
    have hJn : J.Nonempty := by
      obtain ⟨j, hj⟩ := hI
      rw [← hJ] at hj
      obtain ⟨i, hi, _⟩ := Finset.mem_map.mp hj
      exact ⟨i, hi⟩
    obtain ⟨J', hJn', rfl⟩ : ∃ J' : Finset (Fin k), J'.Nonempty ∧ J'.map Fin.valEmbedding = I :=
      ⟨J, hJn, hJ⟩
    exact h J' hJn'
  · intro h I hI
    apply h
    rw [Finset.mem_powerset, ← range_eq_map]
    exact Finset.map_subset_map.mpr (Finset.subset_univ I)

end

end KcThm26.CM
