import Mathlib

namespace Conjectures.Goldbach.Ogp12FactorWeighted_aux

open Finset Matrix
noncomputable section

/- The bounded primitive integer null vector is obtained from cofactors.
   Completing a maximal set of independent rows by standard basis vectors
   keeps all matrix entries bounded even when the rank is below four. -/
private lemma five_det_bound (A : Matrix (Fin 5) (Fin 5) ℤ) {M : ℝ}
    (h : ∀ i j, |(A i j : ℝ)| ≤ M) : |(A.det : ℝ)| ≤ 120 * M ^ 5 := by
  have hm := (abs_nonneg _).trans (h 0 0)
  change |(Int.castRingHom ℝ) A.det| ≤ _
  rw [RingHom.map_det, det_apply']
  refine (Finset.abs_sum_le_sum_abs _ _).trans (le_trans (b := ∑ _ : Equiv.Perm (Fin 5), M ^ 5) ?_ ?_)
  · refine sum_le_sum fun σ _ => ?_
    have hs : |(((Equiv.Perm.sign σ : ℤˣ) : ℤ) : ℝ)| = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with a|a <;> norm_num [a]
    rw [abs_mul, hs, one_mul, Finset.abs_prod]
    change (∏ j, |(A (σ j) j : ℝ)|) ≤ _
    rw [Fin.prod_univ_five, show M ^ 5 = M * M * M * M * M by ring]
    gcongr <;> exact h _ _
  · rw [sum_const, card_univ, Fintype.card_perm, Fintype.card_fin]
    norm_num [Nat.factorial]

private lemma five_expand (A : Matrix (Fin 5) (Fin 5) ℤ) (r : Fin 5) (w : Fin 5 → ℤ) :
    (A.updateRow r w).det = ∑ i, w i * A.adjugate i r := by
  rw [← cramer_transpose_apply, cramer_eq_adjugate_mulVec, ← adjugate_transpose]
  change (∑ i, A.adjugate i r * w i) = _
  exact sum_congr rfl fun i _ => mul_comm _ _

set_option maxHeartbeats 1000000 in
theorem five_bounded_kernel {ι : Type*} (S : Finset ι) (F : ι → Fin 5 → ℤ) {M : ℝ}
    (hm : 1 ≤ M) (hb : ∀ j ∈ S, ∀ k, |(F j k : ℝ)| ≤ M)
    (hs : ∀ j : Fin 5 → ι, (∀ k, j k ∈ S) → (Matrix.of fun i => F (j i)).det = 0) :
    ∃ v w : Fin 5 → ℤ, (∑ i, v i * w i) = 1 ∧ (∀ j ∈ S, (∑ k, F j k * v k) = 0) ∧
      ∀ i, |(v i : ℝ)| ≤ 120 * M ^ 5 := by
  classical
  let good := fun A : Matrix (Fin 5) (Fin 5) ℤ => univ.filter fun i => ∃ j ∈ S, F j = A i
  let ok := fun A : Matrix (Fin 5) (Fin 5) ℤ => A.det ≠ 0 ∧ ∀ i k, |(A i k : ℝ)| ≤ M
  let sizes := (range 6).filter fun n => ∃ A, ok A ∧ (good A).card = n
  have mem (A : Matrix (Fin 5) (Fin 5) ℤ) (hA : ok A) : (good A).card ∈ sizes := by
    refine mem_filter.mpr ⟨mem_range.mpr ?_, A, hA, rfl⟩
    have h := card_le_univ (good A)
    rw [Fintype.card_fin] at h
    omega
  have hn : sizes.Nonempty := by
    refine ⟨_, mem 1 ⟨by simp, fun i k => ?_⟩⟩
    simp only [Matrix.one_apply]
    split <;> simp [hm, zero_le_one.trans hm]
  obtain ⟨A, hA, he⟩ := (mem_filter.mp (max'_mem sizes hn)).2
  obtain ⟨r, hr⟩ : ∃ r, r ∉ good A := by
    by_contra! h
    choose j hj he' using fun k => (mem_filter.mp (h k)).2
    have hEq : Matrix.of (fun i => F (j i)) = A := by ext i k; exact congrFun (he' i) k
    exact hA.1 (hEq ▸ hs j hj)
  let v := fun i => A.adjugate i r
  have zero (j : ι) (hj : j ∈ S) : (∑ i, F j i * v i) = 0 := by
    rw [show v = fun i => A.adjugate i r from rfl, ← five_expand]
    by_contra hdet
    have ho : ok (A.updateRow r (F j)) := by
      refine ⟨hdet, fun i k => ?_⟩
      rw [updateRow_apply]
      split
      · exact hb j hj k
      · exact hA.2 i k
    have hsub : good A ⊂ good (A.updateRow r (F j)) := by
      refine ⟨fun i hi => ?_, fun h => hr (h ?_)⟩
      · have hne : i ≠ r := ne_of_mem_of_not_mem hi hr
        simpa only [good, mem_filter, updateRow_ne hne] using hi
      · exact mem_filter.mpr ⟨mem_univ _, j, hj, (updateRow_self (M := A) (i := r) (b := F j)).symm⟩
    exact (card_lt_card hsub).not_ge (he.symm ▸ le_max' sizes _ (mem _ ho))
  have bound (i) : |(v i : ℝ)| ≤ 120 * M ^ 5 := by
    unfold v
    rw [adjugate_apply]
    apply five_det_bound
    intro j k
    rw [updateRow_apply]
    split
    · rw [Pi.single_apply]
      split <;> simp [hm, zero_le_one.trans hm]
    · exact hA.2 _ _
  let d := univ.gcd v
  choose t ht using fun i : Fin 5 => show d ∣ v i from gcd_dvd (mem_univ i)
  have hd : d ≠ 0 := by
    intro hd
    have hv (i : Fin 5) : v i = 0 := by rw [ht,hd,zero_mul]
    apply hA.1
    have hdet := five_expand A r (A r)
    rw [updateRow_eq_self] at hdet
    change _ = ∑ i, A r i * v i at hdet
    simpa [hv] using hdet
  obtain ⟨w, hw⟩ := gcd_eq_sum_mul univ v
  refine ⟨t, w, ?_, fun j hj => ?_, fun i => ?_⟩
  · apply mul_left_cancel₀ hd
    rw [mul_one, mul_sum]
    refine Eq.trans ?_ hw.symm
    exact sum_congr rfl fun i _ => by rw [← mul_assoc, ← ht]
  · apply mul_left_cancel₀ hd
    rw [mul_zero, mul_sum]
    simpa only [ht, mul_left_comm d] using zero j hj
  · refine le_trans ?_ (bound i)
    rw [ht, Int.cast_mul, abs_mul]
    exact le_mul_of_one_le_left (abs_nonneg _) (by exact_mod_cast Int.one_le_abs hd)

end
end Conjectures.Goldbach.Ogp12FactorWeighted_aux
