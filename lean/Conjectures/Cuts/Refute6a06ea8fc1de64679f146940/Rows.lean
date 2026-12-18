import Mathlib

namespace GU

theorem choose_rows {p n : ℕ} [Fact p.Prime] (m : ZMod p)
    (B : (Fin n → ZMod p) →ₗ[ZMod p] (Fin n → ZMod p)) :
    ∃ s : Finset (Fin n), Function.Bijective (fun h : Fin n → ZMod p =>
      fun i => if i ∈ s then B h i else m * B h i - h i) := by
  classical
  let Z (t s : Finset (Fin n)) (v : (Fin n → ZMod p)) (j : Fin n) :=
    if j ∈ t then (if j ∈ s then B v j else m * B v j - v j) else v j
  have aux (t : Finset (Fin n)) :
      ∃ s : Finset (Fin n), s ⊆ t ∧ ∀ v : (Fin n → ZMod p), (∀ j, Z t s v j = 0) → v = 0 := by
    induction t using Finset.induction_on with
    | empty =>
      refine ⟨∅, Finset.Subset.refl _, ?_⟩
      intro v hv
      funext j
      simpa [Z] using hv j
    | @insert i t hit ih =>
      obtain ⟨s,hs,hker⟩ := ih
      have his : i ∉ s := fun h => hit (hs h)
      by_cases h : ∀ v : (Fin n → ZMod p), (∀ j, Z (insert i t) (insert i s) v j = 0) → v = 0
      · exact ⟨insert i s, Finset.insert_subset_insert i hs, h⟩
      push Not at h
      obtain ⟨w,hw,hw0⟩ := h
      have hwB : B w i = 0 := by simpa [Z] using hw i
      have hwi : w i ≠ 0 := by
        intro e
        apply hw0
        apply hker
        intro j
        by_cases hj : j = i
        · subst j
          simp [Z,hit,e]
        · simpa [Z,hj] using hw j
      refine ⟨s, hs.trans (Finset.subset_insert _ _), ?_⟩
      intro v hv
      have him : m * B v i - v i = 0 := by simpa [Z,his] using hv i
      let c := v i / w i
      have he : v - c • w = 0 := by
        apply hker
        intro j
        by_cases hj : j = i
        · subst j
          simp [Z,hit,c,div_mul_cancel₀ _ hwi]
        have h1 : Z t s w j = 0 := by simpa [Z,hj] using hw j
        have h2 : Z t s v j = 0 := by simpa [Z,hj] using hv j
        have hd : Z t s (v - c • w) j = Z t s v j - c * Z t s w j := by
          simp only [Z, map_sub, map_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
          split_ifs <;> ring
        rw [hd,h1,h2,mul_zero,sub_zero]
      have ev := sub_eq_zero.mp he
      have hb : B v i = 0 := by rw [ev,map_smul,Pi.smul_apply,hwB,smul_zero]
      rw [hb,mul_zero,zero_sub,neg_eq_zero] at him
      have hc : c = 0 := by simp [c,him]
      rw [ev,hc,zero_smul]
  obtain ⟨s,_,hk⟩ := aux Finset.univ
  refine ⟨s,(Fintype.bijective_iff_injective_and_card _).mpr ⟨?_,rfl⟩⟩
  intro u v huv
  apply sub_eq_zero.mp
  apply hk
  intro j
  have h := congrFun huv j
  by_cases hj : j ∈ s
  · simp [Z,hj,sub_eq_zero] at h ⊢
    exact h
  · simp [Z,hj] at h ⊢
    linear_combination h

end GU
