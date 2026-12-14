import Conjectures.LonelyRunner.TwoFourAnchorSeparationCertificates.Stage
namespace LR

lemma lowBits_eq (l b : ℕ) (L : List (ℕ × ℕ)) :
    ∃ f, lowBits l b L = taPack (401*b) f ∧ (∀ i, f i ≤ L.length) ∧
      ∀ i, f i ≠ 0 → (l + i/401, Nat.mod i 401) ∈ L := by
  induction L with
  | nil => exact ⟨fun _ => 0, by simp [lowBits,taPack]⟩
  | cons a L ih =>
    obtain ⟨s,t⟩ := a
    obtain ⟨f,e,bd,h⟩ := ih
    rw [lowBits, e]
    split
    · rename_i cond
      let k := (s-l)*401+t
      let g := fun i : ℕ => if k = i then 1 else 0
      have hk : k < 401*b := by unfold k; omega
      have eq : 1 <<< (10*k) = taPack (401*b) g := by
        rw [Nat.shiftLeft_eq,pow_mul,show (2:ℕ)^10 = 1024 by decide,taPack,
          Finset.sum_eq_single_of_mem k (Finset.mem_range.mpr hk)]
        · simp [g]
        · intro j _ ne
          simp [g,Ne.symm ne]
      rw [eq,taP_add]
      refine ⟨_,rfl,?_,?_⟩
      · intro i
        have := bd i
        simp only [List.length_cons,g]
        split <;> omega
      · intro i hi
        by_cases eqi : k = i
        · have eq1 : l + i/401 = s := by unfold k at eqi; omega
          have eq2 : i % 401 = t := by unfold k at eqi; omega
          exact List.mem_cons.mpr (Or.inl (Prod.ext eq1 eq2))
        · simp only [g,ite_eq_right eqi,zero_add] at hi
          exact List.mem_cons_of_mem _ (h i hi)
    · rw [zero_add]
      exact ⟨f,rfl,fun i => (bd i).trans (Nat.le_succ _),fun i hi => List.mem_cons_of_mem _ (h i hi)⟩

end LR
