import Mathlib

theorem Conjectures.TwinPrimes.TwoBandExcisionInTheSignedMarkUnion : (by
  classical
  exact
    ∀ (P L R : Finset ℕ) (F : ℝ), L ⊆ P → R ⊆ P → Disjoint L R →
      (∀ i ∈ L, ∀ j ∈ R, F < (i:ℝ)*j) →
      let U : Finset (Finset ℕ) := P.powerset.filter (fun (A : Finset ℕ) => A.Nonempty)
      let short := U.filter (fun (A : Finset ℕ) => (∏ i ∈ A, (i:ℝ)) ≤ F)
      let long := U.filter (fun (A : Finset ℕ) => F < ∏ i ∈ A, (i:ℝ))
      let rest := long.filter (fun (A : Finset ℕ) => ¬ ∃ i ∈ L, ∃ j ∈ R, A = ({i,j} : Finset ℕ))
      (if P.Nonempty then (1:ℝ) else 0) =
        -(∑ A ∈ short, (-1:ℝ)^A.card) - (L.card:ℝ)*R.card -
        ∑ A ∈ rest, (-1:ℝ)^A.card) := by
  classical
  intro P L R F hL hR hdis hF U short long rest
  let sign (A : Finset ℕ) := (-1:ℝ)^A.card
  let both (A : Finset ℕ) := ∃ i ∈ L, ∃ j ∈ R, A = ({i,j} : Finset ℕ)
  have htotal : (∑ A ∈ U, sign A) + (if P.Nonempty then (1:ℝ) else 0) = 0 := by
    have heq : U = P.powerset.erase ∅ := by
      ext A
      simp only [U, Finset.mem_filter, Finset.nonempty_iff_ne_empty,
        Finset.mem_erase, and_comm]
    rw [heq]
    by_cases hp : P.Nonempty
    · rw [ite_eq_left hp]
      have ht : ∑ A ∈ P.powerset, sign A = 0 := by
        have hh := Finset.prod_one_add (f := fun _ : ℕ => (-1:ℝ)) P
        simpa [sign, Finset.prod_const, hp.ne_empty] using hh.symm
      have hx := Finset.sum_erase_add P.powerset sign (Finset.empty_mem_powerset P)
      rw [ht] at hx
      simpa only [sign, Finset.card_empty, pow_zero] using hx
    · rw [ite_eq_right hp, Finset.not_nonempty_iff_eq_empty.mp hp]
      simp
  have split : (∑ A ∈ short, sign A) + (∑ A ∈ long, sign A) = ∑ A ∈ U, sign A := by
    simpa only [short, long, not_le] using
      Finset.sum_filter_add_sum_filter_not U (fun A => (∏ i ∈ A, (i:ℝ)) ≤ F) sign
  have hne {i j : ℕ} (hi : i ∈ L) (hj : j ∈ R) : i ≠ j := by
    rintro rfl
    exact Finset.disjoint_left.mp hdis hi hj
  have hpair : (L.card:ℝ)*R.card = ∑ A ∈ long.filter both, sign A := by
    calc
      _ = ∑ _a ∈ L ×ˢ R, (1:ℝ) := by simp
      _ = _ := by
        refine Finset.sum_bij (fun a _ => ({a.1,a.2} : Finset ℕ)) ?_ ?_ ?_ ?_
        · rintro ⟨i,j⟩ ha
          obtain ⟨hi,hj⟩ := Finset.mem_product.mp ha
          refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨?_, ?_⟩, ?_⟩,
            ⟨i,hi,j,hj,rfl⟩⟩
          · exact Finset.mem_powerset.mpr (Finset.insert_subset (hL hi)
              (Finset.singleton_subset_iff.mpr (hR hj)))
          · exact Finset.insert_nonempty _ _
          · simpa only [Finset.prod_pair (hne hi hj)] using hF i hi j hj
        · rintro ⟨i,j⟩ ha ⟨k,l⟩ hb he
          obtain ⟨hi,hj⟩ := Finset.mem_product.mp ha
          obtain ⟨hk,hl⟩ := Finset.mem_product.mp hb
          change ({i,j} : Finset ℕ) = {k,l} at he
          have h₁ : i ∈ ({k,l} : Finset ℕ) := he ▸ Finset.mem_insert_self _ _
          have h₂ : j ∈ ({k,l} : Finset ℕ) := by rw [← he]; simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at h₁ h₂
          exact Prod.ext (h₁.resolve_right (hne hi hl)) (h₂.resolve_left (hne hk hj).symm)
        · intro A ha
          obtain ⟨i,hi,j,hj,rfl⟩ := (Finset.mem_filter.mp ha).2
          exact ⟨(i,j), Finset.mem_product.mpr ⟨hi,hj⟩, rfl⟩
        · rintro ⟨i,j⟩ ha
          obtain ⟨hi,hj⟩ := Finset.mem_product.mp ha
          simp [sign, Finset.card_pair (hne hi hj)]
  have hlong : (L.card:ℝ)*R.card + (∑ A ∈ rest, sign A) = ∑ A ∈ long, sign A := by
    rw [hpair]
    exact Finset.sum_filter_add_sum_filter_not long both sign
  change _ = -(∑ A ∈ short, sign A) - (L.card:ℝ)*R.card - ∑ A ∈ rest, sign A
  linarith only [htotal, split, hlong]
