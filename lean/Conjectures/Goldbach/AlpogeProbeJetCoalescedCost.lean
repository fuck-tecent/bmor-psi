import Mathlib

theorem Conjectures.Goldbach.AlpogeProbeJetCoalescedCost : (by
  classical
  exact
    ∀ N : ℚ,
    let X : Polynomial ℚ := Polynomial.X
    let r := Polynomial.C N - X
    let U := X*r
    ∀ (S : Finset ℚ) (P : Polynomial ℚ) (k : ℕ), P ≠ 0 →
     (∀ x ∈ S, 2*x < N) →
     (∀ x ∈ S, k ≤ P.rootMultiplicity x ∧ k ≤ P.rootMultiplicity (N-x)) →
     2*k*S.card ≤ P.natDegree) := by
  intro N _X _r _U S P k _hP hSlt hmult
  classical
  let T : Finset ℚ := S.image (fun x => N - x)
  have hdisj : Disjoint S T := by
    rw [Finset.disjoint_left]
    intro y hyS hyT
    rcases Finset.mem_image.mp hyT with ⟨x, hxS, rfl⟩
    have h1 := hSlt x hxS
    have h2 := hSlt (N - x) hyS
    linarith
  have hTcard : T.card = S.card := by
    apply Finset.card_image_of_injective
    intro a b hab
    linarith
  let A : Finset ℚ := S ∪ T
  have hAcard : A.card = 2 * S.card := by
    dsimp [A]
    rw [Finset.card_union_of_disjoint hdisj, hTcard]
    omega
  have hAmult : ∀ y ∈ A, k ≤ P.roots.count y := by
    intro y hy
    rw [Polynomial.count_roots]
    rcases Finset.mem_union.mp hy with hyS | hyT
    · exact (hmult y hyS).1
    · rcases Finset.mem_image.mp hyT with ⟨x, hxS, rfl⟩
      exact (hmult x hxS).2
  let M : Multiset ℚ := A.val.bind (fun y => Multiset.replicate k y)
  have hM_le : M ≤ P.roots := by
    rw [Multiset.le_iff_count]
    intro a
    dsimp [M]
    rw [Multiset.count_bind]
    have hmap : (A.val.map fun y => (Multiset.replicate k y).count a) =
        A.val.map (fun y => if y = a then k else 0) := by
      congr 1
      funext y
      by_cases hya : y = a
      · subst hya; simp
      · simp [Multiset.count_replicate, Ne.symm hya]
    rw [hmap]
    by_cases ha : a ∈ A
    · have hsum : (A.val.map fun y => if y = a then k else 0).sum = k := by
        change ∑ y ∈ A, (if y = a then k else 0) = k
        rw [Finset.sum_ite_eq' A a (fun _ => k)]
        simp [ha]
      rw [hsum]
      exact hAmult a ha
    · have hsum : (A.val.map fun y => if y = a then k else 0).sum = 0 := by
        change ∑ y ∈ A, (if y = a then k else 0) = 0
        refine Finset.sum_eq_zero fun y hy => ?_
        have hne : y ≠ a := fun h => ha (h ▸ hy)
        simp [hne]
      rw [hsum]
      exact Nat.zero_le _
  have hM_card : M.card = 2 * k * S.card := by
    dsimp [M]
    rw [Multiset.card_bind]
    simp only [Function.comp_def, Multiset.card_replicate, Multiset.map_const',
      Multiset.sum_replicate, smul_eq_mul]
    change A.card * k = 2 * k * S.card
    rw [hAcard]
    ring
  calc 2 * k * S.card = M.card := hM_card.symm
    _ ≤ P.roots.card := Multiset.card_le_card hM_le
    _ ≤ P.natDegree := Polynomial.card_roots' P
