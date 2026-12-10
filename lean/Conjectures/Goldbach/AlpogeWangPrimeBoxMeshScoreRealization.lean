import Mathlib

theorem Conjectures.Goldbach.AlpogeWangPrimeBoxMeshScoreRealization : (by
  classical
  exact
    ∀ (k J : ℕ) (t M : ℝ) (W : Finset (Finset (Fin k) × ℚ))
        (score : (Fin k → ℝ) → ℝ),
      0 < J → 0 ≤ t → 0 ≤ M →
      let ordered := {x : Fin k → ℝ | Monotone x ∧ (∀ i, t ≤ x i) ∧ (∑ i, x i)=1}
      (∀ x ∈ ordered, |score x| ≤ M) →
      (∀ x ∈ ordered, ∀ y ∈ ordered,
        (∀ wall ∈ W,
          ((∑ i ∈ wall.1, x i) < (wall.2 : ℝ)) ↔
            ((∑ i ∈ wall.1, y i) < (wall.2 : ℝ))) →
        score x = score y) →
      let cell := fun (j : Fin k → Fin (2*J)) (x : Fin k → ℝ) =>
        ∀ i, x i ∈ Set.Ico ((j i).val/(J : ℝ)) (((j i).val+1 : ℕ)/(J : ℝ))
      let enlarged := fun (j : Fin k → Fin (2*J)) (x : Fin k → ℝ) =>
        ∀ i, x i ∈ Set.Icc (((j i).val : ℝ)/(J : ℝ)-2/(J : ℝ))
          ((((j i).val+1 : ℕ) : ℝ)/(J : ℝ)+2/(J : ℝ))
      ∃ (tagged : Finset (Fin k → Fin (2*J))) (value : (Fin k → Fin (2*J)) → ℝ),
        (∀ z : Fin k → ℝ, (∀ i, z i ∈ Set.Ico (0 : ℝ) 2) →
          ∃! j : Fin k → Fin (2*J), cell j z) ∧
        (∀ j, j ∈ tagged ↔
          ∃ x ∈ ordered, enlarged j x ∧ ∃ wall ∈ W, (∑ i ∈ wall.1, x i)=(wall.2 : ℝ)) ∧
        (∀ j, |value j| ≤ M) ∧
        ∀ (j : Fin k → Fin (2*J)) (x z : Fin k → ℝ),
          x ∈ ordered → cell j z → (∀ i, |x i-z i| ≤ 2/(J : ℝ)) →
          j ∉ tagged → score x = value j) := by

  classical
  intro k J t M W score hJ _ hM ordered hbound hchamber cell enlarged
  have hj : (0 : ℝ) < J := by exact_mod_cast hJ
  let region (j : Fin k → Fin (2*J)) := {x | x ∈ ordered ∧ enlarged j x}
  let tagged := Finset.univ.filter fun j => ∃ x ∈ ordered, enlarged j x ∧
    ∃ w ∈ W, (∑ i ∈ w.1, x i) = (w.2 : ℝ)
  let value := fun j => if h : (region j).Nonempty then score h.some else 0
  refine ⟨tagged, value, ?_, ?_, ?_, ?_⟩
  · intro z hz
    have hpos (i : Fin k) : 0 ≤ z i * J := mul_nonneg (hz i).1 hj.le
    let ix (i : Fin k) : Fin (2*J) := ⟨⌊z i * J⌋₊, by
      rw [Nat.floor_lt (hpos i), Nat.cast_mul, Nat.cast_two]
      exact mul_lt_mul_of_pos_right (hz i).2 hj⟩
    have hiff (j : Fin k → Fin (2*J)) : cell j z ↔ ix = j := by
      change (∀ i, z i ∈ Set.Ico _ _) ↔ _
      simp only [Set.mem_Ico, div_le_iff₀ hj, lt_div_iff₀ hj, Nat.cast_add,
        Nat.cast_one, funext_iff, Fin.ext_iff, ix, Nat.floor_eq_iff (hpos _)]
    exact ⟨ix, (hiff ix).mpr rfl, fun j hj' => ((hiff j).mp hj').symm⟩
  · intro j
    simp only [tagged, Finset.mem_filter, Finset.mem_univ, true_and]
  · intro j
    dsimp only [value]
    split
    · rename_i h
      exact hbound h.some h.some_mem.1
    · simpa using hM
  · intro j x z hx hz hpert hfree
    have hxe : enlarged j x := by
      intro i
      obtain ⟨h₁,h₂⟩ := abs_le.mp (hpert i)
      obtain ⟨h₃,h₄⟩ := hz i
      exact ⟨by linarith, by linarith⟩
    have hxr : x ∈ region j := ⟨hx,hxe⟩
    have hne : (region j).Nonempty := ⟨x,hxr⟩
    have hc : Convex ℝ (region j) := by
      rintro p ⟨⟨hp, ht, hs⟩, he⟩ q ⟨⟨hq, ht', hs'⟩, he'⟩ a b ha hb hab
      refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
      · intro i i' hii
        exact add_le_add (mul_le_mul_of_nonneg_left (hp hii) ha)
          (mul_le_mul_of_nonneg_left (hq hii) hb)
      · intro i
        exact (convex_Ici (𝕜 := ℝ) t) (ht i) (ht' i) ha hb hab
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
          ← Finset.mul_sum, hs, hs', mul_one, hab]
      · intro i
        exact (convex_Icc (𝕜 := ℝ) _ _) (he i) (he' i) ha hb hab
    -- Crossing any threshold on this convex region would make the cell tagged.
    have stay (w : Finset (Fin k) × ℚ) (hw : w ∈ W) (p q : Fin k → ℝ)
        (hp : p ∈ region j) (hq : q ∈ region j) (h : (∑ i ∈ w.1, p i) < (w.2 : ℝ)) :
        (∑ i ∈ w.1, q i) < (w.2 : ℝ) := by
      by_contra! he
      have hf : Continuous (fun r : Fin k → ℝ => ∑ i ∈ w.1, r i) :=
        continuous_finsetSum _ fun i _ => continuous_apply i
      obtain ⟨r, hr, hwall⟩ :=
        hc.isPreconnected.intermediate_value hp hq hf.continuousOn
          (show (w.2 : ℝ) ∈ Set.Icc _ _ from ⟨h.le, he⟩)
      exact hfree (Finset.mem_filter.mpr ⟨Finset.mem_univ _, r, hr.1, hr.2, w, hw, hwall⟩)
    dsimp only [value]
    rw [dite_eq_left hne]
    refine hchamber x hx hne.some hne.some_mem.1 fun w hw => ?_
    exact ⟨stay w hw _ _ hxr hne.some_mem, stay w hw _ _ hne.some_mem hxr⟩
