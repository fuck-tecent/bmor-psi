import Mathlib
private theorem independent_outer {m n r s : ℕ}
    (x : Fin r → Fin m → ℝ) (y : Fin s → Fin n → ℝ)
    (hx : LinearIndependent ℝ x) (hy : LinearIndependent ℝ y) :
    LinearIndependent ℝ (fun i : Fin r × Fin s =>
      fun p : Fin m × Fin n => x i.1 p.1 * y i.2 p.2) := by
  rw [Fintype.linearIndependent_iff] at hx hy ⊢
  intro c hc
  rw [Fintype.sum_prod_type] at hc
  have hr (j : Fin n) (a : Fin r) : ∑ d, c (a,d) * y d j = 0 := by
    apply hx (fun i => ∑ d, c (i,d) * y d j) _ a
    ext k
    have h := congrFun hc (k,j)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h ⊢
    simp_rw [Finset.sum_mul]
    refine Eq.trans ?_ h
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun d _ => by ring
  rintro ⟨a,d⟩
  apply hy (fun i => c (a,i)) _ d
  ext j
  simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] using hr j a

theorem Conjectures.LogRank.MuTensor : (by
  classical
  exact
    ∀ (m n : ℕ) (U : Submodule ℝ (Fin m → ℝ)) (V : Submodule ℝ (Fin n → ℝ)) (a b : ℕ),
    let W := Submodule.span ℝ {w : Fin m × Fin n → ℝ | ∃ u ∈ U, ∃ v ∈ V, w = fun p => u p.1 * v p.2}
    Module.finrank ℝ (Submodule.span ℝ {v : Fin m → ℝ | v ∈ U ∧ (Finset.univ.filter (fun i => v i ≠ 0)).card ≤ a}) * Module.finrank ℝ (Submodule.span ℝ {v : Fin n → ℝ | v ∈ V ∧ (Finset.univ.filter (fun i => v i ≠ 0)).card ≤ b}) ≤
    Module.finrank ℝ (Submodule.span ℝ {v : Fin m × Fin n → ℝ | v ∈ W ∧ (Finset.univ.filter (fun i => v i ≠ 0)).card ≤ a * b})) := by
  classical
  intro m n U V a b W
  let S := {v : Fin m → ℝ | v ∈ U ∧ (Finset.univ.filter (fun i => v i ≠ 0)).card ≤ a}
  let T := {v : Fin n → ℝ | v ∈ V ∧ (Finset.univ.filter (fun i => v i ≠ 0)).card ≤ b}
  obtain ⟨x,hx,_,hi⟩ := Submodule.exists_fun_fin_finrank_span_eq ℝ S
  obtain ⟨y,hy,_,hj⟩ := Submodule.exists_fun_fin_finrank_span_eq ℝ T
  have h := independent_outer x y hi hj
  have hh := finrank_span_eq_card h
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at hh
  refine le_trans (le_of_eq hh.symm) (Submodule.finrank_mono (Submodule.span_mono ?_))
  rintro _ ⟨⟨i,j⟩,rfl⟩
  refine ⟨Submodule.subset_span ⟨x i,(hx i).1,y j,(hy j).1,rfl⟩,?_⟩
  let P := Finset.univ.filter (fun u => x i u ≠ 0)
  let Q := Finset.univ.filter (fun v => y j v ≠ 0)
  refine le_trans (b := (P ×ˢ Q).card) (Finset.card_le_card ?_) ?_
  · intro p hp
    have hn := (Finset.mem_filter.mp hp).2
    exact Finset.mem_product.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, left_ne_zero_of_mul hn⟩,
       Finset.mem_filter.mpr ⟨Finset.mem_univ _, right_ne_zero_of_mul hn⟩⟩
  · rw [Finset.card_product]
    exact Nat.mul_le_mul (hx i).2 (hy j).2
