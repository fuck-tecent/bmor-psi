import Mathlib

theorem Conjectures.Erdos.Ms19OrbitGenerator : (by
  classical
  exact
    ∀ (K : Type) [Field K] [NumberField K],
    ∀ D : ℕ, 1 ≤ D → Module.finrank ℚ K ≤ D →
    ∀ c z : K,
    IntermediateField.adjoin ℚ ({c,z} : Set K) = ⊤ →
    ∃ j : ℕ, j ≤ D^2 ∧
      IntermediateField.adjoin ℚ ({z + (j : K) * (z^2+c)} : Set K) = ⊤) := by
  classical
  intro K _ _ D _ hD c z hcz
  let y := z^2+c
  let X := K →ₐ[ℚ] ℂ
  let f (j : ℕ) (σ : X) := σ (z + (j : K) * y)
  have good : ∃ j : ℕ, j ≤ D^2 ∧ Function.Injective (f j) := by
    by_contra! hn
    have bad (i : Fin (D^2+1)) : ∃ p : X × X, f i p.1 = f i p.2 ∧ p.1 ≠ p.2 := by
      have hi := hn i (Nat.le_of_lt_succ i.isLt)
      unfold Function.Injective at hi
      push Not at hi
      obtain ⟨a,b,h,k⟩ := hi
      exact ⟨(a,b),h,k⟩
    choose p hp using bad
    have hc : Fintype.card (X × X) < Fintype.card (Fin (D^2+1)) := by
      rw [Fintype.card_prod, Fintype.card_fin]
      change Fintype.card (K →ₐ[ℚ] ℂ) * Fintype.card (K →ₐ[ℚ] ℂ) < _
      rw [AlgHom.card, sq]
      exact Nat.lt_succ_of_le (Nat.mul_le_mul hD hD)
    obtain ⟨i,j,hij,he⟩ := Fintype.exists_ne_map_eq_of_card_lt p hc
    obtain ⟨hi,hn'⟩ := hp i
    have hj := (hp j).1
    rw [← he] at hj
    let a := (p i).1
    let b := (p i).2
    have eqn (k : ℕ) (h : f k a = f k b) :
        a z + (k : ℂ) * a y = b z + (k : ℂ) * b y := by
      simpa only [f, map_add, map_mul, map_natCast] using h
    have hne : (i.val : ℂ) - j.val ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (show i.val ≠ j.val from fun e => hij (Fin.ext e)))
    have hy : a y = b y := by
      apply sub_eq_zero.mp
      apply (mul_eq_zero.mp (show ((i.val : ℂ) - j.val) * (a y - b y) = 0 by
        linear_combination eqn i hi - eqn j hj)).resolve_left hne
    have hz : a z = b z := by
      have h := eqn i hi
      rw [hy] at h
      exact add_right_cancel h
    have hcc : a c = b c := by
      simp only [y, map_add, map_pow, hz] at hy
      exact add_left_cancel hy
    apply hn'
    let E := IntermediateField.adjoin ℚ ({c,z} : Set K)
    have hr : a.comp E.val = b.comp E.val := by
      apply IntermediateField.adjoin_algHom_ext
      intro x hx
      change a x = b x
      rcases hx with rfl | hx
      · exact hcc
      · rw [Set.mem_singleton_iff.mp hx]
        exact hz
    apply AlgHom.ext
    intro x
    exact DFunLike.congr_fun hr ⟨x, by change x ∈ IntermediateField.adjoin ℚ ({c,z} : Set K); rw [hcz]; trivial⟩
  obtain ⟨j,hj,hin⟩ := good
  refine ⟨j,hj,?_⟩
  let E := IntermediateField.adjoin ℚ ({z + (j : K) * y} : Set K)
  have h : Function.Injective (fun a : X => a.comp E.val) := by
    intro a b he
    apply hin
    exact DFunLike.congr_fun he ⟨_, IntermediateField.subset_adjoin _ _ (Set.mem_singleton _)⟩
  have hb := Fintype.card_le_of_injective _ h
  unfold X at hb
  rw [AlgHom.card, AlgHom.card] at hb
  change E = ⊤
  apply top_unique
  intro x _
  have ht : E.toSubalgebra.toSubmodule = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    exact le_antisymm (Submodule.finrank_le _) hb
  change x ∈ E.toSubalgebra.toSubmodule
  rw [ht]
  trivial
