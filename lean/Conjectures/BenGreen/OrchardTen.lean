import Mathlib
import Conjectures.BenGreen.OrchardDensity

/-!
# Ten Points on a Cubic Curve (Elekes–Szabó / Ben Green Problem 69 Variant)

We deduce `Conjectures.BenGreen.OrchardTen` directly from the verified repository theorem
`Conjectures.BenGreen.OrchardDensity` (Ben Green's Problem 69, resolved by Sohail Sarkar,
arXiv:2612.21250):
- If some line contains at least 10 points of `A`, pick any 10 of them and construct a nonzero
  degree-1 polynomial vanishing on that line.
- Otherwise every line contains at most 9 points of `A`. Every distinct 3-rich line is the
  affine span of at least one ordered rich pair in `A × A`, so the number of rich pairs is at
  least the number of distinct 3-rich lines (`≥ c |A|^2`). Applying
  `Conjectures.BenGreen.OrchardDensity` with `k = 9` and `δ = c` yields a positive proportion
  `c' |A|` of points of `A` on a nonzero cubic curve; for `|A| > ⌈10 / c'⌉`, this subset has
  cardinality at least 10.
-/

namespace Conjectures.BenGreen.OrchardTenAux

open scoped Finset Classical

private lemma linear_poly_exists_of_collinear (S : Finset (ℝ × ℝ))
    (hcol : Collinear ℝ (S : Set (ℝ × ℝ))) :
    ∃ F : MvPolynomial (Fin 2) ℝ,
      F ≠ 0 ∧ F.totalDegree ≤ 3 ∧ ∀ x ∈ S, MvPolynomial.eval ![x.1, x.2] F = 0 := by
  obtain ⟨p₀, v, hp⟩ := (collinear_iff_exists_forall_eq_smul_vadd (S : Set (ℝ × ℝ))).mp hcol
  let a : ℝ := if v = 0 then 1 else -v.2
  let b : ℝ := if v = 0 then 0 else v.1
  let d : ℝ := -(a * p₀.1 + b * p₀.2)
  have hab_ne : a ≠ 0 ∨ b ≠ 0 := by
    by_cases hv : v = 0
    · left; simp [a, hv]
    · by_cases hv1 : v.1 = 0
      · left
        simp only [a, hv, ↓reduceIte, neg_ne_zero]
        intro hv2
        apply hv
        exact Prod.ext hv1 hv2
      · right
        simp [b, hv, hv1]
  have hab_orth : a * v.1 + b * v.2 = 0 := by
    by_cases hv : v = 0
    · simp [a, b, hv]
    · simp only [a, b, hv, ↓reduceIte]
      ring
  let F : MvPolynomial (Fin 2) ℝ :=
    MvPolynomial.C a * MvPolynomial.X 0 + MvPolynomial.C b * MvPolynomial.X 1 + MvPolynomial.C d
  refine ⟨F, ?_, ?_, ?_⟩
  · intro hF
    have he0 : MvPolynomial.eval ![0, 0] F = 0 := by rw [hF]; simp
    have he1 : MvPolynomial.eval ![1, 0] F = 0 := by rw [hF]; simp
    have he2 : MvPolynomial.eval ![0, 1] F = 0 := by rw [hF]; simp
    simp only [F, map_add, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X,
      Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, mul_one, zero_add, add_zero] at he0 he1 he2
    rcases hab_ne with ha | hb
    · exact ha (by linarith)
    · exact hb (by linarith)
  · have h1 : (MvPolynomial.C a * MvPolynomial.X (0 : Fin 2)).totalDegree ≤ 1 := by
      calc (MvPolynomial.C a * MvPolynomial.X (0 : Fin 2)).totalDegree
          ≤ (MvPolynomial.C a).totalDegree + (MvPolynomial.X (0 : Fin 2)).totalDegree :=
            MvPolynomial.totalDegree_mul _ _
        _ ≤ 0 + 1 := by simp [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X]
        _ = 1 := by norm_num
    have h2 : (MvPolynomial.C b * MvPolynomial.X (1 : Fin 2)).totalDegree ≤ 1 := by
      calc (MvPolynomial.C b * MvPolynomial.X (1 : Fin 2)).totalDegree
          ≤ (MvPolynomial.C b).totalDegree + (MvPolynomial.X (1 : Fin 2)).totalDegree :=
            MvPolynomial.totalDegree_mul _ _
        _ ≤ 0 + 1 := by simp [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X]
        _ = 1 := by norm_num
    have h3 : (MvPolynomial.C d : MvPolynomial (Fin 2) ℝ).totalDegree ≤ 1 := by
      simp [MvPolynomial.totalDegree_C]
    have h12 : (MvPolynomial.C a * MvPolynomial.X (0 : Fin 2) +
        MvPolynomial.C b * MvPolynomial.X (1 : Fin 2)).totalDegree ≤ 1 :=
      (MvPolynomial.totalDegree_add _ _).trans (max_le h1 h2)
    have h123 : F.totalDegree ≤ 1 :=
      (MvPolynomial.totalDegree_add _ _).trans (max_le h12 h3)
    omega
  · intro x hx
    obtain ⟨r, hr⟩ := hp x (Finset.mem_coe.mpr hx)
    have hx1 : x.1 = r * v.1 + p₀.1 := by
      have := congr_arg Prod.fst hr
      simpa [vadd_eq_add] using this
    have hx2 : x.2 = r * v.2 + p₀.2 := by
      have := congr_arg Prod.snd hr
      simpa [vadd_eq_add] using this
    simp only [F, map_add, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X,
      Matrix.cons_val_zero, Matrix.cons_val_one, hx1, hx2, d]
    calc a * (r * v.1 + p₀.1) + b * (r * v.2 + p₀.2) + -(a * p₀.1 + b * p₀.2)
        = r * (a * v.1 + b * v.2) := by ring
      _ = 0 := by rw [hab_orth, mul_zero]

private lemma ncard_rich_lines_le_card_rich_pairs (A : Finset (ℝ × ℝ)) :
    {L : AffineSubspace ℝ (ℝ × ℝ) |
      ∃ x ∈ A, ∃ y ∈ A, ∃ z ∈ A, x ≠ y ∧ z ≠ x ∧ z ≠ y ∧
        z ∈ affineSpan ℝ ({x, y} : Set (ℝ × ℝ)) ∧
        L = affineSpan ℝ ({x, y} : Set (ℝ × ℝ))}.ncard ≤
    ((A ×ˢ A).filter (fun p => p.1 ≠ p.2 ∧
      ∃ z ∈ A, z ≠ p.1 ∧ z ≠ p.2 ∧ z ∈ affineSpan ℝ ({p.1, p.2} : Set (ℝ × ℝ)))).card := by
  let P := (A ×ˢ A).filter (fun p => p.1 ≠ p.2 ∧
    ∃ z ∈ A, z ≠ p.1 ∧ z ≠ p.2 ∧ z ∈ affineSpan ℝ ({p.1, p.2} : Set (ℝ × ℝ)))
  let φ : (ℝ × ℝ) × (ℝ × ℝ) → AffineSubspace ℝ (ℝ × ℝ) :=
    fun p => affineSpan ℝ ({p.1, p.2} : Set (ℝ × ℝ))
  have hsub :
      {L : AffineSubspace ℝ (ℝ × ℝ) |
        ∃ x ∈ A, ∃ y ∈ A, ∃ z ∈ A, x ≠ y ∧ z ≠ x ∧ z ≠ y ∧
          z ∈ affineSpan ℝ ({x, y} : Set (ℝ × ℝ)) ∧
          L = affineSpan ℝ ({x, y} : Set (ℝ × ℝ))} ⊆ φ '' (P : Set ((ℝ × ℝ) × (ℝ × ℝ))) := by
    rintro L ⟨x, hx, y, hy, z, hz, hxy, hzx, hzy, hzm, rfl⟩
    refine ⟨(x, y), ?_, rfl⟩
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_product]
    exact ⟨⟨hx, hy⟩, hxy, z, hz, hzx, hzy, hzm⟩
  calc {L : AffineSubspace ℝ (ℝ × ℝ) |
          ∃ x ∈ A, ∃ y ∈ A, ∃ z ∈ A, x ≠ y ∧ z ≠ x ∧ z ≠ y ∧
            z ∈ affineSpan ℝ ({x, y} : Set (ℝ × ℝ)) ∧
            L = affineSpan ℝ ({x, y} : Set (ℝ × ℝ))}.ncard
      ≤ (φ '' (P : Set ((ℝ × ℝ) × (ℝ × ℝ)))).ncard :=
        Set.ncard_le_ncard hsub (P.finite_toSet.image φ)
    _ ≤ (P : Set ((ℝ × ℝ) × (ℝ × ℝ))).ncard := Set.ncard_image_le P.finite_toSet
    _ = P.card := Set.ncard_coe_finset P

theorem orchard_ten_proof : (by
  classical
  exact
    ∀ c : ℝ, 0 < c → ∃ M : ℕ, ∀ A : Finset (ℝ × ℝ), M < A.card → c*(A.card : ℝ)^2 ≤ (({L : AffineSubspace ℝ (ℝ × ℝ) | ∃ x ∈ A, ∃ y ∈ A, ∃ z ∈ A, x ≠ y ∧ z ≠ x ∧ z ≠ y ∧ z ∈ affineSpan ℝ ({x,y} : Set (ℝ × ℝ)) ∧ L = affineSpan ℝ ({x,y} : Set (ℝ × ℝ))}.ncard : ℕ) : ℝ) → ∃ S : Finset (ℝ × ℝ), S ⊆ A ∧ S.card = 10 ∧ ∃ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 ∧ F.totalDegree ≤ 3 ∧ ∀ x ∈ S, MvPolynomial.eval ![x.1,x.2] F = 0) := by
  intro c hc
  obtain ⟨c', hc', hdens⟩ := Conjectures.BenGreen.OrchardDensity 9 c hc
  refine ⟨Nat.ceil ((10 : ℝ) / c'), ?_⟩
  intro A hM hL
  by_cases hcap : ∀ S : Finset (ℝ × ℝ), S ⊆ A → Collinear ℝ (S : Set (ℝ × ℝ)) → S.card ≤ 9
  · have hP : c * (A.card : ℝ) ^ 2 ≤
        (((A ×ˢ A).filter (fun p => p.1 ≠ p.2 ∧
          ∃ z ∈ A, z ≠ p.1 ∧ z ≠ p.2 ∧ z ∈ affineSpan ℝ ({p.1, p.2} : Set (ℝ × ℝ)))).card : ℝ) :=
      hL.trans (Nat.cast_le.mpr (ncard_rich_lines_le_card_rich_pairs A))
    obtain ⟨S', hS'A, hS'card, F, hF0, hFdeg, hFeval⟩ := hdens A hcap hP
    have hM_real : (10 : ℝ) / c' < (A.card : ℝ) := by
      have hceil : (10 : ℝ) / c' ≤ (Nat.ceil ((10 : ℝ) / c') : ℝ) := Nat.le_ceil _
      have hlt : (Nat.ceil ((10 : ℝ) / c') : ℝ) < (A.card : ℝ) := Nat.cast_lt.mpr hM
      linarith
    have h10_lt : (10 : ℝ) < c' * (A.card : ℝ) := by
      have h := (div_lt_iff₀ hc').mp hM_real
      linarith
    have h10_le : 10 ≤ S'.card := by
      have : (10 : ℝ) ≤ (S'.card : ℝ) := le_of_lt (h10_lt.trans_le hS'card)
      exact_mod_cast this
    obtain ⟨S, hSS', hScard⟩ := Finset.exists_subset_card_eq h10_le
    exact ⟨S, hSS'.trans hS'A, hScard, F, hF0, hFdeg, fun x hx => hFeval x (hSS' hx)⟩
  · push Not at hcap
    obtain ⟨T, hTA, hTcol, hTcard⟩ := hcap
    have h10_le : 10 ≤ T.card := by omega
    obtain ⟨S, hST, hScard⟩ := Finset.exists_subset_card_eq h10_le
    have hScol : Collinear ℝ (S : Set (ℝ × ℝ)) := hTcol.subset (Finset.coe_subset.mpr hST)
    obtain ⟨F, hF0, hFdeg, hFeval⟩ := linear_poly_exists_of_collinear S hScol
    exact ⟨S, hST.trans hTA, hScard, F, hF0, hFdeg, hFeval⟩

end Conjectures.BenGreen.OrchardTenAux

theorem Conjectures.BenGreen.OrchardTen : (by
  classical
  exact
    ∀ c : ℝ, 0 < c → ∃ M : ℕ, ∀ A : Finset (ℝ × ℝ), M < A.card → c*(A.card : ℝ)^2 ≤ (({L : AffineSubspace ℝ (ℝ × ℝ) | ∃ x ∈ A, ∃ y ∈ A, ∃ z ∈ A, x ≠ y ∧ z ≠ x ∧ z ≠ y ∧ z ∈ affineSpan ℝ ({x,y} : Set (ℝ × ℝ)) ∧ L = affineSpan ℝ ({x,y} : Set (ℝ × ℝ))}.ncard : ℕ) : ℝ) → ∃ S : Finset (ℝ × ℝ), S ⊆ A ∧ S.card = 10 ∧ ∃ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 ∧ F.totalDegree ≤ 3 ∧ ∀ x ∈ S, MvPolynomial.eval ![x.1,x.2] F = 0) :=
  Conjectures.BenGreen.OrchardTenAux.orchard_ten_proof
