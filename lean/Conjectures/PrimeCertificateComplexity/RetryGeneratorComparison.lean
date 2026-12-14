import Mathlib

theorem Conjectures.PrimeCertificateComplexity.RetryGeneratorComparison : (by
  classical
  exact
    ∀ (n : ℕ) (w c : Fin n → ℝ) (good : Finset (Fin n)) (M F : ℝ),
     (∀ i, 0 ≤ w i) → (∀ i, 0 ≤ c i) → Finset.univ.sum w = 1 →
     let δ := good.sum w
     let C := Finset.univ.sum (fun i => w i*c i)
     0 < δ →
     let G := ∑' j : ℕ, (1-δ)^j * C
     G = C/δ ∧ ((G < M ∧ G < F) ↔ (C < δ*M ∧ C < δ*F))) := by
  intro n w c good M F hw hc hsum
  change 0 < good.sum w →
    (∑' j : ℕ, (1 - good.sum w)^j * (Finset.univ.sum (fun i => w i*c i)))
      = (Finset.univ.sum (fun i => w i*c i)) / (good.sum w) ∧
    (((∑' j : ℕ, (1 - good.sum w)^j * (Finset.univ.sum (fun i => w i*c i))) < M ∧
      (∑' j : ℕ, (1 - good.sum w)^j * (Finset.univ.sum (fun i => w i*c i))) < F) ↔
     ((Finset.univ.sum (fun i => w i*c i)) < (good.sum w) * M ∧
      (Finset.univ.sum (fun i => w i*c i)) < (good.sum w) * F))
  intro hδ
  have hδle : good.sum w ≤ 1 := by
    rw [← hsum]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ good)
      (fun i _ _ => hw i)
  have hr0 : 0 ≤ 1 - good.sum w := by linarith
  have hr1 : 1 - good.sum w < 1 := by linarith
  have hgeom : (∑' j : ℕ, (1 - good.sum w)^j) = (1 - (1 - good.sum w))⁻¹ :=
    tsum_geometric_of_lt_one hr0 hr1
  have hdiv : (∑' j : ℕ, (1 - good.sum w)^j * (Finset.univ.sum (fun i => w i*c i)))
      = (Finset.univ.sum (fun i => w i*c i)) / (good.sum w) := by
    rw [tsum_mul_right, hgeom]
    have h1 : (1 - (1 - good.sum w)) = good.sum w := by ring
    rw [h1, div_eq_mul_inv, mul_comm]
  have hiff : ∀ X : ℝ,
      ((∑' j : ℕ, (1 - good.sum w)^j * (Finset.univ.sum (fun i => w i*c i))) < X) ↔
      ((Finset.univ.sum (fun i => w i*c i)) < (good.sum w) * X) := by
    intro X
    rw [hdiv]
    constructor
    · intro h
      have := (div_lt_iff₀ hδ).mp h
      linarith [mul_comm X (good.sum w)]
    · intro h
      exact (div_lt_iff₀ hδ).mpr (by linarith [mul_comm X (good.sum w)])
  refine ⟨hdiv, ?_⟩
  constructor
  · intro ⟨hM, hF⟩
    exact ⟨(hiff M).mp hM, (hiff F).mp hF⟩
  · intro ⟨hM, hF⟩
    exact ⟨(hiff M).mpr hM, (hiff F).mpr hF⟩
