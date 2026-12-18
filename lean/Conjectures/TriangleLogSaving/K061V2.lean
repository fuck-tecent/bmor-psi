import Mathlib.Analysis.Complex.Norm
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.Ring

private lemma ofReal_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    ((∑ i ∈ s, f i : ℝ) : ℂ) = ∑ i ∈ s, ((f i : ℝ) : ℂ) := by
  classical
  refine Finset.induction_on s ?_ ?_
  · simp only [Finset.sum_empty, Complex.ofReal_zero]
  · intro a t ha ih
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Complex.ofReal_add, ih]

theorem Conjectures.TriangleLogSaving.K061V2 : (∀ (m : ℕ) (p : Finset (Fin m) → ℝ) (K H : Fin m → Fin m → ℂ) (ρ : Fin m → ℝ),
  (∀ S, 0 ≤ p S) → (∑ S : Finset (Fin m), p S) = 1 →
  (∀ i, K i i = ((ρ i : ℝ) : ℂ)) →
  (∀ i j, K i j = starRingEnd ℂ (K j i)) →
  (∀ i, (∑ S : Finset (Fin m), if i ∈ S then p S else 0) = ρ i) →
  (∀ i j, i ≠ j →
    (∑ S : Finset (Fin m), if i ∈ S ∧ j ∈ S then p S else 0) = ρ i * ρ j - ‖K i j‖ ^ 2) →
  (∑ S : Finset (Fin m), ((p S : ℝ) : ℂ) *
      (∑ i : Fin m, ∑ j : Fin m, if i ∈ S ∧ j ∈ S then H i j else 0))
    - (∑ i : Fin m, ∑ j : Fin m, H i j * ((ρ i * ρ j : ℝ) : ℂ))
    = (∑ i : Fin m, H i i * ((ρ i : ℝ) : ℂ))
      - (∑ i : Fin m, ∑ j : Fin m, H i j * ((‖K i j‖ ^ 2 : ℝ) : ℂ)) ∧
  ((∑ i : Fin m, H i i * ((ρ i : ℝ) : ℂ))
      - (∑ i : Fin m, ∑ j : Fin m, H i j * ((‖K i j‖ ^ 2 : ℝ) : ℂ)))
    = (∑ i : Fin m, H i i * ((ρ i - ∑ j : Fin m, ‖K i j‖ ^ 2 : ℝ) : ℂ))
      + (1 / 2 : ℂ) * (∑ i : Fin m, ∑ j : Fin m,
          (H i i + H j j - H i j - H j i) * ((‖K i j‖ ^ 2 : ℝ) : ℂ))) := by
  intro m p K H ρ _ _ hKdiag hKherm hmarg1 hmarg2
  have hnorm_symm : ∀ i j : Fin m, ‖K i j‖ = ‖K j i‖ := by
    intro i j
    rw [hKherm i j, Complex.norm_conj]
  have hKdiag_norm_sq : ∀ i : Fin m, ‖K i i‖ ^ 2 = ρ i * ρ i := by
    intro i
    rw [hKdiag i, Complex.norm_real, Real.norm_eq_abs, sq_abs, sq]
  constructor
  · have hswap :
        (∑ S : Finset (Fin m), ((p S : ℝ) : ℂ) *
          (∑ i : Fin m, ∑ j : Fin m, if i ∈ S ∧ j ∈ S then H i j else 0))
        = ∑ i : Fin m, ∑ j : Fin m,
            H i j * (((∑ S : Finset (Fin m), if i ∈ S ∧ j ∈ S then p S else 0 : ℝ)) : ℂ) := by
      calc
        (∑ S : Finset (Fin m), ((p S : ℝ) : ℂ) *
            (∑ i : Fin m, ∑ j : Fin m, if i ∈ S ∧ j ∈ S then H i j else 0))
            = ∑ S : Finset (Fin m), ∑ i : Fin m, ∑ j : Fin m,
                ((p S : ℝ) : ℂ) * (if i ∈ S ∧ j ∈ S then H i j else 0) := by
              refine Finset.sum_congr rfl fun S _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [Finset.mul_sum]
        _ = ∑ i : Fin m, ∑ S : Finset (Fin m), ∑ j : Fin m,
              ((p S : ℝ) : ℂ) * (if i ∈ S ∧ j ∈ S then H i j else 0) := Finset.sum_comm
        _ = ∑ i : Fin m, ∑ j : Fin m, ∑ S : Finset (Fin m),
              ((p S : ℝ) : ℂ) * (if i ∈ S ∧ j ∈ S then H i j else 0) := by
              refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
        _ = ∑ i : Fin m, ∑ j : Fin m,
              H i j * (((∑ S : Finset (Fin m), if i ∈ S ∧ j ∈ S then p S else 0 : ℝ)) : ℂ) := by
              refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
              rw [ofReal_finset_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun S _ => ?_
              split_ifs <;> simp [mul_comm]
    rw [hswap]
    have hdiag_sum :
        (∑ i : Fin m, H i i * ((ρ i : ℝ) : ℂ)) =
          ∑ i : Fin m, ∑ j : Fin m, if i = j then H i j * ((ρ i : ℝ) : ℂ) else 0 := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_ite_eq Finset.univ i]
      simp only [Finset.mem_univ, ↓reduceIte]
    rw [hdiag_sum]
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hij : i = j
    · subst hij
      have hsame : (∑ S : Finset (Fin m), if i ∈ S ∧ i ∈ S then p S else 0) = ρ i := by
        simpa only [and_self] using hmarg1 i
      rw [hsame, hKdiag_norm_sq i]
      simp only [↓reduceIte]
    · rw [hmarg2 i j hij]
      simp only [hij, ↓reduceIte]
      push_cast
      ring
  · set S_diag : ℂ := ∑ i : Fin m, ∑ j : Fin m, H i i * ((‖K i j‖ ^ 2 : ℝ) : ℂ)
    set S_off : ℂ := ∑ i : Fin m, ∑ j : Fin m, H i j * ((‖K i j‖ ^ 2 : ℝ) : ℂ)
    have hterm1 :
        (∑ i : Fin m, H i i * ((ρ i - ∑ j : Fin m, ‖K i j‖ ^ 2 : ℝ) : ℂ))
        = (∑ i : Fin m, H i i * ((ρ i : ℝ) : ℂ)) - S_diag := by
      have h1 : ∀ i : Fin m,
          H i i * ((ρ i - ∑ j : Fin m, ‖K i j‖ ^ 2 : ℝ) : ℂ)
          = H i i * ((ρ i : ℝ) : ℂ) - ∑ j : Fin m, H i i * ((‖K i j‖ ^ 2 : ℝ) : ℂ) := by
        intro i
        rw [Complex.ofReal_sub, ofReal_finset_sum, mul_sub, Finset.mul_sum]
      simp_rw [h1]
      rw [Finset.sum_sub_distrib]
    have hswap_diag :
        (∑ i : Fin m, ∑ j : Fin m, H j j * ((‖K i j‖ ^ 2 : ℝ) : ℂ)) = S_diag := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [hnorm_symm j i]
    have hswap_off :
        (∑ i : Fin m, ∑ j : Fin m, H j i * ((‖K i j‖ ^ 2 : ℝ) : ℂ)) = S_off := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [hnorm_symm j i]
    have hterm2 :
        (∑ i : Fin m, ∑ j : Fin m,
          (H i i + H j j - H i j - H j i) * ((‖K i j‖ ^ 2 : ℝ) : ℂ))
        = S_diag + S_diag - S_off - S_off := by
      have hexp : ∀ i j : Fin m,
          (H i i + H j j - H i j - H j i) * ((‖K i j‖ ^ 2 : ℝ) : ℂ)
          = H i i * ((‖K i j‖ ^ 2 : ℝ) : ℂ)
            + H j j * ((‖K i j‖ ^ 2 : ℝ) : ℂ)
            - H i j * ((‖K i j‖ ^ 2 : ℝ) : ℂ)
            - H j i * ((‖K i j‖ ^ 2 : ℝ) : ℂ) := by
        intro i j
        ring
      simp_rw [hexp, Finset.sum_sub_distrib, Finset.sum_add_distrib]
      rw [hswap_diag, hswap_off]
    rw [hterm1, hterm2]
    ring
