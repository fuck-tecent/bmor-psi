import Conjectures.Goldbach.Ogp13DominantTail.OgQDefs

/-! Packing a family of polynomials of degree less than K into d rows
of K complex coefficients, including empty rows. -/

namespace OG.Q
open Polynomial Finset

theorem unpack_exists (d K : ℕ) (b : Fin d → Polynomial ℂ) (h : ∀ i, (b i).natDegree < K) :
    ∃ v : Fin (d*K) → ℂ, unpack d K v = b := by
  let e : Fin d × Fin K ≃ Fin (d*K) := finProdFinEquiv
  have hf (i : Fin d) (j : Fin K) : flat i j = e (i,j) := by
    apply Fin.ext
    change i.val * K + j.val = j.val + K * i.val
    ac_rfl
  refine ⟨fun n => (b (e.symm n).1).coeff (e.symm n).2.val, ?_⟩
  funext i
  symm
  refine ((b i).as_sum_range_C_mul_X_pow' (h i)).trans ?_
  rw [Finset.sum_range, unpack]
  refine sum_congr rfl fun j _ => ?_
  rw [hf, e.symm_apply_apply]

private theorem unpack_coeff (d K : ℕ) (v : Fin (d*K) → ℂ) (i : Fin d) (j : Fin K) :
    (unpack d K v i).coeff j.val = v (flat i j) := by
  simp only [unpack, finsetSum_coeff, coeff_C_mul_X_pow, Fin.val_inj, Fintype.sum_ite_eq]

theorem unpack_ne (d K : ℕ) (v : Fin (d*K) → ℂ) (i : Fin d) :
    unpack d K v i ≠ 0 ↔ ∃ j : Fin K, v (flat i j) ≠ 0 := by
  constructor
  · intro h
    by_contra! he
    exact h (by simp [unpack, he])
  · rintro ⟨j, hj⟩ h
    exact hj (by rw [← unpack_coeff d K v i j, h, coeff_zero])

theorem unpack_deg (d K : ℕ) (v : Fin (d*K) → ℂ) (i : Fin d) (h : unpack d K v i ≠ 0) :
    (unpack d K v i).natDegree < K := by
  by_contra! he
  apply leadingCoeff_ne_zero.mpr h
  rw [leadingCoeff, unpack, finsetSum_coeff]
  apply sum_eq_zero
  intro j _
  rw [coeff_C_mul_X_pow]
  exact ite_eq_right (ne_of_gt (j.isLt.trans_le he))

end OG.Q
