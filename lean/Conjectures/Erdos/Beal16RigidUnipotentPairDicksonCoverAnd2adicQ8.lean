import Mathlib

namespace Beal16RigidAux

open scoped BigOperators Matrix

/-! ### Part 1: Rigid 2×2 Unipotent Pair Classification -/

section UnipotentPair

variable {k : Type} [Field k]

private lemma nilpotent_two_det_trace (N : Matrix (Fin 2) (Fin 2) k) (hN2 : N ^ 2 = 0) :
    Matrix.trace N = 0 ∧ Matrix.det N = 0 := by
  have h00 : N 0 0 * N 0 0 + N 0 1 * N 1 0 = 0 := by
    have h := congr_fun (congr_fun hN2 0) 0
    simpa [sq, Matrix.mul_apply, Fin.sum_univ_two] using h
  have h01 : N 0 1 * (N 0 0 + N 1 1) = 0 := by
    have h := congr_fun (congr_fun hN2 0) 1
    have h' : N 0 0 * N 0 1 + N 0 1 * N 1 1 = 0 := by
      simpa [sq, Matrix.mul_apply, Fin.sum_univ_two] using h
    linear_combination h'
  have h10 : N 1 0 * (N 0 0 + N 1 1) = 0 := by
    have h := congr_fun (congr_fun hN2 1) 0
    have h' : N 1 0 * N 0 0 + N 1 1 * N 1 0 = 0 := by
      simpa [sq, Matrix.mul_apply, Fin.sum_univ_two] using h
    linear_combination h'
  have h11 : N 1 0 * N 0 1 + N 1 1 * N 1 1 = 0 := by
    have h := congr_fun (congr_fun hN2 1) 1
    simpa [sq, Matrix.mul_apply, Fin.sum_univ_two] using h
  have htr : N 0 0 + N 1 1 = 0 := by
    by_contra hne
    have hb : N 0 1 = 0 := (mul_eq_zero.mp h01).resolve_right hne
    have hd : N 1 0 = 0 := (mul_eq_zero.mp h10).resolve_right hne
    rw [hb, hd, mul_zero, add_zero] at h00
    rw [hb, hd, mul_zero, zero_add] at h11
    have ha : N 0 0 = 0 := mul_self_eq_zero.mp h00
    have he : N 1 1 = 0 := mul_self_eq_zero.mp h11
    exact hne (by rw [ha, he, add_zero])
  have hdet : N 0 0 * N 1 1 - N 0 1 * N 1 0 = 0 := by
    have he : N 1 1 = -N 0 0 := eq_neg_of_add_eq_zero_right htr
    rw [he]
    linear_combination -h00
  exact ⟨by simpa [Matrix.trace, Matrix.diag, Fin.sum_univ_two] using htr,
    by simpa [Matrix.det_fin_two] using hdet⟩

private lemma unipotent_det_one (U : Matrix (Fin 2) (Fin 2) k) (hU2 : (U - 1) ^ 2 = 0) :
    Matrix.det U = 1 := by
  have ⟨htr, hdet⟩ := nilpotent_two_det_trace (U - 1) hU2
  have htr' : U 0 0 + U 1 1 - 2 = 0 := by
    simpa [Matrix.trace, Matrix.diag, Fin.sum_univ_two] using htr
  have hdet' : (U 0 0 - 1) * (U 1 1 - 1) - U 0 1 * U 1 0 = 0 := by
    simpa [Matrix.det_fin_two] using hdet
  rw [Matrix.det_fin_two]
  linear_combination hdet' + htr'

private lemma nilpotent_exists_nonzero_fixed (N : Matrix (Fin 2) (Fin 2) k)
    (hN0 : N ≠ 0) (hN2 : N ^ 2 = 0) :
    ∃ v : Fin 2 → k, v ≠ 0 ∧ N.mulVec v = 0 := by
  have hex : ∃ u : Fin 2 → k, N.mulVec u ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hN0
    ext i j
    have h := congr_fun (hall (Pi.single j 1)) i
    simpa [Matrix.mulVec_single] using h
  obtain ⟨u, hu⟩ := hex
  refine ⟨N.mulVec u, hu, ?_⟩
  rw [Matrix.mulVec_mulVec, ← sq, hN2, Matrix.zero_mulVec]

private lemma nilpotent_col0_zero_form (N : Matrix (Fin 2) (Fin 2) k)
    (hN2 : N ^ 2 = 0) (hcol0 : N 0 0 = 0 ∧ N 1 0 = 0) :
    N = Matrix.of ![![0, N 0 1], ![0, 0]] := by
  have ⟨htr, _⟩ := nilpotent_two_det_trace N hN2
  have htr' : N 0 0 + N 1 1 = 0 := by
    simpa [Matrix.trace, Matrix.diag, Fin.sum_univ_two] using htr
  have h11 : N 1 1 = 0 := by rw [hcol0.1, zero_add] at htr'; exact htr'
  ext i j
  fin_cases i <;> fin_cases j <;> simp [hcol0.1, hcol0.2, h11]

private lemma nilpotent_col1_zero_form (N : Matrix (Fin 2) (Fin 2) k)
    (hN2 : N ^ 2 = 0) (hcol1 : N 0 1 = 0 ∧ N 1 1 = 0) :
    N = Matrix.of ![![0, 0], ![N 1 0, 0]] := by
  have ⟨htr, _⟩ := nilpotent_two_det_trace N hN2
  have htr' : N 0 0 + N 1 1 = 0 := by
    simpa [Matrix.trace, Matrix.diag, Fin.sum_univ_two] using htr
  have h00 : N 0 0 = 0 := by rw [hcol1.2, add_zero] at htr'; exact htr'
  ext i j
  fin_cases i <;> fin_cases j <;> simp [h00, hcol1.1, hcol1.2]

private lemma trace_conj_gl (P : Matrix.GeneralLinearGroup (Fin 2) k)
    (A : Matrix (Fin 2) (Fin 2) k) :
    Matrix.trace (P⁻¹.val * A * P.val) = Matrix.trace A := by
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc]
  have hPP : P.val * P⁻¹.val = 1 := by simp
  rw [hPP, one_mul]

private lemma conj_unipotent_common_fixed_zero
    (U V : Matrix (Fin 2) (Fin 2) k) (c : k)
    (hU2 : (U - 1) ^ 2 = 0) (hV2 : (V - 1) ^ 2 = 0)
    (htr : Matrix.trace (U * V) = c) (hc : c ≠ 2)
    (v : Fin 2 → k) (hUv : U.mulVec v = v) (hVv : V.mulVec v = v) : v = 0 := by
  by_contra hv0
  have hNv1 : (U - 1).mulVec v = 0 := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, hUv, sub_self]
  have hNv2 : (V - 1).mulVec v = 0 := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, hVv, sub_self]
  -- Extend v to an invertible 2x2 matrix P whose first column is v
  have hexP : ∃ P : Matrix.GeneralLinearGroup (Fin 2) k, ∀ i, P.val i 0 = v i := by
    by_cases h0 : v 0 ≠ 0
    · let A : Matrix (Fin 2) (Fin 2) k := Matrix.of ![![v 0, 0], ![v 1, 1]]
      have hdet : A.det ≠ 0 := by simp [A, Matrix.det_fin_two, h0]
      refine ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero A hdet, fun i => ?_⟩
      fin_cases i <;> rfl
    · push Not at h0
      have h1 : v 1 ≠ 0 := by
        intro h1; apply hv0; ext i; fin_cases i <;> assumption
      let A : Matrix (Fin 2) (Fin 2) k := Matrix.of ![![v 0, 1], ![v 1, 0]]
      have hdet : A.det ≠ 0 := by simp [A, Matrix.det_fin_two, h0, h1]
      refine ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero A hdet, fun i => ?_⟩
      fin_cases i <;> rfl
  obtain ⟨P, hPcol0⟩ := hexP
  have hPP1 : P⁻¹.val * P.val = 1 := by simp
  have hPP2 : P.val * P⁻¹.val = 1 := by simp
  let N₁' := P⁻¹.val * (U - 1) * P.val
  let N₂' := P⁻¹.val * (V - 1) * P.val
  have hN₁'2 : N₁' ^ 2 = 0 := by
    have : N₁' * N₁' = P⁻¹.val * ((U - 1) ^ 2) * P.val := by
      simp only [N₁', sq, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc P.val P⁻¹.val, hPP2, one_mul]
    rw [sq, this, hU2, Matrix.mul_zero, Matrix.zero_mul]
  have hN₂'2 : N₂' ^ 2 = 0 := by
    have : N₂' * N₂' = P⁻¹.val * ((V - 1) ^ 2) * P.val := by
      simp only [N₂', sq, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc P.val P⁻¹.val, hPP2, one_mul]
    rw [sq, this, hV2, Matrix.mul_zero, Matrix.zero_mul]
  have hPe0 : P.val.mulVec (Pi.single 0 1) = v := by
    ext i; simp [Matrix.mulVec_single, hPcol0]
  have hcol0_1 : N₁' 0 0 = 0 ∧ N₁' 1 0 = 0 := by
    have hmul : N₁'.mulVec (Pi.single 0 1) = 0 := by
      simp only [N₁', Matrix.mul_assoc, ← Matrix.mulVec_mulVec, hPe0, hNv1, Matrix.mulVec_zero]
    exact ⟨by simpa [Matrix.mulVec_single] using congr_fun hmul 0,
      by simpa [Matrix.mulVec_single] using congr_fun hmul 1⟩
  have hcol0_2 : N₂' 0 0 = 0 ∧ N₂' 1 0 = 0 := by
    have hmul : N₂'.mulVec (Pi.single 0 1) = 0 := by
      simp only [N₂', Matrix.mul_assoc, ← Matrix.mulVec_mulVec, hPe0, hNv2, Matrix.mulVec_zero]
    exact ⟨by simpa [Matrix.mulVec_single] using congr_fun hmul 0,
      by simpa [Matrix.mulVec_single] using congr_fun hmul 1⟩
  have hf1 := nilpotent_col0_zero_form N₁' hN₁'2 hcol0_1
  have hf2 := nilpotent_col0_zero_form N₂' hN₂'2 hcol0_2
  have hU' : P⁻¹.val * U * P.val = 1 + N₁' := by
    simp only [N₁', Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hPP1]; abel
  have hV' : P⁻¹.val * V * P.val = 1 + N₂' := by
    simp only [N₂', Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hPP1]; abel
  have hprod : P⁻¹.val * (U * V) * P.val = (1 + N₁') * (1 + N₂') := by
    rw [← hU', ← hV']
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc P.val P⁻¹.val, hPP2, one_mul]
  have htr2 : Matrix.trace (U * V) = 2 := by
    rw [← trace_conj_gl P (U * V), hprod, hf1, hf2]
    simp [Matrix.trace, Matrix.diag, Fin.sum_univ_two, Matrix.mul_apply, one_add_one_eq_two]
  exact hc (htr.symm.trans htr2)

private lemma unipotent_pair_normal_form
    (U V : Matrix (Fin 2) (Fin 2) k) (c : k)
    (hU1 : U ≠ 1) (hU2 : (U - 1) ^ 2 = 0)
    (hV1 : V ≠ 1) (hV2 : (V - 1) ^ 2 = 0)
    (htr : Matrix.trace (U * V) = c) (hc : c ≠ 2) :
    ∃ P : Matrix.GeneralLinearGroup (Fin 2) k,
      P⁻¹.val * U * P.val = Matrix.of ![![1, 1], ![0, 1]] ∧
      P⁻¹.val * V * P.val = Matrix.of ![![1, 0], ![c - 2, 1]] := by
  have hN1_ne : U - 1 ≠ 0 := sub_ne_zero.mpr hU1
  have hN2_ne : V - 1 ≠ 0 := sub_ne_zero.mpr hV1
  obtain ⟨v₁, hv₁0, hN1v₁⟩ := nilpotent_exists_nonzero_fixed (U - 1) hN1_ne hU2
  obtain ⟨v₂, hv₂0, hN2v₂⟩ := nilpotent_exists_nonzero_fixed (V - 1) hN2_ne hV2
  have hUv₁ : U.mulVec v₁ = v₁ := by
    have h := hN1v₁; rw [Matrix.sub_mulVec, Matrix.one_mulVec] at h; exact sub_eq_zero.mp h
  have hVv₂ : V.mulVec v₂ = v₂ := by
    have h := hN2v₂; rw [Matrix.sub_mulVec, Matrix.one_mulVec] at h; exact sub_eq_zero.mp h
  let P₀M : Matrix (Fin 2) (Fin 2) k := Matrix.of ![![v₁ 0, v₂ 0], ![v₁ 1, v₂ 1]]
  have hdetP₀ : P₀M.det ≠ 0 := by
    intro hdet0
    rw [Matrix.det_fin_two] at hdet0
    simp only [P₀M, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at hdet0
    -- Linear dependence of v₁ and v₂ gives a nonzero common fixed vector
    have hdep : ∃ s : k, v₂ = s • v₁ := by
      by_cases h0 : v₁ 0 ≠ 0
      · refine ⟨v₂ 0 / v₁ 0, ?_⟩
        ext i; fin_cases i
        · simp [div_mul_cancel₀ _ h0]
        · change v₂ 1 = (v₂ 0 / v₁ 0) * v₁ 1
          field_simp [h0]; linear_combination hdet0
      · push Not at h0
        have h1 : v₁ 1 ≠ 0 := by
          intro h1; apply hv₁0; ext i; fin_cases i <;> assumption
        have hv₂0' : v₂ 0 = 0 := by
          rw [h0, zero_mul, zero_sub, neg_eq_zero] at hdet0
          exact (mul_eq_zero.mp hdet0).resolve_right h1
        refine ⟨v₂ 1 / v₁ 1, ?_⟩
        ext i; fin_cases i
        · simp [h0, hv₂0']
        · simp [div_mul_cancel₀ _ h1]
    obtain ⟨s, hs⟩ := hdep
    have hUv₂ : U.mulVec v₂ = v₂ := by rw [hs, Matrix.mulVec_smul, hUv₁]
    exact hv₂0 (conj_unipotent_common_fixed_zero U V c hU2 hV2 htr hc v₂ hUv₂ hVv₂)
  let P₀ : Matrix.GeneralLinearGroup (Fin 2) k :=
    Matrix.GeneralLinearGroup.mkOfDetNeZero P₀M hdetP₀
  have hP₀1 : P₀⁻¹.val * P₀.val = 1 := by simp
  have hP₀2 : P₀.val * P₀⁻¹.val = 1 := by simp
  let N₁' := P₀⁻¹.val * (U - 1) * P₀.val
  let N₂' := P₀⁻¹.val * (V - 1) * P₀.val
  have hN₁'2 : N₁' ^ 2 = 0 := by
    have : N₁' * N₁' = P₀⁻¹.val * ((U - 1) ^ 2) * P₀.val := by
      simp only [N₁', sq, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc P₀.val P₀⁻¹.val, hP₀2, one_mul]
    rw [sq, this, hU2, Matrix.mul_zero, Matrix.zero_mul]
  have hN₂'2 : N₂' ^ 2 = 0 := by
    have : N₂' * N₂' = P₀⁻¹.val * ((V - 1) ^ 2) * P₀.val := by
      simp only [N₂', sq, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc P₀.val P₀⁻¹.val, hP₀2, one_mul]
    rw [sq, this, hV2, Matrix.mul_zero, Matrix.zero_mul]
  have hP₀e0 : P₀.val.mulVec (Pi.single 0 1) = v₁ := by
    ext i; fin_cases i <;> simp [P₀, P₀M, Matrix.mulVec_single]
  have hP₀e1 : P₀.val.mulVec (Pi.single 1 1) = v₂ := by
    ext i; fin_cases i <;> simp [P₀, P₀M, Matrix.mulVec_single]
  have hcol0_1 : N₁' 0 0 = 0 ∧ N₁' 1 0 = 0 := by
    have hmul : N₁'.mulVec (Pi.single 0 1) = 0 := by
      simp only [N₁', Matrix.mul_assoc, ← Matrix.mulVec_mulVec, hP₀e0, hN1v₁, Matrix.mulVec_zero]
    exact ⟨by simpa [Matrix.mulVec_single] using congr_fun hmul 0,
      by simpa [Matrix.mulVec_single] using congr_fun hmul 1⟩
  have hcol1_2 : N₂' 0 1 = 0 ∧ N₂' 1 1 = 0 := by
    have hmul : N₂'.mulVec (Pi.single 1 1) = 0 := by
      simp only [N₂', Matrix.mul_assoc, ← Matrix.mulVec_mulVec, hP₀e1, hN2v₂, Matrix.mulVec_zero]
    exact ⟨by simpa [Matrix.mulVec_single] using congr_fun hmul 0,
      by simpa [Matrix.mulVec_single] using congr_fun hmul 1⟩
  have hf1 := nilpotent_col0_zero_form N₁' hN₁'2 hcol0_1
  have hf2 := nilpotent_col1_zero_form N₂' hN₂'2 hcol1_2
  let α : k := N₁' 0 1
  let β : k := N₂' 1 0
  have hα0 : α ≠ 0 := by
    intro hα
    have hN1z : N₁' = 0 := by
      rw [hf1]; ext i j; fin_cases i <;> fin_cases j <;> simp [hα, α]
    have hU0 : U - 1 = 0 := by
      calc U - 1 = P₀.val * N₁' * P₀⁻¹.val := by
            simp only [N₁', Matrix.mul_assoc]
            rw [← Matrix.mul_assoc P₀.val P₀⁻¹.val, hP₀2, one_mul, Matrix.mul_one]
        _ = 0 := by rw [hN1z, Matrix.mul_zero, Matrix.zero_mul]
    exact hN1_ne hU0
  have hU' : P₀⁻¹.val * U * P₀.val = 1 + N₁' := by
    simp only [N₁', Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hP₀1]; abel
  have hV' : P₀⁻¹.val * V * P₀.val = 1 + N₂' := by
    simp only [N₂', Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hP₀1]; abel
  have hαβ : α * β = c - 2 := by
    have hprod : P₀⁻¹.val * (U * V) * P₀.val = (1 + N₁') * (1 + N₂') := by
      rw [← hU', ← hV']
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc P₀.val P₀⁻¹.val, hP₀2, one_mul]
    have htr' : Matrix.trace ((1 + N₁') * (1 + N₂')) = 2 + α * β := by
      rw [hf1, hf2]
      simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_two, Matrix.mul_apply, Matrix.add_apply,
        Matrix.one_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Fin.isValue, ite_true, ite_false, zero_ne_one, one_ne_zero, α, β]
      ring
    have htrc : 2 + α * β = c := by
      rw [← htr', ← hprod, trace_conj_gl P₀ (U * V), htr]
    linear_combination htrc
  -- Rescale by D = diag(1, α⁻¹)
  let DM : Matrix (Fin 2) (Fin 2) k := Matrix.of ![![1, 0], ![0, α⁻¹]]
  have hdetD : DM.det ≠ 0 := by
    simp [DM, Matrix.det_fin_two, inv_ne_zero hα0]
  let D : Matrix.GeneralLinearGroup (Fin 2) k :=
    Matrix.GeneralLinearGroup.mkOfDetNeZero DM hdetD
  have hDinv : D⁻¹.val = Matrix.of ![![1, 0], ![0, α]] := by
    have hmul : Matrix.of ![![1, 0], ![0, α]] * D.val = 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [D, DM, Matrix.mul_apply, Fin.sum_univ_two, mul_inv_cancel₀ hα0]
    have hD2 : D.val * D⁻¹.val = 1 := by simp
    calc D⁻¹.val = 1 * D⁻¹.val := (one_mul _).symm
      _ = (Matrix.of ![![1, 0], ![0, α]] * D.val) * D⁻¹.val := by rw [hmul]
      _ = Matrix.of ![![1, 0], ![0, α]] * (D.val * D⁻¹.val) := Matrix.mul_assoc _ _ _
      _ = Matrix.of ![![1, 0], ![0, α]] := by rw [hD2, Matrix.mul_one]
  refine ⟨P₀ * D, ?_, ?_⟩
  · have hstep : (P₀ * D)⁻¹.val * U * (P₀ * D).val = 1 + D⁻¹.val * N₁' * D.val := by
      have hD1 : D⁻¹.val * D.val = 1 := by simp
      calc (P₀ * D)⁻¹.val * U * (P₀ * D).val = D⁻¹.val * (P₀⁻¹.val * U * P₀.val) * D.val := by
            simp only [mul_inv_rev, Units.val_mul, Matrix.mul_assoc]
        _ = D⁻¹.val * (1 + N₁') * D.val := by rw [hU']
        _ = 1 + D⁻¹.val * N₁' * D.val := by
            rw [Matrix.mul_add, Matrix.mul_one, Matrix.add_mul, hD1]
    rw [hstep, hf1, hDinv]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [D, DM, α, mul_inv_cancel₀ hα0]
  · have hstep : (P₀ * D)⁻¹.val * V * (P₀ * D).val = 1 + D⁻¹.val * N₂' * D.val := by
      have hD1 : D⁻¹.val * D.val = 1 := by simp
      calc (P₀ * D)⁻¹.val * V * (P₀ * D).val = D⁻¹.val * (P₀⁻¹.val * V * P₀.val) * D.val := by
            simp only [mul_inv_rev, Units.val_mul, Matrix.mul_assoc]
        _ = D⁻¹.val * (1 + N₂') * D.val := by rw [hV']
        _ = 1 + D⁻¹.val * N₂' * D.val := by
            rw [Matrix.mul_add, Matrix.mul_one, Matrix.add_mul, hD1]
    rw [hstep, hf2, hDinv]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [D, DM, β, hαβ]

private lemma unipotent_pair_conjunct1
    (U V : Matrix (Fin 2) (Fin 2) k) (c : k)
    (hU1 : U ≠ 1) (hU2 : (U - 1) ^ 2 = 0)
    (hV1 : V ≠ 1) (hV2 : (V - 1) ^ 2 = 0)
    (htr : Matrix.trace (U * V) = c) (hc : c ≠ 2) :
    (Matrix.det U = 1 ∧ Matrix.det V = 1) ∧
    (∀ v : Fin 2 → k, U.mulVec v = v → V.mulVec v = v → v = 0) ∧
    (∃ P : Matrix.GeneralLinearGroup (Fin 2) k,
      P⁻¹.val * U * P.val = Matrix.of ![![1, 1], ![0, 1]] ∧
      P⁻¹.val * V * P.val = Matrix.of ![![1, 0], ![c - 2, 1]]) ∧
    (∀ M : Matrix (Fin 2) (Fin 2) k,
      M * U = U * M → M * V = V * M → ∃ s : k, M = s • (1 : Matrix (Fin 2) (Fin 2) k)) ∧
    (∀ W : Submodule k (Fin 2 → k),
      (∀ x ∈ W, U.mulVec x ∈ W) → (∀ x ∈ W, V.mulVec x ∈ W) → W = ⊥ ∨ W = ⊤) := by
  have hnf := unipotent_pair_normal_form U V c hU1 hU2 hV1 hV2 htr hc
  obtain ⟨P, hPU, hPV⟩ := hnf
  have hPP1 : P⁻¹.val * P.val = 1 := by simp
  have hPP2 : P.val * P⁻¹.val = 1 := by simp
  have hc2 : c - 2 ≠ 0 := sub_ne_zero.mpr hc
  refine ⟨⟨unipotent_det_one U hU2, unipotent_det_one V hV2⟩,
    fun v hUv hVv => conj_unipotent_common_fixed_zero U V c hU2 hV2 htr hc v hUv hVv,
    ⟨P, hPU, hPV⟩, ?_, ?_⟩
  · -- Centralizer is scalar
    intro M hMU hMV
    let M' := P⁻¹.val * M * P.val
    let U₀ : Matrix (Fin 2) (Fin 2) k := Matrix.of ![![1, 1], ![0, 1]]
    let V₀ : Matrix (Fin 2) (Fin 2) k := Matrix.of ![![1, 0], ![c - 2, 1]]
    have hM'U₀ : M' * U₀ = U₀ * M' := by
      dsimp only [U₀]; rw [← hPU]
      calc M' * (P⁻¹.val * U * P.val) = P⁻¹.val * (M * U) * P.val := by
            simp only [M', Matrix.mul_assoc]
            rw [← Matrix.mul_assoc P.val P⁻¹.val, hPP2, one_mul]
        _ = P⁻¹.val * (U * M) * P.val := by rw [hMU]
        _ = (P⁻¹.val * U * P.val) * M' := by
            simp only [M', Matrix.mul_assoc]
            rw [← Matrix.mul_assoc P.val P⁻¹.val, hPP2, one_mul]
    have hM'V₀ : M' * V₀ = V₀ * M' := by
      dsimp only [V₀]; rw [← hPV]
      calc M' * (P⁻¹.val * V * P.val) = P⁻¹.val * (M * V) * P.val := by
            simp only [M', Matrix.mul_assoc]
            rw [← Matrix.mul_assoc P.val P⁻¹.val, hPP2, one_mul]
        _ = P⁻¹.val * (V * M) * P.val := by rw [hMV]
        _ = (P⁻¹.val * V * P.val) * M' := by
            simp only [M', Matrix.mul_assoc]
            rw [← Matrix.mul_assoc P.val P⁻¹.val, hPP2, one_mul]
    have h10 : M' 1 0 = 0 := by
      have h := congr_fun (congr_fun hM'U₀ 0) 0
      simp only [U₀, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, mul_zero, add_zero, one_mul] at h
      linear_combination -h
    have hdiag : M' 0 0 = M' 1 1 := by
      have h := congr_fun (congr_fun hM'U₀ 0) 1
      simp only [U₀, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, one_mul] at h
      linear_combination h
    have h01 : M' 0 1 = 0 := by
      have h := congr_fun (congr_fun hM'V₀ 0) 0
      simp only [V₀, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, one_mul] at h
      have h' : M' 0 1 * (c - 2) = 0 := by linear_combination h
      exact (mul_eq_zero.mp h').resolve_right hc2
    have hM'_sc : M' = M' 0 0 • (1 : Matrix (Fin 2) (Fin 2) k) := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [h10, h01, hdiag]
    refine ⟨M' 0 0, ?_⟩
    calc M = P.val * M' * P⁻¹.val := by
          simp only [M', Matrix.mul_assoc]
          rw [← Matrix.mul_assoc P.val P⁻¹.val, hPP2, one_mul, Matrix.mul_one]
      _ = P.val * (M' 0 0 • (1 : Matrix (Fin 2) (Fin 2) k)) * P⁻¹.val := by
          conv_lhs => rw [hM'_sc]
      _ = M' 0 0 • (1 : Matrix (Fin 2) (Fin 2) k) := by
          rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hPP2]
  · -- Irreducibility
    intro W hWU hWV
    by_cases hbot : W = ⊥
    · exact Or.inl hbot
    · right
      let W' : Submodule k (Fin 2 → k) := W.map P⁻¹.val.mulVecLin
      let U₀ : Matrix (Fin 2) (Fin 2) k := Matrix.of ![![1, 1], ![0, 1]]
      let V₀ : Matrix (Fin 2) (Fin 2) k := Matrix.of ![![1, 0], ![c - 2, 1]]
      have hW'U₀ : ∀ y ∈ W', U₀.mulVec y ∈ W' := by
        intro y hy
        rcases Submodule.mem_map.mp hy with ⟨x, hxW, rfl⟩
        refine Submodule.mem_map.mpr ⟨U.mulVec x, hWU x hxW, ?_⟩
        change P⁻¹.val.mulVec (U.mulVec x) = U₀.mulVec (P⁻¹.val.mulVec x)
        dsimp only [U₀]; rw [← hPU, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
        simp only [Matrix.mul_assoc, hPP2, Matrix.mul_one]
      have hW'V₀ : ∀ y ∈ W', V₀.mulVec y ∈ W' := by
        intro y hy
        rcases Submodule.mem_map.mp hy with ⟨x, hxW, rfl⟩
        refine Submodule.mem_map.mpr ⟨V.mulVec x, hWV x hxW, ?_⟩
        change P⁻¹.val.mulVec (V.mulVec x) = V₀.mulVec (P⁻¹.val.mulVec x)
        dsimp only [V₀]; rw [← hPV, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
        simp only [Matrix.mul_assoc, hPP2, Matrix.mul_one]
      have hW'ne : ∃ y ∈ W', y ≠ 0 := by
        have hne : ∃ x ∈ W, x ≠ 0 := by
          by_contra h
          push Not at h
          apply hbot
          exact (Submodule.eq_bot_iff W).mpr h
        obtain ⟨x, hxW, hx0⟩ := hne
        refine ⟨P⁻¹.val.mulVec x, Submodule.mem_map.mpr ⟨x, hxW, rfl⟩, ?_⟩
        intro hzero
        apply hx0
        calc x = (1 : Matrix (Fin 2) (Fin 2) k).mulVec x := (Matrix.one_mulVec x).symm
          _ = (P.val * P⁻¹.val).mulVec x := by rw [hPP2]
          _ = P.val.mulVec (P⁻¹.val.mulVec x) := (Matrix.mulVec_mulVec _ _ _).symm
          _ = 0 := by rw [hzero, Matrix.mulVec_zero]
      obtain ⟨y, hyW', hy0⟩ := hW'ne
      have he0 : (![1, 0] : Fin 2 → k) ∈ W' := by
        by_cases hy1 : y 1 ≠ 0
        · have hsub : U₀.mulVec y - y ∈ W' := W'.sub_mem (hW'U₀ y hyW') hyW'
          have hsc : (y 1)⁻¹ • (U₀.mulVec y - y) ∈ W' := W'.smul_mem _ hsub
          have heq : (y 1)⁻¹ • (U₀.mulVec y - y) = (![1, 0] : Fin 2 → k) := by
            ext i; fin_cases i
            · change (y 1)⁻¹ * (U₀.mulVec y 0 - y 0) = 1
              have h0 : U₀.mulVec y 0 = y 0 + y 1 := by
                simp [U₀, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
              rw [h0, add_sub_cancel_left, inv_mul_cancel₀ hy1]
            · change (y 1)⁻¹ * (U₀.mulVec y 1 - y 1) = 0
              have h1 : U₀.mulVec y 1 = y 1 := by
                simp [U₀, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
              rw [h1, sub_self, mul_zero]
          rwa [heq] at hsc
        · push Not at hy1
          have hy0' : y 0 ≠ 0 := by
            intro h0; apply hy0; ext i; fin_cases i <;> assumption
          have hsc : (y 0)⁻¹ • y ∈ W' := W'.smul_mem _ hyW'
          have heq : (y 0)⁻¹ • y = (![1, 0] : Fin 2 → k) := by
            ext i; fin_cases i
            · simp [inv_mul_cancel₀ hy0']
            · simp [hy1]
          rwa [heq] at hsc
      have he1 : (![0, 1] : Fin 2 → k) ∈ W' := by
        have hsub : V₀.mulVec (![1, 0] : Fin 2 → k) - (![1, 0] : Fin 2 → k) ∈ W' :=
          W'.sub_mem (hW'V₀ _ he0) he0
        have hsc : (c - 2)⁻¹ • (V₀.mulVec (![1, 0] : Fin 2 → k) - (![1, 0] : Fin 2 → k)) ∈ W' :=
          W'.smul_mem _ hsub
        have heq : (c - 2)⁻¹ • (V₀.mulVec (![1, 0] : Fin 2 → k) - (![1, 0] : Fin 2 → k)) =
            (![0, 1] : Fin 2 → k) := by
          ext i; fin_cases i
          · change (c - 2)⁻¹ * (V₀.mulVec (![1, 0] : Fin 2 → k) 0 - 1) = 0
            have h0 : V₀.mulVec (![1, 0] : Fin 2 → k) 0 = 1 := by
              simp [V₀, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
            rw [h0, sub_self, mul_zero]
          · change (c - 2)⁻¹ * (V₀.mulVec (![1, 0] : Fin 2 → k) 1 - 0) = 1
            have h1 : V₀.mulVec (![1, 0] : Fin 2 → k) 1 = c - 2 := by
              simp [V₀, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
            rw [h1, sub_zero, inv_mul_cancel₀ hc2]
        rwa [heq] at hsc
      have hW'top : ∀ z : Fin 2 → k, z ∈ W' := by
        intro z
        have hz : z = z 0 • (![1, 0] : Fin 2 → k) + z 1 • (![0, 1] : Fin 2 → k) := by
          ext i; fin_cases i <;> simp
        rw [hz]
        exact W'.add_mem (W'.smul_mem _ he0) (W'.smul_mem _ he1)
      rw [Submodule.eq_top_iff']
      intro x
      rcases Submodule.mem_map.mp (hW'top (P⁻¹.val.mulVec x)) with ⟨x', hx'W, hx'eq⟩
      have hxeq : x' = x := by
        have h1 : P.val.mulVec (P⁻¹.val.mulVec x') = P.val.mulVec (P⁻¹.val.mulVec x) :=
          congr_arg P.val.mulVec hx'eq
        simpa only [Matrix.mulVec_mulVec, hPP2, Matrix.one_mulVec] using h1
      rwa [← hxeq]

end UnipotentPair

/-! ### Part 2: Representation Rigidity and Unique Quadratic Twist on Normal Unipotent Pair -/

private lemma scalar_eq_of_smul_gl {k : Type} [Field k]
    (A : Matrix.GeneralLinearGroup (Fin 2) k) {s₁ s₂ : k}
    (h : s₁ • A.val = s₂ • A.val) : s₁ = s₂ := by
  have h1 : (s₁ • A.val) * A⁻¹.val = (s₂ • A.val) * A⁻¹.val := congr_arg (· * A⁻¹.val) h
  have hAA : A.val * A⁻¹.val = 1 := by simp
  rw [Matrix.smul_mul, Matrix.smul_mul, hAA] at h1
  have h00 := congr_fun (congr_fun h1 0) 0
  simpa using h00

private lemma rep_rigidity_conjunct2
    (k : Type) [Field k] (G : Type) [Group G] (n₁ n₂ : G)
    (N : Subgroup G) (hN : N = Subgroup.closure ({n₁, n₂} : Set G)) (hNnorm : N.Normal)
    (ρ₁ ρ₂ : G →* Matrix.GeneralLinearGroup (Fin 2) k) (c : k)
    (hdet : ∀ g : G, Matrix.det (ρ₁ g).val = Matrix.det (ρ₂ g).val)
    (h11 : (ρ₁ n₁).val ≠ 1) (h11u : ((ρ₁ n₁).val - 1) ^ 2 = 0)
    (h12 : (ρ₁ n₂).val ≠ 1) (h12u : ((ρ₁ n₂).val - 1) ^ 2 = 0)
    (h21 : (ρ₂ n₁).val ≠ 1) (h21u : ((ρ₂ n₁).val - 1) ^ 2 = 0)
    (h22 : (ρ₂ n₂).val ≠ 1) (h22u : ((ρ₂ n₂).val - 1) ^ 2 = 0)
    (htr1 : Matrix.trace ((ρ₁ n₁).val * (ρ₁ n₂).val) = c)
    (htr2 : Matrix.trace ((ρ₂ n₁).val * (ρ₂ n₂).val) = c)
    (hc : c ≠ 2) :
    ∃! η : G →* kˣ,
      (∀ g : G, η g ^ 2 = 1) ∧
      (∀ n ∈ N, η n = 1) ∧
      ∃ Q : Matrix.GeneralLinearGroup (Fin 2) k,
        ∀ g : G, (ρ₂ g).val = (η g : k) • (Q.val * (ρ₁ g).val * Q⁻¹.val) := by
  have hcl1 := unipotent_pair_conjunct1 (ρ₁ n₁).val (ρ₁ n₂).val c h11 h11u h12 h12u htr1 hc
  have hcl2 := unipotent_pair_conjunct1 (ρ₂ n₁).val (ρ₂ n₂).val c h21 h21u h22 h22u htr2 hc
  obtain ⟨P₁, hP₁1, hP₁2⟩ := hcl1.2.2.1
  obtain ⟨P₂, hP₂1, hP₂2⟩ := hcl2.2.2.1
  let Q : Matrix.GeneralLinearGroup (Fin 2) k := P₂ * P₁⁻¹
  have hQ_n1 : Q * ρ₁ n₁ * Q⁻¹ = ρ₂ n₁ := by
    apply Units.ext
    simp only [Q, mul_inv_rev, inv_inv, Units.val_mul, Matrix.mul_assoc]
    have h1 : P₁⁻¹.val * (ρ₁ n₁).val * P₁.val = P₂⁻¹.val * (ρ₂ n₁).val * P₂.val :=
      hP₁1.trans hP₂1.symm
    have hP2l : P₂.val * P₂⁻¹.val = 1 := by simp
    calc P₂.val * (P₁⁻¹.val * ((ρ₁ n₁).val * (P₁.val * P₂⁻¹.val)))
        = P₂.val * (P₁⁻¹.val * (ρ₁ n₁).val * P₁.val) * P₂⁻¹.val := by simp only [Matrix.mul_assoc]
      _ = P₂.val * (P₂⁻¹.val * (ρ₂ n₁).val * P₂.val) * P₂⁻¹.val := by rw [h1]
      _ = (P₂.val * P₂⁻¹.val) * (ρ₂ n₁).val * (P₂.val * P₂⁻¹.val) := by simp only [Matrix.mul_assoc]
      _ = (ρ₂ n₁).val := by rw [hP2l, one_mul, Matrix.mul_one]
  have hQ_n2 : Q * ρ₁ n₂ * Q⁻¹ = ρ₂ n₂ := by
    apply Units.ext
    simp only [Q, mul_inv_rev, inv_inv, Units.val_mul, Matrix.mul_assoc]
    have h2 : P₁⁻¹.val * (ρ₁ n₂).val * P₁.val = P₂⁻¹.val * (ρ₂ n₂).val * P₂.val :=
      hP₁2.trans hP₂2.symm
    have hP2l : P₂.val * P₂⁻¹.val = 1 := by simp
    calc P₂.val * (P₁⁻¹.val * ((ρ₁ n₂).val * (P₁.val * P₂⁻¹.val)))
        = P₂.val * (P₁⁻¹.val * (ρ₁ n₂).val * P₁.val) * P₂⁻¹.val := by simp only [Matrix.mul_assoc]
      _ = P₂.val * (P₂⁻¹.val * (ρ₂ n₂).val * P₂.val) * P₂⁻¹.val := by rw [h2]
      _ = (P₂.val * P₂⁻¹.val) * (ρ₂ n₂).val * (P₂.val * P₂⁻¹.val) := by simp only [Matrix.mul_assoc]
      _ = (ρ₂ n₂).val := by rw [hP2l, one_mul, Matrix.mul_one]
  -- Equality on all of N = closure {n₁, n₂}
  have hQ_N : ∀ n ∈ N, Q * ρ₁ n * Q⁻¹ = ρ₂ n := by
    let eqSub : Subgroup G :=
      { carrier := {n : G | Q * ρ₁ n * Q⁻¹ = ρ₂ n}
        one_mem' := by simp
        mul_mem' := fun {a b} ha hb => by
          show Q * ρ₁ (a * b) * Q⁻¹ = ρ₂ (a * b)
          rw [map_mul, map_mul, ← ha, ← hb]
          group
        inv_mem' := fun {a} ha => by
          show Q * ρ₁ a⁻¹ * Q⁻¹ = ρ₂ a⁻¹
          rw [map_inv, map_inv, ← ha]
          group }
    have hle : N ≤ eqSub := by
      rw [hN, Subgroup.closure_le]
      intro x hx
      rcases hx with rfl | rfl
      · exact hQ_n1
      · exact hQ_n2
    exact fun n hn => hle hn
  -- For every g ∈ G, M(g) = ρ₂(g) * (Q * ρ₁(g) * Q⁻¹)⁻¹ centralizes ρ₂(n₁) and ρ₂(n₂)
  have hscalar : ∀ g : G, ∃ u : kˣ, u ^ 2 = 1 ∧
      (ρ₂ g).val = (u : k) • (Q.val * (ρ₁ g).val * Q⁻¹.val) := by
    intro g
    let Mg : Matrix.GeneralLinearGroup (Fin 2) k := ρ₂ g * (Q * ρ₁ g * Q⁻¹)⁻¹
    have hcomm : ∀ n ∈ N, Mg.val * (ρ₂ n).val = (ρ₂ n).val * Mg.val := by
      intro n hn
      have hconj_mem : g⁻¹ * n * g ∈ N := by
        have h := hNnorm.conj_mem n hn g⁻¹
        simpa [inv_inv] using h
      have hEq : Q * ρ₁ (g⁻¹ * n * g) * Q⁻¹ = ρ₂ (g⁻¹ * n * g) := hQ_N _ hconj_mem
      have hgl : Mg * ρ₂ n = ρ₂ n * Mg := by
        have hEq' : Q * (ρ₁ g)⁻¹ * ρ₁ n * ρ₁ g * Q⁻¹ = (ρ₂ g)⁻¹ * ρ₂ n * ρ₂ g := by
          simpa [map_mul, map_inv, mul_assoc] using hEq
        have h1 : Mg * ρ₂ n * Mg⁻¹ = ρ₂ n := by
          have hA : Mg = ρ₂ g * Q * (ρ₁ g)⁻¹ * Q⁻¹ := by simp only [Mg]; group
          rw [hA]
          calc ρ₂ g * Q * (ρ₁ g)⁻¹ * Q⁻¹ * ρ₂ n * (ρ₂ g * Q * (ρ₁ g)⁻¹ * Q⁻¹)⁻¹
              = ρ₂ g * Q * (ρ₁ g)⁻¹ * Q⁻¹ * (Q * ρ₁ n * Q⁻¹) * (Q * ρ₁ g * Q⁻¹ * (ρ₂ g)⁻¹) := by
                  rw [hQ_N n hn]; group
            _ = ρ₂ g * (Q * (ρ₁ g)⁻¹ * ρ₁ n * ρ₁ g * Q⁻¹) * (ρ₂ g)⁻¹ := by group
            _ = ρ₂ g * ((ρ₂ g)⁻¹ * ρ₂ n * ρ₂ g) * (ρ₂ g)⁻¹ := by rw [hEq']
            _ = ρ₂ n := by group
        calc Mg * ρ₂ n = (Mg * ρ₂ n * Mg⁻¹) * Mg := by group
          _ = ρ₂ n * Mg := by rw [h1]
      simpa [Units.val_mul] using congr_arg Units.val hgl
    have hn1N : n₁ ∈ N := by rw [hN]; exact Subgroup.subset_closure (by simp)
    have hn2N : n₂ ∈ N := by rw [hN]; exact Subgroup.subset_closure (by simp)
    obtain ⟨s, hs⟩ := hcl2.2.2.2.1 Mg.val (hcomm n₁ hn1N) (hcomm n₂ hn2N)
    have hdetMg : Matrix.det Mg.val = 1 := by
      have hdetQ : Matrix.det Q.val * Matrix.det Q⁻¹.val = 1 := by
        rw [← Matrix.det_mul]
        have hQQ : Q.val * Q⁻¹.val = 1 := by simp
        rw [hQQ, Matrix.det_one]
      have hdetr1 : Matrix.det (ρ₁ g).val * Matrix.det (ρ₁ g)⁻¹.val = 1 := by
        rw [← Matrix.det_mul]
        have hrr : (ρ₁ g).val * (ρ₁ g)⁻¹.val = 1 := by simp
        rw [hrr, Matrix.det_one]
      have hMg_eq : Mg.val = (ρ₂ g).val * Q.val * (ρ₁ g)⁻¹.val * Q⁻¹.val := by
        have : Mg = ρ₂ g * Q * (ρ₁ g)⁻¹ * Q⁻¹ := by simp only [Mg]; group
        simpa [Units.val_mul, Matrix.mul_assoc] using congr_arg Units.val this
      rw [hMg_eq, Matrix.det_mul, Matrix.det_mul, Matrix.det_mul, ← hdet g]
      calc Matrix.det (ρ₁ g).val * Matrix.det Q.val * Matrix.det (ρ₁ g)⁻¹.val * Matrix.det Q⁻¹.val
          = (Matrix.det (ρ₁ g).val * Matrix.det (ρ₁ g)⁻¹.val) *
            (Matrix.det Q.val * Matrix.det Q⁻¹.val) := by ring
        _ = 1 := by rw [hdetr1, hdetQ, mul_one]
    have hs2 : s ^ 2 = 1 := by
      have h := congr_arg Matrix.det hs
      rw [hdetMg, Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one] at h
      exact h.symm
    have hs0 : s ≠ 0 := by intro h0; rw [h0, zero_pow (by norm_num)] at hs2; exact zero_ne_one hs2
    refine ⟨Units.mk0 s hs0, Units.ext (by simpa using hs2), ?_⟩
    have hmul : Mg.val * (Q * ρ₁ g * Q⁻¹).val = (ρ₂ g).val := by
      have : Mg * (Q * ρ₁ g * Q⁻¹) = ρ₂ g := inv_mul_cancel_right _ _
      simpa [Units.val_mul] using congr_arg Units.val this
    rw [← hmul, hs, Matrix.smul_mul, one_mul]
    simp [Units.val_mul]
  choose ηFun hηSq hηEq using hscalar
  let η : G →* kˣ :=
    { toFun := ηFun
      map_one' := by
        have h1 := hηEq 1
        simp only [map_one, Units.val_one, Matrix.mul_one] at h1
        have hQQ : Q.val * Q⁻¹.val = 1 := by simp
        rw [hQQ] at h1
        apply Units.ext
        have h00 := congr_fun (congr_fun h1 0) 0
        simpa using h00.symm
      map_mul' := fun g₁ g₂ => by
        apply Units.ext
        have h12 := hηEq (g₁ * g₂)
        have h1 := hηEq g₁
        have h2 := hηEq g₂
        have hmul_gl : (Q.val * (ρ₁ g₁).val * Q⁻¹.val) * (Q.val * (ρ₁ g₂).val * Q⁻¹.val) =
            Q.val * (ρ₁ (g₁ * g₂)).val * Q⁻¹.val := by
          have h : (Q * ρ₁ g₁ * Q⁻¹) * (Q * ρ₁ g₂ * Q⁻¹) = Q * ρ₁ (g₁ * g₂) * Q⁻¹ := by
            rw [map_mul]; group
          exact congr_arg Units.val h
        have hprod : (ρ₂ (g₁ * g₂)).val =
            ((ηFun g₁ : k) * (ηFun g₂ : k)) • (Q.val * (ρ₁ (g₁ * g₂)).val * Q⁻¹.val) := by
          rw [map_mul, Units.val_mul, h1, h2, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hmul_gl]
        have heq : (ηFun (g₁ * g₂) : k) • (Q * ρ₁ (g₁ * g₂) * Q⁻¹).val =
            ((ηFun g₁ : k) * (ηFun g₂ : k)) • (Q * ρ₁ (g₁ * g₂) * Q⁻¹).val := by
          simpa [Units.val_mul] using h12.symm.trans hprod
        exact scalar_eq_of_smul_gl (Q * ρ₁ (g₁ * g₂) * Q⁻¹) heq }
  refine ⟨η, ⟨hηSq, ?_, ⟨Q, hηEq⟩⟩, ?_⟩
  · -- η n = 1 for n ∈ N
    intro n hn
    apply Units.ext
    have h1 : (ρ₂ n).val = (ηFun n : k) • (Q * ρ₁ n * Q⁻¹).val := by
      simpa [Units.val_mul] using hηEq n
    have h2 : (ρ₂ n).val = (Q * ρ₁ n * Q⁻¹).val := congr_arg Units.val (hQ_N n hn).symm
    have h3 : (ηFun n : k) • (Q * ρ₁ n * Q⁻¹).val = (1 : k) • (Q * ρ₁ n * Q⁻¹).val := by
      rw [one_smul]; exact h1.symm.trans h2
    exact scalar_eq_of_smul_gl (Q * ρ₁ n * Q⁻¹) h3
  · -- Uniqueness of η
    intro η' ⟨_, hη'N, ⟨Q', hQ'⟩⟩
    ext g
    have hn1N : n₁ ∈ N := by rw [hN]; exact Subgroup.subset_closure (by simp)
    have hn2N : n₂ ∈ N := by rw [hN]; exact Subgroup.subset_closure (by simp)
    have hcomm : ∀ n ∈ N, (Q⁻¹ * Q').val * (ρ₁ n).val = (ρ₁ n).val * (Q⁻¹ * Q').val := by
      intro n hn
      have h1 : (ρ₂ n).val = Q.val * (ρ₁ n).val * Q⁻¹.val :=
        congr_arg Units.val (hQ_N n hn).symm
      have h2 : (ρ₂ n).val = Q'.val * (ρ₁ n).val * Q'⁻¹.val := by
        simpa [hη'N n hn] using hQ' n
      have hgl : Q * ρ₁ n * Q⁻¹ = Q' * ρ₁ n * Q'⁻¹ := Units.ext (by
        simpa [Units.val_mul] using h1.symm.trans h2)
      have hgl2 : (Q⁻¹ * Q') * ρ₁ n = ρ₁ n * (Q⁻¹ * Q') := by
        calc (Q⁻¹ * Q') * ρ₁ n = Q⁻¹ * (Q' * ρ₁ n * Q'⁻¹) * Q' := by group
          _ = Q⁻¹ * (Q * ρ₁ n * Q⁻¹) * Q' := by rw [← hgl]
          _ = ρ₁ n * (Q⁻¹ * Q') := by group
      simpa [Units.val_mul] using congr_arg Units.val hgl2
    obtain ⟨s, hs⟩ := hcl1.2.2.2.1 (Q⁻¹ * Q').val (hcomm n₁ hn1N) (hcomm n₂ hn2N)
    have hs0 : s ≠ 0 := by
      intro h0
      rw [h0, zero_smul] at hs
      have hdet0 := congr_arg Matrix.det hs
      rw [Matrix.det_zero] at hdet0
      exact (Matrix.GeneralLinearGroup.det_ne_zero (Q⁻¹ * Q')) hdet0
    have hQ'eq : Q'.val = s • Q.val := by
      have : Q' = Q * (Q⁻¹ * Q') := by group
      rw [congr_arg Units.val this, Units.val_mul, hs, Matrix.mul_smul, Matrix.mul_one]
    have hQ'inv : Q'⁻¹.val = s⁻¹ • Q⁻¹.val := by
      have hmul : (s⁻¹ • Q⁻¹.val) * Q'.val = 1 := by
        rw [hQ'eq, Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hs0, one_smul]
        simp
      have hQ'r : Q'.val * Q'⁻¹.val = 1 := by simp
      calc Q'⁻¹.val = 1 * Q'⁻¹.val := (one_mul _).symm
        _ = ((s⁻¹ • Q⁻¹.val) * Q'.val) * Q'⁻¹.val := by rw [hmul]
        _ = (s⁻¹ • Q⁻¹.val) * (Q'.val * Q'⁻¹.val) := Matrix.mul_assoc _ _ _
        _ = s⁻¹ • Q⁻¹.val := by rw [hQ'r, Matrix.mul_one]
    have hconj_eq : Q'.val * (ρ₁ g).val * Q'⁻¹.val = Q.val * (ρ₁ g).val * Q⁻¹.val := by
      rw [hQ'eq, hQ'inv, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
        mul_inv_cancel₀ hs0, one_smul]
    have hsc : (η' g : k) • (Q * ρ₁ g * Q⁻¹).val = (η g : k) • (Q * ρ₁ g * Q⁻¹).val := by
      have h1 := hQ' g
      have h2 := hηEq g
      rw [hconj_eq] at h1
      simpa [η, Units.val_mul] using h1.symm.trans h2
    exact scalar_eq_of_smul_gl (Q * ρ₁ g * Q⁻¹) hsc

/-! ### Part 3–5: Dickson Polynomial Identities -/

private def dicksonPair (R : Type) [CommRing R] (n : ℕ) (X u : R) : R × R :=
  Nat.rec ((2 : R), X) (fun _ acc => (acc.2, X * acc.2 - u * acc.1)) n

private lemma dicksonPair_laurent (R : Type) [CommRing R] (n : ℕ) (Z : Rˣ) (u : R) :
    dicksonPair R n ((Z : R) + u * ((Z⁻¹ : Rˣ) : R)) u =
      ((Z : R) ^ n + u ^ n * ((Z⁻¹ : Rˣ) : R) ^ n,
       (Z : R) ^ (n + 1) + u ^ (n + 1) * ((Z⁻¹ : Rˣ) : R) ^ (n + 1)) := by
  induction n with
  | zero =>
    simp [dicksonPair, one_add_one_eq_two]
  | succ m ih =>
    change ((dicksonPair R m _ u).2,
        ((Z : R) + u * ((Z⁻¹ : Rˣ) : R)) * (dicksonPair R m _ u).2 - u * (dicksonPair R m _ u).1) = _
    rw [ih]
    refine Prod.ext rfl ?_
    have hZZ : (Z : R) * ((Z⁻¹ : Rˣ) : R) = 1 := by simp
    have h1 : (Z : R) * (u ^ (m + 1) * ((Z⁻¹ : Rˣ) : R) ^ (m + 1)) =
        u ^ (m + 1) * ((Z⁻¹ : Rˣ) : R) ^ m := by
      rw [pow_succ ((Z⁻¹ : Rˣ) : R) m]
      calc (Z : R) * (u ^ (m + 1) * (((Z⁻¹ : Rˣ) : R) ^ m * ((Z⁻¹ : Rˣ) : R)))
          = u ^ (m + 1) * ((Z : R) * ((Z⁻¹ : Rˣ) : R)) * ((Z⁻¹ : Rˣ) : R) ^ m := by ring
        _ = u ^ (m + 1) * ((Z⁻¹ : Rˣ) : R) ^ m := by rw [hZZ, mul_one]
    have h2 : u * ((Z⁻¹ : Rˣ) : R) * (Z : R) ^ (m + 1) = u * (Z : R) ^ m := by
      rw [pow_succ (Z : R) m]
      calc u * ((Z⁻¹ : Rˣ) : R) * ((Z : R) ^ m * (Z : R))
          = u * ((Z : R) * ((Z⁻¹ : Rˣ) : R)) * (Z : R) ^ m := by ring
        _ = u * (Z : R) ^ m := by rw [hZZ, mul_one]
    calc ((Z : R) + u * ((Z⁻¹ : Rˣ) : R)) *
            ((Z : R) ^ (m + 1) + u ^ (m + 1) * ((Z⁻¹ : Rˣ) : R) ^ (m + 1)) -
            u * ((Z : R) ^ m + u ^ m * ((Z⁻¹ : Rˣ) : R) ^ m)
        = (Z : R) * (Z : R) ^ (m + 1) +
          (Z : R) * (u ^ (m + 1) * ((Z⁻¹ : Rˣ) : R) ^ (m + 1)) +
          u * ((Z⁻¹ : Rˣ) : R) * (Z : R) ^ (m + 1) +
          (u * u ^ (m + 1)) * (((Z⁻¹ : Rˣ) : R) * ((Z⁻¹ : Rˣ) : R) ^ (m + 1)) -
          u * (Z : R) ^ m - (u * u ^ m) * ((Z⁻¹ : Rˣ) : R) ^ m := by ring
      _ = (Z : R) ^ (m + 2) + u ^ (m + 2) * ((Z⁻¹ : Rˣ) : R) ^ (m + 2) := by
          rw [h1, h2]
          simp only [pow_succ]
          ring

private lemma dickson_laurent (R : Type) [CommRing R] (n : ℕ) (Z : Rˣ) (u : R) :
    (dicksonPair R n ((Z : R) + u * ((Z⁻¹ : Rˣ) : R)) u).1 =
      (Z : R) ^ n + u ^ n * ((Z⁻¹ : Rˣ) : R) ^ n :=
  congr_arg Prod.fst (dicksonPair_laurent R n Z u)

private lemma dickson_double_cover (K : Type) [Field K] (g : ℕ) (Z Y u s : K)
    (hZ : Z ≠ 0)
    (hY : Y ^ 2 = Z * (Z ^ (2 * (2 * g + 1)) + s * Z ^ (2 * g + 1) - u ^ (2 * g + 1))) :
    (Y / Z ^ (g + 1)) ^ 2 = (dicksonPair K (2 * g + 1) (Z - u * Z⁻¹) (-u)).1 + s := by
  let Zu : Kˣ := Units.mk0 Z hZ
  have hL := dickson_laurent K (2 * g + 1) Zu (-u)
  have harg : (Zu : K) + (-u) * ((Zu⁻¹ : Kˣ) : K) = Z - u * Z⁻¹ := by
    simp [Zu, sub_eq_add_neg]
  rw [harg] at hL
  rw [hL]
  have hodd : (-u) ^ (2 * g + 1) = -(u ^ (2 * g + 1)) := by
    rw [neg_pow]
    have : (-1 : K) ^ (2 * g + 1) = -1 := Odd.neg_one_pow ⟨g, rfl⟩
    rw [this, neg_one_mul]
  rw [hodd]
  have hZinv : ((Zu⁻¹ : Kˣ) : K) = Z⁻¹ := rfl
  have hZval : (Zu : K) = Z := rfl
  rw [hZinv, hZval, div_pow, hY, ← pow_mul, inv_pow]
  have hexp1 : (g + 1) * 2 = 2 * g + 2 := by ring
  have hexp2 : 2 * (2 * g + 1) = (2 * g + 1) + (2 * g + 1) := by ring
  have hexp3 : 2 * g + 2 = 1 + (2 * g + 1) := by ring
  rw [hexp1, hexp2, hexp3, pow_add, pow_add, pow_one]
  have hZp : Z ^ (2 * g + 1) ≠ 0 := pow_ne_zero _ hZ
  field_simp [hZ, hZp]
  ring

private lemma dickson_hypergeom (K : Type) [Field K] (n q : ℕ) (t s U V : K)
    (ht : t ≠ 0) (hs : s ≠ 0) (h1s : 1 - s ≠ 0) (h1ts : 1 - t * s ≠ 0)
    (hU : U ≠ 0) (hV : V ≠ 0)
    (hUn : U ^ n = s * ((1 - t * s) / (1 - s)))
    (hVq : V ^ q = ((1 - t * s) / (1 - s)) / (t * s)) :
    (dicksonPair K n (U + U⁻¹) 1).1 + 2 = t * ((dicksonPair K q (V + V⁻¹) 1).1 + 2) := by
  let Uu : Kˣ := Units.mk0 U hU
  let Vu : Kˣ := Units.mk0 V hV
  have hLU := dickson_laurent K n Uu 1
  have hLV := dickson_laurent K q Vu 1
  simp only [Uu, Vu, Units.val_mk0, one_mul, one_pow, Units.val_inv_eq_inv_val] at hLU hLV
  rw [hLU, hLV, inv_pow, inv_pow]
  have hden : s * (1 - s) * (1 - t * s) ≠ 0 := mul_ne_zero (mul_ne_zero hs h1s) h1ts
  have hL : (U ^ n + (U ^ n)⁻¹ + 2) * (s * (1 - s) * (1 - t * s)) = (1 - t * s ^ 2) ^ 2 := by
    rw [hUn]
    have hU0 : s * ((1 - t * s) / (1 - s)) ≠ 0 := mul_ne_zero hs (div_ne_zero h1ts h1s)
    have h1 : (s * ((1 - t * s) / (1 - s)))⁻¹ * (s * (1 - s) * (1 - t * s)) = (1 - s) ^ 2 := by
      apply mul_left_cancel₀ hU0
      rw [← mul_assoc, mul_inv_cancel₀ hU0, one_mul]
      field_simp [h1s]
    have h2 : s * ((1 - t * s) / (1 - s)) * (s * (1 - s) * (1 - t * s)) = (s * (1 - t * s)) ^ 2 := by
      field_simp [h1s]
    rw [add_mul, add_mul, h2, h1]; ring
  have hR : t * (V ^ q + (V ^ q)⁻¹ + 2) * (s * (1 - s) * (1 - t * s)) = (1 - t * s ^ 2) ^ 2 := by
    rw [hVq]
    have hV0 : (1 - t * s) / (1 - s) / (t * s) ≠ 0 :=
      div_ne_zero (div_ne_zero h1ts h1s) (mul_ne_zero ht hs)
    have h1 : ((1 - t * s) / (1 - s) / (t * s))⁻¹ * (t * (s * (1 - s) * (1 - t * s))) =
        (t * s * (1 - s)) ^ 2 := by
      apply mul_left_cancel₀ hV0
      rw [← mul_assoc, mul_inv_cancel₀ hV0, one_mul]
      field_simp [ht, hs, h1s]
    have h2 : (1 - t * s) / (1 - s) / (t * s) * (t * (s * (1 - s) * (1 - t * s))) =
        (1 - t * s) ^ 2 := by
      field_simp [ht, hs, h1s]
    calc t * ((1 - t * s) / (1 - s) / (t * s) + ((1 - t * s) / (1 - s) / (t * s))⁻¹ + 2) *
          (s * (1 - s) * (1 - t * s))
        = (1 - t * s) / (1 - s) / (t * s) * (t * (s * (1 - s) * (1 - t * s))) +
          ((1 - t * s) / (1 - s) / (t * s))⁻¹ * (t * (s * (1 - s) * (1 - t * s))) +
          2 * t * (s * (1 - s) * (1 - t * s)) := by ring
      _ = (1 - t * s) ^ 2 + (t * s * (1 - s)) ^ 2 + 2 * t * (s * (1 - s) * (1 - t * s)) := by
          rw [h2, h1]
      _ = (1 - t * s ^ 2) ^ 2 := by ring
  exact mul_right_cancel₀ hden (hL.trans hR.symm)

/-! ### Part 6: Cyclotomic Quotient Bounds -/

private lemma int_pow_mod_sq (r k b : ℤ) (m : ℕ) :
    r ^ 2 ∣ (r * k - b) ^ m - ((-b) ^ m + (m : ℤ) * (-b) ^ (m - 1) * (r * k)) := by
  induction m with
  | zero => simp
  | succ j ih =>
    rcases ih with ⟨q, hq⟩
    have hstep : (r * k - b) ^ (j + 1) = (r * k - b) * (r * k - b) ^ j := by rw [pow_succ']
    have hpow : (r * k - b) ^ j = (-b) ^ j + (j : ℤ) * (-b) ^ (j - 1) * (r * k) + r ^ 2 * q := by
      linear_combination hq
    cases j with
    | zero =>
      refine ⟨0, ?_⟩
      simp; ring
    | succ j' =>
      refine ⟨(r * k - b) * q + ((j' + 1 : ℕ) : ℤ) * (-b) ^ j' * k ^ 2, ?_⟩
      rw [hstep, hpow]
      simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
      have hbpow : (-b) ^ (j' + 1) = (-b) * (-b) ^ j' := by rw [pow_succ']
      rw [hbpow]
      ring

private lemma cyclotomic_quotient_conjunct6 (r : ℕ) (a b : ℤ)
    (hr : Nat.Prime r) (hr5 : 5 ≤ r) (ha2 : (2 : ℤ) ∣ a) (hb4 : b % 4 = 1)
    (hgcd : Int.gcd a b = 1) (hH2 : 2 ≤ max a.natAbs b.natAbs) :
    let H₀ : ℕ := max a.natAbs b.natAbs
    let Φ : ℤ := (Finset.range r).sum (fun j => (-1 : ℤ) ^ j * a ^ (r - 1 - j) * b ^ j)
    a + b ≠ 0 ∧
    (a + b) * Φ = a ^ r + b ^ r ∧
    Odd Φ ∧
    ¬ ((r : ℤ) ^ 2 ∣ Φ) ∧
    (H₀ : ℤ) ^ (r - 1) ≤ 2 * Φ ∧
    (r : ℤ) < Φ := by
  intro H₀ Φ
  have hr_odd : Odd r := hr.odd_of_ne_two (by omega)
  have hrm1_even : Even (r - 1) := by
    rcases hr_odd with ⟨m, hm⟩
    exact ⟨m, by omega⟩
  have hneg1_rm1 : (-1 : ℤ) ^ (r - 1) = 1 := Even.neg_one_pow hrm1_even
  have ha_mod2 : a % 2 = 0 := Int.emod_eq_zero_of_dvd ha2
  have hb_mod2 : b % 2 = 1 := by omega
  have hab_ne : a + b ≠ 0 := by omega
  -- Identity (a + b) * Φ = a^r + b^r
  have htele : (a + b) * Φ = a ^ r + b ^ r := by
    have h1 : a * Φ = ∑ j ∈ Finset.range r, (-1 : ℤ) ^ j * a ^ (r - j) * b ^ j := by
      simp only [Φ, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun j hj => ?_)
      have hjr : j < r := Finset.mem_range.mp hj
      have hexp : r - j = (r - 1 - j) + 1 := by omega
      rw [hexp, pow_succ]; ring
    have h2 : b * Φ = ∑ j ∈ Finset.range r, (-1 : ℤ) ^ j * a ^ (r - 1 - j) * b ^ (j + 1) := by
      simp only [Φ, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [pow_succ]; ring
    have hr1 : r = (r - 1) + 1 := by omega
    have h1_split : ∑ j ∈ Finset.range r, (-1 : ℤ) ^ j * a ^ (r - j) * b ^ j =
        a ^ r + ∑ j ∈ Finset.range (r - 1), (-1 : ℤ) ^ (j + 1) * a ^ (r - 1 - j) * b ^ (j + 1) := by
      have hrange : Finset.range r = Finset.range ((r - 1) + 1) := by rw [← hr1]
      rw [hrange, Finset.sum_range_succ']
      simp only [Nat.sub_zero, pow_zero, one_mul, mul_one]
      rw [add_comm]
      apply congrArg (HAdd.hAdd (a ^ r))
      refine Finset.sum_congr rfl (fun j _ => ?_)
      have he : r - (j + 1) = r - 1 - j := by omega
      rw [he]
    have h2_split : ∑ j ∈ Finset.range r, (-1 : ℤ) ^ j * a ^ (r - 1 - j) * b ^ (j + 1) =
        (∑ j ∈ Finset.range (r - 1), (-1 : ℤ) ^ j * a ^ (r - 1 - j) * b ^ (j + 1)) + b ^ r := by
      rw [hr1, Finset.sum_range_succ]
      simp only [Nat.add_sub_cancel, Nat.sub_self, pow_zero, mul_one, hneg1_rm1, one_mul]
    have hcancel : (∑ j ∈ Finset.range (r - 1), (-1 : ℤ) ^ (j + 1) * a ^ (r - 1 - j) * b ^ (j + 1)) +
        (∑ j ∈ Finset.range (r - 1), (-1 : ℤ) ^ j * a ^ (r - 1 - j) * b ^ (j + 1)) = 0 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero (fun j _ => ?_)
      rw [pow_succ]; ring
    calc (a + b) * Φ = a * Φ + b * Φ := add_mul a b Φ
      _ = (a ^ r + ∑ j ∈ Finset.range (r - 1), (-1 : ℤ) ^ (j + 1) * a ^ (r - 1 - j) * b ^ (j + 1)) +
          ((∑ j ∈ Finset.range (r - 1), (-1 : ℤ) ^ j * a ^ (r - 1 - j) * b ^ (j + 1)) + b ^ r) := by
            rw [h1, h2, h1_split, h2_split]
      _ = a ^ r + b ^ r := by linear_combination hcancel
  -- Odd Φ
  have hodd : Odd Φ := by
    have hr1 : r = (r - 1) + 1 := by omega
    have hsplit : Φ = (∑ j ∈ Finset.range (r - 1), (-1 : ℤ) ^ j * a ^ (r - 1 - j) * b ^ j) +
        b ^ (r - 1) := by
      dsimp only [Φ]
      rw [hr1, Finset.sum_range_succ]
      simp only [Nat.add_sub_cancel, Nat.sub_self, pow_zero, mul_one, hneg1_rm1, one_mul]
    have heven_sum : (2 : ℤ) ∣ ∑ j ∈ Finset.range (r - 1), (-1 : ℤ) ^ j * a ^ (r - 1 - j) * b ^ j := by
      refine Finset.dvd_sum (fun j hj => ?_)
      have hjlt : j < r - 1 := Finset.mem_range.mp hj
      have hpos : 1 ≤ r - 1 - j := by omega
      have hda : (2 : ℤ) ∣ a ^ (r - 1 - j) := dvd_pow ha2 (by omega)
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hda _) _
    have hb_odd : Odd b := Int.odd_iff.mpr hb_mod2
    have hbpow_odd : Odd (b ^ (r - 1)) := Odd.pow hb_odd
    rcases heven_sum with ⟨m, hm⟩
    rcases hbpow_odd with ⟨n, hn⟩
    refine ⟨m + n, ?_⟩
    rw [hsplit, hm, hn]; ring
  -- ¬ (r^2 ∣ Φ)
  have hnot_r2 : ¬ ((r : ℤ) ^ 2 ∣ Φ) := by
    intro hr2
    have hr_dvd_Phi : (r : ℤ) ∣ Φ := dvd_trans (dvd_pow_self (r : ℤ) (by norm_num)) hr2
    have hr_dvd_sum_pow : (r : ℤ) ∣ a ^ r + b ^ r := by
      rw [← htele]; exact dvd_mul_of_dvd_right hr_dvd_Phi _
    have : Fact (Nat.Prime r) := ⟨hr⟩
    have hr_dvd_ab : (r : ℤ) ∣ a + b := by
      have h0 : ((a + b : ℤ) : ZMod r) = 0 := by
        have hpow0 : ((a ^ r + b ^ r : ℤ) : ZMod r) = 0 :=
          (ZMod.intCast_zmod_eq_zero_iff_dvd (a ^ r + b ^ r) r).mpr hr_dvd_sum_pow
        simpa [ZMod.pow_card] using hpow0
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd (a + b) r).mp h0
    have hr_not_b : ¬ ((r : ℤ) ∣ b) := by
      intro hrb
      have hra : (r : ℤ) ∣ a := by
        have h := dvd_sub hr_dvd_ab hrb
        simpa using h
      have hnat : r ∣ Int.gcd a b := Int.dvd_gcd hra hrb
      rw [hgcd] at hnat
      have hle : r ≤ 1 := Nat.le_of_dvd Nat.one_pos hnat
      omega
    rcases hr_dvd_ab with ⟨k, hk⟩
    have ha_eq : a = (r : ℤ) * k - b := by linarith
    -- Compute Φ mod r^2 using int_pow_mod_sq
    have hterm_mod : ∀ j ∈ Finset.range r,
        (r : ℤ) ^ 2 ∣ ((-1 : ℤ) ^ j * a ^ (r - 1 - j) * b ^ j) -
          (b ^ (r - 1) - ((r - 1 - j : ℕ) : ℤ) * (r : ℤ) * k * b ^ (r - 2)) := by
      intro j hj
      have hjr : j < r := Finset.mem_range.mp hj
      have hbase := int_pow_mod_sq (r : ℤ) k b (r - 1 - j)
      rw [← ha_eq] at hbase
      have hmul := dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hbase ((-1 : ℤ) ^ j)) (b ^ j)
      have hconst : (-1 : ℤ) ^ j * (-b) ^ (r - 1 - j) * b ^ j = b ^ (r - 1) := by
        rw [neg_eq_neg_one_mul b, mul_pow]
        calc (-1 : ℤ) ^ j * ((-1 : ℤ) ^ (r - 1 - j) * b ^ (r - 1 - j)) * b ^ j
            = ((-1 : ℤ) ^ j * (-1 : ℤ) ^ (r - 1 - j)) * (b ^ (r - 1 - j) * b ^ j) := by ring
          _ = (-1 : ℤ) ^ (j + (r - 1 - j)) * b ^ ((r - 1 - j) + j) := by rw [← pow_add, ← pow_add]
          _ = (-1 : ℤ) ^ (r - 1) * b ^ (r - 1) := by
                rw [show j + (r - 1 - j) = r - 1 by omega, show r - 1 - j + j = r - 1 by omega]
          _ = b ^ (r - 1) := by rw [hneg1_rm1, one_mul]
      have hlin : (-1 : ℤ) ^ j * (((r - 1 - j : ℕ) : ℤ) * (-b) ^ (r - 1 - j - 1) * ((r : ℤ) * k)) * b ^ j =
          -(((r - 1 - j : ℕ) : ℤ) * (r : ℤ) * k * b ^ (r - 2)) := by
        by_cases hjlast : j = r - 1
        · subst hjlast; simp
        · have hjlt : j < r - 1 := by omega
          rw [neg_eq_neg_one_mul b, mul_pow]
          have hneg_rm2 : (-1 : ℤ) ^ (r - 2) = -1 := by
            have hodd2 : Odd (r - 2) := by
              rcases hr_odd with ⟨m, hm⟩; exact ⟨m - 1, by omega⟩
            exact Odd.neg_one_pow hodd2
          calc (-1 : ℤ) ^ j * (((r - 1 - j : ℕ) : ℤ) * ((-1 : ℤ) ^ (r - 1 - j - 1) * b ^ (r - 1 - j - 1)) * ((r : ℤ) * k)) * b ^ j
              = (((r - 1 - j : ℕ) : ℤ) * (r : ℤ) * k) *
                (((-1 : ℤ) ^ j * (-1 : ℤ) ^ (r - 1 - j - 1)) * (b ^ (r - 1 - j - 1) * b ^ j)) := by ring
            _ = (((r - 1 - j : ℕ) : ℤ) * (r : ℤ) * k) *
                ((-1 : ℤ) ^ (j + (r - 1 - j - 1)) * b ^ ((r - 1 - j - 1) + j)) := by rw [← pow_add, ← pow_add]
            _ = (((r - 1 - j : ℕ) : ℤ) * (r : ℤ) * k) * ((-1 : ℤ) ^ (r - 2) * b ^ (r - 2)) := by
                  rw [show j + (r - 1 - j - 1) = r - 2 by omega,
                      show r - 1 - j - 1 + j = r - 2 by omega]
            _ = -(((r - 1 - j : ℕ) : ℤ) * (r : ℤ) * k * b ^ (r - 2)) := by rw [hneg_rm2]; ring
      have heq : b ^ j * ((a ^ (r - 1 - j) - ((-b) ^ (r - 1 - j) +
            ((r - 1 - j : ℕ) : ℤ) * (-b) ^ (r - 1 - j - 1) * ((r : ℤ) * k))) * (-1 : ℤ) ^ j) =
          ((-1 : ℤ) ^ j * a ^ (r - 1 - j) * b ^ j) -
            (b ^ (r - 1) - ((r - 1 - j : ℕ) : ℤ) * (r : ℤ) * k * b ^ (r - 2)) := by
        linear_combination -hconst - hlin
      rwa [heq] at hmul
    have hsum_mod : (r : ℤ) ^ 2 ∣ Φ -
        ∑ j ∈ Finset.range r, (b ^ (r - 1) - ((r - 1 - j : ℕ) : ℤ) * (r : ℤ) * k * b ^ (r - 2)) := by
      have h := Finset.dvd_sum hterm_mod
      rwa [Finset.sum_sub_distrib] at h
    have hlin_sum : (r : ℤ) ∣ ∑ j ∈ Finset.range r, ((r - 1 - j : ℕ) : ℤ) := by
      have hnat : ∑ j ∈ Finset.range r, (r - 1 - j) = ∑ j ∈ Finset.range r, j := by
        have := Finset.sum_range_reflect (fun j => j) r
        simpa using this
      have h2s : 2 * ∑ j ∈ Finset.range r, j = r * (r - 1) := by
        have := Finset.sum_range_id_mul_two r
        omega
      rcases hrm1_even with ⟨m, hm⟩
      have hsnat : ∑ j ∈ Finset.range r, (r - 1 - j) = r * m := by
        rw [hnat]; rw [hm] at h2s; nlinarith
      have hsint : ∑ j ∈ Finset.range r, ((r - 1 - j : ℕ) : ℤ) = (r : ℤ) * (m : ℤ) := by
        exact_mod_cast hsnat
      exact ⟨(m : ℤ), hsint⟩
    have hsum_eval : (r : ℤ) ^ 2 ∣
        (∑ j ∈ Finset.range r, (b ^ (r - 1) - ((r - 1 - j : ℕ) : ℤ) * (r : ℤ) * k * b ^ (r - 2))) -
          (r : ℤ) * b ^ (r - 1) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        sub_sub_cancel_left]
      have hfact : ∑ j ∈ Finset.range r, ((r - 1 - j : ℕ) : ℤ) * (r : ℤ) * k * b ^ (r - 2) =
          (∑ j ∈ Finset.range r, ((r - 1 - j : ℕ) : ℤ)) * (r : ℤ) * (k * b ^ (r - 2)) := by
        rw [Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl (fun _ _ => by ring)
      rw [hfact]
      rcases hlin_sum with ⟨t, ht⟩
      refine ⟨-(t * k * b ^ (r - 2)), ?_⟩
      rw [ht]; ring
    have hPhi_cong : (r : ℤ) ^ 2 ∣ Φ - (r : ℤ) * b ^ (r - 1) := by
      have h := dvd_add hsum_mod hsum_eval
      have heq : (Φ - ∑ j ∈ Finset.range r, (b ^ (r - 1) - ((r - 1 - j : ℕ) : ℤ) * (r : ℤ) * k * b ^ (r - 2))) +
          ((∑ j ∈ Finset.range r, (b ^ (r - 1) - ((r - 1 - j : ℕ) : ℤ) * (r : ℤ) * k * b ^ (r - 2))) -
            (r : ℤ) * b ^ (r - 1)) = Φ - (r : ℤ) * b ^ (r - 1) := by ring
      rwa [heq] at h
    have hr2_rb : (r : ℤ) ^ 2 ∣ (r : ℤ) * b ^ (r - 1) := by
      have h := dvd_sub hr2 hPhi_cong
      simpa using h
    have hr_bpow : (r : ℤ) ∣ b ^ (r - 1) := by
      rcases hr2_rb with ⟨q, hq⟩
      refine ⟨q, ?_⟩
      have hr0 : (r : ℤ) ≠ 0 := by positivity
      have hq' : (r : ℤ) * b ^ (r - 1) = (r : ℤ) * ((r : ℤ) * q) := by linear_combination hq
      exact mul_left_cancel₀ hr0 hq'
    have hr_prime_int : Prime (r : ℤ) := Nat.prime_iff_prime_int.mp hr
    exact hr_not_b (hr_prime_int.dvd_of_dvd_pow hr_bpow)
  -- Sharp lower bound H₀^(r - 1) ≤ 2 * Φ
  have hH_le : (H₀ : ℤ) ^ (r - 1) ≤ 2 * Φ := by
    have hA_eq : (a.natAbs : ℤ) = |a| := Int.natCast_natAbs a
    have hB_eq : (b.natAbs : ℤ) = |b| := Int.natCast_natAbs b
    have hH_eq : (H₀ : ℤ) = max |a| |b| := by
      dsimp only [H₀]
      rw [Nat.cast_max, hA_eq, hB_eq]
    by_cases hsame : (0 ≤ a ∧ 0 ≤ b) ∨ (a ≤ 0 ∧ b ≤ 0)
    · -- Same sign: (|a| + |b|) * Φ = |a|^r + |b|^r
      have hab_pos : 0 < |a| + |b| := by
        have h1 : 0 ≤ |a| := abs_nonneg a
        have h2 : 0 ≤ |b| := abs_nonneg b
        by_contra hle
        push Not at hle
        have ha0 : a = 0 := abs_eq_zero.mp (by linarith)
        have hb0 : b = 0 := abs_eq_zero.mp (by linarith)
        exact hab_ne (by rw [ha0, hb0, add_zero])
      have htele_abs : (|a| + |b|) * Φ = |a| ^ r + |b| ^ r := by
        rcases hsame with ⟨ha0, hb0⟩ | ⟨ha0, hb0⟩
        · rwa [abs_of_nonneg ha0, abs_of_nonneg hb0]
        · rw [abs_of_nonpos ha0, abs_of_nonpos hb0]
          have ha_pow : (-a) ^ r = -(a ^ r) := by
            rw [neg_pow, Odd.neg_one_pow hr_odd, neg_one_mul]
          have hb_pow : (-b) ^ r = -(b ^ r) := by
            rw [neg_pow, Odd.neg_one_pow hr_odd, neg_one_mul]
          rw [ha_pow, hb_pow]
          linear_combination -htele
      have hPhi_nonneg : 0 ≤ Φ := by
        have hrhs : 0 ≤ |a| ^ r + |b| ^ r := add_nonneg (pow_nonneg (abs_nonneg a) r) (pow_nonneg (abs_nonneg b) r)
        nlinarith
      have hsum_le : |a| + |b| ≤ 2 * (H₀ : ℤ) := by
        rw [hH_eq]
        linarith [le_max_left |a| |b|, le_max_right |a| |b|]
      have hpow_ge : (H₀ : ℤ) ^ r ≤ |a| ^ r + |b| ^ r := by
        rw [hH_eq]
        rcases max_cases |a| |b| with ⟨hm, _⟩ | ⟨hm, _⟩
        · rw [hm]; linarith [pow_nonneg (abs_nonneg b) r]
        · rw [hm]; linarith [pow_nonneg (abs_nonneg a) r]
      have hH_pos : (0 : ℤ) < (H₀ : ℤ) := by omega
      have hineq : (H₀ : ℤ) * (H₀ : ℤ) ^ (r - 1) ≤ (H₀ : ℤ) * (2 * Φ) := by
        have hr1 : (H₀ : ℤ) * (H₀ : ℤ) ^ (r - 1) = (H₀ : ℤ) ^ r := by
          rw [← pow_succ', show r - 1 + 1 = r by omega]
        rw [hr1]
        calc (H₀ : ℤ) ^ r ≤ |a| ^ r + |b| ^ r := hpow_ge
          _ = (|a| + |b|) * Φ := htele_abs.symm
          _ ≤ (2 * (H₀ : ℤ)) * Φ := mul_le_mul_of_nonneg_right hsum_le hPhi_nonneg
          _ = (H₀ : ℤ) * (2 * Φ) := by ring
      exact le_of_mul_le_mul_left hineq hH_pos
    · -- Opposite signs: every term of Φ is |a|^(r-1-j) * |b|^j ≥ 0
      have hterm_eq : ∀ j ∈ Finset.range r,
          (-1 : ℤ) ^ j * a ^ (r - 1 - j) * b ^ j = |a| ^ (r - 1 - j) * |b| ^ j := by
        intro j hj
        have hjr : j < r := Finset.mem_range.mp hj
        have hopp : (0 ≤ a ∧ b ≤ 0) ∨ (a ≤ 0 ∧ 0 ≤ b) := by omega
        rcases hopp with ⟨ha0, hb0⟩ | ⟨ha0, hb0⟩
        · rw [abs_of_nonneg ha0, abs_of_nonpos hb0, neg_eq_neg_one_mul b, mul_pow]; ring
        · rw [abs_of_nonpos ha0, abs_of_nonneg hb0, neg_eq_neg_one_mul a, mul_pow]
          have h1 : (-1 : ℤ) ^ (r - 1 - j) = (-1 : ℤ) ^ j := by
            have hmul : (-1 : ℤ) ^ j * (-1 : ℤ) ^ (r - 1 - j) = 1 := by
              rw [← pow_add, show j + (r - 1 - j) = r - 1 by omega, hneg1_rm1]
            have hsq : (-1 : ℤ) ^ j * (-1 : ℤ) ^ j = 1 := by
              rw [← pow_add, ← two_mul, pow_mul]; norm_num
            have hne : (-1 : ℤ) ^ j ≠ 0 := pow_ne_zero _ (by norm_num)
            exact mul_left_cancel₀ hne (hmul.trans hsq.symm)
          rw [h1]
      have hPhi_eq : Φ = ∑ j ∈ Finset.range r, |a| ^ (r - 1 - j) * |b| ^ j :=
        Finset.sum_congr rfl hterm_eq
      have hge_a : |a| ^ (r - 1) ≤ Φ := by
        rw [hPhi_eq]
        have h0 : 0 ∈ Finset.range r := Finset.mem_range.mpr (by omega)
        have hle := Finset.single_le_sum
          (f := fun j => |a| ^ (r - 1 - j) * |b| ^ j)
          (fun j _ => mul_nonneg (pow_nonneg (abs_nonneg a) _) (pow_nonneg (abs_nonneg b) _)) h0
        simpa using hle
      have hge_b : |b| ^ (r - 1) ≤ Φ := by
        rw [hPhi_eq]
        have hlast : r - 1 ∈ Finset.range r := Finset.mem_range.mpr (by omega)
        have hle := Finset.single_le_sum
          (f := fun j => |a| ^ (r - 1 - j) * |b| ^ j)
          (fun j _ => mul_nonneg (pow_nonneg (abs_nonneg a) _) (pow_nonneg (abs_nonneg b) _)) hlast
        simpa using hle
      have hPhi_ge_H : (H₀ : ℤ) ^ (r - 1) ≤ Φ := by
        rw [hH_eq]
        rcases max_cases |a| |b| with ⟨hm, _⟩ | ⟨hm, _⟩
        · rw [hm]; exact hge_a
        · rw [hm]; exact hge_b
      have hH_nonneg : (0 : ℤ) ≤ (H₀ : ℤ) ^ (r - 1) := by positivity
      linarith
  -- r < Φ since 2 * r < 2^(r - 1) ≤ H₀^(r - 1) ≤ 2 * Φ
  have hr_lt : (r : ℤ) < Φ := by
    have h2r : ∀ m : ℕ, 5 ≤ m → 2 * m < 2 ^ (m - 1) := by
      intro m hm
      induction m with
      | zero => omega
      | succ n ih =>
        by_cases h5 : n = 4
        · subst h5; norm_num
        · have hn5 : 5 ≤ n := by omega
          have hprev := ih hn5
          have hpow : 2 ^ (n + 1 - 1) = 2 * 2 ^ (n - 1) := by
            rw [show n + 1 - 1 = (n - 1) + 1 by omega, pow_succ']
          omega
    have h2r_int : (2 * (r : ℤ)) < (2 : ℤ) ^ (r - 1) := by exact_mod_cast h2r r hr5
    have hH_pow : (2 : ℤ) ^ (r - 1) ≤ (H₀ : ℤ) ^ (r - 1) :=
      pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hH2) (r - 1)
    linarith
  exact ⟨hab_ne, htele, hodd, hnot_r2, hH_le, hr_lt⟩

/-! ### Part 7: Pure-Valuation Newton-Slope (-7/4) Irreducibility Over a DVR -/

section DVRQuartic

variable {R : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]

omit [IsDiscreteValuationRing R] in
private lemma dvr_pow_dvd_iff_le {ϖ : R} (hϖ : Irreducible ϖ) {a b : ℕ} :
    ϖ ^ a ∣ ϖ ^ b ↔ a ≤ b := by
  constructor
  · intro hdvd
    by_contra hlt
    push Not at hlt
    have hle : b + 1 ≤ a := hlt
    have h1 : ϖ ^ (b + 1) ∣ ϖ ^ b := dvd_trans (pow_dvd_pow ϖ hle) hdvd
    rcases h1 with ⟨c, hc⟩
    have hne : ϖ ^ b ≠ 0 := pow_ne_zero b hϖ.ne_zero
    have h2 : ϖ ^ b * 1 = ϖ ^ b * (ϖ * c) := by
      rw [mul_one, ← mul_assoc, ← pow_succ]; exact hc
    have h3 : 1 = ϖ * c := mul_left_cancel₀ hne h2
    exact hϖ.not_isUnit (IsUnit.of_mul_eq_one c h3.symm)
  · exact pow_dvd_pow ϖ

private lemma dvr_exists_unique_val {ϖ : R} (hϖ : Irreducible ϖ) {x : R} (hx : x ≠ 0) :
    ∃! n : ℕ, Associated x (ϖ ^ n) := by
  obtain ⟨n, hn⟩ := IsDiscreteValuationRing.associated_pow_irreducible hx hϖ
  refine ⟨n, hn, fun m hm => ?_⟩
  have hnm : Associated (ϖ ^ n) (ϖ ^ m) := hn.symm.trans hm
  have h1 : n ≤ m := (dvr_pow_dvd_iff_le hϖ).mp hnm.dvd
  have h2 : m ≤ n := (dvr_pow_dvd_iff_le hϖ).mp hnm.symm.dvd
  omega

private noncomputable def dvrVal {ϖ : R} (hϖ : Irreducible ϖ) (x : R) : ℕ :=
  letI := Classical.dec (x = 0)
  if hx : x = 0 then 0 else (dvr_exists_unique_val hϖ hx).choose

private lemma dvrVal_spec {ϖ : R} (hϖ : Irreducible ϖ) {x : R} (hx : x ≠ 0) :
    Associated x (ϖ ^ dvrVal hϖ x) := by
  dsimp only [dvrVal]
  split_ifs with h
  · exact absurd h hx
  · exact (dvr_exists_unique_val hϖ h).choose_spec.1

private lemma dvrVal_eq_of_associated {ϖ : R} (hϖ : Irreducible ϖ) {x : R} (hx : x ≠ 0)
    {n : ℕ} (ha : Associated x (ϖ ^ n)) : dvrVal hϖ x = n := by
  have hspec := dvrVal_spec hϖ hx
  exact ((dvr_exists_unique_val hϖ hx).unique hspec ha)

private lemma dvrVal_mul {ϖ : R} (hϖ : Irreducible ϖ) {x y : R} (hx : x ≠ 0) (hy : y ≠ 0) :
    dvrVal hϖ (x * y) = dvrVal hϖ x + dvrVal hϖ y := by
  apply dvrVal_eq_of_associated hϖ (mul_ne_zero hx hy)
  rw [pow_add]
  exact (dvrVal_spec hϖ hx).mul_mul (dvrVal_spec hϖ hy)

private lemma dvrVal_le_of_dvd {ϖ : R} (hϖ : Irreducible ϖ) {x : R} (hx : x ≠ 0)
    {m : ℕ} (hdvd : ϖ ^ m ∣ x) : m ≤ dvrVal hϖ x := by
  exact (dvr_pow_dvd_iff_le hϖ).mp (dvd_trans hdvd (dvrVal_spec hϖ hx).dvd)

private lemma dvr_pow_dvd_of_le_val {ϖ : R} (hϖ : Irreducible ϖ) {x : R} {m : ℕ}
    (h : x = 0 ∨ m ≤ dvrVal hϖ x) : ϖ ^ m ∣ x := by
  rcases h with rfl | hle
  · exact dvd_zero _
  · by_cases hx : x = 0
    · rw [hx]; exact dvd_zero _
    · exact dvd_trans (pow_dvd_pow ϖ hle) (dvrVal_spec hϖ hx).symm.dvd

private lemma dvrVal_add_eq_left {ϖ : R} (hϖ : Irreducible ϖ) {x y : R}
    (hx : x ≠ 0) (hy : y ≠ 0) (hlt : dvrVal hϖ x < dvrVal hϖ y) :
    x + y ≠ 0 ∧ dvrVal hϖ (x + y) = dvrVal hϖ x := by
  have hdvd_x : ϖ ^ dvrVal hϖ x ∣ x := (dvrVal_spec hϖ hx).symm.dvd
  have hdvd_y : ϖ ^ (dvrVal hϖ x + 1) ∣ y :=
    dvd_trans (pow_dvd_pow ϖ hlt) (dvrVal_spec hϖ hy).symm.dvd
  have hnot_x : ¬ (ϖ ^ (dvrVal hϖ x + 1) ∣ x) := by
    intro h
    have hle := dvrVal_le_of_dvd hϖ hx h
    omega
  have hnot_sum : ¬ (ϖ ^ (dvrVal hϖ x + 1) ∣ x + y) := by
    intro h
    have hx' : ϖ ^ (dvrVal hϖ x + 1) ∣ x := by
      have := dvd_sub h hdvd_y; simpa using this
    exact hnot_x hx'
  have hne : x + y ≠ 0 := by
    intro h0; rw [h0] at hnot_sum; exact hnot_sum (dvd_zero _)
  have hdvd_sum : ϖ ^ dvrVal hϖ x ∣ x + y :=
    dvd_add hdvd_x (dvd_trans (pow_dvd_pow ϖ (by omega)) hdvd_y)
  have hge : dvrVal hϖ x ≤ dvrVal hϖ (x + y) := dvrVal_le_of_dvd hϖ hne hdvd_sum
  have hle : dvrVal hϖ (x + y) ≤ dvrVal hϖ x := by
    by_contra hgt
    push Not at hgt
    exact hnot_sum (dvr_pow_dvd_of_le_val hϖ (Or.inr hgt))
  exact ⟨hne, by omega⟩

private lemma dvr_unit_three {ϖ : R} (hϖ : Irreducible ϖ) (h2 : Associated (2 : R) ϖ) :
    IsUnit (3 : R) := by
  by_contra hnu
  have h3ne : (3 : R) ≠ 0 := by
    intro h30
    have h1 : (1 : R) = -2 := by linear_combination h30
    have hu2 : IsUnit (2 : R) := IsUnit.of_mul_eq_one (-1 : R) (by linear_combination -h1)
    exact hϖ.not_isUnit (h2.isUnit_iff.mp hu2)
  obtain ⟨n, hn⟩ := IsDiscreteValuationRing.associated_pow_irreducible h3ne hϖ
  cases n with
  | zero =>
    rw [pow_zero] at hn
    exact hnu (hn.symm.isUnit_iff.mp isUnit_one)
  | succ m =>
    have hϖ3 : ϖ ∣ (3 : R) := dvd_trans (dvd_pow_self ϖ (Nat.succ_ne_zero m)) hn.symm.dvd
    have hϖ2 : ϖ ∣ (2 : R) := h2.symm.dvd
    have hϖ1 : ϖ ∣ (1 : R) := by
      have h := dvd_sub hϖ3 hϖ2
      simpa [show (3 : R) - 2 = 1 by ring] using h
    exact hϖ.not_isUnit (isUnit_of_dvd_one hϖ1)

private lemma dvr_quartic_conjunct7 (ϖ δ : R)
    (hϖ : Irreducible ϖ) (h2 : Associated (2 : R) ϖ) (hδ : Associated δ (ϖ ^ 5)) :
    let K := FractionRing R
    let ι : R →+* K := algebraMap R K
    let f : Polynomial K :=
      Polynomial.C (3 : K) * Polynomial.X ^ 4 -
      Polynomial.C (4 : K) * Polynomial.X ^ 3 +
      Polynomial.C (6 * ι δ) * Polynomial.X ^ 2 -
      Polynomial.C (12 * ι δ) * Polynomial.X +
      Polynomial.C (4 * ι δ - ι δ ^ 2)
    f = Polynomial.C (3 : K) * (Polynomial.X - 1) ^ 4 +
        Polynomial.C (8 : K) * (Polynomial.X - 1) ^ 3 +
        Polynomial.C (6 * (1 + ι δ)) * (Polynomial.X - 1) ^ 2 -
        Polynomial.C ((1 + ι δ) ^ 2) ∧
    f.natDegree = 4 ∧
    Irreducible f := by
  intro K ι f
  have h3u : IsUnit (3 : R) := dvr_unit_three hϖ h2
  have h3neR : (3 : R) ≠ 0 := h3u.ne_zero
  have hι_inj : Function.Injective ι := IsFractionRing.injective R K
  have h3neK : (3 : K) ≠ 0 := by
    intro h0
    apply h3neR
    apply hι_inj
    simpa [map_ofNat, map_zero] using h0
  -- 1. Algebraic identity
  have hid : f = Polynomial.C (3 : K) * (Polynomial.X - 1) ^ 4 +
      Polynomial.C (8 : K) * (Polynomial.X - 1) ^ 3 +
      Polynomial.C (6 * (1 + ι δ)) * (Polynomial.X - 1) ^ 2 -
      Polynomial.C ((1 + ι δ) ^ 2) := by
    dsimp only [f]
    simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, map_one]
    ring
  -- 2. Degree 4
  have hf_coeff : ∀ k : ℕ, f.coeff k =
      if k = 4 then (3 : K)
      else if k = 3 then (-4 : K)
      else if k = 2 then 6 * ι δ
      else if k = 1 then -(12 * ι δ)
      else if k = 0 then 4 * ι δ - ι δ ^ 2
      else 0 := by
    intro k
    dsimp only [f]
    simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C]
    rcases k with _ | _ | _ | _ | _ | k <;> simp
  have hdeg : f.natDegree = 4 := by
    apply Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
    · refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr (fun k hk => ?_)
      rw [hf_coeff k]
      have h0 : k ≠ 0 := by omega
      have h1 : k ≠ 1 := by omega
      have h2' : k ≠ 2 := by omega
      have h3 : k ≠ 3 := by omega
      have h4 : k ≠ 4 := by omega
      simp [h0, h1, h2', h3, h4]
    · rw [hf_coeff 4]; simpa using h3neK
  -- 3. Irreducibility via Gauss's lemma + Newton slope -7/4
  have hirr : Irreducible f := by
    let fR : Polynomial R :=
      Polynomial.C (3 : R) * Polynomial.X ^ 4 -
      Polynomial.C (4 : R) * Polynomial.X ^ 3 +
      Polynomial.C (6 * δ) * Polynomial.X ^ 2 -
      Polynomial.C (12 * δ) * Polynomial.X +
      Polynomial.C (4 * δ - δ ^ 2)
    have hfR_map : Polynomial.map ι fR = f := by
      dsimp only [fR, f]
      simp [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow,
        Polynomial.map_C, Polynomial.map_X, map_ofNat]
    have hfR_coeff : ∀ k : ℕ, fR.coeff k =
        if k = 4 then (3 : R)
        else if k = 3 then (-4 : R)
        else if k = 2 then 6 * δ
        else if k = 1 then -(12 * δ)
        else if k = 0 then 4 * δ - δ ^ 2
        else 0 := by
      intro k
      dsimp only [fR]
      simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
        Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C]
      rcases k with _ | _ | _ | _ | _ | k <;> simp
    have hfR_deg : fR.natDegree = 4 := by
      apply Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
      · refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr (fun k hk => ?_)
        rw [hfR_coeff k]
        have h0 : k ≠ 0 := by omega
        have h1 : k ≠ 1 := by omega
        have h2' : k ≠ 2 := by omega
        have h3 : k ≠ 3 := by omega
        have h4 : k ≠ 4 := by omega
        simp [h0, h1, h2', h3, h4]
      · rw [hfR_coeff 4]; simpa using h3neR
    have hfR_prim : fR.IsPrimitive := by
      rw [Polynomial.isPrimitive_iff_isUnit_of_C_dvd]
      intro r hr
      rcases hr with ⟨q, hq⟩
      have h4 : r ∣ fR.coeff 4 := by
        have hc := congr_arg (fun p : Polynomial R => p.coeff 4) hq
        rw [Polynomial.coeff_C_mul] at hc
        exact ⟨q.coeff 4, hc⟩
      rw [hfR_coeff 4] at h4
      simpa using isUnit_of_dvd_unit h4 h3u
    -- Exact valuations of coefficients of fR
    have h4_assoc : Associated (4 : R) (ϖ ^ 2) := by
      rw [show (4 : R) = 2 * 2 by ring, sq]
      exact h2.mul_mul h2
    have h4ne : (4 : R) ≠ 0 := by
      intro h0
      rcases h4_assoc with ⟨u, hu⟩
      rw [h0, zero_mul] at hu
      exact pow_ne_zero 2 hϖ.ne_zero hu.symm
    have hδne : δ ≠ 0 := by
      intro h0
      rcases hδ with ⟨u, hu⟩
      rw [h0, zero_mul] at hu
      exact pow_ne_zero 5 hϖ.ne_zero hu.symm
    have hval4 : dvrVal hϖ (4 : R) = 2 := dvrVal_eq_of_associated hϖ h4ne h4_assoc
    have hvalδ : dvrVal hϖ δ = 5 := dvrVal_eq_of_associated hϖ hδne hδ
    have h4subδ : (4 : R) - δ ≠ 0 ∧ dvrVal hϖ ((4 : R) - δ) = 2 := by
      have hnegδ_ne : -δ ≠ 0 := neg_ne_zero.mpr hδne
      have hnegδ_assoc : Associated (-δ) (ϖ ^ 5) :=
        ((associated_unit_mul_left δ (-1 : R) isUnit_one.neg).trans hδ) |> fun h => by
          simpa [neg_one_mul] using h
      have hval_negδ : dvrVal hϖ (-δ) = 5 := dvrVal_eq_of_associated hϖ hnegδ_ne hnegδ_assoc
      have h := dvrVal_add_eq_left hϖ h4ne hnegδ_ne (by rw [hval4, hval_negδ]; norm_num)
      simpa [sub_eq_add_neg, hval4] using h
    have hc0_eq : fR.coeff 0 = 4 * δ - δ ^ 2 := by
      rw [hfR_coeff 0]
      simp only [show (0 : ℕ) ≠ 4 by decide, show (0 : ℕ) ≠ 3 by decide,
        show (0 : ℕ) ≠ 2 by decide, show (0 : ℕ) ≠ 1 by decide, ite_false, ite_true]
    have hc0_ne : fR.coeff 0 ≠ 0 := by
      rw [hc0_eq, show 4 * δ - δ ^ 2 = δ * (4 - δ) by ring]
      exact mul_ne_zero hδne h4subδ.1
    have hc0_val : dvrVal hϖ (fR.coeff 0) = 7 := by
      rw [hc0_eq, show 4 * δ - δ ^ 2 = δ * (4 - δ) by ring, dvrVal_mul hϖ hδne h4subδ.1, hvalδ, h4subδ.2]
    have hc4_val : dvrVal hϖ (fR.coeff 4) = 0 := by
      rw [hfR_coeff 4]; simp only [ite_true]
      exact dvrVal_eq_of_associated hϖ h3neR (by rw [pow_zero]; exact associated_one_iff_isUnit.mpr h3u)
    have hfR_slope : ∀ k : ℕ, fR.coeff k ≠ 0 → 28 ≤ 4 * dvrVal hϖ (fR.coeff k) + 7 * k := by
      intro k hk
      rw [hfR_coeff k] at hk ⊢
      rcases k with _ | _ | _ | _ | _ | k
      · -- k = 0
        have : dvrVal hϖ (4 * δ - δ ^ 2) = 7 := by
          rw [show 4 * δ - δ ^ 2 = δ * (4 - δ) by ring, dvrVal_mul hϖ hδne h4subδ.1, hvalδ, h4subδ.2]
        simp [this]
      · -- k = 1: -(12 * δ) = -(3 * 4 * δ), val = 7
        simp only [Nat.reduceEqDiff, ite_false, ite_true] at hk ⊢
        have h12 : Associated (-(12 * δ)) (ϖ ^ 7) := by
          have h12' : -(12 * δ) = (-3 : R) * (4 * δ) := by ring
          rw [h12', show (7 : ℕ) = 2 + 5 by norm_num, pow_add]
          have hu : IsUnit (-3 : R) := h3u.neg
          exact (associated_unit_mul_left _ _ hu).trans (h4_assoc.mul_mul hδ)
        rw [dvrVal_eq_of_associated hϖ hk h12]; norm_num
      · -- k = 2: 6 * δ = 3 * 2 * δ, val = 6
        simp only [Nat.reduceEqDiff, ite_false, ite_true] at hk ⊢
        have h6 : Associated (6 * δ) (ϖ ^ 6) := by
          have h6' : (6 : R) * δ = 3 * (2 * δ) := by ring
          rw [h6', show (6 : ℕ) = 1 + 5 by norm_num, pow_add, pow_one]
          exact (associated_unit_mul_left _ _ h3u).trans (h2.mul_mul hδ)
        rw [dvrVal_eq_of_associated hϖ hk h6]; norm_num
      · -- k = 3: -4, val = 2
        simp only [Nat.reduceEqDiff, ite_false, ite_true] at hk ⊢
        have hm4 : Associated (-4 : R) (ϖ ^ 2) :=
          ((associated_unit_mul_left (4 : R) (-1 : R) isUnit_one.neg).trans h4_assoc) |> fun h => by
            simpa [neg_one_mul] using h
        rw [dvrVal_eq_of_associated hϖ hk hm4]; norm_num
      · -- k = 4: 3, val = 0
        simp only [ite_true] at hk ⊢
        have h3a : Associated (3 : R) (ϖ ^ 0) := by
          rw [pow_zero]; exact associated_one_iff_isUnit.mpr h3u
        rw [dvrVal_eq_of_associated hϖ hk h3a]
      · -- k ≥ 5: coeff = 0
        simp at hk
    -- Prove Irreducible fR in R[X]
    have hirrR : Irreducible fR := by
      refine ⟨?_, ?_⟩
      · intro hu
        have hd0 := Polynomial.natDegree_eq_zero_of_isUnit hu
        omega
      · intro g h hgh
        have hfR0 : fR ≠ 0 := by intro h0; rw [h0] at hfR_deg; norm_num at hfR_deg
        have hg0 : g ≠ 0 := by intro h0; rw [h0, zero_mul] at hgh; exact hfR0 hgh
        have hh0 : h ≠ 0 := by intro h0; rw [h0, mul_zero] at hgh; exact hfR0 hgh
        have hdeg_add : g.natDegree + h.natDegree = 4 := by
          rw [← Polynomial.natDegree_mul hg0 hh0, ← hgh, hfR_deg]
        by_cases hgd0 : g.natDegree = 0
        · left
          rw [Polynomial.eq_C_of_natDegree_eq_zero hgd0] at hgh ⊢
          have hdvd3 : g.coeff 0 ∣ fR.coeff 4 := by
            rw [hgh, Polynomial.coeff_C_mul]; exact dvd_mul_right _ _
          rw [hfR_coeff 4] at hdvd3
          exact Polynomial.isUnit_C.mpr (isUnit_of_dvd_unit (by simpa using hdvd3) h3u)
        · by_cases hhd0 : h.natDegree = 0
          · right
            rw [Polynomial.eq_C_of_natDegree_eq_zero hhd0] at hgh ⊢
            have hdvd3 : h.coeff 0 ∣ fR.coeff 4 := by
              rw [hgh, Polynomial.coeff_mul_C]; exact dvd_mul_left _ _
            rw [hfR_coeff 4] at hdvd3
            exact Polynomial.isUnit_C.mpr (isUnit_of_dvd_unit (by simpa using hdvd3) h3u)
          · -- 1 ≤ g.natDegree ≤ 3: pure Newton-slope contradiction!
            exfalso
            have hg_lead_ne : g.coeff g.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hg0
            have hh_lead_ne : h.coeff h.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hh0
            have hlead_mul : g.coeff g.natDegree * h.coeff h.natDegree = fR.coeff 4 := by
              have h1 := Polynomial.leadingCoeff_mul (p := g) (q := h)
              rw [← hgh, Polynomial.leadingCoeff, Polynomial.leadingCoeff, Polynomial.leadingCoeff,
                hfR_deg] at h1
              exact h1.symm
            have hg_lead_val : dvrVal hϖ (g.coeff g.natDegree) = 0 := by
              have hv := dvrVal_mul hϖ hg_lead_ne hh_lead_ne
              rw [hlead_mul, hc4_val] at hv; omega
            have hh_lead_val : dvrVal hϖ (h.coeff h.natDegree) = 0 := by
              have hv := dvrVal_mul hϖ hg_lead_ne hh_lead_ne
              rw [hlead_mul, hc4_val] at hv; omega
            have hc0_mul : g.coeff 0 * h.coeff 0 = fR.coeff 0 := by
              have := congr_arg (fun p : Polynomial R => p.coeff 0) hgh
              rw [Polynomial.mul_coeff_zero] at this
              exact this.symm
            have hg0_ne : g.coeff 0 ≠ 0 := fun hz => by rw [hz, zero_mul] at hc0_mul; exact hc0_ne hc0_mul.symm
            have hh0_ne : h.coeff 0 ≠ 0 := fun hz => by rw [hz, mul_zero] at hc0_mul; exact hc0_ne hc0_mul.symm
            -- Minimal weight Mg = min_{i ∈ g.support} (4*v(g_i) + 7*i) and smallest minimizer i₀
            let wg : ℕ → ℕ := fun i => 4 * dvrVal hϖ (g.coeff i) + 7 * i
            let wh : ℕ → ℕ := fun j => 4 * dvrVal hϖ (h.coeff j) + 7 * j
            have hgsup : g.support.Nonempty := Polynomial.support_nonempty.mpr hg0
            have hhsup : h.support.Nonempty := Polynomial.support_nonempty.mpr hh0
            obtain ⟨ig, hig_mem, hig_min⟩ := Finset.exists_min_image g.support wg hgsup
            obtain ⟨ih, hih_mem, hih_min⟩ := Finset.exists_min_image h.support wh hhsup
            let Mg : ℕ := wg ig
            let Mh : ℕ := wh ih
            let Sg : Finset ℕ := g.support.filter (fun i => wg i = Mg)
            let Sh : Finset ℕ := h.support.filter (fun j => wh j = Mh)
            have hSg_ne : Sg.Nonempty := ⟨ig, Finset.mem_filter.mpr ⟨hig_mem, rfl⟩⟩
            have hSh_ne : Sh.Nonempty := ⟨ih, Finset.mem_filter.mpr ⟨hih_mem, rfl⟩⟩
            let i₀ : ℕ := Sg.min' hSg_ne
            let j₀ : ℕ := Sh.min' hSh_ne
            have hi₀_mem : i₀ ∈ Sg := Finset.min'_mem Sg hSg_ne
            have hj₀_mem : j₀ ∈ Sh := Finset.min'_mem Sh hSh_ne
            have hi₀_sup : i₀ ∈ g.support := (Finset.mem_filter.mp hi₀_mem).1
            have hj₀_sup : j₀ ∈ h.support := (Finset.mem_filter.mp hj₀_mem).1
            have hi₀_eq : wg i₀ = Mg := (Finset.mem_filter.mp hi₀_mem).2
            have hj₀_eq : wh j₀ = Mh := (Finset.mem_filter.mp hj₀_mem).2
            have hi₀_ne : g.coeff i₀ ≠ 0 := Polynomial.mem_support_iff.mp hi₀_sup
            have hj₀_ne : h.coeff j₀ ≠ 0 := Polynomial.mem_support_iff.mp hj₀_sup
            -- At k₀ = i₀ + j₀, the (i₀, j₀) term strictly minimizes valuation among all terms in coeff_mul
            let k₀ : ℕ := i₀ + j₀
            let v₀ : ℕ := dvrVal hϖ (g.coeff i₀ * h.coeff j₀)
            have hv₀_eq : v₀ = dvrVal hϖ (g.coeff i₀) + dvrVal hϖ (h.coeff j₀) :=
              dvrVal_mul hϖ hi₀_ne hj₀_ne
            have hother_dvd : ∀ p ∈ Finset.HasAntidiagonal.antidiagonal k₀, p ≠ (i₀, j₀) →
                ϖ ^ (v₀ + 1) ∣ g.coeff p.1 * h.coeff p.2 := by
              intro ⟨i, j⟩ hp hne
              have hij : i + j = i₀ + j₀ := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
              by_cases hgi : g.coeff i = 0
              · rw [hgi, zero_mul]; exact dvd_zero _
              by_cases hhj : h.coeff j = 0
              · rw [hhj, mul_zero]; exact dvd_zero _
              have hi_sup : i ∈ g.support := Polynomial.mem_support_iff.mpr hgi
              have hj_sup : j ∈ h.support := Polynomial.mem_support_iff.mpr hhj
              have hwg_ge : Mg ≤ wg i := hig_min i hi_sup
              have hwh_ge : Mh ≤ wh j := hih_min j hj_sup
              have hstrict : Mg + Mh < wg i + wh j := by
                have hcases : i < i₀ ∨ j < j₀ := by
                  by_contra h
                  push Not at h
                  have : i = i₀ ∧ j = j₀ := by omega
                  exact hne (Prod.ext this.1 this.2)
                rcases hcases with hlt | hlt
                · have hne_M : wg i ≠ Mg := by
                    intro heq
                    have hle : i₀ ≤ i := Finset.min'_le Sg i (Finset.mem_filter.mpr ⟨hi_sup, heq⟩)
                    omega
                  omega
                · have hne_M : wh j ≠ Mh := by
                    intro heq
                    have hle : j₀ ≤ j := Finset.min'_le Sh j (Finset.mem_filter.mpr ⟨hj_sup, heq⟩)
                    omega
                  omega
              have hval_gt : v₀ < dvrVal hϖ (g.coeff i * h.coeff j) := by
                rw [dvrVal_mul hϖ hgi hhj, hv₀_eq]
                dsimp only [wg, wh] at hstrict hi₀_eq hj₀_eq
                omega
              exact dvr_pow_dvd_of_le_val hϖ (Or.inr hval_gt)
            -- Evaluate fR.coeff k₀ = g_{i₀} h_{j₀} + rest
            have hk₀_mem : (i₀, j₀) ∈ Finset.HasAntidiagonal.antidiagonal k₀ :=
              Finset.HasAntidiagonal.mem_antidiagonal.mpr rfl
            let rest : R := ∑ p ∈ (Finset.HasAntidiagonal.antidiagonal k₀).erase (i₀, j₀),
              g.coeff p.1 * h.coeff p.2
            have hfR_k₀_eq : fR.coeff k₀ = g.coeff i₀ * h.coeff j₀ + rest := by
              rw [hgh, Polynomial.coeff_mul, ← Finset.add_sum_erase _ _ hk₀_mem]
            have hrest_dvd : ϖ ^ (v₀ + 1) ∣ rest := by
              refine Finset.dvd_sum (fun p hp => ?_)
              exact hother_dvd p (Finset.mem_of_mem_erase hp) (Finset.ne_of_mem_erase hp)
            have hlead_k₀_ne : g.coeff i₀ * h.coeff j₀ ≠ 0 := mul_ne_zero hi₀_ne hj₀_ne
            have hfR_k₀_val : fR.coeff k₀ ≠ 0 ∧ dvrVal hϖ (fR.coeff k₀) = v₀ := by
              by_cases hrest0 : rest = 0
              · rw [hfR_k₀_eq, hrest0, add_zero]
                exact ⟨hlead_k₀_ne, rfl⟩
              · have hlt : dvrVal hϖ (g.coeff i₀ * h.coeff j₀) < dvrVal hϖ rest := by
                  have hle := dvrVal_le_of_dvd hϖ hrest0 hrest_dvd
                  omega
                have hres := dvrVal_add_eq_left hϖ hlead_k₀_ne hrest0 hlt
                rwa [← hfR_k₀_eq] at hres
            -- Combine: 28 ≤ 4*v₀ + 7*k₀ = Mg + Mh ≤ 7*deg g + 7*deg h = 28
            have hsum_ge28 : 28 ≤ Mg + Mh := by
              have h1 := hfR_slope k₀ hfR_k₀_val.1
              rw [hfR_k₀_val.2, hv₀_eq] at h1
              dsimp only [wg, wh, k₀] at hi₀_eq hj₀_eq ⊢
              omega
            have hMg_le_lead : Mg ≤ 7 * g.natDegree := by
              have h := hig_min g.natDegree (Polynomial.mem_support_iff.mpr hg_lead_ne)
              dsimp only [Mg, wg] at h ⊢
              rw [hg_lead_val] at h; omega
            have hMh_le_lead : Mh ≤ 7 * h.natDegree := by
              have h := hih_min h.natDegree (Polynomial.mem_support_iff.mpr hh_lead_ne)
              dsimp only [Mh, wh] at h ⊢
              rw [hh_lead_val] at h; omega
            have hMg_eq_lead : Mg = 7 * g.natDegree := by omega
            have hMg_le_c0 : Mg ≤ 4 * dvrVal hϖ (g.coeff 0) := by
              have h := hig_min 0 (Polynomial.mem_support_iff.mpr hg0_ne)
              simpa [wg] using h
            have hMh_le_c0 : Mh ≤ 4 * dvrVal hϖ (h.coeff 0) := by
              have h := hih_min 0 (Polynomial.mem_support_iff.mpr hh0_ne)
              simpa [wh] using h
            have hc0_sum : dvrVal hϖ (g.coeff 0) + dvrVal hϖ (h.coeff 0) = 7 := by
              rw [← dvrVal_mul hϖ hg0_ne hh0_ne, hc0_mul, hc0_val]
            have hMg_eq_c0 : Mg = 4 * dvrVal hϖ (g.coeff 0) := by omega
            -- 4 * v(g_0) = 7 * g.natDegree with 1 ≤ g.natDegree ≤ 3: impossible!
            omega
    -- Transfer Irreducible fR → Irreducible f via Gauss's lemma (UFD)
    let _ : GCDMonoid R := UniqueFactorizationMonoid.toGCDMonoid R
    rw [← hfR_map]
    exact (Polynomial.IsPrimitive.irreducible_iff_irreducible_map_fraction_map hfR_prim).mp hirrR
  exact ⟨hid, hdeg, hirr⟩

end DVRQuartic

/-! ### Part 8: Normal `Q_8` in `SL_2(𝔽_3)` and Transitive Subgroups on `ℙ¹(𝔽_3)` -/

section SL2ZMod3

private abbrev SL2 := Matrix.SpecialLinearGroup (Fin 2) (ZMod 3)

private def matI : SL2 := ⟨!![0, 1; 2, 0], by decide⟩
private def matJ : SL2 := ⟨!![1, 1; 1, 2], by decide⟩
private def matT1 : SL2 := ⟨!![1, 1; 0, 1], by decide⟩
private def matT2 : SL2 := ⟨!![1, 0; 1, 1], by decide⟩

private def isQ8 (g : SL2) : Prop :=
  Matrix.trace g.val = 0 ∨ g = 1 ∨ g = -1

private instance : DecidablePred isQ8 := fun g => by
  dsimp only [isQ8]; infer_instance

private lemma isQ8_one : isQ8 1 := Or.inr (Or.inl rfl)

private lemma sl2_card : Fintype.card SL2 = 24 := by decide

private lemma isQ8_mul : ∀ g h : SL2, isQ8 g → isQ8 h → isQ8 (g * h) := by decide

private lemma isQ8_inv : ∀ g : SL2, isQ8 g → isQ8 g⁻¹ := by decide

private lemma sl2_unique_involution : ∀ g : SL2, g ≠ 1 → g ^ 2 = 1 → g = -1 := by decide

private lemma sl2_pow8_mem_Q8 : ∀ g : SL2, g ^ 8 = 1 → isQ8 g := by decide

private def Q8Sub : Subgroup SL2 where
  carrier := {g : SL2 | isQ8 g}
  one_mem' := isQ8_one
  mul_mem' := fun {a b} ha hb => isQ8_mul a b ha hb
  inv_mem' := fun {a} ha => isQ8_inv a ha

private instance : DecidablePred (· ∈ Q8Sub) := fun g => by
  change Decidable (isQ8 g); infer_instance

private lemma Q8Sub_normal : Q8Sub.Normal := by
  constructor
  intro g hg h
  change isQ8 (h * g * h⁻¹)
  rcases hg with htr | rfl | rfl
  · left
    have hhh : h⁻¹.val * h.val = 1 := by
      change h.val.adjugate * h.val = 1
      rw [Matrix.adjugate_mul, h.prop, one_smul]
    have h1 : Matrix.trace (h.val * g.val * h⁻¹.val) = Matrix.trace g.val := by
      rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hhh, one_mul]
    have hval : (h * g * h⁻¹).val = h.val * g.val * h⁻¹.val := rfl
    rw [hval, h1]
    exact htr
  · right; left; group
  · right; right
    apply Subtype.ext
    have hhh : h.val * h⁻¹.val = 1 := by
      change h.val * h.val.adjugate = 1
      rw [Matrix.mul_adjugate, h.prop, one_smul]
    change h.val * (-1) * h⁻¹.val = -1
    rw [Matrix.mul_neg, Matrix.mul_one, Matrix.neg_mul, hhh]

private lemma Q8Sub_card_fintype : Fintype.card Q8Sub = 8 := by
  have h : Fintype.card Q8Sub = (Finset.univ.filter isQ8).card := by
    rw [Fintype.card_subtype]
    rfl
  rw [h]
  decide

private lemma Q8Sub_natCard : Nat.card Q8Sub = 8 := by
  rw [Nat.card_eq_fintype_card, Q8Sub_card_fintype]

private lemma matI_mem : matI ∈ Q8Sub := by
  change isQ8 matI; left; decide

private lemma matJ_mem : matJ ∈ Q8Sub := by
  change isQ8 matJ; left; decide

private def q8ToSL2 : QuaternionGroup 2 → SL2
  | QuaternionGroup.a i => matI ^ i.val
  | QuaternionGroup.xa i => matJ * matI ^ i.val

private lemma q8ToSL2_mem : ∀ x : QuaternionGroup 2, isQ8 (q8ToSL2 x) := by decide

private lemma q8ToSL2_mul : ∀ x y : QuaternionGroup 2,
    q8ToSL2 (x * y) = q8ToSL2 x * q8ToSL2 y := by decide

private lemma q8ToSL2_inj : Function.Injective q8ToSL2 := by decide

private lemma Q8Sub_iso : Nonempty (Q8Sub ≃* QuaternionGroup 2) := by
  let φ : QuaternionGroup 2 →* Q8Sub :=
    { toFun := fun x => ⟨q8ToSL2 x, q8ToSL2_mem x⟩
      map_one' := by
        apply Subtype.ext
        change q8ToSL2 (QuaternionGroup.a 0) = 1
        decide
      map_mul' := fun x y => Subtype.ext (q8ToSL2_mul x y) }
  have hinj : Function.Injective φ := fun x y h =>
    q8ToSL2_inj (congr_arg Subtype.val h)
  have hcard : Fintype.card (QuaternionGroup 2) = Fintype.card Q8Sub := by
    rw [Q8Sub_card_fintype]
    decide
  have hbij : Function.Bijective φ :=
    (Fintype.bijective_iff_injective_and_card φ).mpr ⟨hinj, hcard⟩
  exact ⟨(MulEquiv.ofBijective φ hbij).symm⟩

private lemma Q8Sub_mem_of_I_J (H : Subgroup SL2) (hI : matI ∈ H) (hJ : matJ ∈ H) :
    Q8Sub ≤ H := by
  intro g hg
  have hsurj : ∀ g : SL2, isQ8 g → ∃ x : QuaternionGroup 2, q8ToSL2 x = g := by decide
  obtain ⟨x, rfl⟩ := hsurj g hg
  cases x with
  | a i => exact H.pow_mem hI i.val
  | xa i => exact H.mul_mem hJ (H.pow_mem hI i.val)

private lemma sl2_no_index_two (H : Subgroup SL2) (h12 : Nat.card H = 12) : False := by
  classical
  have hindex : H.index = 2 := by
    have hlag := Subgroup.card_mul_index H
    rw [h12, Nat.card_eq_fintype_card, sl2_card] at hlag
    omega
  have : H.Normal := Subgroup.normal_of_index_eq_two hindex
  have hsq : ∀ g : SL2, g ^ 2 ∈ H := by
    intro g
    have hqcard : Nat.card (SL2 ⧸ H) = 2 := by
      rw [← Subgroup.index_eq_card, hindex]
    have hpow : (QuotientGroup.mk g : SL2 ⧸ H) ^ Nat.card (SL2 ⧸ H) = 1 := by
      rw [Nat.card_eq_fintype_card]; exact pow_card_eq_one
    rw [hqcard] at hpow
    have hpow' : (QuotientGroup.mk (g ^ 2) : SL2 ⧸ H) = 1 := by
      simpa [QuotientGroup.mk_pow] using hpow
    exact (QuotientGroup.eq_one_iff (g ^ 2)).mp hpow'
  have hT1_3 : matT1 ^ 3 = 1 := by decide
  have hT2_3 : matT2 ^ 3 = 1 := by decide
  have hT1 : matT1 ∈ H := by
    have h := hsq (matT1 ^ 2)
    have heq : (matT1 ^ 2) ^ 2 = matT1 := by
      rw [← pow_mul, show (2 * 2 : ℕ) = 3 + 1 by norm_num, pow_add, hT1_3, one_mul, pow_one]
    rwa [heq] at h
  have hT2 : matT2 ∈ H := by
    have h := hsq (matT2 ^ 2)
    have heq : (matT2 ^ 2) ^ 2 = matT2 := by
      rw [← pow_mul, show (2 * 2 : ℕ) = 3 + 1 by norm_num, pow_add, hT2_3, one_mul, pow_one]
    rwa [heq] at h
  have hI_eq : matT1 * matT2⁻¹ * matT1 = matI := by decide
  have hJ_eq : matT1 * matT2 * matI⁻¹ = matJ := by decide
  have hI : matI ∈ H := by
    rw [← hI_eq]; exact H.mul_mem (H.mul_mem hT1 (H.inv_mem hT2)) hT1
  have hJ : matJ ∈ H := by
    rw [← hJ_eq]; exact H.mul_mem (H.mul_mem hT1 hT2) (H.inv_mem hI)
  have hQle : Q8Sub ≤ H := Q8Sub_mem_of_I_J H hI hJ
  have hdvd : Nat.card Q8Sub ∣ Nat.card H := Subgroup.card_dvd_of_le hQle
  rw [Q8Sub_natCard, h12] at hdvd
  norm_num at hdvd

private def lineVec : Fin 4 → (Fin 2 → ZMod 3)
  | 0 => ![1, 0]
  | 1 => ![0, 1]
  | 2 => ![1, 1]
  | 3 => ![1, 2]

private def lineSub (i : Fin 4) : Submodule (ZMod 3) (Fin 2 → ZMod 3) :=
  Submodule.span (ZMod 3) {lineVec i}

private lemma lineVec_ne_zero (i : Fin 4) : lineVec i ≠ 0 := by
  fin_cases i <;> decide

private lemma lineSub_finrank (i : Fin 4) : Module.finrank (ZMod 3) (lineSub i) = 1 :=
  finrank_span_singleton (lineVec_ne_zero i)

private lemma lineSub_injective : Function.Injective lineSub := by
  intro i j hij
  have hmem : lineVec i ∈ lineSub j := by
    rw [← hij]; exact Submodule.subset_span (Set.mem_singleton _)
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
  have hne : ∀ a b : Fin 4, a ≠ b → ∀ c : ZMod 3, c • lineVec b ≠ lineVec a := by decide
  by_contra hab
  exact hne i j hab c hc

private lemma exists_lineSub_of_finrank_one (L : Submodule (ZMod 3) (Fin 2 → ZMod 3))
    (hL : Module.finrank (ZMod 3) L = 1) : ∃ i : Fin 4, L = lineSub i := by
  have hbot : L ≠ ⊥ := by
    intro hb; rw [hb, finrank_bot] at hL; norm_num at hL
  obtain ⟨w, hwL, hw0⟩ : ∃ w ∈ L, w ≠ 0 := by
    by_contra h; push Not at h; exact hbot ((Submodule.eq_bot_iff L).mpr h)
  have hspan : ∃ i : Fin 4, ∃ c : ZMod 3, c ≠ 0 ∧ w = c • lineVec i := by
    have hall : ∀ v : Fin 2 → ZMod 3, v ≠ 0 → ∃ i : Fin 4, ∃ c : ZMod 3, c ≠ 0 ∧ v = c • lineVec i := by
      decide
    exact hall w hw0
  obtain ⟨i, c, hc0, rfl⟩ := hspan
  refine ⟨i, ?_⟩
  have hvi : lineVec i ∈ L := by
    have h := L.smul_mem c⁻¹ hwL
    rwa [smul_smul, inv_mul_cancel₀ hc0, one_smul] at h
  have hle : lineSub i ≤ L := Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hvi)
  exact (Submodule.eq_of_le_of_finrank_eq hle (by rw [lineSub_finrank, hL])).symm

private lemma map_lineSub_finrank (g : SL2) (L : Submodule (ZMod 3) (Fin 2 → ZMod 3))
    (hL : Module.finrank (ZMod 3) L = 1) :
    Module.finrank (ZMod 3) (L.map (Matrix.toLin' (g : Matrix (Fin 2) (Fin 2) (ZMod 3)))) = 1 := by
  have hinj : Function.Injective (Matrix.toLin' (g : Matrix (Fin 2) (Fin 2) (ZMod 3))) := by
    intro u v huv
    have hmul : g⁻¹.val.mulVec (g.val.mulVec u) = g⁻¹.val.mulVec (g.val.mulVec v) :=
      congr_arg g⁻¹.val.mulVec huv
    have hgg : g⁻¹.val * g.val = 1 := by
      change g.val.adjugate * g.val = 1
      rw [Matrix.adjugate_mul, g.prop, one_smul]
    simpa only [Matrix.mulVec_mulVec, hgg, Matrix.one_mulVec] using hmul
  exact (Submodule.equivMapOfInjective (Matrix.toLin' (g : Matrix (Fin 2) (Fin 2) (ZMod 3))) hinj L).finrank_eq.symm.trans hL

private lemma sl2_transitive_contains_Q8 (H : Subgroup SL2)
    (htrans : ∀ L₁ L₂ : Submodule (ZMod 3) (Fin 2 → ZMod 3),
      Module.finrank (ZMod 3) L₁ = 1 → Module.finrank (ZMod 3) L₂ = 1 →
      ∃ h : H, L₁.map (Matrix.toLin' (h.1 : Matrix (Fin 2) (Fin 2) (ZMod 3))) = L₂) :
    Q8Sub ≤ H := by
  classical
  -- Partition H by image of lineSub 0 among the 4 lines
  let imgLine : H → Fin 4 := fun h =>
    (exists_lineSub_of_finrank_one _ (map_lineSub_finrank h.1 (lineSub 0) (lineSub_finrank 0))).choose
  have himg_spec : ∀ h : H,
      (lineSub 0).map (Matrix.toLin' (h.1 : Matrix (Fin 2) (Fin 2) (ZMod 3))) = lineSub (imgLine h) :=
    fun h => (exists_lineSub_of_finrank_one _ (map_lineSub_finrank h.1 (lineSub 0) (lineSub_finrank 0))).choose_spec
  let fib : Fin 4 → Finset H := fun i => Finset.univ.filter (fun h : H => imgLine h = i)
  have hfib_eq : ∀ i : Fin 4, (fib i).card = (fib 0).card := by
    intro i
    obtain ⟨hi, hhi⟩ := htrans (lineSub 0) (lineSub i) (lineSub_finrank 0) (lineSub_finrank i)
    refine Finset.card_bij (fun h _ => hi⁻¹ * h) ?_ ?_ ?_
    · intro h hh
      have hhi_eq : (lineSub 0).map (Matrix.toLin' h.1.val) = lineSub i := by
        rw [himg_spec h, (Finset.mem_filter.mp hh).2]
      have hmap0 : (lineSub 0).map (Matrix.toLin' (hi⁻¹ * h).1.val) = lineSub 0 := by
        have hcomp : Matrix.toLin' (hi⁻¹ * h).1.val =
            (Matrix.toLin' hi⁻¹.1.val).comp (Matrix.toLin' h.1.val) := by
          ext v; simp [Matrix.toLin'_apply]
        have hid : (Matrix.toLin' hi⁻¹.1.val).comp (Matrix.toLin' hi.1.val) = LinearMap.id := by
          apply LinearMap.ext; intro v
          change hi⁻¹.1.val.mulVec (hi.1.val.mulVec v) = v
          have hinv : hi⁻¹.1.val * hi.1.val = 1 := by
            change hi.1.val.adjugate * hi.1.val = 1
            rw [Matrix.adjugate_mul, hi.1.prop, one_smul]
          rw [Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec]
        rw [hcomp, Submodule.map_comp, hhi_eq, ← hhi, ← Submodule.map_comp, hid, Submodule.map_id]
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      exact lineSub_injective ((himg_spec (hi⁻¹ * h)).symm.trans hmap0)
    · intro a _ b _ hab
      exact mul_left_cancel hab
    · intro h hh
      refine ⟨hi * h, ?_, by group⟩
      have hh0 : (lineSub 0).map (Matrix.toLin' h.1.val) = lineSub 0 := by
        rw [himg_spec h, (Finset.mem_filter.mp hh).2]
      have hmapi : (lineSub 0).map (Matrix.toLin' (hi * h).1.val) = lineSub i := by
        have hcomp : Matrix.toLin' (hi * h).1.val =
            (Matrix.toLin' hi.1.val).comp (Matrix.toLin' h.1.val) := by
          ext v; simp [Matrix.toLin'_apply]
        rw [hcomp, Submodule.map_comp, hh0, hhi]
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      exact lineSub_injective ((himg_spec (hi * h)).symm.trans hmapi)
  have hcard_H_4 : Fintype.card H = 4 * (fib 0).card := by
    have hsum : ∑ i : Fin 4, (fib i).card = Fintype.card H := by
      rw [← Finset.card_biUnion]
      · have huniv : Finset.univ.biUnion fib = Finset.univ := by
          ext h; simp [fib]
        rw [huniv, Finset.card_univ]
      · intro i _ j _ hij
        refine Finset.disjoint_left.mpr (fun h hi hj => hij ?_)
        rw [← (Finset.mem_filter.mp hi).2, (Finset.mem_filter.mp hj).2]
    rw [← hsum]
    simp_rw [hfib_eq]
    simp
  have hnatCard_H : Nat.card H = 4 * (fib 0).card := by
    rw [Nat.card_eq_fintype_card, hcard_H_4]
  have hdvd24 : Nat.card H ∣ 24 := by
    have h := Subgroup.card_subgroup_dvd_card H
    have hsl : Nat.card SL2 = 24 := by rw [Nat.card_eq_fintype_card, sl2_card]
    rwa [hsl] at h
  have hcases : Nat.card H = 4 ∨ Nat.card H = 8 ∨ Nat.card H = 12 ∨ Nat.card H = 24 := by
    have hpos : 0 < Nat.card H := Nat.card_pos
    have hle : Nat.card H ≤ 24 := Nat.le_of_dvd (by norm_num) hdvd24
    have h4 : 4 ∣ Nat.card H := ⟨(fib 0).card, hnatCard_H⟩
    rcases h4 with ⟨m, hm⟩
    have hm_le : m ≤ 6 := by omega
    have hm_pos : 1 ≤ m := by omega
    interval_cases m
    · left; omega
    · right; left; omega
    · right; right; left; omega
    · rw [hm] at hdvd24; norm_num at hdvd24
    · rw [hm] at hdvd24; norm_num at hdvd24
    · right; right; right; omega
  rcases hcases with h4 | h8 | h12 | h24
  · -- |H| = 4 is impossible: -1 ∈ H fixes lineSub 0, forcing (fib 0).card ≥ 2
    exfalso
    have hneg1_mem : (-1 : SL2) ∈ H := by
      have hne1 : ∃ h : H, h.1 ≠ 1 := by
        by_contra hall
        push Not at hall
        have hle1 : Fintype.card H ≤ 1 := by
          have hsub : (Finset.univ : Finset H) ⊆ {1} := fun h _ =>
            Finset.mem_singleton.mpr (Subtype.ext (hall h))
          exact le_trans (Finset.card_le_card hsub) (by simp)
        rw [Nat.card_eq_fintype_card] at h4; omega
      obtain ⟨h, hhne⟩ := hne1
      have hh4 : h.1 ^ 4 = 1 := by
        have hfc : Fintype.card H = 4 := by rwa [← Nat.card_eq_fintype_card]
        have hpow : h ^ 4 = 1 := by rw [← hfc]; exact pow_card_eq_one
        simpa using congr_arg Subtype.val hpow
      by_cases hh2 : h.1 ^ 2 = 1
      · have heq := sl2_unique_involution h.1 hhne hh2
        rw [← heq]; exact h.2
      · have hh2_sq : (h.1 ^ 2) ^ 2 = 1 := by rwa [← pow_mul]
        have heq := sl2_unique_involution (h.1 ^ 2) hh2 hh2_sq
        rw [← heq]; exact H.pow_mem h.2 2
    have h1_fib : (1 : H) ∈ fib 0 := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      apply lineSub_injective
      rw [← himg_spec 1]
      change (lineSub 0).map (Matrix.toLin' (1 : Matrix (Fin 2) (Fin 2) (ZMod 3))) = lineSub 0
      simp [Matrix.toLin'_one]
    have hm1_fib : (⟨-1, hneg1_mem⟩ : H) ∈ fib 0 := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      apply lineSub_injective
      rw [← himg_spec ⟨-1, hneg1_mem⟩]
      ext v
      simp only [Submodule.mem_map, Matrix.toLin'_apply]
      constructor
      · rintro ⟨u, hu, rfl⟩
        change (-1 : Matrix (Fin 2) (Fin 2) (ZMod 3)).mulVec u ∈ lineSub 0
        rw [Matrix.neg_mulVec, Matrix.one_mulVec]
        exact (lineSub 0).neg_mem hu
      · intro hv
        refine ⟨-v, (lineSub 0).neg_mem hv, ?_⟩
        change (-1 : Matrix (Fin 2) (Fin 2) (ZMod 3)).mulVec (-v) = v
        rw [Matrix.neg_mulVec, Matrix.one_mulVec, neg_neg]
    have hne : (1 : H) ≠ ⟨-1, hneg1_mem⟩ := by
      intro heq
      have hval : (1 : SL2) = -1 := congr_arg Subtype.val heq
      exact (by decide : (1 : SL2) ≠ -1) hval
    have h2le : 2 ≤ (fib 0).card := by
      have hsub : ({(1 : H), ⟨-1, hneg1_mem⟩} : Finset H) ⊆ fib 0 := by
        intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact h1_fib
        · rw [Finset.mem_singleton.mp hx']; exact hm1_fib
      have hc2 : ({(1 : H), ⟨-1, hneg1_mem⟩} : Finset H).card = 2 :=
        Finset.card_pair hne
      exact le_trans (le_of_eq hc2.symm) (Finset.card_le_card hsub)
    omega
  · -- |H| = 8: every h ∈ H has h^8 = 1 ⇒ h ∈ Q8Sub, so H ≤ Q8Sub with equal cardinality
    have hHleQ : H ≤ Q8Sub := by
      intro g hg
      have hg8 : g ^ 8 = 1 := by
        have hfc : Fintype.card H = 8 := by rwa [← Nat.card_eq_fintype_card]
        have hpow : (⟨g, hg⟩ : H) ^ 8 = 1 := by rw [← hfc]; exact pow_card_eq_one
        simpa using congr_arg Subtype.val hpow
      exact sl2_pow8_mem_Q8 g hg8
    have hsubF : (Finset.univ.filter (· ∈ H)) ⊆ (Finset.univ.filter (· ∈ Q8Sub)) := by
      intro g hg
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hHleQ (Finset.mem_filter.mp hg).2⟩
    have hcard_le : (Finset.univ.filter (· ∈ Q8Sub)).card ≤ (Finset.univ.filter (· ∈ H)).card := by
      rw [← Fintype.card_subtype, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card,
        ← Nat.card_eq_fintype_card, h8, Q8Sub_natCard]
    have hfeq : (Finset.univ.filter (· ∈ H)) = (Finset.univ.filter (· ∈ Q8Sub)) :=
      Finset.eq_of_subset_of_card_le hsubF hcard_le
    intro g hg
    have hmem : g ∈ Finset.univ.filter (· ∈ Q8Sub) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hg⟩
    rw [← hfeq] at hmem
    exact (Finset.mem_filter.mp hmem).2
  · -- |H| = 12: impossible (no index-2 subgroup in SL2(F_3))
    exact False.elim (sl2_no_index_two H h12)
  · -- |H| = 24: H = ⊤
    have hfeq : (Finset.univ.filter (· ∈ H)) = Finset.univ := by
      apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
      rw [Finset.card_univ, sl2_card, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card, h24]
    intro g _
    have hmem : g ∈ Finset.univ.filter (· ∈ H) := by rw [hfeq]; exact Finset.mem_univ _
    exact (Finset.mem_filter.mp hmem).2

private lemma sl2_conjunct8 :
    let SL2 := Matrix.SpecialLinearGroup (Fin 2) (ZMod 3)
    ∃ Q : Subgroup SL2,
      Q.Normal ∧
      Nat.card Q = 8 ∧
      Nonempty (Q ≃* QuaternionGroup 2) ∧
      (∀ g : SL2, g ∈ Q ↔ Matrix.trace g.val = 0 ∨ g = 1 ∨ g = -1) ∧
      (∀ g : SL2, g ≠ 1 → g ^ 2 = 1 → g = -1) ∧
      (∀ H : Subgroup SL2,
        (∀ L₁ L₂ : Submodule (ZMod 3) (Fin 2 → ZMod 3),
          Module.finrank (ZMod 3) L₁ = 1 → Module.finrank (ZMod 3) L₂ = 1 →
          ∃ h : H, L₁.map (Matrix.toLin' (h.1 : Matrix (Fin 2) (Fin 2) (ZMod 3))) = L₂) →
        Q ≤ H) :=
  ⟨Q8Sub, Q8Sub_normal, Q8Sub_natCard, Q8Sub_iso, fun _ => Iff.rfl,
    sl2_unique_involution, sl2_transitive_contains_Q8⟩

end SL2ZMod3

end Beal16RigidAux

theorem Conjectures.Erdos.Beal16RigidUnipotentPairDicksonCoverAnd2adicQ8 :
    letI := Classical.propDecidable;
    let dickson : ∀ (R : Type) [CommRing R], ℕ → R → R → R := fun R _ n X u =>
      let pair : R × R :=
        Nat.rec ((2 : R), X) (fun _ acc => (acc.2, X * acc.2 - u * acc.1)) n
      pair.1;
    (∀ (k : Type) [Field k] (U V : Matrix (Fin 2) (Fin 2) k) (c : k),
      U ≠ 1 → (U - 1) ^ 2 = 0 → V ≠ 1 → (V - 1) ^ 2 = 0 →
      Matrix.trace (U * V) = c → c ≠ 2 →
      (Matrix.det U = 1 ∧ Matrix.det V = 1) ∧
      (∀ v : Fin 2 → k, U.mulVec v = v → V.mulVec v = v → v = 0) ∧
      (∃ P : Matrix.GeneralLinearGroup (Fin 2) k,
        P⁻¹.val * U * P.val = Matrix.of ![![1, 1], ![0, 1]] ∧
        P⁻¹.val * V * P.val = Matrix.of ![![1, 0], ![c - 2, 1]]) ∧
      (∀ M : Matrix (Fin 2) (Fin 2) k,
        M * U = U * M → M * V = V * M → ∃ s : k, M = s • (1 : Matrix (Fin 2) (Fin 2) k)) ∧
      (∀ W : Submodule k (Fin 2 → k),
        (∀ x ∈ W, U.mulVec x ∈ W) → (∀ x ∈ W, V.mulVec x ∈ W) → W = ⊥ ∨ W = ⊤)) ∧
    (∀ (k : Type) [Field k] (G : Type) [Group G] (n₁ n₂ : G)
      (N : Subgroup G), N = Subgroup.closure ({n₁, n₂} : Set G) → N.Normal →
      ∀ (ρ₁ ρ₂ : G →* Matrix.GeneralLinearGroup (Fin 2) k) (c : k),
        (∀ g : G, Matrix.det (ρ₁ g).val = Matrix.det (ρ₂ g).val) →
        (ρ₁ n₁).val ≠ 1 → ((ρ₁ n₁).val - 1) ^ 2 = 0 →
        (ρ₁ n₂).val ≠ 1 → ((ρ₁ n₂).val - 1) ^ 2 = 0 →
        (ρ₂ n₁).val ≠ 1 → ((ρ₂ n₁).val - 1) ^ 2 = 0 →
        (ρ₂ n₂).val ≠ 1 → ((ρ₂ n₂).val - 1) ^ 2 = 0 →
        Matrix.trace ((ρ₁ n₁).val * (ρ₁ n₂).val) = c →
        Matrix.trace ((ρ₂ n₁).val * (ρ₂ n₂).val) = c →
        c ≠ 2 →
        ∃! η : G →* kˣ,
          (∀ g : G, η g ^ 2 = 1) ∧
          (∀ n ∈ N, η n = 1) ∧
          ∃ Q : Matrix.GeneralLinearGroup (Fin 2) k,
            ∀ g : G, (ρ₂ g).val = (η g : k) • (Q.val * (ρ₁ g).val * Q⁻¹.val)) ∧
    (∀ (R : Type) [CommRing R] (n : ℕ) (Z : Rˣ) (u : R),
      dickson R n ((Z : R) + u * ((Z⁻¹ : Rˣ) : R)) u =
        (Z : R) ^ n + u ^ n * ((Z⁻¹ : Rˣ) : R) ^ n) ∧
    (∀ (K : Type) [Field K] (g : ℕ) (Z Y u s : K),
      Z ≠ 0 → Y ^ 2 = Z * (Z ^ (2 * (2 * g + 1)) + s * Z ^ (2 * g + 1) - u ^ (2 * g + 1)) →
      (Y / Z ^ (g + 1)) ^ 2 = dickson K (2 * g + 1) (Z - u * Z⁻¹) (-u) + s) ∧
    (∀ (K : Type) [Field K] (n q : ℕ) (t s U V : K),
      t ≠ 0 → s ≠ 0 → 1 - s ≠ 0 → 1 - t * s ≠ 0 → U ≠ 0 → V ≠ 0 →
      let Rval : K := (1 - t * s) / (1 - s)
      U ^ n = s * Rval → V ^ q = Rval / (t * s) →
      dickson K n (U + U⁻¹) 1 + 2 = t * (dickson K q (V + V⁻¹) 1 + 2)) ∧
    (∀ (r : ℕ) (a b : ℤ),
      Nat.Prime r → 5 ≤ r → (2 : ℤ) ∣ a → b % 4 = 1 → Int.gcd a b = 1 →
      2 ≤ max a.natAbs b.natAbs →
      let H₀ : ℕ := max a.natAbs b.natAbs
      let Φ : ℤ := (Finset.range r).sum (fun j => (-1 : ℤ) ^ j * a ^ (r - 1 - j) * b ^ j)
      a + b ≠ 0 ∧
      (a + b) * Φ = a ^ r + b ^ r ∧
      Odd Φ ∧
      ¬ ((r : ℤ) ^ 2 ∣ Φ) ∧
      (H₀ : ℤ) ^ (r - 1) ≤ 2 * Φ ∧
      (r : ℤ) < Φ) ∧
    (∀ (R : Type) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
      (ϖ δ : R), Irreducible ϖ → Associated (2 : R) ϖ → Associated δ (ϖ ^ 5) →
      let K := FractionRing R
      let ι : R →+* K := algebraMap R K
      let f : Polynomial K :=
        Polynomial.C (3 : K) * Polynomial.X ^ 4 -
        Polynomial.C (4 : K) * Polynomial.X ^ 3 +
        Polynomial.C (6 * ι δ) * Polynomial.X ^ 2 -
        Polynomial.C (12 * ι δ) * Polynomial.X +
        Polynomial.C (4 * ι δ - ι δ ^ 2)
      f = Polynomial.C (3 : K) * (Polynomial.X - 1) ^ 4 +
          Polynomial.C (8 : K) * (Polynomial.X - 1) ^ 3 +
          Polynomial.C (6 * (1 + ι δ)) * (Polynomial.X - 1) ^ 2 -
          Polynomial.C ((1 + ι δ) ^ 2) ∧
      f.natDegree = 4 ∧
      Irreducible f) ∧
    (let SL2 := Matrix.SpecialLinearGroup (Fin 2) (ZMod 3)
     ∃ Q : Subgroup SL2,
       Q.Normal ∧
       Nat.card Q = 8 ∧
       Nonempty (Q ≃* QuaternionGroup 2) ∧
       (∀ g : SL2, g ∈ Q ↔ Matrix.trace g.val = 0 ∨ g = 1 ∨ g = -1) ∧
       (∀ g : SL2, g ≠ 1 → g ^ 2 = 1 → g = -1) ∧
       (∀ H : Subgroup SL2,
         (∀ L₁ L₂ : Submodule (ZMod 3) (Fin 2 → ZMod 3),
           Module.finrank (ZMod 3) L₁ = 1 → Module.finrank (ZMod 3) L₂ = 1 →
           ∃ h : H, L₁.map (Matrix.toLin' (h.1 : Matrix (Fin 2) (Fin 2) (ZMod 3))) = L₂) →
         Q ≤ H)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k _ U V c hU1 hU2 hV1 hV2 htr hc
    have hdec : (fun a b : Fin 2 => Classical.propDecidable (a = b)) = instDecidableEqFin 2 :=
      Subsingleton.elim _ _
    rw [hdec] at hU1 hU2 hV1 hV2 ⊢
    exact Beal16RigidAux.unipotent_pair_conjunct1 U V c hU1 hU2 hV1 hV2 htr hc
  · intro k _ G _ n₁ n₂ N hN hNnorm ρ₁ ρ₂ c hdet h11 h11u h12 h12u h21 h21u h22 h22u htr1 htr2 hc
    have hdec : (fun a b : Fin 2 => Classical.propDecidable (a = b)) = instDecidableEqFin 2 :=
      Subsingleton.elim _ _
    revert ρ₁ ρ₂ hdet h11 h11u h12 h12u h21 h21u h22 h22u htr1 htr2
    rw [hdec]
    intro ρ₁ ρ₂ hdet h11 h11u h12 h12u h21 h21u h22 h22u htr1 htr2
    exact Beal16RigidAux.rep_rigidity_conjunct2 k G n₁ n₂ N hN hNnorm ρ₁ ρ₂ c hdet
      h11 h11u h12 h12u h21 h21u h22 h22u htr1 htr2 hc
  · intro R _ n Z u
    exact Beal16RigidAux.dickson_laurent R n Z u
  · intro K _ g Z Y u s hZ hY
    exact Beal16RigidAux.dickson_double_cover K g Z Y u s hZ hY
  · intro K _ n q t s U V ht hs h1s h1ts hU hV Rval hUn hVq
    exact Beal16RigidAux.dickson_hypergeom K n q t s U V ht hs h1s h1ts hU hV hUn hVq
  · intro r a b hr hr5 ha2 hb4 hgcd hH2
    exact Beal16RigidAux.cyclotomic_quotient_conjunct6 r a b hr hr5 ha2 hb4 hgcd hH2
  · intro R _ _ _ ϖ δ hϖ h2 hδ
    exact Beal16RigidAux.dvr_quartic_conjunct7 ϖ δ hϖ h2 hδ
  · have hdec : (fun a b : Fin 2 => Classical.propDecidable (a = b)) = instDecidableEqFin 2 :=
      Subsingleton.elim _ _
    dsimp only
    rw [hdec]
    exact Beal16RigidAux.sl2_conjunct8
