import Mathlib.NumberTheory.Modular
import Conjectures.Goldbach.RedTeamAHeckeProgressionMoments.TraceFold

-- Adapted from AxiomMath/RamanujanPetersson 370925d38490a88e5e8c302ea3a9086279eb8f2b.
-- Upstream material released under Apache-2.0, https://www.apache.org/licenses/LICENSE-2.0.
-- Modified for the pinned Mathlib, with selected proofs revised and source modules combined.

-- RamanujanPetersson.Modular.ES.PZ.Element
section
noncomputable section
namespace RamanujanPetersson
theorem pzFun_support_finite (n : ℕ) (hn : 1 ≤ n) :
    (Function.support fun M : Mat2 => if M.det = (n : ℤ) then pzFun M else 0).Finite := by
  have hfin : (Set.pi Set.univ fun _ : Fin 2 => Set.pi Set.univ fun _ : Fin 2 =>
      Set.Icc (-(n : ℤ)) n).Finite :=
    Set.Finite.pi fun _ => Set.Finite.pi fun _ => Set.finite_Icc _ _
  refine hfin.subset ?_
  intro (M : Mat2) hM
  have hM' : (if M.det = (n : ℤ) then pzFun M else 0) ≠ 0 := hM
  rw [Ne, ite_eq_right_iff, not_forall] at hM'
  obtain ⟨hd, hne⟩ := hM'
  intro i _ j _
  have := pzFun_bound hn hd hne i j
  rw [abs_le] at this
  exact this
def pzElem (n : ℕ) (hn : 1 ≤ n) : HeckeAlg :=
  MonoidAlgebra.ofCoeff
    (Finsupp.ofSupportFinite (fun M : Mat2 => if M.det = (n : ℤ) then pzFun M else 0)
      (pzFun_support_finite n hn))
theorem coeff_pzElem (n : ℕ) (hn : 1 ≤ n) (M : Mat2) :
    (pzElem n hn).coeff M = if M.det = (n : ℤ) then pzFun M else 0 := by
  simp [pzElem, Finsupp.ofSupportFinite_coe]
theorem pzElem_supported (n : ℕ) (hn : 1 ≤ n) : SupportedDet n (pzElem n hn) := by
  intro M hM
  rw [Finsupp.mem_support_iff, coeff_pzElem] at hM
  by_contra h
  exact hM (ite_eq_right h)
theorem hcFun_pzElem (n : ℕ) (hn : 1 ≤ n) (M : Mat2) :
    hcFun (pzElem n hn) M = if M.det = (n : ℤ) then pzHat pzFun M else 0 := by
  have hdet : (-M).det = M.det := by simp [Matrix.det_neg]
  simp only [hcFun, pzHat, coeff_pzElem, hdet]
  split_ifs <;> simp
end RamanujanPetersson
end
end

-- RamanujanPetersson.Modular.ES.PZ.PropB
section
section
namespace RamanujanPetersson
theorem propB_of_pointwise (ξ : HeckeAlg)
    (h1 : ∀ N, hcFun ξ (matUinv * N) + hcFun ξ (matUinv * N * matSinv)
      = hcFun ξ N + hcFun ξ (N * matSinv))
    (h2 : ∀ N, hcFun ξ (matSinv * N) + hcFun ξ (matSinv * N * matUinv)
        + hcFun ξ (matSinv * N * (matUinv * matUinv))
      = hcFun ξ N + hcFun ξ (N * matUinv) + hcFun ξ (N * (matUinv * matUinv))) :
    PropB ξ := by
  have hS := det_matS
  have hU := det_matU
  have hUU : (matU * matU).det = 1 := by rw [Matrix.det_mul, hU]; simp
  have aUU : (matU * matU).adjugate = matUinv * matUinv := by
    rw [Matrix.adjugate_mul_distrib]
  have hsm : ∀ (c : ℚ) (x : HeckeAlg) (M : Mat2), hcFun (c • x) M = c * hcFun x M := by
    intro c x M
    simp only [hcFun, MonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul]; ring
  have hone : ∀ (x : HeckeAlg) (M : Mat2), hcFun (1 * x) M = hcFun x M := by
    intro x M; rw [one_mul]
  constructor
  · refine ⟨(1/3 : ℚ) • (ξ * (1 + hk matS)), ?_⟩
    rw [pmEq_iff]
    intro N
    have hg : ∀ M, hcFun (ξ * (1 + hk matS)) M = hcFun ξ M + hcFun ξ (M * matSinv) := by
      intro M
      rw [mul_add, mul_one, hcFun_add, hcFun_mul_hk _ hS]
    have hi := h1
    have e1 := hi N
    have e2 := hi (matUinv * N)
    simp only [← hg] at e1 e2
    rw [← Matrix.mul_assoc] at e2
    have ex : (1 + hk matU + hk (matU * matU)) * ((1/3 : ℚ) • (ξ * (1 + hk matS)))
        = (1/3 : ℚ) • (ξ * (1 + hk matS)) + hk matU * ((1/3 : ℚ) • (ξ * (1 + hk matS)))
          + hk (matU * matU) * ((1/3 : ℚ) • (ξ * (1 + hk matS))) := by
      rw [add_mul, add_mul, one_mul]
    rw [ex, hcFun_add, hcFun_add, hcFun_hk_mul _ hU, hcFun_hk_mul _ hUU, aUU, hsm, hsm, hsm]
    linarith
  · refine ⟨(1/2 : ℚ) • (ξ * (1 + hk matU + hk (matU * matU))), ?_⟩
    rw [pmEq_iff]
    intro N
    have hg : ∀ M, hcFun (ξ * (1 + hk matU + hk (matU * matU))) M
        = hcFun ξ M + hcFun ξ (M * matUinv) + hcFun ξ (M * (matUinv * matUinv)) := by
      intro M
      rw [mul_add, mul_add, mul_one, hcFun_add, hcFun_add, hcFun_mul_hk _ hU,
        hcFun_mul_hk _ hUU, aUU]
    have e1 := h2 N
    simp only [← hg] at e1
    have ex : (1 + hk matS) * ((1/2 : ℚ) • (ξ * (1 + hk matU + hk (matU * matU))))
        = (1/2 : ℚ) • (ξ * (1 + hk matU + hk (matU * matU)))
          + hk matS * ((1/2 : ℚ) • (ξ * (1 + hk matU + hk (matU * matU)))) := by
      rw [add_mul, one_mul]
    rw [ex, hcFun_add, hcFun_hk_mul _ hS, hsm, hsm]
    linarith
theorem pzElem_propB (n : ℕ) (hn : 1 ≤ n) : PropB (pzElem n hn) := by
  have dU : matUinv.det = 1 := by rw [Matrix.det_adjugate]; simp [det_matU]
  have dS : matSinv.det = 1 := by rw [Matrix.det_adjugate]; simp [det_matS]
  refine propB_of_pointwise _ (fun N => ?_) (fun N => ?_)
  · simp only [hcFun_pzElem, Matrix.det_mul, dU, dS, one_mul, mul_one]
    split_ifs
    · exact pzFun_B1 N
    · simp
  · simp only [hcFun_pzElem, Matrix.det_mul, dU, dS, one_mul, mul_one]
    split_ifs
    · exact pzFun_B2 N
    · simp
end RamanujanPetersson
end
end

-- RamanujanPetersson.Modular.ES.PZ.PropA
section
section
namespace RamanujanPetersson
def matTpow (k : ℤ) : Mat2 := !![1, k; 0, 1]
noncomputable def orbitSum (f : Mat2 → ℚ) (M : Mat2) : ℚ := ∑ᶠ k : ℤ, f (matTpow k * M)
theorem matTpow_mul_apply (k : ℤ) (M : Mat2) :
    matTpow k * M = !![M 0 0 + k * M 1 0, M 0 1 + k * M 1 1; M 1 0, M 1 1] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [matTpow, Matrix.mul_apply, Fin.sum_univ_two]
theorem matTpow_mul_matTpow (j k : ℤ) : matTpow j * matTpow k = matTpow (j + k) := by
  ext i j'; fin_cases i <;> fin_cases j' <;> simp [matTpow, Matrix.mul_apply, Fin.sum_univ_two]
  ring
theorem matTpow_zero : matTpow 0 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [matTpow]
theorem matTpow_one : matTpow 1 = matT := rfl
theorem matTpow_mul_row (k : ℤ) (M : Mat2) (j : Fin 2) : (matTpow k * M) 1 j = M 1 j := by
  fin_cases j <;> simp [matTpow_mul_apply]
theorem det_matTpow (k : ℤ) : (matTpow k).det = 1 := by
  simp [matTpow, Matrix.det_fin_two]
theorem det_matSinv : matSinv.det = 1 := by
  simp [matSinv, matS, Matrix.adjugate_fin_two, Matrix.det_fin_two]
theorem det_matUinv : matUinv.det = 1 := by
  simp [matUinv, matU, Matrix.adjugate_fin_two, Matrix.det_fin_two]
theorem matSinv_eq : matSinv = !![0, 1; -1, 0] := by
  simp [matSinv, matS, Matrix.adjugate_fin_two]
theorem matUinv_eq : matUinv = !![0, 1; -1, 1] := by
  simp [matUinv, matU, Matrix.adjugate_fin_two]
theorem orbitSum_shift (f : Mat2 → ℚ) (j : ℤ) (M : Mat2) :
    orbitSum f (matTpow j * M) = orbitSum f M := by
  unfold orbitSum
  have : ∀ k, matTpow k * (matTpow j * M) = matTpow (k + j) * M := fun k => by
    rw [← mul_assoc, matTpow_mul_matTpow]
  simp only [this]
  exact finsum_comp_equiv (Equiv.addRight j) (f := fun k => f (matTpow k * M))
theorem finsum_sub_shift (g : ℤ → ℚ) (hg : (Function.support g).Finite) :
    ∑ᶠ k, (g k - g (k + 1)) = 0 := by
  have h2 : (Function.support fun k => g (k + 1)).Finite := by
    have : (Function.support fun k => g (k + 1)) = (fun k => k + 1) ⁻¹' Function.support g := rfl
    rw [this]; exact hg.preimage (by intro a _ b _ h; simpa using h)
  rw [finsum_sub_distrib hg h2]
  have := finsum_comp_equiv (Equiv.addRight (1 : ℤ)) (f := g)
  simp only [Equiv.coe_addRight] at this
  rw [this, sub_self]
def FiniteSupportProperty (g : Mat2 → ℚ) : Prop := (Function.support g).Finite
theorem fs_hcFun (x : HeckeAlg) : FiniteSupportProperty (hcFun x) := by
  unfold FiniteSupportProperty
  refine (x.coeff.support.finite_toSet.union
    (x.coeff.support.finite_toSet.preimage (f := fun M : Mat2 => -M) neg_injective.injOn)).subset ?_
  intro M hM
  simp only [Function.mem_support, hcFun] at hM
  by_contra h
  simp only [Set.mem_union, Set.mem_preimage, Finset.mem_coe, Finsupp.mem_support_iff, not_or,
    not_not] at h
  exact hM (by rw [h.1, h.2]; simp)
theorem fs_add {f g : Mat2 → ℚ} (hf : FiniteSupportProperty f) (hg : FiniteSupportProperty g) : FiniteSupportProperty (fun N => f N + g N) :=
  (hf.union hg).subset fun N hN => by
    by_contra h
    simp only [Set.mem_union, Function.mem_support, not_or, not_not] at h
    exact hN (by simp [h.1, h.2])
theorem fs_sub {f g : Mat2 → ℚ} (hf : FiniteSupportProperty f) (hg : FiniteSupportProperty g) : FiniteSupportProperty (fun N => f N - g N) :=
  (hf.union hg).subset fun N hN => by
    by_contra h
    simp only [Set.mem_union, Function.mem_support, not_or, not_not] at h
    exact hN (by simp [h.1, h.2])
theorem mul_left_injective_of_det {P : Mat2} (hP : P.det = 1) : Function.Injective (P * ·) := by
  intro N N' h
  have := congrArg (Matrix.adjugate P * ·) h
  simpa [← mul_assoc, Matrix.adjugate_mul, hP] using this
theorem mul_right_injective_of_det {P : Mat2} (hP : P.det = 1) : Function.Injective (· * P) := by
  intro N N' h
  have := congrArg (· * Matrix.adjugate P) h
  simpa [mul_assoc, Matrix.mul_adjugate, hP] using this
theorem fs_mul_left {g : Mat2 → ℚ} (hg : FiniteSupportProperty g) {P : Mat2} (hP : P.det = 1) :
    FiniteSupportProperty (fun N => g (P * N)) :=
  hg.preimage (mul_left_injective_of_det hP).injOn
theorem fs_mul_right {g : Mat2 → ℚ} (hg : FiniteSupportProperty g) {P : Mat2} (hP : P.det = 1) :
    FiniteSupportProperty (fun N => g (N * P)) :=
  hg.preimage (mul_right_injective_of_det hP).injOn
theorem fs_orbit {g : Mat2 → ℚ} (hg : FiniteSupportProperty g) {M : Mat2} (hM : M 1 0 ≠ 0 ∨ M 1 1 ≠ 0) :
    (Function.support fun k : ℤ => g (matTpow k * M)).Finite := by
  refine hg.preimage (f := fun k : ℤ => matTpow k * M) ?_
  intro k _ k' _ h
  have h0 := congrFun (congrFun h 0) 0
  have h1 := congrFun (congrFun h 0) 1
  simp only [matTpow_mul_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one] at h0 h1
  rcases hM with hM | hM
  · exact mul_right_cancel₀ hM (by linarith)
  · exact mul_right_cancel₀ hM (by linarith)
theorem orbitSum_add {f g : Mat2 → ℚ} (hf : FiniteSupportProperty f) (hg : FiniteSupportProperty g) {M : Mat2}
    (hM : M 1 0 ≠ 0 ∨ M 1 1 ≠ 0) :
    orbitSum (fun N => f N + g N) M = orbitSum f M + orbitSum g M :=
  finsum_add_distrib (fs_orbit hf hM) (fs_orbit hg hM)
theorem orbitSum_sub {f g : Mat2 → ℚ} (hf : FiniteSupportProperty f) (hg : FiniteSupportProperty g) {M : Mat2}
    (hM : M 1 0 ≠ 0 ∨ M 1 1 ≠ 0) :
    orbitSum (fun N => f N - g N) M = orbitSum f M - orbitSum g M :=
  finsum_sub_distrib (fs_orbit hf hM) (fs_orbit hg hM)
theorem mat2_eq_iff (N : Mat2) (a b c d : ℤ) :
    !![a, b; c, d] = N ↔ N 0 0 = a ∧ N 0 1 = b ∧ N 1 0 = c ∧ N 1 1 = d := by
  constructor
  · rintro rfl; simp
  · rintro ⟨h1, h2, h3, h4⟩
    ext i j; fin_cases i <;> fin_cases j <;> simp [h1, h2, h3, h4]
theorem coeff_heckeInfty (n : ℕ) (hn : 1 ≤ n) (N : Mat2) :
    (heckeInfty n).coeff N =
      if (N 1 0 = 0 ∧ 0 < N 0 0 ∧ 0 < N 1 1 ∧ N 0 0 * N 1 1 = n ∧ 0 ≤ N 0 1 ∧ N 0 1 < N 1 1)
      then 1 else 0 := by
  have key : (heckeInfty n).coeff N = ∑ a ∈ n.divisors, ∑ b ∈ Finset.range (n / a),
      (if !![(a : ℤ), b; 0, ((n / a : ℕ) : ℤ)] = N then (1 : ℚ) else 0) := by
    simp only [heckeInfty, MonoidAlgebra.coeff_sum, Finsupp.coe_finsetSum, Finset.sum_apply, hk,
      MonoidAlgebra.of_apply, MonoidAlgebra.coeff_single, Finsupp.single_apply]
  rw [key]
  by_cases hc : (N 1 0 = 0 ∧ 0 < N 0 0 ∧ 0 < N 1 1 ∧ N 0 0 * N 1 1 = n ∧ 0 ≤ N 0 1 ∧
      N 0 1 < N 1 1)
  · rw [ite_eq_left hc]
    obtain ⟨h10, h00, h11, hdet, hb0, hb1⟩ := hc
    set a0 : ℕ := (N 0 0).toNat with ha0
    have ha0' : (a0 : ℤ) = N 0 0 := by rw [ha0]; omega
    have hd : a0 ∣ n := by
      refine Int.natCast_dvd_natCast.1 ⟨N 1 1, ?_⟩
      rw [ha0', ← hdet]
    have hnd : (n / a0 : ℕ) = N 1 1 := by
      have : (a0 : ℤ) * ((n / a0 : ℕ) : ℤ) = n := by
        rw [← Nat.cast_mul, Nat.mul_div_cancel' hd]
      have h2 : (a0 : ℤ) * ((n / a0 : ℕ) : ℤ) = (a0 : ℤ) * N 1 1 := by
        rw [this, ha0', hdet]
      have := mul_left_cancel₀ (by omega : (a0 : ℤ) ≠ 0) h2
      exact_mod_cast this
    set b0 : ℕ := (N 0 1).toNat with hb0'
    have hb0'' : (b0 : ℤ) = N 0 1 := by rw [hb0']; omega
    rw [Finset.sum_eq_single a0]
    · rw [Finset.sum_eq_single b0]
      · rw [ite_eq_left]
        rw [mat2_eq_iff]
        refine ⟨ha0'.symm ▸ rfl, ?_, ?_, ?_⟩ <;> simp [hb0'', h10, hnd]
      · intro b _ hb
        rw [ite_eq_right]
        rw [mat2_eq_iff]
        rintro ⟨_, h, _⟩
        apply hb
        have : (b : ℤ) = (b0 : ℤ) := by rw [hb0'']; simpa using h.symm
        exact_mod_cast this
      · intro h
        exfalso; apply h
        rw [Finset.mem_range]
        have : (b0 : ℤ) < ((n / a0 : ℕ) : ℤ) := by rw [hb0'', hnd]; exact hb1
        exact_mod_cast this
    · intro a _ ha
      apply Finset.sum_eq_zero
      intro b _
      rw [ite_eq_right]
      rw [mat2_eq_iff]
      rintro ⟨h, _⟩
      apply ha
      have : (a : ℤ) = (a0 : ℤ) := by rw [ha0']; simpa using h.symm
      exact_mod_cast this
    · intro h
      exfalso; apply h
      rw [Nat.mem_divisors]
      exact ⟨hd, by omega⟩
  · rw [ite_eq_right hc]
    apply Finset.sum_eq_zero
    intro a ha
    apply Finset.sum_eq_zero
    intro b hb
    rw [ite_eq_right]
    rw [mat2_eq_iff]
    rintro ⟨h1, h2, h3, h4⟩
    apply hc
    have ha' := (Nat.mem_divisors.1 ha)
    have hb' := Finset.mem_range.1 hb
    have hapos : 0 < a := Nat.pos_of_dvd_of_pos ha'.1 (by omega)
    have hdpos : 0 < n / a := Nat.div_pos (Nat.le_of_dvd (by omega) ha'.1) hapos
    refine ⟨h3, by omega, by omega, ?_, by omega, by omega⟩
    rw [h1, h4, ← Nat.cast_mul, Nat.mul_div_cancel' ha'.1]
theorem orbitSum_neg (f : Mat2 → ℚ) (hf : ∀ N, f (-N) = f N) (M : Mat2) :
    orbitSum f (-M) = orbitSum f M := by
  unfold orbitSum
  refine finsum_congr fun k => ?_
  rw [Matrix.mul_neg, hf]
theorem det_neg_mat2 (M : Mat2) : (-M).det = M.det := by
  simp [Matrix.det_fin_two]
theorem orbit_hcI_pos (n : ℕ) (hn : 1 ≤ n) (M : Mat2) (hM : M.det = n) (hc : M 1 0 = 0)
    (ha : 0 < M 0 0) : orbitSum (hcFun (heckeInfty n)) M = 1 := by
  have hdet : M 0 0 * M 1 1 = n := by rw [Matrix.det_fin_two, hc] at hM; linarith
  have hd : 0 < M 1 1 := by
    by_contra h; push Not at h
    nlinarith [mul_nonpos_of_nonneg_of_nonpos ha.le h]
  set a := M 0 0; set b := M 0 1; set d := M 1 1
  unfold orbitSum
  rw [finsum_eq_single _ (-(b / d))]
  · simp only [hcFun, coeff_heckeInfty n hn, matTpow_mul_apply]
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.empty_val', Matrix.cons_val_fin_one, Matrix.neg_apply, hc, mul_zero, add_zero]
    have h1 : 0 ≤ b + -(b / d) * d := by
      have := Int.emod_nonneg b hd.ne'
      have h2 := Int.emod_add_mul_ediv b d
      nlinarith
    have h2 : b + -(b / d) * d < d := by
      have := Int.emod_lt_of_pos b hd
      have h2 := Int.emod_add_mul_ediv b d
      nlinarith
    rw [ite_eq_left ⟨by simp, ha, hd, hdet, by simpa using h1, by simpa using h2⟩, ite_eq_right]
    · simp
    · rintro ⟨_, h, _⟩; simp at h; omega
  · intro k hk
    simp only [hcFun, coeff_heckeInfty n hn, matTpow_mul_apply]
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.empty_val', Matrix.cons_val_fin_one, Matrix.neg_apply, hc, mul_zero, add_zero]
    rw [ite_eq_right, ite_eq_right]
    · simp
    · rintro ⟨_, h, _⟩; simp at h; omega
    · rintro ⟨_, _, _, _, h1, h2⟩
      apply hk
      have h1 : 0 ≤ b + k * d := h1
      have h2 : b + k * d < d := h2
      have e := Int.emod_add_mul_ediv b d
      have e0 := Int.emod_nonneg b hd.ne'
      have h3 : (k + b / d) * d < d := by nlinarith
      have h4 : -d < (k + b / d) * d := by
        have := Int.emod_lt_of_pos b hd
        nlinarith
      have h5 : k + b / d = 0 := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · nlinarith
        · nlinarith
      omega
theorem orbit_hcI (n : ℕ) (hn : 1 ≤ n) (M : Mat2) (hM : M.det = n) :
    orbitSum (hcFun (heckeInfty n)) M = if M 1 0 = 0 then 1 else 0 := by
  by_cases hc : M 1 0 = 0
  · rw [ite_eq_left hc]
    have hdet : M 0 0 * M 1 1 = n := by rw [Matrix.det_fin_two, hc] at hM; linarith
    have ha : M 0 0 ≠ 0 := by rintro h; rw [h] at hdet; omega
    rcases lt_or_gt_of_ne ha with hlt | hgt
    · rw [← orbitSum_neg _ (fun N => hcFun_neg _ _) M]
      refine orbit_hcI_pos n hn (-M) (by rw [det_neg_mat2, hM]) (by simpa using hc) ?_
      simp; omega
    · exact orbit_hcI_pos n hn M hM hc hgt
  · rw [ite_eq_right hc]
    unfold orbitSum
    refine finsum_eq_zero_of_forall_eq_zero fun k => ?_
    simp only [hcFun, coeff_heckeInfty n hn, matTpow_mul_apply]
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.empty_val', Matrix.cons_val_fin_one, Matrix.neg_apply]
    rw [ite_eq_right, ite_eq_right] <;> simp [hc]
theorem row_ne_of_det {n : ℕ} (hn : 1 ≤ n) {M : Mat2} (hM : M.det = n) :
    M 1 0 ≠ 0 ∨ M 1 1 ≠ 0 := by
  by_contra h
  push Not at h
  rw [Matrix.det_fin_two, h.1, h.2] at hM
  omega
theorem hcFun_mulS (x : HeckeAlg) (M : Mat2) :
    hcFun (x * (1 - hk matS)) M = hcFun x M - hcFun x (M * matSinv) := by
  rw [mul_sub, mul_one, hcFun_sub, hcFun_mul_hk _ det_matS]
theorem hcFun_Smul (x : HeckeAlg) (M : Mat2) :
    hcFun ((1 - hk matS) * x) M = hcFun x M - hcFun x (matSinv * M) := by
  rw [sub_mul, one_mul, hcFun_sub, hcFun_hk_mul _ det_matS]
theorem mulSinv_row (M : Mat2) : (M * matSinv) 1 0 = - M 1 1 := by
  simp [matSinv_eq, Matrix.mul_apply, Fin.sum_univ_two]
theorem det_mul_Sinv (M : Mat2) : (M * matSinv).det = M.det := by
  rw [Matrix.det_mul, det_matSinv, mul_one]
theorem orbitSum_heckeInfty (n : ℕ) (hn : 1 ≤ n) (M : Mat2) (hM : M.det = n) :
    orbitSum (hcFun (heckeInfty n * (1 - hk matS))) M
      = (if M 1 0 = 0 then 1 else 0) - (if M 1 1 = 0 then 1 else 0) := by
  have h1 : hcFun (heckeInfty n * (1 - hk matS)) =
      fun N => hcFun (heckeInfty n) N - hcFun (heckeInfty n) (N * matSinv) :=
    funext fun N => hcFun_mulS _ _
  rw [h1, orbitSum_sub (fs_hcFun _) (fs_mul_right (fs_hcFun _) det_matSinv) (row_ne_of_det hn hM),
    orbit_hcI n hn M hM]
  congr 1
  have : orbitSum (fun N => hcFun (heckeInfty n) (N * matSinv)) M =
      orbitSum (hcFun (heckeInfty n)) (M * matSinv) := by
    unfold orbitSum
    refine finsum_congr fun k => ?_
    simp only [mul_assoc]
  rw [this, orbit_hcI n hn (M * matSinv) (by rw [det_mul_Sinv, hM]), mulSinv_row]
  simp
noncomputable def aFun (n : ℕ) (ξ : HeckeAlg) (M : Mat2) : ℚ :=
  orbitSum (hcFun ((1 - hk matS) * ξ - heckeInfty n * (1 - hk matS))) M
theorem aFun_eq (n : ℕ) (hn : 1 ≤ n) (ξ : HeckeAlg) (M : Mat2) (hM : M.det = n) :
    aFun n ξ M = orbitSum (fun N => hcFun ξ N - hcFun ξ (matSinv * N)) M
      - ((if M 1 0 = 0 then 1 else 0) - (if M 1 1 = 0 then 1 else 0)) := by
  unfold aFun
  have h1 : hcFun ((1 - hk matS) * ξ - heckeInfty n * (1 - hk matS)) =
      fun N => (hcFun ξ N - hcFun ξ (matSinv * N)) - hcFun (heckeInfty n * (1 - hk matS)) N :=
    funext fun N => by rw [hcFun_sub, hcFun_Smul]
  rw [h1, orbitSum_sub (fs_sub (fs_hcFun _) (fs_mul_left (fs_hcFun _) det_matSinv))
    (fs_hcFun _) (row_ne_of_det hn hM), orbitSum_heckeInfty n hn M hM]
theorem mulSinv_row11 (M : Mat2) : (M * matSinv) 1 1 = M 1 0 := by
  simp [matSinv_eq, Matrix.mul_apply, Fin.sum_univ_two]
theorem matSinv_mul_Tpow (k : ℤ) : matSinv * matTpow k = matUinv * matTpow (k + 1) := by
  rw [matSinv_eq, matUinv_eq]
  ext i j; fin_cases i <;> fin_cases j <;> simp [matTpow, Matrix.mul_apply, Fin.sum_univ_two]
theorem aFun_S_rel (n : ℕ) (hn : 1 ≤ n) (ξ : HeckeAlg) (_hξ : SupportedDet n ξ)
    (h1 : ∀ N, hcFun ξ (matUinv * N) + hcFun ξ (matUinv * N * matSinv)
      = hcFun ξ N + hcFun ξ (N * matSinv))
    (M : Mat2) (hM : M.det = n) : aFun n ξ M + aFun n ξ (M * matSinv) = 0 := by
  have hM' : (M * matSinv).det = n := by rw [det_mul_Sinv, hM]
  rw [aFun_eq n hn ξ M hM, aFun_eq n hn ξ _ hM', mulSinv_row, mulSinv_row11]
  set x : Mat2 → ℚ := fun N => hcFun ξ N - hcFun ξ (matSinv * N) with hx
  have hfx : FiniteSupportProperty x := fs_sub (fs_hcFun _) (fs_mul_left (fs_hcFun _) det_matSinv)
  have e1 : orbitSum x (M * matSinv) = orbitSum (fun N => x (N * matSinv)) M := by
    unfold orbitSum
    refine finsum_congr fun k => ?_
    simp only [mul_assoc]
  have e2 : orbitSum x M + orbitSum (fun N => x (N * matSinv)) M = 0 := by
    rw [← orbitSum_add hfx (fs_mul_right hfx det_matSinv) (row_ne_of_det hn hM)]
    set F : Mat2 → ℚ := fun N => hcFun ξ N + hcFun ξ (N * matSinv) with hF
    have hFS : FiniteSupportProperty F := fs_add (fs_hcFun _) (fs_mul_right (fs_hcFun _) det_matSinv)
    have : ∀ k : ℤ, x (matTpow k * M) + x (matTpow k * M * matSinv)
        = F (matTpow k * M) - F (matTpow (k + 1) * M) := by
      intro k
      have h := h1 (matTpow (k + 1) * M)
      have e : matUinv * (matTpow (k + 1) * M) = matSinv * (matTpow k * M) := by
        rw [← mul_assoc, ← matSinv_mul_Tpow, ← mul_assoc]
      rw [e] at h
      simp only [hx, hF, mul_assoc] at h ⊢
      linarith
    unfold orbitSum
    simp only [this]
    exact finsum_sub_shift (fun k => F (matTpow k * M)) (fs_orbit hFS (row_ne_of_det hn hM))
  rw [e1]
  have : ∀ P Q : ℚ, P = - Q → P + Q = 0 := fun P Q h => by linarith
  split_ifs <;> simp_all
theorem mulUinv_row (M : Mat2) :
    (M * matUinv) 1 0 = - M 1 1 ∧ (M * matUinv) 1 1 = M 1 0 + M 1 1 := by
  simp [matUinv_eq, Matrix.mul_apply, Fin.sum_univ_two]
theorem mulUinv2_row (M : Mat2) :
    (M * (matUinv * matUinv)) 1 0 = - M 1 0 - M 1 1 ∧ (M * (matUinv * matUinv)) 1 1 = M 1 0 := by
  simp [matUinv_eq, Matrix.mul_apply, Fin.sum_univ_two]
  constructor
theorem det_mul_Uinv (M : Mat2) : (M * matUinv).det = M.det := by
  rw [Matrix.det_mul, det_matUinv, mul_one]
theorem det_mul_Uinv2 (M : Mat2) : (M * (matUinv * matUinv)).det = M.det := by
  rw [Matrix.det_mul, Matrix.det_mul, det_matUinv, mul_one, mul_one]
theorem aFun_U_rel (n : ℕ) (hn : 1 ≤ n) (ξ : HeckeAlg) (_hξ : SupportedDet n ξ)
    (h2 : ∀ N, hcFun ξ (matSinv * N) + hcFun ξ (matSinv * N * matUinv)
        + hcFun ξ (matSinv * N * (matUinv * matUinv))
      = hcFun ξ N + hcFun ξ (N * matUinv) + hcFun ξ (N * (matUinv * matUinv)))
    (M : Mat2) (hM : M.det = n) :
    aFun n ξ M + aFun n ξ (M * matUinv) + aFun n ξ (M * (matUinv * matUinv)) = 0 := by
  have hM1 : (M * matUinv).det = n := by rw [det_mul_Uinv, hM]
  have hM2 : (M * (matUinv * matUinv)).det = n := by rw [det_mul_Uinv2, hM]
  rw [aFun_eq n hn ξ M hM, aFun_eq n hn ξ _ hM1, aFun_eq n hn ξ _ hM2, (mulUinv_row M).1,
    (mulUinv_row M).2, (mulUinv2_row M).1, (mulUinv2_row M).2]
  set x : Mat2 → ℚ := fun N => hcFun ξ N - hcFun ξ (matSinv * N) with hx
  have hfx : FiniteSupportProperty x := fs_sub (fs_hcFun _) (fs_mul_left (fs_hcFun _) det_matSinv)
  have e1 : orbitSum x (M * matUinv) = orbitSum (fun N => x (N * matUinv)) M := by
    unfold orbitSum
    refine finsum_congr fun k => ?_
    simp only [mul_assoc]
  have e2 : orbitSum x (M * (matUinv * matUinv)) =
      orbitSum (fun N => x (N * (matUinv * matUinv))) M := by
    unfold orbitSum
    refine finsum_congr fun k => ?_
    simp only [mul_assoc]
  have e3 : orbitSum x M + orbitSum (fun N => x (N * matUinv)) M
      + orbitSum (fun N => x (N * (matUinv * matUinv))) M = 0 := by
    have hr := row_ne_of_det hn hM
    rw [← orbitSum_add hfx (fs_mul_right hfx det_matUinv) hr]
    rw [← orbitSum_add (fs_add hfx (fs_mul_right hfx det_matUinv))
      (fs_mul_right hfx (by rw [Matrix.det_mul, det_matUinv, mul_one])) hr]
    unfold orbitSum
    refine finsum_eq_zero_of_forall_eq_zero fun k => ?_
    have h := h2 (matTpow k * M)
    simp only [hx, mul_assoc] at h ⊢
    linarith
  rw [e1, e2]
  have : orbitSum x M + orbitSum (fun N => x (N * matUinv)) M
      + orbitSum (fun N => x (N * (matUinv * matUinv))) M = 0 := e3
  have hite : ((if M 1 0 = 0 then (1 : ℚ) else 0) - (if M 1 1 = 0 then 1 else 0))
      + ((if -M 1 1 = 0 then (1 : ℚ) else 0) - (if M 1 0 + M 1 1 = 0 then 1 else 0))
      + ((if -M 1 0 - M 1 1 = 0 then (1 : ℚ) else 0) - (if M 1 0 = 0 then 1 else 0)) = 0 := by
    split_ifs <;> first | (exfalso; omega) | norm_num
  linarith
theorem aFun_even (n : ℕ) (ξ : HeckeAlg) (M : Mat2) : aFun n ξ (-M) = aFun n ξ M := by
  unfold aFun
  exact orbitSum_neg _ (fun N => hcFun_neg _ _) M
theorem aFun_finite_rows (n : ℕ) (_hn : 1 ≤ n) (ξ : HeckeAlg) (_hξ : SupportedDet n ξ) :
    {r : ℤ × ℤ | ∃ M : Mat2, M.det = n ∧ aFun n ξ M ≠ 0 ∧ M 1 0 = r.1 ∧ M 1 1 = r.2}.Finite := by
  have hfs := fs_hcFun ((1 - hk matS) * ξ - heckeInfty n * (1 - hk matS))
  refine (hfs.image (fun N : Mat2 => (N 1 0, N 1 1))).subset ?_
  rintro r ⟨M, -, hM, h0, h1⟩
  have : ∃ k : ℤ, hcFun ((1 - hk matS) * ξ - heckeInfty n * (1 - hk matS)) (matTpow k * M) ≠ 0 := by
    by_contra hcon
    push Not at hcon
    apply hM
    unfold aFun orbitSum
    exact finsum_eq_zero_of_forall_eq_zero hcon
  obtain ⟨k, hk⟩ := this
  refine ⟨matTpow k * M, hk, ?_⟩
  simp only [matTpow_mul_row, h0, h1]
def matT' : Mat2 := !![1, 0; 1, 1]
theorem mulT_row (M : Mat2) : (M * matT) 1 0 = M 1 0 ∧ (M * matT) 1 1 = M 1 0 + M 1 1 := by
  simp [matT, Matrix.mul_apply, Fin.sum_univ_two]
theorem mulT'_row (M : Mat2) : (M * matT') 1 0 = M 1 0 + M 1 1 ∧ (M * matT') 1 1 = M 1 1 := by
  simp [matT', Matrix.mul_apply, Fin.sum_univ_two]
theorem det_mulT (M : Mat2) : (M * matT).det = M.det := by
  rw [Matrix.det_mul, det_matT, mul_one]
theorem det_mulT' (M : Mat2) : (M * matT').det = M.det := by
  rw [Matrix.det_mul]; simp [matT', Matrix.det_fin_two]
theorem neg_mul_Uinv2_Sinv (M : Mat2) : -(M * (matUinv * matUinv)) * matSinv = M * matT := by
  rw [matSinv_eq, matUinv_eq]
  ext i j; fin_cases i <;> fin_cases j <;> simp [matT, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
theorem neg_mul_Uinv_Sinv (M : Mat2) : -(M * matUinv) * matSinv = M * matT' := by
  rw [matSinv_eq, matUinv_eq]
  ext i j; fin_cases i <;> fin_cases j <;> simp [matT', Matrix.mul_apply, Fin.sum_univ_two]
theorem vanish_of_rel (n : ℕ) (_hn : 1 ≤ n) (a : Mat2 → ℚ)
    (heven : ∀ M, a (-M) = a M)
    (hfin : {r : ℤ × ℤ | ∃ M : Mat2, M.det = n ∧ a M ≠ 0 ∧ M 1 0 = r.1 ∧ M 1 1 = r.2}.Finite)
    (hS : ∀ M : Mat2, M.det = n → a M + a (M * matSinv) = 0)
    (hU : ∀ M : Mat2, M.det = n →
      a M + a (M * matUinv) + a (M * (matUinv * matUinv)) = 0)
    (hup : ∀ M : Mat2, M.det = n → M 1 0 = 0 → a M = 0) :
    ∀ M : Mat2, M.det = n → a M = 0 := by
  have hsplit : ∀ M : Mat2, M.det = n → a M = a (M * matT) + a (M * matT') := by
    intro M hM
    have h1 := hS (-(M * (matUinv * matUinv))) (by rw [det_neg_mat2, det_mul_Uinv2, hM])
    have h2 := hS (-(M * matUinv)) (by rw [det_neg_mat2, det_mul_Uinv, hM])
    rw [neg_mul_Uinv2_Sinv, heven] at h1
    rw [neg_mul_Uinv_Sinv, heven] at h2
    have := hU M hM
    linarith
  obtain ⟨B, hB⟩ := (hfin.image (fun r : ℤ × ℤ => |r.1| + |r.2|)).bddAbove
  have bound : ∀ M : Mat2, M.det = n → a M ≠ 0 → |M 1 0| + |M 1 1| ≤ B := fun M hM h =>
    hB ⟨(M 1 0, M 1 1), ⟨M, hM, h, rfl, rfl⟩, rfl⟩
  have ppos : ∀ m : ℕ, ∀ M : Mat2, M.det = n → 0 < M 1 0 → 0 < M 1 1 →
      B + 1 ≤ M 1 0 + M 1 1 + m → a M = 0 := by
    intro m
    induction m with
    | zero =>
      intro M hM hc hd hB'
      by_contra hne
      have := bound M hM hne
      rw [abs_of_pos hc, abs_of_pos hd] at this
      push_cast at hB'
      omega
    | succ m ih =>
      intro M hM hc hd hB'
      push_cast at hB'
      have z1 : a (M * matT) = 0 := ih _ (by rw [det_mulT, hM]) (by rw [(mulT_row M).1]; exact hc)
        (by rw [(mulT_row M).2]; omega) (by rw [(mulT_row M).1, (mulT_row M).2]; omega)
      have z2 : a (M * matT') = 0 := ih _ (by rw [det_mulT', hM]) (by rw [(mulT'_row M).1]; omega)
        (by rw [(mulT'_row M).2]; exact hd) (by rw [(mulT'_row M).1, (mulT'_row M).2]; omega)
      rw [hsplit M hM, z1, z2]; simp
  have pp : ∀ M : Mat2, M.det = n → 0 < M 1 0 → 0 < M 1 1 → a M = 0 := by
    intro M hM hc hd
    exact ppos (B + 1).toNat M hM hc hd (by omega)
  have cpos : ∀ M : Mat2, M.det = n → 0 < M 1 0 → a M = 0 := by
    intro M hM hc
    rcases lt_trichotomy (M 1 1) 0 with hd | hd | hd
    · have h := hS M hM
      rw [pp (M * matSinv) (by rw [det_mul_Sinv, hM]) (by rw [mulSinv_row]; omega)
        (by rw [mulSinv_row11]; exact hc)] at h
      simpa using h
    · have h := hS M hM
      rw [hup (M * matSinv) (by rw [det_mul_Sinv, hM]) (by rw [mulSinv_row, hd]; simp)] at h
      simpa using h
    · exact pp M hM hc hd
  intro M hM
  rcases lt_trichotomy (M 1 0) 0 with hc | hc | hc
  · rw [← heven]
    exact cpos (-M) (by rw [det_neg_mat2, hM]) (by simp; omega)
  · exact hup M hM hc
  · exact cpos M hM hc
theorem det_of_hcFun_ne {n : ℕ} {ζ : HeckeAlg} (hζ : SupportedDet n ζ) {N : Mat2}
    (h : hcFun ζ N ≠ 0) : N.det = n := by
  unfold hcFun at h
  by_cases h1 : ζ.coeff N = 0
  · rw [h1, zero_add] at h
    have := hζ (-N) (Finsupp.mem_support_iff.2 h)
    rwa [det_neg_mat2] at this
  · exact hζ N (Finsupp.mem_support_iff.2 h1)
theorem fsK {n : ℕ} (hn : 1 ≤ n) {ζ : HeckeAlg} (hζ : SupportedDet n ζ) (M : Mat2) :
    (Function.support fun k : ℤ => hcFun ζ (matTpow k * M)).Finite := by
  by_cases hr : M 1 0 ≠ 0 ∨ M 1 1 ≠ 0
  · exact fs_orbit (fs_hcFun ζ) hr
  · push Not at hr
    have e : ∀ k, matTpow k * M = M := by
      intro k; rw [matTpow_mul_apply]
      ext i j; fin_cases i <;> fin_cases j <;> simp [hr.1, hr.2]
    have h0 : hcFun ζ M = 0 := by
      by_contra h
      have := det_of_hcFun_ne hζ h
      rw [Matrix.det_fin_two, hr.1, hr.2] at this; omega
    simp [e, h0]
theorem fs_shift {g : ℤ → ℚ} (hg : (Function.support g).Finite) (c : ℤ) :
    (Function.support fun k => g (k + c)).Finite :=
  hg.preimage (f := fun k : ℤ => k + c) (by intro a _ b _ h; simpa using h)
noncomputable def gSum (f : Mat2 → ℚ) (M : Mat2) : ℚ :=
  ∑ᶠ k : ℤ, if k ≤ 0 then f (matTpow k * M) else 0
noncomputable def gSumPos (f : Mat2 → ℚ) (M : Mat2) : ℚ :=
  ∑ᶠ k : ℤ, if k ≤ 0 then 0 else f (matTpow k * M)
theorem gSum_add (f : Mat2 → ℚ) (M : Mat2)
    (hfs : (Function.support fun k : ℤ => f (matTpow k * M)).Finite) :
    gSum f M + gSumPos f M = orbitSum f M := by
  unfold gSum gSumPos orbitSum
  rw [← finsum_add_distrib]
  · refine finsum_congr fun k => ?_
    split_ifs <;> simp
  · refine hfs.subset fun k hk => ?_
    simp only [Function.mem_support] at hk ⊢
    intro h; apply hk; simp [h]
  · refine hfs.subset fun k hk => ?_
    simp only [Function.mem_support] at hk ⊢
    intro h; apply hk; simp [h]
theorem gSum_rec (f : Mat2 → ℚ) (M : Mat2)
    (hfs : (Function.support fun k : ℤ => f (matTpow k * M)).Finite) :
    gSum f M = gSum f (matTpow (-1) * M) + f M := by
  set h : ℤ → ℚ := fun k => if k ≤ 0 then f (matTpow k * M) else 0 with hh
  have hhs : (Function.support h).Finite := by
    refine hfs.subset fun k hk => ?_
    simp only [Function.mem_support, hh] at hk ⊢
    intro h0; apply hk; simp [h0]
  have e1 : gSum f M = ∑ᶠ k, h (k + -1) := by
    unfold gSum
    exact (finsum_comp_equiv (Equiv.addRight (-1 : ℤ)) (f := h)).symm
  have e2 : ∀ k : ℤ, h (k + -1) =
      (if k ≤ 0 then f (matTpow k * (matTpow (-1) * M)) else 0) + (if k = 1 then f M else 0) := by
    intro k
    simp only [hh, ← mul_assoc, matTpow_mul_matTpow]
    by_cases hk : k = 1
    · subst hk; simp [matTpow_zero]
    · by_cases hk0 : k ≤ 0
      · simp [hk, hk0]; omega
      · have : ¬ (k + -1 ≤ 0) := by omega
        simp [hk, hk0, this]
  have hB : (Function.support fun k : ℤ => if k = 1 then f M else 0).Finite :=
    (Set.finite_singleton (1 : ℤ)).subset fun k hk => by
      simp only [Function.mem_support] at hk
      by_contra hne; exact hk (by simp [Set.mem_singleton_iff.not.1 hne])
  have hA : (Function.support fun k : ℤ =>
      if k ≤ 0 then f (matTpow k * (matTpow (-1) * M)) else 0).Finite := by
    have : (fun k : ℤ => if k ≤ 0 then f (matTpow k * (matTpow (-1) * M)) else 0) =
        fun k => h (k + -1) - (if k = 1 then f M else 0) := by
      funext k; rw [e2]; ring
    rw [this]
    exact ((fs_shift hhs (-1)).union hB).subset (Function.support_sub _ _)
  rw [e1]
  simp only [e2]
  rw [finsum_add_distrib hA hB]
  congr 1
  rw [finsum_eq_single _ 1 (by intro k hk; simp [hk])]
  simp
theorem gSum_neg (f : Mat2 → ℚ) (hf : ∀ N, f (-N) = f N) (M : Mat2) :
    gSum f (-M) = gSum f M := by
  unfold gSum
  refine finsum_congr fun k => ?_
  rw [Matrix.mul_neg, hf]
theorem tpow_inj {N : Mat2} (hN : N 1 0 ≠ 0 ∨ N 1 1 ≠ 0) {d d' : ℤ}
    (h : matTpow d * N = matTpow d' * N) : d = d' := by
  have h0 := congrFun (congrFun h 0) 0
  have h1 := congrFun (congrFun h 0) 1
  simp only [matTpow_mul_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one] at h0 h1
  rcases hN with hN | hN
  · exact mul_right_cancel₀ hN (by linarith)
  · exact mul_right_cancel₀ hN (by linarith)
theorem eta_support_finite {n : ℕ} (hn : 1 ≤ n) {ζ : HeckeAlg} (hζ : SupportedDet n ζ)
    (h : ∀ M, orbitSum (hcFun ζ) M = 0) : {M : Mat2 | gSum (hcFun ζ) M ≠ 0}.Finite := by
  set S' : Set Mat2 := Function.support (hcFun ζ) with hS'
  have hS'f : S'.Finite := fs_hcFun ζ
  have hrow : ∀ N ∈ S', N 1 0 ≠ 0 ∨ N 1 1 ≠ 0 := fun N hN =>
    row_ne_of_det hn (det_of_hcFun_ne hζ hN)
  have hD : {d : ℤ | ∃ N ∈ S', ∃ N' ∈ S', N' = matTpow d * N}.Finite := by
    have : {d : ℤ | ∃ N ∈ S', ∃ N' ∈ S', N' = matTpow d * N} ⊆
        ⋃ N ∈ S', ⋃ N' ∈ S', {d : ℤ | N' = matTpow d * N} := by
      intro d ⟨N, hN, N', hN', e⟩
      simp only [Set.mem_iUnion]
      exact ⟨N, hN, N', hN', e⟩
    refine Set.Finite.subset ?_ this
    refine hS'f.biUnion fun N hN => hS'f.biUnion fun N' _ => ?_
    refine Set.Subsingleton.finite fun d hd d' hd' => ?_
    exact tpow_inj (hrow N hN) (hd.symm.trans hd')
  obtain ⟨J, hJ⟩ := hD.bddAbove
  refine ((hS'f.prod (Set.finite_Icc (0 : ℤ) J)).image
    (fun p : Mat2 × ℤ => matTpow p.2 * p.1)).subset ?_
  intro M hM
  simp only [Set.mem_ofPred_eq] at hM
  have hfs := fsK hn hζ M
  have hsum := gSum_add (hcFun ζ) M hfs
  rw [h M] at hsum
  have hpos : gSumPos (hcFun ζ) M ≠ 0 := by
    intro h0; rw [h0, add_zero] at hsum; exact hM hsum
  obtain ⟨k, hk0, hk⟩ : ∃ k : ℤ, k ≤ 0 ∧ hcFun ζ (matTpow k * M) ≠ 0 := by
    by_contra hcon
    push Not at hcon
    apply hM
    unfold gSum
    refine finsum_eq_zero_of_forall_eq_zero fun k => ?_
    by_cases hk : k ≤ 0
    · simp [hk, hcon k hk]
    · simp [hk]
  obtain ⟨k', hk'0, hk'⟩ : ∃ k : ℤ, 0 < k ∧ hcFun ζ (matTpow k * M) ≠ 0 := by
    by_contra hcon
    push Not at hcon
    apply hpos
    unfold gSumPos
    refine finsum_eq_zero_of_forall_eq_zero fun k => ?_
    by_cases hk : k ≤ 0
    · simp [hk]
    · simp [hk, hcon k (by omega)]
  have hd : k' - k ≤ J := hJ ⟨matTpow k * M, hk, matTpow k' * M, hk', by
    rw [← mul_assoc, matTpow_mul_matTpow]; congr 2; ring⟩
  refine ⟨(matTpow k * M, -k), ⟨hk, ⟨by omega, by omega⟩⟩, ?_⟩
  simp only
  rw [← mul_assoc, matTpow_mul_matTpow]
  simp [matTpow_zero]
theorem adjugate_matT : matT.adjugate = matTpow (-1) := by
  simp [matT, matTpow, Matrix.adjugate_fin_two]
theorem exists_eta_of_orbitSum_zero (n : ℕ) (hn : 1 ≤ n) (ζ : HeckeAlg)
    (hζ : SupportedDet n ζ) (h : ∀ M, orbitSum (hcFun ζ) M = 0) :
    ∃ η : HeckeAlg, PMEq ζ ((1 - hk matT) * η) := by
  have hfin : (Function.support fun M : Mat2 => (1 / 2 : ℚ) * gSum (hcFun ζ) M).Finite := by
    refine (eta_support_finite hn hζ h).subset fun M hM => ?_
    simp only [Function.mem_support] at hM ⊢
    intro h0; apply hM; rw [h0, mul_zero]
  set η : HeckeAlg := MonoidAlgebra.ofCoeff (Finsupp.ofSupportFinite _ hfin) with hη
  have hco : ∀ M, η.coeff M = (1 / 2 : ℚ) * gSum (hcFun ζ) M := by
    intro M; rw [hη, MonoidAlgebra.coeff_ofCoeff, Finsupp.ofSupportFinite_coe]
  have hhc : ∀ M, hcFun η M = gSum (hcFun ζ) M := by
    intro M
    rw [show hcFun η M = η.coeff M + η.coeff (-M) from rfl, hco, hco,
      gSum_neg _ (fun N => hcFun_neg _ _)]
    ring
  refine ⟨η, ?_⟩
  rw [pmEq_iff]
  intro M
  have e : hcFun ((1 - hk matT) * η) M = hcFun η M - hcFun η (matT.adjugate * M) := by
    rw [sub_mul, one_mul, hcFun_sub, hcFun_hk_mul _ det_matT]
  rw [e, hhc, hhc, adjugate_matT, gSum_rec _ M (fsK hn hζ M)]
  ring
theorem aFun_upper_pos (n : ℕ) (hn : 1 ≤ n) (ξ : HeckeAlg)
    (hup : ∀ a d b : ℤ, 0 < a → 0 < d → a * d = n →
      orbitSum (fun N => hcFun ξ N - hcFun ξ (matSinv * N)) !![a, b; 0, d] = 1)
    (M : Mat2) (hM : M.det = n) (hc : M 1 0 = 0) (ha : 0 < M 0 0) : aFun n ξ M = 0 := by
  have hdet : M 0 0 * M 1 1 = n := by rw [Matrix.det_fin_two, hc] at hM; linarith
  have hd : 0 < M 1 1 := by
    by_contra h; push Not at h
    nlinarith [mul_nonpos_of_nonneg_of_nonpos ha.le h]
  have hMeq : (!![M 0 0, M 0 1; 0, M 1 1] : Mat2) = M := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [hc]
  have h1 := hup (M 0 0) (M 1 1) (M 0 1) ha hd hdet
  rw [hMeq] at h1
  rw [aFun_eq n hn ξ M hM, h1, ite_eq_left hc, ite_eq_right (by omega)]
  norm_num
theorem aFun_upper (n : ℕ) (hn : 1 ≤ n) (ξ : HeckeAlg) (_hξ : SupportedDet n ξ)
    (hup : ∀ a d b : ℤ, 0 < a → 0 < d → a * d = n →
      orbitSum (fun N => hcFun ξ N - hcFun ξ (matSinv * N)) !![a, b; 0, d] = 1)
    (M : Mat2) (hM : M.det = n) (hc : M 1 0 = 0) : aFun n ξ M = 0 := by
  have hdet : M 0 0 * M 1 1 = n := by rw [Matrix.det_fin_two, hc] at hM; linarith
  have ha : M 0 0 ≠ 0 := by rintro h; rw [h] at hdet; omega
  rcases lt_or_gt_of_ne ha with hlt | hgt
  · rw [← aFun_even]
    exact aFun_upper_pos n hn ξ hup (-M) (by rw [det_neg_mat2, hM]) (by simpa using hc)
      (by simp; omega)
  · exact aFun_upper_pos n hn ξ hup M hM hc hgt
theorem det_of_coeff_heckeInfty {n : ℕ} (hn : 1 ≤ n) {N : Mat2}
    (h : (heckeInfty n).coeff N ≠ 0) : N.det = n := by
  rw [coeff_heckeInfty n hn] at h
  split_ifs at h with hc
  · rw [Matrix.det_fin_two, hc.1]; linarith [hc.2.2.2.1]
  · exact absurd rfl h
theorem supportedDet_Z (n : ℕ) (hn : 1 ≤ n) (ξ : HeckeAlg) (hξ : SupportedDet n ξ) :
    SupportedDet n ((1 - hk matS) * ξ - heckeInfty n * (1 - hk matS)) := by
  intro M hM
  by_contra hdet
  apply (Finsupp.mem_support_iff.1 hM)
  have e1 : ξ.coeff M = 0 := by
    by_contra h; exact hdet (hξ M (Finsupp.mem_support_iff.2 h))
  have e2 : ξ.coeff (matSinv * M) = 0 := by
    by_contra h
    have := hξ _ (Finsupp.mem_support_iff.2 h)
    rw [Matrix.det_mul, det_matSinv, one_mul] at this
    exact hdet this
  have e3 : (heckeInfty n).coeff M = 0 := by
    by_contra h; exact hdet (det_of_coeff_heckeInfty hn h)
  have e4 : (heckeInfty n).coeff (M * matSinv) = 0 := by
    by_contra h
    have := det_of_coeff_heckeInfty hn h
    rw [det_mul_Sinv] at this
    exact hdet this
  simp only [MonoidAlgebra.coeff_sub, Finsupp.coe_sub, Pi.sub_apply, sub_mul, one_mul, mul_sub,
    mul_one]
  rw [coeff_hk_mul _ det_matS, coeff_mul_hk _ det_matS]
  simp [e1, e2, e3, e4]
theorem propA_of_pointwise (n : ℕ) (hn : 1 ≤ n) (ξ : HeckeAlg) (hξ : SupportedDet n ξ)
    (h1 : ∀ N, hcFun ξ (matUinv * N) + hcFun ξ (matUinv * N * matSinv)
      = hcFun ξ N + hcFun ξ (N * matSinv))
    (h2 : ∀ N, hcFun ξ (matSinv * N) + hcFun ξ (matSinv * N * matUinv)
        + hcFun ξ (matSinv * N * (matUinv * matUinv))
      = hcFun ξ N + hcFun ξ (N * matUinv) + hcFun ξ (N * (matUinv * matUinv)))
    (hup : ∀ a d b : ℤ, 0 < a → 0 < d → a * d = n →
      orbitSum (fun N => hcFun ξ N - hcFun ξ (matSinv * N)) !![a, b; 0, d] = 1) :
    PropA n ξ := by
  have hZ := supportedDet_Z n hn ξ hξ
  have hvan := vanish_of_rel n hn (aFun n ξ) (aFun_even n ξ) (aFun_finite_rows n hn ξ hξ)
    (fun M hM => aFun_S_rel n hn ξ hξ h1 M hM) (fun M hM => aFun_U_rel n hn ξ hξ h2 M hM)
    (fun M hM hc => aFun_upper n hn ξ hξ hup M hM hc)
  obtain ⟨η, hη⟩ := exists_eta_of_orbitSum_zero n hn _ hZ (fun M => by
    by_cases hM : M.det = n
    · exact hvan M hM
    · unfold orbitSum
      refine finsum_eq_zero_of_forall_eq_zero fun k => ?_
      by_contra h
      have := det_of_hcFun_ne hZ h
      rw [Matrix.det_mul, det_matTpow, one_mul] at this
      exact hM this)
  exact ⟨η, hη⟩
theorem pzElem_propA (n : ℕ) (hn : 1 ≤ n) : PropA n (pzElem n hn) := by
  refine propA_of_pointwise n hn _ (pzElem_supported n hn) (fun N => ?_) (fun N => ?_)
    (fun a d b ha hd had => ?_)
  · have d1 : (matUinv * N).det = N.det := by rw [Matrix.det_mul, det_matUinv, one_mul]
    have d2 : (matUinv * N * matSinv).det = N.det := by
      rw [Matrix.det_mul, Matrix.det_mul, det_matUinv, det_matSinv, one_mul, mul_one]
    have d3 : (N * matSinv).det = N.det := det_mul_Sinv N
    simp only [hcFun_pzElem, d1, d2, d3]
    by_cases hN : N.det = n
    · simp only [hN, ite_true]
      exact pzFun_B1 N
    · simp [hN]
  · have d1 : (matSinv * N).det = N.det := by rw [Matrix.det_mul, det_matSinv, one_mul]
    have d2 : (matSinv * N * matUinv).det = N.det := by
      rw [Matrix.det_mul, Matrix.det_mul, det_matUinv, det_matSinv, one_mul, mul_one]
    have d3 : (matSinv * N * (matUinv * matUinv)).det = N.det := by
      rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_mul, det_matUinv, det_matSinv, one_mul,
        mul_one, mul_one]
    have d4 : (N * matUinv).det = N.det := det_mul_Uinv N
    have d5 : (N * (matUinv * matUinv)).det = N.det := det_mul_Uinv2 N
    simp only [hcFun_pzElem, d1, d2, d3, d4, d5]
    by_cases hN : N.det = n
    · simp only [hN, ite_true]
      exact pzFun_B2 N
    · simp [hN]
  · have hT : ∀ k : ℤ, matTpow k * !![a, b; 0, d] = !![a, b + k * d; 0, d] := by
      intro k
      rw [matTpow_mul_apply]
      ext i j; fin_cases i <;> fin_cases j <;> simp
    have hdet : ∀ k : ℤ, (!![a, b + k * d; 0, d] : Mat2).det = n := by
      intro k; simp [Matrix.det_fin_two, had]
    unfold orbitSum
    simp only [hT]
    have key : ∀ k : ℤ, hcFun (pzElem n hn) !![a, b + k * d; 0, d]
        - hcFun (pzElem n hn) (matSinv * !![a, b + k * d; 0, d])
        = pzHat pzFun !![a, b + k * d; 0, d] - pzHat pzFun (matSinv * !![a, b + k * d; 0, d]) := by
      intro k
      have h' : (matSinv * !![a, b + k * d; 0, d]).det = n := by
        rw [Matrix.det_mul, det_matSinv, one_mul, hdet]
      rw [hcFun_pzElem, hcFun_pzElem, ite_eq_left (hdet k), ite_eq_left h']
    simp only [key]
    exact pzHat_upper_sum a d b ha hd
end RamanujanPetersson
end
end

-- RamanujanPetersson.Modular.ES.ClassGlue
section
section
namespace RamanujanPetersson
open Finset
section equiv
variable {γ δ : Matrix.SpecialLinearGroup (Fin 2) ℤ}
lemma sl_mul_inv (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ) :
    γ.1 * (γ⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℤ).1 = 1 := by
  rw [← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel, Matrix.SpecialLinearGroup.coe_one]
lemma sl_inv_mul (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ) :
    (γ⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℤ).1 * γ.1 = 1 := by
  rw [← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one]
lemma PMConj.refl (M : Mat2) : PMConj M M := ⟨1, Or.inl (by simp)⟩
lemma sl_conj_inv (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ) (M : Mat2) :
    γ.1 * ((γ⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℤ).1 * M * γ.1) *
      (γ⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℤ).1 = M := by
  calc _ = (γ.1 * (γ⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℤ).1) * M *
        (γ.1 * (γ⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℤ).1) := by simp only [Matrix.mul_assoc]
    _ = M := by rw [sl_mul_inv]; simp
lemma PMConj.symm {M N : Mat2} (h : PMConj M N) : PMConj N M := by
  obtain ⟨γ, h | h⟩ := h
  · refine ⟨γ⁻¹, Or.inl ?_⟩
    subst h
    simp only [inv_inv]
    exact (sl_conj_inv γ M).symm
  · refine ⟨γ⁻¹, Or.inr ?_⟩
    subst h
    simp only [inv_inv, Matrix.mul_neg, Matrix.neg_mul, neg_neg]
    exact (sl_conj_inv γ M).symm
lemma PMConj.trans {M N P : Mat2} (h1 : PMConj M N) (h2 : PMConj N P) : PMConj M P := by
  obtain ⟨γ, h1⟩ := h1
  obtain ⟨δ, h2⟩ := h2
  have key : ∀ X : Mat2, (δ⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℤ).1 *
      ((γ⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℤ).1 * X * γ.1) * δ.1 =
      ((γ * δ)⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℤ).1 * X * (γ * δ).1 := by
    intro X
    simp only [mul_inv_rev, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_assoc]
  refine ⟨γ * δ, ?_⟩
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> subst h2 <;> subst h1 <;>
    simp only [Matrix.mul_neg, Matrix.neg_mul, neg_neg, key, true_or, or_true]
end equiv
open Classical in
lemma sum_zero_classes (n : ℕ) (S : Finset Mat2) (c : Mat2 → ℚ)
    (hS : ∀ M ∈ S, M.det = n)
    (hC : ∀ M₀ : Mat2, M₀.det = n → ∑ M ∈ S with PMConj M₀ M, c M = pzWeight M₀) :
    ∀ (k : ℕ) (P : Mat2 → Prop), (∀ M N, P M → PMConj M N → P N) →
      (∀ M, P M → pzWeight M = 0) → (S.filter P).card = k → ∑ M ∈ S with P M, c M = 0 := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro P hP hw hk
    by_cases he : (S.filter P) = ∅
    · rw [he]; simp
    obtain ⟨M₀, hM₀⟩ := Finset.nonempty_iff_ne_empty.2 he
    rw [Finset.mem_filter] at hM₀
    have hsplit := Finset.sum_filter_add_sum_filter_not (S.filter P) (fun M => PMConj M₀ M) c
    have h1 : (S.filter P).filter (fun M => PMConj M₀ M) = S.filter (fun M => PMConj M₀ M) := by
      ext M
      simp only [Finset.mem_filter]
      exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, hP M₀ M hM₀.2 h.2⟩, h.2⟩⟩
    rw [h1, hC M₀ (hS M₀ hM₀.1), hw M₀ hM₀.2, zero_add] at hsplit
    rw [← hsplit, Finset.filter_filter]
    convert ih _ ?_ (fun M => P M ∧ ¬ PMConj M₀ M) ?_ ?_ rfl
    · rw [← hk]
      refine Finset.card_lt_card ⟨?_, ?_⟩
      · intro x; simp only [Finset.mem_filter]; tauto
      · intro hsub
        have := hsub (show M₀ ∈ S.filter P from Finset.mem_filter.2 hM₀)
        simp only [Finset.mem_filter] at this
        exact this.2.2 (PMConj.refl M₀)
    · intro M N ⟨hPM, hM⟩ hMN
      exact ⟨hP M N hPM hMN, fun h => hM (h.trans hMN.symm)⟩
    · intro M hM; exact hw M hM.1
open Classical in
theorem glue_sum (n : ℕ) (S : Finset Mat2) (c : Mat2 → ℚ) (hS : ∀ M ∈ S, M.det = n)
    (hC : ∀ M₀ : Mat2, M₀.det = n → ∑ M ∈ S with PMConj M₀ M, c M = pzWeight M₀)
    (T : Mat2 → Prop) (hT : ∀ M, T M → M.det = n) (hTc : ∀ M N, T M → PMConj M N → T N)
    (R : Finset Mat2) (hR : ∀ r ∈ R, T r)
    (ha : ∀ M, T M → pzWeight M ≠ 0 → ∃ r ∈ R, PMConj r M)
    (hb : ∀ r ∈ R, ∀ r' ∈ R, PMConj r r' → r = r') :
    ∑ M ∈ S with T M, c M = ∑ r ∈ R, pzWeight r := by
  have hsplit := Finset.sum_filter_add_sum_filter_not (S.filter T) (fun M => ∃ r ∈ R, PMConj r M) c
  rw [← hsplit]
  have hB : ∑ M ∈ (S.filter T).filter (fun M => ¬ ∃ r ∈ R, PMConj r M), c M = 0 := by
    rw [Finset.filter_filter]
    convert sum_zero_classes n S c hS hC _ (fun M => T M ∧ ¬ ∃ r ∈ R, PMConj r M) ?_ ?_ rfl
    · rintro M N ⟨hTM, hM⟩ hMN
      exact ⟨hTc M N hTM hMN, fun ⟨r, hr, hrN⟩ => hM ⟨r, hr, hrN.trans hMN.symm⟩⟩
    · rintro M ⟨hTM, hM⟩
      by_contra h
      exact hM (ha M hTM h)
  rw [hB, add_zero]
  have hA : (S.filter T).filter (fun M => ∃ r ∈ R, PMConj r M) =
      R.biUnion (fun r => S.filter (fun M => PMConj r M)) := by
    ext M
    simp only [Finset.mem_filter, Finset.mem_biUnion]
    constructor
    · rintro ⟨⟨hS', _⟩, r, hr, h⟩; exact ⟨r, hr, hS', h⟩
    · rintro ⟨r, hr, hS', h⟩; exact ⟨⟨hS', hTc r M (hR r hr) h⟩, r, hr, h⟩
  rw [hA, Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun r hr => ?_
    exact hC r (hT r (hR r hr))
  · intro r hr r' hr' hne
    simp only [Function.onFun]
    rw [Finset.disjoint_filter]
    intro M _ h1 h2
    exact hne (hb r hr r' hr' (h1.trans h2.symm))
lemma det_conj (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ) (M : Mat2) :
    ((γ⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℤ).1 * M * γ.1).det = M.det := by
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.SpecialLinearGroup.det_coe,
    Matrix.SpecialLinearGroup.det_coe]; simp
lemma trace_conj (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ) (M : Mat2) :
    ((γ⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℤ).1 * M * γ.1).trace = M.trace := by
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, sl_mul_inv, Matrix.one_mul]
lemma PMConj.det_eq {M N : Mat2} (h : PMConj M N) : N.det = M.det := by
  obtain ⟨γ, h | h⟩ := h <;> subst h
  · exact det_conj γ M
  · rw [Matrix.det_neg, det_conj]; simp
lemma PMConj.trace_natAbs_eq {M N : Mat2} (h : PMConj M N) :
    N.trace.natAbs = M.trace.natAbs := by
  obtain ⟨γ, h | h⟩ := h <;> subst h
  · rw [trace_conj]
  · rw [Matrix.trace_neg, Int.natAbs_neg, trace_conj]
end RamanujanPetersson
end
end

-- RamanujanPetersson.Modular.ES.PZ.ChiF
section
noncomputable section
namespace RamanujanPetersson
open UpperHalfPlane
def wD (x s : ℝ) : ℚ :=
  if |x| ≤ 1 / 2 ∧ 1 ≤ s then
    (if s = 1 ∧ |x| = 1 / 2 then 1 / 6 else if s = 1 ∨ |x| = 1 / 2 then 1 / 2 else 1)
  else 0
def wR (x s : ℝ) : ℚ := if 0 < x then wD x s else if x = 0 then wD x s / 2 else 0
def wL (x s : ℝ) : ℚ := if x < 0 then wD x s else if x = 0 then wD x s / 2 else 0
theorem wD_S (x s : ℝ) (hs : 0 < s) : wD (-x / s) (1 / s) =
    (if 2 * |x| ≤ s ∧ s ≤ 1 then
      (if s = 1 ∧ 2 * |x| = s then 1 / 6 else if s = 1 ∨ 2 * |x| = s then 1 / 2 else 1)
    else 0) := by
  have habs : |-x / s| = |x| / s := by rw [abs_div, abs_neg, abs_of_pos hs]
  have h1 : |-x / s| ≤ 1 / 2 ↔ 2 * |x| ≤ s := by
    rw [habs, div_le_iff₀ hs]; constructor <;> intro h <;> linarith
  have h2 : |-x / s| = 1 / 2 ↔ 2 * |x| = s := by
    rw [habs, div_eq_iff hs.ne']; constructor <;> intro h <;> linarith
  have h3 : 1 ≤ 1 / s ↔ s ≤ 1 := by
    rw [le_div_iff₀ hs]; constructor <;> intro h <;> linarith
  have h4 : 1 / s = 1 ↔ s = 1 := by
    rw [div_eq_iff hs.ne']; constructor <;> intro h <;> linarith
  unfold wD
  simp only [h1, h2, h3, h4]
theorem chiF_key (x s : ℝ) (hs : 0 < s) :
    (if 0 ≤ x ∧ x ≤ 1 / 2 ∧ 1 ≤ s - 2 * x + 1 then
      (if s - 2 * x + 1 = 1 ∧ x = 1 / 2 then 1 / 3
        else if x = 0 ∨ s - 2 * x + 1 = 1 ∨ x = 1 / 2 then 1 / 2 else 1)
      else 0 : ℚ) = wR x s + wL (-x / s) (1 / s) := by
  have hu : -x / s < 0 ↔ 0 < x := by rw [div_neg_iff]; constructor <;> intro h <;> grind
  have hu0 : -x / s = 0 ↔ x = 0 := by rw [div_eq_zero_iff]; grind
  unfold wL wR
  rcases lt_trichotomy x 0 with h | h | h
  · have h1 : ¬ 0 ≤ x := by linarith
    have h2 : ¬ 0 < x := by linarith
    have h3 : ¬ -x / s < 0 := by rw [hu]; exact h2
    have h4 : ¬ -x / s = 0 := by rw [hu0]; exact h.ne
    simp [h1, h2, h3, h4, h.ne]
  · subst h
    have hw := wD_S 0 s hs
    simp only [neg_zero, zero_div, abs_zero, mul_zero] at hw
    simp only [neg_zero, zero_div, lt_self_iff_false, ite_false, ite_true, hw]
    unfold wD
    simp only [abs_zero, one_div, le_refl]
    split_ifs <;> grind
  · simp only [hu, hu0, wD_S x s hs, ite_eq_left h]
    unfold wD
    rw [abs_of_pos h]
    split_ifs <;> grind
open scoped MatrixGroups ModularGroup
def nsq (w : ℍ) : ℝ := Complex.normSq (w : ℂ)
def wChi (w : ℍ) : ℚ := wD w.re (nsq w)
theorem nsq_T (w : ℍ) : nsq (ModularGroup.T • w) = nsq w + 2 * w.re + 1 := by
  rw [nsq, nsq, modular_T_smul]
  simp [Complex.normSq_apply]
  ring
theorem re_T (w : ℍ) : (ModularGroup.T • w).re = w.re + 1 := ModularGroup.re_T_smul w
theorem re_Tinv (w : ℍ) : (ModularGroup.T⁻¹ • w).re = w.re - 1 := ModularGroup.re_T_inv_smul w
theorem nsq_Tinv (w : ℍ) : nsq (ModularGroup.T⁻¹ • w) = nsq w - 2 * w.re + 1 := by
  have h := nsq_T (ModularGroup.T⁻¹ • w)
  have h2 := re_Tinv w
  rw [smul_inv_smul] at h
  linarith
theorem re_S (w : ℍ) : (ModularGroup.S • w).re = - w.re / nsq w := by
  rw [nsq, modular_S_smul]
  simp [Complex.inv_re]
  ring
theorem nsq_S (w : ℍ) : nsq (ModularGroup.S • w) = (nsq w)⁻¹ := by
  rw [nsq, nsq, modular_S_smul]
  simp []
theorem nsq_pos (w : ℍ) : 0 < nsq w := by
  rw [nsq]; exact Complex.normSq_pos.mpr w.ne_zero
theorem wChi_neg_smul (g : SL(2, ℤ)) (w : ℍ) : wChi ((-g) • w) = wChi (g • w) := by
  simp
def PP (w : ℍ) : Prop := w.re = -1 / 2 ∧ nsq w = 1
def QQ (w : ℍ) : Prop := w.re = 1 / 2 ∧ nsq w = 1
theorem PP.T {w : ℍ} (h : PP w) : QQ (ModularGroup.T • w) := by
  refine ⟨?_, ?_⟩
  · rw [re_T, h.1]; norm_num
  · rw [nsq_T, h.1, h.2]; norm_num
theorem QQ.Tinv {w : ℍ} (h : QQ w) : PP (ModularGroup.T⁻¹ • w) := by
  refine ⟨?_, ?_⟩
  · rw [re_Tinv, h.1]; norm_num
  · rw [nsq_Tinv, h.1, h.2]; norm_num
theorem PP.S {w : ℍ} (h : PP w) : QQ (ModularGroup.S • w) := by
  refine ⟨?_, ?_⟩
  · rw [re_S, h.1, h.2]; norm_num
  · rw [nsq_S, h.2]; norm_num
theorem QQ.S {w : ℍ} (h : QQ w) : PP (ModularGroup.S • w) := by
  refine ⟨?_, ?_⟩
  · rw [re_S, h.1, h.2]; norm_num
  · rw [nsq_S, h.2]; norm_num
theorem PP.wChi_eq {w : ℍ} (h : PP w) : wChi w = 1 / 6 := by
  rw [wChi, h.1, h.2]; norm_num [wD]
theorem QQ.wChi_eq {w : ℍ} (h : QQ w) : wChi w = 1 / 6 := by
  rw [wChi, h.1, h.2]; norm_num [wD]
theorem mem_fd_of_wChi_ne {w : ℍ} (h : wChi w ≠ 0) : w ∈ ModularGroup.fd := by
  by_contra hw
  apply h
  rw [wChi, wD, ite_eq_right]
  rintro ⟨h1, h2⟩
  exact hw ⟨h2, h1⟩
theorem norm_eq_one_iff_nsq (w : ℍ) : ‖(w : ℂ)‖ = 1 ↔ nsq w = 1 := by
  rw [nsq, Complex.normSq_eq_norm_sq]
  constructor
  · intro h; rw [h]; norm_num
  · intro h; exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp h
theorem ρ_PP : PP UpperHalfPlane.ρ := by
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  refine ⟨by simp [UpperHalfPlane.ρ], ?_⟩
  simp [nsq, Complex.normSq_apply, UpperHalfPlane.ρ]
  nlinarith
theorem vρ_QQ : QQ ((1 : ℝ) +ᵥ UpperHalfPlane.ρ) := by
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  refine ⟨by simp [UpperHalfPlane.ρ]; norm_num, ?_⟩
  simp [nsq, Complex.normSq_apply, UpperHalfPlane.ρ]
  nlinarith
theorem wD_edge {x s : ℝ} (hx : |x| = 1 / 2) (hs : 1 < s) : wD x s = 1 / 2 := by
  unfold wD
  rw [ite_eq_left ⟨hx.le, hs.le⟩, ite_eq_right (fun h => by linarith [h.1]),
    ite_eq_left (Or.inr hx)]
theorem wD_arc {x s : ℝ} (hx : |x| < 1 / 2) (hs : s = 1) : wD x s = 1 / 2 := by
  unfold wD
  rw [ite_eq_left ⟨hx.le, hs.ge⟩, ite_eq_right (fun h => by linarith [h.2]),
    ite_eq_left (Or.inl hs)]
theorem wD_int {x s : ℝ} (hx : |x| < 1 / 2) (hs : 1 < s) : wD x s = 1 := by
  unfold wD
  rw [ite_eq_left ⟨hx.le, hs.le⟩, ite_eq_right (fun h => by linarith [h.1]),
    ite_eq_right (fun h => by rcases h with h | h <;> linarith)]
theorem sum_case (z : ℍ) (s : Finset SL(2, ℤ)) (c : ℚ)
    (hsub : ∀ γ : SL(2, ℤ), wChi (γ • z) ≠ 0 → γ ∈ s)
    (hval : ∀ γ ∈ s, wChi (γ • z) = c) (hc : (s.card : ℚ) * c = 2) :
    ∑ᶠ γ : SL(2, ℤ), wChi (γ • z) = 2 := by
  rw [finsum_eq_sum_of_support_subset (s := s)]
  · rw [Finset.sum_congr rfl hval, Finset.sum_const, nsmul_eq_mul, hc]
  · intro γ hγ
    exact hsub γ hγ
set_option maxHeartbeats 2000000 in
theorem wChi_sum_fd {z : ℍ} (hz : z ∈ ModularGroup.fd) :
    ∑ᶠ γ : SL(2, ℤ), wChi (γ • z) = 2 := by
  classical
  have hs1 : 1 ≤ nsq z := hz.1
  have hx : |z.re| ≤ 1 / 2 := hz.2
  have hx' : -1 / 2 ≤ z.re ∧ z.re ≤ 1 / 2 := by
    constructor <;> linarith [abs_le.mp hx]
  have hρ1 := ρ_PP.1
  have hρ2 := ρ_PP.2
  have hv1 := vρ_QQ.1
  have hv2 := vρ_QQ.2
  have hnorm := norm_eq_one_iff_nsq z
  have cls : ∀ γ : SL(2, ℤ), wChi (γ • z) ≠ 0 →
      (γ = 1 ∨ γ = -1) ∨
      ((γ = ModularGroup.T ∨ γ = -ModularGroup.T) ∧ z.re = -1 / 2) ∨
      ((γ = ModularGroup.T⁻¹ ∨ γ = -ModularGroup.T⁻¹) ∧ z.re = 1 / 2) ∨
      ((γ = ModularGroup.S ∨ γ = -ModularGroup.S) ∧ nsq z = 1) ∨
      ((γ = ModularGroup.T * ModularGroup.S ∨ γ = -(ModularGroup.T * ModularGroup.S)) ∧ QQ z) ∨
      ((γ = ModularGroup.T⁻¹ * ModularGroup.S * ModularGroup.T⁻¹ ∨
        γ = -(ModularGroup.T⁻¹ * ModularGroup.S * ModularGroup.T⁻¹)) ∧ QQ z) ∨
      ((γ = ModularGroup.S * ModularGroup.T⁻¹ ∨ γ = -(ModularGroup.S * ModularGroup.T⁻¹)) ∧ QQ z) ∨
      ((γ = ModularGroup.S * ModularGroup.T ∨ γ = -(ModularGroup.S * ModularGroup.T)) ∧ PP z) ∨
      ((γ = ModularGroup.T * ModularGroup.S * ModularGroup.T ∨
        γ = -(ModularGroup.T * ModularGroup.S * ModularGroup.T)) ∧ PP z) ∨
      ((γ = ModularGroup.T⁻¹ * ModularGroup.S ∨
        γ = -(ModularGroup.T⁻¹ * ModularGroup.S)) ∧ PP z) := by
    intro γ hγ
    have hmem := mem_fd_of_wChi_ne hγ
    rcases ModularGroup.cases_of_mem_fd_smul_mem_fd hz hmem with
      h | ⟨h, h1⟩ | ⟨h, h1⟩ | ⟨h, h1⟩ | ⟨h, h1⟩ | ⟨h, h1⟩ | ⟨h, h1⟩ | ⟨h, h1⟩ | ⟨h, h1⟩ | ⟨h, h1⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨h, h1⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨h, h1⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h, (norm_eq_one_iff_nsq z).mp h1⟩)))
    · subst h1; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h, vρ_QQ⟩))))
    · subst h1; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h, vρ_QQ⟩)))))
    · subst h1
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h, vρ_QQ⟩))))))
    · subst h1
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h, ρ_PP⟩)))))))
    · subst h1
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inl ⟨h, ρ_PP⟩))))))))
    · subst h1
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr ⟨h, ρ_PP⟩))))))))
  by_cases hA : z.re = -1 / 2
  · by_cases hC : nsq z = 1
    · have hP : PP z := ⟨hA, hC⟩
      have hT : QQ (ModularGroup.T • z) := hP.T
      have hS : QQ (ModularGroup.S • z) := hP.S
      have hST : PP (ModularGroup.S • ModularGroup.T • z) := hT.S
      have hTST : QQ (ModularGroup.T • ModularGroup.S • ModularGroup.T • z) := hST.T
      have hTiS : PP (ModularGroup.T⁻¹ • ModularGroup.S • z) := hS.Tinv
      refine sum_case z {1, -1, ModularGroup.T, -ModularGroup.T, ModularGroup.S, -ModularGroup.S,
        ModularGroup.S * ModularGroup.T, -(ModularGroup.S * ModularGroup.T),
        ModularGroup.T * ModularGroup.S * ModularGroup.T,
        -(ModularGroup.T * ModularGroup.S * ModularGroup.T),
        ModularGroup.T⁻¹ * ModularGroup.S, -(ModularGroup.T⁻¹ * ModularGroup.S)} (1 / 6) ?_ ?_ ?_
      · intro γ hγ
        rcases cls γ hγ with (rfl | rfl) | ⟨rfl | rfl, h1⟩ | ⟨rfl | rfl, h1⟩ | ⟨rfl | rfl, h1⟩ |
          ⟨rfl | rfl, h1⟩ | ⟨rfl | rfl, h1⟩ | ⟨rfl | rfl, h1⟩ | ⟨rfl | rfl, h1⟩ |
          ⟨rfl | rfl, h1⟩ | ⟨rfl | rfl, h1⟩
        all_goals first
          | (simp; done)
          | (exfalso; simp only [QQ, PP] at h1 hP; grind)
      · intro γ hγ
        simp only [Finset.mem_insert, Finset.mem_singleton] at hγ
        rcases hγ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · simpa using hP.wChi_eq
        · simpa using hP.wChi_eq
        · exact hT.wChi_eq
        · rw [wChi_neg_smul]; exact hT.wChi_eq
        · exact hS.wChi_eq
        · rw [wChi_neg_smul]; exact hS.wChi_eq
        · rw [mul_smul]; exact hST.wChi_eq
        · rw [wChi_neg_smul, mul_smul]; exact hST.wChi_eq
        · rw [mul_smul, mul_smul]; exact hTST.wChi_eq
        · rw [wChi_neg_smul, mul_smul, mul_smul]; exact hTST.wChi_eq
        · rw [mul_smul]; exact hTiS.wChi_eq
        · rw [wChi_neg_smul, mul_smul]; exact hTiS.wChi_eq
      · decide +kernel
    · have hC' : 1 < nsq z := lt_of_le_of_ne hs1 (Ne.symm hC)
      have h0 : wChi z = 1 / 2 := by
        rw [wChi]; exact wD_edge (by rw [hA]; norm_num) hC'
      have h1 : wChi (ModularGroup.T • z) = 1 / 2 := by
        rw [wChi, re_T, nsq_T, hA]
        exact wD_edge (by norm_num) (by linarith)
      refine sum_case z {1, -1, ModularGroup.T, -ModularGroup.T} (1 / 2) ?_ ?_ ?_
      · intro γ hγ
        rcases cls γ hγ with (rfl | rfl) | ⟨rfl | rfl, h1⟩ | ⟨rfl | rfl, h1⟩ | ⟨rfl | rfl, h1⟩ |
          ⟨rfl | rfl, h1⟩ | ⟨rfl | rfl, h1⟩ | ⟨rfl | rfl, h1⟩ | ⟨rfl | rfl, h1⟩ |
          ⟨rfl | rfl, h1⟩ | ⟨rfl | rfl, h1⟩
        all_goals first
          | (simp; done)
          | (exfalso; (try simp only [QQ, PP] at h1); grind)
      · intro γ hγ
        simp only [Finset.mem_insert, Finset.mem_singleton] at hγ
        rcases hγ with rfl | rfl | rfl | rfl
        · simpa using h0
        · simpa using h0
        · exact h1
        · rw [wChi_neg_smul]; exact h1
      · decide +kernel
  · by_cases hB : z.re = 1 / 2
    · by_cases hC : nsq z = 1
      · have hQ : QQ z := ⟨hB, hC⟩
        have hTi : PP (ModularGroup.T⁻¹ • z) := hQ.Tinv
        have hS : PP (ModularGroup.S • z) := hQ.S
        have hTS : QQ (ModularGroup.T • ModularGroup.S • z) := hS.T
        have hTiS : QQ (ModularGroup.S • ModularGroup.T⁻¹ • z) := hTi.S
        have hTiSTi : PP (ModularGroup.T⁻¹ • ModularGroup.S • ModularGroup.T⁻¹ • z) := hTiS.Tinv
        refine sum_case z {1, -1, ModularGroup.T⁻¹, -ModularGroup.T⁻¹, ModularGroup.S,
          -ModularGroup.S, ModularGroup.T * ModularGroup.S, -(ModularGroup.T * ModularGroup.S),
          ModularGroup.T⁻¹ * ModularGroup.S * ModularGroup.T⁻¹,
          -(ModularGroup.T⁻¹ * ModularGroup.S * ModularGroup.T⁻¹),
          ModularGroup.S * ModularGroup.T⁻¹, -(ModularGroup.S * ModularGroup.T⁻¹)} (1 / 6) ?_ ?_ ?_
        · intro γ hγ
          rcases cls γ hγ with (rfl | rfl) | ⟨rfl | rfl, h1⟩ | ⟨rfl | rfl, h1⟩ | ⟨rfl | rfl, h1⟩ |
            ⟨rfl | rfl, h1⟩ | ⟨rfl | rfl, h1⟩ | ⟨rfl | rfl, h1⟩ | ⟨rfl | rfl, h1⟩ |
            ⟨rfl | rfl, h1⟩ | ⟨rfl | rfl, h1⟩
          all_goals first
            | (simp; done)
            | (exfalso; simp only [QQ, PP] at h1 hQ; grind)
        · intro γ hγ
          simp only [Finset.mem_insert, Finset.mem_singleton] at hγ
          rcases hγ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · simpa using hQ.wChi_eq
          · simpa using hQ.wChi_eq
          · exact hTi.wChi_eq
          · rw [wChi_neg_smul]; exact hTi.wChi_eq
          · exact hS.wChi_eq
          · rw [wChi_neg_smul]; exact hS.wChi_eq
          · rw [mul_smul]; exact hTS.wChi_eq
          · rw [wChi_neg_smul, mul_smul]; exact hTS.wChi_eq
          · rw [mul_smul, mul_smul]; exact hTiSTi.wChi_eq
          · rw [wChi_neg_smul, mul_smul, mul_smul]; exact hTiSTi.wChi_eq
          · rw [mul_smul]; exact hTiS.wChi_eq
          · rw [wChi_neg_smul, mul_smul]; exact hTiS.wChi_eq
        · decide +kernel
      · have hC' : 1 < nsq z := lt_of_le_of_ne hs1 (Ne.symm hC)
        have h0 : wChi z = 1 / 2 := by
          rw [wChi]; exact wD_edge (by rw [hB]; norm_num [abs_of_pos]) hC'
        have h1 : wChi (ModularGroup.T⁻¹ • z) = 1 / 2 := by
          rw [wChi, re_Tinv, nsq_Tinv, hB]
          exact wD_edge (by norm_num [abs_of_neg]) (by linarith)
        refine sum_case z {1, -1, ModularGroup.T⁻¹, -ModularGroup.T⁻¹} (1 / 2) ?_ ?_ ?_
        · intro γ hγ
          rcases cls γ hγ with (rfl | rfl) | ⟨rfl | rfl, h1⟩ | ⟨rfl | rfl, h1⟩ | ⟨rfl | rfl, h1⟩ |
            ⟨rfl | rfl, h1⟩ | ⟨rfl | rfl, h1⟩ | ⟨rfl | rfl, h1⟩ | ⟨rfl | rfl, h1⟩ |
            ⟨rfl | rfl, h1⟩ | ⟨rfl | rfl, h1⟩
          all_goals first
            | (simp; done)
            | (exfalso; (try simp only [QQ, PP] at h1); grind)
        · intro γ hγ
          simp only [Finset.mem_insert, Finset.mem_singleton] at hγ
          rcases hγ with rfl | rfl | rfl | rfl
          · simpa using h0
          · simpa using h0
          · exact h1
          · rw [wChi_neg_smul]; exact h1
        · decide +kernel
    · have hxlt : |z.re| < 1 / 2 := by
        rw [abs_lt]; constructor
        · exact lt_of_le_of_ne (by linarith [hx'.1]) (fun h => hA (by linarith))
        · exact lt_of_le_of_ne hx'.2 hB
      by_cases hC : nsq z = 1
      · have h0 : wChi z = 1 / 2 := by rw [wChi]; exact wD_arc hxlt hC
        have h1 : wChi (ModularGroup.S • z) = 1 / 2 := by
          rw [wChi, re_S, nsq_S, hC]
          refine wD_arc ?_ (by norm_num)
          simpa using hxlt
        refine sum_case z {1, -1, ModularGroup.S, -ModularGroup.S} (1 / 2) ?_ ?_ ?_
        · intro γ hγ
          rcases cls γ hγ with (rfl | rfl) | ⟨rfl | rfl, h1⟩ | ⟨rfl | rfl, h1⟩ | ⟨rfl | rfl, h1⟩ |
            ⟨rfl | rfl, h1⟩ | ⟨rfl | rfl, h1⟩ | ⟨rfl | rfl, h1⟩ | ⟨rfl | rfl, h1⟩ |
            ⟨rfl | rfl, h1⟩ | ⟨rfl | rfl, h1⟩
          all_goals first
            | (simp; done)
            | (exfalso; (try simp only [QQ, PP] at h1); grind)
        · intro γ hγ
          simp only [Finset.mem_insert, Finset.mem_singleton] at hγ
          rcases hγ with rfl | rfl | rfl | rfl
          · simpa using h0
          · simpa using h0
          · exact h1
          · rw [wChi_neg_smul]; exact h1
        · decide +kernel
      · have hC' : 1 < nsq z := lt_of_le_of_ne hs1 (Ne.symm hC)
        have h0 : wChi z = 1 := by rw [wChi]; exact wD_int hxlt hC'
        refine sum_case z {1, -1} 1 ?_ ?_ ?_
        · intro γ hγ
          rcases cls γ hγ with (rfl | rfl) | ⟨rfl | rfl, h1⟩ | ⟨rfl | rfl, h1⟩ | ⟨rfl | rfl, h1⟩ |
            ⟨rfl | rfl, h1⟩ | ⟨rfl | rfl, h1⟩ | ⟨rfl | rfl, h1⟩ | ⟨rfl | rfl, h1⟩ |
            ⟨rfl | rfl, h1⟩ | ⟨rfl | rfl, h1⟩
          all_goals first
            | (simp; done)
            | (exfalso; (try simp only [QQ, PP] at h1); grind)
        · intro γ hγ
          simp only [Finset.mem_insert, Finset.mem_singleton] at hγ
          rcases hγ with rfl | rfl
          · simpa using h0
          · simpa using h0
        · decide +kernel
theorem wChi_support_finite (z : ℍ) :
    (Function.support fun γ : SL(2, ℤ) => wChi (γ • z)).Finite := by
  obtain ⟨g, hg⟩ := ModularGroup.exists_smul_mem_fd z
  have h := wChi_sum_fd hg
  by_contra hinf
  have h2 : (Function.support fun γ : SL(2, ℤ) => wChi (γ • g • z)).Infinite := by
    intro hfin
    apply hinf
    have : (fun γ : SL(2, ℤ) => wChi (γ • z)) = (fun γ : SL(2, ℤ) => wChi ((γ * g⁻¹) • g • z)) := by
      funext γ; rw [mul_smul, inv_smul_smul]
    rw [this]
    have e := (Equiv.mulRight g⁻¹)
    exact (Set.Finite.preimage (f := fun γ : SL(2, ℤ) => γ * g⁻¹)
      (fun a _ b _ hab => mul_right_cancel hab) hfin)
  rw [finsum_of_infinite_support h2] at h
  norm_num at h
theorem wChi_sum (z : ℍ) : ∑ᶠ γ : SL(2, ℤ), wChi (γ • z) = 2 := by
  obtain ⟨g, hg⟩ := ModularGroup.exists_smul_mem_fd z
  rw [← wChi_sum_fd hg]
  rw [← finsum_comp_equiv (Equiv.mulRight g)]
  refine finsum_congr fun γ => ?_
  simp [mul_smul]
def chiF (z : ℍ) : ℚ :=
  if 0 ≤ z.re ∧ z.re ≤ 1 / 2 ∧ 1 ≤ (z.re - 1) ^ 2 + z.im ^ 2 then
    (if (z.re - 1) ^ 2 + z.im ^ 2 = 1 ∧ z.re = 1 / 2 then 1 / 3
      else if z.re = 0 ∨ (z.re - 1) ^ 2 + z.im ^ 2 = 1 ∨ z.re = 1 / 2 then 1 / 2 else 1)
  else 0
def wRz (w : ℍ) : ℚ := wR w.re (nsq w)
def wLz (w : ℍ) : ℚ := wL w.re (nsq w)
theorem wRz_add_wLz (w : ℍ) : wRz w + wLz w = wChi w := by
  unfold wRz wLz wR wL wChi
  rcases lt_trichotomy w.re 0 with h | h | h
  · simp [h, h.ne, not_lt.mpr h.le]
  · simp [h]
  · simp [h, h.ne', not_lt.mpr h.le]
theorem wRz_ne {w : ℍ} (h : wRz w ≠ 0) : wChi w ≠ 0 := by
  intro h0
  apply h
  unfold wRz wR; unfold wChi at h0
  split_ifs <;> simp [h0]
theorem wLz_ne {w : ℍ} (h : wLz w ≠ 0) : wChi w ≠ 0 := by
  intro h0
  apply h
  unfold wLz wL; unfold wChi at h0
  split_ifs <;> simp [h0]
theorem chiF_eq (z : ℍ) : chiF z = wRz z + wLz (ModularGroup.S • z) := by
  have hs := nsq_pos z
  have h := chiF_key z.re (nsq z) hs
  have e : (z.re - 1) ^ 2 + z.im ^ 2 = nsq z - 2 * z.re + 1 := by
    rw [nsq, Complex.normSq_apply]; simp; ring
  unfold chiF
  rw [e, h]
  unfold wRz wLz
  rw [re_S, nsq_S, one_div]
theorem chiF_sum (z : ℍ) :
    ∑ᶠ γ : Matrix.SpecialLinearGroup (Fin 2) ℤ, chiF (γ • z) = 2 := by
  have hfin := wChi_support_finite z
  have hR : (Function.support fun γ : SL(2, ℤ) => wRz (γ • z)).Finite :=
    hfin.subset fun γ hγ => wRz_ne hγ
  have hL : (Function.support fun γ : SL(2, ℤ) => wLz (γ • z)).Finite :=
    hfin.subset fun γ hγ => wLz_ne hγ
  have hL' : (Function.support fun γ : SL(2, ℤ) => wLz (ModularGroup.S • γ • z)).Finite := by
    refine (Set.Finite.preimage (f := fun γ : SL(2, ℤ) => ModularGroup.S * γ)
      (fun a _ b _ hab => mul_left_cancel hab) hL).subset ?_
    intro γ hγ
    simpa [mul_smul] using hγ
  have e1 : ∀ γ : SL(2, ℤ), chiF (γ • z) = wRz (γ • z) + wLz (ModularGroup.S • γ • z) :=
    fun γ => chiF_eq (γ • z)
  simp_rw [e1]
  rw [finsum_add_distrib hR hL']
  have e2 : ∑ᶠ γ : SL(2, ℤ), wLz (ModularGroup.S • γ • z) = ∑ᶠ γ : SL(2, ℤ), wLz (γ • z) := by
    have := finsum_comp_equiv (Equiv.mulLeft ModularGroup.S) (f := fun γ : SL(2, ℤ) => wLz (γ • z))
    simpa only [Equiv.coe_mulLeft, mul_smul] using this
  rw [e2, ← finsum_add_distrib hR hL]
  simp_rw [wRz_add_wLz]
  exact wChi_sum z
theorem wChi_pos_of_mem_fd {w : ℍ} (hw : w ∈ ModularGroup.fd) : wChi w ≠ 0 := by
  unfold wChi wD
  rw [ite_eq_left ⟨hw.2, hw.1⟩]
  split_ifs <;> norm_num
theorem stab_finite (z : ℍ) : {γ : SL(2, ℤ) | γ • z = z}.Finite := by
  obtain ⟨g, hg⟩ := ModularGroup.exists_smul_mem_fd z
  have hfin := wChi_support_finite (g • z)
  refine (Set.Finite.preimage (f := fun γ : SL(2, ℤ) => g * γ * g⁻¹)
    (fun a _ b _ hab => by simpa using hab) hfin).subset ?_
  intro γ hγ
  simp only [Set.mem_ofPred_eq] at hγ
  simp only [Set.mem_preimage, Function.mem_support]
  have : (g * γ * g⁻¹) • g • z = g • z := by
    rw [mul_smul, mul_smul, inv_smul_smul, hγ]
  rw [this]
  exact wChi_pos_of_mem_fd hg
end RamanujanPetersson
end
end

-- RamanujanPetersson.Modular.ES.PZ.EllipticAux
section
noncomputable section
namespace RamanujanPetersson
open UpperHalfPlane
open scoped MatrixGroups
theorem ell_pt_im_pos (A c D : ℤ) (hc : c ≠ 0) (hD : 0 < D) :
    0 < ((((A : ℤ) : ℂ) + Complex.I * (SignType.sign c : ℝ) *
        Real.sqrt ((D : ℤ) : ℝ)) / (2 * (c : ℂ))).im := by
  have hr : 0 < Real.sqrt ((D : ℤ) : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hD)
  have h2 : (2 * (c : ℂ)) = ((2 * (c : ℝ) : ℝ) : ℂ) := by push_cast; ring
  rw [h2, Complex.div_ofReal_im]
  simp only [Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.intCast_im,
    Complex.ofReal_re, Complex.ofReal_im]
  rcases lt_or_gt_of_ne hc with h | h
  · have : (c : ℝ) < 0 := by exact_mod_cast h
    simp only [sign_neg h, SignType.coe_neg, SignType.coe_one, Complex.ofReal_neg,
      Complex.ofReal_one, mul_neg, mul_one, Complex.neg_re, Complex.I_re, neg_zero, mul_zero,
      zero_add, neg_mul, one_mul, gt_iff_lt]
    apply div_pos_of_neg_of_neg <;> linarith
  · have : (0 : ℝ) < c := by exact_mod_cast h
    simp only [sign_pos h, SignType.coe_one, Complex.ofReal_one, mul_one, Complex.I_re, mul_zero,
      zero_add, one_mul, gt_iff_lt]
    positivity
theorem conj_quad_identity {R : Type*} [CommRing R] (p q r s a b c d z : R) :
    (-r*(a*p+b*r)+p*(c*p+d*r)) * (s*z - q)^2
      + ((-r*(a*q+b*s)+p*(c*q+d*s)) - (s*(a*p+b*r) - q*(c*p+d*r))) * (s*z - q) * (-r*z+p)
      - (s*(a*q+b*s) - q*(c*q+d*s)) * (-r*z+p)^2
    = (p*s-q*r)^2 * (c*z^2 + (d-a)*z - b) := by ring
theorem coe_sl_smul (g : SL(2, ℤ)) (z : ℍ) : ((g • z : ℍ) : ℂ) =
    (((g 0 0 : ℤ) : ℂ) * z + (g 0 1 : ℤ)) / (((g 1 0 : ℤ) : ℂ) * z + (g 1 1 : ℤ)) := by
  rw [UpperHalfPlane.coe_specialLinearGroup_apply]
  simp
theorem sl_denom_ne (g : SL(2, ℤ)) (z : ℍ) : ((g 1 0 : ℤ) : ℂ) * z + (g 1 1 : ℤ) ≠ 0 := by
  intro h
  have him := congrArg Complex.im h
  simp only [Complex.add_im, Complex.mul_im, Complex.intCast_re, Complex.intCast_im, zero_mul, add_zero, Complex.zero_im] at him
  have hz := z.im_pos
  have hc : (g 1 0 : ℤ) = 0 := by
    have : ((g 1 0 : ℤ) : ℝ) * z.im = 0 := by simpa using him
    rcases mul_eq_zero.mp this with h' | h'
    · exact_mod_cast h'
    · exact absurd h' hz.ne'
  have hre := congrArg Complex.re h
  simp only [Complex.add_re, Complex.intCast_re, hc,
    Int.cast_zero, zero_mul, Complex.zero_re] at hre
  have hd : (g 1 1 : ℤ) = 0 := by rw [zero_add] at hre; exact_mod_cast hre
  have hdet := g.2
  rw [Matrix.det_fin_two, hc, hd] at hdet
  simp at hdet
theorem quad_root_unique (c e f : ℤ) (hc : c ≠ 0) (w₁ w₂ : ℍ)
    (h₁ : (c : ℂ) * (w₁ : ℂ) ^ 2 + e * w₁ + f = 0) (h₂ : (c : ℂ) * (w₂ : ℂ) ^ 2 + e * w₂ + f = 0) :
    w₁ = w₂ := by
  have h : ((c : ℂ) * ((w₁ : ℂ) + w₂) + e) * ((w₁ : ℂ) - w₂) = 0 := by
    linear_combination h₁ - h₂
  rcases mul_eq_zero.mp h with h' | h'
  · exfalso
    have him := congrArg Complex.im h'
    simp only [Complex.add_im, Complex.mul_im, Complex.intCast_re, Complex.intCast_im, zero_mul, add_zero, Complex.zero_im] at him
    have : ((c : ℤ) : ℝ) * ((w₁ : ℂ).im + (w₂ : ℂ).im) = 0 := by simpa using him
    rcases mul_eq_zero.mp this with h'' | h''
    · exact hc (by exact_mod_cast h'')
    · have := w₁.im_pos; have := w₂.im_pos
      simp only [UpperHalfPlane.coe_im] at h''
      linarith
  · exact UpperHalfPlane.ext (by simpa [sub_eq_zero] using h')
theorem frac_quad (C E F X Y : ℂ) (hY : Y ≠ 0) (h : C * X ^ 2 + E * X * Y + F * Y ^ 2 = 0) :
    C * (X / Y) ^ 2 + E * (X / Y) + F = 0 := by
  field_simp
  linear_combination h
theorem finsum_fiber_aux {α β : Type*} (φ : α → β) (g : β → ℚ) (m : ℕ)
    (hfib : ∀ a, Nat.card {a' // φ a' = φ a} = m) (hfin : ∀ a, Finite {a' // φ a' = φ a})
    (hT : {b | b ∈ Set.range φ ∧ g b ≠ 0}.Finite) :
    ∑ᶠ a, g (φ a) = m * ∑ᶠ b ∈ Set.range φ, g b := by
  classical
  set T : Set β := {b | b ∈ Set.range φ ∧ g b ≠ 0} with hTdef
  have hP : (φ ⁻¹' T).Finite := by
    refine (hT.biUnion (t := fun b => {a | φ a = b}) (fun b hb => ?_)).subset ?_
    · obtain ⟨⟨a₀, rfl⟩, _⟩ := hb
      exact Set.finite_coe_iff.mp (hfin a₀)
    · intro a ha
      simp only [Set.mem_iUnion]
      exact ⟨φ a, ha, rfl⟩
  have step1 : ∑ᶠ a, g (φ a) = ∑ a ∈ hP.toFinset, g (φ a) := by
    apply finsum_eq_sum_of_support_subset
    intro a ha
    simp only [Function.mem_support] at ha
    simp only [Set.Finite.coe_toFinset, Set.mem_preimage]
    exact ⟨⟨a, rfl⟩, ha⟩
  have step2 : ∑ a ∈ hP.toFinset, g (φ a) =
      ∑ b ∈ hT.toFinset, ∑ a ∈ hP.toFinset with φ a = b, g (φ a) := by
    symm
    apply Finset.sum_fiberwise_of_maps_to
    intro a ha
    simpa using ha
  have step3 : ∀ b ∈ hT.toFinset, ∑ a ∈ hP.toFinset with φ a = b, g (φ a) = m * g b := by
    intro b hb
    have hbT : b ∈ T := by simpa using hb
    have hb' := hbT
    obtain ⟨⟨a₀, rfl⟩, _⟩ := hbT
    rw [Finset.sum_congr rfl (fun a ha => by rw [(Finset.mem_filter.mp ha).2]), Finset.sum_const,
      nsmul_eq_mul]
    congr 1
    have hcard : (hP.toFinset.filter fun a => φ a = φ a₀).card = m := by
      rw [← hfib a₀, ← Nat.card_eq_finsetCard]
      apply Nat.card_congr
      refine Equiv.subtypeEquivRight (fun a => ?_)
      simp only [Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_preimage,
        and_iff_right_iff_imp]
      intro h
      rw [h]; exact hb'
    exact_mod_cast hcard
  have step4 : ∑ᶠ b ∈ Set.range φ, g b = ∑ b ∈ hT.toFinset, g b := by
    rw [← finsum_mem_inter_support, ← finsum_mem_eq_finite_toFinset_sum (f := g) hT]
    have : Set.range φ ∩ Function.support g = T := by
      ext b; simp [hTdef, Function.mem_support]
    rw [this]
  rw [step1, step2, Finset.sum_congr rfl step3, ← Finset.mul_sum, step4]
end RamanujanPetersson
end
end

-- RamanujanPetersson.Modular.ES.PZ.EllipticDefs
section
noncomputable section
namespace RamanujanPetersson
open UpperHalfPlane
def classSumHat (f : Mat2 → ℚ) (M₀ : Mat2) : ℚ := ∑ᶠ N ∈ {N : Mat2 | PMConj M₀ N}, pzHat f N
def IsElliptic (M : Mat2) : Prop := M.trace ^ 2 < 4 * M.det
theorem IsElliptic.c_ne_zero {M : Mat2} (h : IsElliptic M) : M 1 0 ≠ 0 := by
  intro hc
  simp only [IsElliptic, Matrix.trace_fin_two, Matrix.det_fin_two, hc, mul_zero, sub_zero] at h
  nlinarith [sq_nonneg (M 0 0 - M 1 1)]
theorem IsElliptic.det_pos {M : Mat2} (h : IsElliptic M) : 0 < M.det := by
  have := sq_nonneg M.trace
  unfold IsElliptic at h
  linarith
open Classical in
def ellFixedPt (N : Mat2) : ℍ :=
  if h : IsElliptic N then
    ⟨(((N 0 0 - N 1 1 : ℤ) : ℂ) + Complex.I * (SignType.sign (N 1 0) : ℝ) *
        Real.sqrt ((4 * N.det - N.trace ^ 2 : ℤ) : ℝ)) / (2 * (N 1 0 : ℂ)), by
      have hD : 0 < 4 * N.det - N.trace ^ 2 := by unfold IsElliptic at h; linarith
      exact ell_pt_im_pos _ _ _ h.c_ne_zero hD⟩
  else UpperHalfPlane.I
end RamanujanPetersson
end
end
