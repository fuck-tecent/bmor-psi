import Conjectures.Goldbach.RedTeamAHeckeProgressionMoments.FirstOrbit
import Conjectures.Goldbach.RedTeamAHeckeProgressionMoments.SecondOrbit
import Conjectures.Goldbach.RedTeamAHeckeProgressionMoments.TwelveOrbit

-- Adapted from AxiomMath/RamanujanPetersson 370925d38490a88e5e8c302ea3a9086279eb8f2b.
-- Upstream material released under Apache-2.0, https://www.apache.org/licenses/LICENSE-2.0.
-- Modified for the pinned Mathlib, with selected proofs revised and source modules combined.

-- RamanujanPetersson.Modular.ES.PZ.Identities
section
section
namespace RamanujanPetersson
theorem pzFun_twelve (M : Mat2) :
    pzHat pzFun M = -pzHat pzE M + pzHat pzH M
      + (pzHat pzX M - pzHat pzX (matSinv * M * matSinv))
      + (pzHat pzY M - pzHat pzY (matUinv * matUinv * M * matUinv))
      + (pzHat pzZ M - pzHat pzZ (matUinv * matUinv * M * matUinv)) := by
  exact pzFun_twelve_main M
theorem pzFun_B1 (N : Mat2) :
    pzHat pzFun (matUinv * N) + pzHat pzFun (matUinv * N * matSinv)
      = pzHat pzFun N + pzHat pzFun (N * matSinv) := by
  exact pzFun_B1_main N
theorem pzFun_B2 (N : Mat2) :
    pzHat pzFun (matSinv * N) + pzHat pzFun (matSinv * N * matUinv)
        + pzHat pzFun (matSinv * N * (matUinv * matUinv))
      = pzHat pzFun N + pzHat pzFun (N * matUinv) + pzHat pzFun (N * (matUinv * matUinv)) := by
  exact pzFun_B2_main N
theorem pzHat_upper_sum (a d b : ℤ) (ha : 0 < a) (hd : 0 < d) :
    ∑ᶠ k : ℤ, (pzHat pzFun !![a, b + k * d; 0, d]
        - pzHat pzFun (matSinv * !![a, b + k * d; 0, d])) = 1 := by
  exact pzHat_upper_sum' a d b ha hd
theorem pzFun_normalized {M : Mat2} (h : pzFun M ≠ 0) : 0 < M 1 0 ∨ (M 1 0 = 0 ∧ 0 < M 0 0) := by
  exact pzFun_normalized' h
theorem pzFun_bound {n : ℕ} (hn : 1 ≤ n) {M : Mat2} (hM : M.det = n) (h : pzFun M ≠ 0)
    (i j : Fin 2) : |M i j| ≤ n := by
  exact pzFun_bound' hn hM h i j
theorem pzE_bound {n : ℕ} (hn : 1 ≤ n) {M : Mat2} (hM : M.det = n) (h : pzE M ≠ 0)
    (i j : Fin 2) : |M i j| ≤ n := by
  exact pzE_bound' hn hM h i j
theorem pzH_bound {n : ℕ} (hn : 1 ≤ n) {M : Mat2} (hM : M.det = n) (h : pzH M ≠ 0)
    (i j : Fin 2) : |M i j| ≤ n := by
  exact pzH_bound' hn hM h i j
theorem pzX_bound {n : ℕ} (hn : 1 ≤ n) {M : Mat2} (hM : M.det = n) (h : pzX M ≠ 0)
    (i j : Fin 2) : |M i j| ≤ n := by
  exact pzX_bound' hn hM h i j
theorem pzY_bound {n : ℕ} (hn : 1 ≤ n) {M : Mat2} (hM : M.det = n) (h : pzY M ≠ 0)
    (i j : Fin 2) : |M i j| ≤ n := by
  exact pzY_bound' hn hM h i j
theorem pzZ_bound {n : ℕ} (hn : 1 ≤ n) {M : Mat2} (hM : M.det = n) (h : pzZ M ≠ 0)
    (i j : Fin 2) : |M i j| ≤ n := by
  exact pzZ_bound' hn hM h i j
theorem pzE_ne_zero {M : Mat2} (h : pzE M ≠ 0) : M.trace ^ 2 < 4 * M.det ∧ 0 < M 1 0 := by
  exact pzE_ne_zero' h
theorem pzH_ne_zero {M : Mat2} (h : pzH M ≠ 0) :
    M 1 0 = 0 ∧ 0 < M 0 0 ∧ 0 ≤ M 0 1 ∧ M 0 1 ≤ M 1 1 - M 0 0 := by
  exact pzH_ne_zero' h
theorem pzH_scalar (a : ℤ) (ha : 0 < a) : pzH !![a, 0; 0, a] = 1 / 6 := by
  exact pzH_scalar' a ha
end RamanujanPetersson
end
end

-- RamanujanPetersson.Modular.ES.PZ.Fold
section
section
namespace RamanujanPetersson
def hcFun (ξ : HeckeAlg) (M : Mat2) : ℚ := ξ.coeff M + ξ.coeff (-M)
theorem hcFun_add (x y : HeckeAlg) (M : Mat2) : hcFun (x + y) M = hcFun x M + hcFun y M := by
  simp only [hcFun, MonoidAlgebra.coeff_add, Finsupp.add_apply]; ring
theorem hcFun_sub (x y : HeckeAlg) (M : Mat2) : hcFun (x - y) M = hcFun x M - hcFun y M := by
  simp only [hcFun, MonoidAlgebra.coeff_sub, Finsupp.sub_apply]; ring
theorem hcFun_neg (x : HeckeAlg) (M : Mat2) : hcFun x (-M) = hcFun x M := by
  simp only [hcFun, neg_neg]; ring
theorem coeff_hk (M N : Mat2) : (hk M).coeff N = if M = N then 1 else 0 := by
  change (MonoidAlgebra.single M (1:ℚ)).coeff N = _
  rw [MonoidAlgebra.coeff_single, Finsupp.single_apply]
theorem mem_pmSpan_iff (x : HeckeAlg) : x ∈ pmSpan ↔ ∀ M, hcFun x M = 0 := by
  constructor
  · intro h
    induction h using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨M, rfl⟩ := hy
      intro N
      simp only [hcFun, MonoidAlgebra.coeff_sub, Finsupp.sub_apply, coeff_hk]
      simp only [neg_eq_iff_eq_neg, neg_neg]; ring
    | zero => intro M; simp [hcFun]
    | add a b _ _ ha hb => intro M; rw [hcFun_add, ha, hb]; simp
    | smul c a _ ha =>
      intro M
      have := ha M
      unfold hcFun at this ⊢
      simp only [MonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul]
      rw [← mul_add, this, mul_zero]
  · intro h
    classical
    set S : Finset Mat2 := x.coeff.support ∪ x.coeff.support.image Neg.neg with hS
    have key : x = (1/2 : ℚ) • ∑ M ∈ S, x.coeff M • (hk M - hk (-M)) := by
      ext N
      simp only [MonoidAlgebra.coeff_smul, MonoidAlgebra.coeff_sum, MonoidAlgebra.coeff_sub,
        Finsupp.smul_apply, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.sub_apply,
        coeff_hk, smul_eq_mul]
      have hneg : ∀ M, x.coeff (-M) = - x.coeff M := fun M => by
        have := h M; simp only [hcFun] at this; linarith
      have e1 : ∀ M, (if -M = N then (1:ℚ) else 0) = if M = -N then 1 else 0 := fun M => by
        simp [neg_eq_iff_eq_neg]
      simp only [e1, mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq']
      have hmem : ∀ N, N ∈ S ↔ x.coeff N ≠ 0 := fun N => by
        simp only [hS, Finset.mem_union, Finset.mem_image, Finsupp.mem_support_iff]
        constructor
        · rintro (h1 | ⟨a, ha, rfl⟩)
          · exact h1
          · rw [hneg]; exact neg_ne_zero.2 ha
        · intro h; exact Or.inl h
      by_cases hz : x.coeff N = 0
      · have h1 : N ∉ S := by rw [hmem]; simpa using hz
        have h2 : -N ∉ S := by rw [hmem, hneg]; simpa using hz
        simp [h1, h2, hz]
      · have h1 : N ∈ S := (hmem N).2 hz
        have h2 : -N ∈ S := by rw [hmem, hneg]; simpa using hz
        simp only [h1, h2, ite_true, hneg]
        ring
    rw [key]
    exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun M _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨M, rfl⟩))
theorem pmEq_iff (x y : HeckeAlg) : PMEq x y ↔ ∀ M, hcFun x M = hcFun y M := by
  unfold PMEq
  rw [mem_pmSpan_iff]
  simp only [hcFun_sub, sub_eq_zero]
theorem coeff_hk_mul (P : Mat2) (hP : P.det = 1) (x : HeckeAlg) (M : Mat2) :
    (hk P * x).coeff M = x.coeff (P.adjugate * M) := by
  have h1 : P.adjugate * P = 1 := by rw [Matrix.adjugate_mul, hP]; simp
  have h2 : P * P.adjugate = 1 := by rw [Matrix.mul_adjugate, hP]; simp
  change (MonoidAlgebra.single P (1:ℚ) * x).coeff M = _
  rw [MonoidAlgebra.coeff_single_mul_eq_mul_coeff (P.adjugate * M), one_mul]
  intro m' _
  constructor
  · rintro rfl; rw [← Matrix.mul_assoc, h1]; simp
  · rintro rfl; rw [← Matrix.mul_assoc, h2]; simp
theorem coeff_mul_hk (P : Mat2) (hP : P.det = 1) (x : HeckeAlg) (M : Mat2) :
    (x * hk P).coeff M = x.coeff (M * P.adjugate) := by
  have h1 : P.adjugate * P = 1 := by rw [Matrix.adjugate_mul, hP]; simp
  have h2 : P * P.adjugate = 1 := by rw [Matrix.mul_adjugate, hP]; simp
  change (x * MonoidAlgebra.single P (1:ℚ)).coeff M = _
  rw [MonoidAlgebra.coeff_mul_single_eq_coeff_mul (M * P.adjugate), mul_one]
  intro m' _
  constructor
  · rintro rfl; rw [Matrix.mul_assoc, h2]; simp
  · rintro rfl; rw [Matrix.mul_assoc, h1]; simp
theorem hcFun_hk_mul (P : Mat2) (hP : P.det = 1) (x : HeckeAlg) (M : Mat2) :
    hcFun (hk P * x) M = hcFun x (P.adjugate * M) := by
  simp only [hcFun, coeff_hk_mul P hP, Matrix.mul_neg]
theorem hcFun_mul_hk (P : Mat2) (hP : P.det = 1) (x : HeckeAlg) (M : Mat2) :
    hcFun (x * hk P) M = hcFun x (M * P.adjugate) := by
  simp only [hcFun, coeff_mul_hk P hP, Matrix.neg_mul]
end RamanujanPetersson
end
end
