import Mathlib

namespace BruP
open Finset
noncomputable section

set_option maxHeartbeats 650000 in
private lemma bruhat : (∀ (K : Type) [Field K],
  let nM : K → Matrix (Fin 2) (Fin 2) K := fun u => Matrix.of ![![1, u], ![0, 1]];
  let aM : K → Matrix (Fin 2) (Fin 2) K := fun a => Matrix.of ![![a, 0], ![0, 1]];
  let wM : Matrix (Fin 2) (Fin 2) K := Matrix.of ![![0, -1], ![1, 0]];
  let bM : K → K → K → Matrix (Fin 2) (Fin 2) K := fun u₁ a u₂ => nM u₁ * aM a * wM * nM u₂;
  (∀ u₁ a u₂ : K,
    bM u₁ a u₂ = Matrix.of ![![u₁, u₁ * u₂ - a], ![1, u₂]] ∧
    (bM u₁ a u₂).det = a) ∧
  (∀ (M : Matrix (Fin 2) (Fin 2) K) (x₁ x₂ c u₁ a u₂ : K),
    M 1 0 = 0 →
    (nM (-x₁) * M * nM x₂) 1 0 = 0 ∧
    (c ≠ 0 → nM (-x₁) * M * nM x₂ ≠ c • bM u₁ a u₂)) ∧
  (∀ (M : Matrix (Fin 2) (Fin 2) K),
    M 1 0 ≠ 0 →
    (∀ c u₁ a u₂ : K,
      M = c • bM u₁ a u₂ ↔
        c = M 1 0 ∧ u₁ = M 0 0 / M 1 0 ∧ a = M.det / (M 1 0) ^ 2 ∧ u₂ = M 1 1 / M 1 0) ∧
    (∀ x₁ x₂ : K,
      nM (-x₁) * M * nM x₂ =
        (M 1 0) • bM (M 0 0 / M 1 0 - x₁) (M.det / (M 1 0) ^ 2) (M 1 1 / M 1 0 + x₂)))) := by
  intro K _ nM aM wM bM
  have form (u a v : K) : bM u a v = Matrix.of ![![u, u*v-a], ![1,v]] := by
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [bM, nM, aM, wM] <;> ring
  refine ⟨?_, ?_, ?_⟩
  · intro u a v
    refine ⟨form _ _ _, ?_⟩
    rw [form, Matrix.det_fin_two]
    simp <;> ring
  · intro M x y c u a v hM
    have hzero : (nM (-x) * M * nM y) 1 0 = 0 := by
      simp only [Matrix.mul_apply, Fin.sum_univ_two]
      simp [nM, hM]
    refine ⟨hzero, ?_⟩
    intro hc he
    rw [he, form] at hzero
    exact hc (by simpa [smul_eq_mul] using hzero)
  · intro M hM
    constructor
    · intro c u a v
      constructor
      · intro he
        subst M
        have hc : c ≠ 0 := by simpa [form, smul_eq_mul] using hM
        refine ⟨?_, ?_, ?_, ?_⟩ <;>
          simp [form, Matrix.det_fin_two, smul_eq_mul] <;> field_simp <;> ring
      · rintro ⟨rfl, rfl, rfl, rfl⟩
        rw [form]
        apply Matrix.ext
        intro i j
        fin_cases i <;> fin_cases j <;>
          simp [Matrix.det_fin_two, smul_eq_mul] <;> field_simp <;> ring
    · intro x y
      rw [form]
      apply Matrix.ext
      intro i j
      fin_cases i <;> fin_cases j <;>
        simp only [Matrix.mul_apply, Fin.sum_univ_two] <;>
        simp [nM, Matrix.det_fin_two, smul_eq_mul] <;> (try field_simp) <;> ring

private lemma diagAux {R : Type} [CommRing R] (x y z a b c d : R) (hxy : x*y = 1) :
    let k : Matrix (Fin 2) (Fin 2) R := Matrix.of ![![a,b], ![z*x*c,d]]
    let p : Matrix (Fin 2) (Fin 2) R := Matrix.of ![![x,0], ![0,1]]
    let q : Matrix (Fin 2) (Fin 2) R := Matrix.of ![![y,0], ![0,1]]
    p * k * q = Matrix.of ![![a,x*b], ![z*c,d]] ∧ (p * k * q).det = k.det := by
  intro k p q
  have ht : x*a*y = a := by rw [mul_right_comm, hxy, one_mul]
  have hl : z*x*c*y = z*c := by rw [mul_right_comm (z*x), mul_assoc z x y, hxy, mul_one]
  have hk : p * k * q = Matrix.of ![![a,x*b], ![z*c,d]] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [p, k, q, Matrix.mul_apply, Fin.sum_univ_two, ht, hl]
  refine ⟨hk, ?_⟩
  rw [hk]
  simp [k, Matrix.det_fin_two]
  <;> ring

private lemma diag : ∀ (R : Type) [CommRing R] (ϖ : Rˣ) (m j : ℕ) (a₀ b₀ c' d₀ : R),
  j ≤ m →
  let k : Matrix (Fin 2) (Fin 2) R := Matrix.of ![![a₀, b₀], ![(ϖ : R) ^ m * c', d₀]];
  let dPos : Matrix (Fin 2) (Fin 2) R := Matrix.of ![![(ϖ : R) ^ j, 0], ![0, 1]];
  let dNeg : Matrix (Fin 2) (Fin 2) R := Matrix.of ![![((ϖ⁻¹ : Rˣ) : R) ^ j, 0], ![0, 1]];
  dPos * k * dNeg =
    Matrix.of ![![a₀, (ϖ : R) ^ j * b₀], ![(ϖ : R) ^ (m - j) * c', d₀]] ∧
  (dPos * k * dNeg).det = k.det := by
  intro R _ ϖ m j a₀ b₀ c' d₀ hj
  have hp : (ϖ : R)^m = (ϖ : R)^(m-j) * (ϖ : R)^j := by
    rw [← pow_add, Nat.sub_add_cancel hj]
  have hxy : (ϖ : R)^j * ((ϖ⁻¹ : Rˣ) : R)^j = 1 := by
    rw [← mul_pow, Units.mul_inv, one_pow]
  rw [hp]
  exact diagAux _ _ ((ϖ : R)^(m-j)) a₀ b₀ c' d₀ hxy

private lemma lauStep (x y : ℂ) (h : x*y = 1) (m : ℕ) :
    (x+y) * (x^(m+1) - y^(m+1)) - (x^m - y^m) = x^(m+1+1) - y^(m+1+1) := by
  rw [pow_succ x (m+1), pow_succ y (m+1), pow_succ x m, pow_succ y m]
  linear_combination (x^m - y^m) * h

private lemma laurent (z : ℂ) (U : ℕ → ℂ) (hz : z ≠ 0) (h0 : U 0 = 1)
    (h1 : U 1 = z + z⁻¹) (hr : ∀ n : ℕ, U (n + 2) = (z + z⁻¹) * U (n + 1) - U n) :
    ∀ n : ℕ, (z - z⁻¹) * U n = z ^ (n + 1) - (z⁻¹) ^ (n + 1) := by
  intro n
  induction n using Nat.twoStepInduction with
  | zero => simp [h0]
  | one => rw [h1]; ring
  | more k ih0 ih1 =>
    rw [hr k, mul_sub, mul_left_comm (z-z⁻¹) (z+z⁻¹), ih1, ih0]
    exact lauStep z z⁻¹ (mul_inv_cancel₀ hz) (k+1)

private lemma oneStep (α : ℂ) :
    let W : ℤ → ℂ := fun l => if 0 ≤ l then α ^ l.toNat else 0
    ∀ l : ℤ, W l - α * W (l - 1) = if l = 0 then 1 else 0 := by
  intro W l
  rcases lt_trichotomy l 0 with hl|hl|hl
  · simp only [W, not_le.mpr hl, hl.ne, show ¬ 0 ≤ l-1 by omega, ite_false, mul_zero, sub_zero]
  · subst l
    norm_num [W]
  · have he : l.toNat = (l-1).toNat + 1 := by omega
    simp only [W, ite_eq_left hl.le, ite_eq_left (show 0 ≤ l-1 by omega), ite_eq_right hl.ne', he, pow_succ]
    ring

private lemma twoStep (q z : ℂ) (U : ℕ → ℂ) (h0 : U 0 = 1) (h1 : U 1 = z + z⁻¹)
    (hr : ∀ n : ℕ, U (n + 2) = (z + z⁻¹) * U (n + 1) - U n) :
    let W : ℤ → ℂ := fun l => if 0 ≤ l then (q⁻¹) ^ l.toNat * U l.toNat else 0
    ∀ l : ℤ, W l - q⁻¹ * (z + z⁻¹) * W (l - 1) + (q⁻¹)^2 * W (l - 2) =
      if l = 0 then 1 else 0 := by
  intro W l
  by_cases hn : l < 0
  · simp only [W, not_le.mpr hn, hn.ne, show ¬ 0 ≤ l-1 by omega, show ¬ 0 ≤ l-2 by omega,
      ite_false, mul_zero, sub_zero, add_zero]
  by_cases he : l = 0
  · subst l
    norm_num [W, h0]
  by_cases he' : l = 1
  · subst l
    norm_num [W, h0, h1]
  have ha : l.toNat = (l-2).toNat + 2 := by omega
  have hb : (l-1).toNat = (l-2).toNat + 1 := by omega
  simp only [W, ite_eq_left (show 0 ≤ l by omega), ite_eq_left (show 0 ≤ l-1 by omega),
    ite_eq_left (show 0 ≤ l-2 by omega), ite_eq_right he, ha, hb, hr]
  rw [pow_add, pow_add]
  ring

end
end BruP



theorem Conjectures.TwinPrimes.F31p1OpenBruhatBijectionAndKirillovTelescoping : ((∀ (K : Type) [Field K],
  let nM : K → Matrix (Fin 2) (Fin 2) K := fun u => Matrix.of ![![1, u], ![0, 1]];
  let aM : K → Matrix (Fin 2) (Fin 2) K := fun a => Matrix.of ![![a, 0], ![0, 1]];
  let wM : Matrix (Fin 2) (Fin 2) K := Matrix.of ![![0, -1], ![1, 0]];
  let bM : K → K → K → Matrix (Fin 2) (Fin 2) K := fun u₁ a u₂ => nM u₁ * aM a * wM * nM u₂;
  (∀ u₁ a u₂ : K,
    bM u₁ a u₂ = Matrix.of ![![u₁, u₁ * u₂ - a], ![1, u₂]] ∧
    (bM u₁ a u₂).det = a) ∧
  (∀ (M : Matrix (Fin 2) (Fin 2) K) (x₁ x₂ c u₁ a u₂ : K),
    M 1 0 = 0 →
    (nM (-x₁) * M * nM x₂) 1 0 = 0 ∧
    (c ≠ 0 → nM (-x₁) * M * nM x₂ ≠ c • bM u₁ a u₂)) ∧
  (∀ (M : Matrix (Fin 2) (Fin 2) K),
    M 1 0 ≠ 0 →
    (∀ c u₁ a u₂ : K,
      M = c • bM u₁ a u₂ ↔
        c = M 1 0 ∧ u₁ = M 0 0 / M 1 0 ∧ a = M.det / (M 1 0) ^ 2 ∧ u₂ = M 1 1 / M 1 0) ∧
    (∀ x₁ x₂ : K,
      nM (-x₁) * M * nM x₂ =
        (M 1 0) • bM (M 0 0 / M 1 0 - x₁) (M.det / (M 1 0) ^ 2) (M 1 1 / M 1 0 + x₂)))) ∧
(∀ (R : Type) [CommRing R] (ϖ : Rˣ) (m j : ℕ) (a₀ b₀ c' d₀ : R),
  j ≤ m →
  let k : Matrix (Fin 2) (Fin 2) R := Matrix.of ![![a₀, b₀], ![(ϖ : R) ^ m * c', d₀]];
  let dPos : Matrix (Fin 2) (Fin 2) R := Matrix.of ![![(ϖ : R) ^ j, 0], ![0, 1]];
  let dNeg : Matrix (Fin 2) (Fin 2) R := Matrix.of ![![((ϖ⁻¹ : Rˣ) : R) ^ j, 0], ![0, 1]];
  dPos * k * dNeg =
    Matrix.of ![![a₀, (ϖ : R) ^ j * b₀], ![(ϖ : R) ^ (m - j) * c', d₀]] ∧
  (dPos * k * dNeg).det = k.det) ∧
((∀ (α : ℂ),
    let W₁ : ℤ → ℂ := fun l => if 0 ≤ l then α ^ l.toNat else 0;
    ∀ l : ℤ, W₁ l - α * W₁ (l - 1) = if l = 0 then 1 else 0) ∧
 (∀ (q_half z : ℂ) (U : ℕ → ℂ),
    q_half ≠ 0 → z ≠ 0 →
    U 0 = 1 → U 1 = z + z⁻¹ →
    (∀ n : ℕ, U (n + 2) = (z + z⁻¹) * U (n + 1) - U n) →
    (∀ n : ℕ, (z - z⁻¹) * U n = z ^ (n + 1) - (z⁻¹) ^ (n + 1)) ∧
    (let W₀ : ℤ → ℂ := fun l => if 0 ≤ l then (q_half⁻¹) ^ l.toNat * U l.toNat else 0;
     ∀ l : ℤ,
       W₀ l - q_half⁻¹ * (z + z⁻¹) * W₀ (l - 1) + (q_half⁻¹) ^ 2 * W₀ (l - 2) =
         if l = 0 then 1 else 0)))) := by
  refine ⟨BruP.bruhat, BruP.diag, BruP.oneStep, ?_⟩
  intro q z U _ hz h0 h1 hr
  exact ⟨BruP.laurent z U hz h0 h1 hr, BruP.twoStep q z U h0 h1 hr⟩
