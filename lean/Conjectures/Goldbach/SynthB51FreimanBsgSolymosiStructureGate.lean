import Mathlib

namespace Conjectures.Goldbach.SynthB51FreimanBsgSolymosiStructureGateAux

theorem bsg (A A' S' P' P c1 c2 K L : ℝ) (hA : 0 < A) (hA' : 0 < A') (hS' : 0 < S')
    (hP' : 0 < P') (hP : 0 < P) (hc1 : 0 < c1) (hc2 : 0 < c2) (hK : 0 < K) (hL : 1 ≤ L)
    (h1 : (c1 / K) * A ≤ A') (h2 : S' ≤ (c2 * K ^ (4 : ℕ)) * A')
    (h3 : (A') ^ (4 : ℕ) / (4 * L) ≤ (S') ^ (2 : ℕ) * P') (h4 : P' ≤ P) :
    (c1 ^ (2 : ℕ) / (4 * c2 ^ (2 : ℕ) * K ^ (10 : ℕ) * L)) * A ^ (2 : ℕ) ≤ P ∧
      ((4 * c2 ^ (2 : ℕ) * K ^ (10 : ℕ) * L / c1 ^ (2 : ℕ)) ^ (2 : ℕ) < A → A ^ ((3 : ℝ) / 2) < P) := by
  have hL0 : 0 < L := by linarith
  have a1 : c1 * A ≤ K * A' := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hK] at h1
    linarith
  have a1sq : (c1 * A) ^ 2 ≤ (K * A') ^ 2 := pow_le_pow_left₀ (by positivity) a1 2
  have a2sq : S' ^ 2 ≤ (c2 * K ^ 4 * A') ^ 2 := pow_le_pow_left₀ hS'.le h2 2
  have a3 : A' ^ 4 ≤ S' ^ 2 * P' * (4 * L) := by
    rw [div_le_iff₀ (by positivity)] at h3
    exact h3
  have a4 : A' ^ 4 ≤ (c2 * K ^ 4 * A') ^ 2 * P' * (4 * L) := by
    have h5 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right a2sq hP'.le)
      (by positivity : (0 : ℝ) ≤ 4 * L)
    linarith
  have a5 : A' ^ 2 ≤ c2 ^ 2 * K ^ 8 * P' * (4 * L) := by
    have e1 : A' ^ 4 = A' ^ 2 * A' ^ 2 := by ring
    have e2 : (c2 * K ^ 4 * A') ^ 2 * P' * (4 * L) = A' ^ 2 * (c2 ^ 2 * K ^ 8 * P' * (4 * L)) := by ring
    rw [e1, e2] at a4
    exact le_of_mul_le_mul_left a4 (by positivity)
  have a7 : (c1 * A) ^ 2 ≤ (4 * c2 ^ 2 * K ^ 10 * L) * P := by
    calc (c1 * A) ^ 2 ≤ (K * A') ^ 2 := a1sq
      _ = K ^ 2 * A' ^ 2 := by ring
      _ ≤ K ^ 2 * (c2 ^ 2 * K ^ 8 * P' * (4 * L)) := mul_le_mul_of_nonneg_left a5 (by positivity)
      _ = (4 * c2 ^ 2 * K ^ 10 * L) * P' := by ring
      _ ≤ (4 * c2 ^ 2 * K ^ 10 * L) * P := mul_le_mul_of_nonneg_left h4 (by positivity)
  have hD : 0 < 4 * c2 ^ 2 * K ^ 10 * L := by positivity
  generalize 4 * c2 ^ 2 * K ^ 10 * L = D at a7 hD ⊢
  refine ⟨?_, ?_⟩
  · rw [div_mul_eq_mul_div, div_le_iff₀ hD]
    have e : c1 ^ 2 * A ^ 2 = (c1 * A) ^ 2 := by ring
    rw [e]
    linarith
  · intro hlt
    have hsA : 0 < Real.sqrt A := Real.sqrt_pos.mpr hA
    have hsq : Real.sqrt A * Real.sqrt A = A := Real.mul_self_sqrt hA.le
    have hB : D / c1 ^ 2 < Real.sqrt A := (Real.lt_sqrt (by positivity)).mpr hlt
    rw [div_lt_iff₀ (by positivity)] at hB
    have e32 : A ^ ((3 : ℝ) / 2) = A * Real.sqrt A := by
      have e0 : (3 : ℝ) / 2 = 1 + 1 / 2 := by norm_num
      rw [e0, Real.rpow_add hA, Real.rpow_one, ← Real.sqrt_eq_rpow]
    rw [e32]
    have h8 : A * Real.sqrt A * D < A * Real.sqrt A * (Real.sqrt A * c1 ^ 2) :=
      mul_lt_mul_of_pos_left hB (by positivity)
    have h9 : A * Real.sqrt A * (Real.sqrt A * c1 ^ 2) = (c1 * A) ^ 2 := by
      have e3 : A * Real.sqrt A * (Real.sqrt A * c1 ^ 2) = A * (Real.sqrt A * Real.sqrt A) * c1 ^ 2 := by ring
      rw [e3, hsq]
      ring
    have h10 : A * Real.sqrt A * D < P * D := by linarith
    exact lt_of_mul_lt_mul_right h10 hD.le

end Conjectures.Goldbach.SynthB51FreimanBsgSolymosiStructureGateAux

theorem Conjectures.Goldbach.SynthB51FreimanBsgSolymosiStructureGate : (letI := Classical.propDecidable;
∀ {α : Type} (a s : ℕ) (S : Finset α) (r : α → ℝ) (A' S' P' P c1 c2 L : ℝ),
  3 ≤ a → 2 * a - 1 ≤ s → s ≤ 3 * a - 4 →
  S.card = s → S.sum r = ((a : ℝ) ^ (2 : ℕ)) →
  0 < A' → 0 < S' → 0 < P' → 0 < P → 0 < c1 → 0 < c2 → 1 ≤ L →
  let A : ℝ := (a : ℝ)
  let K : ℝ := (s : ℝ) / (a : ℝ)
  let E : ℝ := S.sum (fun x => (r x) ^ (2 : ℕ))
  (c1 / K) * A ≤ A' → S' ≤ (c2 * K ^ (4 : ℕ)) * A' →
  (A') ^ (4 : ℕ) / (4 * L) ≤ (S') ^ (2 : ℕ) * P' → P' ≤ P →
  (A ^ (4 : ℕ) / (s : ℝ) ≤ E) ∧
  (A ^ (3 : ℕ) / 3 < E) ∧
  (1 < K ∧ K < 3) ∧
  ((c1 ^ (2 : ℕ) / (4 * c2 ^ (2 : ℕ) * K ^ (10 : ℕ) * L)) * A ^ (2 : ℕ) ≤ P)) := by
  intro α a s S r A' S' P' P c1 c2 L ha hs1 hs2 hcard hsum hA' hS' hP' hP hc1 hc2 hL A K E h1 h2 h3 h4
  have ha0 : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (by omega : 0 < a)
  have hs0 : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (by omega : 0 < s)
  have hsa : (a : ℝ) < (s : ℝ) := by exact_mod_cast (by omega : a < s)
  have hs3 : (s : ℝ) < 3 * (a : ℝ) := by exact_mod_cast (by omega : s < 3 * a)
  have hcs : ((a : ℝ) ^ (2 : ℕ)) ^ 2 ≤ (s : ℝ) * S.sum (fun x => (r x) ^ (2 : ℕ)) := by
    have h := sq_sum_le_card_mul_sum_sq (s := S) (f := r)
    rw [hsum, hcard] at h
    exact h
  have hE1 : (a : ℝ) ^ (4 : ℕ) / (s : ℝ) ≤ S.sum (fun x => (r x) ^ (2 : ℕ)) := by
    rw [div_le_iff₀ hs0]
    have e : (a : ℝ) ^ (4 : ℕ) = ((a : ℝ) ^ (2 : ℕ)) ^ 2 := by ring
    rw [e]
    linarith [mul_comm (s : ℝ) (S.sum (fun x => (r x) ^ (2 : ℕ)))]
  have hE2 : (a : ℝ) ^ (3 : ℕ) / 3 < S.sum (fun x => (r x) ^ (2 : ℕ)) := by
    refine lt_of_lt_of_le ?_ hE1
    rw [div_lt_div_iff₀ (by norm_num) hs0]
    have h5 := mul_lt_mul_of_pos_left hs3 (by positivity : (0 : ℝ) < (a : ℝ) ^ (3 : ℕ))
    have e : (a : ℝ) ^ (3 : ℕ) * (3 * (a : ℝ)) = (a : ℝ) ^ (4 : ℕ) * 3 := by ring
    linarith
  have hK1 : 1 < (s : ℝ) / (a : ℝ) := by
    rw [lt_div_iff₀ ha0]
    linarith
  have hK2 : (s : ℝ) / (a : ℝ) < 3 := by
    rw [div_lt_iff₀ ha0]
    linarith
  exact ⟨hE1, hE2, ⟨hK1, hK2⟩,
    (Conjectures.Goldbach.SynthB51FreimanBsgSolymosiStructureGateAux.bsg (a : ℝ) A' S' P' P c1 c2 ((s : ℝ) / (a : ℝ)) L ha0 hA' hS' hP' hP hc1 hc2
      (div_pos hs0 ha0) hL h1 h2 h3 h4).1⟩
