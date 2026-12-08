import Mathlib

open Filter Finset
open scoped BigOperators Topology

namespace KcOmegaEuler

private noncomputable def c2Term (p : ℕ) : ℝ :=
  if Nat.Prime p ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1

private noncomputable def twoTerm (p : ℕ) : ℝ :=
  if p = 2 then 2 else 1

private noncomputable def finTerm (b : ℤ) (p : ℕ) : ℝ :=
  if p ∈ (Int.natAbs b).primeFactors.filter (fun q => 2 < q) then
    ((p : ℝ) - 1) / ((p : ℝ) - 2)
  else 1

private noncomputable def sbTerm (b : ℤ) (p : ℕ) : ℝ :=
  twoTerm p * c2Term p * finTerm b p

private noncomputable def g1Term (b : ℤ) (p : ℕ) : ℝ :=
  if Nat.Prime p then
    (1 - 1 / (p : ℝ)) * (if p = 2 then 1 else if (p : ℤ) ∣ b then 1 else ((p : ℝ) - 1) / ((p : ℝ) - 2))
  else 1

private noncomputable def g2Term (b : ℤ) (p : ℕ) : ℝ :=
  if Nat.Prime p then
    (1 - 1 / (p : ℝ)) * (if p = 2 then (if Even b then 1 else 1 / 2)
      else if (p : ℤ) ∣ b then 1 else 1 + ((p : ℝ) - 1) / (((p : ℝ) - 2) * (p : ℝ)))
  else 1

private noncomputable def rhs2Term (b : ℤ) (p : ℕ) : ℝ :=
  if Nat.Prime p ∧ ¬ ((p : ℤ) ∣ b) then 1 - 1 / ((p : ℝ) * ((p : ℝ) - 1)) else 1

private lemma mem_odd_primeFactors_iff {b : ℤ} (hb : b ≠ 0) {p : ℕ} (hp : Nat.Prime p) (hp2 : 2 < p) :
    p ∈ (Int.natAbs b).primeFactors.filter (fun q => 2 < q) ↔ (p : ℤ) ∣ b := by
  rw [Finset.mem_filter, Nat.mem_primeFactors]
  constructor
  · rintro ⟨⟨_, hdvd, _⟩, _⟩
    exact Int.ofNat_dvd_left.mpr hdvd
  · intro hdvd
    exact ⟨⟨hp, Int.ofNat_dvd_left.mp hdvd, Int.natAbs_ne_zero.mpr hb⟩, hp2⟩

private lemma c2Term_pos (p : ℕ) : 0 < c2Term p := by
  unfold c2Term
  split_ifs with h
  · have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show 3 ≤ p by omega)
    have h1 : (2 : ℝ) ≤ (p : ℝ) - 1 := by linarith
    have hsq : (4 : ℝ) ≤ ((p : ℝ) - 1) ^ 2 := by nlinarith
    have hdiv : 1 / ((p : ℝ) - 1) ^ 2 ≤ 1 / 4 :=
      one_div_le_one_div_of_le (by norm_num) hsq
    linarith
  · norm_num

private lemma finTerm_pos (b : ℤ) (p : ℕ) : 0 < finTerm b p := by
  unfold finTerm
  split_ifs with h
  · have hp2 : 2 < p := (Finset.mem_filter.mp h).2
    have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show 3 ≤ p by omega)
    have h1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
    have h2 : (0 : ℝ) < (p : ℝ) - 2 := by linarith
    positivity
  · norm_num

private lemma twoTerm_pos (p : ℕ) : 0 < twoTerm p := by
  unfold twoTerm
  split_ifs <;> norm_num

private lemma sbTerm_pos (b : ℤ) (p : ℕ) : 0 < sbTerm b p :=
  mul_pos (mul_pos (twoTerm_pos p) (c2Term_pos p)) (finTerm_pos b p)

private lemma rhs2Term_pos (b : ℤ) (p : ℕ) : 0 < rhs2Term b p := by
  unfold rhs2Term
  split_ifs with h
  · have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast h.1.two_le
    have h1 : (2 : ℝ) ≤ (p : ℝ) * ((p : ℝ) - 1) := by nlinarith
    have hdiv : 1 / ((p : ℝ) * ((p : ℝ) - 1)) ≤ 1 / 2 :=
      one_div_le_one_div_of_le (by norm_num) h1
    linarith
  · norm_num

private lemma summable_log_c2Term : Summable (fun p : ℕ => Real.log (c2Term p)) := by
  have h1 : Summable (fun p : ℕ => (1 : ℝ) / (p : ℝ) ^ 2) :=
    Real.summable_one_div_nat_pow.mpr (by norm_num)
  have hsum : Summable (fun p : ℕ => (8 : ℝ) * ((1 : ℝ) / (p : ℝ) ^ 2)) := h1.mul_left 8
  refine Summable.of_norm_bounded_eventually hsum ?_
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [eventually_ge_atTop 3] with p hp3
  rw [Real.norm_eq_abs]
  unfold c2Term
  by_cases hp : Nat.Prime p
  · have hp2 : 2 < p := by omega
    simp only [hp, hp2, and_self, ↓reduceIte]
    have hpR : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp3
    have hsub : (0 : ℝ) < (p : ℝ) - 1 := by linarith
    have hsq : (4 : ℝ) ≤ ((p : ℝ) - 1) ^ 2 := by nlinarith
    have hval_pos : 0 < 1 - 1 / ((p : ℝ) - 1) ^ 2 := by
      have : 1 / ((p : ℝ) - 1) ^ 2 ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) hsq
      linarith
    have hval_le : 1 - 1 / ((p : ℝ) - 1) ^ 2 ≤ 1 := by
      have : 0 ≤ 1 / ((p : ℝ) - 1) ^ 2 := by positivity
      linarith
    rw [abs_of_nonpos (Real.log_nonpos hval_pos.le hval_le)]
    have hlog := Real.one_sub_inv_le_log_of_pos hval_pos
    have hinv : (1 - 1 / ((p : ℝ) - 1) ^ 2)⁻¹ - 1 = 1 / (((p : ℝ) - 1) ^ 2 - 1) := by
      have hden : ((p : ℝ) - 1) ^ 2 - 1 ≠ 0 := by nlinarith
      have hne : (1 : ℝ) - 1 / ((p : ℝ) - 1) ^ 2 ≠ 0 := hval_pos.ne'
      field_simp [hsub.ne', hden, hne]
      ring
    have hbd : 1 / (((p : ℝ) - 1) ^ 2 - 1) ≤ (8 : ℝ) * ((1 : ℝ) / (p : ℝ) ^ 2) := by
      rw [mul_one_div, div_le_div_iff₀ (by nlinarith) (by positivity)]
      nlinarith
    linarith
  · simp only [hp, false_and, ↓reduceIte, Real.log_one, abs_zero]
    positivity

private lemma multipliable_c2Term : Multipliable c2Term := by
  have h : HasProd (fun p : ℕ => Real.exp (Real.log (c2Term p)))
      (Real.exp (∑' p : ℕ, Real.log (c2Term p))) := summable_log_c2Term.hasSum.rexp
  have heq : (fun p : ℕ => Real.exp (Real.log (c2Term p))) = c2Term := by
    ext p; exact Real.exp_log (c2Term_pos p)
  rw [heq] at h
  exact h.multipliable

private lemma summable_log_rhs2Term (b : ℤ) : Summable (fun p : ℕ => Real.log (rhs2Term b p)) := by
  have h1 : Summable (fun p : ℕ => (1 : ℝ) / (p : ℝ) ^ 2) :=
    Real.summable_one_div_nat_pow.mpr (by norm_num)
  have hsum : Summable (fun p : ℕ => (8 : ℝ) * ((1 : ℝ) / (p : ℝ) ^ 2)) := h1.mul_left 8
  refine Summable.of_norm_bounded_eventually hsum ?_
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [eventually_ge_atTop 3] with p hp3
  rw [Real.norm_eq_abs]
  unfold rhs2Term
  by_cases h : Nat.Prime p ∧ ¬ ((p : ℤ) ∣ b)
  · simp only [h.1, h.2, not_false_eq_true, and_self, ↓reduceIte]
    have hpR : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp3
    have hprod : (6 : ℝ) ≤ (p : ℝ) * ((p : ℝ) - 1) := by nlinarith
    have hval_pos : 0 < 1 - 1 / ((p : ℝ) * ((p : ℝ) - 1)) := by
      have : 1 / ((p : ℝ) * ((p : ℝ) - 1)) ≤ 1 / 6 := one_div_le_one_div_of_le (by norm_num) hprod
      linarith
    have hval_le : 1 - 1 / ((p : ℝ) * ((p : ℝ) - 1)) ≤ 1 := by
      have : 0 ≤ 1 / ((p : ℝ) * ((p : ℝ) - 1)) := by positivity
      linarith
    rw [abs_of_nonpos (Real.log_nonpos hval_pos.le hval_le)]
    have hlog := Real.one_sub_inv_le_log_of_pos hval_pos
    have hinv : (1 - 1 / ((p : ℝ) * ((p : ℝ) - 1)))⁻¹ - 1 = 1 / ((p : ℝ) * ((p : ℝ) - 1) - 1) := by
      have hden1 : (p : ℝ) * ((p : ℝ) - 1) ≠ 0 := by nlinarith
      have hden2 : (p : ℝ) * ((p : ℝ) - 1) - 1 ≠ 0 := by nlinarith
      have hsub1 : (1 : ℝ) - 1 / ((p : ℝ) * ((p : ℝ) - 1)) =
          ((p : ℝ) * ((p : ℝ) - 1) - 1) / ((p : ℝ) * ((p : ℝ) - 1)) := by
        have hp0 : (p : ℝ) ≠ 0 := by linarith
        have hp1 : (p : ℝ) - 1 ≠ 0 := by linarith
        field_simp [hp0, hp1]
      rw [hsub1, inv_div]
      field_simp [hden2]
      ring
    have hbd : 1 / ((p : ℝ) * ((p : ℝ) - 1) - 1) ≤ (8 : ℝ) * ((1 : ℝ) / (p : ℝ) ^ 2) := by
      rw [mul_one_div, div_le_div_iff₀ (by nlinarith) (by positivity)]
      nlinarith
    linarith
  · simp only [h, ↓reduceIte, Real.log_one, abs_zero]
    positivity

private lemma multipliable_rhs2Term (b : ℤ) : Multipliable (rhs2Term b) := by
  have h : HasProd (fun p : ℕ => Real.exp (Real.log (rhs2Term b p)))
      (Real.exp (∑' p : ℕ, Real.log (rhs2Term b p))) := (summable_log_rhs2Term b).hasSum.rexp
  have heq : (fun p : ℕ => Real.exp (Real.log (rhs2Term b p))) = rhs2Term b := by
    ext p; exact Real.exp_log (rhs2Term_pos b p)
  rw [heq] at h
  exact h.multipliable

private lemma hasProd_twoTerm : HasProd twoTerm 2 := by
  have h := hasProd_ite_eq (2 : ℕ) (2 : ℝ)
  convert h using 1
  ext p
  unfold twoTerm
  by_cases hp : p = 2 <;> simp [hp]

private lemma hasProd_finTerm (b : ℤ) :
    HasProd (finTerm b)
      (∏ p ∈ (Int.natAbs b).primeFactors.filter (fun q => 2 < q), ((p : ℝ) - 1) / ((p : ℝ) - 2)) := by
  have h1 : HasProd (finTerm b)
      (∏ p ∈ (Int.natAbs b).primeFactors.filter (fun q => 2 < q), finTerm b p) := by
    refine hasProd_prod_of_ne_finset_one ?_
    intro p hp
    unfold finTerm
    simp [hp]
  have h2 : (∏ p ∈ (Int.natAbs b).primeFactors.filter (fun q => 2 < q), finTerm b p) =
      ∏ p ∈ (Int.natAbs b).primeFactors.filter (fun q => 2 < q), ((p : ℝ) - 1) / ((p : ℝ) - 2) := by
    apply Finset.prod_congr rfl
    intro p hp
    unfold finTerm
    simp [hp]
  rw [h2] at h1
  exact h1

private lemma hasProd_sbTerm (b : ℤ) :
    HasProd (sbTerm b)
      (2 * (∏' p : ℕ, c2Term p) *
        ∏ p ∈ (Int.natAbs b).primeFactors.filter (fun q => 2 < q), ((p : ℝ) - 1) / ((p : ℝ) - 2)) :=
  (hasProd_twoTerm.mul multipliable_c2Term.hasProd).mul (hasProd_finTerm b)

private lemma sbTerm_mul_g1Term {b : ℤ} (hb : b ≠ 0) (p : ℕ) :
    sbTerm b p * g1Term b p = 1 := by
  unfold sbTerm twoTerm c2Term finTerm g1Term
  by_cases hp : Nat.Prime p
  · by_cases hp2 : p = 2
    · subst hp2
      simp [Nat.prime_two]
      norm_num
    · have hgt2 : 2 < p := lt_of_le_of_ne hp.two_le (Ne.symm hp2)
      have hpR : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show 3 ≤ p by omega)
      have h0 : (p : ℝ) ≠ 0 := by linarith
      have h1 : (p : ℝ) - 1 ≠ 0 := by linarith
      have h2 : (p : ℝ) - 2 ≠ 0 := by linarith
      have hmem := mem_odd_primeFactors_iff hb hp hgt2
      by_cases hdvd : (p : ℤ) ∣ b
      · have hm : p ∈ (Int.natAbs b).primeFactors.filter (fun q => 2 < q) := hmem.mpr hdvd
        simp only [hp, hp2, hgt2, hdvd, hm, and_self, ↓reduceIte]
        field_simp [h0, h1, h2]
        ring
      · have hm : p ∉ (Int.natAbs b).primeFactors.filter (fun q => 2 < q) := fun h => hdvd (hmem.mp h)
        simp only [hp, hp2, hgt2, hdvd, hm, and_self, ↓reduceIte]
        field_simp [h0, h1, h2]
        ring
  · have hne2 : p ≠ 2 := fun h => hp (h ▸ Nat.prime_two)
    have hnm : p ∉ (Int.natAbs b).primeFactors.filter (fun q => 2 < q) := by
      intro h
      exact hp (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp h).1)
    simp [hp, hne2, hnm]

private lemma sbTerm_mul_g2Term {b : ℤ} (hb : b ≠ 0) (p : ℕ) :
    sbTerm b p * g2Term b p = rhs2Term b p := by
  unfold sbTerm twoTerm c2Term finTerm g2Term rhs2Term
  by_cases hp : Nat.Prime p
  · by_cases hp2 : p = 2
    · subst hp2
      have heven_iff : Even b ↔ (2 : ℤ) ∣ b := even_iff_two_dvd
      by_cases hev : Even b
      · have hd : (2 : ℤ) ∣ b := heven_iff.mp hev
        simp [Nat.prime_two, hev, hd]
        norm_num
      · have hd : ¬ ((2 : ℤ) ∣ b) := fun h => hev (heven_iff.mpr h)
        simp [Nat.prime_two, hev, hd]
        norm_num
    · have hgt2 : 2 < p := lt_of_le_of_ne hp.two_le (Ne.symm hp2)
      have hpR : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show 3 ≤ p by omega)
      have h0 : (p : ℝ) ≠ 0 := by linarith
      have h1 : (p : ℝ) - 1 ≠ 0 := by linarith
      have h2 : (p : ℝ) - 2 ≠ 0 := by linarith
      have hmem := mem_odd_primeFactors_iff hb hp hgt2
      by_cases hdvd : (p : ℤ) ∣ b
      · have hm : p ∈ (Int.natAbs b).primeFactors.filter (fun q => 2 < q) := hmem.mpr hdvd
        simp only [hp, hp2, hgt2, hdvd, hm, and_self, not_true_eq_false, and_false, ↓reduceIte]
        field_simp [h0, h1, h2]
        ring
      · have hm : p ∉ (Int.natAbs b).primeFactors.filter (fun q => 2 < q) := fun h => hdvd (hmem.mp h)
        simp only [hp, hp2, hgt2, hdvd, hm, and_self, not_false_eq_true, ↓reduceIte]
        field_simp [h0, h1, h2]
        ring
  · have hne2 : p ≠ 2 := fun h => hp (h ▸ Nat.prime_two)
    have hnm : p ∉ (Int.natAbs b).primeFactors.filter (fun q => 2 < q) := by
      intro h
      exact hp (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp h).1)
    simp [hp, hne2, hnm]

private lemma sbTerm_tprod_ne_zero (b : ℤ) :
    (2 * (∏' p : ℕ, c2Term p) *
      ∏ p ∈ (Int.natAbs b).primeFactors.filter (fun q => 2 < q), ((p : ℝ) - 1) / ((p : ℝ) - 2)) ≠ 0 := by
  have hc2 : 0 < ∏' p : ℕ, c2Term p := by
    have h : HasProd (fun p : ℕ => Real.exp (Real.log (c2Term p)))
        (Real.exp (∑' p : ℕ, Real.log (c2Term p))) := summable_log_c2Term.hasSum.rexp
    have heq : (fun p : ℕ => Real.exp (Real.log (c2Term p))) = c2Term := by
      ext p; exact Real.exp_log (c2Term_pos p)
    rw [heq] at h
    rw [h.tprod_eq]
    exact Real.exp_pos _
  have hfin : 0 < ∏ p ∈ (Int.natAbs b).primeFactors.filter (fun q => 2 < q),
      ((p : ℝ) - 1) / ((p : ℝ) - 2) := by
    apply Finset.prod_pos
    intro p hp
    have hp2 : 2 < p := (Finset.mem_filter.mp hp).2
    have hpR : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show 3 ≤ p by omega)
    have h1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
    have h2 : (0 : ℝ) < (p : ℝ) - 2 := by linarith
    positivity
  positivity

end KcOmegaEuler

open KcOmegaEuler in
theorem Conjectures.Goldbach.KcOmegaEulerValue : (by
  classical
  exact
    let C₂ : ℝ := ∏' p : ℕ, if Nat.Prime p ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1
    let Sb : ℤ → ℝ := fun b =>
      2 * C₂ * ∏ p ∈ (Int.natAbs b).primeFactors.filter (fun p => 2 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2)
    ∀ b : ℤ, b ≠ 0 →
      Sb b * (∏' p : ℕ, if Nat.Prime p then (1 - 1 / (p : ℝ)) * (if p = 2 then 1 else if (p : ℤ) ∣ b then 1 else ((p : ℝ) - 1) / ((p : ℝ) - 2)) else 1) = 1 ∧
      Sb b * (∏' p : ℕ, if Nat.Prime p then (1 - 1 / (p : ℝ)) * (if p = 2 then (if Even b then 1 else 1 / 2) else if (p : ℤ) ∣ b then 1 else 1 + ((p : ℝ) - 1) / (((p : ℝ) - 2) * (p : ℝ))) else 1) =
        ∏' p : ℕ, if Nat.Prime p ∧ ¬ ((p : ℤ) ∣ b) then 1 - 1 / ((p : ℝ) * ((p : ℝ) - 1)) else 1) := by
  classical
  intro C₂ Sb b hb
  set Sval : ℝ :=
    2 * (∏' p : ℕ, c2Term p) *
      ∏ p ∈ (Int.natAbs b).primeFactors.filter (fun q => 2 < q), ((p : ℝ) - 1) / ((p : ℝ) - 2)
  have hS_ne : Sval ≠ 0 := sbTerm_tprod_ne_zero b
  have hSb : HasProd (sbTerm b) Sval := hasProd_sbTerm b
  have hSb_inv : HasProd (fun p => (sbTerm b p)⁻¹) Sval⁻¹ := hSb.inv₀ hS_ne
  constructor
  · change Sval * (∏' p : ℕ, g1Term b p) = 1
    have hg1_eq : g1Term b = fun p => (sbTerm b p)⁻¹ := by
      ext p
      have hmul := sbTerm_mul_g1Term hb p
      have hpos := (sbTerm_pos b p).ne'
      exact eq_inv_of_mul_eq_one_right hmul
    rw [hg1_eq, hSb_inv.tprod_eq, mul_inv_cancel₀ hS_ne]
  · change Sval * (∏' p : ℕ, g2Term b p) = ∏' p : ℕ, rhs2Term b p
    have hg2_eq : g2Term b = fun p => rhs2Term b p * (sbTerm b p)⁻¹ := by
      ext p
      have hmul := sbTerm_mul_g2Term hb p
      have hpos := (sbTerm_pos b p).ne'
      calc g2Term b p = (sbTerm b p * g2Term b p) * (sbTerm b p)⁻¹ := by
            rw [mul_comm (sbTerm b p), mul_assoc, mul_inv_cancel₀ hpos, mul_one]
        _ = rhs2Term b p * (sbTerm b p)⁻¹ := by rw [hmul]
    have hprod2 : HasProd (g2Term b) ((∏' p : ℕ, rhs2Term b p) * Sval⁻¹) := by
      rw [hg2_eq]
      exact (multipliable_rhs2Term b).hasProd.mul hSb_inv
    rw [hprod2.tprod_eq]
    field_simp [hS_ne]
