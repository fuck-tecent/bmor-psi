import Mathlib

/-!
Independent helpers for the refutation of Jacobson's conjecture
following Jason Fang and Jason Bell, arXiv:2612.17947.

1. Linear independence of 1, sqrt(2), sqrt(3) over Z.
2. Homogeneous Koszul exactness for W_j = X_j - lam_j * Y in C[Y, X_1, X_2, X_3].
-/

namespace JacobsonRefute.Helpers

/-- The three shift parameters a_1 = 1, a_2 = sqrt(2), a_3 = sqrt(3) in R. -/
noncomputable def aReal : Fin 3 → ℝ
  | 0 => 1
  | 1 => Real.sqrt 2
  | 2 => Real.sqrt 3

/-- The three shift parameters in C. -/
noncomputable def aVal (j : Fin 3) : ℂ := (aReal j : ℂ)

private lemma nat_sq_ne_three_mul_sq : ∀ n a b : ℕ, b ≤ n → b ≠ 0 → a ^ 2 ≠ 3 * b ^ 2 := by
  intro n
  induction n with
  | zero =>
    intro a b hb hb0
    exact False.elim (hb0 (Nat.le_zero.mp hb))
  | succ n ih =>
    intro a b hb hb0 heq
    have h3a : 3 ∣ a ^ 2 := ⟨b ^ 2, heq⟩
    have ha : 3 ∣ a := Nat.prime_three.dvd_of_dvd_pow h3a
    rcases ha with ⟨a', rfl⟩
    have hb2 : b ^ 2 = 3 * a' ^ 2 := by nlinarith
    have h3b : 3 ∣ b := Nat.prime_three.dvd_of_dvd_pow ⟨a' ^ 2, hb2⟩
    rcases h3b with ⟨b', rfl⟩
    have hb'0 : b' ≠ 0 := by omega
    have hb'le : b' ≤ n := by omega
    have hfin : a' ^ 2 = 3 * b' ^ 2 := by nlinarith
    exact ih a' b' hb'le hb'0 hfin

private lemma nat_two_sq_ne_three_sq : ∀ n a b : ℕ, b ≤ n → b ≠ 0 → 2 * a ^ 2 ≠ 3 * b ^ 2 := by
  intro n
  induction n with
  | zero =>
    intro a b hb hb0
    exact False.elim (hb0 (Nat.le_zero.mp hb))
  | succ n ih =>
    intro a b hb hb0 heq
    have h3 : 3 ∣ 2 * a ^ 2 := ⟨b ^ 2, heq⟩
    have h3a2 : 3 ∣ a ^ 2 := by
      rcases Nat.prime_three.dvd_mul.mp h3 with h32 | h3a2
      · omega
      · exact h3a2
    have ha : 3 ∣ a := Nat.prime_three.dvd_of_dvd_pow h3a2
    rcases ha with ⟨a', rfl⟩
    have hb2 : b ^ 2 = 3 * (2 * a' ^ 2) := by nlinarith
    have h3b : 3 ∣ b := Nat.prime_three.dvd_of_dvd_pow ⟨2 * a' ^ 2, hb2⟩
    rcases h3b with ⟨b', rfl⟩
    have hb'0 : b' ≠ 0 := by omega
    have hb'le : b' ≤ n := by omega
    have hfin : 2 * a' ^ 2 = 3 * b' ^ 2 := by nlinarith
    exact ih a' b' hb'le hb'0 hfin

private lemma not_sq_eq_three_mul_sq (p r : ℤ) (hr : r ≠ 0) : p ^ 2 ≠ 3 * r ^ 2 := by
  intro h
  have hcast : ((p.natAbs ^ 2 : ℕ) : ℤ) = p ^ 2 := by
    rw [Nat.cast_pow, Int.natAbs_sq]
  have hrcast : ((r.natAbs ^ 2 : ℕ) : ℤ) = r ^ 2 := by
    rw [Nat.cast_pow, Int.natAbs_sq]
  have hne : r.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hr
  have hnat_eq : p.natAbs ^ 2 = 3 * r.natAbs ^ 2 := by
    have hz : ((p.natAbs ^ 2 : ℕ) : ℤ) = ((3 * r.natAbs ^ 2 : ℕ) : ℤ) := by
      rw [hcast, Nat.cast_mul, Nat.cast_ofNat, hrcast, h]
    exact Int.ofNat.inj hz
  exact nat_sq_ne_three_mul_sq r.natAbs p.natAbs r.natAbs le_rfl hne hnat_eq

private lemma not_two_sq_eq_three_sq (q r : ℤ) (hr : r ≠ 0) : 2 * q ^ 2 ≠ 3 * r ^ 2 := by
  intro h
  have hq : ((q.natAbs ^ 2 : ℕ) : ℤ) = q ^ 2 := by
    rw [Nat.cast_pow, Int.natAbs_sq]
  have hrc : ((r.natAbs ^ 2 : ℕ) : ℤ) = r ^ 2 := by
    rw [Nat.cast_pow, Int.natAbs_sq]
  have hne : r.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hr
  have hnat_eq : 2 * q.natAbs ^ 2 = 3 * r.natAbs ^ 2 := by
    have hz : ((2 * q.natAbs ^ 2 : ℕ) : ℤ) = ((3 * r.natAbs ^ 2 : ℕ) : ℤ) := by
      rw [Nat.cast_mul, Nat.cast_ofNat, hq, Nat.cast_mul, Nat.cast_ofNat, hrc, h]
    exact Int.ofNat.inj hz
  exact nat_two_sq_ne_three_sq r.natAbs q.natAbs r.natAbs le_rfl hne hnat_eq

private lemma linear_indep_sqrt_real (p q r : ℤ)
    (h : (p : ℝ) + (q : ℝ) * Real.sqrt 2 + (r : ℝ) * Real.sqrt 3 = 0) :
    p = 0 ∧ q = 0 ∧ r = 0 := by
  have h1 : (p : ℝ) + (q : ℝ) * Real.sqrt 2 = -((r : ℝ) * Real.sqrt 3) := by linarith
  have hsq : ((p : ℝ) + (q : ℝ) * Real.sqrt 2) ^ 2 = (-((r : ℝ) * Real.sqrt 3)) ^ 2 := by
    rw [h1]
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hlin : ((p ^ 2 + 2 * q ^ 2 - 3 * r ^ 2 : ℤ) : ℝ) +
      ((2 * p * q : ℤ) : ℝ) * Real.sqrt 2 = 0 := by
    push_cast
    nlinarith [hsq, hs2, hs3]
  have hpq : p * q = 0 := by
    by_contra hpq0
    have h2pq_int : (2 * p * q : ℤ) ≠ 0 := by
      have : (2 : ℤ) * (p * q) ≠ 0 := mul_ne_zero (by norm_num) hpq0
      simpa [mul_assoc] using this
    have h2pq : ((2 * p * q : ℤ) : ℝ) ≠ 0 := Int.cast_ne_zero.mpr h2pq_int
    have hrat : ((-(p ^ 2 + 2 * q ^ 2 - 3 * r ^ 2 : ℤ) : ℚ) /
        ((2 * p * q : ℤ) : ℚ) : ℝ) = Real.sqrt 2 := by
      push_cast
      rw [div_eq_iff (by push_cast at h2pq; exact h2pq)]
      push_cast at hlin
      linarith
    exact irrational_sqrt_two ⟨(-(p ^ 2 + 2 * q ^ 2 - 3 * r ^ 2 : ℤ) : ℚ) /
      ((2 * p * q : ℤ) : ℚ), by simpa using hrat⟩
  rcases mul_eq_zero.mp hpq with rfl | rfl
  · simp only [Int.cast_zero, zero_add] at h
    have hq2 : (q : ℝ) ^ 2 * 2 = (r : ℝ) ^ 2 * 3 := by
      have : ((q : ℝ) * Real.sqrt 2) ^ 2 = (-((r : ℝ) * Real.sqrt 3)) ^ 2 := by
        rw [show (q : ℝ) * Real.sqrt 2 = -((r : ℝ) * Real.sqrt 3) by linarith]
      nlinarith [hs2, hs3]
    have hq2z : 2 * q ^ 2 = 3 * r ^ 2 := by
      exact_mod_cast (show ((2 * q ^ 2 : ℤ) : ℝ) = ((3 * r ^ 2 : ℤ) : ℝ) by
        push_cast; linarith [hq2])
    have hr0 : r = 0 := by
      by_contra hr
      exact not_two_sq_eq_three_sq q r hr hq2z
    subst hr0
    have hq0 : q = 0 := by nlinarith [hq2z]
    exact ⟨rfl, hq0, rfl⟩
  · simp only [Int.cast_zero, zero_mul, add_zero] at h
    have hp2 : (p : ℝ) ^ 2 = (r : ℝ) ^ 2 * 3 := by
      have : (p : ℝ) ^ 2 = (-((r : ℝ) * Real.sqrt 3)) ^ 2 := by
        rw [show (p : ℝ) = -((r : ℝ) * Real.sqrt 3) by linarith]
      nlinarith [hs3]
    have hp2z : p ^ 2 = 3 * r ^ 2 := by
      exact_mod_cast (show ((p ^ 2 : ℤ) : ℝ) = ((3 * r ^ 2 : ℤ) : ℝ) by
        push_cast; linarith [hp2])
    have hr0 : r = 0 := by
      by_contra hr
      exact not_sq_eq_three_mul_sq p r hr hp2z
    subst hr0
    have hp0 : p = 0 := by nlinarith [hp2z]
    exact ⟨hp0, rfl, rfl⟩

/-- The map ν ↦ ν_1 + √2 ν_2 + √3 ν_3 from ℤ³ to ℂ is injective. -/
theorem cVec_injective :
    Function.Injective (fun ν : Fin 3 → ℤ => ∑ j : Fin 3, (ν j : ℂ) * aVal j) := by
  intro μ ν h
  have hsub : ∑ j : Fin 3, ((μ j - ν j : ℤ) : ℂ) * aVal j = 0 := by
    have : (∑ j : Fin 3, (μ j : ℂ) * aVal j) - (∑ j : Fin 3, (ν j : ℂ) * aVal j) = 0 :=
      sub_eq_zero.mpr h
    rw [← Finset.sum_sub_distrib] at this
    convert this using 1
    refine Finset.sum_congr rfl fun j _ => ?_
    push_cast
    ring
  have hre : ∑ j : Fin 3, ((μ j - ν j : ℤ) : ℝ) * aReal j = 0 := by
    have h0 : (∑ j : Fin 3, ((μ j - ν j : ℤ) : ℂ) * aVal j).re = 0 := by
      rw [hsub, Complex.zero_re]
    rw [Complex.re_sum] at h0
    convert h0 using 1
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [aVal]
  rw [Fin.sum_univ_three] at hre
  simp only [aReal, mul_one] at hre
  have hzero := linear_indep_sqrt_real (μ 0 - ν 0) (μ 1 - ν 1) (μ 2 - ν 2) hre
  funext j
  fin_cases j
  · exact sub_eq_zero.mp hzero.1
  · exact sub_eq_zero.mp hzero.2.1
  · exact sub_eq_zero.mp hzero.2.2

/-- Restriction of cVec_injective to ℕ³. -/
theorem cVec_nat_injective :
    Function.Injective (fun ν : Fin 3 → ℕ => ∑ j : Fin 3, (ν j : ℂ) * aVal j) := by
  intro μ ν h
  have hz : (fun j => (μ j : ℤ)) = (fun j => (ν j : ℤ)) :=
    cVec_injective (by simpa using h)
  funext j
  exact Int.ofNat.inj (congr_fun hz j)

/-! ### Homogeneous Koszul exactness in ℂ[Y, X₁, X₂, X₃] -/

abbrev Poly4 := MvPolynomial (Fin 4) ℂ

private lemma coeff_mul_X_add (p : Poly4) (i : Fin 4) (m : Fin 4 →₀ ℕ) :
    (p * MvPolynomial.X i).coeff (m + Finsupp.single i 1) = p.coeff m := by
  rw [MvPolynomial.coeff_mul_X']
  have hmem : i ∈ (m + Finsupp.single i 1).support := by
    rw [Finsupp.mem_support_iff]
    simp
  simp [hmem]

private lemma coeff_mul_X_of_zero (p : Poly4) (i : Fin 4) (m : Fin 4 →₀ ℕ) (hm : m i = 0) :
    (p * MvPolynomial.X i).coeff m = 0 := by
  rw [MvPolynomial.coeff_mul_X']
  have hnot : i ∉ m.support := by
    rw [Finsupp.mem_support_iff]
    exact not_not.mpr hm
  simp [hnot]

private lemma mul_X_right_cancel {p : Poly4} {i : Fin 4}
    (h : p * MvPolynomial.X i = 0) : p = 0 := by
  ext m
  have h1 := congr_arg (fun q : Poly4 => q.coeff (m + Finsupp.single i 1)) h
  simpa [coeff_mul_X_add] using h1

/-- Divide out one factor of X_i on terms divisible by X_i. -/
private noncomputable def shiftDown (i : Fin 4) (p : Poly4) : Poly4 :=
  ∑ m ∈ p.support.filter (fun m => 1 ≤ m i),
    MvPolynomial.monomial (m - Finsupp.single i 1) (p.coeff m)

private lemma sub_single_eq_iff {i : Fin 4} {n m : Fin 4 →₀ ℕ} (hn : 1 ≤ n i) :
    n - Finsupp.single i 1 = m ↔ n = m + Finsupp.single i 1 := by
  constructor
  · intro heq
    ext j
    have hj := congr_fun (congr_arg DFunLike.coe heq) j
    by_cases hji : j = i
    · subst hji
      simp only [Finsupp.tsub_apply, Finsupp.single_eq_same] at hj
      simp only [Finsupp.add_apply, Finsupp.single_eq_same]
      omega
    · simp only [Finsupp.tsub_apply, Finsupp.single_eq_of_ne hji, tsub_zero] at hj
      simp only [Finsupp.add_apply, Finsupp.single_eq_of_ne hji, add_zero]
      exact hj
  · intro heq
    rw [heq]
    exact add_tsub_cancel_right m _

private lemma coeff_shiftDown (i : Fin 4) (p : Poly4) (m : Fin 4 →₀ ℕ) :
    (shiftDown i p).coeff m = p.coeff (m + Finsupp.single i 1) := by
  unfold shiftDown
  rw [MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial]
  by_cases hmem : m + Finsupp.single i 1 ∈ p.support
  · have hfilt : m + Finsupp.single i 1 ∈ p.support.filter (fun n => 1 ≤ n i) := by
      rw [Finset.mem_filter]
      exact ⟨hmem, by simp⟩
    rw [Finset.sum_eq_single (m + Finsupp.single i 1)]
    · simp
    · intro n hn hne
      rw [Finset.mem_filter] at hn
      have hne' : n - Finsupp.single i 1 ≠ m := fun heq =>
        hne ((sub_single_eq_iff hn.2).mp heq)
      simp [hne']
    · intro hnot
      exact False.elim (hnot hfilt)
  · have h0 : p.coeff (m + Finsupp.single i 1) = 0 :=
      MvPolynomial.notMem_support_iff.mp hmem
    rw [h0]
    refine Finset.sum_eq_zero fun n hn => ?_
    rw [Finset.mem_filter] at hn
    have hne' : n - Finsupp.single i 1 ≠ m := fun heq => by
      have : n = m + Finsupp.single i 1 := (sub_single_eq_iff hn.2).mp heq
      rw [← this] at hmem
      exact hmem hn.1
    simp [hne']

private lemma shiftDown_mul_X_of_zero (i : Fin 4) (p : Poly4)
    (hp : ∀ m : Fin 4 →₀ ℕ, m i = 0 → p.coeff m = 0) :
    shiftDown i p * MvPolynomial.X i = p := by
  ext m
  by_cases hm : m i = 0
  · rw [coeff_mul_X_of_zero _ _ _ hm, hp m hm]
  · have hge : Finsupp.single i 1 ≤ m := by
      intro j
      by_cases hj : j = i
      · subst hj; simp; omega
      · simp [Finsupp.single_eq_of_ne hj]
    have hsplit : m = (m - Finsupp.single i 1) + Finsupp.single i 1 :=
      (tsub_add_cancel_of_le hge).symm
    conv_lhs => rw [hsplit]
    rw [coeff_mul_X_add, coeff_shiftDown, ← hsplit]

private lemma weight_one_add_single (m : Fin 4 →₀ ℕ) (i : Fin 4) :
    (Finsupp.weight 1) (m + Finsupp.single i 1) = (Finsupp.weight 1) m + 1 := by
  rw [map_add, Finsupp.weight_apply, Finsupp.weight_apply, Finsupp.sum_single_index (by simp)]
  simp

private lemma shiftDown_isHomogeneous {i : Fin 4} {p : Poly4} {d : ℕ}
    (hp : p.IsHomogeneous d) : (shiftDown i p).IsHomogeneous (d - 1) := by
  intro m hm
  rw [coeff_shiftDown] at hm
  have hdeg := hp hm
  rw [weight_one_add_single] at hdeg
  omega

/-- Restrict a polynomial to monomials with m 1 = 0. -/
private noncomputable def filterZero1 (p : Poly4) : Poly4 :=
  ∑ m ∈ p.support.filter (fun m => m 1 = 0),
    MvPolynomial.monomial m (p.coeff m)

private lemma coeff_filterZero1 (p : Poly4) (m : Fin 4 →₀ ℕ) :
    (filterZero1 p).coeff m = if m 1 = 0 then p.coeff m else 0 := by
  unfold filterZero1
  rw [MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial]
  split_ifs with h1
  · by_cases hmem : m ∈ p.support
    · rw [Finset.sum_eq_single m]
      · simp
      · intro n _ hne; simp [hne]
      · intro hnot; exact False.elim (hnot (Finset.mem_filter.mpr ⟨hmem, h1⟩))
    · rw [MvPolynomial.notMem_support_iff.mp hmem]
      refine Finset.sum_eq_zero fun n hn => ?_
      have hne : n ≠ m := fun heq => hmem (heq ▸ (Finset.mem_filter.mp hn).1)
      simp [hne]
  · refine Finset.sum_eq_zero fun n hn => ?_
    have hne : n ≠ m := fun heq => h1 (heq ▸ (Finset.mem_filter.mp hn).2)
    simp [hne]

private lemma filterZero1_isHomogeneous {p : Poly4} {d : ℕ}
    (hp : p.IsHomogeneous d) : (filterZero1 p).IsHomogeneous d := by
  intro m hm
  rw [coeff_filterZero1] at hm
  split_ifs at hm with h1
  · exact hp hm
  · exact False.elim (hm rfl)

/-- Homogeneous Koszul relation lemma for standard variables X 1, X 2, X 3. -/
private lemma koszul_rel_std {d : ℕ} {a b c : Poly4}
    (hb : b.IsHomogeneous d) (hc : c.IsHomogeneous d)
    (hrel : a * MvPolynomial.X 1 + b * MvPolynomial.X 2 + c * MvPolynomial.X 3 = 0) :
    ∃ u v w : Poly4,
      u.IsHomogeneous (d - 1) ∧ v.IsHomogeneous (d - 1) ∧ w.IsHomogeneous (d - 1) ∧
      a = u * MvPolynomial.X 2 + v * MvPolynomial.X 3 ∧
      b = -u * MvPolynomial.X 1 + w * MvPolynomial.X 3 ∧
      c = -v * MvPolynomial.X 1 - w * MvPolynomial.X 2 := by
  let w : Poly4 := shiftDown 3 (filterZero1 b)
  have hw : w.IsHomogeneous (d - 1) := shiftDown_isHomogeneous (filterZero1_isHomogeneous hb)
  have hb_zero3 : ∀ m : Fin 4 →₀ ℕ, m 1 = 0 → m 3 = 0 → b.coeff m = 0 := by
    intro m hm1 hm3
    have h0 := congr_arg (fun q : Poly4 => q.coeff (m + Finsupp.single 2 1)) hrel
    simp only [AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_zero, Finsupp.add_apply,
      Finsupp.coe_zero, Pi.zero_apply] at h0
    have h1 : (m + Finsupp.single (2 : Fin 4) (1 : ℕ)) 1 = 0 := by simp [hm1]
    have h3 : (m + Finsupp.single (2 : Fin 4) (1 : ℕ)) 3 = 0 := by simp [hm3]
    rw [coeff_mul_X_of_zero _ _ _ h1, coeff_mul_X_add, coeff_mul_X_of_zero _ _ _ h3] at h0
    simpa using h0
  have hb'_zero1 : ∀ m : Fin 4 →₀ ℕ, m 1 = 0 →
      (b - w * MvPolynomial.X 3).coeff m = 0 := by
    intro m hm1
    rw [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply]
    by_cases hm3 : m 3 = 0
    · rw [hb_zero3 m hm1 hm3, coeff_mul_X_of_zero _ _ _ hm3, sub_zero]
    · have hge : Finsupp.single 3 1 ≤ m := by
        intro j
        by_cases hj : j = 3
        · subst hj; simp; omega
        · simp [Finsupp.single_eq_of_ne hj]
      have hsplit : m = (m - Finsupp.single 3 1) + Finsupp.single 3 1 :=
        (tsub_add_cancel_of_le hge).symm
      conv_lhs => rw [hsplit]
      rw [coeff_mul_X_add]
      simp only [w, coeff_shiftDown, ← hsplit, coeff_filterZero1, hm1, ↓reduceIte, sub_self]
  have hc'_zero1 : ∀ m : Fin 4 →₀ ℕ, m 1 = 0 →
      (c + w * MvPolynomial.X 2).coeff m = 0 := by
    intro m hm1
    rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
    have h0 := congr_arg (fun q : Poly4 => q.coeff (m + Finsupp.single 3 1)) hrel
    simp only [AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_zero, Finsupp.add_apply,
      Finsupp.coe_zero, Pi.zero_apply] at h0
    have h1 : (m + Finsupp.single (3 : Fin 4) (1 : ℕ)) 1 = 0 := by simp [hm1]
    rw [coeff_mul_X_of_zero _ _ _ h1, coeff_mul_X_add, zero_add] at h0
    by_cases hm2 : m 2 = 0
    · have h2 : (m + Finsupp.single (3 : Fin 4) (1 : ℕ)) 2 = 0 := by simp [hm2]
      rw [coeff_mul_X_of_zero _ _ _ h2, zero_add] at h0
      rw [h0, coeff_mul_X_of_zero _ _ _ hm2, add_zero]
    · have hge : Finsupp.single 2 1 ≤ m := by
        intro j
        by_cases hj : j = 2
        · subst hj; simp; omega
        · simp [Finsupp.single_eq_of_ne hj]
      have hsplit : m = (m - Finsupp.single 2 1) + Finsupp.single 2 1 :=
        (tsub_add_cancel_of_le hge).symm
      have hsplit3 : m + Finsupp.single 3 1 =
          ((m - Finsupp.single 2 1) + Finsupp.single 3 1) + Finsupp.single 2 1 := by
        calc m + Finsupp.single 3 1
            = (m - Finsupp.single 2 1) + Finsupp.single 2 1 + Finsupp.single 3 1 := by
              rw [← hsplit]
          _ = (m - Finsupp.single 2 1) + Finsupp.single 3 1 + Finsupp.single 2 1 :=
              (add_right_comm _ _ _)
      rw [hsplit3, coeff_mul_X_add] at h0
      have hw2 : (w * MvPolynomial.X 2).coeff m =
          b.coeff ((m - Finsupp.single 2 1) + Finsupp.single 3 1) := by
        conv_lhs => rw [hsplit]
        rw [coeff_mul_X_add]
        simp only [w, coeff_shiftDown, coeff_filterZero1]
        have h1' : ((m - Finsupp.single (2 : Fin 4) (1 : ℕ)) + Finsupp.single (3 : Fin 4) (1 : ℕ)) 1 = 0 := by
          simp [hm1]
        simp [h1']
      rw [hw2]
      linear_combination h0
  let u : Poly4 := -(shiftDown 1 (b - w * MvPolynomial.X 3))
  let v : Poly4 := -(shiftDown 1 (c + w * MvPolynomial.X 2))
  have hb_eq : b = -u * MvPolynomial.X 1 + w * MvPolynomial.X 3 := by
    have hmul := shiftDown_mul_X_of_zero 1 (b - w * MvPolynomial.X 3) hb'_zero1
    have hu : -u = shiftDown 1 (b - w * MvPolynomial.X 3) := neg_neg _
    rw [hu, hmul]
    ring
  have hc_eq : c = -v * MvPolynomial.X 1 - w * MvPolynomial.X 2 := by
    have hmul := shiftDown_mul_X_of_zero 1 (c + w * MvPolynomial.X 2) hc'_zero1
    have hv : -v = shiftDown 1 (c + w * MvPolynomial.X 2) := neg_neg _
    rw [hv, hmul]
    ring
  have ha_eq : a = u * MvPolynomial.X 2 + v * MvPolynomial.X 3 := by
    have hprod : (a - (u * MvPolynomial.X 2 + v * MvPolynomial.X 3)) * MvPolynomial.X 1 = 0 := by
      calc (a - (u * MvPolynomial.X 2 + v * MvPolynomial.X 3)) * MvPolynomial.X 1
          = a * MvPolynomial.X 1 + (-u * MvPolynomial.X 1 + w * MvPolynomial.X 3) * MvPolynomial.X 2
            + (-v * MvPolynomial.X 1 - w * MvPolynomial.X 2) * MvPolynomial.X 3 := by ring
        _ = a * MvPolynomial.X 1 + b * MvPolynomial.X 2 + c * MvPolynomial.X 3 := by
            rw [← hb_eq, ← hc_eq]
        _ = 0 := hrel
    exact sub_eq_zero.mp (mul_X_right_cancel hprod)
  have hw0_or : w = 0 ∨ 1 ≤ d := by
    by_cases hd0 : d = 0
    · left
      subst hd0
      ext m
      simp only [w, coeff_shiftDown, coeff_filterZero1, AddMonoidAlgebra.coeff_zero,
        Finsupp.coe_zero, Pi.zero_apply]
      split_ifs with h1
      · by_contra hne
        have hdeg := hb hne
        rw [weight_one_add_single] at hdeg
        omega
      · rfl
    · right; omega
  have hwX3 : (w * MvPolynomial.X 3).IsHomogeneous d := by
    rcases hw0_or with hw0 | h1
    · rw [hw0, zero_mul]; exact MvPolynomial.isHomogeneous_zero _ _ _
    · have := hw.mul (MvPolynomial.isHomogeneous_X ℂ (3 : Fin 4))
      rwa [Nat.sub_add_cancel h1] at this
  have hwX2 : (w * MvPolynomial.X 2).IsHomogeneous d := by
    rcases hw0_or with hw0 | h1
    · rw [hw0, zero_mul]; exact MvPolynomial.isHomogeneous_zero _ _ _
    · have := hw.mul (MvPolynomial.isHomogeneous_X ℂ (2 : Fin 4))
      rwa [Nat.sub_add_cancel h1] at this
  have hu : u.IsHomogeneous (d - 1) :=
    (shiftDown_isHomogeneous (hb.sub hwX3)).neg
  have hv : v.IsHomogeneous (d - 1) :=
    (shiftDown_isHomogeneous (hc.add hwX2)).neg
  exact ⟨u, v, w, hu, hv, hw, ha_eq, hb_eq, hc_eq⟩

/-- Homogeneous Koszul second syzygy lemma for standard variables X 1, X 2, X 3. -/
private lemma koszul_ker_std {d : ℕ} {a b c : Poly4}
    (ha : a.IsHomogeneous d)
    (h1 : a * MvPolynomial.X 2 + b * MvPolynomial.X 3 = 0)
    (h2 : -a * MvPolynomial.X 1 + c * MvPolynomial.X 3 = 0) :
    ∃ q : Poly4, q.IsHomogeneous (d - 1) ∧
      a = q * MvPolynomial.X 3 ∧ b = -q * MvPolynomial.X 2 ∧ c = q * MvPolynomial.X 1 := by
  have ha_zero3 : ∀ m : Fin 4 →₀ ℕ, m 3 = 0 → a.coeff m = 0 := by
    intro m hm3
    have h0 := congr_arg (fun q : Poly4 => q.coeff (m + Finsupp.single 2 1)) h1
    simp only [AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_zero, Finsupp.add_apply,
      Finsupp.coe_zero, Pi.zero_apply] at h0
    have h3 : (m + Finsupp.single (2 : Fin 4) (1 : ℕ)) 3 = 0 := by simp [hm3]
    rw [coeff_mul_X_add, coeff_mul_X_of_zero _ _ _ h3, add_zero] at h0
    exact h0
  let q : Poly4 := shiftDown 3 a
  have hq : q.IsHomogeneous (d - 1) := shiftDown_isHomogeneous ha
  have ha_eq : a = q * MvPolynomial.X 3 := (shiftDown_mul_X_of_zero 3 a ha_zero3).symm
  have hb_eq : b = -q * MvPolynomial.X 2 := by
    have : (b + q * MvPolynomial.X 2) * MvPolynomial.X 3 = 0 := by
      calc (b + q * MvPolynomial.X 2) * MvPolynomial.X 3
          = (q * MvPolynomial.X 3) * MvPolynomial.X 2 + b * MvPolynomial.X 3 := by ring
        _ = a * MvPolynomial.X 2 + b * MvPolynomial.X 3 := by rw [← ha_eq]
        _ = 0 := h1
    have := mul_X_right_cancel this
    linear_combination this
  have hc_eq : c = q * MvPolynomial.X 1 := by
    have : (c - q * MvPolynomial.X 1) * MvPolynomial.X 3 = 0 := by
      calc (c - q * MvPolynomial.X 1) * MvPolynomial.X 3
          = -(q * MvPolynomial.X 3) * MvPolynomial.X 1 + c * MvPolynomial.X 3 := by ring
        _ = -a * MvPolynomial.X 1 + c * MvPolynomial.X 3 := by rw [← ha_eq]
        _ = 0 := h2
    exact sub_eq_zero.mp (mul_X_right_cancel this)
  exact ⟨q, hq, ha_eq, hb_eq, hc_eq⟩

/-- Linear change of variables on ℂ[Y, X₁, X₂, X₃] sending X_{j+1} ↦ X_{j+1} - lam_j * Y. -/
noncomputable def changeVar (lam : Fin 3 → ℂ) : Poly4 ≃ₐ[ℂ] Poly4 :=
  AlgEquiv.ofAlgHom
    (MvPolynomial.aeval (fun i : Fin 4 =>
      match i with
      | ⟨0, _⟩ => MvPolynomial.X 0
      | ⟨1, _⟩ => MvPolynomial.X 1 - MvPolynomial.C (lam 0) * MvPolynomial.X 0
      | ⟨2, _⟩ => MvPolynomial.X 2 - MvPolynomial.C (lam 1) * MvPolynomial.X 0
      | ⟨3, _⟩ => MvPolynomial.X 3 - MvPolynomial.C (lam 2) * MvPolynomial.X 0))
    (MvPolynomial.aeval (fun i : Fin 4 =>
      match i with
      | ⟨0, _⟩ => MvPolynomial.X 0
      | ⟨1, _⟩ => MvPolynomial.X 1 + MvPolynomial.C (lam 0) * MvPolynomial.X 0
      | ⟨2, _⟩ => MvPolynomial.X 2 + MvPolynomial.C (lam 1) * MvPolynomial.X 0
      | ⟨3, _⟩ => MvPolynomial.X 3 + MvPolynomial.C (lam 2) * MvPolynomial.X 0))
    (by
      ext i
      fin_cases i <;> simp [sub_add_cancel])
    (by
      ext i
      fin_cases i <;> simp [add_sub_cancel_right])

private lemma aeval_homogeneous_one {f : Fin 4 → Poly4}
    (hf : ∀ i, (f i).IsHomogeneous 1) {d : ℕ} {p : Poly4} (hp : p.IsHomogeneous d) :
    (MvPolynomial.aeval f p).IsHomogeneous d := by
  rw [p.as_sum, map_sum]
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun m hm => ?_
  have hdeg : (Finsupp.weight 1) m = d := hp (MvPolynomial.mem_support_iff.mp hm)
  have hsum : ∑ i ∈ m.support, m i = d := by
    simpa [Finsupp.weight_apply, Finsupp.sum] using hdeg
  rw [MvPolynomial.aeval_monomial]
  have hC : (algebraMap ℂ Poly4 (p.coeff m)).IsHomogeneous 0 :=
    MvPolynomial.isHomogeneous_C (Fin 4) (p.coeff m)
  have hprod : (m.prod fun i k => f i ^ k).IsHomogeneous d := by
    rw [Finsupp.prod, ← hsum]
    refine MvPolynomial.IsHomogeneous.prod m.support (fun i => f i ^ m i) (fun i => m i) ?_
    intro i _
    simpa [one_mul] using (hf i).pow (m i)
  simpa [zero_add] using hC.mul hprod

private lemma isHomogeneous_C_mul_X (c : ℂ) (i : Fin 4) :
    (MvPolynomial.C c * MvPolynomial.X i : Poly4).IsHomogeneous 1 := by
  have h1 : (MvPolynomial.C c : Poly4).IsHomogeneous 0 := MvPolynomial.isHomogeneous_C (Fin 4) c
  have h2 : (MvPolynomial.X i : Poly4).IsHomogeneous 1 := MvPolynomial.isHomogeneous_X ℂ i
  simpa [zero_add] using h1.mul h2

private lemma changeVar_isHomogeneous (lam : Fin 3 → ℂ) {d : ℕ} {p : Poly4}
    (hp : p.IsHomogeneous d) : (changeVar lam p).IsHomogeneous d := by
  refine aeval_homogeneous_one (fun i => ?_) hp
  fin_cases i
  · exact MvPolynomial.isHomogeneous_X ℂ 0
  · exact (MvPolynomial.isHomogeneous_X ℂ 1).sub (isHomogeneous_C_mul_X (lam 0) 0)
  · exact (MvPolynomial.isHomogeneous_X ℂ 2).sub (isHomogeneous_C_mul_X (lam 1) 0)
  · exact (MvPolynomial.isHomogeneous_X ℂ 3).sub (isHomogeneous_C_mul_X (lam 2) 0)

private lemma changeVar_symm_isHomogeneous (lam : Fin 3 → ℂ) {d : ℕ} {p : Poly4}
    (hp : p.IsHomogeneous d) : ((changeVar lam).symm p).IsHomogeneous d := by
  refine aeval_homogeneous_one (fun i => ?_) hp
  fin_cases i
  · exact MvPolynomial.isHomogeneous_X ℂ 0
  · exact (MvPolynomial.isHomogeneous_X ℂ 1).add (isHomogeneous_C_mul_X (lam 0) 0)
  · exact (MvPolynomial.isHomogeneous_X ℂ 2).add (isHomogeneous_C_mul_X (lam 1) 0)
  · exact (MvPolynomial.isHomogeneous_X ℂ 3).add (isHomogeneous_C_mul_X (lam 2) 0)

/-- The shifted linear forms W_j = X_{j+1} - lam_j * Y in ℂ[Y, X₁, X₂, X₃]. -/
noncomputable def WPoly (lam : Fin 3 → ℂ) (j : Fin 3) : Poly4 :=
  MvPolynomial.X j.succ - MvPolynomial.C (lam j) * MvPolynomial.X 0

private lemma changeVar_X1 (lam : Fin 3 → ℂ) :
    changeVar lam (MvPolynomial.X 1) = WPoly lam 0 := by
  simp [changeVar, WPoly]

private lemma changeVar_X2 (lam : Fin 3 → ℂ) :
    changeVar lam (MvPolynomial.X 2) = WPoly lam 1 := by
  simp [changeVar, WPoly]

private lemma changeVar_X3 (lam : Fin 3 → ℂ) :
    changeVar lam (MvPolynomial.X 3) = WPoly lam 2 := by
  simp [changeVar, WPoly]

/-- Homogeneous Koszul relation lemma for W_0, W_1, W_2 = X_j - lam_j * Y. -/
theorem koszul_rel_W (lam : Fin 3 → ℂ) {d : ℕ} {a b c : Poly4}
    (hb : b.IsHomogeneous d) (hc : c.IsHomogeneous d)
    (hrel : a * WPoly lam 0 + b * WPoly lam 1 + c * WPoly lam 2 = 0) :
    ∃ u v w : Poly4,
      u.IsHomogeneous (d - 1) ∧ v.IsHomogeneous (d - 1) ∧ w.IsHomogeneous (d - 1) ∧
      a = u * WPoly lam 1 + v * WPoly lam 2 ∧
      b = -u * WPoly lam 0 + w * WPoly lam 2 ∧
      c = -v * WPoly lam 0 - w * WPoly lam 1 := by
  have hrel' : (changeVar lam).symm a * MvPolynomial.X 1 +
      (changeVar lam).symm b * MvPolynomial.X 2 +
      (changeVar lam).symm c * MvPolynomial.X 3 = 0 := by
    apply (changeVar lam).injective
    simp only [map_add, map_mul, map_zero, AlgEquiv.apply_symm_apply]
    rw [changeVar_X1, changeVar_X2, changeVar_X3]
    exact hrel
  obtain ⟨u', v', w', hu', hv', hw', ha', hb', hc'⟩ :=
    koszul_rel_std (changeVar_symm_isHomogeneous lam hb)
      (changeVar_symm_isHomogeneous lam hc) hrel'
  refine ⟨changeVar lam u', changeVar lam v', changeVar lam w',
    changeVar_isHomogeneous lam hu',
    changeVar_isHomogeneous lam hv', changeVar_isHomogeneous lam hw', ?_, ?_, ?_⟩
  · have h := congr_arg (changeVar lam) ha'
    simp only [map_add, map_mul, AlgEquiv.apply_symm_apply] at h
    rwa [changeVar_X2, changeVar_X3] at h
  · have h := congr_arg (changeVar lam) hb'
    simp only [map_add, map_mul, map_neg, AlgEquiv.apply_symm_apply] at h
    rwa [changeVar_X1, changeVar_X3] at h
  · have h := congr_arg (changeVar lam) hc'
    simp only [map_sub, map_mul, map_neg, AlgEquiv.apply_symm_apply] at h
    rwa [changeVar_X1, changeVar_X2] at h

/-- Homogeneous Koszul second syzygy lemma for W_0, W_1, W_2 = X_j - lam_j * Y. -/
theorem koszul_ker_W (lam : Fin 3 → ℂ) {d : ℕ} {a b c : Poly4}
    (ha : a.IsHomogeneous d)
    (h1 : a * WPoly lam 1 + b * WPoly lam 2 = 0)
    (h2 : -a * WPoly lam 0 + c * WPoly lam 2 = 0) :
    ∃ q : Poly4, q.IsHomogeneous (d - 1) ∧
      a = q * WPoly lam 2 ∧ b = -q * WPoly lam 1 ∧ c = q * WPoly lam 0 := by
  have h1' : (changeVar lam).symm a * MvPolynomial.X 2 +
      (changeVar lam).symm b * MvPolynomial.X 3 = 0 := by
    apply (changeVar lam).injective
    simp only [map_add, map_mul, map_zero, AlgEquiv.apply_symm_apply]
    rw [changeVar_X2, changeVar_X3]
    exact h1
  have h2' : -(changeVar lam).symm a * MvPolynomial.X 1 +
      (changeVar lam).symm c * MvPolynomial.X 3 = 0 := by
    apply (changeVar lam).injective
    simp only [map_add, map_mul, map_neg, map_zero, AlgEquiv.apply_symm_apply]
    rw [changeVar_X1, changeVar_X3]
    exact h2
  obtain ⟨q', hq', ha', hb', hc'⟩ :=
    koszul_ker_std (changeVar_symm_isHomogeneous lam ha) h1' h2'
  refine ⟨changeVar lam q', changeVar_isHomogeneous lam hq', ?_, ?_, ?_⟩
  · have h := congr_arg (changeVar lam) ha'
    simp only [map_mul, AlgEquiv.apply_symm_apply] at h
    rwa [changeVar_X3] at h
  · have h := congr_arg (changeVar lam) hb'
    simp only [map_mul, map_neg, AlgEquiv.apply_symm_apply] at h
    rwa [changeVar_X2] at h
  · have h := congr_arg (changeVar lam) hc'
    simp only [map_mul, AlgEquiv.apply_symm_apply] at h
    rwa [changeVar_X1] at h

/-! ### Abstract m-adic Koszul lifting (Lemma 6.1 of arXiv:2612.17947) -/

private lemma koszul_rel_W_zero (lam : Fin 3 → ℂ) {a b c : Poly4}
    (hb : b.IsHomogeneous 0) (hc : c.IsHomogeneous 0)
    (hrel : a * WPoly lam 0 + b * WPoly lam 1 + c * WPoly lam 2 = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 := by
  have hrel' : (changeVar lam).symm a * MvPolynomial.X 1 +
      (changeVar lam).symm b * MvPolynomial.X 2 +
      (changeVar lam).symm c * MvPolynomial.X 3 = 0 := by
    apply (changeVar lam).injective
    simp only [map_add, map_mul, map_zero, AlgEquiv.apply_symm_apply]
    rw [changeVar_X1, changeVar_X2, changeVar_X3]
    exact hrel
  have hb' : ((changeVar lam).symm b).IsHomogeneous 0 := changeVar_symm_isHomogeneous lam hb
  have hc' : ((changeVar lam).symm c).IsHomogeneous 0 := changeVar_symm_isHomogeneous lam hc
  have h0_zero : ∀ p : Poly4, p.IsHomogeneous 0 → ∀ i : Fin 4, ∀ m : Fin 4 →₀ ℕ,
      p.coeff (m + Finsupp.single i 1) = 0 := by
    intro p hp i m
    by_contra hne
    have hdeg := hp hne
    rw [weight_one_add_single] at hdeg
    omega
  have ha0' : (changeVar lam).symm a = 0 := by
    ext m
    have h := congr_arg (fun q : Poly4 => q.coeff (m + Finsupp.single (1 : Fin 4) (1 : ℕ))) hrel'
    simp only [AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_zero, Finsupp.add_apply,
      Finsupp.coe_zero, Pi.zero_apply, coeff_mul_X_add] at h
    have hb0 : ((changeVar lam).symm b * MvPolynomial.X 2).coeff
        (m + Finsupp.single (1 : Fin 4) (1 : ℕ)) = 0 := by
      rw [MvPolynomial.coeff_mul_X']
      split_ifs with hmem
      · have hge : Finsupp.single (2 : Fin 4) (1 : ℕ) ≤ m + Finsupp.single (1 : Fin 4) (1 : ℕ) := by
          intro j
          by_cases hj : j = 2
          · subst hj
            have hne := Finsupp.mem_support_iff.mp hmem
            simp only [Finsupp.single_eq_same]
            omega
          · simp [Finsupp.single_eq_of_ne hj]
        have hpos : (m + Finsupp.single (1 : Fin 4) (1 : ℕ) - Finsupp.single (2 : Fin 4) (1 : ℕ)) 1 ≥ 1 := by
          simp
        by_contra hne
        have hdeg := hb' hne
        have hwt : 1 ≤ (Finsupp.weight 1)
            (m + Finsupp.single (1 : Fin 4) (1 : ℕ) - Finsupp.single (2 : Fin 4) (1 : ℕ)) := by
          have : Finsupp.single (1 : Fin 4) (1 : ℕ) ≤
              m + Finsupp.single (1 : Fin 4) (1 : ℕ) - Finsupp.single (2 : Fin 4) (1 : ℕ) := by
            intro j
            by_cases hj : j = 1
            · subst hj; simp
            · simp [Finsupp.single_eq_of_ne hj]
          have hadd := tsub_add_cancel_of_le this
          rw [← hadd, weight_one_add_single]
          omega
        omega
      · rfl
    have hc0 : ((changeVar lam).symm c * MvPolynomial.X 3).coeff
        (m + Finsupp.single (1 : Fin 4) (1 : ℕ)) = 0 := by
      rw [MvPolynomial.coeff_mul_X']
      split_ifs with hmem
      · by_contra hne
        have hdeg := hc' hne
        have : Finsupp.single (1 : Fin 4) (1 : ℕ) ≤
            m + Finsupp.single (1 : Fin 4) (1 : ℕ) - Finsupp.single (3 : Fin 4) (1 : ℕ) := by
          intro j
          by_cases hj : j = 1
          · subst hj; simp
          · simp [Finsupp.single_eq_of_ne hj]
        have hadd := tsub_add_cancel_of_le this
        have hwt : 1 ≤ (Finsupp.weight 1)
            (m + Finsupp.single (1 : Fin 4) (1 : ℕ) - Finsupp.single (3 : Fin 4) (1 : ℕ)) := by
          rw [← hadd, weight_one_add_single]
          omega
        omega
      · rfl
    rw [hb0, hc0, add_zero, add_zero] at h
    simpa using h
  have hb0' : (changeVar lam).symm b = 0 := by
    ext m
    have h := congr_arg (fun q : Poly4 => q.coeff (m + Finsupp.single (2 : Fin 4) (1 : ℕ))) hrel'
    simp only [ha0', zero_mul, zero_add, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_zero,
      Finsupp.add_apply, Finsupp.coe_zero, Pi.zero_apply, coeff_mul_X_add] at h
    have hc0 : ((changeVar lam).symm c * MvPolynomial.X 3).coeff
        (m + Finsupp.single (2 : Fin 4) (1 : ℕ)) = 0 := by
      rw [MvPolynomial.coeff_mul_X']
      split_ifs with hmem
      · by_contra hne
        have hdeg := hc' hne
        have : Finsupp.single (2 : Fin 4) (1 : ℕ) ≤
            m + Finsupp.single (2 : Fin 4) (1 : ℕ) - Finsupp.single (3 : Fin 4) (1 : ℕ) := by
          intro j
          by_cases hj : j = 2
          · subst hj; simp
          · simp [Finsupp.single_eq_of_ne hj]
        have hadd := tsub_add_cancel_of_le this
        have hwt : 1 ≤ (Finsupp.weight 1)
            (m + Finsupp.single (2 : Fin 4) (1 : ℕ) - Finsupp.single (3 : Fin 4) (1 : ℕ)) := by
          rw [← hadd, weight_one_add_single]
          omega
        omega
      · rfl
    rw [hc0, add_zero] at h
    simpa using h
  have hc0' : (changeVar lam).symm c = 0 := by
    rw [ha0', hb0', zero_mul, zero_mul, zero_add, zero_add] at hrel'
    exact mul_X_right_cancel hrel'
  exact ⟨(changeVar lam).symm.injective (by simpa using ha0'),
    (changeVar lam).symm.injective (by simpa using hb0'),
    (changeVar lam).symm.injective (by simpa using hc0')⟩

private lemma koszul_ker_W_zero (lam : Fin 3 → ℂ) {a b c : Poly4}
    (ha : a.IsHomogeneous 0)
    (h1 : a * WPoly lam 1 + b * WPoly lam 2 = 0)
    (h2 : -a * WPoly lam 0 + c * WPoly lam 2 = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 := by
  have h1' : (changeVar lam).symm a * MvPolynomial.X 2 +
      (changeVar lam).symm b * MvPolynomial.X 3 = 0 := by
    apply (changeVar lam).injective
    simp only [map_add, map_mul, map_zero, AlgEquiv.apply_symm_apply]
    rw [changeVar_X2, changeVar_X3]
    exact h1
  have h2' : -(changeVar lam).symm a * MvPolynomial.X 1 +
      (changeVar lam).symm c * MvPolynomial.X 3 = 0 := by
    apply (changeVar lam).injective
    simp only [map_add, map_mul, map_neg, map_zero, AlgEquiv.apply_symm_apply]
    rw [changeVar_X1, changeVar_X3]
    exact h2
  obtain ⟨q', -, ha', hb', hc'⟩ :=
    koszul_ker_std (changeVar_symm_isHomogeneous lam ha) h1' h2'
  have hq0 : q' = 0 := by
    have hha : ((changeVar lam).symm a).IsHomogeneous 0 := changeVar_symm_isHomogeneous lam ha
    ext m
    have hcoeff := congr_arg (fun p : Poly4 => p.coeff (m + Finsupp.single (3 : Fin 4) (1 : ℕ))) ha'
    rw [coeff_mul_X_add] at hcoeff
    rw [AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply]
    by_contra hne
    rw [← hcoeff] at hne
    have hdeg := hha hne
    rw [weight_one_add_single] at hdeg
    omega
  rw [hq0, zero_mul] at ha'
  rw [hq0, neg_zero, zero_mul] at hb'
  rw [hq0, zero_mul] at hc'
  exact ⟨(changeVar lam).symm.injective (by simpa using ha'),
    (changeVar lam).symm.injective (by simpa using hb'),
    (changeVar lam).symm.injective (by simpa using hc')⟩

/-- Right multiplication of a row vector by the Koszul matrix Q over any ring T. -/
def mulQ {T : Type*} [Ring T] (α : Fin 3 → T) (u : Fin 3 → T) : Fin 3 → T
  | 0 => u 0 * α 1 + u 1 * α 2
  | 1 => -u 0 * α 0 + u 2 * α 2
  | 2 => -u 1 * α 0 - u 2 * α 1

/-- Left multiplication of a scalar by the row vector E = (β₂, -β₁, β₀). -/
def mulE {T : Type*} [Ring T] (β : Fin 3 → T) (a : T) : Fin 3 → T
  | 0 => a * β 2
  | 1 => -a * β 1
  | 2 => a * β 0

lemma mulQ_dot_s {T : Type*} [Ring T] {s α : Fin 3 → T}
    (hαs : ∀ i j, α i * s j = α j * s i) (u : Fin 3 → T) :
    ∑ j : Fin 3, mulQ α u j * s j = 0 := by
  rw [Fin.sum_univ_three]
  simp only [mulQ, add_mul, sub_mul, neg_mul, mul_assoc]
  rw [hαs 1 0, hαs 2 0, hαs 2 1]
  abel

lemma mulQ_mulE {T : Type*} [Ring T] {α β : Fin 3 → T}
    (hβα : ∀ i j, β i * α j = β j * α i) (a : T) :
    mulQ α (mulE β a) = 0 := by
  funext j
  fin_cases j
  · simp only [mulQ, mulE, Pi.zero_apply, neg_mul, mul_assoc, hβα 2 1]
    abel
  · simp only [mulQ, mulE, Pi.zero_apply, neg_mul, mul_assoc, hβα 2 0]
    abel
  · simp only [mulQ, mulE, Pi.zero_apply, neg_mul, neg_neg, mul_assoc, hβα 1 0]
    abel

/-- Structure packaging the symbol map gr_m(T) ≃ C[Y, X₁, X₂, X₃] needed for Lemma 6.1. -/
structure SymbolData (T : Type*) [Ring T] (𝔪 : Ideal T) [𝔪.IsTwoSided]
    (lam : Fin 3 → ℂ) (s α β : Fin 3 → T) where
  sym : ℕ → T → Poly4
  s_mem : ∀ j, s j ∈ 𝔪
  α_mem : ∀ j, α j ∈ 𝔪
  β_mem : ∀ j, β j ∈ 𝔪
  sym_hom : ∀ d a, a ∈ 𝔪 ^ d → (sym d a).IsHomogeneous d
  sym_ker : ∀ d a, a ∈ 𝔪 ^ d → (sym d a = 0 ↔ a ∈ 𝔪 ^ (d + 1))
  sym_surj : ∀ d p, p.IsHomogeneous d → ∃ a ∈ 𝔪 ^ d, sym d a = p
  sym_add : ∀ d a b, a ∈ 𝔪 ^ d → b ∈ 𝔪 ^ d → sym d (a + b) = sym d a + sym d b
  sym_neg : ∀ d a, a ∈ 𝔪 ^ d → sym d (-a) = -sym d a
  sym_s : ∀ d a, a ∈ 𝔪 ^ d → ∀ j, sym (d + 1) (a * s j) = sym d a * WPoly lam j
  sym_α : ∀ d a, a ∈ 𝔪 ^ d → ∀ j, sym (d + 1) (a * α j) = sym d a * WPoly lam j
  sym_β : ∀ d a, a ∈ 𝔪 ^ d → ∀ j, sym (d + 1) (a * β j) = sym d a * WPoly lam j

private lemma mem_pow_smul_top_pi {T : Type*} [Ring T] {𝔪 : Ideal T} [𝔪.IsTwoSided]
    {n : ℕ} {v : Fin 3 → T} (hv : ∀ j, v j ∈ 𝔪 ^ n) :
    v ∈ (𝔪 ^ n) • (⊤ : Submodule T (Fin 3 → T)) := by
  have hsum : v = ∑ j : Fin 3, v j • Pi.single j (1 : T) := by
    funext i
    simp [Finset.sum_apply, Pi.single_apply]
  rw [hsum]
  refine Submodule.sum_mem _ fun j _ => ?_
  exact Submodule.smul_mem_smul (hv j) Submodule.mem_top

private lemma mem_pow_of_mem_pow_smul_top_pi {T : Type*} [Ring T] {𝔪 : Ideal T} [𝔪.IsTwoSided]
    {n : ℕ} {v : Fin 3 → T} (hv : v ∈ (𝔪 ^ n) • (⊤ : Submodule T (Fin 3 → T))) (j : Fin 3) :
    v j ∈ 𝔪 ^ n := by
  refine Submodule.smul_induction_on hv ?_ ?_
  · intro r hr w _
    simp only [Pi.smul_apply, smul_eq_mul]
    exact Ideal.IsTwoSided.mul_mem_of_left (w j) hr
  · intro x y hx hy
    exact (𝔪 ^ n).add_mem hx hy

private lemma mul_mem_pow_succ {T : Type*} [Ring T] {𝔪 : Ideal T} [𝔪.IsTwoSided]
    {n : ℕ} {a b : T} (ha : a ∈ 𝔪 ^ n) (hb : b ∈ 𝔪) : a * b ∈ 𝔪 ^ (n + 1) := by
  rw [Submodule.pow_succ]
  exact Submodule.mul_mem_mul ha hb

/-- Abstract Lemma 6.1(1): relations among s_0, s_1, s_2 are generated by rows of Q. -/
theorem lift_koszul_rel {T : Type*} [Ring T] {𝔪 : Ideal T} [𝔪.IsTwoSided]
    {lam : Fin 3 → ℂ} {s α β : Fin 3 → T}
    (sd : SymbolData T 𝔪 lam s α β)
    (hαs : ∀ i j, α i * s j = α j * s i)
    (hsep : ∀ L : Submodule T (Fin 3 → T),
      (⨅ n : ℕ, L ⊔ ((𝔪 ^ n) • (⊤ : Submodule T (Fin 3 → T)))) = L)
    (v : Fin 3 → T) (hv : ∑ j : Fin 3, v j * s j = 0) :
    ∃ u : Fin 3 → T, v = mulQ α u := by
  let LQ : Submodule T (Fin 3 → T) :=
    { carrier := Set.range (mulQ α)
      , add_mem' := by
        rintro _ _ ⟨u₁, rfl⟩ ⟨u₂, rfl⟩
        refine ⟨u₁ + u₂, ?_⟩
        funext j; fin_cases j <;> simp [mulQ, add_mul] <;> abel
      zero_mem' := ⟨0, by funext j; fin_cases j <;> simp [mulQ]⟩
      smul_mem' := by
        rintro r _ ⟨u, rfl⟩
        refine ⟨r • u, ?_⟩
        funext j; fin_cases j <;> simp [mulQ, mul_add, mul_sub, mul_assoc] }
  have hmem_all : ∀ n : ℕ, v ∈ LQ ⊔ ((𝔪 ^ n) • (⊤ : Submodule T (Fin 3 → T))) := by
    intro n
    induction n with
    | zero =>
      exact Submodule.mem_sup_right (mem_pow_smul_top_pi (n := 0) fun _ => by
        rw [Submodule.pow_zero, Ideal.one_eq_top]
        exact Submodule.mem_top)
    | succ n ih =>
      rcases Submodule.mem_sup.mp ih with ⟨q, hq, r, hr, hqr⟩
      rcases hq with ⟨u, rfl⟩
      have hr_mem : ∀ j, r j ∈ 𝔪 ^ n := mem_pow_of_mem_pow_smul_top_pi hr
      have hr_rel : ∑ j : Fin 3, r j * s j = 0 := by
        have h1 : ∑ j : Fin 3, (mulQ α u j + r j) * s j = 0 := by
          have : mulQ α u + r = v := hqr
          simpa [← this] using hv
        simp only [add_mul, Finset.sum_add_distrib, mulQ_dot_s hαs u, zero_add] at h1
        exact h1
      have hsym_rel : sd.sym n (r 0) * WPoly lam 0 + sd.sym n (r 1) * WPoly lam 1 +
          sd.sym n (r 2) * WPoly lam 2 = 0 := by
        have h0s : r 0 * s 0 ∈ 𝔪 ^ (n + 1) := mul_mem_pow_succ (hr_mem 0) (sd.s_mem 0)
        have h1s : r 1 * s 1 ∈ 𝔪 ^ (n + 1) := mul_mem_pow_succ (hr_mem 1) (sd.s_mem 1)
        have h2s : r 2 * s 2 ∈ 𝔪 ^ (n + 1) := mul_mem_pow_succ (hr_mem 2) (sd.s_mem 2)
        have hsum0 : r 0 * s 0 + r 1 * s 1 + r 2 * s 2 = 0 := by
          rw [Fin.sum_univ_three] at hr_rel
          exact hr_rel
        have hzero : sd.sym (n + 1) (r 0 * s 0 + r 1 * s 1 + r 2 * s 2) = 0 := by
          rw [hsum0]
          exact (sd.sym_ker (n + 1) 0 (𝔪 ^ (n + 1)).zero_mem).mpr (𝔪 ^ (n + 2)).zero_mem
        rw [sd.sym_add (n + 1) _ _ ((𝔪 ^ (n + 1)).add_mem h0s h1s) h2s,
          sd.sym_add (n + 1) _ _ h0s h1s,
          sd.sym_s n _ (hr_mem 0) 0, sd.sym_s n _ (hr_mem 1) 1, sd.sym_s n _ (hr_mem 2) 2] at hzero
        exact hzero
      cases n with
      | zero =>
        have hzero := koszul_rel_W_zero lam (sd.sym_hom 0 _ (hr_mem 1))
          (sd.sym_hom 0 _ (hr_mem 2)) hsym_rel
        have hr1 : ∀ j, r j ∈ 𝔪 ^ 1 := by
          intro j
          fin_cases j
          · exact (sd.sym_ker 0 _ (hr_mem 0)).mp hzero.1
          · exact (sd.sym_ker 0 _ (hr_mem 1)).mp hzero.2.1
          · exact (sd.sym_ker 0 _ (hr_mem 2)).mp hzero.2.2
        rw [← hqr]
        exact Submodule.add_mem_sup ⟨u, rfl⟩ (mem_pow_smul_top_pi hr1)
      | succ k =>
        obtain ⟨pu, pv, pw, hpu, hpv, hpw, ha_eq, hb_eq, hc_eq⟩ :=
          koszul_rel_W lam (sd.sym_hom (k + 1) _ (hr_mem 1))
            (sd.sym_hom (k + 1) _ (hr_mem 2)) hsym_rel
        simp only [Nat.add_sub_cancel] at hpu hpv hpw
        obtain ⟨au, hau_mem, hau_sym⟩ := sd.sym_surj k pu hpu
        obtain ⟨av, hav_mem, hav_sym⟩ := sd.sym_surj k pv hpv
        obtain ⟨aw, haw_mem, haw_sym⟩ := sd.sym_surj k pw hpw
        let wvec : Fin 3 → T := ![au, av, aw]
        have hw_mem : ∀ j, wvec j ∈ 𝔪 ^ k := by
          intro j; fin_cases j <;> assumption
        have hQw_mem : ∀ j, mulQ α wvec j ∈ 𝔪 ^ (k + 1) := by
          intro j
          fin_cases j
          · exact (𝔪 ^ (k + 1)).add_mem (mul_mem_pow_succ hau_mem (sd.α_mem 1))
              (mul_mem_pow_succ hav_mem (sd.α_mem 2))
          · exact (𝔪 ^ (k + 1)).add_mem (mul_mem_pow_succ ((𝔪 ^ k).neg_mem hau_mem) (sd.α_mem 0))
              (mul_mem_pow_succ haw_mem (sd.α_mem 2))
          · exact (𝔪 ^ (k + 1)).sub_mem (mul_mem_pow_succ ((𝔪 ^ k).neg_mem hav_mem) (sd.α_mem 0))
              (mul_mem_pow_succ haw_mem (sd.α_mem 1))
        have hr'_mem : ∀ j, (r - mulQ α wvec) j ∈ 𝔪 ^ (k + 2) := by
          intro j
          have hsub_mem : r j + -(mulQ α wvec j) ∈ 𝔪 ^ (k + 1) :=
            (𝔪 ^ (k + 1)).add_mem (hr_mem j) ((𝔪 ^ (k + 1)).neg_mem (hQw_mem j))
          have hsym0 : sd.sym (k + 1) (r j + -(mulQ α wvec j)) = 0 := by
            rw [sd.sym_add (k + 1) _ _ (hr_mem j) ((𝔪 ^ (k + 1)).neg_mem (hQw_mem j)),
              sd.sym_neg (k + 1) _ (hQw_mem j)]
            fin_cases j
            · change sd.sym (k + 1) (r 0) + -sd.sym (k + 1) (au * α 1 + av * α 2) = 0
              rw [sd.sym_add (k + 1) _ _ (mul_mem_pow_succ hau_mem (sd.α_mem 1))
                (mul_mem_pow_succ hav_mem (sd.α_mem 2)),
                sd.sym_α k _ hau_mem 1, sd.sym_α k _ hav_mem 2, hau_sym, hav_sym, ← ha_eq]
              ring
            · change sd.sym (k + 1) (r 1) + -sd.sym (k + 1) (-au * α 0 + aw * α 2) = 0
              rw [sd.sym_add (k + 1) _ _ (mul_mem_pow_succ ((𝔪 ^ k).neg_mem hau_mem) (sd.α_mem 0))
                (mul_mem_pow_succ haw_mem (sd.α_mem 2)),
                sd.sym_α k _ ((𝔪 ^ k).neg_mem hau_mem) 0, sd.sym_neg k _ hau_mem,
                sd.sym_α k _ haw_mem 2, hau_sym, haw_sym, ← hb_eq]
              ring
            · change sd.sym (k + 1) (r 2) + -sd.sym (k + 1) (-av * α 0 - aw * α 1) = 0
              have hsub_eq : -av * α 0 - aw * α 1 = -av * α 0 + -(aw * α 1) := sub_eq_add_neg _ _
              rw [hsub_eq, sd.sym_add (k + 1) _ _
                (mul_mem_pow_succ ((𝔪 ^ k).neg_mem hav_mem) (sd.α_mem 0))
                ((𝔪 ^ (k + 1)).neg_mem (mul_mem_pow_succ haw_mem (sd.α_mem 1))),
                sd.sym_neg (k + 1) _ (mul_mem_pow_succ haw_mem (sd.α_mem 1)),
                sd.sym_α k _ ((𝔪 ^ k).neg_mem hav_mem) 0, sd.sym_neg k _ hav_mem,
                sd.sym_α k _ haw_mem 1, hav_sym, haw_sym]
              rw [hc_eq]
              ring
          have hmem2 := (sd.sym_ker (k + 1) _ hsub_mem).mp hsym0
          simpa [sub_eq_add_neg] using hmem2
        have hdecomp : v = (mulQ α u + mulQ α wvec) + (r - mulQ α wvec) := by
          rw [← hqr]; abel
        rw [hdecomp]
        exact Submodule.add_mem_sup (LQ.add_mem ⟨u, rfl⟩ ⟨wvec, rfl⟩)
          (mem_pow_smul_top_pi hr'_mem)
  have hv_in : v ∈ LQ := by
    rw [← hsep LQ, Submodule.mem_iInf]
    exact hmem_all
  rcases hv_in with ⟨u, hu⟩
  exact ⟨u, hu.symm⟩

/-- Abstract Lemma 6.1(2): rows annihilated on the right by Q are left multiples of E. -/
theorem lift_koszul_ker {T : Type*} [Ring T] {𝔪 : Ideal T} [𝔪.IsTwoSided]
    {lam : Fin 3 → ℂ} {s α β : Fin 3 → T}
    (sd : SymbolData T 𝔪 lam s α β)
    (hβα : ∀ i j, β i * α j = β j * α i)
    (hsep : ∀ L : Submodule T (Fin 3 → T),
      (⨅ n : ℕ, L ⊔ ((𝔪 ^ n) • (⊤ : Submodule T (Fin 3 → T)))) = L)
    (v : Fin 3 → T) (hv : mulQ α v = 0) :
    ∃ a : T, v = mulE β a := by
  let LE : Submodule T (Fin 3 → T) :=
    { carrier := Set.range (mulE β)
      , add_mem' := by
        rintro _ _ ⟨a₁, rfl⟩ ⟨a₂, rfl⟩
        refine ⟨a₁ + a₂, ?_⟩
        funext j; fin_cases j <;> simp [mulE, add_mul]; abel
      zero_mem' := ⟨0, by funext j; fin_cases j <;> simp [mulE]⟩
      smul_mem' := by
        rintro r _ ⟨a, rfl⟩
        refine ⟨r * a, ?_⟩
        funext j; fin_cases j <;> simp [mulE, mul_assoc] }
  have hmem_all : ∀ n : ℕ, v ∈ LE ⊔ ((𝔪 ^ n) • (⊤ : Submodule T (Fin 3 → T))) := by
    intro n
    induction n with
    | zero =>
      exact Submodule.mem_sup_right (mem_pow_smul_top_pi (n := 0) fun _ => by
        rw [Submodule.pow_zero, Ideal.one_eq_top]
        exact Submodule.mem_top)
    | succ n ih =>
      rcases Submodule.mem_sup.mp ih with ⟨q, hq, r, hr, hqr⟩
      rcases hq with ⟨a, rfl⟩
      have hr_mem : ∀ j, r j ∈ 𝔪 ^ n := mem_pow_of_mem_pow_smul_top_pi hr
      have hrQ : mulQ α r = 0 := by
        have hadd : mulQ α (mulE β a + r) = mulQ α (mulE β a) + mulQ α r := by
          funext j; fin_cases j <;> simp [mulQ, add_mul] <;> abel
        rw [hqr, hv, mulQ_mulE hβα a, zero_add] at hadd
        exact hadd.symm
      have hsym1 : sd.sym n (r 0) * WPoly lam 1 + sd.sym n (r 1) * WPoly lam 2 = 0 := by
        have h0 : r 0 * α 1 + r 1 * α 2 = 0 := congr_fun hrQ 0
        have hm0 := mul_mem_pow_succ (hr_mem 0) (sd.α_mem 1)
        have hm1 := mul_mem_pow_succ (hr_mem 1) (sd.α_mem 2)
        have hz : sd.sym (n + 1) (r 0 * α 1 + r 1 * α 2) = 0 := by
          rw [h0]; exact (sd.sym_ker (n + 1) 0 (𝔪 ^ (n + 1)).zero_mem).mpr (𝔪 ^ (n + 2)).zero_mem
        rw [sd.sym_add (n + 1) _ _ hm0 hm1, sd.sym_α n _ (hr_mem 0) 1,
          sd.sym_α n _ (hr_mem 1) 2] at hz
        exact hz
      have hsym2 : -sd.sym n (r 0) * WPoly lam 0 + sd.sym n (r 2) * WPoly lam 2 = 0 := by
        have h1 : -r 0 * α 0 + r 2 * α 2 = 0 := congr_fun hrQ 1
        have hm0 := mul_mem_pow_succ ((𝔪 ^ n).neg_mem (hr_mem 0)) (sd.α_mem 0)
        have hm2 := mul_mem_pow_succ (hr_mem 2) (sd.α_mem 2)
        have hz : sd.sym (n + 1) (-r 0 * α 0 + r 2 * α 2) = 0 := by
          rw [h1]; exact (sd.sym_ker (n + 1) 0 (𝔪 ^ (n + 1)).zero_mem).mpr (𝔪 ^ (n + 2)).zero_mem
        rw [sd.sym_add (n + 1) _ _ hm0 hm2, sd.sym_α n _ ((𝔪 ^ n).neg_mem (hr_mem 0)) 0,
          sd.sym_neg n _ (hr_mem 0), sd.sym_α n _ (hr_mem 2) 2] at hz
        exact hz
      cases n with
      | zero =>
        have hzero := koszul_ker_W_zero lam (sd.sym_hom 0 _ (hr_mem 0)) hsym1 hsym2
        have hr1 : ∀ j, r j ∈ 𝔪 ^ 1 := by
          intro j
          fin_cases j
          · exact (sd.sym_ker 0 _ (hr_mem 0)).mp hzero.1
          · exact (sd.sym_ker 0 _ (hr_mem 1)).mp hzero.2.1
          · exact (sd.sym_ker 0 _ (hr_mem 2)).mp hzero.2.2
        rw [← hqr]
        exact Submodule.add_mem_sup ⟨a, rfl⟩ (mem_pow_smul_top_pi hr1)
      | succ k =>
        obtain ⟨pq, hpq, ha_eq, hb_eq, hc_eq⟩ :=
          koszul_ker_W lam (sd.sym_hom (k + 1) _ (hr_mem 0)) hsym1 hsym2
        simp only [Nat.add_sub_cancel] at hpq
        obtain ⟨b, hb_mem, hb_sym⟩ := sd.sym_surj k pq hpq
        have hEb_mem : ∀ j, mulE β b j ∈ 𝔪 ^ (k + 1) := by
          intro j
          fin_cases j
          · exact mul_mem_pow_succ hb_mem (sd.β_mem 2)
          · exact mul_mem_pow_succ ((𝔪 ^ k).neg_mem hb_mem) (sd.β_mem 1)
          · exact mul_mem_pow_succ hb_mem (sd.β_mem 0)
        have hr'_mem : ∀ j, (r - mulE β b) j ∈ 𝔪 ^ (k + 2) := by
          intro j
          have hsub_mem : r j + -(mulE β b j) ∈ 𝔪 ^ (k + 1) :=
            (𝔪 ^ (k + 1)).add_mem (hr_mem j) ((𝔪 ^ (k + 1)).neg_mem (hEb_mem j))
          have hsym0 : sd.sym (k + 1) (r j + -(mulE β b j)) = 0 := by
            rw [sd.sym_add (k + 1) _ _ (hr_mem j) ((𝔪 ^ (k + 1)).neg_mem (hEb_mem j)),
              sd.sym_neg (k + 1) _ (hEb_mem j)]
            fin_cases j
            · change sd.sym (k + 1) (r 0) + -sd.sym (k + 1) (b * β 2) = 0
              rw [sd.sym_β k _ hb_mem 2, hb_sym, ← ha_eq]; ring
            · change sd.sym (k + 1) (r 1) + -sd.sym (k + 1) (-b * β 1) = 0
              rw [sd.sym_β k _ ((𝔪 ^ k).neg_mem hb_mem) 1, sd.sym_neg k _ hb_mem, hb_sym, ← hb_eq]
              ring
            · change sd.sym (k + 1) (r 2) + -sd.sym (k + 1) (b * β 0) = 0
              rw [sd.sym_β k _ hb_mem 0, hb_sym, ← hc_eq]; ring
          have hmem2 := (sd.sym_ker (k + 1) _ hsub_mem).mp hsym0
          simpa [sub_eq_add_neg] using hmem2
        have hdecomp : v = (mulE β a + mulE β b) + (r - mulE β b) := by
          rw [← hqr]; abel
        rw [hdecomp]
        exact Submodule.add_mem_sup (LE.add_mem ⟨a, rfl⟩ ⟨b, rfl⟩)
          (mem_pow_smul_top_pi hr'_mem)
  have hv_in : v ∈ LE := by
    rw [← hsep LE, Submodule.mem_iInf]
    exact hmem_all
  rcases hv_in with ⟨a, ha⟩
  exact ⟨a, ha.symm⟩

end JacobsonRefute.Helpers
