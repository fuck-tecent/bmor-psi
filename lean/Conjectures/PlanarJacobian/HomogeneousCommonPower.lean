import Mathlib.RingTheory.MvPolynomial.EulerIdentity
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.MvPolynomial.Nilpotent
import Mathlib.Tactic.Ring

open MvPolynomial

private theorem w2_power_partials {k : Type*} [Field k] {P Q : MvPolynomial (Fin 2) k}
    {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hP : P.IsHomogeneous m) (hQ : Q.IsHomogeneous n)
    (hJ : pderiv 0 P * pderiv 1 Q - pderiv 1 P * pderiv 0 Q = 0)
    (i : Fin 2) :
    Q ^ m * pderiv i (P ^ n) = P ^ n * pderiv i (Q ^ m) := by
  classical
  have eP := hP.sum_X_mul_pderiv
  have eQ := hQ.sum_X_mul_pderiv
  simp only [Fin.sum_univ_two, nsmul_eq_mul] at eP eQ
  have h : (n : MvPolynomial (Fin 2) k) * Q * pderiv i P =
      (m : MvPolynomial (Fin 2) k) * P * pderiv i Q := by
    fin_cases i
    · change (n : MvPolynomial (Fin 2) k) * Q * pderiv 0 P = m * P * pderiv 0 Q
      linear_combination pderiv 0 Q * eP - pderiv 0 P * eQ + X 1 * hJ
    · change (n : MvPolynomial (Fin 2) k) * Q * pderiv 1 P = m * P * pderiv 1 Q
      linear_combination pderiv 1 Q * eP - pderiv 1 P * eQ - X 0 * hJ
  obtain ⟨a, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  obtain ⟨b, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [pderiv_pow, pderiv_pow]
  simp only [Nat.add_one_sub_one, pow_succ]
  linear_combination Q ^ a * P ^ b * h

open MvPolynomial
private theorem w2_unit_of_dvd_diff {k : Type*} [Field k] [CharZero k]
    (p : MvPolynomial (Fin 2) k) (hp : p ≠ 0) (hd : ∀ i, p ∣ pderiv i p) : IsUnit p := by
  classical
  have hz (i : Fin 2) : pderiv i p = 0 := by
    by_contra hn
    have hb (s : Fin 2 →₀ ℕ) (hs : s ∈ (pderiv i p).support) : s i < degreeOf i p := by
      rw [mem_support_iff, coeff_pderiv] at hs
      have hm := monomial_le_degreeOf i (mem_support_iff.mpr (left_ne_zero_of_mul hs))
      simpa using hm
    obtain ⟨s, hs⟩ := (support_nonempty.mpr hn)
    have hl := (degreeOf_lt_iff (Nat.zero_lt_of_lt (hb s hs))).mpr hb
    obtain ⟨r, hr⟩ := hd i
    have hrn : r ≠ 0 := fun h => hn (by simp [hr,h])
    rw [hr, degreeOf_mul_eq hp hrn] at hl
    omega
  have he : p = C (p.coeff 0) := by
    ext s
    by_cases hs : s = 0
    · simp [hs]
    · obtain ⟨i, hi⟩ := Finsupp.ne_iff.mp hs
      change s i ≠ 0 at hi
      have h := coeff_pderiv (i := i) p (s - Finsupp.single i 1)
      rw [hz, Finsupp.sub_add_single_one_cancel hi] at h
      change (0 : k) = _ at h
      have ha : (((s - Finsupp.single i 1 : Fin 2 →₀ ℕ) i : ℕ) : k) + 1 ≠ 0 := by
        have aux (t : ℕ) : (t : k) + 1 ≠ 0 := by
          rw [← Nat.cast_succ]
          exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero t)
        exact aux _
      simp [coeff_C, (mul_eq_zero.mp h.symm).resolve_right ha, Ne.symm hs]
  have hc : p.coeff 0 ≠ 0 := fun h => hp (by simpa [h] using he)
  exact he ▸ (isUnit_iff_ne_zero.mpr hc).map C

private theorem w2_associated_of_diff {k : Type*} [Field k] [CharZero k]
    (P Q : MvPolynomial (Fin 2) k) (hP : P ≠ 0) (hQ : Q ≠ 0)
    (h : ∀ i, Q * pderiv i P = P * pderiv i Q) : Associated P Q := by
  classical
  let _ := Classical.choice (inferInstance : Nonempty (NormalizedGCDMonoid (MvPolynomial (Fin 2) k)))
  obtain ⟨p,q,hp,hq,hu⟩ := extract_gcd P Q
  let g := GCDMonoid.gcd P Q
  change P = g * p at hp
  change Q = g * q at hq
  have hg : g ≠ 0 := fun hz => hP (by simp [hp,hz])
  have hp0 : p ≠ 0 := fun hz => hP (by simp [hp,hz])
  have hq0 : q ≠ 0 := fun hz => hQ (by simp [hq,hz])
  have hc : IsRelPrime p q := fun _ ha hb => isUnit_of_dvd_unit (dvd_gcd ha hb) hu
  have he (i : Fin 2) : q * pderiv i p = p * pderiv i q := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hg)
    have hv := h i
    rw [hp,hq,pderiv_mul,pderiv_mul] at hv
    linear_combination hv
  have up := w2_unit_of_dvd_diff p hp0 (fun i => hc.dvd_of_dvd_mul_left (he i ▸ dvd_mul_right p _))
  have uq := w2_unit_of_dvd_diff q hq0 (fun i => hc.symm.dvd_of_dvd_mul_left ((he i).symm ▸ dvd_mul_right q _))
  rw [hp,hq]
  exact Associated.mul_left g ((associated_one_iff_isUnit.mpr up).trans (associated_one_iff_isUnit.mpr uq).symm)

open MvPolynomial UniqueFactorizationMonoid

private theorem w2Factor {k : Type*} [Field k] (P Q : MvPolynomial (Fin 2) k)
    (m n : ℕ) (hm : 0 < m) (hn : 0 < n) (hP : P ≠ 0) (hQ : Q ≠ 0)
    (h : Associated (P ^ n) (Q ^ m)) :
    ∃ (H : MvPolynomial (Fin 2) k) (a b : k), H ≠ 0 ∧ a ≠ 0 ∧ b ≠ 0 ∧
      P = C a * H ^ (m / m.gcd n) ∧ Q = C b * H ^ (n / m.gcd n) := by
  classical
  let d := m.gcd n
  let u := m / d
  let v := n / d
  have hd : 0 < d := Nat.gcd_pos_of_pos_left n hm
  have hmu : u * d = m := Nat.div_mul_cancel (Nat.gcd_dvd_left ..)
  have hnv : v * d = n := Nat.div_mul_cancel (Nat.gcd_dvd_right ..)
  have hu : 0 < u := by by_contra! hz; simp [Nat.eq_zero_of_le_zero hz] at hmu; omega
  have hc : u.Coprime v := Nat.coprime_div_gcd_div_gcd hd
  let := Classical.arbitrary (NormalizedGCDMonoid (MvPolynomial (Fin 2) k))
  let S := normalizedFactors P
  let T := normalizedFactors Q
  have he := (associated_iff_normalizedFactors_eq_normalizedFactors
    (pow_ne_zero n hP) (pow_ne_zero m hQ)).mp h
  rw [normalizedFactors_pow, normalizedFactors_pow] at he
  have hcounts (x) : v * S.count x = u * T.count x := by
    have hh := congrArg (Multiset.count x) he
    simp only [Multiset.count_nsmul] at hh
    change n * S.count x = m * T.count x at hh
    apply Nat.eq_of_mul_eq_mul_left hd
    calc
      d * (v * S.count x) = n * S.count x := by rw [← hnv]; ring
      _ = m * T.count x := hh
      _ = d * (u * T.count x) := by rw [← hmu]; ring
  have hdiv (x) : u ∣ S.count x := hc.dvd_of_dvd_mul_left (hcounts x ▸ dvd_mul_right _ _)
  let Z := S.toFinset ∪ T.toFinset
  let H := ∏ x ∈ Z, x ^ (S.count x / u)
  have hsu : H ^ u = S.prod := by
    rw [Finset.prod_multiset_count_of_subset S Z Finset.subset_union_left]
    dsimp only [H]
    rw [← Finset.prod_pow]
    apply Finset.prod_congr rfl
    intro x _
    rw [← pow_mul, Nat.div_mul_cancel (hdiv x)]
  have htv : H ^ v = T.prod := by
    rw [Finset.prod_multiset_count_of_subset T Z Finset.subset_union_right]
    dsimp only [H]
    rw [← Finset.prod_pow]
    apply Finset.prod_congr rfl
    intro x _
    rw [← pow_mul]
    congr 1
    apply Nat.eq_of_mul_eq_mul_left hu
    calc
      u * (S.count x / u * v) = v * (S.count x / u * u) := by ring
      _ = v * S.count x := by rw [Nat.div_mul_cancel (hdiv x)]
      _ = u * T.count x := hcounts x
  have ap : Associated (H ^ u) P := hsu ▸ prod_normalizedFactors hP
  have aq : Associated (H ^ v) Q := htv ▸ prod_normalizedFactors hQ
  obtain ⟨s, hs⟩ := ap
  obtain ⟨t, ht⟩ := aq
  obtain ⟨a, ha, ea⟩ := isUnit_iff_eq_C_of_isReduced.mp s.isUnit
  obtain ⟨b, hb, eb⟩ := isUnit_iff_eq_C_of_isReduced.mp t.isUnit
  refine ⟨H, a, b, ?_, ha.ne_zero, hb.ne_zero, ?_, ?_⟩
  · intro hh
    exact hP (by rw [← hs, hh, zero_pow hu.ne', zero_mul])
  · rw [← hs, ea, mul_comm]
  · rw [← ht, eb, mul_comm]

open MvPolynomial

private theorem w2_coeff_op {k : Type*} [Field k] (H : MvPolynomial (Fin 2) k)
    (i : Fin 2) (d : Fin 2 →₀ ℕ) :
    (X i * pderiv i H).coeff d = (d i : k) * H.coeff d := by
  classical
  induction H using MvPolynomial.induction_on' with
  | monomial u a =>
    rw [X_mul_pderiv_monomial, coeff_smul, nsmul_eq_mul, coeff_monomial]
    split_ifs with h
    · subst_vars
      rfl
    · simp
  | add p q hp hq =>
    simpa only [map_add, mul_add, MvPolynomial.coeff_add] using congrArg₂ (· + ·) hp hq

private theorem w2_root_homogeneous {k : Type*} [Field k] [CharZero k]
    (H : MvPolynomial (Fin 2) k) (a : k) (d r : ℕ) (ha : a ≠ 0) (hH : H ≠ 0)
    (hp : (C a * H ^ (r + 1)).IsHomogeneous ((r + 1) * d)) :
    H.IsHomogeneous d := by
  classical
  have he := hp.sum_X_mul_pderiv
  simp only [Fin.sum_univ_two, pderiv_C_mul, pderiv_pow, Nat.add_sub_cancel,
    nsmul_eq_mul] at he
  have he' : ((r + 1 : ℕ) : MvPolynomial (Fin 2) k) *
      (X 0 * pderiv 0 H + X 1 * pderiv 1 H) = (((r + 1) * d : ℕ) : MvPolynomial (Fin 2) k) * H := by
    apply mul_left_cancel₀ (mul_ne_zero (C_ne_zero.mpr ha) (pow_ne_zero r hH) : C a * H ^ r ≠ 0)
    linear_combination (norm := (simp only [pow_succ]; ring1)) he
  intro u hu
  have hc := congrArg (fun R : MvPolynomial (Fin 2) k => R.coeff u) he'
  simp only [← C_eq_natCast, coeff_C_mul, MvPolynomial.coeff_add, w2_coeff_op] at hc
  have hcast : (r + 1 : k) * ((u 0 : k) + u 1) = ((r + 1 : k) * d) := by
    apply mul_right_cancel₀ hu
    push_cast at hc
    linear_combination hc
  have hrd : (r + 1 : k) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero r
  have heq : u 0 + u 1 = d := by exact_mod_cast mul_left_cancel₀ hrd hcast
  simpa [Finsupp.weight_eq_sum, Fin.sum_univ_two] using heq

theorem Conjectures.PlanarJacobian.HomogeneousCommonPower : (by
  classical
  exact
    ∀ (k : Type*) [Field k] [CharZero k],
    let A := MvPolynomial (Fin 2) k
    let J : A → A → A := fun P Q =>
      MvPolynomial.pderiv 0 P * MvPolynomial.pderiv 1 Q -
        MvPolynomial.pderiv 1 P * MvPolynomial.pderiv 0 Q
    ∀ (P Q : A) (m n : ℕ), 0 < m → 0 < n →
    P ≠ 0 → Q ≠ 0 → P.IsHomogeneous m → Q.IsHomogeneous n → J P Q = 0 →
    ∃ (H : A) (a b : k), H ≠ 0 ∧ H.IsHomogeneous (Nat.gcd m n) ∧
      a ≠ 0 ∧ b ≠ 0 ∧ P = MvPolynomial.C a * H ^ (m / Nat.gcd m n) ∧
      Q = MvPolynomial.C b * H ^ (n / Nat.gcd m n)) := by
  intro k _ _
  dsimp only
  intro P Q m n hm hn hP hQ hpm hqn hJ
  obtain ⟨H, a, b, hH, ha, hb, eP, eQ⟩ := w2Factor P Q m n hm hn hP hQ
    (w2_associated_of_diff _ _ (pow_ne_zero n hP) (pow_ne_zero m hQ)
      (w2_power_partials hm hn hpm hqn hJ))
  refine ⟨H, a, b, hH, ?_, ha, hb, eP, eQ⟩
  have hmd := Nat.div_mul_cancel (Nat.gcd_dvd_left m n)
  cases he : m / m.gcd n with
  | zero => rw [he, zero_mul] at hmd; omega
  | succ r =>
    rw [he] at hmd eP
    apply w2_root_homogeneous H a _ r ha hH
    rw [← eP, hmd]
    exact hpm
