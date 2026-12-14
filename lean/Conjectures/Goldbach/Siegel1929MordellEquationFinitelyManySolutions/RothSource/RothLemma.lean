import Conjectures.Goldbach.Siegel1929MordellEquationFinitelyManySolutions.RothSource.Wronskian
import Mathlib

-- SPDX-License-Identifier: Apache-2.0
-- Proof source from Goldbach-Proofs, credited to @lapluma86, verified commit 9a27a7c92.
-- Repository revision: 7000415504280c6fe46b4a8e6153e8fc313155f2; original file lean/Conjectures/Goldbach/Roth1955RationalApproximationAlgebraicIrrationals/RothLemma.lean
-- Original SHA256: cf0a7696108573fb1c8a8fe26ca80a876f50393a5d7bbf156d70ffd683a6fa04.
-- Adaptation: change module and namespace names only; see the repository LICENSE.


namespace Conjectures.Goldbach.Siegel1929MordellEquationFinitelyManySolutions.Roth1955

open scoped BigOperators

/-! ### 1-variable polynomial isomorphism and Roth's Lemma base case (m = 1) -/

lemma degreeOf_map_le {m : ℕ} {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (P : MvPolynomial (Fin m) R) (j : Fin m) :
    (MvPolynomial.map f P).degreeOf j ≤ P.degreeOf j := by
  rw [degreeOf_le_iff]
  intro a ha
  have hne : f (P.coeff a) ≠ 0 := by
    rw [← MvPolynomial.coeff_map]
    exact MvPolynomial.mem_support_iff.mp ha
  have haP : a ∈ P.support := MvPolynomial.mem_support_iff.mpr fun h0 => hne (by rw [h0, map_zero])
  exact le_degreeOf_of_mem_support j haP

noncomputable def mvToPoly1 {R : Type*} [CommRing R] :
    MvPolynomial (Fin 1) R →+* Polynomial R :=
  MvPolynomial.eval₂Hom Polynomial.C (fun _ => Polynomial.X)

noncomputable def polyToMv1 {R : Type*} [CommRing R] :
    Polynomial R →+* MvPolynomial (Fin 1) R :=
  Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X 0)

lemma mvToPoly1_polyToMv1 {R : Type*} [CommRing R] (f : Polynomial R) :
    mvToPoly1 (polyToMv1 f) = f := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq => simp [map_add, hp, hq]
  | monomial n a =>
    simp [mvToPoly1, polyToMv1, Polynomial.C_mul_X_pow_eq_monomial]

lemma polyToMv1_mvToPoly1 {R : Type*} [CommRing R] (P : MvPolynomial (Fin 1) R) :
    polyToMv1 (mvToPoly1 P) = P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [mvToPoly1, polyToMv1]
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p i hp =>
    have hi : i = 0 := Subsingleton.elim i 0
    subst hi
    rw [map_mul, map_mul, hp]
    congr 1
    simp [mvToPoly1, polyToMv1]

lemma mvToPoly1_injective {R : Type*} [CommRing R] :
    Function.Injective (mvToPoly1 (R := R)) :=
  Function.LeftInverse.injective polyToMv1_mvToPoly1

lemma mvToPoly1_map {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (P : MvPolynomial (Fin 1) R) :
    mvToPoly1 (MvPolynomial.map f P) = (mvToPoly1 P).map f := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [mvToPoly1]
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p i hp =>
    have hi : i = 0 := Subsingleton.elim i 0
    subst hi
    rw [map_mul, map_mul, hp, map_mul, Polynomial.map_mul]
    congr 1
    simp [mvToPoly1]

lemma coeff_mvToPoly1 {R : Type*} [CommRing R] (P : MvPolynomial (Fin 1) R) (k : ℕ) :
    (mvToPoly1 P).coeff k = P.coeff (Finsupp.single 0 k) := by
  induction P using MvPolynomial.induction_on' with
  | monomial a c =>
    have ha : a = Finsupp.single 0 (a 0) :=
      Finsupp.ext fun j => by rw [Subsingleton.elim j 0]; simp
    rw [ha]
    have hmon : mvToPoly1 (MvPolynomial.monomial (Finsupp.single 0 (a 0)) c) =
        Polynomial.monomial (a 0) c := by
      rw [MvPolynomial.monomial_eq, Finsupp.prod_single_index (by simp)]
      simp [mvToPoly1, Polynomial.C_mul_X_pow_eq_monomial]
    rw [hmon, Polynomial.coeff_monomial, MvPolynomial.coeff_monomial]
    by_cases h : a 0 = k
    · subst h; simp
    · have hne : Finsupp.single (0 : Fin 1) (a 0) ≠ Finsupp.single 0 k := by
        intro heq
        exact h (by simpa using congrArg (fun f : Fin 1 →₀ ℕ => f 0) heq)
      simp [h, hne]
  | add p q hp hq => simp [map_add, hp, hq]

lemma leadingCoeff_natAbs_le_polyL1 (P : MvPolynomial (Fin 1) ℤ) :
    (mvToPoly1 P).leadingCoeff.natAbs ≤ polyL1 P := by
  by_cases hP : P = 0
  · simp [hP, polyL1_zero]
  · have hf : mvToPoly1 P ≠ 0 := fun h => hP (mvToPoly1_injective (by rwa [map_zero]))
    let n := (mvToPoly1 P).natDegree
    have hlc_ne : (mvToPoly1 P).coeff n ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hf
    dsimp only [Polynomial.leadingCoeff]
    rw [coeff_mvToPoly1] at hlc_ne ⊢
    have hmem : Finsupp.single (0 : Fin 1) n ∈ P.support := MvPolynomial.mem_support_iff.mpr hlc_ne
    exact Finset.single_le_sum (f := fun b => (P.coeff b).natAbs) (fun _ _ => Nat.zero_le _) hmem

lemma prime_dvd_mul_of_coprime_linear {p : ℤ} {q : ℕ} (hcop : p.natAbs.Coprime q)
    {l : ℕ} (hl : Nat.Prime l) (R : Polynomial ℤ)
    (hdvd : ∀ k, (l : ℤ) ∣ ((Polynomial.C (q : ℤ) * Polynomial.X - Polynomial.C p) * R).coeff k) :
    ∀ k, (l : ℤ) ∣ R.coeff k := by
  haveI : Fact (Nat.Prime l) := ⟨hl⟩
  let φ : ℤ →+* ZMod l := Int.castRingHom (ZMod l)
  let L : Polynomial ℤ := Polynomial.C (q : ℤ) * Polynomial.X - Polynomial.C p
  have hLR0 : (L * R).map φ = 0 := by
    ext k
    rw [Polynomial.coeff_map, Polynomial.coeff_zero]
    obtain ⟨m, hm⟩ := hdvd k
    rw [hm, map_mul]
    simp [φ]
  rw [Polynomial.map_mul] at hLR0
  have hL_ne : L.map φ ≠ 0 := by
    intro hL0
    have hc1 := congrArg (fun f : Polynomial (ZMod l) => f.coeff 1) hL0
    have hc0 := congrArg (fun f : Polynomial (ZMod l) => f.coeff 0) hL0
    simp only [L, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X,
      Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X_one, Polynomial.coeff_X_zero,
      Polynomial.coeff_C_zero, Polynomial.coeff_C_succ, mul_one, mul_zero, sub_zero, zero_sub,
      Polynomial.coeff_zero, neg_eq_zero, φ, Int.coe_castRingHom] at hc1 hc0
    have hq_dvd : l ∣ q := (ZMod.natCast_eq_zero_iff q l).mp (by simpa using hc1)
    have hp_dvd : (l : ℤ) ∣ p := (ZMod.intCast_zmod_eq_zero_iff_dvd p l).mp hc0
    have hp_nat : l ∣ p.natAbs := Int.natCast_dvd.mp hp_dvd
    have hg : l ∣ Nat.gcd p.natAbs q := Nat.dvd_gcd hp_nat hq_dvd
    rw [hcop.gcd_eq_one] at hg
    exact hl.not_dvd_one hg
  have hR0 : R.map φ = 0 := (mul_eq_zero.mp hLR0).resolve_left hL_ne
  intro k
  have hk := congrArg (fun f : Polynomial (ZMod l) => f.coeff k) hR0
  simp only [Polynomial.coeff_map, Polynomial.coeff_zero, φ, Int.coe_castRingHom] at hk
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd (R.coeff k) l).mp hk

lemma prime_dvd_pow_mul_of_coprime_linear {p : ℤ} {q : ℕ} (hcop : p.natAbs.Coprime q)
    {l : ℕ} (hl : Nat.Prime l) :
    ∀ (r : ℕ) (R : Polynomial ℤ),
      (∀ k, (l : ℤ) ∣ ((Polynomial.C (q : ℤ) * Polynomial.X - Polynomial.C p) ^ r * R).coeff k) →
      ∀ k, (l : ℤ) ∣ R.coeff k
  | 0, R, h => by simpa using h
  | r + 1, R, h => by
    have h1 : ∀ k, (l : ℤ) ∣ ((Polynomial.C (q : ℤ) * Polynomial.X - Polynomial.C p) *
        ((Polynomial.C (q : ℤ) * Polynomial.X - Polynomial.C p) ^ r * R)).coeff k := by
      intro k
      have heq : (Polynomial.C (q : ℤ) * Polynomial.X - Polynomial.C p) *
          ((Polynomial.C (q : ℤ) * Polynomial.X - Polynomial.C p) ^ r * R) =
          (Polynomial.C (q : ℤ) * Polynomial.X - Polynomial.C p) ^ (r + 1) * R := by ring
      rw [heq]
      exact h k
    exact prime_dvd_pow_mul_of_coprime_linear hcop hl r R
      (prime_dvd_mul_of_coprime_linear hcop hl _ h1)

lemma linear_pow_dvd_int_of_rat {p : ℤ} {q : ℕ} (hcop : p.natAbs.Coprime q) (r : ℕ)
    (P : Polynomial ℤ)
    (hdvd : ((Polynomial.C (q : ℤ) * Polynomial.X - Polynomial.C p) ^ r).map (Int.castRingHom ℚ) ∣
      P.map (Int.castRingHom ℚ)) :
    (Polynomial.C (q : ℤ) * Polynomial.X - Polynomial.C p) ^ r ∣ P := by
  let L : Polynomial ℤ := Polynomial.C (q : ℤ) * Polynomial.X - Polynomial.C p
  obtain ⟨Q_rat, hQ_rat⟩ := hdvd
  let D : ℕ := ∏ k ∈ Q_rat.support, (Q_rat.coeff k).den
  have hD_pos : 0 < D := Finset.prod_pos fun k _ => (Q_rat.coeff k).pos
  have hD_clear : ∀ k : ℕ, ∃ z : ℤ, (D : ℚ) * Q_rat.coeff k = (z : ℚ) := by
    intro k
    by_cases hk : k ∈ Q_rat.support
    · have hdiv : (Q_rat.coeff k).den ∣ D := Finset.dvd_prod_of_mem _ hk
      obtain ⟨t, ht⟩ := hdiv
      refine ⟨(t : ℤ) * (Q_rat.coeff k).num, ?_⟩
      rw [ht, Nat.cast_mul, mul_comm ((Q_rat.coeff k).den : ℚ), mul_assoc,
        mul_comm ((Q_rat.coeff k).den : ℚ) (Q_rat.coeff k), Rat.mul_den_eq_num]
      push_cast; rfl
    · refine ⟨0, ?_⟩
      rw [Polynomial.notMem_support_iff.mp hk, mul_zero, Int.cast_zero]
  choose z hz using hD_clear
  let Q_int : Polynomial ℤ := ∑ k ∈ Q_rat.support, Polynomial.monomial k (z k)
  have hQ_map : Q_int.map (Int.castRingHom ℚ) = Polynomial.C (D : ℚ) * Q_rat := by
    ext k
    rw [Polynomial.coeff_map, Polynomial.coeff_C_mul]
    have hsum_c : Q_int.coeff k = ∑ b ∈ Q_rat.support, (Polynomial.monomial b (z b)).coeff k :=
      map_sum (Polynomial.lcoeff ℤ k) (fun b => Polynomial.monomial b (z b)) Q_rat.support
    rw [hsum_c]
    simp only [Polynomial.coeff_monomial]
    by_cases hk : k ∈ Q_rat.support
    · rw [Finset.sum_eq_single k]
      · simp only [Finsupp.single_eq_same, Int.coe_castRingHom]
        exact (hz k).symm
      · intro b _ hb; simp [hb]
      · intro h; exact absurd hk h
    · rw [Finset.sum_eq_zero (fun b hb => by simp [show b ≠ k from fun h => hk (h ▸ hb)])]
      rw [Polynomial.notMem_support_iff.mp hk, mul_zero]
      simp
  have hEq_int : Polynomial.C (D : ℤ) * P = L ^ r * Q_int := by
    apply Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective
    simp only [Polynomial.map_mul, Polynomial.map_C, Int.coe_castRingHom, Int.cast_natCast, hQ_map]
    calc Polynomial.C (D : ℚ) * P.map (Int.castRingHom ℚ)
        = Polynomial.C (D : ℚ) * ((L ^ r).map (Int.castRingHom ℚ) * Q_rat) := by rw [hQ_rat]
      _ = (L ^ r).map (Int.castRingHom ℚ) * (Polynomial.C (D : ℚ) * Q_rat) := by ring
  have hstep : ∀ (n : ℕ) (R : Polynomial ℤ), 0 < n →
      Polynomial.C (n : ℤ) * P = L ^ r * R → L ^ r ∣ P := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro R hn hEq
      by_cases hn1 : n = 1
      · subst hn1; simp only [Nat.cast_one, map_one, one_mul] at hEq; exact ⟨R, hEq⟩
      · have hgt1 : 1 < n := by omega
        obtain ⟨l, hl_prime, hl_dvd⟩ := Nat.exists_prime_and_dvd (Nat.ne_of_gt hgt1)
        obtain ⟨n', hn'⟩ := hl_dvd
        have hn'_pos : 0 < n' := by
          by_contra h0; push_neg at h0
          have : n' = 0 := Nat.eq_zero_of_le_zero h0
          rw [this, mul_zero] at hn'; omega
        have hn'_lt : n' < n := by
          have := hl_prime.two_le
          nlinarith
        have hLR_dvd : ∀ k, (l : ℤ) ∣ (L ^ r * R).coeff k := by
          intro k
          rw [← hEq, Polynomial.coeff_C_mul, hn', Nat.cast_mul, mul_assoc]
          exact dvd_mul_right _ _
        have hR_dvd := prime_dvd_pow_mul_of_coprime_linear hcop hl_prime r R hLR_dvd
        let R' : Polynomial ℤ := ∑ k ∈ R.support, Polynomial.monomial k (R.coeff k / (l : ℤ))
        have hR_eq : R = Polynomial.C (l : ℤ) * R' := by
          ext k
          rw [Polynomial.coeff_C_mul]
          have hsum_c : R'.coeff k = ∑ b ∈ R.support, (Polynomial.monomial b (R.coeff b / (l : ℤ))).coeff k :=
            map_sum (Polynomial.lcoeff ℤ k) (fun b => Polynomial.monomial b (R.coeff b / (l : ℤ))) R.support
          rw [hsum_c]
          simp only [Polynomial.coeff_monomial]
          by_cases hk : k ∈ R.support
          · rw [Finset.sum_eq_single k]
            · simp only [Finsupp.single_eq_same]
              exact (Int.mul_ediv_cancel' (hR_dvd k)).symm
            · intro b _ hb; simp [hb]
            · intro h; exact absurd hk h
          · rw [Finset.sum_eq_zero (fun b hb => by simp [show b ≠ k from fun h => hk (h ▸ hb)])]
            rw [Polynomial.notMem_support_iff.mp hk, mul_zero]
        have hEq' : Polynomial.C (n' : ℤ) * P = L ^ r * R' := by
          have hl_ne : Polynomial.C (l : ℤ) ≠ 0 := by
            intro h0
            have := congrArg (fun f : Polynomial ℤ => f.coeff 0) h0
            simp only [Polynomial.coeff_C_zero, Polynomial.coeff_zero] at this
            have := hl_prime.ne_zero
            omega
          apply mul_left_cancel₀ hl_ne
          calc Polynomial.C (l : ℤ) * (Polynomial.C (n' : ℤ) * P)
              = Polynomial.C (n : ℤ) * P := by rw [hn', Nat.cast_mul, map_mul, mul_assoc]
            _ = L ^ r * R := hEq
            _ = L ^ r * (Polynomial.C (l : ℤ) * R') := by rw [hR_eq]
            _ = Polynomial.C (l : ℤ) * (L ^ r * R') := by ring
        exact ih n' hn'_lt R' hn'_pos hEq'
  exact hstep D Q_int hD_pos hEq_int

/-- Base case m = 1 of Roth's Lemma:
for a nonzero 1-variable integer polynomial P of degree <= d and coprime p/q,
if L1(P) < q^(ω * d), then ind(P; p/q, d) < ω. -/
theorem roth_lemma_one {P : MvPolynomial (Fin 1) ℤ} (hP : P ≠ 0)
    {d : ℕ} (hd : 0 < d) (hdeg : P.degreeOf 0 ≤ d)
    {p : ℤ} {q : ℕ} (hq : 0 < q) (hcop : p.natAbs.Coprime q)
    {ω : ℝ} (hω : 0 < ω)
    (hbig : (polyL1 P : ℝ) < (q : ℝ) ^ (ω * (d : ℝ))) :
    polyIndex (MvPolynomial.map (Int.castRingHom ℝ) P)
      (fun _ => (p : ℝ) / (q : ℝ)) (fun _ => d) < ω := by
  let PR : MvPolynomial (Fin 1) ℝ := MvPolynomial.map (Int.castRingHom ℝ) P
  let PQ : MvPolynomial (Fin 1) ℚ := MvPolynomial.map (Int.castRingHom ℚ) P
  have hPR_ne : PR ≠ 0 := by
    intro h0
    apply hP
    exact MvPolynomial.map_injective (Int.castRingHom ℝ) Int.cast_injective (by rwa [map_zero])
  let ξR : Fin 1 → ℝ := fun _ => (p : ℝ) / (q : ℝ)
  let ξQ : Fin 1 → ℚ := fun _ => (p : ℚ) / (q : ℚ)
  obtain ⟨i₀, _, hi₀_ne, hi₀_wt⟩ := exists_hasseDeriv_ne_zero_of_polyIndex hPR_ne ξR (fun _ => d)
  let r : ℕ := i₀ 0
  have hind_eq : polyIndex PR ξR (fun _ => d) = (r : ℝ) / (d : ℝ) := by
    rw [← hi₀_wt]
    simp [indexWeight, r]
  have hvanQ : ∀ k : ℕ, k < r → MvPolynomial.eval ξQ (hasseDeriv (fun _ => k) PQ) = 0 := by
    intro k hk
    have hwt_lt : indexWeight (fun _ : Fin 1 => d) (fun _ : Fin 1 => k) < polyIndex PR ξR (fun _ => d) := by
      rw [hind_eq]
      simp only [indexWeight, Fin.sum_univ_one]
      have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
      exact div_lt_div_of_pos_right (by exact_mod_cast hk) hdpos
    have hevR := hasseDeriv_eval_eq_zero_of_lt_polyIndex (P := PR) (ξ := ξR) (d := fun _ => d) hwt_lt
    have hPR_eq : PR = MvPolynomial.map (Rat.castHom ℝ) PQ := by
      simp only [PR, PQ, MvPolynomial.map_map]
      congr 1
    rw [hPR_eq, ← hasseDeriv_map] at hevR
    have hcast : MvPolynomial.eval ξR (MvPolynomial.map (Rat.castHom ℝ) (hasseDeriv (fun _ => k) PQ)) =
        ((MvPolynomial.eval ξQ (hasseDeriv (fun _ => k) PQ) : ℚ) : ℝ) := by
      have hξ : ξR = (Rat.castHom ℝ) ∘ ξQ := funext fun _ => by simp [ξR, ξQ]
      rw [MvPolynomial.eval_map, hξ]
      change MvPolynomial.eval₂ (Rat.castHom ℝ) (Rat.castHom ℝ ∘ ξQ) (hasseDeriv (fun _ => k) PQ) =
        Rat.castHom ℝ (MvPolynomial.eval₂ (RingHom.id ℚ) ξQ (hasseDeriv (fun _ => k) PQ))
      simpa [Function.comp_def] using
        (MvPolynomial.hom_eval₂ (hasseDeriv (fun _ => k) PQ) (RingHom.id ℚ) (Rat.castHom ℝ) ξQ).symm
    rw [hcast] at hevR
    exact Rat.cast_eq_zero.mp hevR
  have hdegQ : ∀ j : Fin 1, PQ.degreeOf j ≤ d := by
    intro j
    have hj : j = 0 := Subsingleton.elim j 0
    subst hj
    exact (degreeOf_map_le _ _ _).trans hdeg
  have htay := taylor_polynomial PQ (fun _ => d) hdegQ ξQ
  have huni := congrArg mvToPoly1 htay
  rw [mvToPoly1_map] at huni
  let L : Polynomial ℤ := Polynomial.C (q : ℤ) * Polynomial.X - Polynomial.C p
  have hqQ_ne : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hq)
  have hL_rat : (L.map (Int.castRingHom ℚ)) =
      Polynomial.C (q : ℚ) * (Polynomial.X - Polynomial.C ((p : ℚ) / (q : ℚ))) := by
    ext k
    simp only [L, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X,
      Int.coe_castRingHom, Int.cast_natCast, mul_sub, ← map_mul]
    rw [mul_div_cancel₀ _ hqQ_ne]
  have hdvd_rat : (L ^ r).map (Int.castRingHom ℚ) ∣ (mvToPoly1 P).map (Int.castRingHom ℚ) := by
    rw [Polynomial.map_pow, hL_rat, mul_pow, ← Polynomial.C_pow]
    have hdivX : (Polynomial.X - Polynomial.C ((p : ℚ) / (q : ℚ))) ^ r ∣ (mvToPoly1 P).map (Int.castRingHom ℚ) := by
      rw [huni, map_sum]
      refine Finset.dvd_sum fun i hi => ?_
      have hi0 : i 0 ≤ d := mem_degBox.mp hi 0
      by_cases hlt : i 0 < r
      · have hi_eq : i = fun _ => i 0 := funext fun j => by rw [Subsingleton.elim j 0]
        rw [hi_eq, hvanQ (i 0) hlt, map_zero, zero_mul, map_zero]
        exact dvd_zero _
      · push_neg at hlt
        rw [map_mul, Fin.prod_univ_one, map_pow, map_sub]
        simp only [mvToPoly1, MvPolynomial.eval₂Hom_X', MvPolynomial.eval₂Hom_C, ξQ]
        refine dvd_mul_of_dvd_right ?_ _
        exact pow_dvd_pow _ hlt
    obtain ⟨Q₀, hQ₀⟩ := hdivX
    refine ⟨Polynomial.C ((q : ℚ) ^ r)⁻¹ * Q₀, ?_⟩
    rw [hQ₀]
    have hqpow : (q : ℚ) ^ r ≠ 0 := pow_ne_zero r hqQ_ne
    symm
    calc Polynomial.C ((q : ℚ) ^ r) * (Polynomial.X - Polynomial.C ((p : ℚ) / (q : ℚ))) ^ r *
          (Polynomial.C ((q : ℚ) ^ r)⁻¹ * Q₀)
        = (Polynomial.C ((q : ℚ) ^ r) * Polynomial.C ((q : ℚ) ^ r)⁻¹) *
            ((Polynomial.X - Polynomial.C ((p : ℚ) / (q : ℚ))) ^ r * Q₀) := by ring
      _ = (Polynomial.X - Polynomial.C ((p : ℚ) / (q : ℚ))) ^ r * Q₀ := by
            rw [← map_mul, mul_inv_cancel₀ hqpow, map_one, one_mul]
  obtain ⟨Q₀, hQ₀⟩ := linear_pow_dvd_int_of_rat hcop r (mvToPoly1 P) hdvd_rat
  have hf_ne : mvToPoly1 P ≠ 0 := fun h => hP (mvToPoly1_injective (by rwa [map_zero]))
  have hQ₀_ne : Q₀ ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hQ₀; exact hf_ne hQ₀
  have hL_lc : L.leadingCoeff = (q : ℤ) := by
    have hqZ_ne : (q : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (Nat.ne_of_gt hq)
    have hdeg1 : L.natDegree = 1 := by
      refine Polynomial.natDegree_eq_of_le_of_coeff_ne_zero ?_ ?_
      · dsimp only [L]
        refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ (by simp))
        exact (Polynomial.natDegree_mul_le).trans (by simp)
      · simp only [L, Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X_one,
          Polynomial.coeff_C_succ, mul_one, sub_zero]
        exact hqZ_ne
    dsimp only [Polynomial.leadingCoeff]
    rw [hdeg1]
    simp only [L, Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X_one,
      Polynomial.coeff_C_succ, mul_one, sub_zero]
  have hlc_eq : (mvToPoly1 P).leadingCoeff = (q : ℤ) ^ r * Q₀.leadingCoeff := by
    rw [hQ₀, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_pow, hL_lc]
  have hqr_le : q ^ r ≤ polyL1 P := by
    have hQlc : 1 ≤ Q₀.leadingCoeff.natAbs :=
      Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr (Polynomial.leadingCoeff_ne_zero.mpr hQ₀_ne))
    calc q ^ r = q ^ r * 1 := (mul_one _).symm
      _ ≤ q ^ r * Q₀.leadingCoeff.natAbs := Nat.mul_le_mul_left _ hQlc
      _ = ((q : ℤ) ^ r * Q₀.leadingCoeff).natAbs := by
            rw [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
      _ = (mvToPoly1 P).leadingCoeff.natAbs := by rw [← hlc_eq]
      _ ≤ polyL1 P := leadingCoeff_natAbs_le_polyL1 P
  have hL1_ge1 : (1 : ℝ) ≤ (polyL1 P : ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.ne_of_gt (polyL1_pos_iff.mpr hP))
  have hq_gt1 : (1 : ℝ) < (q : ℝ) := by
    by_contra hle
    push_neg at hle
    have hq1 : (q : ℝ) = 1 := le_antisymm hle (by exact_mod_cast hq)
    rw [hq1, Real.one_rpow] at hbig
    linarith
  have hpow_lt : (q : ℝ) ^ (r : ℝ) < (q : ℝ) ^ (ω * (d : ℝ)) := by
    rw [Real.rpow_natCast]
    exact lt_of_le_of_lt (by exact_mod_cast hqr_le) hbig
  have hr_lt : (r : ℝ) < ω * (d : ℝ) := (Real.rpow_lt_rpow_left_iff hq_gt1).mp hpow_lt
  rw [hind_eq]
  have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  exact (div_lt_iff₀ hdpos).mpr hr_lt

/-! ### Disjoint-variable splitting (Fin m and Fin 1 inside Fin (m + 1)) -/

noncomputable def embedInit {m : ℕ} {R : Type*} [CommRing R] :
    MvPolynomial (Fin m) R →ₐ[R] MvPolynomial (Fin (m + 1)) R :=
  MvPolynomial.rename Fin.castSucc

noncomputable def embedLast {m : ℕ} {R : Type*} [CommRing R] :
    MvPolynomial (Fin 1) R →ₐ[R] MvPolynomial (Fin (m + 1)) R :=
  MvPolynomial.rename (fun _ => Fin.last m)

noncomputable def expInit {m : ℕ} (a : Fin (m + 1) →₀ ℕ) : Fin m →₀ ℕ :=
  toExp fun j => a j.castSucc

noncomputable def expLast {m : ℕ} (a : Fin (m + 1) →₀ ℕ) : Fin 1 →₀ ℕ :=
  toExp fun _ => a (Fin.last m)

lemma mapDomain_castSucc_apply {m : ℕ} (u : Fin m →₀ ℕ) (i : Fin m) :
    Finsupp.mapDomain Fin.castSucc u i.castSucc = u i := by
  rw [Finsupp.mapDomain_apply, Finsupp.sum]
  by_cases hi : i ∈ u.support
  · rw [Finset.sum_eq_single i]
    · simp
    · intro b _ hb
      simp [Finsupp.single_apply, Fin.castSucc_inj, hb]
    · intro h; exact absurd hi h
  · rw [Finset.sum_eq_zero, Finsupp.notMem_support_iff.mp hi]
    intro b hb
    have hne : b ≠ i := fun h => hi (h ▸ hb)
    simp [Finsupp.single_apply, Fin.castSucc_inj, hne]

lemma mapDomain_castSucc_add_last {m : ℕ} (a : Fin (m + 1) →₀ ℕ) :
    Finsupp.mapDomain Fin.castSucc (expInit a) +
      Finsupp.mapDomain (fun _ : Fin 1 => Fin.last m) (expLast a) = a := by
  ext j
  refine Fin.lastCases ?_ ?_ j
  · simp only [Finsupp.coe_add, Pi.add_apply]
    have h1 : Finsupp.mapDomain Fin.castSucc (expInit a) (Fin.last m) = 0 := by
      rw [Finsupp.mapDomain_notin_range]
      rintro ⟨i, hi⟩
      exact Fin.castSucc_ne_last i hi
    have h2 : Finsupp.mapDomain (fun _ : Fin 1 => Fin.last m) (expLast a) (Fin.last m) = a (Fin.last m) := by
      have hsingle : expLast a = Finsupp.single 0 (a (Fin.last m)) :=
        Finsupp.ext fun u => by rw [Subsingleton.elim u 0]; simp [expLast]
      rw [hsingle, Finsupp.mapDomain_single, Finsupp.single_eq_same]
    rw [h1, h2, zero_add]
  · intro i
    simp only [Finsupp.coe_add, Pi.add_apply]
    have h1 : Finsupp.mapDomain Fin.castSucc (expInit a) i.castSucc = a i.castSucc := by
      rw [mapDomain_castSucc_apply]
      simp [expInit]
    have h2 : Finsupp.mapDomain (fun _ : Fin 1 => Fin.last m) (expLast a) i.castSucc = 0 := by
      rw [Finsupp.mapDomain_of_notMem_range]
      rintro ⟨_, hi⟩
      exact Fin.castSucc_ne_last i hi.symm
    rw [h1, h2, add_zero]

lemma coeff_embedInit_mul_embedLast {m : ℕ} {R : Type*} [CommRing R]
    (U : MvPolynomial (Fin m) R) (V : MvPolynomial (Fin 1) R) (a : Fin (m + 1) →₀ ℕ) :
    (embedInit U * embedLast V).coeff a = U.coeff (expInit a) * V.coeff (expLast a) := by
  have hmon : ∀ (u : Fin m →₀ ℕ) (c : R) (v : Fin 1 →₀ ℕ) (d : R),
      (embedInit (MvPolynomial.monomial u c) * embedLast (MvPolynomial.monomial v d)).coeff a =
        (MvPolynomial.monomial u c).coeff (expInit a) *
          (MvPolynomial.monomial v d).coeff (expLast a) := by
    intro u c v d
    simp only [embedInit, embedLast, MvPolynomial.rename_monomial, MvPolynomial.monomial_mul_monomial,
      MvPolynomial.coeff_monomial]
    have hiff : (Finsupp.mapDomain Fin.castSucc u + Finsupp.mapDomain (fun _ : Fin 1 => Fin.last m) v = a) ↔
        (u = expInit a ∧ v = expLast a) := by
      constructor
      · intro h
        constructor
        · ext j
          have hj := congrArg (fun f : Fin (m + 1) →₀ ℕ => f j.castSucc) h
          simp only [Finsupp.coe_add, Pi.add_apply, mapDomain_castSucc_apply] at hj
          have h2 : Finsupp.mapDomain (fun _ : Fin 1 => Fin.last m) v j.castSucc = 0 := by
            rw [Finsupp.mapDomain_of_notMem_range]
            rintro ⟨_, hi⟩; exact Fin.castSucc_ne_last j hi.symm
          rw [h2, add_zero] at hj
          simpa [expInit] using hj
        · refine Finsupp.ext fun j => ?_
          rw [Subsingleton.elim j 0]
          have hj := congrArg (fun f : Fin (m + 1) →₀ ℕ => f (Fin.last m)) h
          simp only [Finsupp.coe_add, Pi.add_apply] at hj
          have h1 : Finsupp.mapDomain Fin.castSucc u (Fin.last m) = 0 := by
            rw [Finsupp.mapDomain_of_notMem_range]
            rintro ⟨i, hi⟩; exact Fin.castSucc_ne_last i hi
          have hv_single : v = Finsupp.single 0 (v 0) :=
            Finsupp.ext fun x => by rw [Subsingleton.elim x 0]; simp
          have h2 : Finsupp.mapDomain (fun _ : Fin 1 => Fin.last m) v (Fin.last m) = v 0 := by
            conv_lhs => rw [hv_single]
            rw [Finsupp.mapDomain_single, Finsupp.single_eq_same]
          rw [h1, h2, zero_add] at hj
          simpa [expLast] using hj
      · rintro ⟨rfl, rfl⟩
        exact mapDomain_castSucc_add_last a
    by_cases h1 : u = expInit a
    · by_cases h2 : v = expLast a
      · rw [if_pos (hiff.mpr ⟨h1, h2⟩), if_pos h1, if_pos h2]
      · rw [if_neg (fun h => h2 (hiff.mp h).2), if_pos h1, if_neg h2, mul_zero]
    · rw [if_neg (fun h => h1 (hiff.mp h).1), if_neg h1, zero_mul]
  induction U using MvPolynomial.induction_on' with
  | monomial u c =>
    induction V using MvPolynomial.induction_on' with
    | monomial v d => exact hmon u c v d
    | add V₁ V₂ ih₁ ih₂ => simp [map_add, mul_add, ih₁, ih₂]
  | add U₁ U₂ ih₁ ih₂ => simp [map_add, add_mul, ih₁, ih₂]

lemma hasseDeriv_embedInit_mul_embedLast {m : ℕ} {R : Type*} [CommRing R]
    (i : Fin (m + 1) → ℕ) (U : MvPolynomial (Fin m) R) (V : MvPolynomial (Fin 1) R) :
    hasseDeriv i (embedInit U * embedLast V) =
      embedInit (hasseDeriv (fun j => i j.castSucc) U) *
        embedLast (hasseDeriv (fun _ => i (Fin.last m)) V) := by
  ext k
  rw [coeff_hasseDeriv, coeff_embedInit_mul_embedLast, coeff_embedInit_mul_embedLast,
    coeff_hasseDeriv, coeff_hasseDeriv]
  have hinit : expInit (k + toExp i) = expInit k + toExp (fun j => i j.castSucc) := by
    ext j; simp [expInit]
  have hlast : expLast (k + toExp i) = expLast k + toExp (fun _ => i (Fin.last m)) :=
    Finsupp.ext fun j => by rw [Subsingleton.elim j 0]; simp [expLast]
  rw [hinit, hlast, Fin.prod_univ_castSucc, Fin.prod_univ_one]
  simp only [expInit, expLast, toExp_apply]
  ring

lemma eval_embedInit_mul_embedLast {m : ℕ} {R : Type*} [CommRing R]
    (ξ : Fin (m + 1) → R) (U : MvPolynomial (Fin m) R) (V : MvPolynomial (Fin 1) R) :
    MvPolynomial.eval ξ (embedInit U * embedLast V) =
      MvPolynomial.eval (fun j => ξ j.castSucc) U * MvPolynomial.eval (fun _ => ξ (Fin.last m)) V := by
  simp only [map_mul, embedInit, embedLast, MvPolynomial.eval_rename]
  rfl

lemma embedInit_mul_embedLast_ne_zero {m : ℕ} {R : Type*} [CommRing R] [NoZeroDivisors R]
    {U : MvPolynomial (Fin m) R} {V : MvPolynomial (Fin 1) R} (hU : U ≠ 0) (hV : V ≠ 0) :
    embedInit U * embedLast V ≠ 0 := by
  intro h0
  obtain ⟨u, hu⟩ := MvPolynomial.support_nonempty.mpr hU
  obtain ⟨v, hv⟩ := MvPolynomial.support_nonempty.mpr hV
  let a : Fin (m + 1) →₀ ℕ := toExp (Fin.snoc (fun j => u j) (v 0))
  have ha := congrArg (fun f : MvPolynomial (Fin (m + 1)) R => f.coeff a) h0
  rw [coeff_embedInit_mul_embedLast] at ha
  change U.coeff (expInit a) * V.coeff (expLast a) = 0 at ha
  have hu_eq : expInit a = u := by ext j; simp [expInit, a]
  have hv_eq : expLast a = v := Finsupp.ext fun j => by rw [Subsingleton.elim j 0]; simp [expLast, a]
  rw [hu_eq, hv_eq] at ha
  exact mul_ne_zero (MvPolynomial.mem_support_iff.mp hu) (MvPolynomial.mem_support_iff.mp hv) ha

lemma polyIndex_embedInit_mul_embedLast {m : ℕ}
    {U : MvPolynomial (Fin m) ℝ} {V : MvPolynomial (Fin 1) ℝ}
    (hU : U ≠ 0) (hV : V ≠ 0) (ξ : Fin (m + 1) → ℝ) (d : Fin (m + 1) → ℕ) :
    polyIndex (embedInit U * embedLast V) ξ d =
      polyIndex U (fun j => ξ j.castSucc) (fun j => d j.castSucc) +
        polyIndex V (fun _ => ξ (Fin.last m)) (fun _ => d (Fin.last m)) := by
  have hW : embedInit U * embedLast V ≠ 0 := embedInit_mul_embedLast_ne_zero hU hV
  apply le_antisymm
  · obtain ⟨i₁, _, hi₁_ne, hi₁_wt⟩ :=
      exists_hasseDeriv_ne_zero_of_polyIndex hU (fun j => ξ j.castSucc) (fun j => d j.castSucc)
    obtain ⟨i₂, _, hi₂_ne, hi₂_wt⟩ :=
      exists_hasseDeriv_ne_zero_of_polyIndex hV (fun _ => ξ (Fin.last m)) (fun _ => d (Fin.last m))
    let i : Fin (m + 1) → ℕ := Fin.snoc i₁ (i₂ 0)
    have hne : MvPolynomial.eval ξ (hasseDeriv i (embedInit U * embedLast V)) ≠ 0 := by
      rw [hasseDeriv_embedInit_mul_embedLast, eval_embedInit_mul_embedLast]
      have h1 : (fun j : Fin m => i j.castSucc) = i₁ := funext fun j => by simp [i]
      have h2 : (fun _ : Fin 1 => i (Fin.last m)) = i₂ := funext fun j => by
        rw [Subsingleton.elim j 0]; simp [i]
      rw [h1, h2]
      exact mul_ne_zero hi₁_ne hi₂_ne
    have hle := polyIndex_le_of_hasseDeriv_ne_zero (d := d) hne
    have hwt : indexWeight d i =
        indexWeight (fun j => d j.castSucc) i₁ + indexWeight (fun _ => d (Fin.last m)) i₂ := by
      rw [indexWeight, Fin.sum_univ_castSucc]
      simp only [indexWeight, Fin.sum_univ_one, i, Fin.snoc_castSucc, Fin.snoc_last]
    rw [hwt, hi₁_wt, hi₂_wt] at hle
    exact hle
  · obtain ⟨i, _, hi_ne, hi_wt⟩ := exists_hasseDeriv_ne_zero_of_polyIndex hW ξ d
    rw [hasseDeriv_embedInit_mul_embedLast, eval_embedInit_mul_embedLast] at hi_ne
    have hle1 := polyIndex_le_of_hasseDeriv_ne_zero (d := fun j => d j.castSucc) (left_ne_zero_of_mul hi_ne)
    have hle2 := polyIndex_le_of_hasseDeriv_ne_zero (d := fun _ => d (Fin.last m)) (right_ne_zero_of_mul hi_ne)
    have hwt : indexWeight d i =
        indexWeight (fun j => d j.castSucc) (fun j => i j.castSucc) +
          indexWeight (fun _ : Fin 1 => d (Fin.last m)) (fun _ : Fin 1 => i (Fin.last m)) := by
      rw [indexWeight, Fin.sum_univ_castSucc]
      simp only [indexWeight, Fin.sum_univ_one]
    linarith

lemma polyL1_embedInit_mul_embedLast {m : ℕ}
    (U : MvPolynomial (Fin m) ℤ) (V : MvPolynomial (Fin 1) ℤ) :
    polyL1 (embedInit U * embedLast V) = polyL1 U * polyL1 V := by
  let f : (Fin m →₀ ℕ) × (Fin 1 →₀ ℕ) → (Fin (m + 1) →₀ ℕ) :=
    fun p => Finsupp.mapDomain Fin.castSucc p.1 + Finsupp.mapDomain (fun _ : Fin 1 => Fin.last m) p.2
  have hf_init : ∀ u v, expInit (f (u, v)) = u := fun u v => by
    ext j
    simp only [expInit, toExp_apply, f, Finsupp.coe_add, Pi.add_apply]
    have h1 : Finsupp.mapDomain Fin.castSucc u j.castSucc = u j :=
      mapDomain_castSucc_apply u j
    have h2 : Finsupp.mapDomain (fun _ : Fin 1 => Fin.last m) v j.castSucc = 0 := by
      rw [Finsupp.mapDomain_of_notMem_range]
      rintro ⟨_, hi⟩; exact Fin.castSucc_ne_last j hi.symm
    rw [h1, h2, add_zero]
  have hf_last : ∀ u v, expLast (f (u, v)) = v := fun u v =>
    Finsupp.ext fun j => by
      rw [Subsingleton.elim j 0]
      simp only [expLast, toExp_apply, f, Finsupp.coe_add, Pi.add_apply]
      have h1 : Finsupp.mapDomain Fin.castSucc u (Fin.last m) = 0 := by
        rw [Finsupp.mapDomain_of_notMem_range]
        rintro ⟨i, hi⟩; exact Fin.castSucc_ne_last i hi
      rw [h1, zero_add]
      have hv' : v = Finsupp.single 0 (v 0) := Finsupp.ext fun x => by rw [Subsingleton.elim x 0]; simp
      conv_lhs => rw [hv']
      rw [Finsupp.mapDomain_single, Finsupp.single_eq_same]
  have hf_inj : Function.Injective f := by
    intro p₁ p₂ heq
    exact Prod.ext
      (by rw [← hf_init p₁.1 p₁.2, ← hf_init p₂.1 p₂.2, heq])
      (by rw [← hf_last p₁.1 p₁.2, ← hf_last p₂.1 p₂.2, heq])
  have hsupp : (embedInit U * embedLast V).support = (U.support ×ˢ V.support).image f := by
    ext a
    simp only [MvPolynomial.mem_support_iff, coeff_embedInit_mul_embedLast, mul_ne_zero_iff,
      Finset.mem_image, Finset.mem_product]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨(expInit a, expLast a), ⟨h1, h2⟩, mapDomain_castSucc_add_last a⟩
    · rintro ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩
      rw [hf_init u v, hf_last u v]
      exact ⟨hu, hv⟩
  unfold polyL1
  rw [hsupp, Finset.sum_image (fun x _ y _ h => hf_inj h), Finset.sum_product]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [coeff_embedInit_mul_embedLast, hf_init u v, hf_last u v, Int.natAbs_mul]

lemma degreeOf_embedInit_mul_embedLast_castSucc {m : ℕ} {R : Type*} [CommRing R] [NoZeroDivisors R]
    {U : MvPolynomial (Fin m) R} {V : MvPolynomial (Fin 1) R} (hV : V ≠ 0) (j : Fin m) :
    U.degreeOf j ≤ (embedInit U * embedLast V).degreeOf j.castSucc := by
  rw [degreeOf_le_iff]
  intro u hu
  obtain ⟨v, hv⟩ := MvPolynomial.support_nonempty.mpr hV
  let a : Fin (m + 1) →₀ ℕ := toExp (Fin.snoc (fun i => u i) (v 0))
  have ha_mem : a ∈ (embedInit U * embedLast V).support := by
    rw [MvPolynomial.mem_support_iff, coeff_embedInit_mul_embedLast]
    have h1 : expInit a = u := by ext i; simp [expInit, a]
    have h2 : expLast a = v := Finsupp.ext fun i => by rw [Subsingleton.elim i 0]; simp [expLast, a]
    rw [h1, h2]
    exact mul_ne_zero (MvPolynomial.mem_support_iff.mp hu) (MvPolynomial.mem_support_iff.mp hv)
  have hle := le_degreeOf_of_mem_support j.castSucc ha_mem
  simpa [a] using hle

lemma degreeOf_embedInit_mul_embedLast_last {m : ℕ} {R : Type*} [CommRing R] [NoZeroDivisors R]
    {U : MvPolynomial (Fin m) R} {V : MvPolynomial (Fin 1) R} (hU : U ≠ 0) :
    V.degreeOf 0 ≤ (embedInit U * embedLast V).degreeOf (Fin.last m) := by
  rw [degreeOf_le_iff]
  intro v hv
  obtain ⟨u, hu⟩ := MvPolynomial.support_nonempty.mpr hU
  let a : Fin (m + 1) →₀ ℕ := toExp (Fin.snoc (fun i => u i) (v 0))
  have ha_mem : a ∈ (embedInit U * embedLast V).support := by
    rw [MvPolynomial.mem_support_iff, coeff_embedInit_mul_embedLast]
    have h1 : expInit a = u := by ext i; simp [expInit, a]
    have h2 : expLast a = v := Finsupp.ext fun i => by rw [Subsingleton.elim i 0]; simp [expLast, a]
    rw [h1, h2]
    exact mul_ne_zero (MvPolynomial.mem_support_iff.mp hu) (MvPolynomial.mem_support_iff.mp hv)
  have hle := le_degreeOf_of_mem_support (Fin.last m) ha_mem
  simpa [a] using hle

lemma clear_denoms_mvPoly {n : ℕ} (P : MvPolynomial (Fin n) ℚ) :
    ∃ (D : ℕ) (P_int : MvPolynomial (Fin n) ℤ),
      0 < D ∧ MvPolynomial.map (Int.castRingHom ℚ) P_int = MvPolynomial.C (D : ℚ) * P := by
  let D : ℕ := ∏ a ∈ P.support, (P.coeff a).den
  have hD_pos : 0 < D := Finset.prod_pos fun a _ => (P.coeff a).pos
  have hclear : ∀ a : Fin n →₀ ℕ, ∃ z : ℤ, (D : ℚ) * P.coeff a = (z : ℚ) := by
    intro a
    by_cases ha : a ∈ P.support
    · obtain ⟨t, ht⟩ := Finset.dvd_prod_of_mem (fun b => (P.coeff b).den) ha
      refine ⟨(t : ℤ) * (P.coeff a).num, ?_⟩
      dsimp only [D]
      rw [ht, Nat.cast_mul, mul_comm ((P.coeff a).den : ℚ), mul_assoc,
        mul_comm ((P.coeff a).den : ℚ) (P.coeff a), Rat.mul_den_eq_num]
      push_cast; rfl
    · refine ⟨0, ?_⟩
      rw [MvPolynomial.notMem_support_iff.mp ha, mul_zero, Int.cast_zero]
  choose z hz using hclear
  let P_int : MvPolynomial (Fin n) ℤ := ∑ a ∈ P.support, MvPolynomial.monomial a (z a)
  refine ⟨D, P_int, hD_pos, ?_⟩
  ext a
  rw [MvPolynomial.coeff_map, MvPolynomial.coeff_C_mul]
  simp only [P_int, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
  by_cases ha : a ∈ P.support
  · rw [Finset.sum_eq_single a]
    · simp only [ite_true, Int.coe_castRingHom]
      exact (hz a).symm
    · intro b _ hb; simp [hb]
    · intro h; exact absurd ha h
  · rw [Finset.sum_eq_zero (fun b hb => by simp [show b ≠ a from fun h => ha (h ▸ hb)])]
    rw [MvPolynomial.notMem_support_iff.mp ha, mul_zero, map_zero]

lemma primitive_part_mvPoly {n : ℕ} (P : MvPolynomial (Fin n) ℤ) (hP : P ≠ 0) :
    ∃ (g : ℕ) (P' : MvPolynomial (Fin n) ℤ),
      0 < g ∧ P = MvPolynomial.C (g : ℤ) * P' ∧
      P'.support.gcd (fun a => (P'.coeff a).natAbs) = 1 := by
  let g : ℕ := P.support.gcd fun a => (P.coeff a).natAbs
  have hg_pos : 0 < g := by
    obtain ⟨a, ha⟩ := MvPolynomial.support_nonempty.mpr hP
    have hne : (P.coeff a).natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (MvPolynomial.mem_support_iff.mp ha)
    by_contra h0
    have hg0 : g = 0 := Nat.eq_zero_of_le_zero (not_lt.mp h0)
    have hdvd : g ∣ (P.coeff a).natAbs := Finset.gcd_dvd ha
    rw [hg0, zero_dvd_iff] at hdvd
    exact hne hdvd
  let P' : MvPolynomial (Fin n) ℤ := ∑ a ∈ P.support, MvPolynomial.monomial a (P.coeff a / (g : ℤ))
  have hP_eq : P = MvPolynomial.C (g : ℤ) * P' := by
    ext a
    rw [MvPolynomial.coeff_C_mul]
    simp only [P', MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
    by_cases ha : a ∈ P.support
    · rw [Finset.sum_eq_single a]
      · simp only [ite_true]
        have hdvd : (g : ℤ) ∣ P.coeff a :=
          Int.natCast_dvd.mpr (Finset.gcd_dvd ha)
        exact (Int.mul_ediv_cancel' hdvd).symm
      · intro b _ hb; simp [hb]
      · intro h; exact absurd ha h
    · rw [Finset.sum_eq_zero (fun b hb => by simp [show b ≠ a from fun h => ha (h ▸ hb)])]
      rw [MvPolynomial.notMem_support_iff.mp ha, mul_zero]
  have hsupp_eq : P'.support = P.support := by
    ext a
    simp only [MvPolynomial.mem_support_iff]
    have hcoeff : P.coeff a = (g : ℤ) * P'.coeff a := by
      rw [hP_eq, MvPolynomial.coeff_C_mul]
    rw [hcoeff]
    have hgZ : (g : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (Nat.ne_of_gt hg_pos)
    exact (mul_ne_zero_iff_left hgZ).symm
  have hgcd1 : P'.support.gcd (fun a => (P'.coeff a).natAbs) = 1 := by
    let g' := P'.support.gcd fun a => (P'.coeff a).natAbs
    have hdvd : g * g' ∣ g := by
      refine Finset.dvd_gcd fun a ha => ?_
      have ha' : a ∈ P'.support := hsupp_eq.symm ▸ ha
      have h1 : g' ∣ (P'.coeff a).natAbs := Finset.gcd_dvd ha'
      have hcoeff : (P.coeff a).natAbs = g * (P'.coeff a).natAbs := by
        have h := congrArg (fun f : MvPolynomial (Fin n) ℤ => f.coeff a) hP_eq
        rw [MvPolynomial.coeff_C_mul] at h
        rw [h, Int.natAbs_mul, Int.natAbs_natCast]
      rw [hcoeff]
      exact Nat.mul_dvd_mul_left g h1
    have hle : g * g' ≤ g := Nat.le_of_dvd hg_pos hdvd
    have hg'_pos : 0 < g' := by
      obtain ⟨a, ha⟩ := MvPolynomial.support_nonempty.mpr hP
      have ha' : a ∈ P'.support := hsupp_eq.symm ▸ ha
      have hne : (P'.coeff a).natAbs ≠ 0 :=
        Int.natAbs_ne_zero.mpr (MvPolynomial.mem_support_iff.mp ha')
      by_contra h0
      have hg'0 : g' = 0 := Nat.eq_zero_of_le_zero (not_lt.mp h0)
      have h : g' ∣ (P'.coeff a).natAbs := Finset.gcd_dvd ha'
      rw [hg'0, zero_dvd_iff] at h
      exact hne h
    have hg'_le : g' ≤ 1 := by nlinarith
    omega
  exact ⟨g, P', hg_pos, hP_eq, hgcd1⟩

/-- If an integer polynomial W in m+1 variables factors over ℚ as U(X_1,...,X_m) * V(X_{m+1}),
then W factors over ℤ as U₀(X_1,...,X_m) * V₀(X_{m+1}). -/
lemma int_factor_of_rat_embedInit_mul_embedLast {m : ℕ}
    {W : MvPolynomial (Fin (m + 1)) ℤ} (hW : W ≠ 0)
    {U : MvPolynomial (Fin m) ℚ} {V : MvPolynomial (Fin 1) ℚ}
    (hfac : MvPolynomial.map (Int.castRingHom ℚ) W = embedInit U * embedLast V) :
    ∃ (U₀ : MvPolynomial (Fin m) ℤ) (V₀ : MvPolynomial (Fin 1) ℤ),
      U₀ ≠ 0 ∧ V₀ ≠ 0 ∧ W = embedInit U₀ * embedLast V₀ := by
  obtain ⟨D₁, U₁, hD₁, hU₁⟩ := clear_denoms_mvPoly U
  obtain ⟨D₂, V₁, hD₂, hV₁⟩ := clear_denoms_mvPoly V
  have hW_rat_ne : MvPolynomial.map (Int.castRingHom ℚ) W ≠ 0 := fun h0 =>
    hW (MvPolynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective (by rwa [map_zero]))
  have hU₁_ne : U₁ ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hU₁
    have hU0 : U = 0 := by
      have hC : MvPolynomial.C (D₁ : ℚ) ≠ (0 : MvPolynomial (Fin m) ℚ) := by
        intro hc; have := MvPolynomial.C_injective (Fin m) ℚ (hc.trans (map_zero _).symm)
        exact Nat.cast_ne_zero.mpr (Nat.ne_of_gt hD₁) this
      exact (mul_eq_zero.mp hU₁.symm).resolve_left hC
    rw [hU0, map_zero, zero_mul] at hfac
    exact hW_rat_ne hfac
  have hV₁_ne : V₁ ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hV₁
    have hV0 : V = 0 := by
      have hC : MvPolynomial.C (D₂ : ℚ) ≠ (0 : MvPolynomial (Fin 1) ℚ) := by
        intro hc; have := MvPolynomial.C_injective (Fin 1) ℚ (hc.trans (map_zero _).symm)
        exact Nat.cast_ne_zero.mpr (Nat.ne_of_gt hD₂) this
      exact (mul_eq_zero.mp hV₁.symm).resolve_left hC
    rw [hV0, map_zero, mul_zero] at hfac
    exact hW_rat_ne hfac
  obtain ⟨g₁, U', hg₁, hU'_eq, hU'_gcd⟩ := primitive_part_mvPoly U₁ hU₁_ne
  obtain ⟨g₂, V', hg₂, hV'_eq, hV'_gcd⟩ := primitive_part_mvPoly V₁ hV₁_ne
  have hEq_int : MvPolynomial.C ((D₁ * D₂ : ℕ) : ℤ) * W =
      MvPolynomial.C ((g₁ * g₂ : ℕ) : ℤ) * (embedInit U' * embedLast V') := by
    apply MvPolynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective
    have hmap_eI : ∀ P : MvPolynomial (Fin m) ℤ,
        MvPolynomial.map (Int.castRingHom ℚ) (embedInit P) = embedInit (MvPolynomial.map (Int.castRingHom ℚ) P) := by
      intro P; simp [embedInit, MvPolynomial.map_rename]
    have hmap_eL : ∀ P : MvPolynomial (Fin 1) ℤ,
        MvPolynomial.map (Int.castRingHom ℚ) (embedLast (m := m) P) =
          embedLast (m := m) (MvPolynomial.map (Int.castRingHom ℚ) P) := by
      intro P; simp [embedLast, MvPolynomial.map_rename]
    simp only [map_mul, MvPolynomial.map_C, Int.coe_castRingHom, Int.cast_natCast, hmap_eI, hmap_eL, hfac]
    have h1 : embedInit (MvPolynomial.map (Int.castRingHom ℚ) U₁) =
        MvPolynomial.C (D₁ : ℚ) * embedInit U := by
      rw [hU₁, map_mul]; simp [embedInit]
    have h2 : embedLast (m := m) (MvPolynomial.map (Int.castRingHom ℚ) V₁) =
        MvPolynomial.C (D₂ : ℚ) * embedLast (m := m) V := by
      rw [hV₁, map_mul]; simp [embedLast]
    have h3 : embedInit (MvPolynomial.map (Int.castRingHom ℚ) U₁) =
        MvPolynomial.C (g₁ : ℚ) * embedInit (MvPolynomial.map (Int.castRingHom ℚ) U') := by
      rw [hU'_eq, map_mul, MvPolynomial.map_C, map_mul]; simp [embedInit]
    have h4 : embedLast (m := m) (MvPolynomial.map (Int.castRingHom ℚ) V₁) =
        MvPolynomial.C (g₂ : ℚ) * embedLast (m := m) (MvPolynomial.map (Int.castRingHom ℚ) V') := by
      rw [hV'_eq, map_mul, MvPolynomial.map_C, map_mul]; simp [embedLast]
    calc MvPolynomial.C ((D₁ * D₂ : ℕ) : ℚ) * (embedInit U * embedLast V)
        = (MvPolynomial.C (D₁ : ℚ) * embedInit U) * (MvPolynomial.C (D₂ : ℚ) * embedLast V) := by
            push_cast; rw [map_mul]; ring
      _ = embedInit (MvPolynomial.map (Int.castRingHom ℚ) U₁) *
            embedLast (MvPolynomial.map (Int.castRingHom ℚ) V₁) := by rw [← h1, ← h2]
      _ = (MvPolynomial.C (g₁ : ℚ) * embedInit (MvPolynomial.map (Int.castRingHom ℚ) U')) *
            (MvPolynomial.C (g₂ : ℚ) * embedLast (MvPolynomial.map (Int.castRingHom ℚ) V')) := by rw [h3, h4]
      _ = MvPolynomial.C ((g₁ * g₂ : ℕ) : ℚ) *
            (embedInit (MvPolynomial.map (Int.castRingHom ℚ) U') *
              embedLast (MvPolynomial.map (Int.castRingHom ℚ) V')) := by
            push_cast; rw [map_mul]; ring
  have hdvd : D₁ * D₂ ∣ g₁ * g₂ := by
    have hcoeff_dvd : ∀ u ∈ U'.support, ∀ v ∈ V'.support,
        D₁ * D₂ ∣ (g₁ * g₂) * (U'.coeff u).natAbs * (V'.coeff v).natAbs := by
      intro u _ v _
      let a : Fin (m + 1) →₀ ℕ := toExp (Fin.snoc (fun j => u j) (v 0))
      have h := congrArg (fun f : MvPolynomial (Fin (m + 1)) ℤ => f.coeff a) hEq_int
      rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_C_mul, coeff_embedInit_mul_embedLast] at h
      have h1 : expInit a = u := by ext j; simp [expInit, a]
      have h2 : expLast a = v := Finsupp.ext fun j => by rw [Subsingleton.elim j 0]; simp [expLast, a]
      rw [h1, h2] at h
      have habs := congrArg Int.natAbs h
      simp only [Int.natAbs_mul, Int.natAbs_natCast] at habs
      rw [mul_assoc (g₁ * g₂), ← habs]
      exact dvd_mul_right _ _
    have hstep1 : ∀ u ∈ U'.support, D₁ * D₂ ∣ (g₁ * g₂) * (U'.coeff u).natAbs := by
      intro u hu
      have hmul_gcd : (g₁ * g₂) * (U'.coeff u).natAbs *
          V'.support.gcd (fun v => (V'.coeff v).natAbs) =
          V'.support.gcd (fun v => (g₁ * g₂) * (U'.coeff u).natAbs * (V'.coeff v).natAbs) := by
        simpa using (Finset.gcd_mul_left (s := V'.support) (a := (g₁ * g₂) * (U'.coeff u).natAbs)
          (f := fun v => (V'.coeff v).natAbs)).symm
      rw [hV'_gcd, mul_one] at hmul_gcd
      rw [hmul_gcd]
      exact Finset.dvd_gcd fun v hv => hcoeff_dvd u hu v hv
    have hstep2 : (g₁ * g₂) * U'.support.gcd (fun u => (U'.coeff u).natAbs) =
        U'.support.gcd (fun u => (g₁ * g₂) * (U'.coeff u).natAbs) := by
      simpa using (Finset.gcd_mul_left (s := U'.support) (a := g₁ * g₂) (f := fun u => (U'.coeff u).natAbs)).symm
    rw [hU'_gcd, mul_one] at hstep2
    rw [hstep2]
    exact Finset.dvd_gcd fun u hu => hstep1 u hu
  obtain ⟨c, hc⟩ := hdvd
  let U₀ : MvPolynomial (Fin m) ℤ := MvPolynomial.C (c : ℤ) * U'
  let V₀ : MvPolynomial (Fin 1) ℤ := V'
  have hW_eq : W = embedInit U₀ * embedLast V₀ := by
    have hD_ne : MvPolynomial.C ((D₁ * D₂ : ℕ) : ℤ) ≠ (0 : MvPolynomial (Fin (m + 1)) ℤ) := by
      intro h0
      have := MvPolynomial.C_injective (Fin (m + 1)) ℤ (h0.trans (map_zero _).symm)
      exact Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.mul_pos hD₁ hD₂)) this
    apply mul_left_cancel₀ hD_ne
    rw [hEq_int, hc, Nat.cast_mul, map_mul]
    simp only [U₀, V₀, map_mul, embedInit, MvPolynomial.rename_C]
    ring
  have hU₀_ne : U₀ ≠ 0 := by intro h0; rw [h0, map_zero, zero_mul] at hW_eq; exact hW hW_eq
  have hV₀_ne : V₀ ≠ 0 := by intro h0; rw [h0, map_zero, mul_zero] at hW_eq; exact hW hW_eq
  exact ⟨U₀, V₀, hU₀_ne, hV₀_ne, hW_eq⟩

/-! ### Elementary lower bound for the Wronskian index sum -/

lemma sum_max_sub_ge_quarter_sq {d k : ℕ} (hd : 0 < d) (hk1 : 1 ≤ k) (hk2 : k ≤ d + 1)
    {τ : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1) :
    (1 / 4 : ℝ) * (k : ℝ) * τ ^ 2 ≤
      ∑ r ∈ Finset.range k, max (0 : ℝ) (τ - (r : ℝ) / (d : ℝ)) := by
  have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
  by_cases hcase : ((k - 1 : ℕ) : ℝ) ≤ τ * (d : ℝ)
  · have hge : ∀ r ∈ Finset.range k, τ - (r : ℝ) / (d : ℝ) ≤ max (0 : ℝ) (τ - (r : ℝ) / (d : ℝ)) :=
      fun _ _ => le_max_right _ _
    have hsum_eq : ∑ r ∈ Finset.range k, (τ - (r : ℝ) / (d : ℝ)) =
        (k : ℝ) * τ - ((k - 1 : ℕ) : ℝ) * (k : ℝ) / (2 * (d : ℝ)) := by
      have hk_eq : k = (k - 1) + 1 := (Nat.sub_add_cancel hk1).symm
      rw [Finset.sum_sub_distrib, ← Finset.sum_div]
      conv_lhs => rhs; lhs; rw [hk_eq]
      rw [sum_range_nat_cast_real]
      have hcast : ((k - 1 : ℕ) : ℝ) + 1 = (k : ℝ) := by exact_mod_cast (Nat.sub_add_cancel hk1)
      rw [hcast]
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      field_simp [hdpos.ne']
    have h1 : (1 / 2 : ℝ) * (k : ℝ) * τ ≤ ∑ r ∈ Finset.range k, (τ - (r : ℝ) / (d : ℝ)) := by
      rw [hsum_eq]
      have hdiv : ((k - 1 : ℕ) : ℝ) * (k : ℝ) / (2 * (d : ℝ)) ≤ (k : ℝ) * τ / 2 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith
      linarith
    have h2 : (1 / 4 : ℝ) * (k : ℝ) * τ ^ 2 ≤ (1 / 2 : ℝ) * (k : ℝ) * τ := by
      have hτsq : τ ^ 2 ≤ τ := by nlinarith
      nlinarith
    exact h2.trans (h1.trans (Finset.sum_le_sum hge))
  · push_neg at hcase
    let R : ℕ := Nat.floor (τ * (d : ℝ))
    have hR_le : (R : ℝ) ≤ τ * (d : ℝ) := Nat.floor_le (by positivity)
    have hR_gt : τ * (d : ℝ) < (R : ℝ) + 1 := Nat.lt_floor_add_one (τ * (d : ℝ))
    have hR_lt_k : R + 1 ≤ k := by
      have hR_lt_km1 : (R : ℝ) < ((k - 1 : ℕ) : ℝ) := lt_of_le_of_lt hR_le hcase
      have hnat : R < k - 1 := by exact_mod_cast hR_lt_km1
      omega
    have hsub : Finset.range (R + 1) ⊆ Finset.range k := Finset.range_mono hR_lt_k
    have hsum1 : ∑ r ∈ Finset.range (R + 1), (τ - (r : ℝ) / (d : ℝ)) ≤
        ∑ r ∈ Finset.range k, max (0 : ℝ) (τ - (r : ℝ) / (d : ℝ)) := by
      calc ∑ r ∈ Finset.range (R + 1), (τ - (r : ℝ) / (d : ℝ))
          ≤ ∑ r ∈ Finset.range (R + 1), max (0 : ℝ) (τ - (r : ℝ) / (d : ℝ)) :=
            Finset.sum_le_sum fun _ _ => le_max_right _ _
        _ ≤ ∑ r ∈ Finset.range k, max (0 : ℝ) (τ - (r : ℝ) / (d : ℝ)) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => le_max_left _ _
    have hsum_eq : ∑ r ∈ Finset.range (R + 1), (τ - (r : ℝ) / (d : ℝ)) =
        ((R : ℝ) + 1) * (τ - (R : ℝ) / (2 * (d : ℝ))) := by
      rw [Finset.sum_sub_distrib, ← Finset.sum_div, sum_range_nat_cast_real]
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
      field_simp [hdpos.ne']
    have hhalf : τ / 2 ≤ τ - (R : ℝ) / (2 * (d : ℝ)) := by
      have hdiv : (R : ℝ) / (2 * (d : ℝ)) ≤ τ / 2 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith
      linarith
    have hlb1 : (1 / 2 : ℝ) * (d : ℝ) * τ ^ 2 ≤ ((R : ℝ) + 1) * (τ - (R : ℝ) / (2 * (d : ℝ))) := by
      have hR1 : (0 : ℝ) ≤ (R : ℝ) + 1 := by positivity
      calc (1 / 2 : ℝ) * (d : ℝ) * τ ^ 2
          = (τ * (d : ℝ)) * (τ / 2) := by ring
        _ ≤ ((R : ℝ) + 1) * (τ / 2) := mul_le_mul_of_nonneg_right hR_gt.le (by positivity)
        _ ≤ ((R : ℝ) + 1) * (τ - (R : ℝ) / (2 * (d : ℝ))) := mul_le_mul_of_nonneg_left hhalf hR1
    have hk_le_2d : (k : ℝ) ≤ 2 * (d : ℝ) := by
      have : k ≤ 2 * d := by omega
      exact_mod_cast this
    have hlb2 : (1 / 4 : ℝ) * (k : ℝ) * τ ^ 2 ≤ (1 / 2 : ℝ) * (d : ℝ) * τ ^ 2 := by nlinarith [sq_nonneg τ]
    exact hlb2.trans (hlb1.trans (hsum_eq ▸ hsum1))

/-! ### Polynomial decomposition and Wronskian step -/

lemma sum_deg_le_two_mul_first {m : ℕ} (hm : 0 < m) (d : Fin m → ℕ)
    (hstep : ∀ j : Fin m, (h : j.val + 1 < m) → (d ⟨j.val + 1, h⟩ : ℝ) ≤ (1 / 2 : ℝ) * (d j : ℝ)) :
    ∑ j : Fin m, d j ≤ 2 * d ⟨0, hm⟩ := by
  have hreal : ∀ n : ℕ, (hn : n ≤ m) → (hn0 : 0 < n) →
      (∑ j ∈ Finset.univ.filter (fun j : Fin m => j.val < n), (d j : ℝ)) +
        (d ⟨n - 1, by omega⟩ : ℝ) ≤ 2 * (d ⟨0, hm⟩ : ℝ) := by
    intro n
    induction n with
    | zero => intro _ h0; omega
    | succ k ih =>
      intro hk _
      by_cases hk0 : k = 0
      · subst hk0
        have hfilt : Finset.univ.filter (fun j : Fin m => j.val < 1) = {⟨0, hm⟩} := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          constructor
          · intro hj; ext; dsimp; omega
          · intro hj; rw [hj]; simp
        rw [hfilt, Finset.sum_singleton]
        ring_nf; exact le_rfl
      · have hk_pos : 0 < k := by omega
        have hprev := ih (by omega) hk_pos
        have hfilt : Finset.univ.filter (fun j : Fin m => j.val < k + 1) =
            insert ⟨k, by omega⟩ (Finset.univ.filter (fun j : Fin m => j.val < k)) := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
          constructor
          · intro hj
            by_cases heq : j.val = k
            · left; exact Fin.ext heq
            · right; omega
          · rintro (rfl | hj)
            · dsimp; omega
            · omega
        have hnot : (⟨k, by omega⟩ : Fin m) ∉ Finset.univ.filter (fun j : Fin m => j.val < k) := by
          simp
        rw [hfilt, Finset.sum_insert hnot]
        have hhalf := hstep ⟨k - 1, by omega⟩ (by dsimp; omega)
        have hidx : (⟨(⟨k - 1, by omega⟩ : Fin m).val + 1, by dsimp; omega⟩ : Fin m) = ⟨k, by omega⟩ := by
          ext; dsimp; omega
        rw [hidx] at hhalf
        have hidx2 : (⟨k + 1 - 1, by omega⟩ : Fin m) = ⟨k, by omega⟩ := by ext; simp
        rw [hidx2]
        linarith
  have hfull := hreal m le_rfl hm
  have huniv : Finset.univ.filter (fun j : Fin m => j.val < m) = Finset.univ := by
    ext j; simp [j.isLt]
  rw [huniv] at hfull
  have hle : (∑ j : Fin m, (d j : ℝ)) ≤ 2 * (d ⟨0, hm⟩ : ℝ) := by
    have hnn : (0 : ℝ) ≤ (d ⟨m - 1, by omega⟩ : ℝ) := Nat.cast_nonneg _
    linarith
  exact_mod_cast hle

lemma deg_le_first {m : ℕ} (hm : 0 < m) (d : Fin m → ℕ)
    (hstep : ∀ j : Fin m, (h : j.val + 1 < m) → (d ⟨j.val + 1, h⟩ : ℝ) ≤ (d j : ℝ)) :
    ∀ j : Fin m, d j ≤ d ⟨0, hm⟩ := by
  intro j
  have haux : ∀ n : ℕ, (hn : n < m) → d ⟨n, hn⟩ ≤ d ⟨0, hm⟩ := by
    intro n
    induction n with
    | zero => intro _; exact le_rfl
    | succ k ih =>
      intro hk
      have h1 := hstep ⟨k, by omega⟩ hk
      have h1_nat : d ⟨k + 1, hk⟩ ≤ d ⟨k, by omega⟩ := by exact_mod_cast h1
      exact h1_nat.trans (ih (by omega))
  exact haux j.val j.isLt

lemma deg_le_prev {m : ℕ} (d : Fin m → ℕ)
    (hstep : ∀ j : Fin m, (h : j.val + 1 < m) → (d ⟨j.val + 1, h⟩ : ℝ) ≤ (d j : ℝ))
    {i j : Fin m} (hij : i.val ≤ j.val) : d j ≤ d i := by
  have haux : ∀ t : ℕ, (ht : i.val + t < m) → d ⟨i.val + t, ht⟩ ≤ d i := by
    intro t
    induction t with
    | zero => intro _; exact le_rfl
    | succ s ih =>
      intro hs
      have h1 := hstep ⟨i.val + s, by omega⟩ (by omega)
      have h1_nat : d ⟨i.val + s + 1, by omega⟩ ≤ d ⟨i.val + s, by omega⟩ := by exact_mod_cast h1
      exact h1_nat.trans (ih (by omega))
  have h := haux (j.val - i.val) (by omega)
  have heq : (⟨i.val + (j.val - i.val), by omega⟩ : Fin m) = j := by ext; dsimp; omega
  rwa [heq] at h

/-- Decompose a nonzero polynomial P ∈ ℤ[X_1, ..., X_{m+1}] of X_{m+1}-degree <= d_last
as a minimal sum ∑_{s < k} φ_s(X_1,...,X_m) * ψ_s(X_{m+1}) over ℚ with 1 <= k <= d_last + 1
and both φ and ψ linearly independent over ℚ. -/
lemma decompose_last_var {m : ℕ} (P : MvPolynomial (Fin (m + 1)) ℤ) (hP : P ≠ 0)
    (d_last : ℕ) (hdeg : P.degreeOf (Fin.last m) ≤ d_last) :
    ∃ (k : ℕ) (_hk1 : 1 ≤ k) (_hk2 : k ≤ d_last + 1)
      (φ : Fin k → RatMvPoly m) (ψ : Fin k → RatMvPoly 1),
      LinearIndependent ℚ φ ∧ LinearIndependent ℚ ψ ∧
      MvPolynomial.map (Int.castRingHom ℚ) P = ∑ s : Fin k, embedInit (φ s) * embedLast (ψ s) := by
  let P_coeff : Fin (d_last + 1) → RatMvPoly m := fun r =>
    ∑ a ∈ P.support.filter (fun a => a (Fin.last m) = r.val),
      MvPolynomial.monomial (expInit a) ((P.coeff a : ℤ) : ℚ)
  have hP_decomp : MvPolynomial.map (Int.castRingHom ℚ) P =
      ∑ r : Fin (d_last + 1), embedInit (P_coeff r) * embedLast (MvPolynomial.X 0 ^ r.val) := by
    ext a
    rw [MvPolynomial.coeff_map, MvPolynomial.coeff_sum]
    have hterm : ∀ r : Fin (d_last + 1),
        (embedInit (P_coeff r) * embedLast (MvPolynomial.X 0 ^ r.val)).coeff a =
          if a (Fin.last m) = r.val then ((P.coeff a : ℤ) : ℚ) else 0 := by
      intro r
      rw [coeff_embedInit_mul_embedLast]
      have hXpow : MvPolynomial.X (0 : Fin 1) ^ r.val =
          MvPolynomial.monomial (Finsupp.single (0 : Fin 1) r.val) (1 : ℚ) := by
        rw [MvPolynomial.monomial_eq, Finsupp.prod_single_index (by simp), map_one, one_mul]
      rw [hXpow, MvPolynomial.coeff_monomial]
      have hiff : (Finsupp.single (0 : Fin 1) r.val = expLast a) ↔ (a (Fin.last m) = r.val) := by
        constructor
        · intro h
          have h0 := congrArg (fun f : Fin 1 →₀ ℕ => f 0) h
          simp only [Finsupp.single_eq_same, expLast, toExp_apply] at h0
          exact h0.symm
        · intro h
          exact Finsupp.ext fun j => by rw [Subsingleton.elim j 0]; simp [expLast, h]
      by_cases hmr : a (Fin.last m) = r.val
      · rw [if_pos (hiff.mpr hmr), if_pos hmr, mul_one]
        simp only [P_coeff, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
        by_cases ha_mem : a ∈ P.support
        · have ha_filt : a ∈ P.support.filter (fun b => b (Fin.last m) = r.val) :=
            Finset.mem_filter.mpr ⟨ha_mem, hmr⟩
          rw [Finset.sum_eq_single a]
          · simp
          · intro b hb hne
            have hbr := (Finset.mem_filter.mp hb).2
            rw [if_neg]
            intro hexp
            apply hne
            ext j
            refine Fin.lastCases ?_ ?_ j
            · rw [hbr, hmr]
            · intro i
              have hi := congrArg (fun f : Fin m →₀ ℕ => f i) hexp
              simpa [expInit] using hi
          · intro h; exact absurd ha_filt h
        · rw [MvPolynomial.notMem_support_iff.mp ha_mem, Int.cast_zero]
          refine Finset.sum_eq_zero fun b hb => ?_
          have hbr := (Finset.mem_filter.mp hb).2
          rw [if_neg]
          intro hexp
          apply ha_mem
          have hba : b = a := by
            ext j
            refine Fin.lastCases ?_ ?_ j
            · rw [hbr, hmr]
            · intro i
              have hi := congrArg (fun f : Fin m →₀ ℕ => f i) hexp
              simpa [expInit] using hi
          rw [← hba]
          exact (Finset.mem_filter.mp hb).1
      · rw [if_neg (fun h => hmr (hiff.mp h)), if_neg hmr, mul_zero]
    rw [Finset.sum_congr rfl fun r _ => hterm r]
    by_cases hle : a (Fin.last m) ≤ d_last
    · let r₀ : Fin (d_last + 1) := ⟨a (Fin.last m), Nat.lt_succ_of_le hle⟩
      rw [Finset.sum_eq_single r₀]
      · simp [r₀]
      · intro r _ hne
        rw [if_neg]
        intro heq
        exact hne (Fin.ext heq.symm)
      · intro h; exact absurd (Finset.mem_univ r₀) h
    · push_neg at hle
      have hnot : a ∉ P.support := by
        intro hmem
        have := (le_degreeOf_of_mem_support (Fin.last m) hmem).trans hdeg
        omega
      rw [MvPolynomial.notMem_support_iff.mp hnot, map_zero]
      symm
      refine Finset.sum_eq_zero fun r _ => ?_
      rw [if_neg]; omega
  obtain ⟨t, ht_sub, hspan_eq, ht_li⟩ := exists_linearIndependent ℚ (Set.range P_coeff)
  have ht_fin : t.Finite := (Set.finite_range P_coeff).subset ht_sub
  letI : Fintype t := ht_fin.fintype
  let k : ℕ := Fintype.card t
  have hk2 : k ≤ d_last + 1 := by
    have h1 : Fintype.card t ≤ Fintype.card (Set.range P_coeff) :=
      Fintype.card_le_of_injective (Set.inclusion ht_sub) (Set.inclusion_injective ht_sub)
    have h2 : Fintype.card (Set.range P_coeff) ≤ Fintype.card (Fin (d_last + 1)) :=
      Fintype.card_range_le P_coeff
    simpa [k] using h1.trans h2
  have hk1 : 1 ≤ k := by
    by_contra h0
    have hk0 : k = 0 := by omega
    have ht_empty : t = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun x hx => by
      have : 0 < Fintype.card t := Fintype.card_pos_iff.mpr ⟨⟨x, hx⟩⟩
      omega
    rw [ht_empty, Submodule.span_empty] at hspan_eq
    have hall0 : ∀ r : Fin (d_last + 1), P_coeff r = 0 := fun r => by
      have hmem : P_coeff r ∈ Submodule.span ℚ (Set.range P_coeff) :=
        Submodule.subset_span ⟨r, rfl⟩
      rw [← hspan_eq] at hmem
      simpa using hmem
    simp only [hall0, map_zero, zero_mul, Finset.sum_const_zero] at hP_decomp
    exact hP (MvPolynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective (by rwa [map_zero]))
  let e : Fin k ≃ t := (Fintype.equivFin t).symm
  let φ : Fin k → RatMvPoly m := fun s => (e s).1
  have hφ_li : LinearIndependent ℚ φ := ht_li.comp e e.injective
  have hφ_span : Submodule.span ℚ (Set.range φ) = Submodule.span ℚ (Set.range P_coeff) := by
    rw [← hspan_eq]
    congr 1
    ext x
    simp only [Set.mem_range, φ]
    constructor
    · rintro ⟨s, rfl⟩; exact (e s).2
    · intro hx; exact ⟨e.symm ⟨x, hx⟩, by simp⟩
  let b : Module.Basis (Fin k) ℚ (Submodule.span ℚ (Set.range φ)) :=
    Module.Basis.span hφ_li
  let c : Fin (d_last + 1) → Fin k → ℚ := fun r s =>
    b.repr ⟨P_coeff r, hφ_span.symm ▸ Submodule.subset_span ⟨r, rfl⟩⟩ s
  have hP_repr : ∀ r : Fin (d_last + 1), P_coeff r = ∑ s : Fin k, c r s • φ s := by
    intro r
    have hr := b.sum_repr ⟨P_coeff r, hφ_span.symm ▸ Submodule.subset_span ⟨r, rfl⟩⟩
    have hval := congrArg Subtype.val hr
    simpa [b, c, Submodule.coe_sum, Module.Basis.span_apply] using hval.symm
  let ψ : Fin k → RatMvPoly 1 := fun s =>
    ∑ r : Fin (d_last + 1), MvPolynomial.C (c r s) * MvPolynomial.X 0 ^ r.val
  have hψ_li : LinearIndependent ℚ ψ := by
    rw [linearIndependent_iff']
    intro S a hsum s₀ _
    have hmem_range : φ s₀ ∈ Set.range P_coeff := ht_sub (e s₀).2
    obtain ⟨r₀, hr₀⟩ := hmem_range
    have hc_delta : ∀ s : Fin k, c r₀ s = if s = s₀ then 1 else 0 := by
      have h1 : ∑ s : Fin k, (c r₀ s - if s = s₀ then 1 else 0) • φ s = 0 := by
        simp only [sub_smul, Finset.sum_sub_distrib, ← hP_repr r₀, hr₀]
        have h2 : ∑ s : Fin k, (if s = s₀ then (1 : ℚ) else 0) • φ s = φ s₀ := by
          rw [Finset.sum_eq_single s₀]
          · simp
          · intro s _ hs; simp [hs]
          · intro h; exact absurd (Finset.mem_univ s₀) h
        rw [h2, sub_self]
      intro s
      have hs := linearIndependent_iff'.mp hφ_li Finset.univ _ h1 s (Finset.mem_univ s)
      exact sub_eq_zero.mp hs
    have hcoeff := congrArg (fun f : RatMvPoly 1 => f.coeff (Finsupp.single (0 : Fin 1) r₀.val)) hsum
    rw [MvPolynomial.coeff_sum] at hcoeff
    change (∑ x ∈ S, (a x • ψ x).coeff (Finsupp.single (0 : Fin 1) r₀.val)) = 0 at hcoeff
    have hterm_c : ∀ s ∈ S,
        (a s • ψ s).coeff (Finsupp.single (0 : Fin 1) r₀.val) =
          a s * c r₀ s := by
      intro s _
      rw [MvPolynomial.coeff_smul, smul_eq_mul]
      congr 1
      simp only [ψ, MvPolynomial.coeff_sum]
      rw [Finset.sum_eq_single r₀]
      · have hXpow : MvPolynomial.X (0 : Fin 1) ^ r₀.val =
            MvPolynomial.monomial (Finsupp.single (0 : Fin 1) r₀.val) (1 : ℚ) := by
          rw [MvPolynomial.monomial_eq, Finsupp.prod_single_index (by simp), map_one, one_mul]
        rw [hXpow, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_monomial, if_pos rfl, mul_one]
      · intro r _ hne
        have hXpow : MvPolynomial.X (0 : Fin 1) ^ r.val =
            MvPolynomial.monomial (Finsupp.single (0 : Fin 1) r.val) (1 : ℚ) := by
          rw [MvPolynomial.monomial_eq, Finsupp.prod_single_index (by simp), map_one, one_mul]
        rw [hXpow, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_monomial, if_neg, mul_zero]
        intro heq
        exact hne (Fin.ext (by simpa using congrArg (fun f : Fin 1 →₀ ℕ => f 0) heq))
      · intro h; exact absurd (Finset.mem_univ r₀) h
    rw [Finset.sum_congr rfl hterm_c] at hcoeff
    simp_rw [hc_delta] at hcoeff
    rw [Finset.sum_eq_single s₀] at hcoeff
    · simpa using hcoeff
    · intro s _ hs; simp [hs]
    · intro h; exact absurd (by assumption) h
  have hP_eq : MvPolynomial.map (Int.castRingHom ℚ) P = ∑ s : Fin k, embedInit (φ s) * embedLast (ψ s) := by
    rw [hP_decomp]
    calc ∑ r : Fin (d_last + 1), embedInit (P_coeff r) * embedLast (MvPolynomial.X 0 ^ r.val)
        = ∑ r : Fin (d_last + 1), ∑ s : Fin k,
            MvPolynomial.C (c r s) * (embedInit (φ s) * embedLast (MvPolynomial.X 0 ^ r.val)) := by
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [hP_repr r, map_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [Algebra.smul_def, map_mul, MvPolynomial.algebraMap_eq]
          simp only [embedInit, MvPolynomial.rename_C]
          ring
      _ = ∑ s : Fin k, ∑ r : Fin (d_last + 1),
            MvPolynomial.C (c r s) * (embedInit (φ s) * embedLast (MvPolynomial.X 0 ^ r.val)) := Finset.sum_comm
      _ = ∑ s : Fin k, embedInit (φ s) * embedLast (ψ s) := by
          refine Finset.sum_congr rfl fun s _ => ?_
          simp only [ψ, map_sum, Finset.mul_sum, map_mul, embedLast, MvPolynomial.rename_C]
          refine Finset.sum_congr rfl fun r _ => by ring
  exact ⟨k, hk1, hk2, φ, ψ, hφ_li, hψ_li, hP_eq⟩

/-! ### Full Inductive Roth's Lemma -/

lemma degreeOf_add_le {n : ℕ} {R : Type*} [CommRing R] (P Q : MvPolynomial (Fin n) R) (j : Fin n) :
    (P + Q).degreeOf j ≤ max (P.degreeOf j) (Q.degreeOf j) := by
  rw [degreeOf_le_iff]
  intro a ha
  rcases Finset.mem_union.mp (MvPolynomial.support_add ha) with h1 | h2
  · exact (le_degreeOf_of_mem_support j h1).trans (le_max_left _ _)
  · exact (le_degreeOf_of_mem_support j h2).trans (le_max_right _ _)

lemma degreeOf_sum_le {n : ℕ} {R : Type*} [CommRing R] {ι : Type*}
    (S : Finset ι) (f : ι → MvPolynomial (Fin n) R) (j : Fin n) (d : ℕ)
    (h : ∀ s ∈ S, (f s).degreeOf j ≤ d) :
    (∑ s ∈ S, f s).degreeOf j ≤ d := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (degreeOf_add_le _ _ j).trans (max_le (h a (Finset.mem_insert_self a s))
      (ih fun b hb => h b (Finset.mem_insert_of_mem hb)))

lemma degreeOf_neg {n : ℕ} {R : Type*} [CommRing R] (P : MvPolynomial (Fin n) R) (j : Fin n) :
    (-P).degreeOf j = P.degreeOf j := by
  simp only [MvPolynomial.degreeOf_eq_sup]
  have hsupp : (-P).support = P.support := by ext a; simp [MvPolynomial.mem_support_iff]
  rw [hsupp]

lemma degreeOf_prod_le {n : ℕ} {R : Type*} [CommRing R] {ι : Type*}
    (S : Finset ι) (f : ι → MvPolynomial (Fin n) R) (j : Fin n) :
    (∏ s ∈ S, f s).degreeOf j ≤ ∑ s ∈ S, (f s).degreeOf j := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact (MvPolynomial.degreeOf_mul_le j _ _).trans (Nat.add_le_add_left ih _)

lemma roth_lemma_quadratic_close {n : ℕ} (hn : 0 < n) {ω θ u v : ℝ}
    (hω_pos : 0 < ω) (hω_small : ω < (8 : ℝ) ^ (-((2 ^ n : ℕ) : ℝ)))
    (hθ0 : 0 ≤ θ) (hu : u < 8 * ω ^ ((1 : ℝ) / (2 ^ (n - 1) : ℕ))) (hv : v < ω)
    (hquad : (1 / 4 : ℝ) * (min θ 1) ^ 2 - ω ≤ u + v) :
    θ < 8 * ω ^ ((1 : ℝ) / (2 ^ n : ℕ)) := by
  let τ : ℝ := min θ 1
  have hτ0 : 0 ≤ τ := le_min hθ0 zero_le_one
  have hω_lt_one : ω < 1 := by
    have h1 : (8 : ℝ) ^ (-((2 ^ n : ℕ) : ℝ)) ≤ 1 := by
      have : (8 : ℝ) ^ (-((2 ^ n : ℕ) : ℝ)) ≤ (8 : ℝ) ^ (0 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (neg_nonpos.mpr (Nat.cast_nonneg _))
      simpa using this
    linarith
  have hτ_sq : τ ^ 2 < 4 * (8 * ω ^ ((1 : ℝ) / (2 ^ (n - 1) : ℕ)) + 2 * ω) := by
    dsimp only [τ] at hquad ⊢
    linarith
  have hω_le_root : ω ≤ ω ^ ((1 : ℝ) / (2 ^ (n - 1) : ℕ)) := by
    have hexp : (1 : ℝ) / (2 ^ (n - 1) : ℕ) ≤ 1 := by
      rw [div_le_one (by positivity)]
      exact_mod_cast Nat.one_le_pow (n - 1) 2 (by norm_num)
    calc ω = ω ^ (1 : ℝ) := (Real.rpow_one ω).symm
      _ ≤ ω ^ ((1 : ℝ) / (2 ^ (n - 1) : ℕ)) :=
          Real.rpow_le_rpow_of_exponent_ge hω_pos hω_lt_one.le hexp
  have hroot_sq : (8 * ω ^ ((1 : ℝ) / (2 ^ n : ℕ))) ^ 2 = 64 * ω ^ ((1 : ℝ) / (2 ^ (n - 1) : ℕ)) := by
    rw [mul_pow, ← Real.rpow_natCast (ω ^ _), ← Real.rpow_mul hω_pos.le]
    have hexp : ((1 : ℝ) / (2 ^ n : ℕ)) * (2 : ℕ) = (1 : ℝ) / (2 ^ (n - 1) : ℕ) := by
      have h2n : (2 ^ n : ℕ) = 2 ^ (n - 1) * 2 := by
        conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ]
      rw [h2n, Nat.cast_mul, Nat.cast_ofNat]
      have hpos : ((2 ^ (n - 1) : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (pow_ne_zero _ (by norm_num))
      field_simp [hpos]
    rw [hexp]
    norm_num
  have htarget_lt1 : 8 * ω ^ ((1 : ℝ) / (2 ^ n : ℕ)) < 1 := by
    have hpow_pos : (0 : ℝ) < (1 : ℝ) / (2 ^ n : ℕ) := by positivity
    have h1 : ω ^ ((1 : ℝ) / (2 ^ n : ℕ)) <
        ((8 : ℝ) ^ (-((2 ^ n : ℕ) : ℝ))) ^ ((1 : ℝ) / (2 ^ n : ℕ)) :=
      Real.rpow_lt_rpow hω_pos.le hω_small hpow_pos
    have h2 : ((8 : ℝ) ^ (-((2 ^ n : ℕ) : ℝ))) ^ ((1 : ℝ) / (2 ^ n : ℕ)) = 1 / 8 := by
      rw [← Real.rpow_mul (by norm_num)]
      have hne : ((2 ^ n : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (pow_ne_zero _ (by norm_num))
      rw [show -((2 ^ n : ℕ) : ℝ) * ((1 : ℝ) / (2 ^ n : ℕ)) = -1 by field_simp [hne]]
      norm_num
    linarith
  have hτ_sq_lt : τ ^ 2 < (8 * ω ^ ((1 : ℝ) / (2 ^ n : ℕ))) ^ 2 := by
    rw [hroot_sq]
    have hpos_r : 0 < ω ^ ((1 : ℝ) / (2 ^ (n - 1) : ℕ)) := Real.rpow_pos_of_pos hω_pos _
    linarith
  have hτ_lt : τ < 8 * ω ^ ((1 : ℝ) / (2 ^ n : ℕ)) := by
    have htarget_pos : 0 ≤ 8 * ω ^ ((1 : ℝ) / (2 ^ n : ℕ)) := by positivity
    nlinarith
  have hθ_lt1 : θ < 1 := by
    by_contra hge
    push_neg at hge
    have hτ1_eq : τ = 1 := min_eq_right hge
    linarith
  have hτ_eq_θ : τ = θ := min_eq_left hθ_lt1.le
  rw [← hτ_eq_θ]
  exact hτ_lt

lemma roth_lemma_wronskian_data {n : ℕ} (hn_pos : 0 < n)
    (P : MvPolynomial (Fin (n + 1)) ℤ) (hP : P ≠ 0)
    (d : Fin (n + 1) → ℕ) (hd : ∀ j, 0 < d j) (hdeg : ∀ j, P.degreeOf j ≤ d j)
    (ξ : Fin (n + 1) → ℝ)
    (ω : ℝ) (hω_pos : 0 < ω) (hω_lt_half : ω < 1 / 2)
    (hgap : ∀ j : Fin (n + 1), (h : j.val + 1 < n + 1) → (d ⟨j.val + 1, h⟩ : ℝ) ≤ ω * (d j : ℝ)) :
    ∃ (k : ℕ) (U₀ : MvPolynomial (Fin n) ℤ) (V₀ : MvPolynomial (Fin 1) ℤ),
      1 ≤ k ∧ U₀ ≠ 0 ∧ V₀ ≠ 0 ∧
      (∀ j : Fin n, U₀.degreeOf j ≤ k * d j.castSucc) ∧
      V₀.degreeOf 0 ≤ k * d (Fin.last n) ∧
      polyL1 U₀ ≤ (16 ^ (d ⟨0, Nat.succ_pos n⟩) * polyL1 P) ^ k ∧
      polyL1 V₀ ≤ (16 ^ (d ⟨0, Nat.succ_pos n⟩) * polyL1 P) ^ k ∧
      (1 / 4 : ℝ) * (min (polyIndex (MvPolynomial.map (Int.castRingHom ℝ) P) ξ d) 1) ^ 2 - ω ≤
        polyIndex (MvPolynomial.map (Int.castRingHom ℝ) U₀) (fun j => ξ j.castSucc) (fun j => k * d j.castSucc) +
          polyIndex (MvPolynomial.map (Int.castRingHom ℝ) V₀) (fun _ => ξ (Fin.last n)) (fun _ => k * d (Fin.last n)) := by
  obtain ⟨k, hk1, hk2, φ, ψ, hφ_li, hψ_li, hP_decomp⟩ :=
    decompose_last_var P hP (d (Fin.last n)) (hdeg (Fin.last n))
  have hk_pos : 0 < k := by omega
  obtain ⟨jIdx, hj_wt, hdetU_ne⟩ := exists_wronskian_indices hk_pos φ hφ_li
  have hdetV_ne := wronskian_1d_ne_zero hk_pos ψ hψ_li
  let M_Z : Matrix (Fin k) (Fin k) (MvPolynomial (Fin (n + 1)) ℤ) :=
    Matrix.of fun t u => hasseDeriv (Fin.snoc (jIdx t) u.val) P
  let W : MvPolynomial (Fin (n + 1)) ℤ := M_Z.det
  let detU : RatMvPoly n := (Matrix.of fun t s : Fin k => hasseDeriv (jIdx t) (φ s)).det
  let detV : RatMvPoly 1 := (Matrix.of fun u s : Fin k => hasseDeriv (fun _ => u.val) (ψ s)).det
  have hW_rat : MvPolynomial.map (Int.castRingHom ℚ) W = embedInit detU * embedLast detV := by
    let A : Matrix (Fin k) (Fin k) (RatMvPoly (n + 1)) :=
      Matrix.of fun t s => embedInit (hasseDeriv (jIdx t) (φ s))
    let B : Matrix (Fin k) (Fin k) (RatMvPoly (n + 1)) :=
      Matrix.of fun s u => embedLast (hasseDeriv (fun _ => u.val) (ψ s))
    have hM_mul : (MvPolynomial.map (Int.castRingHom ℚ)).mapMatrix M_Z = A * B := by
      refine Matrix.ext fun t u => ?_
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, M_Z, Matrix.of_apply, Matrix.mul_apply, A, B]
      rw [hasseDeriv_map, hP_decomp, hasseDeriv_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [hasseDeriv_embedInit_mul_embedLast]
      have h1 : (fun i : Fin n => Fin.snoc (α := fun _ => ℕ) (jIdx t) u.val i.castSucc) = jIdx t :=
        funext fun i => by simp
      have h2 : (fun _ : Fin 1 => Fin.snoc (α := fun _ => ℕ) (jIdx t) u.val (Fin.last n)) = fun _ => u.val :=
        funext fun _ => by simp
      rw [h1, h2]
    have hdetA : A.det = embedInit detU := by
      have hmapA : A = embedInit.toRingHom.mapMatrix (Matrix.of fun t s : Fin k => hasseDeriv (jIdx t) (φ s)) :=
        Matrix.ext fun t s => rfl
      rw [hmapA, ← RingHom.map_det]; rfl
    have hdetB : B.det = embedLast detV := by
      have hmapB : B.transpose = embedLast.toRingHom.mapMatrix (Matrix.of fun u s : Fin k => hasseDeriv (fun _ => u.val) (ψ s)) :=
        Matrix.ext fun u s => rfl
      rw [← Matrix.det_transpose, hmapB, ← RingHom.map_det]; rfl
    calc MvPolynomial.map (Int.castRingHom ℚ) W
        = ((MvPolynomial.map (Int.castRingHom ℚ)).mapMatrix M_Z).det := by
            rw [← RingHom.map_det]
      _ = (A * B).det := by rw [hM_mul]
      _ = A.det * B.det := Matrix.det_mul A B
      _ = embedInit detU * embedLast detV := by rw [hdetA, hdetB]
  have hW_ne : W ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hW_rat
    exact embedInit_mul_embedLast_ne_zero hdetU_ne hdetV_ne hW_rat.symm
  obtain ⟨U₀, V₀, hU₀_ne, hV₀_ne, hW_fac⟩ :=
    int_factor_of_rat_embedInit_mul_embedLast hW_ne hW_rat
  have hdeg_W : ∀ i : Fin (n + 1), W.degreeOf i ≤ k * d i := by
    intro i
    dsimp only [W]
    rw [Matrix.det_apply]
    refine degreeOf_sum_le _ _ i _ fun π _ => ?_
    have hsign : (Equiv.Perm.sign π • ∏ t : Fin k, M_Z (π t) t).degreeOf i =
        (∏ t : Fin k, M_Z (π t) t).degreeOf i := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h1 | hneg
      · simp [h1]
      · simp [hneg, degreeOf_neg]
    rw [hsign]
    calc (∏ t : Fin k, M_Z (π t) t).degreeOf i
        ≤ ∑ t : Fin k, (M_Z (π t) t).degreeOf i := degreeOf_prod_le _ _ i
      _ ≤ ∑ _t : Fin k, d i := Finset.sum_le_sum fun t _ =>
          (degreeOf_hasseDeriv_le _ P i).trans ((Nat.sub_le _ _).trans (hdeg i))
      _ = k * d i := by simp
  have hdeg_U₀ : ∀ j : Fin n, U₀.degreeOf j ≤ k * d j.castSucc := fun j =>
    (degreeOf_embedInit_mul_embedLast_castSucc hV₀_ne j).trans (hW_fac ▸ hdeg_W j.castSucc)
  have hdeg_V₀ : V₀.degreeOf 0 ≤ k * d (Fin.last n) :=
    (degreeOf_embedInit_mul_embedLast_last hU₀_ne).trans (hW_fac ▸ hdeg_W (Fin.last n))
  have hstep_half : ∀ j : Fin (n + 1), (h : j.val + 1 < n + 1) →
      (d ⟨j.val + 1, h⟩ : ℝ) ≤ (1 / 2 : ℝ) * (d j : ℝ) := fun j h =>
    (hgap j h).trans (mul_le_mul_of_nonneg_right hω_lt_half.le (Nat.cast_nonneg _))
  have hsum_d : ∑ j : Fin (n + 1), d j ≤ 2 * d ⟨0, Nat.succ_pos n⟩ :=
    sum_deg_le_two_mul_first (Nat.succ_pos n) d hstep_half
  have hstep_le : ∀ j : Fin (n + 1), (h : j.val + 1 < n + 1) →
      (d ⟨j.val + 1, h⟩ : ℝ) ≤ (d j : ℝ) := fun j h =>
    (hstep_half j h).trans (by linarith [Nat.cast_nonneg (α := ℝ) (d j)])
  have hd_last_le : d (Fin.last n) ≤ d ⟨0, Nat.succ_pos n⟩ :=
    deg_le_first (Nat.succ_pos n) d hstep_le (Fin.last n)
  have hL1_W : polyL1 W ≤ (16 ^ (d ⟨0, Nat.succ_pos n⟩) * polyL1 P) ^ k := by
    dsimp only [W]
    rw [Matrix.det_apply]
    refine (polyL1_sum_le _ _).trans ?_
    have hterm : ∀ π : Equiv.Perm (Fin k),
        polyL1 (Equiv.Perm.sign π • ∏ t : Fin k, M_Z (π t) t) ≤
          (4 ^ (d ⟨0, Nat.succ_pos n⟩) * polyL1 P) ^ k := by
      intro π
      have hsign : polyL1 (Equiv.Perm.sign π • ∏ t : Fin k, M_Z (π t) t) =
          polyL1 (∏ t : Fin k, M_Z (π t) t) := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h1 | hneg
        · simp [h1]
        · simp [hneg, polyL1_neg]
      rw [hsign]
      calc polyL1 (∏ t : Fin k, M_Z (π t) t)
          ≤ ∏ t : Fin k, polyL1 (M_Z (π t) t) := polyL1_prod_le _ _
        _ ≤ ∏ _t : Fin k, (4 ^ (d ⟨0, Nat.succ_pos n⟩) * polyL1 P) := by
            refine Finset.prod_le_prod fun t _ => ?_
            refine (polyL1_hasseDeriv_le _ P d hdeg).trans ?_
            refine Nat.mul_le_mul_right _ ?_
            calc 2 ^ (∑ j : Fin (n + 1), d j)
                ≤ 2 ^ (2 * d ⟨0, Nat.succ_pos n⟩) := Nat.pow_le_pow_right (by omega) hsum_d
              _ = 4 ^ (d ⟨0, Nat.succ_pos n⟩) := by rw [pow_mul]; norm_num
        _ = (4 ^ (d ⟨0, Nat.succ_pos n⟩) * polyL1 P) ^ k := by simp
    calc ∑ π : Equiv.Perm (Fin k), polyL1 (Equiv.Perm.sign π • ∏ t : Fin k, M_Z (π t) t)
        ≤ ∑ _π : Equiv.Perm (Fin k), (4 ^ (d ⟨0, Nat.succ_pos n⟩) * polyL1 P) ^ k :=
          Finset.sum_le_sum fun π _ => hterm π
      _ = Nat.factorial k * (4 ^ (d ⟨0, Nat.succ_pos n⟩) * polyL1 P) ^ k := by
          simp [Fintype.card_perm]
      _ ≤ (4 ^ (d ⟨0, Nat.succ_pos n⟩)) ^ k * (4 ^ (d ⟨0, Nat.succ_pos n⟩) * polyL1 P) ^ k := by
          refine Nat.mul_le_mul_right _ ?_
          have hfac_le : Nat.factorial k ≤ k ^ k := Nat.factorial_le_pow k
          have hk_le_pow : k ≤ 4 ^ (d ⟨0, Nat.succ_pos n⟩) := by
            have h2d : d (Fin.last n) + 1 ≤ 2 ^ (d (Fin.last n)) := by
              have := Nat.lt_two_pow_self (n := d (Fin.last n))
              omega
            calc k ≤ d (Fin.last n) + 1 := hk2
              _ ≤ 2 ^ (d (Fin.last n)) := h2d
              _ ≤ 2 ^ (d ⟨0, Nat.succ_pos n⟩) := Nat.pow_le_pow_right (by omega) hd_last_le
              _ ≤ 4 ^ (d ⟨0, Nat.succ_pos n⟩) := Nat.pow_le_pow_left (by omega) _
          exact hfac_le.trans (Nat.pow_le_pow_left hk_le_pow k)
      _ = (16 ^ (d ⟨0, Nat.succ_pos n⟩) * polyL1 P) ^ k := by
          rw [← mul_pow, ← mul_assoc, ← mul_pow]; norm_num
  have hL1_U₀ : polyL1 U₀ ≤ (16 ^ (d ⟨0, Nat.succ_pos n⟩) * polyL1 P) ^ k := by
    have hprod : polyL1 W = polyL1 U₀ * polyL1 V₀ := by rw [hW_fac, polyL1_embedInit_mul_embedLast]
    have hV1 : 1 ≤ polyL1 V₀ := polyL1_pos_iff.mpr hV₀_ne
    calc polyL1 U₀ = polyL1 U₀ * 1 := (mul_one _).symm
      _ ≤ polyL1 U₀ * polyL1 V₀ := Nat.mul_le_mul_left _ hV1
      _ = polyL1 W := hprod.symm
      _ ≤ (16 ^ (d ⟨0, Nat.succ_pos n⟩) * polyL1 P) ^ k := hL1_W
  have hL1_V₀ : polyL1 V₀ ≤ (16 ^ (d ⟨0, Nat.succ_pos n⟩) * polyL1 P) ^ k := by
    have hprod : polyL1 W = polyL1 U₀ * polyL1 V₀ := by rw [hW_fac, polyL1_embedInit_mul_embedLast]
    have hU1 : 1 ≤ polyL1 U₀ := polyL1_pos_iff.mpr hU₀_ne
    calc polyL1 V₀ = 1 * polyL1 V₀ := (one_mul _).symm
      _ ≤ polyL1 U₀ * polyL1 V₀ := Nat.mul_le_mul_right _ hU1
      _ = polyL1 W := hprod.symm
      _ ≤ (16 ^ (d ⟨0, Nat.succ_pos n⟩) * polyL1 P) ^ k := hL1_W
  let PR : MvPolynomial (Fin (n + 1)) ℝ := MvPolynomial.map (Int.castRingHom ℝ) P
  let WR : MvPolynomial (Fin (n + 1)) ℝ := MvPolynomial.map (Int.castRingHom ℝ) W
  let U₀R : MvPolynomial (Fin n) ℝ := MvPolynomial.map (Int.castRingHom ℝ) U₀
  let V₀R : MvPolynomial (Fin 1) ℝ := MvPolynomial.map (Int.castRingHom ℝ) V₀
  have hWR_fac : WR = embedInit U₀R * embedLast V₀R := by
    simp only [WR, U₀R, V₀R, hW_fac, map_mul, embedInit, embedLast, MvPolynomial.map_rename]
  have hU₀R_ne : U₀R ≠ 0 := fun h0 =>
    hU₀_ne (MvPolynomial.map_injective (Int.castRingHom ℝ) Int.cast_injective (by rwa [map_zero]))
  have hV₀R_ne : V₀R ≠ 0 := fun h0 =>
    hV₀_ne (MvPolynomial.map_injective (Int.castRingHom ℝ) Int.cast_injective (by rwa [map_zero]))
  have hWR_ne : WR ≠ 0 := fun h0 =>
    hW_ne (MvPolynomial.map_injective (Int.castRingHom ℝ) Int.cast_injective (by rwa [map_zero]))
  have hind_W_eq : polyIndex WR ξ (fun j => k * d j) =
      polyIndex U₀R (fun j => ξ j.castSucc) (fun j => k * d j.castSucc) +
        polyIndex V₀R (fun _ => ξ (Fin.last n)) (fun _ => k * d (Fin.last n)) := by
    rw [hWR_fac]
    exact polyIndex_embedInit_mul_embedLast hU₀R_ne hV₀R_ne ξ (fun j => k * d j)
  let θ : ℝ := polyIndex PR ξ d
  let τ : ℝ := min θ 1
  have hτ0 : 0 ≤ τ := le_min (polyIndex_nonneg PR ξ d) zero_le_one
  have hτ1 : τ ≤ 1 := min_le_right θ 1
  have hτ_le_θ : τ ≤ θ := min_le_left θ 1
  have hind_W_lb : (1 / 4 : ℝ) * (k : ℝ) * τ ^ 2 - (k : ℝ) * ω ≤ polyIndex WR ξ d := by
    have hWR_det : WR = ∑ π : Equiv.Perm (Fin k),
        Equiv.Perm.sign π • ∏ t : Fin k, hasseDeriv (Fin.snoc (jIdx (π t)) t.val) PR := by
      have hdetM : WR = ((MvPolynomial.map (Int.castRingHom ℝ)).mapMatrix M_Z).det := by
        dsimp only [WR, W]
        rw [← RingHom.map_det]
      rw [hdetM, Matrix.det_apply]
      refine Finset.sum_congr rfl fun π _ => ?_
      congr 1
      refine Finset.prod_congr rfl fun t _ => ?_
      simp [M_Z, PR, hasseDeriv_map]
    rw [hWR_det]
    refine polyIndex_sum_ge (hWR_det ▸ hWR_ne) fun π _ hπ_ne => ?_
    have hsign_eq : polyIndex (Equiv.Perm.sign π •
          ∏ t : Fin k, hasseDeriv (Fin.snoc (jIdx (π t)) t.val) PR) ξ d =
        polyIndex (∏ t : Fin k, hasseDeriv (Fin.snoc (jIdx (π t)) t.val) PR) ξ d := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h1 | hneg
      · simp [h1]
      · simp [hneg, polyIndex_neg]
    have hprod_ne : (∏ t : Fin k, hasseDeriv (Fin.snoc (jIdx (π t)) t.val) PR) ≠ 0 := by
      intro h0; rw [h0, smul_zero] at hπ_ne; exact hπ_ne rfl
    rw [hsign_eq]
    refine le_trans ?_ (polyIndex_prod_ge Finset.univ _ ξ d hprod_ne)
    have hterm_lb : ∀ t : Fin k,
        max (0 : ℝ) (τ - (t.val : ℝ) / (d (Fin.last n) : ℝ)) - ω ≤
          polyIndex (hasseDeriv (Fin.snoc (jIdx (π t)) t.val) PR) ξ d := by
      intro t
      have hfac_ne : hasseDeriv (Fin.snoc (jIdx (π t)) t.val) PR ≠ 0 := fun h0 =>
        hprod_ne (Finset.prod_eq_zero (Finset.mem_univ t) h0)
      have h1 := polyIndex_hasseDeriv_ge hfac_ne ξ d
      have h2 := polyIndex_nonneg (hasseDeriv (Fin.snoc (jIdx (π t)) t.val) PR) ξ d
      have hwt_split : indexWeight d (Fin.snoc (jIdx (π t)) t.val) =
          (∑ u : Fin n, (jIdx (π t) u : ℝ) / (d u.castSucc : ℝ)) +
            (t.val : ℝ) / (d (Fin.last n) : ℝ) := by
        rw [indexWeight, Fin.sum_univ_castSucc]
        simp only [Fin.snoc_castSucc, Fin.snoc_last]
      have hj_le_ω : ∑ u : Fin n, (jIdx (π t) u : ℝ) / (d u.castSucc : ℝ) ≤ ω := by
        let prevIdx : Fin (n + 1) := ⟨n - 1, by omega⟩
        have hd_prev_pos : (0 : ℝ) < (d prevIdx : ℝ) := by exact_mod_cast hd prevIdx
        have hsum_le : ∑ u : Fin n, (jIdx (π t) u : ℝ) / (d u.castSucc : ℝ) ≤
            (∑ u : Fin n, (jIdx (π t) u : ℝ)) / (d prevIdx : ℝ) := by
          rw [Finset.sum_div]
          refine Finset.sum_le_sum fun u _ => ?_
          have hd_ge : d prevIdx ≤ d u.castSucc :=
            deg_le_prev d hstep_le (by dsimp [prevIdx]; omega)
          exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) hd_prev_pos (by exact_mod_cast hd_ge)
        have hj_bound : (∑ u : Fin n, (jIdx (π t) u : ℝ)) ≤ (d (Fin.last n) : ℝ) := by
          have h1 : ∑ u : Fin n, jIdx (π t) u ≤ (π t).val := hj_wt (π t)
          have h2 : (π t).val ≤ d (Fin.last n) := by have := (π t).isLt; omega
          exact_mod_cast (h1.trans h2)
        have hgap_last : (d (Fin.last n) : ℝ) ≤ ω * (d prevIdx : ℝ) := by
          have h := hgap prevIdx (by dsimp [prevIdx]; omega)
          have heq : (⟨prevIdx.val + 1, by dsimp [prevIdx]; omega⟩ : Fin (n + 1)) = Fin.last n := by
            ext; dsimp [prevIdx, Fin.last]; omega
          rwa [heq] at h
        calc ∑ u : Fin n, (jIdx (π t) u : ℝ) / (d u.castSucc : ℝ)
            ≤ (∑ u : Fin n, (jIdx (π t) u : ℝ)) / (d prevIdx : ℝ) := hsum_le
          _ ≤ (d (Fin.last n) : ℝ) / (d prevIdx : ℝ) := div_le_div_of_nonneg_right hj_bound hd_prev_pos.le
          _ ≤ ω := (div_le_iff₀ hd_prev_pos).mpr hgap_last
      have h3 : τ - (t.val : ℝ) / (d (Fin.last n) : ℝ) - ω ≤
          polyIndex (hasseDeriv (Fin.snoc (jIdx (π t)) t.val) PR) ξ d := by
        rw [hwt_split] at h1
        linarith
      have h4 : 0 - ω ≤ polyIndex (hasseDeriv (Fin.snoc (jIdx (π t)) t.val) PR) ξ d := by linarith
      exact sub_le_iff_le_add.mpr (max_le (by linarith) (by linarith))
    have hsum_range := sum_max_sub_ge_quarter_sq (hd (Fin.last n)) hk1 hk2 hτ0 hτ1
    have hsum_fin : ∑ t : Fin k, max (0 : ℝ) (τ - (t.val : ℝ) / (d (Fin.last n) : ℝ)) =
        ∑ r ∈ Finset.range k, max (0 : ℝ) (τ - (r : ℝ) / (d (Fin.last n) : ℝ)) := by
      rw [Fin.sum_univ_eq_sum_range (fun r => max (0 : ℝ) (τ - (r : ℝ) / (d (Fin.last n) : ℝ))) k]
    calc (1 / 4 : ℝ) * (k : ℝ) * τ ^ 2 - (k : ℝ) * ω
        ≤ (∑ r ∈ Finset.range k, max (0 : ℝ) (τ - (r : ℝ) / (d (Fin.last n) : ℝ))) - (k : ℝ) * ω := by linarith
      _ = (∑ t : Fin k, max (0 : ℝ) (τ - (t.val : ℝ) / (d (Fin.last n) : ℝ))) - ∑ _t : Fin k, ω := by
          rw [hsum_fin]; simp
      _ = ∑ t : Fin k, (max (0 : ℝ) (τ - (t.val : ℝ) / (d (Fin.last n) : ℝ)) - ω) :=
          (Finset.sum_sub_distrib _ _).symm
      _ ≤ ∑ t : Fin k, polyIndex (hasseDeriv (Fin.snoc (jIdx (π t)) t.val) PR) ξ d :=
          Finset.sum_le_sum fun t _ => hterm_lb t
  have hind_W_scale : (1 / 4 : ℝ) * τ ^ 2 - ω ≤ polyIndex WR ξ (fun j => k * d j) := by
    rw [polyIndex_scale_deg hWR_ne ξ d hk_pos]
    have hkpos_r : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk_pos
    rw [le_div_iff₀ hkpos_r]
    linarith
  exact ⟨k, U₀, V₀, hk1, hU₀_ne, hV₀_ne, hdeg_U₀, hdeg_V₀, hL1_U₀, hL1_V₀, hind_W_eq ▸ hind_W_scale⟩

/-- Main Roth's Lemma for arbitrary m >= 1:
if 0 < ω < 8 ^ (-(2 ^ (m - 1))), d_1 >= ... >= d_m >= 1 with d_{j+1} <= ω d_j,
and q_j ^ (ω d_j) > 16 ^ (m d_1) * L1(P) for all j, then ind(P; p/q, d) < 8 * ω ^ (1 / 2 ^ (m - 1)). -/
theorem roth_lemma : ∀ (m : ℕ) (hm : 0 < m)
    (P : MvPolynomial (Fin m) ℤ) (hP : P ≠ 0)
    (d : Fin m → ℕ) (hd : ∀ j, 0 < d j) (hdeg : ∀ j, P.degreeOf j ≤ d j)
    (p : Fin m → ℤ) (q : Fin m → ℕ) (hq : ∀ j, 0 < q j) (hcop : ∀ j, (p j).natAbs.Coprime (q j))
    (ω : ℝ) (hω_pos : 0 < ω) (hω_small : ω < (8 : ℝ) ^ (-((2 ^ (m - 1) : ℕ) : ℝ)))
    (hgap : ∀ j : Fin m, (h : j.val + 1 < m) → (d ⟨j.val + 1, h⟩ : ℝ) ≤ ω * (d j : ℝ))
    (hbig : ∀ j : Fin m, (16 : ℝ) ^ (m * d ⟨0, hm⟩) * (polyL1 P : ℝ) < (q j : ℝ) ^ (ω * (d j : ℝ))),
    polyIndex (MvPolynomial.map (Int.castRingHom ℝ) P)
      (fun j => (p j : ℝ) / (q j : ℝ)) d < 8 * ω ^ ((1 : ℝ) / (2 ^ (m - 1) : ℕ))
  | 0, hm, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => absurd hm (lt_irrefl 0)
  | 1, _, P, hP, d, hd, hdeg, p, q, hq, hcop, ω, hω_pos, _, _, hbig => by
    have hL1_lt : (polyL1 P : ℝ) < (q 0 : ℝ) ^ (ω * (d 0 : ℝ)) := by
      have hb : (16 : ℝ) ^ (1 * d 0) * (polyL1 P : ℝ) < (q 0 : ℝ) ^ (ω * (d 0 : ℝ)) := hbig 0
      have h16 : (1 : ℝ) ≤ (16 : ℝ) ^ (1 * d 0) := one_le_pow₀ (by norm_num)
      have hnn : (0 : ℝ) ≤ (polyL1 P : ℝ) := Nat.cast_nonneg _
      nlinarith
    have h1 := roth_lemma_one hP (hd 0) (hdeg 0) (hq 0) (hcop 0) hω_pos hL1_lt
    have heq_ξ : (fun j : Fin 1 => (p j : ℝ) / (q j : ℝ)) = fun _ => (p 0 : ℝ) / (q 0 : ℝ) :=
      funext fun j => by rw [Subsingleton.elim j 0]
    have heq_d : d = fun _ => d 0 := funext fun j => by rw [Subsingleton.elim j 0]
    rw [heq_ξ, heq_d]
    have h8 : ω < 8 * ω ^ ((1 : ℝ) / (2 ^ (1 - 1) : ℕ)) := by
      simp only [Nat.sub_self, pow_zero, Nat.cast_one, div_one, Real.rpow_one]
      linarith
    exact h1.trans h8
  | m + 2, _, P, hP, d, hd, hdeg, p, q, hq, hcop, ω, hω_pos, hω_small, hgap, hbig => by
    let n : ℕ := m + 1
    have hn_pos : 0 < n := Nat.succ_pos m
    have hω_small' : ω < (8 : ℝ) ^ (-((2 ^ n : ℕ) : ℝ)) := by
      simpa [n] using hω_small
    have hω_lt_half : ω < 1 / 2 := by
      have h1 : (8 : ℝ) ^ (-((2 ^ n : ℕ) : ℝ)) ≤ (8 : ℝ) ^ (-(1 : ℝ)) := by
        refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
        have hpow : (1 : ℕ) ≤ 2 ^ n := Nat.one_le_pow n 2 (by norm_num)
        have hcast : (1 : ℝ) ≤ ((2 ^ n : ℕ) : ℝ) := by exact_mod_cast hpow
        linarith
      have h2 : (8 : ℝ) ^ (-(1 : ℝ)) = 1 / 8 := by norm_num
      exact (hω_small'.trans_le (h1.trans_eq h2)).trans (by norm_num)
    let ξ : Fin (n + 1) → ℝ := fun j => (p j : ℝ) / (q j : ℝ)
    obtain ⟨k, U₀, V₀, hk1, hU₀_ne, hV₀_ne, hdeg_U₀, hdeg_V₀, hL1_U₀, hL1_V₀, hquad⟩ :=
      roth_lemma_wronskian_data hn_pos P hP d hd hdeg ξ ω hω_pos hω_lt_half hgap
    have hk_pos : 0 < k := by omega
    have hω_prev : ω < (8 : ℝ) ^ (-((2 ^ (n - 1) : ℕ) : ℝ)) := by
      refine lt_of_lt_of_le hω_small' (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_)
      have hle : 2 ^ (n - 1) ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) (Nat.sub_le n 1)
      have hcast : ((2 ^ (n - 1) : ℕ) : ℝ) ≤ ((2 ^ n : ℕ) : ℝ) := by exact_mod_cast hle
      linarith
    have hU₀_big : ∀ j : Fin n,
        (16 : ℝ) ^ (n * (k * d (⟨0, hn_pos⟩ : Fin n).castSucc)) * (polyL1 U₀ : ℝ) <
          (q j.castSucc : ℝ) ^ (ω * ((k * d j.castSucc : ℕ) : ℝ)) := by
      intro j
      have hd0_eq : d (⟨0, hn_pos⟩ : Fin n).castSucc = d ⟨0, Nat.succ_pos n⟩ := rfl
      rw [hd0_eq]
      have hbj := hbig j.castSucc
      have hbase_nn : (0 : ℝ) ≤ (16 : ℝ) ^ ((n + 1) * d ⟨0, Nat.succ_pos n⟩) * (polyL1 P : ℝ) := by positivity
      have hpow_lt : ((16 : ℝ) ^ ((n + 1) * d ⟨0, Nat.succ_pos n⟩) * (polyL1 P : ℝ)) ^ k <
          ((q j.castSucc : ℝ) ^ (ω * (d j.castSucc : ℝ))) ^ k :=
        pow_lt_pow_left₀ hbj hbase_nn (Nat.ne_of_gt hk_pos)
      have hrhs : ((q j.castSucc : ℝ) ^ (ω * (d j.castSucc : ℝ))) ^ k =
          (q j.castSucc : ℝ) ^ (ω * ((k * d j.castSucc : ℕ) : ℝ)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]
        congr 1; push_cast; ring
      rw [hrhs] at hpow_lt
      refine lt_of_le_of_lt ?_ hpow_lt
      have hU_real : (polyL1 U₀ : ℝ) ≤ ((16 : ℝ) ^ (d ⟨0, Nat.succ_pos n⟩) * (polyL1 P : ℝ)) ^ k := by
        exact_mod_cast hL1_U₀
      calc (16 : ℝ) ^ (n * (k * d ⟨0, Nat.succ_pos n⟩)) * (polyL1 U₀ : ℝ)
          ≤ (16 : ℝ) ^ (n * (k * d ⟨0, Nat.succ_pos n⟩)) *
              ((16 : ℝ) ^ (d ⟨0, Nat.succ_pos n⟩) * (polyL1 P : ℝ)) ^ k :=
            mul_le_mul_of_nonneg_left hU_real (by positivity)
        _ = ((16 : ℝ) ^ (n * d ⟨0, Nat.succ_pos n⟩)) ^ k *
              ((16 : ℝ) ^ (d ⟨0, Nat.succ_pos n⟩) * (polyL1 P : ℝ)) ^ k := by
            rw [← pow_mul, show n * d ⟨0, Nat.succ_pos n⟩ * k = n * (k * d ⟨0, Nat.succ_pos n⟩) by ring]
        _ = ((16 : ℝ) ^ (n * d ⟨0, Nat.succ_pos n⟩) * (16 : ℝ) ^ (d ⟨0, Nat.succ_pos n⟩) * (polyL1 P : ℝ)) ^ k := by
            rw [← mul_pow, mul_assoc]
        _ = ((16 : ℝ) ^ ((n + 1) * d ⟨0, Nat.succ_pos n⟩) * (polyL1 P : ℝ)) ^ k := by
            rw [← pow_add, show n * d ⟨0, Nat.succ_pos n⟩ + d ⟨0, Nat.succ_pos n⟩ = (n + 1) * d ⟨0, Nat.succ_pos n⟩ by ring]
    have hind_U₀ : polyIndex (MvPolynomial.map (Int.castRingHom ℝ) U₀)
        (fun j => ξ j.castSucc) (fun j => k * d j.castSucc) <
        8 * ω ^ ((1 : ℝ) / (2 ^ (n - 1) : ℕ)) :=
      roth_lemma n hn_pos U₀ hU₀_ne (fun j => k * d j.castSucc)
        (fun j => Nat.mul_pos hk_pos (hd j.castSucc)) hdeg_U₀
        (fun j => p j.castSucc) (fun j => q j.castSucc) (fun j => hq j.castSucc)
        (fun j => hcop j.castSucc) ω hω_pos hω_prev
        (fun j hj => by
          have h := hgap j.castSucc (by dsimp; omega)
          push_cast
          have heq1 : (⟨j.val + 1, by omega⟩ : Fin n).castSucc = ⟨j.castSucc.val + 1, by dsimp; omega⟩ := rfl
          rw [heq1]
          calc (k : ℝ) * (d ⟨j.castSucc.val + 1, by dsimp; omega⟩ : ℝ)
              ≤ (k : ℝ) * (ω * (d j.castSucc : ℝ)) := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)
            _ = ω * ((k : ℝ) * (d j.castSucc : ℝ)) := by ring)
        hU₀_big
    have hV₀_big : (polyL1 V₀ : ℝ) < (q (Fin.last n) : ℝ) ^ (ω * ((k * d (Fin.last n) : ℕ) : ℝ)) := by
      have hbm := hbig (Fin.last n)
      have h1 : (16 : ℝ) ^ (d ⟨0, Nat.succ_pos n⟩) * (polyL1 P : ℝ) <
          (q (Fin.last n) : ℝ) ^ (ω * (d (Fin.last n) : ℝ)) := by
        have hpow_le : (16 : ℝ) ^ (d ⟨0, Nat.succ_pos n⟩) ≤ (16 : ℝ) ^ ((n + 1) * d ⟨0, Nat.succ_pos n⟩) :=
          pow_le_pow_right₀ (by norm_num) (Nat.le_mul_of_pos_left _ (Nat.succ_pos n))
        exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hpow_le (Nat.cast_nonneg _)) hbm
      have hpow_lt : ((16 : ℝ) ^ (d ⟨0, Nat.succ_pos n⟩) * (polyL1 P : ℝ)) ^ k <
          ((q (Fin.last n) : ℝ) ^ (ω * (d (Fin.last n) : ℝ))) ^ k :=
        pow_lt_pow_left₀ h1 (by positivity) (Nat.ne_of_gt hk_pos)
      have hrhs : ((q (Fin.last n) : ℝ) ^ (ω * (d (Fin.last n) : ℝ))) ^ k =
          (q (Fin.last n) : ℝ) ^ (ω * ((k * d (Fin.last n) : ℕ) : ℝ)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]
        congr 1; push_cast; ring
      rw [hrhs] at hpow_lt
      exact lt_of_le_of_lt (by exact_mod_cast hL1_V₀) hpow_lt
    have hind_V₀ : polyIndex (MvPolynomial.map (Int.castRingHom ℝ) V₀)
        (fun _ => ξ (Fin.last n)) (fun _ => k * d (Fin.last n)) < ω :=
      roth_lemma_one hV₀_ne (Nat.mul_pos hk_pos (hd (Fin.last n))) hdeg_V₀
        (hq (Fin.last n)) (hcop (Fin.last n)) hω_pos hV₀_big
    exact roth_lemma_quadratic_close hn_pos hω_pos hω_small' (polyIndex_nonneg _ _ _) hind_U₀ hind_V₀ hquad

end Conjectures.Goldbach.Siegel1929MordellEquationFinitelyManySolutions.Roth1955
