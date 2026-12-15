import Mathlib
import Conjectures.TwinPrimes.F3ChowlaSmallSlopeLinearFormsAndGcdStripping

namespace Conjectures.TwinPrimes.F3ChowlaLiouvilleAux

open scoped BigOperators Classical
open Polynomial Finset

noncomputable section

abbrev R := Polynomial (ZMod 3)

/-! ### Part 1: Integer square-divisor Möbius sieve identity -/

private lemma nat_exists_squarefree_mul_sq (n : ℕ) (hn : 1 ≤ n) :
    ∃ s r : ℕ, Squarefree s ∧ n = s * r ^ 2 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hsq : Squarefree n
    · exact ⟨n, 1, hsq, by ring⟩
    · rw [Squarefree] at hsq
      push Not at hsq
      obtain ⟨d, hd, hnu⟩ := hsq
      have hd0 : d ≠ 0 := by
        intro h0
        subst h0
        simp only [zero_mul, zero_dvd_iff] at hd
        omega
      have hd1 : d ≠ 1 := by
        intro h1
        subst h1
        exact hnu isUnit_one
      have hd2 : 2 ≤ d := by omega
      obtain ⟨m, hm⟩ := hd
      have hm1 : 1 ≤ m := by
        by_contra h0
        have : m = 0 := by omega
        subst this
        simp at hm
        omega
      have hmlt : m < n := by
        have : 4 ≤ d * d := by nlinarith
        nlinarith
      obtain ⟨s, r, hs, hsr⟩ := ih m hmlt hm1
      exact ⟨s, d * r, hs, by rw [hm, hsr]; ring⟩

private lemma nat_sq_decomp_unique {n s₁ r₁ s₂ r₂ : ℕ} (hn : n ≠ 0)
    (hs₁ : Squarefree s₁) (hs₂ : Squarefree s₂)
    (h₁ : n = s₁ * r₁ ^ 2) (h₂ : n = s₂ * r₂ ^ 2) : r₁ = r₂ := by
  have hs₁0 : s₁ ≠ 0 := by intro h; subst h; simp at h₁; exact hn h₁
  have hr₁0 : r₁ ≠ 0 := by intro h; subst h; simp at h₁; exact hn h₁
  have hs₂0 : s₂ ≠ 0 := by intro h; subst h; simp at h₂; exact hn h₂
  have hr₂0 : r₂ ≠ 0 := by intro h; subst h; simp at h₂; exact hn h₂
  apply Nat.eq_of_factorization_eq hr₁0 hr₂0
  intro p
  have hfac : (s₁ * r₁ ^ 2).factorization p = (s₂ * r₂ ^ 2).factorization p := by
    rw [← h₁, ← h₂]
  rw [Nat.factorization_mul hs₁0 (pow_ne_zero 2 hr₁0),
      Nat.factorization_mul hs₂0 (pow_ne_zero 2 hr₂0),
      Nat.factorization_pow, Nat.factorization_pow] at hfac
  simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul] at hfac
  have hle₁ : s₁.factorization p ≤ 1 := (Nat.squarefree_iff_factorization_le_one hs₁0).mp hs₁ p
  have hle₂ : s₂.factorization p ≤ 1 := (Nat.squarefree_iff_factorization_le_one hs₂0).mp hs₂ p
  omega

lemma conjunct1 (n : ℕ) (hn : 1 ≤ n) :
    ((Finset.Icc 1 n).filter (fun d => d ^ 2 ∣ n)).sum
      (fun d => (ArithmeticFunction.moebius (n / d ^ 2) : ℤ)) =
      (-1 : ℤ) ^ ((Nat.factorization n).sum (fun _ k => k)) := by
  have hn0 : n ≠ 0 := by omega
  obtain ⟨s, r, hs, hsr⟩ := nat_exists_squarefree_mul_sq n hn
  have hs0 : s ≠ 0 := by intro h; subst h; simp at hsr; omega
  have hr0 : r ≠ 0 := by intro h; subst h; simp at hsr; omega
  have hr_mem : r ∈ (Finset.Icc 1 n).filter (fun d => d ^ 2 ∣ n) := by
    rw [Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨by omega, ?_⟩, ⟨s, by rw [hsr, mul_comm]⟩⟩
    have h1 : r ≤ r ^ 2 := by nlinarith
    have h2 : r ^ 2 ≤ s * r ^ 2 := Nat.le_mul_of_pos_left _ (by omega)
    omega
  rw [Finset.sum_eq_single r]
  · have hdiv : n / r ^ 2 = s := by
      rw [hsr, Nat.mul_div_cancel s (by positivity)]
    rw [hdiv, ArithmeticFunction.moebius_apply_of_squarefree hs,
        ArithmeticFunction.cardFactors_eq_sum_factorization]
    have hfac_n : n.factorization = s.factorization + 2 • r.factorization := by
      rw [hsr, Nat.factorization_mul hs0 (pow_ne_zero 2 hr0), Nat.factorization_pow]
    have hsum_n :
        n.factorization.sum (fun _ k => k) =
          s.factorization.sum (fun _ k => k) + 2 * r.factorization.sum (fun _ k => k) := by
      rw [hfac_n, Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)]
      congr 1
      rw [Finsupp.sum_smul_index' (fun _ => rfl)]
      simp only [smul_eq_mul, Finsupp.sum, Finset.mul_sum]
    rw [hsum_n, pow_add, pow_mul]
    simp
  · intro d hd hdne
    rw [Finset.mem_filter] at hd
    have hnsq : ¬ Squarefree (n / d ^ 2) := by
      intro hsq
      have heq : n = (n / d ^ 2) * d ^ 2 := (Nat.div_mul_cancel hd.2).symm
      exact hdne (nat_sq_decomp_unique hn0 hsq hs heq hsr)
    rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hnsq]
  · intro hnot
    exact absurd hr_mem hnot

/-! ### Part 2: Explicit series bound 9/2 and weighted main-range sum -/

private def antiDiff (m : ℕ) : ℝ :=
  (3 * (m : ℝ) ^ 2 + 9 * (m : ℝ) + 9) / (2 * (3 : ℝ) ^ m)

private lemma antiDiff_step (m : ℕ) :
    antiDiff m - antiDiff (m + 1) = ((m + 1 : ℝ) ^ 2) * (3 : ℝ) ^ (-(m : ℤ)) := by
  unfold antiDiff
  rw [zpow_neg, zpow_natCast]
  have h3 : (3 : ℝ) ^ m ≠ 0 := by positivity
  have h3' : (3 : ℝ) ^ (m + 1) = (3 : ℝ) ^ m * 3 := pow_succ (3 : ℝ) m
  rw [h3']
  push_cast
  field_simp [h3]
  ring

private lemma series_eq_sub_antiDiff (U : ℕ) :
    (Finset.range (U + 1)).sum
      (fun m => ((m + 1 : ℝ) ^ 2) * (3 : ℝ) ^ (-(m : ℤ))) =
      9 / 2 - antiDiff (U + 1) := by
  induction U with
  | zero =>
    simp [antiDiff]
    norm_num
  | succ U ih =>
    rw [Finset.sum_range_succ, ih, ← antiDiff_step (U + 1)]
    ring

lemma conjunct2a (U : ℕ) :
    (Finset.range (U + 1)).sum
      (fun m => ((m + 1 : ℝ) ^ 2) * (3 : ℝ) ^ (-(m : ℤ))) ≤ 9 / 2 := by
  rw [series_eq_sub_antiDiff]
  have hpos : 0 ≤ antiDiff (U + 1) := by
    unfold antiDiff
    positivity
  linarith

lemma conjunct2b (N u : ℕ) (C₀ δ₀ : ℝ) (hC₀ : 0 ≤ C₀) (hδ₀ : 0 < δ₀) (hu : 4 * u ≤ N / 2) :
    (Finset.range (2 * u + 1)).sum
      (fun m => C₀ * ((m + 1 : ℝ) ^ 2) * (3 : ℝ) ^ (-(m : ℤ)) *
        (3 : ℝ) ^ (-(δ₀ * ((N : ℝ) - 2 * (m : ℝ))))) ≤
      (9 / 2) * C₀ * (3 : ℝ) ^ (-((δ₀ / 2) * (N : ℝ))) := by
  have hterm : ∀ m ∈ Finset.range (2 * u + 1),
      C₀ * ((m + 1 : ℝ) ^ 2) * (3 : ℝ) ^ (-(m : ℤ)) *
        (3 : ℝ) ^ (-(δ₀ * ((N : ℝ) - 2 * (m : ℝ)))) ≤
      C₀ * ((m + 1 : ℝ) ^ 2) * (3 : ℝ) ^ (-(m : ℤ)) *
        (3 : ℝ) ^ (-((δ₀ / 2) * (N : ℝ))) := by
    intro m hm
    rw [Finset.mem_range] at hm
    have h4m : 4 * m ≤ N := by omega
    have h4mr : 4 * (m : ℝ) ≤ (N : ℝ) := by exact_mod_cast h4m
    have hexp : -(δ₀ * ((N : ℝ) - 2 * (m : ℝ))) ≤ -((δ₀ / 2) * (N : ℝ)) := by nlinarith
    have hpow : (3 : ℝ) ^ (-(δ₀ * ((N : ℝ) - 2 * (m : ℝ)))) ≤
        (3 : ℝ) ^ (-((δ₀ / 2) * (N : ℝ))) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
    have hnn : 0 ≤ C₀ * ((m + 1 : ℝ) ^ 2) * (3 : ℝ) ^ (-(m : ℤ)) := by positivity
    exact mul_le_mul_of_nonneg_left hpow hnn
  calc
    (Finset.range (2 * u + 1)).sum
        (fun m => C₀ * ((m + 1 : ℝ) ^ 2) * (3 : ℝ) ^ (-(m : ℤ)) *
          (3 : ℝ) ^ (-(δ₀ * ((N : ℝ) - 2 * (m : ℝ)))))
      ≤ (Finset.range (2 * u + 1)).sum
        (fun m => C₀ * ((m + 1 : ℝ) ^ 2) * (3 : ℝ) ^ (-(m : ℤ)) *
          (3 : ℝ) ^ (-((δ₀ / 2) * (N : ℝ)))) := Finset.sum_le_sum hterm
    _ = ((Finset.range (2 * u + 1)).sum
          (fun m => ((m + 1 : ℝ) ^ 2) * (3 : ℝ) ^ (-(m : ℤ)))) *
        (C₀ * (3 : ℝ) ^ (-((δ₀ / 2) * (N : ℝ)))) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun m _ => ?_
          ring
    _ ≤ (9 / 2) * (C₀ * (3 : ℝ) ^ (-((δ₀ / 2) * (N : ℝ)))) := by
          exact mul_le_mul_of_nonneg_right (conjunct2a (2 * u)) (by positivity)
    _ = (9 / 2) * C₀ * (3 : ℝ) ^ (-((δ₀ / 2) * (N : ℝ))) := by ring

/-! ### Part 3A: Monic polynomials over 𝔽₃[T] and cardinality -/

private def polyOfVec {d : ℕ} (c : Fin d → ZMod 3) : R :=
  ∑ i : Fin d, Polynomial.C (c i) * Polynomial.X ^ (i : ℕ)

private lemma coeff_polyOfVec_lt {d : ℕ} (c : Fin d → ZMod 3) (i : Fin d) :
    (polyOfVec c).coeff (i : ℕ) = c i := by
  unfold polyOfVec
  change (Polynomial.lcoeff (ZMod 3) (i : ℕ)) (∑ j : Fin d, Polynomial.C (c j) * Polynomial.X ^ (j : ℕ)) = c i
  rw [map_sum]
  rw [Finset.sum_eq_single i]
  · simp [Polynomial.coeff_C_mul]
  · intro j _ hji
    have hne : (i : ℕ) ≠ (j : ℕ) := fun h => hji (Fin.ext h.symm)
    simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hne]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

private lemma coeff_polyOfVec_ge {d : ℕ} (c : Fin d → ZMod 3) {k : ℕ} (hk : d ≤ k) :
    (polyOfVec c).coeff k = 0 := by
  unfold polyOfVec
  change (Polynomial.lcoeff (ZMod 3) k) (∑ j : Fin d, Polynomial.C (c j) * Polynomial.X ^ (j : ℕ)) = 0
  rw [map_sum]
  refine Finset.sum_eq_zero fun j _ => ?_
  have hne : k ≠ (j : ℕ) := by omega
  simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hne]

private lemma degree_polyOfVec_lt {d : ℕ} (c : Fin d → ZMod 3) :
    (polyOfVec c).degree < (d : WithBot ℕ) := by
  rw [Polynomial.degree_lt_iff_coeff_zero]
  intro k hk
  exact coeff_polyOfVec_ge c hk

private lemma polyOfVec_injective (d : ℕ) :
    Function.Injective (polyOfVec (d := d)) := by
  intro c₁ c₂ h
  funext i
  rw [← coeff_polyOfVec_lt c₁ i, ← coeff_polyOfVec_lt c₂ i, h]

private def monicDeg (d : ℕ) : Finset R :=
  Finset.univ.image (fun c : Fin d → ZMod 3 => Polynomial.X ^ d + polyOfVec c)

private lemma mem_monicDeg {d : ℕ} {p : R} :
    p ∈ monicDeg d ↔ p.Monic ∧ p.natDegree = d := by
  constructor
  · intro hp
    rw [monicDeg, Finset.mem_image] at hp
    obtain ⟨c, _, rfl⟩ := hp
    have hdeg : (polyOfVec c).degree < (Polynomial.X ^ d : R).degree := by
      rw [Polynomial.degree_X_pow]
      exact degree_polyOfVec_lt c
    refine ⟨(Polynomial.monic_X_pow d).add_of_left hdeg, ?_⟩
    rw [Polynomial.natDegree_add_eq_left_of_degree_lt hdeg, Polynomial.natDegree_X_pow]
  · rintro ⟨hmon, hdeg⟩
    rw [monicDeg, Finset.mem_image]
    refine ⟨fun i : Fin d => p.coeff i, Finset.mem_univ _, ?_⟩
    ext k
    rw [Polynomial.coeff_add, Polynomial.coeff_X_pow]
    by_cases hk : k < d
    · have hne : k ≠ d := by omega
      simp only [hne, ↓reduceIte, zero_add]
      exact coeff_polyOfVec_lt (fun i : Fin d => p.coeff i) ⟨k, hk⟩
    · rw [coeff_polyOfVec_ge _ (by omega), add_zero]
      by_cases heq : k = d
      · subst heq
        simp only [↓reduceIte, ← hdeg]
        exact hmon.leadingCoeff.symm
      · simp only [heq, ↓reduceIte]
        symm
        exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)

private lemma card_monicDeg (d : ℕ) : (monicDeg d).card = 3 ^ d := by
  unfold monicDeg
  rw [Finset.card_image_of_injective]
  · simp [ZMod.card]
  · intro c₁ c₂ h
    exact polyOfVec_injective d (add_left_cancel h)

private def monicLe (u : ℕ) : Finset R :=
  (Finset.range (u + 1)).biUnion monicDeg

private lemma mem_monicLe {u : ℕ} {p : R} :
    p ∈ monicLe u ↔ p.Monic ∧ p.natDegree ≤ u := by
  simp only [monicLe, Finset.mem_biUnion, Finset.mem_range, mem_monicDeg]
  constructor
  · rintro ⟨d, hd, hmon, hdeg⟩
    exact ⟨hmon, by omega⟩
  · rintro ⟨hmon, hdeg⟩
    exact ⟨p.natDegree, by omega, hmon, rfl⟩

/-! ### Part 3B: Monic normalization, gcd/lcm, and polynomial square-sieve -/

private def monicOf (p : R) : R :=
  if p = 0 then 0 else p * Polynomial.C (p.leadingCoeff)⁻¹

private lemma monicOf_monic {p : R} (hp : p ≠ 0) : (monicOf p).Monic := by
  unfold monicOf
  simp only [hp, ↓reduceIte]
  rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C]
  exact mul_inv_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr hp)

private lemma monicOf_ne_zero {p : R} (hp : p ≠ 0) : monicOf p ≠ 0 :=
  (monicOf_monic hp).ne_zero

private lemma monicOf_associated (p : R) : Associated (monicOf p) p := by
  by_cases hp : p = 0
  · subst hp; simp [monicOf]
  · unfold monicOf
    simp only [hp, ↓reduceIte]
    have hlc : p.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hp
    let u : Rˣ :=
      { val := Polynomial.C p.leadingCoeff
        inv := Polynomial.C p.leadingCoeff⁻¹
        val_inv := by rw [← Polynomial.C_mul, mul_inv_cancel₀ hlc, Polynomial.C_1]
        inv_val := by rw [← Polynomial.C_mul, inv_mul_cancel₀ hlc, Polynomial.C_1] }
    refine ⟨u, ?_⟩
    change p * Polynomial.C p.leadingCoeff⁻¹ * Polynomial.C p.leadingCoeff = p
    rw [mul_assoc, ← Polynomial.C_mul, inv_mul_cancel₀ hlc, Polynomial.C_1, mul_one]

private lemma monicOf_dvd_iff {p q : R} : monicOf p ∣ q ↔ p ∣ q :=
  (monicOf_associated p).dvd_iff_dvd_left

private lemma dvd_monicOf_iff {p q : R} : q ∣ monicOf p ↔ q ∣ p :=
  (monicOf_associated p).dvd_iff_dvd_right

private lemma monicOf_natDegree (p : R) : (monicOf p).natDegree = p.natDegree := by
  by_cases hp : p = 0
  · subst hp; simp [monicOf]
  · unfold monicOf
    simp only [hp, ↓reduceIte]
    rw [Polynomial.natDegree_mul hp
      (Polynomial.C_ne_zero.mpr (inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hp))),
      Polynomial.natDegree_C, add_zero]

private lemma monic_eq_of_associated {p q : R} (hp : p.Monic) (hq : q.Monic)
    (h : Associated p q) : p = q := by
  obtain ⟨u, hu⟩ := h
  obtain ⟨c, hc, hcu⟩ := Polynomial.isUnit_iff.mp u.isUnit
  have hlc : q.leadingCoeff = p.leadingCoeff * c := by
    rw [← hu, ← hcu, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C]
  rw [hp.leadingCoeff, hq.leadingCoeff, one_mul] at hlc
  rw [← hu, ← hcu, ← hlc, Polynomial.C_1, mul_one]

private lemma poly_mul_div_cancel_left {d q : R} (hd : d ≠ 0) : (d * q) / d = q := by
  have hrem : (d * q) % d = 0 := EuclideanDomain.mod_eq_zero.mpr (dvd_mul_right d q)
  have hdiv := EuclideanDomain.div_add_mod (d * q) d
  rw [hrem, add_zero] at hdiv
  exact mul_left_cancel₀ hd hdiv

private lemma poly_mul_div_cancel_right {d q : R} (hd : d ≠ 0) : (q * d) / d = q := by
  rw [mul_comm]
  exact poly_mul_div_cancel_left hd

private lemma poly_mul_div_of_dvd {a b : R} (hb : b ≠ 0) (h : b ∣ a) : b * (a / b) = a := by
  obtain ⟨q, rfl⟩ := h
  rw [poly_mul_div_cancel_left hb]

private lemma monic_of_monic_mul_left {a b : R} (ha : a.Monic) (hab : (a * b).Monic) :
    b.Monic := by
  rw [Polynomial.Monic] at hab ⊢
  rw [Polynomial.leadingCoeff_mul, ha.leadingCoeff, one_mul] at hab
  exact hab

private lemma monic_div_of_dvd {a b : R} (ha : a.Monic) (hb : b.Monic) (h : b ∣ a) :
    (a / b).Monic := by
  have heq : b * (a / b) = a := poly_mul_div_of_dvd hb.ne_zero h
  rw [← heq] at ha
  exact monic_of_monic_mul_left hb ha

private lemma poly_exists_squarefree_mul_sq (f : R) (hf : f ≠ 0) :
    ∃ s r : R, Squarefree s ∧ r.Monic ∧ f = s * r ^ 2 := by
  suffices h : ∀ d : ℕ, ∀ f : R, f ≠ 0 → f.natDegree ≤ d →
      ∃ s r : R, Squarefree s ∧ r.Monic ∧ f = s * r ^ 2 from
    h f.natDegree f hf le_rfl
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro f hf hdeg
    by_cases hsq : Squarefree f
    · exact ⟨f, 1, hsq, Polynomial.monic_one, by ring⟩
    · rw [Squarefree] at hsq
      push Not at hsq
      obtain ⟨g, hgdvd, hgnu⟩ := hsq
      have hg0 : g ≠ 0 := by
        intro h0; subst h0; simp only [zero_mul, zero_dvd_iff] at hgdvd; exact hf hgdvd
      have hgpos : 1 ≤ g.natDegree := by
        by_contra h0
        have hd0 : g.natDegree = 0 := by omega
        have hgc : g = Polynomial.C (g.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hd0
        have hc0 : g.coeff 0 ≠ 0 := by
          intro hc; rw [hc, Polynomial.C_0] at hgc; exact hg0 hgc
        apply hgnu
        rw [hgc, Polynomial.isUnit_C]
        exact isUnit_iff_ne_zero.mpr hc0
      let g₀ := monicOf g
      have hg₀m : g₀.Monic := monicOf_monic hg0
      have hg₀deg : g₀.natDegree = g.natDegree := monicOf_natDegree g
      have hgdvd' : g₀ ^ 2 ∣ f := by
        rw [sq]
        exact (mul_dvd_mul (monicOf_associated g).dvd (monicOf_associated g).dvd).trans hgdvd
      obtain ⟨q, hq⟩ := hgdvd'
      have hq0 : q ≠ 0 := by
        intro h0; subst h0; simp at hq; exact hf hq
      have hqdeg : q.natDegree < d := by
        have h1 : f.natDegree = (g₀ ^ 2).natDegree + q.natDegree := by
          rw [hq, Polynomial.natDegree_mul (pow_ne_zero 2 hg₀m.ne_zero) hq0]
        have h2 : (g₀ ^ 2).natDegree = 2 * g₀.natDegree := by
          rw [Polynomial.natDegree_pow]
        omega
      obtain ⟨s, r, hs, hr, hsr⟩ := ih q.natDegree hqdeg q hq0 le_rfl
      exact ⟨s, g₀ * r, hs, hg₀m.mul hr, by rw [hq, hsr]; ring⟩

private lemma poly_sq_decomp_unique {f s₁ r₁ s₂ r₂ : R} (hf : f ≠ 0)
    (hs₁ : Squarefree s₁) (hs₂ : Squarefree s₂)
    (hr₁ : r₁.Monic) (hr₂ : r₂.Monic)
    (h₁ : f = s₁ * r₁ ^ 2) (h₂ : f = s₂ * r₂ ^ 2) : r₁ = r₂ := by
  have hs₁0 : s₁ ≠ 0 := by intro h; subst h; simp at h₁; exact hf h₁
  have hs₂0 : s₂ ≠ 0 := by intro h; subst h; simp at h₂; exact hf h₂
  have hnf : UniqueFactorizationMonoid.normalizedFactors (s₁ * r₁ ^ 2) =
      UniqueFactorizationMonoid.normalizedFactors (s₂ * r₂ ^ 2) := by
    rw [← h₁, ← h₂]
  rw [UniqueFactorizationMonoid.normalizedFactors_mul hs₁0 (pow_ne_zero 2 hr₁.ne_zero),
      UniqueFactorizationMonoid.normalizedFactors_mul hs₂0 (pow_ne_zero 2 hr₂.ne_zero),
      sq, sq,
      UniqueFactorizationMonoid.normalizedFactors_mul hr₁.ne_zero hr₁.ne_zero,
      UniqueFactorizationMonoid.normalizedFactors_mul hr₂.ne_zero hr₂.ne_zero] at hnf
  have hnf_r : UniqueFactorizationMonoid.normalizedFactors r₁ =
      UniqueFactorizationMonoid.normalizedFactors r₂ := by
    ext p
    have hcnt := congrArg (Multiset.count p) hnf
    simp only [Multiset.count_add] at hcnt
    have hnd₁ : (UniqueFactorizationMonoid.normalizedFactors s₁).Nodup :=
      (UniqueFactorizationMonoid.squarefree_iff_nodup_normalizedFactors hs₁0).mp hs₁
    have hnd₂ : (UniqueFactorizationMonoid.normalizedFactors s₂).Nodup :=
      (UniqueFactorizationMonoid.squarefree_iff_nodup_normalizedFactors hs₂0).mp hs₂
    have hle₁ : Multiset.count p (UniqueFactorizationMonoid.normalizedFactors s₁) ≤ 1 :=
      Multiset.nodup_iff_count_le_one.mp hnd₁ p
    have hle₂ : Multiset.count p (UniqueFactorizationMonoid.normalizedFactors s₂) ≤ 1 :=
      Multiset.nodup_iff_count_le_one.mp hnd₂ p
    omega
  have ha₁ : Associated (UniqueFactorizationMonoid.normalizedFactors r₁).prod r₁ :=
    UniqueFactorizationMonoid.prod_normalizedFactors hr₁.ne_zero
  have ha₂ : Associated (UniqueFactorizationMonoid.normalizedFactors r₂).prod r₂ :=
    UniqueFactorizationMonoid.prod_normalizedFactors hr₂.ne_zero
  rw [hnf_r] at ha₁
  exact monic_eq_of_associated hr₁ hr₂ (ha₁.symm.trans ha₂)

private def lamLe (mu : R → ℤ) (u : ℕ) (f : R) : ℤ :=
  ((monicLe u).filter (fun D => D ^ 2 ∣ f)).sum (fun D => mu (f / D ^ 2))

private lemma lamLe_spec (mu lam : R → ℤ)
    (hmu : ∀ f : R,
      (f = 0 → mu f = 0) ∧
      (f ≠ 0 →
        (Squarefree f → mu f = (-1 : ℤ) ^ (UniqueFactorizationMonoid.normalizedFactors f).card) ∧
        (¬ Squarefree f → mu f = 0)))
    (hlam : ∀ f : R,
      (f = 0 → lam f = 0) ∧
      (f ≠ 0 → lam f = (-1 : ℤ) ^ (UniqueFactorizationMonoid.normalizedFactors f).card))
    (u : ℕ) {f : R} (hf : f ≠ 0) :
    (lamLe mu u f = lam f ∨ lamLe mu u f = 0) ∧
    (lam f ≠ lamLe mu u f → ∃ D : R, D.Monic ∧ u < D.natDegree ∧ D ^ 2 ∣ f) := by
  obtain ⟨s, r, hs, hr, hsr⟩ := poly_exists_squarefree_mul_sq f hf
  have hs0 : s ≠ 0 := by intro h; subst h; simp at hsr; exact hf hsr
  have hzero_ne : ∀ D ∈ (monicLe u).filter (fun D => D ^ 2 ∣ f), D ≠ r → mu (f / D ^ 2) = 0 := by
    intro D hD hDne
    rw [Finset.mem_filter, mem_monicLe] at hD
    have hD20 : D ^ 2 ≠ 0 := pow_ne_zero 2 hD.1.1.ne_zero
    have hq0 : f / D ^ 2 ≠ 0 := by
      intro h0
      have heq := poly_mul_div_of_dvd hD20 hD.2
      rw [h0, mul_zero] at heq
      exact hf heq.symm
    have hnsq : ¬ Squarefree (f / D ^ 2) := by
      intro hsq
      have heq : f = (f / D ^ 2) * D ^ 2 := by
        rw [mul_comm]
        exact (poly_mul_div_of_dvd hD20 hD.2).symm
      exact hDne (poly_sq_decomp_unique hf hsq hs hD.1.1 hr heq hsr)
    exact ((hmu (f / D ^ 2)).2 hq0).2 hnsq
  by_cases hru : r.natDegree ≤ u
  · have hr_mem : r ∈ (monicLe u).filter (fun D => D ^ 2 ∣ f) := by
      rw [Finset.mem_filter, mem_monicLe]
      exact ⟨⟨hr, hru⟩, ⟨s, by rw [hsr, mul_comm]⟩⟩
    have heq : lamLe mu u f = lam f := by
      unfold lamLe
      rw [Finset.sum_eq_single r hzero_ne (fun h => absurd hr_mem h)]
      have hdiv : f / r ^ 2 = s := by
        rw [hsr]
        exact poly_mul_div_cancel_right (pow_ne_zero 2 hr.ne_zero)
      rw [hdiv, ((hmu s).2 hs0).1 hs, (hlam f).2 hf]
      have hnf : UniqueFactorizationMonoid.normalizedFactors f =
          UniqueFactorizationMonoid.normalizedFactors s +
            (UniqueFactorizationMonoid.normalizedFactors r +
              UniqueFactorizationMonoid.normalizedFactors r) := by
        rw [hsr, UniqueFactorizationMonoid.normalizedFactors_mul hs0 (pow_ne_zero 2 hr.ne_zero),
            sq, UniqueFactorizationMonoid.normalizedFactors_mul hr.ne_zero hr.ne_zero]
      rw [hnf, Multiset.card_add, Multiset.card_add, ← two_mul, pow_add, pow_mul]
      simp
    exact ⟨Or.inl heq, fun hne => absurd heq.symm hne⟩
  · have hval : lamLe mu u f = 0 := by
      unfold lamLe
      refine Finset.sum_eq_zero fun D hD => hzero_ne D hD ?_
      intro hDr
      subst hDr
      rw [Finset.mem_filter, mem_monicLe] at hD
      exact hru hD.1.2
    refine ⟨Or.inr hval, fun _ => ⟨r, hr, by omega, ⟨s, by rw [hsr, mul_comm]⟩⟩⟩

private lemma norm_int_le_one_of_sq_eq_one {z : ℤ} (h : z = 1 ∨ z = -1 ∨ z = 0) :
    ‖(z : ℂ)‖ ≤ 1 := by
  rcases h with rfl | rfl | rfl <;> simp

private lemma lam_vals (lam : R → ℤ)
    (hlam : ∀ f : R,
      (f = 0 → lam f = 0) ∧
      (f ≠ 0 → lam f = (-1 : ℤ) ^ (UniqueFactorizationMonoid.normalizedFactors f).card))
    (f : R) : lam f = 1 ∨ lam f = -1 ∨ lam f = 0 := by
  by_cases hf : f = 0
  · exact Or.inr (Or.inr ((hlam f).1 hf))
  · rw [(hlam f).2 hf]
    rcases neg_one_pow_eq_or ℤ (UniqueFactorizationMonoid.normalizedFactors f).card with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)

private lemma mu_vals (mu : R → ℤ)
    (hmu : ∀ f : R,
      (f = 0 → mu f = 0) ∧
      (f ≠ 0 →
        (Squarefree f → mu f = (-1 : ℤ) ^ (UniqueFactorizationMonoid.normalizedFactors f).card) ∧
        (¬ Squarefree f → mu f = 0)))
    (f : R) : mu f = 1 ∨ mu f = -1 ∨ mu f = 0 := by
  by_cases hf : f = 0
  · exact Or.inr (Or.inr ((hmu f).1 hf))
  · by_cases hsq : Squarefree f
    · rw [((hmu f).2 hf).1 hsq]
      rcases neg_one_pow_eq_or ℤ (UniqueFactorizationMonoid.normalizedFactors f).card with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (((hmu f).2 hf).2 hsq))

/-! ### Part 3C: Bezout gcd, monic lcm, and lcm-degree counting -/

private def polyGcd (a b : R) : R := monicOf (EuclideanDomain.gcd a b)

private lemma polyGcd_monic {a b : R} (h : a ≠ 0 ∨ b ≠ 0) : (polyGcd a b).Monic := by
  unfold polyGcd
  apply monicOf_monic
  intro hg
  rcases h with ha | hb
  · have := EuclideanDomain.gcd_dvd_left a b
    rw [hg, zero_dvd_iff] at this
    exact ha this
  · have := EuclideanDomain.gcd_dvd_right a b
    rw [hg, zero_dvd_iff] at this
    exact hb this

private lemma polyGcd_dvd_left (a b : R) : polyGcd a b ∣ a :=
  monicOf_dvd_iff.mpr (EuclideanDomain.gcd_dvd_left a b)

private lemma polyGcd_dvd_right (a b : R) : polyGcd a b ∣ b :=
  monicOf_dvd_iff.mpr (EuclideanDomain.gcd_dvd_right a b)

private lemma polyGcd_bezout {a b : R} (h : a ≠ 0 ∨ b ≠ 0) :
    ∃ u v : R, u * a + v * b = polyGcd a b := by
  have hg0 : EuclideanDomain.gcd a b ≠ 0 := by
    intro hg
    rcases h with ha | hb
    · have := EuclideanDomain.gcd_dvd_left a b; rw [hg, zero_dvd_iff] at this; exact ha this
    · have := EuclideanDomain.gcd_dvd_right a b; rw [hg, zero_dvd_iff] at this; exact hb this
  let c : R := Polynomial.C ((EuclideanDomain.gcd a b).leadingCoeff)⁻¹
  refine ⟨c * EuclideanDomain.gcdA a b, c * EuclideanDomain.gcdB a b, ?_⟩
  unfold polyGcd monicOf
  simp only [hg0, ↓reduceIte]
  have hbez := EuclideanDomain.gcd_eq_gcd_ab a b
  calc
    c * EuclideanDomain.gcdA a b * a + c * EuclideanDomain.gcdB a b * b
      = (a * EuclideanDomain.gcdA a b + b * EuclideanDomain.gcdB a b) * c := by ring
    _ = EuclideanDomain.gcd a b * c := by rw [← hbez]

private lemma coprime_div_polyGcd {a b : R} (h : a ≠ 0 ∨ b ≠ 0) :
    IsCoprime (a / polyGcd a b) (b / polyGcd a b) := by
  have hg0 : polyGcd a b ≠ 0 := (polyGcd_monic h).ne_zero
  obtain ⟨u, v, huv⟩ := polyGcd_bezout h
  refine ⟨u, v, ?_⟩
  apply mul_left_cancel₀ hg0
  have ha : polyGcd a b * (a / polyGcd a b) = a := poly_mul_div_of_dvd hg0 (polyGcd_dvd_left a b)
  have hb : polyGcd a b * (b / polyGcd a b) = b := poly_mul_div_of_dvd hg0 (polyGcd_dvd_right a b)
  calc
    polyGcd a b * (u * (a / polyGcd a b) + v * (b / polyGcd a b))
      = u * (polyGcd a b * (a / polyGcd a b)) + v * (polyGcd a b * (b / polyGcd a b)) := by ring
    _ = u * a + v * b := by rw [ha, hb]
    _ = polyGcd a b * 1 := by rw [huv, mul_one]

private def polyLcm (p q : R) : R :=
  polyGcd p q * (p / polyGcd p q) * (q / polyGcd p q)

private lemma polyLcm_eq_mul_div_right {p q : R} (hp : p ≠ 0) :
    polyLcm p q = p * (q / polyGcd p q) := by
  unfold polyLcm
  rw [poly_mul_div_of_dvd (polyGcd_monic (Or.inl hp)).ne_zero (polyGcd_dvd_left p q)]

private lemma polyLcm_eq_mul_div_left {p q : R} (hq : q ≠ 0) :
    polyLcm p q = q * (p / polyGcd p q) := by
  unfold polyLcm
  rw [mul_right_comm,
      poly_mul_div_of_dvd (polyGcd_monic (Or.inr hq)).ne_zero (polyGcd_dvd_right p q)]

private lemma polyLcm_monic {p q : R} (hp : p.Monic) (hq : q.Monic) : (polyLcm p q).Monic := by
  rw [polyLcm_eq_mul_div_right hp.ne_zero]
  exact hp.mul (monic_div_of_dvd hq (polyGcd_monic (Or.inl hp.ne_zero)) (polyGcd_dvd_right p q))

private lemma dvd_polyLcm_left {p q : R} (hp : p ≠ 0) : p ∣ polyLcm p q := by
  rw [polyLcm_eq_mul_div_right hp]; exact dvd_mul_right _ _

private lemma dvd_polyLcm_right {p q : R} (hq : q ≠ 0) : q ∣ polyLcm p q := by
  rw [polyLcm_eq_mul_div_left hq]; exact dvd_mul_right _ _

private lemma polyLcm_dvd {p q t : R} (hp : p ≠ 0) (_hq : q ≠ 0) (hpt : p ∣ t) (hqt : q ∣ t) :
    polyLcm p q ∣ t := by
  have hg0 : polyGcd p q ≠ 0 := (polyGcd_monic (Or.inl hp)).ne_zero
  have hcop : IsCoprime (p / polyGcd p q) (q / polyGcd p q) := coprime_div_polyGcd (Or.inl hp)
  obtain ⟨t₁, ht₁⟩ := hpt
  have hq_eq : polyGcd p q * (q / polyGcd p q) = q :=
    poly_mul_div_of_dvd hg0 (polyGcd_dvd_right p q)
  have hp_eq : polyGcd p q * (p / polyGcd p q) = p :=
    poly_mul_div_of_dvd hg0 (polyGcd_dvd_left p q)
  have hdvd1 : q / polyGcd p q ∣ (p / polyGcd p q) * t₁ := by
    obtain ⟨t₂, ht₂⟩ := hqt
    refine ⟨t₂, ?_⟩
    apply mul_left_cancel₀ hg0
    calc
      polyGcd p q * ((p / polyGcd p q) * t₁) = (polyGcd p q * (p / polyGcd p q)) * t₁ := by ring
      _ = t := by rw [hp_eq, ← ht₁]
      _ = (polyGcd p q * (q / polyGcd p q)) * t₂ := by rw [hq_eq, ht₂]
      _ = polyGcd p q * ((q / polyGcd p q) * t₂) := by ring
  have hdvd2 : q / polyGcd p q ∣ t₁ := hcop.symm.dvd_of_dvd_mul_left hdvd1
  obtain ⟨t₃, ht₃⟩ := hdvd2
  refine ⟨t₃, ?_⟩
  rw [ht₁, ht₃, polyLcm_eq_mul_div_right hp]
  ring

private lemma polyLcm_natDegree_le {p q : R} (hp : p.Monic) (hq : q.Monic) :
    (polyLcm p q).natDegree ≤ p.natDegree + q.natDegree := by
  have hq' : (q / polyGcd p q).Monic :=
    monic_div_of_dvd hq (polyGcd_monic (Or.inl hp.ne_zero)) (polyGcd_dvd_right p q)
  have hqdeg : (q / polyGcd p q).natDegree ≤ q.natDegree := by
    have hmul := poly_mul_div_of_dvd (polyGcd_monic (Or.inl hp.ne_zero)).ne_zero
      (polyGcd_dvd_right p q)
    have hdeg : q.natDegree = (polyGcd p q).natDegree + (q / polyGcd p q).natDegree := by
      conv_lhs => rw [← hmul]
      exact Polynomial.natDegree_mul (polyGcd_monic (Or.inl hp.ne_zero)).ne_zero hq'.ne_zero
    omega
  rw [polyLcm_eq_mul_div_right hp.ne_zero, Polynomial.natDegree_mul hp.ne_zero hq'.ne_zero]
  omega

private lemma card_pairs_polyLcm_deg_le (u m : ℕ) :
    (((monicLe u) ×ˢ (monicLe u)).filter
      (fun D => (polyLcm D.1 D.2).natDegree = m)).card ≤ (m + 1) ^ 2 * 3 ^ m := by
  let S := ((monicLe u) ×ˢ (monicLe u)).filter (fun D => (polyLcm D.1 D.2).natDegree = m)
  let I := ((Finset.range (m + 1)) ×ˢ (Finset.range (m + 1))).filter (fun ij => ij.1 + ij.2 ≤ m)
  let T := I.biUnion (fun ij =>
    monicDeg ij.1 ×ˢ (monicDeg ij.2 ×ˢ monicDeg (m - ij.1 - ij.2)))
  let φ : R × R → R × R × R := fun D =>
    (polyGcd D.1 D.2, D.1 / polyGcd D.1 D.2, D.2 / polyGcd D.1 D.2)
  have hmaps : ∀ D ∈ S, φ D ∈ T := by
    intro D hD
    simp only [S, Finset.mem_filter, Finset.mem_product, mem_monicLe] at hD
    obtain ⟨⟨⟨hD1m, _⟩, ⟨hD2m, _⟩⟩, hdegM⟩ := hD
    let g := polyGcd D.1 D.2
    let v := D.1 / g
    let w := D.2 / g
    have hgm : g.Monic := polyGcd_monic (Or.inl hD1m.ne_zero)
    have hvm : v.Monic := monic_div_of_dvd hD1m hgm (polyGcd_dvd_left D.1 D.2)
    have hwm : w.Monic := monic_div_of_dvd hD2m hgm (polyGcd_dvd_right D.1 D.2)
    have hsum : g.natDegree + v.natDegree + w.natDegree = m := by
      have h1 : (g * v * w).natDegree = m := hdegM
      rw [Polynomial.natDegree_mul (mul_ne_zero hgm.ne_zero hvm.ne_zero) hwm.ne_zero,
          Polynomial.natDegree_mul hgm.ne_zero hvm.ne_zero] at h1
      exact h1
    dsimp only [φ]
    simp only [T, I, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_product,
      Finset.mem_range, mem_monicDeg]
    refine ⟨(g.natDegree, v.natDegree), ⟨⟨by omega, by omega⟩, by omega⟩, ?_⟩
    exact ⟨⟨hgm, rfl⟩, ⟨hvm, rfl⟩, ⟨hwm, by change w.natDegree = m - g.natDegree - v.natDegree; omega⟩⟩
  have hinj : Set.InjOn φ S := by
    intro D₁ hD₁ D₂ hD₂ heq
    simp only [Finset.mem_coe, S, Finset.mem_filter, Finset.mem_product, mem_monicLe] at hD₁ hD₂
    have hg1 : polyGcd D₁.1 D₁.2 ≠ 0 := (polyGcd_monic (Or.inl hD₁.1.1.1.ne_zero)).ne_zero
    have hg2 : polyGcd D₂.1 D₂.2 ≠ 0 := (polyGcd_monic (Or.inl hD₂.1.1.1.ne_zero)).ne_zero
    have h1 : polyGcd D₁.1 D₁.2 = polyGcd D₂.1 D₂.2 := congrArg Prod.fst heq
    have h2 : D₁.1 / polyGcd D₁.1 D₁.2 = D₂.1 / polyGcd D₂.1 D₂.2 :=
      congrArg (fun x => x.2.1) heq
    have h3 : D₁.2 / polyGcd D₁.1 D₁.2 = D₂.2 / polyGcd D₂.1 D₂.2 :=
      congrArg (fun x => x.2.2) heq
    apply Prod.ext
    · rw [← poly_mul_div_of_dvd hg1 (polyGcd_dvd_left D₁.1 D₁.2),
          ← poly_mul_div_of_dvd hg2 (polyGcd_dvd_left D₂.1 D₂.2), h2, h1]
    · rw [← poly_mul_div_of_dvd hg1 (polyGcd_dvd_right D₁.1 D₁.2),
          ← poly_mul_div_of_dvd hg2 (polyGcd_dvd_right D₂.1 D₂.2), h3, h1]
  calc
    S.card ≤ T.card := Finset.card_le_card_of_injOn φ hmaps hinj
    _ ≤ I.sum (fun ij => (monicDeg ij.1 ×ˢ (monicDeg ij.2 ×ˢ monicDeg (m - ij.1 - ij.2))).card) :=
      Finset.card_biUnion_le
    _ = I.sum (fun _ => 3 ^ m) := by
      refine Finset.sum_congr rfl fun ij hij => ?_
      simp only [I, Finset.mem_filter] at hij
      rw [Finset.card_product, Finset.card_product, card_monicDeg, card_monicDeg, card_monicDeg,
          ← pow_add, ← pow_add]
      congr 1
      omega
    _ = I.card * 3 ^ m := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ ((Finset.range (m + 1)) ×ˢ (Finset.range (m + 1))).card * 3 ^ m :=
      Nat.mul_le_mul_right _ (Finset.card_filter_le _ _)
    _ = (m + 1) ^ 2 * 3 ^ m := by
      rw [Finset.card_product, Finset.card_range, sq]

/-! ### Part 3D: Residue class bijection in monicDeg N and tail bound -/

private lemma monic_linear_shift_iff {N : ℕ} {L R₀ Y : R}
    (hL : L.Monic) (hℓ : L.natDegree < N) (hR₀ : R₀.degree < L.degree) :
    L * Y + R₀ ∈ monicDeg N ↔ Y ∈ monicDeg (N - L.natDegree) := by
  have hR₀N : R₀.degree < (N : WithBot ℕ) := by
    refine hR₀.trans ?_
    rw [Polynomial.degree_eq_natDegree hL.ne_zero]
    exact_mod_cast hℓ
  constructor
  · intro hX
    rw [mem_monicDeg] at hX ⊢
    have hdegX : (L * Y + R₀).degree = (N : WithBot ℕ) := by
      rw [Polynomial.degree_eq_natDegree hX.1.ne_zero, hX.2]
    have hLY_eq : L * Y = (L * Y + R₀) + (-R₀) := by ring
    have hR₀_lt : (-R₀).degree < (L * Y + R₀).degree := by
      rw [Polynomial.degree_neg, hdegX]; exact hR₀N
    have hLYm : (L * Y).Monic := by
      rw [hLY_eq]
      exact hX.1.add_of_left hR₀_lt
    have hLYdeg : (L * Y).natDegree = N := by
      rw [hLY_eq, Polynomial.natDegree_add_eq_left_of_degree_lt hR₀_lt, hX.2]
    have hYm : Y.Monic := monic_of_monic_mul_left hL hLYm
    have hYdeg : L.natDegree + Y.natDegree = N := by
      rw [← Polynomial.natDegree_mul hL.ne_zero hYm.ne_zero, hLYdeg]
    exact ⟨hYm, by omega⟩
  · intro hY
    rw [mem_monicDeg] at hY ⊢
    have hLYm : (L * Y).Monic := hL.mul hY.1
    have hLYdeg : (L * Y).natDegree = N := by
      rw [Polynomial.natDegree_mul hL.ne_zero hY.1.ne_zero, hY.2]
      omega
    have hR₀_lt : R₀.degree < (L * Y).degree := by
      rw [Polynomial.degree_eq_natDegree hLYm.ne_zero, hLYdeg]
      exact hR₀N
    refine ⟨hLYm.add_of_left hR₀_lt, ?_⟩
    rw [Polynomial.natDegree_add_eq_left_of_degree_lt hR₀_lt, hLYdeg]

private lemma residue_class_eq_image {N : ℕ} {L X₀ : R}
    (hL : L.Monic) (hℓ : L.natDegree < N) (_hX₀ : X₀ ∈ monicDeg N) :
    (monicDeg N).filter (fun X => L ∣ X - X₀) =
      (monicDeg (N - L.natDegree)).image (fun Y => L * Y + X₀ %ₘ L) := by
  let R₀ := X₀ %ₘ L
  let Q₀ := X₀ /ₘ L
  have hdiv : R₀ + L * Q₀ = X₀ := Polynomial.modByMonic_add_div X₀ L
  have hR₀ : R₀.degree < L.degree := Polynomial.degree_modByMonic_lt X₀ hL
  ext X
  simp only [Finset.mem_filter, Finset.mem_image]
  constructor
  · rintro ⟨hXN, ⟨T, hT⟩⟩
    refine ⟨Q₀ + T, ?_, ?_⟩
    · rw [← monic_linear_shift_iff hL hℓ hR₀]
      have heq : L * (Q₀ + T) + R₀ = X := by
        calc
          L * (Q₀ + T) + R₀ = (R₀ + L * Q₀) + L * T := by ring
          _ = X₀ + (X - X₀) := by rw [hdiv, ← hT]
          _ = X := by ring
      rwa [heq]
    · calc
        L * (Q₀ + T) + R₀ = (R₀ + L * Q₀) + L * T := by ring
        _ = X₀ + (X - X₀) := by rw [hdiv, ← hT]
        _ = X := by ring
  · rintro ⟨Y, hY, rfl⟩
    refine ⟨(monic_linear_shift_iff hL hℓ hR₀).mpr hY, ⟨Y - Q₀, ?_⟩⟩
    change L * Y + R₀ - X₀ = L * (Y - Q₀)
    calc
      L * Y + R₀ - X₀ = L * Y + R₀ - (R₀ + L * Q₀) := by rw [hdiv]
      _ = L * (Y - Q₀) := by ring

private lemma card_residue_class_le {N : ℕ} {q X₀ : R} (hq : q.Monic) :
    ((monicDeg N).filter (fun X => q ∣ X - X₀)).card ≤
      if q.natDegree < N then 3 ^ (N - q.natDegree) else 1 := by
  by_cases hemp : ((monicDeg N).filter (fun X => q ∣ X - X₀)).Nonempty
  · obtain ⟨X₁, hX₁⟩ := hemp
    rw [Finset.mem_filter] at hX₁
    have hsub : (monicDeg N).filter (fun X => q ∣ X - X₀) ⊆
        (monicDeg N).filter (fun X => q ∣ X - X₁) := by
      intro X hX
      rw [Finset.mem_filter] at hX ⊢
      refine ⟨hX.1, ?_⟩
      have heq : X - X₁ = (X - X₀) - (X₁ - X₀) := by ring
      rw [heq]
      exact dvd_sub hX.2 hX₁.2
    split_ifs with hlt
    · calc
        ((monicDeg N).filter (fun X => q ∣ X - X₀)).card
          ≤ ((monicDeg N).filter (fun X => q ∣ X - X₁)).card := Finset.card_le_card hsub
        _ = ((monicDeg (N - q.natDegree)).image (fun Y => q * Y + X₁ %ₘ q)).card := by
            rw [residue_class_eq_image hq hlt hX₁.1]
        _ ≤ (monicDeg (N - q.natDegree)).card := Finset.card_image_le
        _ = 3 ^ (N - q.natDegree) := card_monicDeg _
    · have hsub1 : (monicDeg N).filter (fun X => q ∣ X - X₀) ⊆ {X₁} := by
        intro X hX
        have hX' := hsub hX
        rw [Finset.mem_filter] at hX'
        rw [Finset.mem_singleton]
        by_contra hne
        have hsub0 : X - X₁ ≠ 0 := sub_ne_zero.mpr hne
        have hdeg_lt : (X - X₁).degree < (N : WithBot ℕ) := by
          rw [Polynomial.degree_lt_iff_coeff_zero]
          intro k hk
          rw [Polynomial.coeff_sub]
          have hXm := mem_monicDeg.mp hX'.1
          have hX1m := mem_monicDeg.mp hX₁.1
          by_cases heq : k = N
          · subst heq
            have hcX : X.coeff k = 1 := by rw [← hXm.2]; exact hXm.1.leadingCoeff
            have hcX1 : X₁.coeff k = 1 := by rw [← hX1m.2]; exact hX1m.1.leadingCoeff
            rw [hcX, hcX1, sub_self]
          · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega),
                Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), sub_self]
        have hdeg_ge : q.degree ≤ (X - X₁).degree := Polynomial.degree_le_of_dvd hX'.2 hsub0
        have hqN : (N : WithBot ℕ) ≤ q.degree := by
          rw [Polynomial.degree_eq_natDegree hq.ne_zero]
          exact_mod_cast (not_lt.mp hlt)
        exact not_lt_of_ge (hqN.trans hdeg_ge) hdeg_lt
      exact (Finset.card_le_card hsub1).trans (by simp)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hemp, Finset.card_empty]
    split_ifs <;> positivity

private lemma dvd_linear_iff_dvd_diff {a b D2 X₀ X : R} (ha : a ≠ 0) (_hD2 : D2.Monic)
    (hX₀ : D2 ∣ a * X₀ + b) :
    D2 ∣ a * X + b ↔ (D2 / polyGcd a D2) ∣ X - X₀ := by
  let g := polyGcd a D2
  have hg : g.Monic := polyGcd_monic (Or.inl ha)
  have hga : g * (a / g) = a := poly_mul_div_of_dvd hg.ne_zero (polyGcd_dvd_left a D2)
  have hgD : g * (D2 / g) = D2 := poly_mul_div_of_dvd hg.ne_zero (polyGcd_dvd_right a D2)
  have hcop : IsCoprime (a / g) (D2 / g) := coprime_div_polyGcd (Or.inl ha)
  have hdiff : D2 ∣ a * X + b ↔ D2 ∣ a * (X - X₀) := by
    have heq : a * X + b = (a * X₀ + b) + a * (X - X₀) := by ring
    rw [heq]
    exact dvd_add_right hX₀
  rw [hdiff]
  constructor
  · intro hd
    have hd' : (D2 / g) ∣ (a / g) * (X - X₀) := by
      obtain ⟨t, ht⟩ := hd
      refine ⟨t, ?_⟩
      apply mul_left_cancel₀ hg.ne_zero
      calc
        g * ((a / g) * (X - X₀)) = (g * (a / g)) * (X - X₀) := by ring
        _ = a * (X - X₀) := by rw [hga]
        _ = D2 * t := ht
        _ = (g * (D2 / g)) * t := by rw [hgD]
        _ = g * ((D2 / g) * t) := by ring
    exact hcop.symm.dvd_of_dvd_mul_left hd'
  · intro hd
    obtain ⟨t, ht⟩ := hd
    refine ⟨(a / g) * t, ?_⟩
    calc
      a * (X - X₀) = (g * (a / g)) * ((D2 / g) * t) := by rw [hga, ht]
      _ = (g * (D2 / g)) * ((a / g) * t) := by ring
      _ = D2 * ((a / g) * t) := by rw [hgD]

private lemma card_linear_sq_dvd_le {N : ℕ} {a b D : R}
    (ha : a ≠ 0) (hD : D.Monic) (hdeg : 2 * D.natDegree ≤ N + a.natDegree) :
    ((monicDeg N).filter (fun X => D ^ 2 ∣ a * X + b)).card ≤
      3 ^ (N + a.natDegree - 2 * D.natDegree) := by
  by_cases hemp : ((monicDeg N).filter (fun X => D ^ 2 ∣ a * X + b)).Nonempty
  · obtain ⟨X₀, hX₀⟩ := hemp
    rw [Finset.mem_filter] at hX₀
    let g := polyGcd a (D ^ 2)
    let q := D ^ 2 / g
    have hD2 : (D ^ 2).Monic := hD.pow 2
    have hg : g.Monic := polyGcd_monic (Or.inl ha)
    have hq : q.Monic := monic_div_of_dvd hD2 hg (polyGcd_dvd_right a (D ^ 2))
    have hfilt : (monicDeg N).filter (fun X => D ^ 2 ∣ a * X + b) =
        (monicDeg N).filter (fun X => q ∣ X - X₀) := by
      ext X
      simp only [Finset.mem_filter]
      exact and_congr_right fun _ => dvd_linear_iff_dvd_diff ha hD2 hX₀.2
    rw [hfilt]
    have hle := card_residue_class_le (N := N) (X₀ := X₀) hq
    have hg_le : g.natDegree ≤ a.natDegree := Polynomial.natDegree_le_of_dvd (polyGcd_dvd_left a (D ^ 2)) ha
    have hq_deg : g.natDegree + q.natDegree = 2 * D.natDegree := by
      have hmul : g * q = D ^ 2 := poly_mul_div_of_dvd hg.ne_zero (polyGcd_dvd_right a (D ^ 2))
      rw [← Polynomial.natDegree_mul hg.ne_zero hq.ne_zero, hmul, Polynomial.natDegree_pow]
    refine hle.trans ?_
    split_ifs with hlt
    · exact Nat.pow_le_pow_right (by decide) (by omega)
    · exact Nat.one_le_pow _ _ (by decide)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hemp, Finset.card_empty]
    exact Nat.zero_le _

private lemma geom_three_inv_sum_le (K : ℕ) :
    (Finset.range K).sum (fun j => (3 : ℝ) ^ (-(j : ℤ))) ≤ 3 / 2 := by
  have heq : ∀ K : ℕ, (Finset.range K).sum (fun j => (3 : ℝ) ^ (-(j : ℤ))) =
      3 / 2 - (3 / 2) * (3 : ℝ) ^ (-(K : ℤ)) := by
    intro K
    induction K with
    | zero => simp
    | succ K ih =>
      rw [Finset.sum_range_succ, ih]
      have hstep : (3 : ℝ) ^ (-((K + 1 : ℕ) : ℤ)) = (3 : ℝ) ^ (-(K : ℤ)) * (3 : ℝ)⁻¹ := by
        rw [Nat.cast_add, Nat.cast_one, neg_add, zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0), zpow_neg_one]
      rw [hstep]
      ring
  rw [heq K]
  have hnn : 0 ≤ (3 / 2 : ℝ) * (3 : ℝ) ^ (-(K : ℤ)) := by positivity
  linarith

private lemma tail_count_bound {N u : ℕ} {a b : R} (ha : a ≠ 0)
    (hrow : ∀ X ∈ monicDeg N, (a * X + b).Monic ∧ (a * X + b).natDegree = N + a.natDegree) :
    (((monicDeg N).filter (fun X => ∃ D : R, D.Monic ∧ u < D.natDegree ∧ D ^ 2 ∣ a * X + b)).card : ℝ) ≤
      (3 : ℝ) ^ (N : ℝ) * (3 : ℝ) ^ ((a.natDegree : ℝ) - (u : ℝ)) := by
  let M := (N + a.natDegree) / 2
  let bad := (monicDeg N).filter (fun X => ∃ D : R, D.Monic ∧ u < D.natDegree ∧ D ^ 2 ∣ a * X + b)
  let Dset := (Finset.Icc (u + 1) M).biUnion monicDeg
  have hsub : bad ⊆ Dset.biUnion (fun D => (monicDeg N).filter (fun X => D ^ 2 ∣ a * X + b)) := by
    intro X hX
    simp only [bad, Finset.mem_filter] at hX
    obtain ⟨hXN, D, hDm, hDu, hDdvd⟩ := hX
    have hF := hrow X hXN
    have hDdeg : 2 * D.natDegree ≤ N + a.natDegree := by
      have h1 := Polynomial.natDegree_le_of_dvd hDdvd hF.1.ne_zero
      rw [Polynomial.natDegree_pow, hF.2] at h1
      exact h1
    simp only [Finset.mem_biUnion, Finset.mem_filter, Dset, Finset.mem_Icc]
    exact ⟨D, ⟨D.natDegree, ⟨by omega, by omega⟩, mem_monicDeg.mpr ⟨hDm, rfl⟩⟩, hXN, hDdvd⟩
  have hdisj : Set.PairwiseDisjoint (Finset.Icc (u + 1) M : Set ℕ) monicDeg := by
    intro k₁ _ k₂ _ hne
    change Disjoint (monicDeg k₁) (monicDeg k₂)
    rw [Finset.disjoint_left]
    intro D hD₁ hD₂
    have h1 := (mem_monicDeg.mp hD₁).2
    have h2 := (mem_monicDeg.mp hD₂).2
    exact hne (h1.symm.trans h2)
  have hcard_nat : bad.card ≤
      (Finset.Icc (u + 1) M).sum (fun k => 3 ^ k * 3 ^ (N + a.natDegree - 2 * k)) := by
    calc
      bad.card ≤ (Dset.biUnion (fun D => (monicDeg N).filter (fun X => D ^ 2 ∣ a * X + b))).card :=
        Finset.card_le_card hsub
      _ ≤ Dset.sum (fun D => ((monicDeg N).filter (fun X => D ^ 2 ∣ a * X + b)).card) :=
        Finset.card_biUnion_le
      _ = (Finset.Icc (u + 1) M).sum (fun k =>
            (monicDeg k).sum (fun D => ((monicDeg N).filter (fun X => D ^ 2 ∣ a * X + b)).card)) := by
          unfold Dset
          exact Finset.sum_biUnion hdisj
      _ ≤ (Finset.Icc (u + 1) M).sum (fun k =>
            (monicDeg k).sum (fun _ => 3 ^ (N + a.natDegree - 2 * k))) := by
          refine Finset.sum_le_sum fun k hk => Finset.sum_le_sum fun D hD => ?_
          rw [Finset.mem_Icc] at hk
          have hDm := mem_monicDeg.mp hD
          rw [← hDm.2]
          exact card_linear_sq_dvd_le ha hDm.1 (by omega)
      _ = (Finset.Icc (u + 1) M).sum (fun k => 3 ^ k * 3 ^ (N + a.natDegree - 2 * k)) := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.sum_const, card_monicDeg, smul_eq_mul]
  have hcard_real : (bad.card : ℝ) ≤
      (Finset.Icc (u + 1) M).sum (fun k =>
        (3 : ℝ) ^ (N : ℝ) * (3 : ℝ) ^ (a.natDegree : ℝ) * (3 : ℝ) ^ (-(k : ℤ))) := by
    refine (Nat.cast_le.mpr hcard_nat).trans ?_
    rw [Nat.cast_sum]
    refine Finset.sum_le_sum fun k hk => ?_
    rw [Finset.mem_Icc] at hk
    have h2k : 2 * k ≤ N + a.natDegree := by omega
    have hpow : ((3 ^ k * 3 ^ (N + a.natDegree - 2 * k) : ℕ) : ℝ) =
        (3 : ℝ) ^ (N : ℝ) * (3 : ℝ) ^ (a.natDegree : ℝ) * (3 : ℝ) ^ (-(k : ℤ)) := by
      push_cast
      rw [← pow_add]
      have hsub_eq : k + (N + a.natDegree - 2 * k) = N + a.natDegree - k := by omega
      rw [hsub_eq, Real.rpow_natCast, Real.rpow_natCast, ← pow_add, zpow_neg, zpow_natCast]
      have h3k : (3 : ℝ) ^ k ≠ 0 := by positivity
      rw [eq_mul_inv_iff_mul_eq₀ h3k, ← pow_add]
      congr 1
      omega
    exact le_of_eq hpow
  have hgeom : (Finset.Icc (u + 1) M).sum (fun k => (3 : ℝ) ^ (-(k : ℤ))) ≤
      (3 : ℝ) ^ (-(u : ℝ)) := by
    by_cases hle : u + 1 ≤ M
    · have hsum_eq : (Finset.Icc (u + 1) M).sum (fun k => (3 : ℝ) ^ (-(k : ℤ))) =
          (3 : ℝ) ^ (-((u + 1 : ℕ) : ℤ)) *
            (Finset.range (M - u)).sum (fun j => (3 : ℝ) ^ (-(j : ℤ))) := by
        rw [Finset.mul_sum]
        refine Finset.sum_bij (fun k _ => k - (u + 1)) ?_ ?_ ?_ ?_
        · intro k hk
          rw [Finset.mem_Icc] at hk
          rw [Finset.mem_range]
          omega
        · intro k₁ hk₁ k₂ hk₂ heq
          rw [Finset.mem_Icc] at hk₁ hk₂
          omega
        · intro j hj
          rw [Finset.mem_range] at hj
          refine ⟨j + (u + 1), Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro k hk
          rw [Finset.mem_Icc] at hk
          rw [← zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0)]
          congr 1
          omega
      rw [hsum_eq]
      calc
        (3 : ℝ) ^ (-((u + 1 : ℕ) : ℤ)) *
            (Finset.range (M - u)).sum (fun j => (3 : ℝ) ^ (-(j : ℤ)))
          ≤ (3 : ℝ) ^ (-((u + 1 : ℕ) : ℤ)) * (3 / 2) :=
            mul_le_mul_of_nonneg_left (geom_three_inv_sum_le (M - u)) (by positivity)
        _ = (1 / 2) * (3 : ℝ) ^ (-(u : ℤ)) := by
            rw [Nat.cast_add, Nat.cast_one, neg_add, zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0),
                zpow_neg_one]
            ring
        _ ≤ (3 : ℝ) ^ (-(u : ℤ)) := by
            have hpos : 0 ≤ (3 : ℝ) ^ (-(u : ℤ)) := by positivity
            linarith
        _ = (3 : ℝ) ^ (-(u : ℝ)) := by
            rw [← Real.rpow_intCast]; simp
    · have hemp : Finset.Icc (u + 1) M = ∅ := Finset.Icc_eq_empty hle
      rw [hemp, Finset.sum_empty]
      positivity
  calc
    (bad.card : ℝ)
      ≤ (Finset.Icc (u + 1) M).sum (fun k =>
          (3 : ℝ) ^ (N : ℝ) * (3 : ℝ) ^ (a.natDegree : ℝ) * (3 : ℝ) ^ (-(k : ℤ))) := hcard_real
    _ = (3 : ℝ) ^ (N : ℝ) * (3 : ℝ) ^ (a.natDegree : ℝ) *
        (Finset.Icc (u + 1) M).sum (fun k => (3 : ℝ) ^ (-(k : ℤ))) := by
        rw [Finset.mul_sum]
    _ ≤ (3 : ℝ) ^ (N : ℝ) * (3 : ℝ) ^ (a.natDegree : ℝ) * (3 : ℝ) ^ (-(u : ℝ)) :=
        mul_le_mul_of_nonneg_left hgeom (by positivity)
    _ = (3 : ℝ) ^ (N : ℝ) * (3 : ℝ) ^ ((a.natDegree : ℝ) - (u : ℝ)) := by
        rw [mul_assoc, ← Real.rpow_add (by norm_num : (0 : ℝ) < 3), sub_eq_add_neg]

/-! ### Part 3E: Main-range inner bound for a fixed pair (D₁, D₂) -/

private def SmallSlopeBound (ε₀ δ₀ C₀ : ℝ) : Prop :=
  ∀ (N : ℕ), 1 ≤ N →
    ∀ (MN : Finset R),
      (∀ X : R, X ∈ MN ↔ X.Monic ∧ X.natDegree = N) →
    ∀ (mu : R → ℤ),
      (∀ f : R,
        (f = 0 → mu f = 0) ∧
        (f ≠ 0 →
          (Squarefree f → mu f = (-1 : ℤ) ^ (UniqueFactorizationMonoid.normalizedFactors f).card) ∧
          (¬ Squarefree f → mu f = 0))) →
    ∀ (a b c d : R),
      a ≠ 0 → c ≠ 0 → a * d - c * b ≠ 0 →
      (a.natDegree : ℝ) ≤ ε₀ * (N : ℝ) →
      (c.natDegree : ℝ) ≤ ε₀ * (N : ℝ) →
      (∀ X ∈ MN, (a * X + b).Monic ∧ (a * X + b).natDegree = N + a.natDegree) →
      (∀ X ∈ MN, (c * X + d).Monic ∧ (c * X + d).natDegree = N + c.natDegree) →
    ∀ (ψ : R → ℂ),
      ψ 0 = 1 → (∀ u v : R, ψ (u + v) = ψ u * ψ v) →
      (∀ u : R, ‖ψ u‖ = 1) →
      ‖((3 : ℂ) ^ N)⁻¹ *
        MN.sum (fun X =>
          ψ (X - Polynomial.X ^ N) * (mu (a * X + b) : ℂ) * (mu (c * X + d) : ℂ))‖ ≤
        C₀ * (3 : ℝ) ^ (-(δ₀ * (N : ℝ)))

private lemma polyLcm_sq_dvd_mul_lcm {a c D₁ D₂ : R}
    (ha : a ≠ 0) (hc : c ≠ 0) (hD₁ : D₁.Monic) (hD₂ : D₂.Monic) :
    let g₁ := polyGcd a (D₁ ^ 2)
    let g₂ := polyGcd c (D₂ ^ 2)
    let q₁ := D₁ ^ 2 / g₁
    let q₂ := D₂ ^ 2 / g₂
    (polyLcm D₁ D₂) ^ 2 ∣ g₁ * g₂ * polyLcm q₁ q₂ := by
  intro g₁ g₂ q₁ q₂
  have hg₁ : g₁.Monic := polyGcd_monic (Or.inl ha)
  have hg₂ : g₂.Monic := polyGcd_monic (Or.inl hc)
  have hq₁ : q₁.Monic := monic_div_of_dvd (hD₁.pow 2) hg₁ (polyGcd_dvd_right a (D₁ ^ 2))
  have hq₂ : q₂.Monic := monic_div_of_dvd (hD₂.pow 2) hg₂ (polyGcd_dvd_right c (D₂ ^ 2))
  have hD₁_eq : g₁ * q₁ = D₁ ^ 2 := poly_mul_div_of_dvd hg₁.ne_zero (polyGcd_dvd_right a (D₁ ^ 2))
  have hD₂_eq : g₂ * q₂ = D₂ ^ 2 := poly_mul_div_of_dvd hg₂.ne_zero (polyGcd_dvd_right c (D₂ ^ 2))
  let L := polyLcm q₁ q₂
  have hD1_dvd : D₁ ^ 2 ∣ g₁ * g₂ * L := by
    rw [← hD₁_eq]
    have hq1L : q₁ ∣ L := dvd_polyLcm_left hq₁.ne_zero
    obtain ⟨t, ht⟩ := hq1L
    refine ⟨g₂ * t, ?_⟩
    rw [ht]; ring
  have hD2_dvd : D₂ ^ 2 ∣ g₁ * g₂ * L := by
    rw [← hD₂_eq]
    have hq2L : q₂ ∣ L := dvd_polyLcm_right hq₂.ne_zero
    obtain ⟨t, ht⟩ := hq2L
    refine ⟨g₁ * t, ?_⟩
    rw [ht]; ring
  let g := polyGcd D₁ D₂
  let v := D₁ / g
  let w := D₂ / g
  have hg : g.Monic := polyGcd_monic (Or.inl hD₁.ne_zero)
  have hgv : g * v = D₁ := poly_mul_div_of_dvd hg.ne_zero (polyGcd_dvd_left D₁ D₂)
  have hgw : g * w = D₂ := poly_mul_div_of_dvd hg.ne_zero (polyGcd_dvd_right D₁ D₂)
  have hcop : IsCoprime (v ^ 2) (w ^ 2) := (coprime_div_polyGcd (Or.inl hD₁.ne_zero)).pow
  have hg2_dvd : g ^ 2 ∣ g₁ * g₂ * L := by
    have : g ^ 2 ∣ D₁ ^ 2 := pow_dvd_pow_of_dvd (polyGcd_dvd_left D₁ D₂) 2
    exact this.trans hD1_dvd
  obtain ⟨T, hT⟩ := hg2_dvd
  have hv2_dvd : v ^ 2 ∣ T := by
    obtain ⟨s, hs⟩ := hD1_dvd
    refine ⟨s, ?_⟩
    apply mul_left_cancel₀ (pow_ne_zero 2 hg.ne_zero)
    calc
      g ^ 2 * T = g₁ * g₂ * L := hT.symm
      _ = D₁ ^ 2 * s := hs
      _ = (g * v) ^ 2 * s := by rw [hgv]
      _ = g ^ 2 * (v ^ 2 * s) := by ring
  have hw2_dvd : w ^ 2 ∣ T := by
    obtain ⟨s, hs⟩ := hD2_dvd
    refine ⟨s, ?_⟩
    apply mul_left_cancel₀ (pow_ne_zero 2 hg.ne_zero)
    calc
      g ^ 2 * T = g₁ * g₂ * L := hT.symm
      _ = D₂ ^ 2 * s := hs
      _ = (g * w) ^ 2 * s := by rw [hgw]
      _ = g ^ 2 * (w ^ 2 * s) := by ring
  have hvw_dvd : v ^ 2 * w ^ 2 ∣ T := hcop.mul_dvd hv2_dvd hw2_dvd
  obtain ⟨s, hs⟩ := hvw_dvd
  refine ⟨s, ?_⟩
  have hM : polyLcm D₁ D₂ = g * v * w := rfl
  rw [hT, hs, hM]
  ring

private lemma inner_pair_bound {ε₀ δ₀ δ₀' C₀ : ℝ}
    (hε₀ : 0 < ε₀) (hδ₀' : 0 < δ₀') (hδ₀'_le : δ₀' ≤ δ₀) (hδ₀'_lt : δ₀' ≤ 1 / 4) (hC₀ : 0 < C₀)
    (hSS : SmallSlopeBound ε₀ δ₀ C₀)
    {N u : ℕ} (hN : 1 ≤ N) (hu : 4 * u ≤ N / 2)
    {mu : R → ℤ}
    (hmu : ∀ f : R,
      (f = 0 → mu f = 0) ∧
      (f ≠ 0 →
        (Squarefree f → mu f = (-1 : ℤ) ^ (UniqueFactorizationMonoid.normalizedFactors f).card) ∧
        (¬ Squarefree f → mu f = 0)))
    {a b c d : R}
    (ha : a ≠ 0) (hc : c ≠ 0) (hdet : a * d - c * b ≠ 0)
    (hdeg_a : (a.natDegree : ℝ) + 4 * (u : ℝ) ≤ ε₀ * ((N : ℝ) / 2))
    (hdeg_c : (c.natDegree : ℝ) + 4 * (u : ℝ) ≤ ε₀ * ((N : ℝ) / 2))
    (hrow_a : ∀ X ∈ monicDeg N, (a * X + b).Monic ∧ (a * X + b).natDegree = N + a.natDegree)
    (hrow_c : ∀ X ∈ monicDeg N, (c * X + d).Monic ∧ (c * X + d).natDegree = N + c.natDegree)
    {ψ : R → ℂ} (hψ0 : ψ 0 = 1) (hψadd : ∀ x y : R, ψ (x + y) = ψ x * ψ y)
    (hψnorm : ∀ x : R, ‖ψ x‖ = 1)
    {D₁ D₂ : R} (hD₁ : D₁ ∈ monicLe u) (hD₂ : D₂ ∈ monicLe u) :
    let m := (polyLcm D₁ D₂).natDegree
    ‖((3 : ℂ) ^ N)⁻¹ *
      ((monicDeg N).filter (fun X => D₁ ^ 2 ∣ a * X + b ∧ D₂ ^ 2 ∣ c * X + d)).sum (fun X =>
        ψ (X - Polynomial.X ^ N) * (mu ((a * X + b) / D₁ ^ 2) : ℂ) *
          (mu ((c * X + d) / D₂ ^ 2) : ℂ))‖ ≤
      (3 : ℝ) ^ ((a.natDegree + c.natDegree : ℕ) : ℝ) *
        C₀ * (3 : ℝ) ^ (-(2 * (m : ℝ))) *
        (3 : ℝ) ^ (-(δ₀' * ((N : ℝ) - 2 * (m : ℝ)))) := by
  intro m
  let S := (monicDeg N).filter (fun X => D₁ ^ 2 ∣ a * X + b ∧ D₂ ^ 2 ∣ c * X + d)
  by_cases hemp : S.Nonempty
  · obtain ⟨X₀, hX₀⟩ := hemp
    rw [Finset.mem_filter] at hX₀
    rw [mem_monicLe] at hD₁ hD₂
    let g₁ := polyGcd a (D₁ ^ 2)
    let g₂ := polyGcd c (D₂ ^ 2)
    let q₁ := D₁ ^ 2 / g₁
    let q₂ := D₂ ^ 2 / g₂
    let L := polyLcm q₁ q₂
    have hD1_2 : (D₁ ^ 2).Monic := hD₁.1.pow 2
    have hD2_2 : (D₂ ^ 2).Monic := hD₂.1.pow 2
    have hg₁ : g₁.Monic := polyGcd_monic (Or.inl ha)
    have hg₂ : g₂.Monic := polyGcd_monic (Or.inl hc)
    have hq₁ : q₁.Monic := monic_div_of_dvd hD1_2 hg₁ (polyGcd_dvd_right a (D₁ ^ 2))
    have hq₂ : q₂.Monic := monic_div_of_dvd hD2_2 hg₂ (polyGcd_dvd_right c (D₂ ^ 2))
    have hL : L.Monic := polyLcm_monic hq₁ hq₂
    have hq₁_le : q₁.natDegree ≤ 2 * D₁.natDegree := by
      have hmul : g₁ * q₁ = D₁ ^ 2 := poly_mul_div_of_dvd hg₁.ne_zero (polyGcd_dvd_right a (D₁ ^ 2))
      have h1 : g₁.natDegree + q₁.natDegree = 2 * D₁.natDegree := by
        rw [← Polynomial.natDegree_mul hg₁.ne_zero hq₁.ne_zero, hmul, Polynomial.natDegree_pow]
      omega
    have hq₂_le : q₂.natDegree ≤ 2 * D₂.natDegree := by
      have hmul : g₂ * q₂ = D₂ ^ 2 := poly_mul_div_of_dvd hg₂.ne_zero (polyGcd_dvd_right c (D₂ ^ 2))
      have h1 : g₂.natDegree + q₂.natDegree = 2 * D₂.natDegree := by
        rw [← Polynomial.natDegree_mul hg₂.ne_zero hq₂.ne_zero, hmul, Polynomial.natDegree_pow]
      omega
    have hℓ_le_4u : L.natDegree ≤ 4 * u := by
      have h1 : L.natDegree ≤ q₁.natDegree + q₂.natDegree := polyLcm_natDegree_le hq₁ hq₂
      omega
    have hℓ_lt : L.natDegree < N := by omega
    let ℓ := L.natDegree
    let N' := N - ℓ
    have hN'1 : 1 ≤ N' := by omega
    have hN'half : (N : ℝ) / 2 ≤ (N' : ℝ) := by
      have h2ℓ : 2 * ℓ ≤ N := by omega
      have h2ℓr : 2 * (ℓ : ℝ) ≤ (N : ℝ) := by exact_mod_cast h2ℓ
      have hN'r : (N' : ℝ) = (N : ℝ) - (ℓ : ℝ) := by
        exact Nat.cast_sub (by omega)
      linarith
    have hS_eq : S = (monicDeg N).filter (fun X => L ∣ X - X₀) := by
      ext X
      simp only [S, Finset.mem_filter]
      refine and_congr_right fun _ => ?_
      rw [dvd_linear_iff_dvd_diff ha hD1_2 hX₀.2.1,
          dvd_linear_iff_dvd_diff hc hD2_2 hX₀.2.2]
      exact ⟨fun h => polyLcm_dvd hq₁.ne_zero hq₂.ne_zero h.1 h.2,
             fun h => ⟨(dvd_polyLcm_left hq₁.ne_zero).trans h,
                       (dvd_polyLcm_right hq₂.ne_zero).trans h⟩⟩
    let R₀ := X₀ %ₘ L
    let Q₀ := X₀ /ₘ L
    have hdivX₀ : R₀ + L * Q₀ = X₀ := Polynomial.modByMonic_add_div X₀ L
    have hS_img : S = (monicDeg N').image (fun Y => L * Y + R₀) := by
      rw [hS_eq]
      exact residue_class_eq_image hL hℓ_lt hX₀.1
    have hinj : Set.InjOn (fun Y => L * Y + R₀) (monicDeg N') := by
      intro Y₁ _ Y₂ _ heq
      exact mul_left_cancel₀ hL.ne_zero (add_right_cancel heq)
    -- Divisibility of a * L, a * R₀ + b by D₁ ^ 2 (and similarly for c, d, D₂ ^ 2)
    have hD1_aL : D₁ ^ 2 ∣ a * L := by
      have hmul : g₁ * q₁ = D₁ ^ 2 := poly_mul_div_of_dvd hg₁.ne_zero (polyGcd_dvd_right a (D₁ ^ 2))
      rw [← hmul]
      exact mul_dvd_mul (polyGcd_dvd_left a (D₁ ^ 2)) (dvd_polyLcm_left hq₁.ne_zero)
    have hD2_cL : D₂ ^ 2 ∣ c * L := by
      have hmul : g₂ * q₂ = D₂ ^ 2 := poly_mul_div_of_dvd hg₂.ne_zero (polyGcd_dvd_right c (D₂ ^ 2))
      rw [← hmul]
      exact mul_dvd_mul (polyGcd_dvd_left c (D₂ ^ 2)) (dvd_polyLcm_right hq₂.ne_zero)
    have hD1_aR : D₁ ^ 2 ∣ a * R₀ + b := by
      have heq : a * R₀ + b = (a * X₀ + b) - (a * L) * Q₀ := by
        rw [← hdivX₀]; ring
      rw [heq]
      exact dvd_sub hX₀.2.1 (dvd_mul_of_dvd_left hD1_aL Q₀)
    have hD2_cR : D₂ ^ 2 ∣ c * R₀ + d := by
      have heq : c * R₀ + d = (c * X₀ + d) - (c * L) * Q₀ := by
        rw [← hdivX₀]; ring
      rw [heq]
      exact dvd_sub hX₀.2.2 (dvd_mul_of_dvd_left hD2_cL Q₀)
    let a' := (a * L) / D₁ ^ 2
    let b' := (a * R₀ + b) / D₁ ^ 2
    let c' := (c * L) / D₂ ^ 2
    let d' := (c * R₀ + d) / D₂ ^ 2
    have ha'_mul : D₁ ^ 2 * a' = a * L := poly_mul_div_of_dvd hD1_2.ne_zero hD1_aL
    have hb'_mul : D₁ ^ 2 * b' = a * R₀ + b := poly_mul_div_of_dvd hD1_2.ne_zero hD1_aR
    have hc'_mul : D₂ ^ 2 * c' = c * L := poly_mul_div_of_dvd hD2_2.ne_zero hD2_cL
    have hd'_mul : D₂ ^ 2 * d' = c * R₀ + d := poly_mul_div_of_dvd hD2_2.ne_zero hD2_cR
    have ha'0 : a' ≠ 0 := by
      intro h0; rw [h0, mul_zero] at ha'_mul; exact mul_ne_zero ha hL.ne_zero ha'_mul.symm
    have hc'0 : c' ≠ 0 := by
      intro h0; rw [h0, mul_zero] at hc'_mul; exact mul_ne_zero hc hL.ne_zero hc'_mul.symm
    have hdet' : a' * d' - c' * b' ≠ 0 := by
      intro h0
      have h1 : D₁ ^ 2 * D₂ ^ 2 * (a' * d' - c' * b') = L * (a * d - c * b) := by
        calc
          D₁ ^ 2 * D₂ ^ 2 * (a' * d' - c' * b')
            = (D₁ ^ 2 * a') * (D₂ ^ 2 * d') - (D₂ ^ 2 * c') * (D₁ ^ 2 * b') := by ring
          _ = (a * L) * (c * R₀ + d) - (c * L) * (a * R₀ + b) := by
              rw [ha'_mul, hd'_mul, hc'_mul, hb'_mul]
          _ = L * (a * d - c * b) := by ring
      rw [h0, mul_zero] at h1
      exact mul_ne_zero hL.ne_zero hdet h1.symm
    have ha'_deg_eq : 2 * D₁.natDegree + a'.natDegree = a.natDegree + ℓ := by
      have h1 := congrArg Polynomial.natDegree ha'_mul
      rw [Polynomial.natDegree_mul hD1_2.ne_zero ha'0, Polynomial.natDegree_pow,
          Polynomial.natDegree_mul ha hL.ne_zero] at h1
      exact h1
    have hc'_deg_eq : 2 * D₂.natDegree + c'.natDegree = c.natDegree + ℓ := by
      have h1 := congrArg Polynomial.natDegree hc'_mul
      rw [Polynomial.natDegree_mul hD2_2.ne_zero hc'0, Polynomial.natDegree_pow,
          Polynomial.natDegree_mul hc hL.ne_zero] at h1
      exact h1
    have ha'_small : (a'.natDegree : ℝ) ≤ ε₀ * (N' : ℝ) := by
      have h1 : a'.natDegree ≤ a.natDegree + 4 * u := by omega
      have h1r : (a'.natDegree : ℝ) ≤ (a.natDegree : ℝ) + 4 * (u : ℝ) := by exact_mod_cast h1
      exact h1r.trans (hdeg_a.trans (mul_le_mul_of_nonneg_left hN'half hε₀.le))
    have hc'_small : (c'.natDegree : ℝ) ≤ ε₀ * (N' : ℝ) := by
      have h1 : c'.natDegree ≤ c.natDegree + 4 * u := by omega
      have h1r : (c'.natDegree : ℝ) ≤ (c.natDegree : ℝ) + 4 * (u : ℝ) := by exact_mod_cast h1
      exact h1r.trans (hdeg_c.trans (mul_le_mul_of_nonneg_left hN'half hε₀.le))
    have hlin_a : ∀ Y : R, a * (L * Y + R₀) + b = D₁ ^ 2 * (a' * Y + b') := by
      intro Y
      calc
        a * (L * Y + R₀) + b = (a * L) * Y + (a * R₀ + b) := by ring
        _ = (D₁ ^ 2 * a') * Y + (D₁ ^ 2 * b') := by rw [ha'_mul, hb'_mul]
        _ = D₁ ^ 2 * (a' * Y + b') := by ring
    have hlin_c : ∀ Y : R, c * (L * Y + R₀) + d = D₂ ^ 2 * (c' * Y + d') := by
      intro Y
      calc
        c * (L * Y + R₀) + d = (c * L) * Y + (c * R₀ + d) := by ring
        _ = (D₂ ^ 2 * c') * Y + (D₂ ^ 2 * d') := by rw [hc'_mul, hd'_mul]
        _ = D₂ ^ 2 * (c' * Y + d') := by ring
    have hrow_a' : ∀ Y ∈ monicDeg N', (a' * Y + b').Monic ∧ (a' * Y + b').natDegree = N' + a'.natDegree := by
      intro Y hY
      have hX : L * Y + R₀ ∈ monicDeg N :=
        (monic_linear_shift_iff hL hℓ_lt (Polynomial.degree_modByMonic_lt X₀ hL)).mpr hY
      have hFX := hrow_a (L * Y + R₀) hX
      rw [hlin_a Y] at hFX
      have hm' : (a' * Y + b').Monic := monic_of_monic_mul_left hD1_2 hFX.1
      have hdeg' : 2 * D₁.natDegree + (a' * Y + b').natDegree = N + a.natDegree := by
        rw [← Polynomial.natDegree_pow D₁ 2, ← Polynomial.natDegree_mul hD1_2.ne_zero hm'.ne_zero]
        exact hFX.2
      exact ⟨hm', by omega⟩
    have hrow_c' : ∀ Y ∈ monicDeg N', (c' * Y + d').Monic ∧ (c' * Y + d').natDegree = N' + c'.natDegree := by
      intro Y hY
      have hX : L * Y + R₀ ∈ monicDeg N :=
        (monic_linear_shift_iff hL hℓ_lt (Polynomial.degree_modByMonic_lt X₀ hL)).mpr hY
      have hFX := hrow_c (L * Y + R₀) hX
      rw [hlin_c Y] at hFX
      have hm' : (c' * Y + d').Monic := monic_of_monic_mul_left hD2_2 hFX.1
      have hdeg' : 2 * D₂.natDegree + (c' * Y + d').natDegree = N + c.natDegree := by
        rw [← Polynomial.natDegree_pow D₂ 2, ← Polynomial.natDegree_mul hD2_2.ne_zero hm'.ne_zero]
        exact hFX.2
      exact ⟨hm', by omega⟩
    let ψ' : R → ℂ := fun x => ψ (L * x)
    have hψ'0 : ψ' 0 = 1 := by simp [ψ', hψ0]
    have hψ'add : ∀ x y : R, ψ' (x + y) = ψ' x * ψ' y := by
      intro x y; simp only [ψ', mul_add, hψadd]
    have hψ'norm : ∀ x : R, ‖ψ' x‖ = 1 := fun x => hψnorm (L * x)
    have hSS_app := hSS N' hN'1 (monicDeg N') (fun _ => mem_monicDeg) mu hmu
      a' b' c' d' ha'0 hc'0 hdet' ha'_small hc'_small hrow_a' hrow_c'
      ψ' hψ'0 hψ'add hψ'norm
    let Cphase : R := L * Polynomial.X ^ N' + R₀ - Polynomial.X ^ N
    have hsum_eq :
        ((3 : ℂ) ^ N)⁻¹ *
          S.sum (fun X =>
            ψ (X - Polynomial.X ^ N) * (mu ((a * X + b) / D₁ ^ 2) : ℂ) *
              (mu ((c * X + d) / D₂ ^ 2) : ℂ)) =
        ((3 : ℂ) ^ ℓ)⁻¹ * ψ Cphase *
          (((3 : ℂ) ^ N')⁻¹ *
            (monicDeg N').sum (fun Y =>
              ψ' (Y - Polynomial.X ^ N') * (mu (a' * Y + b') : ℂ) * (mu (c' * Y + d') : ℂ))) := by
      rw [hS_img, Finset.sum_image hinj]
      have hpowN : ((3 : ℂ) ^ N)⁻¹ = ((3 : ℂ) ^ ℓ)⁻¹ * ((3 : ℂ) ^ N')⁻¹ := by
        have hN_eq : N = ℓ + N' := by omega
        rw [hN_eq, pow_add, mul_inv]
      rw [hpowN]
      have hpull :
          (monicDeg N').sum (fun Y =>
            ψ (L * Y + R₀ - Polynomial.X ^ N) *
              (mu ((a * (L * Y + R₀) + b) / D₁ ^ 2) : ℂ) *
              (mu ((c * (L * Y + R₀) + d) / D₂ ^ 2) : ℂ)) =
          ψ Cphase *
            (monicDeg N').sum (fun Y =>
              ψ' (Y - Polynomial.X ^ N') * (mu (a' * Y + b') : ℂ) * (mu (c' * Y + d') : ℂ)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun Y _ => ?_
        have harg : L * Y + R₀ - Polynomial.X ^ N = Cphase + L * (Y - Polynomial.X ^ N') := by
          unfold Cphase; ring
        rw [harg, hψadd, hlin_a Y, hlin_c Y,
            poly_mul_div_cancel_left hD1_2.ne_zero, poly_mul_div_cancel_left hD2_2.ne_zero]
        dsimp only [ψ']
        ring
      rw [hpull]
      ring
    rw [hsum_eq, norm_mul, norm_mul, hψnorm Cphase, mul_one, norm_inv, norm_pow]
    have hnorm3 : ‖(3 : ℂ)‖ = (3 : ℝ) := by norm_num
    rw [hnorm3]
    have hSS_le :
        ‖((3 : ℂ) ^ N')⁻¹ *
          (monicDeg N').sum (fun Y =>
            ψ' (Y - Polynomial.X ^ N') * (mu (a' * Y + b') : ℂ) * (mu (c' * Y + d') : ℂ))‖ ≤
        C₀ * (3 : ℝ) ^ (-(δ₀' * (N' : ℝ))) := by
      refine hSS_app.trans (mul_le_mul_of_nonneg_left ?_ hC₀.le)
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
        (neg_le_neg (mul_le_mul_of_nonneg_right hδ₀'_le (Nat.cast_nonneg N')))
    have hprod_le :
        ((3 : ℝ) ^ ℓ)⁻¹ *
          ‖((3 : ℂ) ^ N')⁻¹ *
            (monicDeg N').sum (fun Y =>
              ψ' (Y - Polynomial.X ^ N') * (mu (a' * Y + b') : ℂ) * (mu (c' * Y + d') : ℂ))‖ ≤
        C₀ * (3 : ℝ) ^ (-(ℓ : ℝ) - δ₀' * ((N : ℝ) - (ℓ : ℝ))) := by
      refine (mul_le_mul_of_nonneg_left hSS_le (by positivity)).trans (le_of_eq ?_)
      have hN'r : (N' : ℝ) = (N : ℝ) - (ℓ : ℝ) := Nat.cast_sub (by omega)
      rw [hN'r, ← mul_assoc, mul_comm ((3 : ℝ) ^ ℓ)⁻¹ C₀, mul_assoc]
      congr 1
      rw [← Real.rpow_natCast, ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 3),
          ← Real.rpow_add (by norm_num : (0 : ℝ) < 3)]
      congr 1
    refine hprod_le.trans ?_
    -- Compare exponent using 2 * m ≤ deg a + deg c + ℓ
    have h2m_le : 2 * m ≤ a.natDegree + c.natDegree + ℓ := by
      have hdvd := polyLcm_sq_dvd_mul_lcm ha hc hD₁.1 hD₂.1
      have hne : g₁ * g₂ * L ≠ 0 :=
        mul_ne_zero (mul_ne_zero hg₁.ne_zero hg₂.ne_zero) hL.ne_zero
      have hdeg_le := Polynomial.natDegree_le_of_dvd hdvd hne
      rw [Polynomial.natDegree_pow,
          Polynomial.natDegree_mul (mul_ne_zero hg₁.ne_zero hg₂.ne_zero) hL.ne_zero,
          Polynomial.natDegree_mul hg₁.ne_zero hg₂.ne_zero] at hdeg_le
      have hg₁_le : g₁.natDegree ≤ a.natDegree :=
        Polynomial.natDegree_le_of_dvd (polyGcd_dvd_left a (D₁ ^ 2)) ha
      have hg₂_le : g₂.natDegree ≤ c.natDegree :=
        Polynomial.natDegree_le_of_dvd (polyGcd_dvd_left c (D₂ ^ 2)) hc
      omega
    have h2m_real : 2 * (m : ℝ) ≤ (a.natDegree + c.natDegree : ℕ) + (ℓ : ℝ) := by
      exact_mod_cast h2m_le
    have hexp :
        -(ℓ : ℝ) - δ₀' * ((N : ℝ) - (ℓ : ℝ)) ≤
          ((a.natDegree + c.natDegree : ℕ) : ℝ) - 2 * (m : ℝ) - δ₀' * ((N : ℝ) - 2 * (m : ℝ)) := by
      have h1 : 0 ≤ 1 - δ₀' := by linarith
      have h2 : 0 ≤ ((a.natDegree + c.natDegree : ℕ) : ℝ) := Nat.cast_nonneg _
      nlinarith
    have hpow_le :
        (3 : ℝ) ^ (-(ℓ : ℝ) - δ₀' * ((N : ℝ) - (ℓ : ℝ))) ≤
          (3 : ℝ) ^ (((a.natDegree + c.natDegree : ℕ) : ℝ) - 2 * (m : ℝ) -
            δ₀' * ((N : ℝ) - 2 * (m : ℝ))) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
    refine (mul_le_mul_of_nonneg_left hpow_le hC₀.le).trans (le_of_eq ?_)
    have hrhs :
        (3 : ℝ) ^ (((a.natDegree + c.natDegree : ℕ) : ℝ) - 2 * (m : ℝ) -
          δ₀' * ((N : ℝ) - 2 * (m : ℝ))) =
        (3 : ℝ) ^ ((a.natDegree + c.natDegree : ℕ) : ℝ) *
          (3 : ℝ) ^ (-(2 * (m : ℝ))) *
          (3 : ℝ) ^ (-(δ₀' * ((N : ℝ) - 2 * (m : ℝ)))) := by
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 3),
          ← Real.rpow_add (by norm_num : (0 : ℝ) < 3)]
      congr 1
    rw [hrhs]
    ring
  · have hSemp : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hemp
    change ‖((3 : ℂ) ^ N)⁻¹ * S.sum _‖ ≤ _
    rw [hSemp, Finset.sum_empty, mul_zero, norm_zero]
    positivity

/-! ### Part 3F: Assembly of Conjunct 3 from SmallSlopeBound -/

private lemma main_range_sum_bound {ε₀ δ₀ δ₀' C₀ : ℝ}
    (hε₀ : 0 < ε₀) (hδ₀' : 0 < δ₀') (hδ₀'_le : δ₀' ≤ δ₀) (hδ₀'_lt : δ₀' ≤ 1 / 4) (hC₀ : 0 < C₀)
    (hSS : SmallSlopeBound ε₀ δ₀ C₀)
    {N u : ℕ} (hN : 1 ≤ N) (hu : 4 * u ≤ N / 2)
    {mu : R → ℤ}
    (hmu : ∀ f : R,
      (f = 0 → mu f = 0) ∧
      (f ≠ 0 →
        (Squarefree f → mu f = (-1 : ℤ) ^ (UniqueFactorizationMonoid.normalizedFactors f).card) ∧
        (¬ Squarefree f → mu f = 0)))
    {a b c d : R}
    (ha : a ≠ 0) (hc : c ≠ 0) (hdet : a * d - c * b ≠ 0)
    (hdeg_a : (a.natDegree : ℝ) + 4 * (u : ℝ) ≤ ε₀ * ((N : ℝ) / 2))
    (hdeg_c : (c.natDegree : ℝ) + 4 * (u : ℝ) ≤ ε₀ * ((N : ℝ) / 2))
    (hrow_a : ∀ X ∈ monicDeg N, (a * X + b).Monic ∧ (a * X + b).natDegree = N + a.natDegree)
    (hrow_c : ∀ X ∈ monicDeg N, (c * X + d).Monic ∧ (c * X + d).natDegree = N + c.natDegree)
    {ψ : R → ℂ} (hψ0 : ψ 0 = 1) (hψadd : ∀ x y : R, ψ (x + y) = ψ x * ψ y)
    (hψnorm : ∀ x : R, ‖ψ x‖ = 1) :
    ((monicLe u) ×ˢ (monicLe u)).sum (fun D =>
      ‖((3 : ℂ) ^ N)⁻¹ *
        ((monicDeg N).filter (fun X => D.1 ^ 2 ∣ a * X + b ∧ D.2 ^ 2 ∣ c * X + d)).sum (fun X =>
          ψ (X - Polynomial.X ^ N) * (mu ((a * X + b) / D.1 ^ 2) : ℂ) *
            (mu ((c * X + d) / D.2 ^ 2) : ℂ))‖) ≤
      (9 / 2) * C₀ * (3 : ℝ) ^ ((a.natDegree + c.natDegree : ℕ) : ℝ) *
        (3 : ℝ) ^ (-((δ₀' / 2) * (N : ℝ))) := by
  let P := (monicLe u) ×ˢ (monicLe u)
  let f : R × R → ℝ := fun D =>
    (3 : ℝ) ^ ((a.natDegree + c.natDegree : ℕ) : ℝ) *
      C₀ * (3 : ℝ) ^ (-(2 * ((polyLcm D.1 D.2).natDegree : ℝ))) *
      (3 : ℝ) ^ (-(δ₀' * ((N : ℝ) - 2 * ((polyLcm D.1 D.2).natDegree : ℝ))))
  have hle1 : P.sum (fun D =>
      ‖((3 : ℂ) ^ N)⁻¹ *
        ((monicDeg N).filter (fun X => D.1 ^ 2 ∣ a * X + b ∧ D.2 ^ 2 ∣ c * X + d)).sum (fun X =>
          ψ (X - Polynomial.X ^ N) * (mu ((a * X + b) / D.1 ^ 2) : ℂ) *
            (mu ((c * X + d) / D.2 ^ 2) : ℂ))‖) ≤ P.sum f := by
    refine Finset.sum_le_sum fun D hD => ?_
    rw [Finset.mem_product] at hD
    exact inner_pair_bound hε₀ hδ₀' hδ₀'_le hδ₀'_lt hC₀ hSS hN hu hmu
      ha hc hdet hdeg_a hdeg_c hrow_a hrow_c hψ0 hψadd hψnorm hD.1 hD.2
  have hmaps : ∀ D ∈ P, (polyLcm D.1 D.2).natDegree ∈ Finset.range (2 * u + 1) := by
    intro D hD
    rw [Finset.mem_product, mem_monicLe, mem_monicLe] at hD
    rw [Finset.mem_range]
    have h1 := polyLcm_natDegree_le hD.1.1 hD.2.1
    omega
  have hgroup : P.sum f =
      (Finset.range (2 * u + 1)).sum (fun m =>
        (P.filter (fun D => (polyLcm D.1 D.2).natDegree = m)).sum f) :=
    (Finset.sum_fiberwise_of_maps_to hmaps f).symm
  have hfiber : ∀ m ∈ Finset.range (2 * u + 1),
      (P.filter (fun D => (polyLcm D.1 D.2).natDegree = m)).sum f ≤
        (3 : ℝ) ^ ((a.natDegree + c.natDegree : ℕ) : ℝ) *
          (C₀ * ((m + 1 : ℝ) ^ 2) * (3 : ℝ) ^ (-(m : ℤ)) *
            (3 : ℝ) ^ (-(δ₀' * ((N : ℝ) - 2 * (m : ℝ))))) := by
    intro m _
    have hconst : (P.filter (fun D => (polyLcm D.1 D.2).natDegree = m)).sum f =
        ((P.filter (fun D => (polyLcm D.1 D.2).natDegree = m)).card : ℝ) *
          ((3 : ℝ) ^ ((a.natDegree + c.natDegree : ℕ) : ℝ) *
            C₀ * (3 : ℝ) ^ (-(2 * (m : ℝ))) *
            (3 : ℝ) ^ (-(δ₀' * ((N : ℝ) - 2 * (m : ℝ))))) := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_congr rfl fun D hD => ?_
      rw [Finset.mem_filter] at hD
      dsimp only [f]
      rw [hD.2]
    rw [hconst]
    have hcard : ((P.filter (fun D => (polyLcm D.1 D.2).natDegree = m)).card : ℝ) ≤
        ((m + 1 : ℝ) ^ 2) * (3 : ℝ) ^ (m : ℝ) := by
      have hnat := card_pairs_polyLcm_deg_le u m
      have hreal : ((P.filter (fun D => (polyLcm D.1 D.2).natDegree = m)).card : ℝ) ≤
          (((m + 1) ^ 2 * 3 ^ m : ℕ) : ℝ) := by exact_mod_cast hnat
      refine hreal.trans (le_of_eq ?_)
      push_cast
      rw [Real.rpow_natCast]
    have hnn : 0 ≤ (3 : ℝ) ^ ((a.natDegree + c.natDegree : ℕ) : ℝ) *
        C₀ * (3 : ℝ) ^ (-(2 * (m : ℝ))) *
        (3 : ℝ) ^ (-(δ₀' * ((N : ℝ) - 2 * (m : ℝ)))) := by positivity
    refine (mul_le_mul_of_nonneg_right hcard hnn).trans (le_of_eq ?_)
    have h3m : (3 : ℝ) ^ (m : ℝ) * (3 : ℝ) ^ (-(2 * (m : ℝ))) = (3 : ℝ) ^ (-(m : ℤ)) := by
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 3), ← Real.rpow_intCast]
      congr 1
      push_cast
      ring
    calc
      ((m + 1 : ℝ) ^ 2) * (3 : ℝ) ^ (m : ℝ) *
          ((3 : ℝ) ^ ((a.natDegree + c.natDegree : ℕ) : ℝ) *
            C₀ * (3 : ℝ) ^ (-(2 * (m : ℝ))) *
            (3 : ℝ) ^ (-(δ₀' * ((N : ℝ) - 2 * (m : ℝ)))))
        = (3 : ℝ) ^ ((a.natDegree + c.natDegree : ℕ) : ℝ) *
            (C₀ * ((m + 1 : ℝ) ^ 2) * ((3 : ℝ) ^ (m : ℝ) * (3 : ℝ) ^ (-(2 * (m : ℝ)))) *
              (3 : ℝ) ^ (-(δ₀' * ((N : ℝ) - 2 * (m : ℝ))))) := by ring
      _ = (3 : ℝ) ^ ((a.natDegree + c.natDegree : ℕ) : ℝ) *
            (C₀ * ((m + 1 : ℝ) ^ 2) * (3 : ℝ) ^ (-(m : ℤ)) *
              (3 : ℝ) ^ (-(δ₀' * ((N : ℝ) - 2 * (m : ℝ))))) := by rw [h3m]
  calc
    P.sum (fun D =>
      ‖((3 : ℂ) ^ N)⁻¹ *
        ((monicDeg N).filter (fun X => D.1 ^ 2 ∣ a * X + b ∧ D.2 ^ 2 ∣ c * X + d)).sum (fun X =>
          ψ (X - Polynomial.X ^ N) * (mu ((a * X + b) / D.1 ^ 2) : ℂ) *
            (mu ((c * X + d) / D.2 ^ 2) : ℂ))‖)
      ≤ P.sum f := hle1
    _ = (Finset.range (2 * u + 1)).sum (fun m =>
          (P.filter (fun D => (polyLcm D.1 D.2).natDegree = m)).sum f) := hgroup
    _ ≤ (Finset.range (2 * u + 1)).sum (fun m =>
          (3 : ℝ) ^ ((a.natDegree + c.natDegree : ℕ) : ℝ) *
            (C₀ * ((m + 1 : ℝ) ^ 2) * (3 : ℝ) ^ (-(m : ℤ)) *
              (3 : ℝ) ^ (-(δ₀' * ((N : ℝ) - 2 * (m : ℝ)))))) := Finset.sum_le_sum hfiber
    _ = (3 : ℝ) ^ ((a.natDegree + c.natDegree : ℕ) : ℝ) *
          (Finset.range (2 * u + 1)).sum (fun m =>
            C₀ * ((m + 1 : ℝ) ^ 2) * (3 : ℝ) ^ (-(m : ℤ)) *
              (3 : ℝ) ^ (-(δ₀' * ((N : ℝ) - 2 * (m : ℝ))))) := by rw [← Finset.mul_sum]
    _ ≤ (3 : ℝ) ^ ((a.natDegree + c.natDegree : ℕ) : ℝ) *
          ((9 / 2) * C₀ * (3 : ℝ) ^ (-((δ₀' / 2) * (N : ℝ)))) :=
          mul_le_mul_of_nonneg_left (conjunct2b N u C₀ δ₀' hC₀.le hδ₀' hu) (by positivity)
    _ = (9 / 2) * C₀ * (3 : ℝ) ^ ((a.natDegree + c.natDegree : ℕ) : ℝ) *
          (3 : ℝ) ^ (-((δ₀' / 2) * (N : ℝ))) := by ring

private lemma lamLe_mul_lamLe_eq (mu : R → ℤ) (u : ℕ) (w : ℂ) (F₁ F₂ : R) :
    w * (lamLe mu u F₁ : ℂ) * (lamLe mu u F₂ : ℂ) =
      ((monicLe u) ×ˢ (monicLe u)).sum (fun D =>
        if D.1 ^ 2 ∣ F₁ ∧ D.2 ^ 2 ∣ F₂ then
          w * (mu (F₁ / D.1 ^ 2) : ℂ) * (mu (F₂ / D.2 ^ 2) : ℂ)
        else 0) := by
  calc
    w * (lamLe mu u F₁ : ℂ) * (lamLe mu u F₂ : ℂ)
      = ((monicLe u).filter (fun D₁ => D₁ ^ 2 ∣ F₁)).sum (fun D₁ => w * (mu (F₁ / D₁ ^ 2) : ℂ)) *
          ((monicLe u).filter (fun D₂ => D₂ ^ 2 ∣ F₂)).sum (fun D₂ => (mu (F₂ / D₂ ^ 2) : ℂ)) := by
        unfold lamLe; push_cast; congr 1; exact Finset.mul_sum _ _ _
    _ = ((monicLe u).filter (fun D₁ => D₁ ^ 2 ∣ F₁)).sum (fun D₁ =>
          ((monicLe u).filter (fun D₂ => D₂ ^ 2 ∣ F₂)).sum (fun D₂ =>
            w * (mu (F₁ / D₁ ^ 2) : ℂ) * (mu (F₂ / D₂ ^ 2) : ℂ))) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun D₁ _ => Finset.mul_sum _ _ _
    _ = ((monicLe u) ×ˢ (monicLe u)).sum (fun D =>
          if D.1 ^ 2 ∣ F₁ ∧ D.2 ^ 2 ∣ F₂ then
            w * (mu (F₁ / D.1 ^ 2) : ℂ) * (mu (F₂ / D.2 ^ 2) : ℂ)
          else 0) := by
        rw [Finset.sum_product, Finset.sum_filter]
        refine Finset.sum_congr rfl fun D₁ _ => ?_
        by_cases h1 : D₁ ^ 2 ∣ F₁
        · simp only [h1, true_and, ↓reduceIte, Finset.sum_filter]
        · simp only [h1, false_and, ↓reduceIte, Finset.sum_const_zero]

private lemma mu_mul_lamLe_eq (mu : R → ℤ) (u : ℕ) (w : ℂ) (F₁ F₂ : R) :
    w * (mu F₁ : ℂ) * (lamLe mu u F₂ : ℂ) =
      (monicLe u).sum (fun D₂ =>
        if (1 : R) ^ 2 ∣ F₁ ∧ D₂ ^ 2 ∣ F₂ then
          w * (mu (F₁ / (1 : R) ^ 2) : ℂ) * (mu (F₂ / D₂ ^ 2) : ℂ)
        else 0) := by
  have hdiv1 : F₁ / (1 : R) = F₁ := by
    simpa only [one_mul] using poly_mul_div_cancel_left (d := (1 : R)) (q := F₁) one_ne_zero
  unfold lamLe
  push_cast
  rw [Finset.mul_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun D₂ _ => ?_
  simp only [one_pow, one_dvd, true_and, hdiv1]

private lemma tail_norm_bound {N u : ℕ} {a b : R} {f g : R → ℤ} {ψ : R → ℂ} {δ₁ : ℝ}
    (hψnorm : ∀ x : R, ‖ψ x‖ = 1)
    (hf : ∀ X ∈ monicDeg N, ‖(f X : ℂ)‖ ≤
      if ∃ D : R, D.Monic ∧ u < D.natDegree ∧ D ^ 2 ∣ a * X + b then 1 else 0)
    (hg : ∀ X ∈ monicDeg N, ‖(g X : ℂ)‖ ≤ 1)
    (htail : ((3 : ℝ) ^ N)⁻¹ *
      (((monicDeg N).filter (fun X => ∃ D : R, D.Monic ∧ u < D.natDegree ∧ D ^ 2 ∣ a * X + b)).card : ℝ) ≤
      3 * (3 : ℝ) ^ (-(δ₁ * (N : ℝ)))) :
    ‖((3 : ℂ) ^ N)⁻¹ *
      (monicDeg N).sum (fun X => ψ (X - Polynomial.X ^ N) * (f X : ℂ) * (g X : ℂ))‖ ≤
      3 * (3 : ℝ) ^ (-(δ₁ * (N : ℝ))) := by
  have hnorm_inv3N : ‖((3 : ℂ) ^ N)⁻¹‖ = ((3 : ℝ) ^ N)⁻¹ := by
    rw [norm_inv, norm_pow]; norm_num
  rw [norm_mul, hnorm_inv3N]
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)).trans ?_
  have hsum_le :
      (monicDeg N).sum (fun X => ‖ψ (X - Polynomial.X ^ N) * (f X : ℂ) * (g X : ℂ)‖) ≤
      (((monicDeg N).filter (fun X => ∃ D : R, D.Monic ∧ u < D.natDegree ∧ D ^ 2 ∣ a * X + b)).card : ℝ) := by
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_le_sum fun X hX => ?_
    rw [norm_mul, norm_mul, hψnorm, one_mul]
    calc
      ‖(f X : ℂ)‖ * ‖(g X : ℂ)‖ ≤ ‖(f X : ℂ)‖ * 1 :=
        mul_le_mul_of_nonneg_left (hg X hX) (norm_nonneg _)
      _ = ‖(f X : ℂ)‖ := mul_one _
      _ ≤ if ∃ D : R, D.Monic ∧ u < D.natDegree ∧ D ^ 2 ∣ a * X + b then 1 else 0 := hf X hX
      _ = ((if ∃ D : R, D.Monic ∧ u < D.natDegree ∧ D ^ 2 ∣ a * X + b then 1 else 0 : ℕ) : ℝ) := by
          split_ifs <;> simp
  exact (mul_le_mul_of_nonneg_left hsum_le (by positivity)).trans htail

private lemma lamGt_norm_bound {N u : ℕ} {mu lam : R → ℤ} {a b : R}
    (hmu : ∀ f : R,
      (f = 0 → mu f = 0) ∧
      (f ≠ 0 →
        (Squarefree f → mu f = (-1 : ℤ) ^ (UniqueFactorizationMonoid.normalizedFactors f).card) ∧
        (¬ Squarefree f → mu f = 0)))
    (hlam : ∀ f : R,
      (f = 0 → lam f = 0) ∧
      (f ≠ 0 → lam f = (-1 : ℤ) ^ (UniqueFactorizationMonoid.normalizedFactors f).card))
    (hrow : ∀ X ∈ monicDeg N, (a * X + b).Monic ∧ (a * X + b).natDegree = N + a.natDegree) :
    ∀ X ∈ monicDeg N, ‖((lam (a * X + b) - lamLe mu u (a * X + b) : ℤ) : ℂ)‖ ≤
      if ∃ D : R, D.Monic ∧ u < D.natDegree ∧ D ^ 2 ∣ a * X + b then 1 else 0 := by
  intro X hX
  have hF0 : a * X + b ≠ 0 := (hrow X hX).1.ne_zero
  have hspec := lamLe_spec mu lam hmu hlam u hF0
  by_cases heq : lam (a * X + b) = lamLe mu u (a * X + b)
  · rw [heq, sub_self]; simp; split_ifs <;> norm_num
  · simp only [hspec.2 heq, ↓reduceIte]
    rcases hspec.1 with h | h
    · exact absurd h.symm heq
    · rw [h, sub_zero]; exact norm_int_le_one_of_sq_eq_one (lam_vals lam hlam _)

private lemma Smain_lam_lam_eq (N u : ℕ) (mu : R → ℤ) (a b c d : R) (ψ : R → ℂ) :
    ((3 : ℂ) ^ N)⁻¹ *
      (monicDeg N).sum (fun X =>
        ψ (X - Polynomial.X ^ N) * (lamLe mu u (a * X + b) : ℂ) * (lamLe mu u (c * X + d) : ℂ)) =
    ((monicLe u) ×ˢ (monicLe u)).sum (fun D =>
      ((3 : ℂ) ^ N)⁻¹ *
        ((monicDeg N).filter (fun X => D.1 ^ 2 ∣ a * X + b ∧ D.2 ^ 2 ∣ c * X + d)).sum (fun X =>
          ψ (X - Polynomial.X ^ N) * (mu ((a * X + b) / D.1 ^ 2) : ℂ) *
            (mu ((c * X + d) / D.2 ^ 2) : ℂ))) := by
  rw [← Finset.mul_sum]
  congr 1
  have h1 :
      (monicDeg N).sum (fun X =>
        ψ (X - Polynomial.X ^ N) * (lamLe mu u (a * X + b) : ℂ) * (lamLe mu u (c * X + d) : ℂ)) =
      (monicDeg N).sum (fun X =>
        ((monicLe u) ×ˢ (monicLe u)).sum (fun D =>
          if D.1 ^ 2 ∣ a * X + b ∧ D.2 ^ 2 ∣ c * X + d then
            ψ (X - Polynomial.X ^ N) * (mu ((a * X + b) / D.1 ^ 2) : ℂ) *
              (mu ((c * X + d) / D.2 ^ 2) : ℂ)
          else 0)) :=
    Finset.sum_congr rfl fun X _ => lamLe_mul_lamLe_eq mu u _ _ _
  rw [h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun D _ => (Finset.sum_filter _ _).symm

private lemma split_lam_lam_term (w a1 a0 c1 c0 : ℂ) :
    w * a1 * c1 = w * a0 * c0 + w * (a1 - a0) * c1 + w * a0 * (c1 - c0) := by
  ring

private lemma split_lam_lam_sum (N u : ℕ) (mu lam : R → ℤ) (a b c d : R) (ψ : R → ℂ) :
    ((3 : ℂ) ^ N)⁻¹ *
      (monicDeg N).sum (fun X =>
        ψ (X - Polynomial.X ^ N) * (lam (a * X + b) : ℂ) * (lam (c * X + d) : ℂ)) =
    ((3 : ℂ) ^ N)⁻¹ *
      (monicDeg N).sum (fun X =>
        ψ (X - Polynomial.X ^ N) * (lamLe mu u (a * X + b) : ℂ) * (lamLe mu u (c * X + d) : ℂ)) +
    ((3 : ℂ) ^ N)⁻¹ *
      (monicDeg N).sum (fun X =>
        ψ (X - Polynomial.X ^ N) * ((lam (a * X + b) - lamLe mu u (a * X + b) : ℤ) : ℂ) *
          (lam (c * X + d) : ℂ)) +
    ((3 : ℂ) ^ N)⁻¹ *
      (monicDeg N).sum (fun X =>
        ψ (X - Polynomial.X ^ N) * (lamLe mu u (a * X + b) : ℂ) *
          ((lam (c * X + d) - lamLe mu u (c * X + d) : ℤ) : ℂ)) := by
  rw [← mul_add, ← mul_add, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun X _ => ?_
  rw [Int.cast_sub, Int.cast_sub]
  exact split_lam_lam_term _ _ _ _ _

private lemma norm_three_split {x y z : ℂ} {A B C : ℝ}
    (hx : ‖x‖ ≤ A) (hy : ‖y‖ ≤ B) (hz : ‖z‖ ≤ C) :
    ‖x + y + z‖ ≤ A + B + C :=
  (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add hx hy)) hz)

private lemma conjunct3_lam_lam {N u : ℕ} {C₀ δ₁ : ℝ} {mu lam : R → ℤ} {a b c d : R} {ψ : R → ℂ}
    (hmu : ∀ f : R,
      (f = 0 → mu f = 0) ∧
      (f ≠ 0 →
        (Squarefree f → mu f = (-1 : ℤ) ^ (UniqueFactorizationMonoid.normalizedFactors f).card) ∧
        (¬ Squarefree f → mu f = 0)))
    (hlam : ∀ f : R,
      (f = 0 → lam f = 0) ∧
      (f ≠ 0 → lam f = (-1 : ℤ) ^ (UniqueFactorizationMonoid.normalizedFactors f).card))
    (hrow_a : ∀ X ∈ monicDeg N, (a * X + b).Monic ∧ (a * X + b).natDegree = N + a.natDegree)
    (hrow_c : ∀ X ∈ monicDeg N, (c * X + d).Monic ∧ (c * X + d).natDegree = N + c.natDegree)
    (hψnorm : ∀ x : R, ‖ψ x‖ = 1)
    (hmain_le :
      ((monicLe u) ×ˢ (monicLe u)).sum (fun D =>
        ‖((3 : ℂ) ^ N)⁻¹ *
          ((monicDeg N).filter (fun X => D.1 ^ 2 ∣ a * X + b ∧ D.2 ^ 2 ∣ c * X + d)).sum (fun X =>
            ψ (X - Polynomial.X ^ N) * (mu ((a * X + b) / D.1 ^ 2) : ℂ) *
              (mu ((c * X + d) / D.2 ^ 2) : ℂ))‖) ≤
        (9 / 2) * C₀ * (3 : ℝ) ^ (-(δ₁ * (N : ℝ))))
    (htail_a :
      ((3 : ℝ) ^ N)⁻¹ *
        (((monicDeg N).filter (fun X => ∃ D : R, D.Monic ∧ u < D.natDegree ∧ D ^ 2 ∣ a * X + b)).card : ℝ) ≤
        3 * (3 : ℝ) ^ (-(δ₁ * (N : ℝ))))
    (htail_c :
      ((3 : ℝ) ^ N)⁻¹ *
        (((monicDeg N).filter (fun X => ∃ D : R, D.Monic ∧ u < D.natDegree ∧ D ^ 2 ∣ c * X + d)).card : ℝ) ≤
        3 * (3 : ℝ) ^ (-(δ₁ * (N : ℝ)))) :
    ‖((3 : ℂ) ^ N)⁻¹ *
      (monicDeg N).sum (fun X =>
        ψ (X - Polynomial.X ^ N) * (lam (a * X + b) : ℂ) * (lam (c * X + d) : ℂ))‖ ≤
      ((9 / 2) * C₀ + 6) * (3 : ℝ) ^ (-(δ₁ * (N : ℝ))) := by
  have hnorm_main :
      ‖((3 : ℂ) ^ N)⁻¹ *
        (monicDeg N).sum (fun X =>
          ψ (X - Polynomial.X ^ N) * (lamLe mu u (a * X + b) : ℂ) * (lamLe mu u (c * X + d) : ℂ))‖ ≤
      (9 / 2) * C₀ * (3 : ℝ) ^ (-(δ₁ * (N : ℝ))) := by
    rw [Smain_lam_lam_eq N u mu a b c d ψ]
    exact (norm_sum_le _ _).trans hmain_le
  have hnorm_t1 :
      ‖((3 : ℂ) ^ N)⁻¹ *
        (monicDeg N).sum (fun X =>
          ψ (X - Polynomial.X ^ N) * ((lam (a * X + b) - lamLe mu u (a * X + b) : ℤ) : ℂ) *
            (lam (c * X + d) : ℂ))‖ ≤
      3 * (3 : ℝ) ^ (-(δ₁ * (N : ℝ))) :=
    tail_norm_bound
      (f := fun X => lam (a * X + b) - lamLe mu u (a * X + b))
      (g := fun X => lam (c * X + d))
      hψnorm (lamGt_norm_bound hmu hlam hrow_a)
      (fun X _ => norm_int_le_one_of_sq_eq_one (lam_vals lam hlam _)) htail_a
  have hle_norm : ∀ X ∈ monicDeg N, ‖(lamLe mu u (a * X + b) : ℂ)‖ ≤ 1 := by
    intro X hX
    rcases (lamLe_spec mu lam hmu hlam u (hrow_a X hX).1.ne_zero).1 with h | h
    · rw [h]; exact norm_int_le_one_of_sq_eq_one (lam_vals lam hlam _)
    · rw [h]; simp
  have hnorm_t2 :
      ‖((3 : ℂ) ^ N)⁻¹ *
        (monicDeg N).sum (fun X =>
          ψ (X - Polynomial.X ^ N) * (lamLe mu u (a * X + b) : ℂ) *
            ((lam (c * X + d) - lamLe mu u (c * X + d) : ℤ) : ℂ))‖ ≤
      3 * (3 : ℝ) ^ (-(δ₁ * (N : ℝ))) := by
    have heq :
        (monicDeg N).sum (fun X =>
          ψ (X - Polynomial.X ^ N) * (lamLe mu u (a * X + b) : ℂ) *
            ((lam (c * X + d) - lamLe mu u (c * X + d) : ℤ) : ℂ)) =
        (monicDeg N).sum (fun X =>
          ψ (X - Polynomial.X ^ N) * ((lam (c * X + d) - lamLe mu u (c * X + d) : ℤ) : ℂ) *
            (lamLe mu u (a * X + b) : ℂ)) :=
      Finset.sum_congr rfl fun X _ => mul_right_comm _ _ _
    rw [heq]
    exact tail_norm_bound
      (f := fun X => lam (c * X + d) - lamLe mu u (c * X + d))
      (g := fun X => lamLe mu u (a * X + b))
      hψnorm (lamGt_norm_bound hmu hlam hrow_c) hle_norm htail_c
  rw [split_lam_lam_sum N u mu lam a b c d ψ]
  refine (norm_three_split hnorm_main hnorm_t1 hnorm_t2).trans (le_of_eq ?_)
  ring

private lemma conjunct3_mu_lam {N u : ℕ} {C₀ δ₁ : ℝ} {mu lam : R → ℤ} {a b c d : R} {ψ : R → ℂ}
    (hmu : ∀ f : R,
      (f = 0 → mu f = 0) ∧
      (f ≠ 0 →
        (Squarefree f → mu f = (-1 : ℤ) ^ (UniqueFactorizationMonoid.normalizedFactors f).card) ∧
        (¬ Squarefree f → mu f = 0)))
    (hlam : ∀ f : R,
      (f = 0 → lam f = 0) ∧
      (f ≠ 0 → lam f = (-1 : ℤ) ^ (UniqueFactorizationMonoid.normalizedFactors f).card))
    (hrow_c : ∀ X ∈ monicDeg N, (c * X + d).Monic ∧ (c * X + d).natDegree = N + c.natDegree)
    (hψnorm : ∀ x : R, ‖ψ x‖ = 1)
    (hmain_le :
      ((monicLe u) ×ˢ (monicLe u)).sum (fun D =>
        ‖((3 : ℂ) ^ N)⁻¹ *
          ((monicDeg N).filter (fun X => D.1 ^ 2 ∣ a * X + b ∧ D.2 ^ 2 ∣ c * X + d)).sum (fun X =>
            ψ (X - Polynomial.X ^ N) * (mu ((a * X + b) / D.1 ^ 2) : ℂ) *
              (mu ((c * X + d) / D.2 ^ 2) : ℂ))‖) ≤
        (9 / 2) * C₀ * (3 : ℝ) ^ (-(δ₁ * (N : ℝ))))
    (htail_c :
      ((3 : ℝ) ^ N)⁻¹ *
        (((monicDeg N).filter (fun X => ∃ D : R, D.Monic ∧ u < D.natDegree ∧ D ^ 2 ∣ c * X + d)).card : ℝ) ≤
        3 * (3 : ℝ) ^ (-(δ₁ * (N : ℝ)))) :
    ‖((3 : ℂ) ^ N)⁻¹ *
      (monicDeg N).sum (fun X =>
        ψ (X - Polynomial.X ^ N) * (mu (a * X + b) : ℂ) * (lam (c * X + d) : ℂ))‖ ≤
      ((9 / 2) * C₀ + 6) * (3 : ℝ) ^ (-(δ₁ * (N : ℝ))) := by
  let S_main := ((3 : ℂ) ^ N)⁻¹ *
    (monicDeg N).sum (fun X =>
      ψ (X - Polynomial.X ^ N) * (mu (a * X + b) : ℂ) * (lamLe mu u (c * X + d) : ℂ))
  let S_tail := ((3 : ℂ) ^ N)⁻¹ *
    (monicDeg N).sum (fun X =>
      ψ (X - Polynomial.X ^ N) * (mu (a * X + b) : ℂ) *
        ((lam (c * X + d) - lamLe mu u (c * X + d) : ℤ) : ℂ))
  have hsplit :
      ((3 : ℂ) ^ N)⁻¹ *
        (monicDeg N).sum (fun X =>
          ψ (X - Polynomial.X ^ N) * (mu (a * X + b) : ℂ) * (lam (c * X + d) : ℂ)) =
      S_main + S_tail := by
    dsimp only [S_main, S_tail]
    rw [← mul_add, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun X _ => ?_
    simp only [Int.cast_sub]
    ring
  have h1_mem : (1 : R) ∈ monicLe u := by
    rw [mem_monicLe]
    exact ⟨Polynomial.monic_one, by simp⟩
  have hSmain_eq :
      S_main =
        (monicLe u).sum (fun D₂ =>
          ((3 : ℂ) ^ N)⁻¹ *
            ((monicDeg N).filter (fun X => (1 : R) ^ 2 ∣ a * X + b ∧ D₂ ^ 2 ∣ c * X + d)).sum (fun X =>
              ψ (X - Polynomial.X ^ N) * (mu ((a * X + b) / (1 : R) ^ 2) : ℂ) *
                (mu ((c * X + d) / D₂ ^ 2) : ℂ))) := by
    dsimp only [S_main]
    rw [← Finset.mul_sum]
    congr 1
    calc
      (monicDeg N).sum (fun X =>
          ψ (X - Polynomial.X ^ N) * (mu (a * X + b) : ℂ) * (lamLe mu u (c * X + d) : ℂ))
        = (monicDeg N).sum (fun X =>
            (monicLe u).sum (fun D₂ =>
              if (1 : R) ^ 2 ∣ a * X + b ∧ D₂ ^ 2 ∣ c * X + d then
                ψ (X - Polynomial.X ^ N) * (mu ((a * X + b) / (1 : R) ^ 2) : ℂ) *
                  (mu ((c * X + d) / D₂ ^ 2) : ℂ)
              else 0)) := Finset.sum_congr rfl fun X _ => mu_mul_lamLe_eq mu u _ _ _
      _ = (monicLe u).sum (fun D₂ =>
            (monicDeg N).sum (fun X =>
              if (1 : R) ^ 2 ∣ a * X + b ∧ D₂ ^ 2 ∣ c * X + d then
                ψ (X - Polynomial.X ^ N) * (mu ((a * X + b) / (1 : R) ^ 2) : ℂ) *
                  (mu ((c * X + d) / D₂ ^ 2) : ℂ)
              else 0)) := Finset.sum_comm
      _ = (monicLe u).sum (fun D₂ =>
            ((monicDeg N).filter (fun X => (1 : R) ^ 2 ∣ a * X + b ∧ D₂ ^ 2 ∣ c * X + d)).sum (fun X =>
              ψ (X - Polynomial.X ^ N) * (mu ((a * X + b) / (1 : R) ^ 2) : ℂ) *
                (mu ((c * X + d) / D₂ ^ 2) : ℂ))) :=
          Finset.sum_congr rfl fun D₂ _ => (Finset.sum_filter _ _).symm
  have hnorm_main : ‖S_main‖ ≤ (9 / 2) * C₀ * (3 : ℝ) ^ (-(δ₁ * (N : ℝ))) := by
    rw [hSmain_eq]
    refine (norm_sum_le _ _).trans ?_
    have hslice :
        (monicLe u).sum (fun D₂ =>
          ‖((3 : ℂ) ^ N)⁻¹ *
            ((monicDeg N).filter (fun X => (1 : R) ^ 2 ∣ a * X + b ∧ D₂ ^ 2 ∣ c * X + d)).sum (fun X =>
              ψ (X - Polynomial.X ^ N) * (mu ((a * X + b) / (1 : R) ^ 2) : ℂ) *
                (mu ((c * X + d) / D₂ ^ 2) : ℂ))‖) ≤
        ((monicLe u) ×ˢ (monicLe u)).sum (fun D =>
          ‖((3 : ℂ) ^ N)⁻¹ *
            ((monicDeg N).filter (fun X => D.1 ^ 2 ∣ a * X + b ∧ D.2 ^ 2 ∣ c * X + d)).sum (fun X =>
              ψ (X - Polynomial.X ^ N) * (mu ((a * X + b) / D.1 ^ 2) : ℂ) *
                (mu ((c * X + d) / D.2 ^ 2) : ℂ))‖) := by
      rw [Finset.sum_product]
      exact Finset.single_le_sum (fun D₁ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) h1_mem
    exact hslice.trans hmain_le
  have hnorm_tail : ‖S_tail‖ ≤ 3 * (3 : ℝ) ^ (-(δ₁ * (N : ℝ))) := by
    have heq : S_tail = ((3 : ℂ) ^ N)⁻¹ *
        (monicDeg N).sum (fun X =>
          ψ (X - Polynomial.X ^ N) * ((lam (c * X + d) - lamLe mu u (c * X + d) : ℤ) : ℂ) *
            (mu (a * X + b) : ℂ)) := by
      dsimp only [S_tail]
      congr 1
      refine Finset.sum_congr rfl fun X _ => by ring
    rw [heq]
    exact tail_norm_bound
      (f := fun X => lam (c * X + d) - lamLe mu u (c * X + d))
      (g := fun X => mu (a * X + b))
      hψnorm (lamGt_norm_bound hmu hlam hrow_c)
      (fun X _ => norm_int_le_one_of_sq_eq_one (mu_vals mu hmu _)) htail_c
  rw [hsplit]
  calc
    ‖S_main + S_tail‖ ≤ ‖S_main‖ + ‖S_tail‖ := norm_add_le _ _
    _ ≤ (9 / 2) * C₀ * (3 : ℝ) ^ (-(δ₁ * (N : ℝ))) +
        3 * (3 : ℝ) ^ (-(δ₁ * (N : ℝ))) := add_le_add hnorm_main hnorm_tail
    _ ≤ ((9 / 2) * C₀ + 6) * (3 : ℝ) ^ (-(δ₁ * (N : ℝ))) := by
        have hpos : 0 ≤ (3 : ℝ) ^ (-(δ₁ * (N : ℝ))) := by positivity
        linarith

lemma conjunct3_of_smallSlope
    (hSS_ex : ∃ (ε₀ δ₀ C₀ : ℝ), 0 < ε₀ ∧ 0 < δ₀ ∧ 0 < C₀ ∧ SmallSlopeBound ε₀ δ₀ C₀) :
    ∃ (ε₁ δ₁ C₁ : ℝ), 0 < ε₁ ∧ 0 < δ₁ ∧ 0 < C₁ ∧
      ∀ (N : ℕ), 1 ≤ N →
        ∀ (MN : Finset R),
          (∀ X : R, X ∈ MN ↔ X.Monic ∧ X.natDegree = N) →
        ∀ (mu lam : R → ℤ),
          (∀ f : R,
            (f = 0 → mu f = 0) ∧
            (f ≠ 0 →
              (Squarefree f → mu f = (-1 : ℤ) ^ (UniqueFactorizationMonoid.normalizedFactors f).card) ∧
              (¬ Squarefree f → mu f = 0))) →
          (∀ f : R,
            (f = 0 → lam f = 0) ∧
            (f ≠ 0 → lam f = (-1 : ℤ) ^ (UniqueFactorizationMonoid.normalizedFactors f).card)) →
        ∀ (a b c d : R),
          a ≠ 0 → c ≠ 0 → a * d - c * b ≠ 0 →
          (a.natDegree : ℝ) ≤ ε₁ * (N : ℝ) →
          (c.natDegree : ℝ) ≤ ε₁ * (N : ℝ) →
          (∀ X ∈ MN, (a * X + b).Monic ∧ (a * X + b).natDegree = N + a.natDegree) →
          (∀ X ∈ MN, (c * X + d).Monic ∧ (c * X + d).natDegree = N + c.natDegree) →
        ∀ (ψ : R → ℂ),
          ψ 0 = 1 → (∀ u v : R, ψ (u + v) = ψ u * ψ v) →
          (∀ u : R, ‖ψ u‖ = 1) →
          ‖((3 : ℂ) ^ N)⁻¹ *
            MN.sum (fun X =>
              ψ (X - Polynomial.X ^ N) * (lam (a * X + b) : ℂ) * (lam (c * X + d) : ℂ))‖ ≤
            C₁ * (3 : ℝ) ^ (-(δ₁ * (N : ℝ))) ∧
          ‖((3 : ℂ) ^ N)⁻¹ *
            MN.sum (fun X =>
              ψ (X - Polynomial.X ^ N) * (mu (a * X + b) : ℂ) * (lam (c * X + d) : ℂ))‖ ≤
            C₁ * (3 : ℝ) ^ (-(δ₁ * (N : ℝ))) := by
  obtain ⟨ε₀, δ₀, C₀, hε₀, hδ₀, hC₀, hSS⟩ := hSS_ex
  let δ₀' : ℝ := min δ₀ (1 / 4)
  let ε₀' : ℝ := min ε₀ 1
  let α : ℝ := min (1 / 8) (ε₀' / 16)
  let ε₁ : ℝ := min (α / 2) (min (ε₀' / 4) (δ₀' / 8))
  let δ₁ : ℝ := min (δ₀' / 4) (α / 2)
  let C₁ : ℝ := (9 / 2) * C₀ + 6
  have hδ₀' : 0 < δ₀' := lt_min hδ₀ (by norm_num)
  have hδ₀'_le : δ₀' ≤ δ₀ := min_le_left _ _
  have hδ₀'_lt : δ₀' ≤ 1 / 4 := min_le_right _ _
  have hε₀' : 0 < ε₀' := lt_min hε₀ (by norm_num)
  have hε₀'_le : ε₀' ≤ ε₀ := min_le_left _ _
  have hα : 0 < α := lt_min (by norm_num) (by linarith)
  have hα_le8 : α ≤ 1 / 8 := min_le_left _ _
  have hα_leε : α ≤ ε₀' / 16 := min_le_right _ _
  have hε₁ : 0 < ε₁ := lt_min (by linarith) (lt_min (by linarith) (by linarith))
  have hε₁_leα : ε₁ ≤ α / 2 := min_le_left _ _
  have hε₁_leε : ε₁ ≤ ε₀' / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have hε₁_leδ : ε₁ ≤ δ₀' / 8 := (min_le_right _ _).trans (min_le_right _ _)
  have hδ₁ : 0 < δ₁ := lt_min (by linarith) (by linarith)
  have hδ₁_leδ : δ₁ ≤ δ₀' / 4 := min_le_left _ _
  have hδ₁_leα : δ₁ ≤ α / 2 := min_le_right _ _
  have hC₁ : 0 < C₁ := by unfold C₁; linarith
  refine ⟨ε₁, δ₁, C₁, hε₁, hδ₁, hC₁, ?_⟩
  intro N hN MN hMN mu lam hmu hlam a b c d ha hc hdet hda hdc hrow_a hrow_c ψ hψ0 hψadd hψnorm
  have hMN_eq : MN = monicDeg N := by
    ext X; rw [hMN X, mem_monicDeg]
  subst hMN_eq
  let u : ℕ := Nat.floor (α * (N : ℝ))
  have hu_le : (u : ℝ) ≤ α * (N : ℝ) := Nat.floor_le (by positivity)
  have hu_gt : α * (N : ℝ) - 1 < (u : ℝ) := by
    have := Nat.lt_floor_add_one (α * (N : ℝ))
    linarith
  have h4u : 4 * u ≤ N / 2 := by
    have h8ur : (8 * u : ℝ) ≤ (N : ℝ) := by
      have : 8 * (u : ℝ) ≤ 8 * (α * (N : ℝ)) := by linarith
      have : 8 * (α * (N : ℝ)) ≤ (N : ℝ) := by nlinarith
      linarith
    have h8u : 8 * u ≤ N := by exact_mod_cast h8ur
    omega
  have hdeg_a' : (a.natDegree : ℝ) + 4 * (u : ℝ) ≤ ε₀ * ((N : ℝ) / 2) := by
    nlinarith [Nat.cast_nonneg (α := ℝ) N]
  have hdeg_c' : (c.natDegree : ℝ) + 4 * (u : ℝ) ≤ ε₀ * ((N : ℝ) / 2) := by
    nlinarith [Nat.cast_nonneg (α := ℝ) N]
  have hmain_all := main_range_sum_bound hε₀ hδ₀' hδ₀'_le hδ₀'_lt hC₀ hSS hN h4u hmu
    ha hc hdet hdeg_a' hdeg_c' hrow_a hrow_c hψ0 hψadd hψnorm
  have hmain_exp :
      (9 / 2) * C₀ * (3 : ℝ) ^ ((a.natDegree + c.natDegree : ℕ) : ℝ) *
        (3 : ℝ) ^ (-((δ₀' / 2) * (N : ℝ))) ≤
      (9 / 2) * C₀ * (3 : ℝ) ^ (-(δ₁ * (N : ℝ))) := by
    rw [mul_assoc, ← Real.rpow_add (by norm_num : (0 : ℝ) < 3)]
    refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_) (by positivity)
    push_cast
    nlinarith [Nat.cast_nonneg (α := ℝ) N]
  have hmain_le := hmain_all.trans hmain_exp
  have htail_a :
      ((3 : ℝ) ^ N)⁻¹ *
        (((monicDeg N).filter (fun X => ∃ D : R, D.Monic ∧ u < D.natDegree ∧ D ^ 2 ∣ a * X + b)).card : ℝ) ≤
      3 * (3 : ℝ) ^ (-(δ₁ * (N : ℝ))) := by
    have htb := tail_count_bound (u := u) ha hrow_a
    calc
      ((3 : ℝ) ^ N)⁻¹ *
          (((monicDeg N).filter (fun X => ∃ D : R, D.Monic ∧ u < D.natDegree ∧ D ^ 2 ∣ a * X + b)).card : ℝ)
        ≤ ((3 : ℝ) ^ N)⁻¹ * ((3 : ℝ) ^ (N : ℝ) * (3 : ℝ) ^ ((a.natDegree : ℝ) - (u : ℝ))) :=
            mul_le_mul_of_nonneg_left htb (by positivity)
      _ = (3 : ℝ) ^ ((a.natDegree : ℝ) - (u : ℝ)) := by
            rw [Real.rpow_natCast, ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]
      _ ≤ (3 : ℝ) ^ (1 - δ₁ * (N : ℝ)) := by
            apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
            nlinarith [Nat.cast_nonneg (α := ℝ) N]
      _ = 3 * (3 : ℝ) ^ (-(δ₁ * (N : ℝ))) := by
            rw [sub_eq_add_neg, Real.rpow_add (by norm_num : (0 : ℝ) < 3), Real.rpow_one]
  have htail_c :
      ((3 : ℝ) ^ N)⁻¹ *
        (((monicDeg N).filter (fun X => ∃ D : R, D.Monic ∧ u < D.natDegree ∧ D ^ 2 ∣ c * X + d)).card : ℝ) ≤
      3 * (3 : ℝ) ^ (-(δ₁ * (N : ℝ))) := by
    have htb := tail_count_bound (u := u) hc hrow_c
    calc
      ((3 : ℝ) ^ N)⁻¹ *
          (((monicDeg N).filter (fun X => ∃ D : R, D.Monic ∧ u < D.natDegree ∧ D ^ 2 ∣ c * X + d)).card : ℝ)
        ≤ ((3 : ℝ) ^ N)⁻¹ * ((3 : ℝ) ^ (N : ℝ) * (3 : ℝ) ^ ((c.natDegree : ℝ) - (u : ℝ))) :=
            mul_le_mul_of_nonneg_left htb (by positivity)
      _ = (3 : ℝ) ^ ((c.natDegree : ℝ) - (u : ℝ)) := by
            rw [Real.rpow_natCast, ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]
      _ ≤ (3 : ℝ) ^ (1 - δ₁ * (N : ℝ)) := by
            apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
            nlinarith [Nat.cast_nonneg (α := ℝ) N]
      _ = 3 * (3 : ℝ) ^ (-(δ₁ * (N : ℝ))) := by
            rw [sub_eq_add_neg, Real.rpow_add (by norm_num : (0 : ℝ) < 3), Real.rpow_one]
  exact ⟨conjunct3_lam_lam hmu hlam hrow_a hrow_c hψnorm hmain_le htail_a htail_c,
         conjunct3_mu_lam hmu hlam hrow_c hψnorm hmain_le htail_c⟩

end

end Conjectures.TwinPrimes.F3ChowlaLiouvilleAux

theorem Conjectures.TwinPrimes.F3ChowlaLiouvilleSquareSieveAndTauSquaredTail :
(∀ (n : ℕ), 1 ≤ n →
  ((Finset.Icc 1 n).filter (fun d => d ^ 2 ∣ n)).sum
    (fun d => (ArithmeticFunction.moebius (n / d ^ 2) : ℤ)) =
    (-1 : ℤ) ^ ((Nat.factorization n).sum (fun _ k => k))) ∧
((∀ (U : ℕ),
    (Finset.range (U + 1)).sum
      (fun m => ((m + 1 : ℝ) ^ 2) * (3 : ℝ) ^ (-(m : ℤ))) ≤ 9 / 2) ∧
 (∀ (N u : ℕ) (C₀ δ₀ : ℝ),
    0 ≤ C₀ → 0 < δ₀ → 4 * u ≤ N / 2 →
    (Finset.range (2 * u + 1)).sum
      (fun m => C₀ * ((m + 1 : ℝ) ^ 2) * (3 : ℝ) ^ (-(m : ℤ)) *
        (3 : ℝ) ^ (-(δ₀ * ((N : ℝ) - 2 * (m : ℝ))))) ≤
      (9 / 2) * C₀ * (3 : ℝ) ^ (-((δ₀ / 2) * (N : ℝ))))) ∧
(∃ (ε₁ δ₁ C₁ : ℝ), 0 < ε₁ ∧ 0 < δ₁ ∧ 0 < C₁ ∧
  ∀ (N : ℕ), 1 ≤ N →
    ∀ (MN : Finset (Polynomial (ZMod 3))),
      (∀ X : Polynomial (ZMod 3), X ∈ MN ↔ Polynomial.Monic X ∧ X.natDegree = N) →
    ∀ (mu lam : Polynomial (ZMod 3) → ℤ),
      (∀ f : Polynomial (ZMod 3),
        (f = 0 → mu f = 0) ∧
        (f ≠ 0 →
          (Squarefree f → mu f = (-1 : ℤ) ^ (UniqueFactorizationMonoid.normalizedFactors f).card) ∧
          (¬ Squarefree f → mu f = 0))) →
      (∀ f : Polynomial (ZMod 3),
        (f = 0 → lam f = 0) ∧
        (f ≠ 0 → lam f = (-1 : ℤ) ^ (UniqueFactorizationMonoid.normalizedFactors f).card)) →
    ∀ (a b c d : Polynomial (ZMod 3)),
      a ≠ 0 → c ≠ 0 → a * d - c * b ≠ 0 →
      (a.natDegree : ℝ) ≤ ε₁ * (N : ℝ) →
      (c.natDegree : ℝ) ≤ ε₁ * (N : ℝ) →
      (∀ X ∈ MN, Polynomial.Monic (a * X + b) ∧ (a * X + b).natDegree = N + a.natDegree) →
      (∀ X ∈ MN, Polynomial.Monic (c * X + d) ∧ (c * X + d).natDegree = N + c.natDegree) →
    ∀ (ψ : Polynomial (ZMod 3) → ℂ),
      ψ 0 = 1 → (∀ u v : Polynomial (ZMod 3), ψ (u + v) = ψ u * ψ v) →
      (∀ u : Polynomial (ZMod 3), ‖ψ u‖ = 1) →
      ‖((3 : ℂ) ^ N)⁻¹ *
        MN.sum (fun X =>
          ψ (X - Polynomial.X ^ N) * (lam (a * X + b) : ℂ) * (lam (c * X + d) : ℂ))‖ ≤
        C₁ * (3 : ℝ) ^ (-(δ₁ * (N : ℝ))) ∧
      ‖((3 : ℂ) ^ N)⁻¹ *
        MN.sum (fun X =>
          ψ (X - Polynomial.X ^ N) * (mu (a * X + b) : ℂ) * (lam (c * X + d) : ℂ))‖ ≤
        C₁ * (3 : ℝ) ^ (-(δ₁ * (N : ℝ)))) := by
  exact ⟨Conjectures.TwinPrimes.F3ChowlaLiouvilleAux.conjunct1,
    ⟨Conjectures.TwinPrimes.F3ChowlaLiouvilleAux.conjunct2a,
     Conjectures.TwinPrimes.F3ChowlaLiouvilleAux.conjunct2b⟩,
    Conjectures.TwinPrimes.F3ChowlaLiouvilleAux.conjunct3_of_smallSlope
      Conjectures.TwinPrimes.F3ChowlaSmallSlopeLinearFormsAndGcdStripping.2.2⟩
