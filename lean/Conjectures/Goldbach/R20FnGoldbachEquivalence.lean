import Mathlib

namespace Conjectures.Goldbach.R20FnGoldbachEquivalenceAux

private lemma monic_dvd_int_iff_rat {P Q : Polynomial ℤ} (hP : P.Monic) :
    P ∣ Q ↔ P.map (Int.castRingHom ℚ) ∣ Q.map (Int.castRingHom ℚ) := by
  constructor
  · intro h
    exact Polynomial.map_dvd (Int.castRingHom ℚ) h
  · intro hdiv
    set f := Int.castRingHom ℚ
    have hf : Function.Injective f := Int.cast_injective
    set R := Q.modByMonic P
    have hEq : R + P * Q.divByMonic P = Q := Polynomial.modByMonic_add_div Q P
    have hRdiv : P.map f ∣ R.map f := by
      have hmap : R.map f + P.map f * (Q.divByMonic P).map f = Q.map f := by
        rw [← Polynomial.map_mul, ← Polynomial.map_add, hEq]
      have hsub : R.map f = Q.map f - P.map f * (Q.divByMonic P).map f :=
        eq_sub_of_add_eq hmap
      rw [hsub]
      exact dvd_sub hdiv (dvd_mul_right _ _)
    have hR0 : R = 0 := by
      by_contra hne
      have hRmap_ne : R.map f ≠ 0 := by
        intro h0
        apply hne
        exact Polynomial.map_injective f hf (by rw [h0, Polynomial.map_zero])
      have hdeg_le : (P.map f).degree ≤ (R.map f).degree :=
        Polynomial.degree_le_of_dvd hRdiv hRmap_ne
      have hdeg_P : (P.map f).degree = P.degree := Polynomial.degree_map_eq_of_injective hf P
      have hdeg_R : (R.map f).degree = R.degree := Polynomial.degree_map_eq_of_injective hf R
      have hdeg_lt : R.degree < P.degree := Polynomial.degree_modByMonic_lt Q hP
      rw [hdeg_P, hdeg_R] at hdeg_le
      exact not_lt_of_ge hdeg_le hdeg_lt
    rw [hR0, zero_add] at hEq
    exact ⟨Q.divByMonic P, hEq.symm⟩

private lemma geom_sum_root_of_unity {N : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ N)
    {m : ℕ} (hm0 : 0 < m) (hm2 : m < 2 * N) :
    (∑ k ∈ Finset.range N, (ζ ^ m) ^ k) = if m = N then (N : ℂ) else 0 := by
  split_ifs with hmN
  · subst hmN
    simp [hζ.pow_eq_one]
  · have hndvd : ¬ (N ∣ m) := by
      rintro ⟨t, ht⟩
      rcases t with _ | _ | t
      · simp at ht; omega
      · simp at ht; omega
      · have hle : N * 2 ≤ N * (t + 1 + 1) := Nat.mul_le_mul_left N (by omega)
        omega
    have hne : ζ ^ m ≠ 1 := by
      intro h1
      exact hndvd ((hζ.pow_eq_one_iff_dvd m).mp h1)
    have hmul : (∑ k ∈ Finset.range N, (ζ ^ m) ^ k) * (ζ ^ m - 1) = 0 := by
      rw [geom_sum_mul, ← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow, sub_self]
    exact (mul_eq_zero.mp hmul).resolve_right (sub_ne_zero.mpr hne)

private lemma cyclotomic_divides_iff (N : ℕ) (hN : 1 ≤ N) :
    ((Polynomial.cyclotomic N ℤ) ∣ (∑ k ∈ Finset.range N,
      (∑ n ∈ Finset.Icc 1 (N - 1),
        Polynomial.C (if n.Prime ∧ Odd n then (1 : ℤ) else 0) *
          (Polynomial.X : Polynomial ℤ) ^ (k * n)) ^ 2) ↔
      ¬ ∃ p q : ℕ, p.Prime ∧ Odd p ∧ q.Prime ∧ Odd q ∧ p + q = N) := by
  classical
  set F : Polynomial ℤ :=
    ∑ k ∈ Finset.range N,
      (∑ n ∈ Finset.Icc 1 (N - 1),
        Polynomial.C (if n.Prime ∧ Odd n then (1 : ℤ) else 0) *
          (Polynomial.X : Polynomial ℤ) ^ (k * n)) ^ 2
  have hNpos : 0 < N := by omega
  have hNne : N ≠ 0 := by omega
  set ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / N)
  have hζ : IsPrimitiveRoot ζ N := Complex.isPrimitiveRoot_exp N hNne
  have : NeZero N := ⟨hNne⟩
  have hmin : minpoly ℚ ζ = Polynomial.cyclotomic N ℚ :=
    (hζ.minpoly_eq_cyclotomic_of_irreducible (Polynomial.cyclotomic.irreducible_rat hNpos)).symm
  have hdiv_iff : Polynomial.cyclotomic N ℤ ∣ F ↔ Polynomial.aeval ζ F = 0 := by
    rw [monic_dvd_int_iff_rat (Polynomial.cyclotomic.monic N ℤ)]
    rw [Polynomial.map_cyclotomic N (Int.castRingHom ℚ), ← hmin, minpoly.dvd_iff]
    have haeval : Polynomial.aeval ζ (F.map (Int.castRingHom ℚ)) = Polynomial.aeval ζ F := by
      change Polynomial.aeval ζ (F.map (algebraMap ℤ ℚ)) = Polynomial.aeval ζ F
      rw [Polynomial.aeval_map_algebraMap]
    rw [haeval]
  rw [hdiv_iff]
  set S : Finset ℕ := (Finset.Icc 1 (N - 1)).filter (fun n => n.Prime ∧ Odd n)
  have hinner : ∀ k : ℕ,
      Polynomial.aeval ζ
        (∑ n ∈ Finset.Icc 1 (N - 1),
          Polynomial.C (if n.Prime ∧ Odd n then (1 : ℤ) else 0) *
            (Polynomial.X : Polynomial ℤ) ^ (k * n)) =
      ∑ n ∈ S, ζ ^ (k * n) := by
    intro k
    rw [map_sum]
    simp only [map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl (fun n _ => ?_)
    split_ifs <;> simp
  have heval : Polynomial.aeval ζ F =
      (((S ×ˢ S).filter (fun x : ℕ × ℕ => x.1 + x.2 = N)).card : ℂ) * (N : ℂ) := by
    dsimp only [F]
    rw [map_sum]
    have h1 :
        (∑ k ∈ Finset.range N,
          Polynomial.aeval ζ
            ((∑ n ∈ Finset.Icc 1 (N - 1),
              Polynomial.C (if n.Prime ∧ Odd n then (1 : ℤ) else 0) *
                (Polynomial.X : Polynomial ℤ) ^ (k * n)) ^ 2)) =
        ∑ k ∈ Finset.range N, (∑ n ∈ S, ζ ^ (k * n)) ^ 2 := by
      refine Finset.sum_congr rfl (fun k _ => ?_)
      rw [map_pow, hinner k]
    rw [h1]
    have h2 :
        (∑ k ∈ Finset.range N, (∑ n ∈ S, ζ ^ (k * n)) ^ 2) =
        ∑ k ∈ Finset.range N, ∑ p ∈ S, ∑ q ∈ S, (ζ ^ (p + q)) ^ k := by
      refine Finset.sum_congr rfl (fun k _ => ?_)
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl (fun p _ => ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun q _ => ?_)
      rw [← pow_add, ← pow_mul, ← mul_add, mul_comm]
    rw [h2, Finset.sum_comm]
    have h3 :
        (∑ p ∈ S, ∑ k ∈ Finset.range N, ∑ q ∈ S, (ζ ^ (p + q)) ^ k) =
        ∑ p ∈ S, ∑ q ∈ S, ∑ k ∈ Finset.range N, (ζ ^ (p + q)) ^ k := by
      refine Finset.sum_congr rfl (fun p _ => ?_)
      exact Finset.sum_comm
    rw [h3]
    have h4 :
        (∑ p ∈ S, ∑ q ∈ S, ∑ k ∈ Finset.range N, (ζ ^ (p + q)) ^ k) =
        ∑ p ∈ S, ∑ q ∈ S, (if p + q = N then (N : ℂ) else 0) := by
      refine Finset.sum_congr rfl (fun p hp => ?_)
      refine Finset.sum_congr rfl (fun q hq => ?_)
      have hpI : 1 ≤ p ∧ p ≤ N - 1 := Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1
      have hqI : 1 ≤ q ∧ q ≤ N - 1 := Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1
      exact geom_sum_root_of_unity hζ (by omega) (by omega)
    rw [h4, ← Finset.sum_product', ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  rw [heval]
  have hNC : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hNne
  rw [mul_eq_zero, or_iff_left hNC, Nat.cast_eq_zero, Finset.card_eq_zero,
    Finset.filter_eq_empty_iff]
  constructor
  · intro h ⟨p, q, hp, hpo, hq, hqo, hpq⟩
    have hp2 : 2 ≤ p := hp.two_le
    have hq2 : 2 ≤ q := hq.two_le
    have hpS : p ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hp, hpo⟩
    have hqS : q ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hq, hqo⟩
    exact @h (p, q) (Finset.mem_product.mpr ⟨hpS, hqS⟩) hpq
  · intro h x hx hsum
    rcases Finset.mem_product.mp hx with ⟨hpS, hqS⟩
    rcases (Finset.mem_filter.mp hpS).2 with ⟨hp, hpo⟩
    rcases (Finset.mem_filter.mp hqS).2 with ⟨hq, hqo⟩
    exact h ⟨x.1, x.2, hp, hpo, hq, hqo, hsum⟩

end Conjectures.Goldbach.R20FnGoldbachEquivalenceAux

theorem Conjectures.Goldbach.R20FnGoldbachEquivalence : (by
    classical
    exact (∀ (N : ℕ), 6 ≤ N → Even N →
        ∃ p q : ℕ, p.Prime ∧ Odd p ∧ q.Prime ∧ Odd q ∧ p + q = N) ↔
      (∀ (N : ℕ), 6 ≤ N → Even N → ¬ (Polynomial.cyclotomic N ℤ) ∣ (∑ k ∈ Finset.range N,
        (∑ n ∈ Finset.Icc 1 (N - 1),
          Polynomial.C (if n.Prime ∧ Odd n then (1 : ℤ) else 0) *
            (Polynomial.X : Polynomial ℤ) ^ (k * n)) ^ 2))) := by
  classical
  constructor
  · intro hG N hN hev
    rw [Conjectures.Goldbach.R20FnGoldbachEquivalenceAux.cyclotomic_divides_iff N (by omega)]
    exact not_not.mpr (hG N hN hev)
  · intro hC N hN hev
    have hnot := hC N hN hev
    rw [Conjectures.Goldbach.R20FnGoldbachEquivalenceAux.cyclotomic_divides_iff N (by omega)] at hnot
    exact not_not.mp hnot
