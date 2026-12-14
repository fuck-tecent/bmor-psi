import Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4.TypeIIJacobiDualCoreFI
import Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4.QuadLargeSieveFI

/-!
# Dual 2D Fejér + Parseval + Pólya–Vinogradov / Quadratic Large Sieve Line-Sum Engine

This module proves the master L2 operator-norm bound for 2D lattice Jacobi sums along lines
`b ≡ t * a (mod d)` summed over odd squarefree `d ∈ [D, 2 D)` with `τ(d) ≤ T_τ`:

`∑_{d ∈ Dset} ∑_{t < d} ‖∑_{a, b ∈ [-L, L], d ∣ (b - t a)} α (a, b) * (a / d)‖²`
`≤ B_total * ∑_{a, b ∈ [-L, L]} ‖α (a, b)‖²`.

Main results:
1. `dual_jacobi_line_high_l2_le`: high-frequency (`d / gcd(k, d) > D₀`) bound via 2D Fejér Schur
   + `parseval_jacobi_shift` (no Quadratic Large Sieve needed).
2. `dual_jacobi_line_low_l2_le`: low-frequency (`d / gcd(k, d) ≤ D₀`) bound via 1D Fejér Schur
   + CRT factorization + L2 Jacobi bound on `a ∈ [-L, L]`.
3. `primal_jacobi_line_l2_bound`: dualized master theorem via `matrix_l2_duality`.
4. `primal_jacobi_line_l2_pv`: zero-dependency Pólya–Vinogradov specialization.
5. `primal_jacobi_line_l2_qls`: Heath-Brown Quadratic Large Sieve specialization.
-/

open scoped BigOperators Classical

namespace Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4

section DualLineOperator

/-- Odd squarefree moduli in `[D, 2 D)` with divisor count `≤ T_τ`. -/
noncomputable def oddSqfDyadicDiv (D T_τ : ℕ) : Finset ℕ :=
  (oddSqf (2 * D - 1)).filter (fun d => D ≤ d ∧ (Nat.divisors d).card ≤ T_τ)

/-- Row-sum bound over all reduced fractions `k'/d'` with `1 ≤ d' ≤ D₀`:
`∑_{d' ∈ Icc 1 D₀} ∑_{k' < d', gcd(k', d') = 1} fejerKernel L_f (k₁'/d₁' - k'/d') ≤ L_f + D₀^6 / (4 * L_f)`. -/
private lemma sum_fejerKernel_reduced_le {L_f D₀ d₁' k₁' : ℕ} (hLf : 1 ≤ L_f)
    (hd₁' : d₁' ∈ Finset.Icc 1 D₀) (hk₁' : k₁' < d₁') (hcop₁ : Nat.Coprime k₁' d₁') :
    (∑ d₂' ∈ Finset.Icc 1 D₀, ∑ k₂' ∈ (Finset.range d₂').filter (fun k => Nat.Coprime k d₂'),
        fejerKernel L_f ((k₁' : ℝ) / (d₁' : ℝ) - (k₂' : ℝ) / (d₂' : ℝ))) ≤
      (L_f : ℝ) + (D₀ : ℝ) ^ 6 / (4 * (L_f : ℝ)) := by
  have hLfR : (0 : ℝ) < (L_f : ℝ) := by exact_mod_cast (by omega : 0 < L_f)
  have hd1_1 : 1 ≤ d₁' := (Finset.mem_Icc.mp hd₁').1
  have hd1_le : d₁' ≤ D₀ := (Finset.mem_Icc.mp hd₁').2
  have hD0_pos : 1 ≤ D₀ := le_trans hd1_1 hd1_le
  set S := (Finset.Icc 1 D₀).sigma (fun d' => (Finset.range d').filter (fun k => Nat.Coprime k d'))
  have hmem1 : (⟨d₁', k₁'⟩ : Sigma fun _ : ℕ => ℕ) ∈ S :=
    Finset.mem_sigma.mpr ⟨hd₁', Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk₁', hcop₁⟩⟩
  rw [← Finset.sum_sigma (Finset.Icc 1 D₀) (fun d' => (Finset.range d').filter (fun k => Nat.Coprime k d'))
    (fun x => fejerKernel L_f ((k₁' : ℝ) / (d₁' : ℝ) - (x.2 : ℝ) / (x.1 : ℝ)))]
  rw [← Finset.add_sum_erase _ _ hmem1]
  have hdiag : fejerKernel L_f ((k₁' : ℝ) / (d₁' : ℝ) - (k₁' : ℝ) / (d₁' : ℝ)) ≤ (L_f : ℝ) :=
    fejerKernel_le_self (by omega) _
  have hoff_term : ∀ x ∈ S.erase ⟨d₁', k₁'⟩,
      fejerKernel L_f ((k₁' : ℝ) / (d₁' : ℝ) - (x.2 : ℝ) / (x.1 : ℝ)) ≤
        (D₀ : ℝ) ^ 4 / (4 * (L_f : ℝ)) := by
    intro x hx
    have hne : x ≠ ⟨d₁', k₁'⟩ := (Finset.mem_erase.mp hx).1
    have hxS := Finset.mem_sigma.mp (Finset.mem_erase.mp hx).2
    have hd2_1 : 1 ≤ x.1 := (Finset.mem_Icc.mp hxS.1).1
    have hd2_le : x.1 ≤ D₀ := (Finset.mem_Icc.mp hxS.1).2
    have hk2_lt : x.2 < x.1 := Finset.mem_range.mp (Finset.mem_filter.mp hxS.2).1
    have hcop2 : Nat.Coprime x.2 x.1 := (Finset.mem_filter.mp hxS.2).2
    have hdist : 1 / ((D₀ : ℝ) ^ 2) ≤ distInt ((k₁' : ℝ) / (d₁' : ℝ) - (x.2 : ℝ) / (x.1 : ℝ)) := by
      unfold distInt
      set q : ℤ := round ((k₁' : ℝ) / (d₁' : ℝ) - (x.2 : ℝ) / (x.1 : ℝ))
      have hd1R : (0 : ℝ) < (d₁' : ℝ) := by exact_mod_cast (by omega : 0 < d₁')
      have hd2R : (0 : ℝ) < (x.1 : ℝ) := by exact_mod_cast (by omega : 0 < x.1)
      have heq : (k₁' : ℝ) / (d₁' : ℝ) - (x.2 : ℝ) / (x.1 : ℝ) - (q : ℝ) =
          (((k₁' : ℤ) * (x.1 : ℤ) - (x.2 : ℤ) * (d₁' : ℤ) - q * (d₁' : ℤ) * (x.1 : ℤ) : ℤ) : ℝ) /
            ((d₁' : ℝ) * (x.1 : ℝ)) := by
        push_cast; field_simp [hd1R.ne', hd2R.ne']
      rw [heq, abs_div, abs_of_pos (mul_pos hd1R hd2R)]
      have hnum_ne : (k₁' : ℤ) * (x.1 : ℤ) - (x.2 : ℤ) * (d₁' : ℤ) - q * (d₁' : ℤ) * (x.1 : ℤ) ≠ 0 := by
        intro h0
        have hlt1 : (k₁' : ℝ) / (d₁' : ℝ) < 1 := (div_lt_one hd1R).mpr (by exact_mod_cast hk₁')
        have hlt2 : (x.2 : ℝ) / (x.1 : ℝ) < 1 := (div_lt_one hd2R).mpr (by exact_mod_cast hk2_lt)
        have hge1 : (0 : ℝ) ≤ (k₁' : ℝ) / (d₁' : ℝ) := by positivity
        have hge2 : (0 : ℝ) ≤ (x.2 : ℝ) / (x.1 : ℝ) := by positivity
        have hdiff0 : (k₁' : ℝ) / (d₁' : ℝ) - (x.2 : ℝ) / (x.1 : ℝ) = (q : ℝ) := by
          have : (((k₁' : ℤ) * (x.1 : ℤ) - (x.2 : ℤ) * (d₁' : ℤ) - q * (d₁' : ℤ) * (x.1 : ℤ) : ℤ) : ℝ) = 0 := by
            exact_mod_cast h0
          rw [this, zero_div] at heq; linarith
        have hq0 : q = 0 := by
          have hq_lt : (q : ℝ) < 1 := by linarith
          have hq_gt : (-1 : ℝ) < (q : ℝ) := by linarith
          have h1 : q < 1 := by exact_mod_cast hq_lt
          have h2 : -1 < q := by exact_mod_cast hq_gt
          omega
        rw [hq0, zero_mul, zero_mul, sub_zero] at h0
        have hmul : k₁' * x.1 = x.2 * d₁' := by omega
        have hd1_dvd : d₁' ∣ x.1 := hcop₁.symm.dvd_of_dvd_mul_left ⟨x.2, by linarith⟩
        have hd2_dvd : x.1 ∣ d₁' := hcop2.symm.dvd_of_dvd_mul_left ⟨k₁', by linarith⟩
        have hdeq : x.1 = d₁' := Nat.dvd_antisymm hd2_dvd hd1_dvd
        have hkeq : x.2 = k₁' := by rw [hdeq] at hmul; exact (Nat.mul_right_cancel (by omega : 0 < d₁') hmul).symm
        rcases x with ⟨xd, xk⟩
        dsimp only at hdeq hkeq
        exact hne (by subst hdeq; subst hkeq; rfl)
      have habs1 : (1 : ℝ) ≤ |(((k₁' : ℤ) * (x.1 : ℤ) - (x.2 : ℤ) * (d₁' : ℤ) - q * (d₁' : ℤ) * (x.1 : ℤ) : ℤ) : ℝ)| := by
        have : (1 : ℤ) ≤ |(k₁' : ℤ) * (x.1 : ℤ) - (x.2 : ℤ) * (d₁' : ℤ) - q * (d₁' : ℤ) * (x.1 : ℤ)| :=
          Int.one_le_abs hnum_ne
        exact_mod_cast this
      have hprod_le : (d₁' : ℝ) * (x.1 : ℝ) ≤ (D₀ : ℝ) ^ 2 := by
        have : (d₁' : ℝ) ≤ (D₀ : ℝ) := by exact_mod_cast hd1_le
        have : (x.1 : ℝ) ≤ (D₀ : ℝ) := by exact_mod_cast hd2_le
        nlinarith
      calc 1 / (D₀ : ℝ) ^ 2
          ≤ 1 / ((d₁' : ℝ) * (x.1 : ℝ)) :=
            div_le_div_of_nonneg_left (by norm_num) (mul_pos hd1R hd2R) hprod_le
        _ ≤ _ := div_le_div_of_nonneg_right habs1 (mul_pos hd1R hd2R).le
    have hD0R : (0 : ℝ) < (D₀ : ℝ) := by exact_mod_cast (by omega : 0 < D₀)
    have hdist_pos : 0 < distInt ((k₁' : ℝ) / (d₁' : ℝ) - (x.2 : ℝ) / (x.1 : ℝ)) :=
      lt_of_lt_of_le (by positivity) hdist
    calc fejerKernel L_f ((k₁' : ℝ) / (d₁' : ℝ) - (x.2 : ℝ) / (x.1 : ℝ))
        ≤ 1 / (4 * (L_f : ℝ) * (distInt ((k₁' : ℝ) / (d₁' : ℝ) - (x.2 : ℝ) / (x.1 : ℝ))) ^ 2) :=
          fejerKernel_bound (by omega) hdist_pos
      _ ≤ 1 / (4 * (L_f : ℝ) * (1 / (D₀ : ℝ) ^ 2) ^ 2) := by gcongr
      _ = (D₀ : ℝ) ^ 4 / (4 * (L_f : ℝ)) := by field_simp [hLfR.ne', hD0R.ne']
  have hcard_S : S.card ≤ D₀ ^ 2 := by
    dsimp only [S]
    rw [Finset.card_sigma]
    calc (∑ d' ∈ Finset.Icc 1 D₀, ((Finset.range d').filter (fun k => Nat.Coprime k d')).card)
        ≤ ∑ _d' ∈ Finset.Icc 1 D₀, D₀ := by
          refine Finset.sum_le_sum fun d' hd' => ?_
          have hle := (Finset.mem_Icc.mp hd').2
          have hcf := Finset.card_filter_le (Finset.range d') (fun k => Nat.Coprime k d')
          rw [Finset.card_range] at hcf; omega
      _ = D₀ ^ 2 := by simp [sq]
  have hoff_sum : (∑ x ∈ S.erase ⟨d₁', k₁'⟩,
        fejerKernel L_f ((k₁' : ℝ) / (d₁' : ℝ) - (x.2 : ℝ) / (x.1 : ℝ))) ≤
      (D₀ : ℝ) ^ 6 / (4 * (L_f : ℝ)) := by
    calc _ ≤ ∑ _x ∈ S.erase ⟨d₁', k₁'⟩, (D₀ : ℝ) ^ 4 / (4 * (L_f : ℝ)) := Finset.sum_le_sum hoff_term
      _ = ((S.erase ⟨d₁', k₁'⟩).card : ℝ) * ((D₀ : ℝ) ^ 4 / (4 * (L_f : ℝ))) := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((D₀ : ℝ) ^ 2) * ((D₀ : ℝ) ^ 4 / (4 * (L_f : ℝ))) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            exact_mod_cast (Finset.card_erase_le.trans hcard_S)
      _ = (D₀ : ℝ) ^ 6 / (4 * (L_f : ℝ)) := by ring
  linarith

/-- High-frequency part (`d / gcd(k, d) > D₀`) of the dual 2D lattice Jacobi operator norm bound.
Uses ONLY `fejer_l2_schur_2d`, `sum_fejerKernel_zmod_le`, `sum_fejerKernel_zmod_dyadic_le`, and
`parseval_jacobi_shift`. -/
theorem dual_jacobi_line_high_l2_le {L D T_τ D₀ : ℕ} (hD : 1 ≤ D) (hD₀ : 1 ≤ D₀)
    (c : ℕ → ℕ → ℂ) :
    let Dset := oddSqfDyadicDiv D T_τ
    let L_f := 2 * L + 2
    (∑ a ∈ Finset.Icc (-(L : ℤ)) (L : ℤ), ∑ b ∈ Finset.Icc (-(L : ℤ)) (L : ℤ),
      ‖∑ d ∈ Dset, ∑ k ∈ (Finset.range d).filter (fun k => D₀ < d / Nat.gcd k d),
          (1 / (d : ℂ)) * (∑ t ∈ Finset.range d,
            c d t * eExp (((k : ℤ) * (b - (t : ℤ) * a) : ℤ) / (d : ℝ))) * (jacobiSym a d : ℂ)‖ ^ 2) ≤
      4 * (T_τ : ℝ) * ((2 / (D₀ : ℝ)) * ((L_f : ℝ) + 12 * (D : ℝ)) ^ 2 +
          48 * (D : ℝ) * ((L_f : ℝ) + 12 * (D : ℝ))) *
        ∑ d ∈ Dset, ∑ t ∈ Finset.range d, ‖c d t‖ ^ 2 := by
  dsimp only
  set Dset := oddSqfDyadicDiv D T_τ
  set L_f := 2 * L + 2
  have hLf : 1 ≤ L_f := by omega
  have hD0_pos : (0 : ℝ) < (D₀ : ℝ) := by exact_mod_cast (by omega : 0 < D₀)
  set S := (Dset.sigma (fun d => (Finset.range d).filter (fun k => D₀ < d / Nat.gcd k d))).sigma
    (fun dk => Finset.range dk.1)
  let A : (Sigma fun dk : Sigma fun _ : ℕ => ℕ => ℕ) → ℂ := fun x =>
    let d := x.1.1; let k := x.1.2; let r := x.2
    (1 / ((d : ℂ) * gaussSumJacobi d)) *
      ∑ t ∈ Finset.range d, c d t * (jacobiSym (((r : ℤ) + (k : ℤ) * (t : ℤ))) d : ℂ)
  let θ : (Sigma fun dk : Sigma fun _ : ℕ => ℕ => ℕ) → ℝ := fun x => (x.2 : ℝ) / (x.1.1 : ℝ)
  let φ : (Sigma fun dk : Sigma fun _ : ℕ => ℕ => ℕ) → ℝ := fun x => (x.1.2 : ℝ) / (x.1.1 : ℝ)
  have hrew : ∀ a b : ℤ,
      (∑ d ∈ Dset, ∑ k ∈ (Finset.range d).filter (fun k => D₀ < d / Nat.gcd k d),
          (1 / (d : ℂ)) * (∑ t ∈ Finset.range d,
            c d t * eExp (((k : ℤ) * (b - (t : ℤ) * a) : ℤ) / (d : ℝ))) * (jacobiSym a d : ℂ)) =
      ∑ x ∈ S, A x * eExp ((a : ℝ) * θ x + (b : ℝ) * φ x) := by
    intro a b
    dsimp only [S]
    rw [Finset.sum_sigma, Finset.sum_sigma]
    refine Finset.sum_congr rfl fun d hd => ?_
    have hd_m := mem_oddSqf_iff.mp (Finset.mem_filter.mp hd).1
    have hd1 : 1 ≤ d := hd_m.1
    have hd_odd : Odd d := hd_m.2.2.1
    have hd_sqf : Squarefree d := hd_m.2.2.2
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [jacobiSym_eq_gaussSum_expansion hd1 hd_odd hd_sqf a]
    have hprod : (1 / (d : ℂ)) * (∑ t ∈ Finset.range d,
          c d t * eExp (((k : ℤ) * (b - (t : ℤ) * a) : ℤ) / (d : ℝ))) *
        ((1 / gaussSumJacobi d) * ∑ h ∈ Finset.range d,
          (jacobiSym (h : ℤ) d : ℂ) * eExp (((a * (h : ℤ) : ℤ) : ℝ) / (d : ℝ))) =
        (1 / ((d : ℂ) * gaussSumJacobi d)) * ∑ t ∈ Finset.range d, ∑ h ∈ Finset.range d,
          c d t * (jacobiSym (h : ℤ) d : ℂ) *
            eExp ((a : ℝ) * ((((h : ℤ) - (k : ℤ) * (t : ℤ) : ℤ) : ℝ) / (d : ℝ)) +
              (b : ℝ) * ((k : ℝ) / (d : ℝ))) := by
      have hmul := Finset.sum_mul_sum (Finset.range d) (Finset.range d)
        (fun t => c d t * eExp (((k : ℤ) * (b - (t : ℤ) * a) : ℤ) / (d : ℝ)))
        (fun h => (jacobiSym (h : ℤ) d : ℂ) * eExp (((a * (h : ℤ) : ℤ) : ℝ) / (d : ℝ)))
      calc _ = (1 / ((d : ℂ) * gaussSumJacobi d)) *
                ((∑ t ∈ Finset.range d, c d t * eExp (((k : ℤ) * (b - (t : ℤ) * a) : ℤ) / (d : ℝ))) *
                  (∑ h ∈ Finset.range d, (jacobiSym (h : ℤ) d : ℂ) * eExp (((a * (h : ℤ) : ℤ) : ℝ) / (d : ℝ)))) := by ring
        _ = (1 / ((d : ℂ) * gaussSumJacobi d)) * ∑ t ∈ Finset.range d, ∑ h ∈ Finset.range d,
              (c d t * eExp (((k : ℤ) * (b - (t : ℤ) * a) : ℤ) / (d : ℝ))) *
                ((jacobiSym (h : ℤ) d : ℂ) * eExp (((a * (h : ℤ) : ℤ) : ℝ) / (d : ℝ))) := by rw [hmul]
        _ = _ := by
            congr 1; refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun h _ => ?_
            have he : eExp (((k : ℤ) * (b - (t : ℤ) * a) : ℤ) / (d : ℝ)) *
                eExp (((a * (h : ℤ) : ℤ) : ℝ) / (d : ℝ)) =
                eExp ((a : ℝ) * ((((h : ℤ) - (k : ℤ) * (t : ℤ) : ℤ) : ℝ) / (d : ℝ)) +
                  (b : ℝ) * ((k : ℝ) / (d : ℝ))) := by
              rw [← eExp_add]; congr 1; push_cast; ring
            linear_combination c d t * (jacobiSym (h : ℤ) d : ℂ) * he
    rw [hprod]
    have hshift : ∀ t ∈ Finset.range d,
        (∑ h ∈ Finset.range d, c d t * (jacobiSym (h : ℤ) d : ℂ) *
          eExp ((a : ℝ) * ((((h : ℤ) - (k : ℤ) * (t : ℤ) : ℤ) : ℝ) / (d : ℝ)) +
            (b : ℝ) * ((k : ℝ) / (d : ℝ)))) =
        ∑ r ∈ Finset.range d, c d t * (jacobiSym ((r : ℤ) + (k : ℤ) * (t : ℤ)) d : ℂ) *
          eExp ((a : ℝ) * ((r : ℝ) / (d : ℝ)) + (b : ℝ) * ((k : ℝ) / (d : ℝ))) := by
      intro t _
      refine Finset.sum_bij (fun h _ => (((h : ℤ) - (k : ℤ) * (t : ℤ)) % (d : ℤ)).toNat)
        (fun h _ => Finset.mem_range.mpr (by
          have := Int.emod_lt_of_pos ((h : ℤ) - (k : ℤ) * (t : ℤ)) (by omega : (0 : ℤ) < d)
          have := Int.emod_nonneg ((h : ℤ) - (k : ℤ) * (t : ℤ)) (by omega : (d : ℤ) ≠ 0); omega))
        (fun h₁ hh₁ h₂ hh₂ heq => by
          have h1lt := Finset.mem_range.mp hh₁; have h2lt := Finset.mem_range.mp hh₂
          have h1 : ((((h₁ : ℤ) - (k : ℤ) * (t : ℤ)) % (d : ℤ)).toNat : ℤ) = ((h₁ : ℤ) - (k : ℤ) * (t : ℤ)) % (d : ℤ) :=
            Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))
          have h2 : ((((h₂ : ℤ) - (k : ℤ) * (t : ℤ)) % (d : ℤ)).toNat : ℤ) = ((h₂ : ℤ) - (k : ℤ) * (t : ℤ)) % (d : ℤ) :=
            Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))
          have hto : ((((h₁ : ℤ) - (k : ℤ) * (t : ℤ)) % (d : ℤ)).toNat : ℤ) =
              ((((h₂ : ℤ) - (k : ℤ) * (t : ℤ)) % (d : ℤ)).toNat : ℤ) := by exact_mod_cast heq
          have hz : ((h₁ : ℤ) - (k : ℤ) * (t : ℤ)) % (d : ℤ) = ((h₂ : ℤ) - (k : ℤ) * (t : ℤ)) % (d : ℤ) := by linarith
          have hdiff : ((h₁ : ℤ) - (h₂ : ℤ)) % (d : ℤ) = 0 := by
            have hsub : ((h₁ : ℤ) - (k : ℤ) * (t : ℤ)) - ((h₂ : ℤ) - (k : ℤ) * (t : ℤ)) = (h₁ : ℤ) - (h₂ : ℤ) := by ring
            rw [← hsub]; exact Int.emod_eq_emod_iff_emod_sub_eq_zero.mp hz
          rcases Int.dvd_of_emod_eq_zero hdiff with ⟨q, hq⟩
          have hq0 : q = 0 := by
            by_contra hqne
            have ha : (d : ℤ) ≤ |(h₁ : ℤ) - (h₂ : ℤ)| := by
              rw [hq, abs_mul, abs_of_nonneg (by positivity)]
              have := Int.one_le_abs hqne; nlinarith
            have hb : |(h₁ : ℤ) - (h₂ : ℤ)| < (d : ℤ) := by rw [abs_lt]; constructor <;> omega
            omega
          rw [hq0, mul_zero] at hq; omega)
        (fun r hr => by
          have hrlt := Finset.mem_range.mp hr
          refine ⟨(r + k * t) % d, Finset.mem_range.mpr (Nat.mod_lt _ (by omega)), ?_⟩
          have hdiv : (d : ℤ) ∣ ((((r + k * t) % d : ℕ) : ℤ) - (k : ℤ) * (t : ℤ) - (r : ℤ)) := by
            refine ⟨-(((r + k * t) / d : ℕ) : ℤ), ?_⟩
            have hZ : (d : ℤ) * (((r + k * t) / d : ℕ) : ℤ) + (((r + k * t) % d : ℕ) : ℤ) =
                (r : ℤ) + (k : ℤ) * (t : ℤ) := by exact_mod_cast Nat.div_add_mod (r + k * t) d
            linarith
          rcases hdiv with ⟨q, hq⟩
          have : (((r + k * t) % d : ℕ) : ℤ) - (k : ℤ) * (t : ℤ) = (r : ℤ) + (d : ℤ) * q := by linarith
          rw [this, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega), Int.toNat_natCast])
        (fun h _ => by
          set r := (((h : ℤ) - (k : ℤ) * (t : ℤ)) % (d : ℤ)).toNat
          have hto : (r : ℤ) = ((h : ℤ) - (k : ℤ) * (t : ℤ)) % (d : ℤ) :=
            Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))
          have hdiv : (d : ℤ) ∣ (((h : ℤ) - (k : ℤ) * (t : ℤ)) - (r : ℤ)) := by
            rw [hto]; refine ⟨((h : ℤ) - (k : ℤ) * (t : ℤ)) / (d : ℤ), ?_⟩
            have := Int.mul_ediv_add_emod ((h : ℤ) - (k : ℤ) * (t : ℤ)) (d : ℤ); linarith
          have hj : jacobiSym (h : ℤ) d = jacobiSym ((r : ℤ) + (k : ℤ) * (t : ℤ)) d := by
            apply jacobiSym.mod_left'
            rcases hdiv with ⟨q, hq⟩
            have : (h : ℤ) = ((r : ℤ) + (k : ℤ) * (t : ℤ)) + (d : ℤ) * q := by linarith
            rw [this, Int.add_mul_emod_self_left]
          have he : eExp ((a : ℝ) * ((((h : ℤ) - (k : ℤ) * (t : ℤ) : ℤ) : ℝ) / (d : ℝ)) +
                (b : ℝ) * ((k : ℝ) / (d : ℝ))) =
              eExp ((a : ℝ) * ((r : ℝ) / (d : ℝ)) + (b : ℝ) * ((k : ℝ) / (d : ℝ))) := by
            rcases hdiv with ⟨q, hq⟩
            have hdR : (d : ℝ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
            have hqR : (((h : ℤ) - (k : ℤ) * (t : ℤ) : ℤ) : ℝ) = (r : ℝ) + (d : ℝ) * (q : ℝ) := by
              have hZ : (h : ℤ) - (k : ℤ) * (t : ℤ) = (r : ℤ) + (d : ℤ) * q := by linarith
              exact_mod_cast hZ
            have harg : (a : ℝ) * ((((h : ℤ) - (k : ℤ) * (t : ℤ) : ℤ) : ℝ) / (d : ℝ)) +
                (b : ℝ) * ((k : ℝ) / (d : ℝ)) =
                ((a : ℝ) * ((r : ℝ) / (d : ℝ)) + (b : ℝ) * ((k : ℝ) / (d : ℝ))) + (((a * q : ℤ) : ℝ)) := by
              rw [hqR]; push_cast; field_simp [hdR]; ring
            rw [harg, eExp_add_int]
          rw [hj, he])
    rw [Finset.sum_congr rfl hshift, Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    dsimp only [A, θ, φ]
    rw [← Finset.sum_mul, mul_assoc]
  have hfejer := fejer_l2_schur_2d S A θ φ L
  have hLHS : (∑ a ∈ Finset.Icc (-(L : ℤ)) (L : ℤ), ∑ b ∈ Finset.Icc (-(L : ℤ)) (L : ℤ),
      ‖∑ d ∈ Dset, ∑ k ∈ (Finset.range d).filter (fun k => D₀ < d / Nat.gcd k d),
          (1 / (d : ℂ)) * (∑ t ∈ Finset.range d,
            c d t * eExp (((k : ℤ) * (b - (t : ℤ) * a) : ℤ) / (d : ℝ))) * (jacobiSym a d : ℂ)‖ ^ 2) ≤
      4 * ∑ x ∈ S, ‖A x‖ ^ 2 * ∑ y ∈ S, fejerKernel L_f (θ x - θ y) * fejerKernel L_f (φ x - φ y) := by
    calc _ = ∑ a ∈ Finset.Icc (-(L : ℤ)) (L : ℤ), ∑ b ∈ Finset.Icc (-(L : ℤ)) (L : ℤ),
              ‖∑ x ∈ S, A x * eExp ((a : ℝ) * θ x + (b : ℝ) * φ x)‖ ^ 2 := by
            refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by rw [hrew a b]
      _ ≤ _ := hfejer
  have hrow : ∀ x ∈ S,
      (∑ y ∈ S, fejerKernel L_f (θ x - θ y) * fejerKernel L_f (φ x - φ y)) ≤
        ((L_f : ℝ) + 12 * (D : ℝ)) *
          (2 * (Nat.gcd x.1.2 x.1.1 : ℝ) * ((L_f : ℝ) + 12 * (D : ℝ)) + 48 * (D : ℝ) ^ 2) := by
    intro x hx
    dsimp only [S] at hx
    rcases Finset.mem_sigma.mp hx with ⟨hx1, _⟩
    rcases Finset.mem_sigma.mp hx1 with ⟨hd1, hk1⟩
    have hd1_Ico : x.1.1 ∈ Finset.Ico D (2 * D) := by
      have h1 := (Finset.mem_filter.mp hd1).2.1
      have h2 := (mem_oddSqf_iff.mp (Finset.mem_filter.mp hd1).1).2.1
      exact Finset.mem_Ico.mpr ⟨h1, by omega⟩
    have hk1_lt : x.1.2 < x.1.1 := Finset.mem_range.mp (Finset.mem_filter.mp hk1).1
    have hk1_pos : 1 ≤ x.1.2 := by
      have hgt : D₀ < x.1.1 / Nat.gcd x.1.2 x.1.1 := (Finset.mem_filter.mp hk1).2
      by_contra h0; have : x.1.2 = 0 := by omega
      rw [this, Nat.gcd_zero_left, Nat.div_self (by have := (Finset.mem_Ico.mp hd1_Ico).1; omega)] at hgt
      omega
    have hDset_sub : Dset ⊆ Finset.Ico D (2 * D) := fun d hd => by
      have h1 := (Finset.mem_filter.mp hd).2.1
      have h2 := (mem_oddSqf_iff.mp (Finset.mem_filter.mp hd).1).2.1
      exact Finset.mem_Ico.mpr ⟨h1, by omega⟩
    dsimp only [S]
    rw [Finset.sum_sigma, Finset.sum_sigma]
    calc (∑ d₂ ∈ Dset, ∑ k₂ ∈ (Finset.range d₂).filter (fun k => D₀ < d₂ / Nat.gcd k d₂),
            ∑ r₂ ∈ Finset.range d₂, fejerKernel L_f (θ x - (r₂ : ℝ) / (d₂ : ℝ)) * fejerKernel L_f (φ x - (k₂ : ℝ) / (d₂ : ℝ)))
        ≤ ∑ d₂ ∈ Dset, ∑ k₂ ∈ (Finset.range d₂).filter (fun k => D₀ < d₂ / Nat.gcd k d₂),
            ((L_f : ℝ) + 12 * (D : ℝ)) * fejerKernel L_f (φ x - (k₂ : ℝ) / (d₂ : ℝ)) := by
          refine Finset.sum_le_sum fun d₂ hd₂ => Finset.sum_le_sum fun k₂ _ => ?_
          rw [← Finset.sum_mul]
          refine mul_le_mul_of_nonneg_right ?_ (fejerKernel_nonneg _ _)
          have hI := Finset.mem_Ico.mp (hDset_sub hd₂)
          have h1 := sum_fejerKernel_zmod_le hLf (by omega : 1 ≤ d₂) (θ x)
          have hd2R : (d₂ : ℝ) ≤ 2 * (D : ℝ) := by exact_mod_cast hI.2.le
          linarith
      _ ≤ ∑ d₂ ∈ Finset.Ico D (2 * D), ∑ k₂ ∈ Finset.range d₂,
            ((L_f : ℝ) + 12 * (D : ℝ)) * fejerKernel L_f (φ x - (k₂ : ℝ) / (d₂ : ℝ)) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg hDset_sub
            (fun d₂ _ _ => Finset.sum_nonneg fun _ _ => mul_nonneg (by positivity) (fejerKernel_nonneg _ _))
            |>.trans' (Finset.sum_le_sum fun d₂ _ =>
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                (fun _ _ _ => mul_nonneg (by positivity) (fejerKernel_nonneg _ _)))
      _ = ((L_f : ℝ) + 12 * (D : ℝ)) * ∑ d₂ ∈ Finset.Ico D (2 * D), ∑ k₂ ∈ Finset.range d₂,
            fejerKernel L_f ((x.1.2 : ℝ) / (x.1.1 : ℝ) - (k₂ : ℝ) / (d₂ : ℝ)) := by
          simp_rw [← Finset.mul_sum]; rfl
      _ ≤ _ := mul_le_mul_of_nonneg_left
            (sum_fejerKernel_zmod_dyadic_le hLf hD hd1_Ico hk1_pos hk1_lt) (by positivity)
  refine hLHS.trans ?_
  have hstep3 : (∑ x ∈ S, ‖A x‖ ^ 2 * ∑ y ∈ S, fejerKernel L_f (θ x - θ y) * fejerKernel L_f (φ x - φ y)) ≤
      (T_τ : ℝ) * ((2 / (D₀ : ℝ)) * ((L_f : ℝ) + 12 * (D : ℝ)) ^ 2 +
          48 * (D : ℝ) * ((L_f : ℝ) + 12 * (D : ℝ))) *
        ∑ d ∈ Dset, ∑ t ∈ Finset.range d, ‖c d t‖ ^ 2 := by
    calc _ ≤ ∑ x ∈ S, ‖A x‖ ^ 2 * (((L_f : ℝ) + 12 * (D : ℝ)) *
              (2 * (Nat.gcd x.1.2 x.1.1 : ℝ) * ((L_f : ℝ) + 12 * (D : ℝ)) + 48 * (D : ℝ) ^ 2)) :=
            Finset.sum_le_sum fun x hx => mul_le_mul_of_nonneg_left (hrow x hx) (sq_nonneg _)
      _ = ∑ d ∈ Dset, ∑ k ∈ (Finset.range d).filter (fun k => D₀ < d / Nat.gcd k d),
            (((L_f : ℝ) + 12 * (D : ℝ)) *
              (2 * (Nat.gcd k d : ℝ) * ((L_f : ℝ) + 12 * (D : ℝ)) + 48 * (D : ℝ) ^ 2)) *
              ∑ r ∈ Finset.range d, ‖A ⟨⟨d, k⟩, r⟩‖ ^ 2 := by
            dsimp only [S]
            rw [Finset.sum_sigma, Finset.sum_sigma]
            refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun k _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun r _ => by ring
      _ ≤ ∑ d ∈ Dset,
            ((T_τ : ℝ) * ((2 / (D₀ : ℝ)) * ((L_f : ℝ) + 12 * (D : ℝ)) ^ 2 +
              48 * (D : ℝ) * ((L_f : ℝ) + 12 * (D : ℝ)))) *
            ∑ t ∈ Finset.range d, ‖c d t‖ ^ 2 := by
          refine Finset.sum_le_sum fun d hd => ?_
          have hd_m := mem_oddSqf_iff.mp (Finset.mem_filter.mp hd).1
          have hd1 : 1 ≤ d := hd_m.1
          have hd_odd : Odd d := hd_m.2.2.1
          have hd_sqf : Squarefree d := hd_m.2.2.2
          have hd_lo : D ≤ d := (Finset.mem_filter.mp hd).2.1
          have hd_hi : d < 2 * D := by have := hd_m.2.1; omega
          have hd_tau : (Nat.divisors d).card ≤ T_τ := (Finset.mem_filter.mp hd).2.2
          have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
          have hτ_sq : ‖gaussSumJacobi d‖ ^ 2 = (d : ℝ) := norm_sq_gaussSumJacobi hd1 hd_odd hd_sqf
          have hpars : ∀ k ∈ (Finset.range d).filter (fun k => D₀ < d / Nat.gcd k d),
              (∑ r ∈ Finset.range d, ‖A ⟨⟨d, k⟩, r⟩‖ ^ 2) ≤
                ((Nat.gcd k d : ℝ) / (d : ℝ) ^ 2) * ∑ t ∈ Finset.range d, ‖c d t‖ ^ 2 := by
            intro k _
            have h1 : ∀ r ∈ Finset.range d,
                ‖A ⟨⟨d, k⟩, r⟩‖ ^ 2 = (1 / ((d : ℝ) ^ 3)) *
                  ‖∑ t ∈ Finset.range d, c d t * (jacobiSym ((r + k * t : ℕ) : ℤ) d : ℂ)‖ ^ 2 := by
              intro r _
              dsimp only [A]
              rw [norm_mul, norm_div, norm_one, norm_mul, Complex.norm_natCast, mul_pow, one_div,
                inv_pow, mul_pow, hτ_sq, one_div]
              have hcube : (d : ℝ) ^ 2 * (d : ℝ) = (d : ℝ) ^ 3 := by ring
              have hs : (∑ t ∈ Finset.range d, c d t * (jacobiSym ((r : ℤ) + (k : ℤ) * (t : ℤ)) d : ℂ)) =
                  ∑ t ∈ Finset.range d, c d t * (jacobiSym ((r + k * t : ℕ) : ℤ) d : ℂ) :=
                Finset.sum_congr rfl fun t _ => by push_cast; rfl
              rw [hcube, hs]
            rw [Finset.sum_congr rfl h1, ← Finset.mul_sum]
            have hp := parseval_jacobi_shift hd1 hd_odd hd_sqf k (c d)
            have hmul_div : (1 / ((d : ℝ) ^ 3)) * ((d : ℝ) * (Nat.gcd k d : ℝ) * ∑ t ∈ Finset.range d, ‖c d t‖ ^ 2) =
                ((Nat.gcd k d : ℝ) / (d : ℝ) ^ 2) * ∑ t ∈ Finset.range d, ‖c d t‖ ^ 2 := by
              field_simp [hd_pos.ne']
            calc (1 / (d : ℝ) ^ 3) * ∑ r ∈ Finset.range d, ‖∑ t ∈ Finset.range d, c d t * (jacobiSym ((r + k * t : ℕ) : ℤ) d : ℂ)‖ ^ 2
                ≤ (1 / (d : ℝ) ^ 3) * ((d : ℝ) * (Nat.gcd k d : ℝ) * ∑ t ∈ Finset.range d, ‖c d t‖ ^ 2) :=
                  mul_le_mul_of_nonneg_left hp (by positivity)
              _ = ((Nat.gcd k d : ℝ) / (d : ℝ) ^ 2) * ∑ t ∈ Finset.range d, ‖c d t‖ ^ 2 := hmul_div
          have hper_d : (∑ k ∈ (Finset.range d).filter (fun k => D₀ < d / Nat.gcd k d),
                (((L_f : ℝ) + 12 * (D : ℝ)) *
                  (2 * (Nat.gcd k d : ℝ) * ((L_f : ℝ) + 12 * (D : ℝ)) + 48 * (D : ℝ) ^ 2)) *
                ((Nat.gcd k d : ℝ) / (d : ℝ) ^ 2)) ≤
              (T_τ : ℝ) * ((2 / (D₀ : ℝ)) * ((L_f : ℝ) + 12 * (D : ℝ)) ^ 2 +
                48 * (D : ℝ) * ((L_f : ℝ) + 12 * (D : ℝ))) := by
            set Kset := (Finset.range d).filter (fun k => D₀ < d / Nat.gcd k d)
            rw [← Finset.sum_fiberwise_of_maps_to (g := fun k => Nat.gcd k d) (t := Nat.divisors d)
              (fun k _ => Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right k d, by omega⟩)]
            calc _ ≤ ∑ _g ∈ Nat.divisors d,
                    ((2 / (D₀ : ℝ)) * ((L_f : ℝ) + 12 * (D : ℝ)) ^ 2 +
                      48 * (D : ℝ) * ((L_f : ℝ) + 12 * (D : ℝ))) := by
                  refine Finset.sum_le_sum fun g hg => ?_
                  set Fg := Kset.filter (fun k => Nat.gcd k d = g)
                  by_cases hFg : Fg = ∅
                  · rw [hFg, Finset.sum_empty]; positivity
                  · obtain ⟨k₀, hk₀⟩ := Finset.nonempty_iff_ne_empty.mpr hFg
                    have hg_eq : Nat.gcd k₀ d = g := (Finset.mem_filter.mp hk₀).2
                    have hD0_lt : D₀ < d / g := by
                      rw [← hg_eq]; exact (Finset.mem_filter.mp (Finset.mem_filter.mp hk₀).1).2
                    have hg_dvd : g ∣ d := (Nat.mem_divisors.mp hg).1
                    have hg_pos : 1 ≤ g := Nat.pos_of_dvd_of_pos hg_dvd (by omega)
                    have hcard_Fg : Fg.card ≤ d / g := by
                      have hsub : Fg ⊆ (Finset.range (d / g)).image (fun m => m * g) := by
                        intro k hk
                        have hk_lt : k < d := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hk).1).1
                        have hgk : g ∣ k := (Finset.mem_filter.mp hk).2 ▸ Nat.gcd_dvd_left k d
                        have hm_lt : k / g < d / g := by
                          have h1 : (k / g) * g < (d / g) * g := by
                            rw [Nat.div_mul_cancel hgk, Nat.div_mul_cancel hg_dvd]; exact hk_lt
                          exact Nat.lt_of_mul_lt_mul_right h1
                        exact Finset.mem_image.mpr ⟨k / g, Finset.mem_range.mpr hm_lt, Nat.div_mul_cancel hgk⟩
                      exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp))
                    have hconst : (∑ k ∈ Fg, (((L_f : ℝ) + 12 * (D : ℝ)) *
                          (2 * (Nat.gcd k d : ℝ) * ((L_f : ℝ) + 12 * (D : ℝ)) + 48 * (D : ℝ) ^ 2)) *
                          ((Nat.gcd k d : ℝ) / (d : ℝ) ^ 2)) =
                        (Fg.card : ℝ) * ((((L_f : ℝ) + 12 * (D : ℝ)) *
                          (2 * (g : ℝ) * ((L_f : ℝ) + 12 * (D : ℝ)) + 48 * (D : ℝ) ^ 2)) *
                          ((g : ℝ) / (d : ℝ) ^ 2)) := by
                      rw [Finset.sum_congr rfl (fun k hk => by rw [(Finset.mem_filter.mp hk).2]),
                        Finset.sum_const, nsmul_eq_mul]
                    rw [hconst]
                    have hcard_g : (Fg.card : ℝ) * (g : ℝ) ≤ (d : ℝ) := by
                      have : Fg.card * g ≤ d := by
                        calc Fg.card * g ≤ (d / g) * g := Nat.mul_le_mul_right g hcard_Fg
                          _ = d := Nat.div_mul_cancel hg_dvd
                      exact_mod_cast this
                    have hg_le : (g : ℝ) ≤ (d : ℝ) / (D₀ : ℝ) := by
                      rw [le_div_iff₀ hD0_pos]
                      have : g * D₀ ≤ d := by
                        calc g * D₀ ≤ g * (d / g) := Nat.mul_le_mul_left g hD0_lt.le
                          _ = d := Nat.mul_div_cancel' hg_dvd
                      exact_mod_cast this
                    have hd_ge_D : (D : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd_lo
                    calc (Fg.card : ℝ) * ((((L_f : ℝ) + 12 * (D : ℝ)) *
                            (2 * (g : ℝ) * ((L_f : ℝ) + 12 * (D : ℝ)) + 48 * (D : ℝ) ^ 2)) *
                            ((g : ℝ) / (d : ℝ) ^ 2))
                        = ((Fg.card : ℝ) * (g : ℝ)) * ((((L_f : ℝ) + 12 * (D : ℝ)) *
                            (2 * (g : ℝ) * ((L_f : ℝ) + 12 * (D : ℝ)) + 48 * (D : ℝ) ^ 2)) / (d : ℝ) ^ 2) := by ring
                      _ ≤ (d : ℝ) * ((((L_f : ℝ) + 12 * (D : ℝ)) *
                            (2 * ((d : ℝ) / (D₀ : ℝ)) * ((L_f : ℝ) + 12 * (D : ℝ)) + 48 * (D : ℝ) ^ 2)) / (d : ℝ) ^ 2) := by
                          gcongr
                      _ = (2 / (D₀ : ℝ)) * ((L_f : ℝ) + 12 * (D : ℝ)) ^ 2 +
                            48 * ((D : ℝ) / (d : ℝ)) * (D : ℝ) * ((L_f : ℝ) + 12 * (D : ℝ)) := by
                          field_simp [hd_pos.ne', hD0_pos.ne']
                      _ ≤ (2 / (D₀ : ℝ)) * ((L_f : ℝ) + 12 * (D : ℝ)) ^ 2 +
                            48 * 1 * (D : ℝ) * ((L_f : ℝ) + 12 * (D : ℝ)) := by
                          have hDd : (D : ℝ) / (d : ℝ) ≤ 1 := (div_le_one hd_pos).mpr hd_ge_D
                          gcongr
                      _ = _ := by ring
              _ = ((Nat.divisors d).card : ℝ) * ((2 / (D₀ : ℝ)) * ((L_f : ℝ) + 12 * (D : ℝ)) ^ 2 +
                    48 * (D : ℝ) * ((L_f : ℝ) + 12 * (D : ℝ))) := by
                  rw [Finset.sum_const, nsmul_eq_mul]
              _ ≤ (T_τ : ℝ) * ((2 / (D₀ : ℝ)) * ((L_f : ℝ) + 12 * (D : ℝ)) ^ 2 +
                    48 * (D : ℝ) * ((L_f : ℝ) + 12 * (D : ℝ))) :=
                  mul_le_mul_of_nonneg_right (by exact_mod_cast hd_tau) (by positivity)
          calc (∑ k ∈ (Finset.range d).filter (fun k => D₀ < d / Nat.gcd k d),
                (((L_f : ℝ) + 12 * (D : ℝ)) *
                  (2 * (Nat.gcd k d : ℝ) * ((L_f : ℝ) + 12 * (D : ℝ)) + 48 * (D : ℝ) ^ 2)) *
                ∑ r ∈ Finset.range d, ‖A ⟨⟨d, k⟩, r⟩‖ ^ 2)
              ≤ ∑ k ∈ (Finset.range d).filter (fun k => D₀ < d / Nat.gcd k d),
                  ((((L_f : ℝ) + 12 * (D : ℝ)) *
                    (2 * (Nat.gcd k d : ℝ) * ((L_f : ℝ) + 12 * (D : ℝ)) + 48 * (D : ℝ) ^ 2)) *
                    ((Nat.gcd k d : ℝ) / (d : ℝ) ^ 2)) * ∑ t ∈ Finset.range d, ‖c d t‖ ^ 2 := by
                refine Finset.sum_le_sum fun k hk => ?_
                have h1 := hpars k hk
                have hnn : 0 ≤ (((L_f : ℝ) + 12 * (D : ℝ)) *
                    (2 * (Nat.gcd k d : ℝ) * ((L_f : ℝ) + 12 * (D : ℝ)) + 48 * (D : ℝ) ^ 2)) := by positivity
                calc _ ≤ (((L_f : ℝ) + 12 * (D : ℝ)) *
                        (2 * (Nat.gcd k d : ℝ) * ((L_f : ℝ) + 12 * (D : ℝ)) + 48 * (D : ℝ) ^ 2)) *
                        (((Nat.gcd k d : ℝ) / (d : ℝ) ^ 2) * ∑ t ∈ Finset.range d, ‖c d t‖ ^ 2) :=
                      mul_le_mul_of_nonneg_left h1 hnn
                  _ = _ := by ring
            _ = (∑ k ∈ (Finset.range d).filter (fun k => D₀ < d / Nat.gcd k d),
                  (((L_f : ℝ) + 12 * (D : ℝ)) *
                    (2 * (Nat.gcd k d : ℝ) * ((L_f : ℝ) + 12 * (D : ℝ)) + 48 * (D : ℝ) ^ 2)) *
                    ((Nat.gcd k d : ℝ) / (d : ℝ) ^ 2)) * ∑ t ∈ Finset.range d, ‖c d t‖ ^ 2 :=
                (Finset.sum_mul _ _ _).symm
            _ ≤ _ := mul_le_mul_of_nonneg_right hper_d (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      _ = _ := (Finset.mul_sum _ _ _).symm
  linarith

set_option maxHeartbeats 600000 in
private lemma eExp_div_mod_congr_dual {d : ℕ} (hd : d ≠ 0) {u v : ℤ} (h : (d : ℤ) ∣ (u - v)) :
    eExp ((u : ℝ) / (d : ℝ)) = eExp ((v : ℝ) / (d : ℝ)) := by
  rcases h with ⟨k, hk⟩
  have hdR : (d : ℝ) ≠ 0 := by exact_mod_cast hd
  have hdiff : (u : ℝ) / (d : ℝ) = (v : ℝ) / (d : ℝ) + (k : ℝ) := by
    have hR : (u : ℝ) - (v : ℝ) = (d : ℝ) * (k : ℝ) := by exact_mod_cast hk
    field_simp [hdR]; linarith
  rw [hdiff, eExp_add, eExp_int, mul_one]

private noncomputable def dualLowCoeff (D T_τ : ℕ) (c : ℕ → ℕ → ℂ) (a : ℤ) (x : Sigma fun _ : ℕ => ℕ) : ℂ :=
  let Dset := oddSqfDyadicDiv D T_τ
  let d' := x.1; let k' := x.2
  (jacobiSym a d' : ℂ) * ∑ t₀ ∈ Finset.range d',
    eExp (-(((k' : ℤ) * (t₀ : ℤ) * a : ℤ) : ℝ) / (d' : ℝ)) *
    ∑ g ∈ oddSqf (2 * D / d'),
      (if g * d' ∈ Dset ∧ Nat.Coprime g d' then
        (1 / ((g * d' : ℕ) : ℂ)) * ∑ t ∈ (Finset.range (g * d')).filter (fun t => t % d' = t₀),
          c (g * d') t
      else 0) * (jacobiSym a g : ℂ)

private lemma dual_jacobi_line_low_rewrite (D T_τ D₀ : ℕ) (c : ℕ → ℕ → ℂ) (a b : ℤ) :
    let Dset := oddSqfDyadicDiv D T_τ
    let R := (Finset.Icc 1 D₀).sigma (fun d' => (Finset.range d').filter (fun k' => Nat.Coprime k' d'))
    (∑ d ∈ Dset, ∑ k ∈ (Finset.range d).filter (fun k => d / Nat.gcd k d ≤ D₀),
        (1 / (d : ℂ)) * (∑ t ∈ Finset.range d,
          c d t * eExp (((k : ℤ) * (b - (t : ℤ) * a) : ℤ) / (d : ℝ))) * (jacobiSym a d : ℂ)) =
    ∑ x ∈ R, dualLowCoeff D T_τ c a x * eExp ((b : ℝ) * ((x.2 : ℝ) / (x.1 : ℝ))) := by
  dsimp only
  set Dset := oddSqfDyadicDiv D T_τ
  set R := (Finset.Icc 1 D₀).sigma (fun d' => (Finset.range d').filter (fun k' => Nat.Coprime k' d'))
  set P_dk := Dset.sigma (fun d => (Finset.range d).filter (fun k => d / Nat.gcd k d ≤ D₀))
  have hsig : (∑ d ∈ Dset, ∑ k ∈ (Finset.range d).filter (fun k => d / Nat.gcd k d ≤ D₀),
        (1 / (d : ℂ)) * (∑ t ∈ Finset.range d,
          c d t * eExp (((k : ℤ) * (b - (t : ℤ) * a) : ℤ) / (d : ℝ))) * (jacobiSym a d : ℂ)) =
      ∑ p ∈ P_dk, (1 / (p.1 : ℂ)) * (∑ t ∈ Finset.range p.1,
          c p.1 t * eExp (((p.2 : ℤ) * (b - (t : ℤ) * a) : ℤ) / (p.1 : ℝ))) * (jacobiSym a p.1 : ℂ) := by
    dsimp only [P_dk]; rw [Finset.sum_sigma]
  rw [hsig]
  rw [← Finset.sum_fiberwise_of_maps_to
    (g := fun p : Sigma (fun _ : ℕ => ℕ) => (⟨p.1 / Nat.gcd p.2 p.1, p.2 / Nat.gcd p.2 p.1⟩ : Sigma fun _ : ℕ => ℕ))
    (t := R) (fun p hp => by
      rcases Finset.mem_sigma.mp hp with ⟨hd, hk⟩
      have hd1 : 1 ≤ p.1 := (mem_oddSqf_iff.mp (Finset.mem_filter.mp hd).1).1
      have hk_lt : p.2 < p.1 := Finset.mem_range.mp (Finset.mem_filter.mp hk).1
      have hle : p.1 / Nat.gcd p.2 p.1 ≤ D₀ := (Finset.mem_filter.mp hk).2
      set g := Nat.gcd p.2 p.1
      have hg_pos : 1 ≤ g := Nat.gcd_pos_of_pos_right p.2 (by omega)
      have hd'_pos : 1 ≤ p.1 / g := Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.gcd_dvd_right p.2 p.1)) (by omega)
      have hk'_lt : p.2 / g < p.1 / g := by
        have h1 : (p.2 / g) * g < (p.1 / g) * g := by
          rw [Nat.div_mul_cancel (Nat.gcd_dvd_left p.2 p.1), Nat.div_mul_cancel (Nat.gcd_dvd_right p.2 p.1)]
          exact hk_lt
        exact Nat.lt_of_mul_lt_mul_right h1
      have hcop : Nat.Coprime (p.2 / g) (p.1 / g) := by
        have h1 : g * Nat.gcd (p.2 / g) (p.1 / g) = g * 1 := by
          rw [← Nat.gcd_mul_left, Nat.mul_div_cancel' (Nat.gcd_dvd_left p.2 p.1),
            Nat.mul_div_cancel' (Nat.gcd_dvd_right p.2 p.1), mul_one]
        exact Nat.eq_of_mul_eq_mul_left (by omega) h1
      exact Finset.mem_sigma.mpr ⟨Finset.mem_Icc.mpr ⟨hd'_pos, hle⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk'_lt, hcop⟩⟩)]
  refine Finset.sum_congr rfl fun x hx => ?_
  rcases Finset.mem_sigma.mp hx with ⟨hd'_mem, hk'_mem⟩
  have hd'_pos : 1 ≤ x.1 := (Finset.mem_Icc.mp hd'_mem).1
  have hd'_le : x.1 ≤ D₀ := (Finset.mem_Icc.mp hd'_mem).2
  have hk'_lt : x.2 < x.1 := Finset.mem_range.mp (Finset.mem_filter.mp hk'_mem).1
  have hcop_x : Nat.Coprime x.2 x.1 := (Finset.mem_filter.mp hk'_mem).2
  set G_x := (oddSqf (2 * D / x.1)).filter (fun g => g * x.1 ∈ Dset ∧ Nat.Coprime g x.1)
  have hfib_eq : (∑ p ∈ P_dk.filter (fun p =>
        (⟨p.1 / Nat.gcd p.2 p.1, p.2 / Nat.gcd p.2 p.1⟩ : Sigma fun _ : ℕ => ℕ) = x),
        (1 / (p.1 : ℂ)) * (∑ t ∈ Finset.range p.1,
          c p.1 t * eExp (((p.2 : ℤ) * (b - (t : ℤ) * a) : ℤ) / (p.1 : ℝ))) * (jacobiSym a p.1 : ℂ)) =
      ∑ g ∈ G_x, (1 / ((g * x.1 : ℕ) : ℂ)) * (∑ t ∈ Finset.range (g * x.1),
          c (g * x.1) t * eExp (((x.2 : ℤ) * (b - (t : ℤ) * a) : ℤ) / (x.1 : ℝ))) *
        ((jacobiSym a x.1 : ℂ) * (jacobiSym a g : ℂ)) := by
    refine Finset.sum_bij (fun p _ => Nat.gcd p.2 p.1)
      (fun p hp => by
        rcases Finset.mem_filter.mp hp with ⟨hpP, hpx⟩
        rcases Finset.mem_sigma.mp hpP with ⟨hd, _⟩
        have hd_m := mem_oddSqf_iff.mp (Finset.mem_filter.mp hd).1
        set g := Nat.gcd p.2 p.1
        have h1 : p.1 / g = x.1 := congrArg Sigma.fst hpx
        have hmul : g * x.1 = p.1 := by rw [← h1]; exact Nat.mul_div_cancel' (Nat.gcd_dvd_right p.2 p.1)
        have hg_dvd : g ∣ p.1 := ⟨x.1, hmul.symm⟩
        have hg_pos : 1 ≤ g := Nat.pos_of_dvd_of_pos hg_dvd (by omega)
        have hg_le : g ≤ 2 * D / x.1 := by
          refine (Nat.le_div_iff_mul_le (by omega)).mpr ?_
          rw [hmul]; have := hd_m.2.1; omega
        have hg_odd : Odd g := hd_m.2.2.1.of_dvd_nat hg_dvd
        have hg_sqf : Squarefree g := hd_m.2.2.2.squarefree_of_dvd hg_dvd
        have hcop_gx : Nat.Coprime g x.1 := by
          have hsq := hd_m.2.2.2
          rw [← hmul] at hsq
          exact Nat.coprime_of_squarefree_mul hsq
        exact Finset.mem_filter.mpr ⟨mem_oddSqf_iff.mpr ⟨hg_pos, hg_le, hg_odd, hg_sqf⟩, hmul.symm ▸ hd, hcop_gx⟩)
      (fun p₁ hp₁ p₂ hp₂ heq => by
        have hpx₁ := (Finset.mem_filter.mp hp₁).2
        have hpx₂ := (Finset.mem_filter.mp hp₂).2
        have h1_1 : p₁.1 / Nat.gcd p₁.2 p₁.1 = x.1 := congrArg Sigma.fst hpx₁
        have h2_1 : p₁.2 / Nat.gcd p₁.2 p₁.1 = x.2 := congrArg Sigma.snd hpx₁
        have h1_2 : p₂.1 / Nat.gcd p₂.2 p₂.1 = x.1 := congrArg Sigma.fst hpx₂
        have h2_2 : p₂.2 / Nat.gcd p₂.2 p₂.1 = x.2 := congrArg Sigma.snd hpx₂
        have hp1_eq : p₁.1 = p₂.1 := by
          calc p₁.1 = Nat.gcd p₁.2 p₁.1 * (p₁.1 / Nat.gcd p₁.2 p₁.1) := (Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)).symm
            _ = Nat.gcd p₂.2 p₂.1 * (p₂.1 / Nat.gcd p₂.2 p₂.1) := by rw [h1_1, h1_2, heq]
            _ = p₂.1 := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
        have hp2_eq : p₁.2 = p₂.2 := by
          calc p₁.2 = Nat.gcd p₁.2 p₁.1 * (p₁.2 / Nat.gcd p₁.2 p₁.1) := (Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)).symm
            _ = Nat.gcd p₂.2 p₂.1 * (p₂.2 / Nat.gcd p₂.2 p₂.1) := by rw [h2_1, h2_2, heq]
            _ = p₂.2 := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
        rcases p₁ with ⟨d₁, k₁⟩; rcases p₂ with ⟨d₂, k₂⟩
        dsimp only at hp1_eq hp2_eq; subst hp1_eq; subst hp2_eq; rfl)
      (fun g hg => by
        rcases Finset.mem_filter.mp hg with ⟨hg_sqf, hgd, hcop_gx⟩
        have hg1 : 1 ≤ g := (mem_oddSqf_iff.mp hg_sqf).1
        have hgcd_eq : Nat.gcd (g * x.2) (g * x.1) = g := by
          rw [Nat.gcd_mul_left, hcop_x.gcd_eq_one, mul_one]
        refine ⟨⟨g * x.1, g * x.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_sigma.mpr ⟨hgd,
          Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mul_lt_mul_of_pos_left hk'_lt (by omega)), by
            rw [hgcd_eq, Nat.mul_div_cancel_left _ (by omega)]; exact hd'_le⟩⟩, ?_⟩, hgcd_eq⟩
        rcases x with ⟨xd, xk⟩
        dsimp only at hgcd_eq ⊢
        rw [hgcd_eq, Nat.mul_div_cancel_left _ (by omega), Nat.mul_div_cancel_left _ (by omega)])
      (fun p hp => by
        rcases p with ⟨d, k⟩
        rcases Finset.mem_filter.mp hp with ⟨hpP, hpx⟩
        have hd_m := mem_oddSqf_iff.mp (Finset.mem_filter.mp (Finset.mem_sigma.mp hpP).1).1
        have hd1 : 1 ≤ d := hd_m.1
        have h1 : d / Nat.gcd k d = x.1 := congrArg Sigma.fst hpx
        have h2 : k / Nat.gcd k d = x.2 := congrArg Sigma.snd hpx
        have hdv1 : Nat.gcd k d ∣ d := Nat.gcd_dvd_right k d
        have hdv2 : Nat.gcd k d ∣ k := Nat.gcd_dvd_left k d
        have hg_pos : 1 ≤ Nat.gcd k d := Nat.gcd_pos_of_pos_right k (by omega)
        set g := Nat.gcd k d
        have hp1 : d = g * x.1 := by rw [← h1]; exact (Nat.mul_div_cancel' hdv1).symm
        have hp2 : k = g * x.2 := by rw [← h2]; exact (Nat.mul_div_cancel' hdv2).symm
        have hgR : (g : ℝ) ≠ 0 := by exact_mod_cast (by omega : g ≠ 0)
        have hxR : (x.1 : ℝ) ≠ 0 := by exact_mod_cast (by omega : x.1 ≠ 0)
        have hsum_eq : (∑ t ∈ Finset.range d,
              c d t * eExp (((k : ℤ) * (b - (t : ℤ) * a) : ℤ) / (d : ℝ))) =
            ∑ t ∈ Finset.range (g * x.1),
              c (g * x.1) t * eExp (((x.2 : ℤ) * (b - (t : ℤ) * a) : ℤ) / (x.1 : ℝ)) := by
          rw [hp1, hp2]
          refine Finset.sum_congr rfl fun t _ => ?_
          congr 1; congr 1
          have hnum : ((((g * x.2 : ℕ) : ℤ) * (b - (t : ℤ) * a) : ℤ) : ℝ) =
              (g : ℝ) * (((x.2 : ℤ) * (b - (t : ℤ) * a) : ℤ) : ℝ) := by push_cast; ring
          have hden : ((g * x.1 : ℕ) : ℝ) = (g : ℝ) * (x.1 : ℝ) := by push_cast; ring
          rw [hnum, hden, mul_div_mul_left _ _ hgR]
        have hjac_eq : (jacobiSym a d : ℂ) = (jacobiSym a x.1 : ℂ) * (jacobiSym a g : ℂ) := by
          rw [hp1, jacobiSym.mul_right' a (by omega) (by omega), Int.cast_mul, mul_comm]
        change (1 / (d : ℂ)) * (∑ t ∈ Finset.range d,
            c d t * eExp (((k : ℤ) * (b - (t : ℤ) * a) : ℤ) / (d : ℝ))) * (jacobiSym a d : ℂ) =
          (1 / ((g * x.1 : ℕ) : ℂ)) * (∑ t ∈ Finset.range (g * x.1),
            c (g * x.1) t * eExp (((x.2 : ℤ) * (b - (t : ℤ) * a) : ℤ) / (x.1 : ℝ))) *
          ((jacobiSym a x.1 : ℂ) * (jacobiSym a g : ℂ))
        rw [hsum_eq, hjac_eq, hp1])
  rw [hfib_eq]
  have hRHS_expand : dualLowCoeff D T_τ c a x * eExp ((b : ℝ) * ((x.2 : ℝ) / (x.1 : ℝ))) =
      ∑ t₀ ∈ Finset.range x.1,
        (jacobiSym a x.1 : ℂ) *
          (eExp (-(((x.2 : ℤ) * (t₀ : ℤ) * a : ℤ) : ℝ) / (x.1 : ℝ)) *
            ∑ g ∈ oddSqf (2 * D / x.1),
              (if g * x.1 ∈ Dset ∧ Nat.Coprime g x.1 then
                (1 / ((g * x.1 : ℕ) : ℂ)) * ∑ t ∈ (Finset.range (g * x.1)).filter (fun t => t % x.1 = t₀),
                  c (g * x.1) t
              else 0) * (jacobiSym a g : ℂ)) * eExp ((b : ℝ) * ((x.2 : ℝ) / (x.1 : ℝ))) := by
    unfold dualLowCoeff
    dsimp only
    rw [Finset.mul_sum, Finset.sum_mul]
  rw [hRHS_expand]
  have hRHS_rew : (∑ t₀ ∈ Finset.range x.1,
        (jacobiSym a x.1 : ℂ) *
          (eExp (-(((x.2 : ℤ) * (t₀ : ℤ) * a : ℤ) : ℝ) / (x.1 : ℝ)) *
            ∑ g ∈ oddSqf (2 * D / x.1),
              (if g * x.1 ∈ Dset ∧ Nat.Coprime g x.1 then
                (1 / ((g * x.1 : ℕ) : ℂ)) * ∑ t ∈ (Finset.range (g * x.1)).filter (fun t => t % x.1 = t₀),
                  c (g * x.1) t
              else 0) * (jacobiSym a g : ℂ)) * eExp ((b : ℝ) * ((x.2 : ℝ) / (x.1 : ℝ)))) =
      ∑ g ∈ G_x, (1 / ((g * x.1 : ℕ) : ℂ)) *
        (∑ t₀ ∈ Finset.range x.1, ∑ t ∈ (Finset.range (g * x.1)).filter (fun t => t % x.1 = t₀),
          c (g * x.1) t * eExp (((x.2 : ℤ) * (b - (t : ℤ) * a) : ℤ) / (x.1 : ℝ))) *
        ((jacobiSym a x.1 : ℂ) * (jacobiSym a g : ℂ)) := by
    have h1 : ∀ t₀ ∈ Finset.range x.1,
        (jacobiSym a x.1 : ℂ) *
          (eExp (-(((x.2 : ℤ) * (t₀ : ℤ) * a : ℤ) : ℝ) / (x.1 : ℝ)) *
            ∑ g ∈ oddSqf (2 * D / x.1),
              (if g * x.1 ∈ Dset ∧ Nat.Coprime g x.1 then
                (1 / ((g * x.1 : ℕ) : ℂ)) * ∑ t ∈ (Finset.range (g * x.1)).filter (fun t => t % x.1 = t₀),
                  c (g * x.1) t
              else 0) * (jacobiSym a g : ℂ)) * eExp ((b : ℝ) * ((x.2 : ℝ) / (x.1 : ℝ))) =
        ∑ g ∈ G_x, (1 / ((g * x.1 : ℕ) : ℂ)) *
          (∑ t ∈ (Finset.range (g * x.1)).filter (fun t => t % x.1 = t₀),
            c (g * x.1) t * eExp (((x.2 : ℤ) * (b - (t : ℤ) * a) : ℤ) / (x.1 : ℝ))) *
          ((jacobiSym a x.1 : ℂ) * (jacobiSym a g : ℂ)) := by
      intro t₀ _
      have hfilt : (∑ g ∈ oddSqf (2 * D / x.1),
            (if g * x.1 ∈ Dset ∧ Nat.Coprime g x.1 then
              (1 / ((g * x.1 : ℕ) : ℂ)) * ∑ t ∈ (Finset.range (g * x.1)).filter (fun t => t % x.1 = t₀),
                c (g * x.1) t
            else 0) * (jacobiSym a g : ℂ)) =
          ∑ g ∈ G_x, ((1 / ((g * x.1 : ℕ) : ℂ)) *
            ∑ t ∈ (Finset.range (g * x.1)).filter (fun t => t % x.1 = t₀), c (g * x.1) t) *
            (jacobiSym a g : ℂ) := by
        dsimp only [G_x]
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun g _ => by split_ifs <;> simp
      rw [hfilt, Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun g _ => ?_
      have hpull : (∑ t ∈ (Finset.range (g * x.1)).filter (fun t => t % x.1 = t₀),
            c (g * x.1) t * eExp (((x.2 : ℤ) * (b - (t : ℤ) * a) : ℤ) / (x.1 : ℝ))) =
          (∑ t ∈ (Finset.range (g * x.1)).filter (fun t => t % x.1 = t₀), c (g * x.1) t) *
            (eExp (-(((x.2 : ℤ) * (t₀ : ℤ) * a : ℤ) : ℝ) / (x.1 : ℝ)) *
              eExp ((b : ℝ) * ((x.2 : ℝ) / (x.1 : ℝ)))) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun t ht => ?_
        congr 1
        have htmod : t % x.1 = t₀ := (Finset.mem_filter.mp ht).2
        rw [← eExp_add]
        have hdiv : (x.1 : ℤ) ∣ (((x.2 : ℤ) * (b - (t : ℤ) * a)) - ((x.2 : ℤ) * b - (x.2 : ℤ) * (t₀ : ℤ) * a)) := by
          have h0 : (x.1 : ℤ) ∣ ((t : ℤ) - (t₀ : ℤ)) :=
            ⟨((t / x.1 : ℕ) : ℤ), by
              have := Nat.div_add_mod t x.1; rw [htmod] at this
              have hZ : (x.1 : ℤ) * ((t / x.1 : ℕ) : ℤ) + (t₀ : ℤ) = (t : ℤ) := by exact_mod_cast this
              linarith⟩
          have hfac : ((x.2 : ℤ) * (b - (t : ℤ) * a)) - ((x.2 : ℤ) * b - (x.2 : ℤ) * (t₀ : ℤ) * a) =
              -((x.2 : ℤ) * a) * ((t : ℤ) - (t₀ : ℤ)) := by ring
          rw [hfac]; exact dvd_mul_of_dvd_right h0 _
        have heq := eExp_div_mod_congr_dual (by omega : x.1 ≠ 0) hdiv
        rw [heq]; congr 1; push_cast; ring
      rw [hpull]; ring
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [← Finset.sum_mul, ← Finset.mul_sum]
  have hRHS_clean2 : (∑ g ∈ G_x, (1 / ((g * x.1 : ℕ) : ℂ)) *
        (∑ t₀ ∈ Finset.range x.1, ∑ t ∈ (Finset.range (g * x.1)).filter (fun t => t % x.1 = t₀),
          c (g * x.1) t * eExp (((x.2 : ℤ) * (b - (t : ℤ) * a) : ℤ) / (x.1 : ℝ))) *
        ((jacobiSym a x.1 : ℂ) * (jacobiSym a g : ℂ))) =
      ∑ g ∈ G_x, (1 / ((g * x.1 : ℕ) : ℂ)) *
        (∑ t ∈ Finset.range (g * x.1),
          c (g * x.1) t * eExp (((x.2 : ℤ) * (b - (t : ℤ) * a) : ℤ) / (x.1 : ℝ))) *
        ((jacobiSym a x.1 : ℂ) * (jacobiSym a g : ℂ)) := by
    refine Finset.sum_congr rfl fun g _ => ?_
    congr 2
    exact Finset.sum_fiberwise_of_maps_to (g := fun t => t % x.1) (t := Finset.range x.1)
      (fun t _ => Finset.mem_range.mpr (Nat.mod_lt t (by omega))) _
  rw [hRHS_rew, hRHS_clean2]

/-- Low-frequency part (`d / gcd(k, d) ≤ D₀`) of the dual 2D lattice Jacobi operator norm bound,
parameterized by an L2 Jacobi bound `hJac` on `a ∈ [-L, L]` and `g ∈ oddSqf (2 * D / d')`
supported on `g.divisors.card ≤ T_τ`. -/
theorem dual_jacobi_line_low_l2_le {L D T_τ D₀ : ℕ} (hD : 1 ≤ D) (hD₀ : 1 ≤ D₀)
    {B_jac : ℕ → ℝ} (hB_nn : ∀ d' ∈ Finset.Icc 1 D₀, 0 ≤ B_jac d')
    (hJac : ∀ d' ∈ Finset.Icc 1 D₀, ∀ f : ℕ → ℂ,
      (∀ g ∈ oddSqf (2 * D / d'), T_τ < (Nat.divisors g).card → f g = 0) →
      (∑ a ∈ Finset.Icc (-(L : ℤ)) (L : ℤ),
          ‖∑ g ∈ oddSqf (2 * D / d'), f g * (jacobiSym a g : ℂ)‖ ^ 2) ≤
        B_jac d' * ∑ g ∈ oddSqf (2 * D / d'), ‖f g‖ ^ 2)
    {M_jac : ℝ} (hM_ge : ∀ d' ∈ Finset.Icc 1 D₀, (d' : ℝ) * B_jac d' ≤ M_jac)
    (c : ℕ → ℕ → ℂ) :
    let Dset := oddSqfDyadicDiv D T_τ
    let L_f := 2 * L + 2
    (∑ a ∈ Finset.Icc (-(L : ℤ)) (L : ℤ), ∑ b ∈ Finset.Icc (-(L : ℤ)) (L : ℤ),
      ‖∑ d ∈ Dset, ∑ k ∈ (Finset.range d).filter (fun k => d / Nat.gcd k d ≤ D₀),
          (1 / (d : ℂ)) * (∑ t ∈ Finset.range d,
            c d t * eExp (((k : ℤ) * (b - (t : ℤ) * a) : ℤ) / (d : ℝ))) * (jacobiSym a d : ℂ)‖ ^ 2) ≤
      2 * ((L_f : ℝ) + (D₀ : ℝ) ^ 6 / (4 * (L_f : ℝ))) * ((T_τ : ℝ) / (D : ℝ)) * M_jac *
        ∑ d ∈ Dset, ∑ t ∈ Finset.range d, ‖c d t‖ ^ 2 := by
  dsimp only
  set Dset := oddSqfDyadicDiv D T_τ
  set L_f := 2 * L + 2
  have hLf : 1 ≤ L_f := by omega
  have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (by omega : 0 < D)
  have hM_nn : 0 ≤ M_jac := by
    have h1 := hM_ge 1 (Finset.mem_Icc.mpr ⟨le_rfl, hD₀⟩)
    have h2 := hB_nn 1 (Finset.mem_Icc.mpr ⟨le_rfl, hD₀⟩)
    nlinarith
  set R := (Finset.Icc 1 D₀).sigma (fun d' => (Finset.range d').filter (fun k' => Nat.Coprime k' d'))
  let C_coeff : ℤ → (Sigma fun _ : ℕ => ℕ) → ℂ := dualLowCoeff D T_τ c
  have hrew : ∀ a b : ℤ,
      (∑ d ∈ Dset, ∑ k ∈ (Finset.range d).filter (fun k => d / Nat.gcd k d ≤ D₀),
          (1 / (d : ℂ)) * (∑ t ∈ Finset.range d,
            c d t * eExp (((k : ℤ) * (b - (t : ℤ) * a) : ℤ) / (d : ℝ))) * (jacobiSym a d : ℂ)) =
      ∑ x ∈ R, C_coeff a x * eExp ((b : ℝ) * ((x.2 : ℝ) / (x.1 : ℝ))) :=
    fun a b => dual_jacobi_line_low_rewrite D T_τ D₀ c a b
  have hstep_b : ∀ a ∈ Finset.Icc (-(L : ℤ)) (L : ℤ),
      (∑ b ∈ Finset.Icc (-(L : ℤ)) (L : ℤ),
        ‖∑ x ∈ R, C_coeff a x * eExp ((b : ℝ) * ((x.2 : ℝ) / (x.1 : ℝ)))‖ ^ 2) ≤
      2 * ((L_f : ℝ) + (D₀ : ℝ) ^ 6 / (4 * (L_f : ℝ))) * ∑ x ∈ R, ‖C_coeff a x‖ ^ 2 := by
    intro a _
    have h1 := fejer_l2_schur_1d R (C_coeff a) (fun x => (x.2 : ℝ) / (x.1 : ℝ)) L
    refine h1.trans ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun x hx => ?_
    rcases Finset.mem_sigma.mp hx with ⟨hd1, hk1⟩
    have hrow := sum_fejerKernel_reduced_le hLf hd1 (Finset.mem_range.mp (Finset.mem_filter.mp hk1).1)
      (Finset.mem_filter.mp hk1).2
    have hrow' : (∑ y ∈ R, fejerKernel L_f ((x.2 : ℝ) / (x.1 : ℝ) - (y.2 : ℝ) / (y.1 : ℝ))) ≤
        (L_f : ℝ) + (D₀ : ℝ) ^ 6 / (4 * (L_f : ℝ)) := by
      dsimp only [R]; rw [Finset.sum_sigma]; exact hrow
    have hnn := sq_nonneg ‖C_coeff a x‖
    nlinarith [hrow']
  have hstep_a : (∑ a ∈ Finset.Icc (-(L : ℤ)) (L : ℤ), ∑ x ∈ R, ‖C_coeff a x‖ ^ 2) ≤
      ((T_τ : ℝ) / (D : ℝ)) * M_jac * ∑ d ∈ Dset, ∑ t ∈ Finset.range d, ‖c d t‖ ^ 2 := by
    rw [Finset.sum_comm]
    dsimp only [R]
    rw [Finset.sum_sigma]
    have hper_x : ∀ d' ∈ Finset.Icc 1 D₀, ∀ k' ∈ (Finset.range d').filter (fun k => Nat.Coprime k d'),
        (∑ a ∈ Finset.Icc (-(L : ℤ)) (L : ℤ), ‖C_coeff a ⟨d', k'⟩‖ ^ 2) ≤
          (B_jac d' / (D : ℝ)) * ∑ g ∈ (oddSqf (2 * D / d')).filter (fun g => g * d' ∈ Dset ∧ Nat.Coprime g d'),
            ∑ t ∈ Finset.range (g * d'), ‖c (g * d') t‖ ^ 2 := by
      intro d' hd' k' _
      have hd'_pos : 1 ≤ d' := (Finset.mem_Icc.mp hd').1
      have hcs_t0 : ∀ a ∈ Finset.Icc (-(L : ℤ)) (L : ℤ),
          ‖C_coeff a ⟨d', k'⟩‖ ^ 2 ≤ (d' : ℝ) * ∑ t₀ ∈ Finset.range d',
            ‖∑ g ∈ oddSqf (2 * D / d'),
              (if g * d' ∈ Dset ∧ Nat.Coprime g d' then
                (1 / ((g * d' : ℕ) : ℂ)) * ∑ t ∈ (Finset.range (g * d')).filter (fun t => t % d' = t₀),
                  c (g * d') t
              else 0) * (jacobiSym a g : ℂ)‖ ^ 2 := by
        intro a _
        dsimp only [C_coeff, dualLowCoeff]
        rw [norm_mul, mul_pow]
        have hj1 : ‖(jacobiSym a d' : ℂ)‖ ^ 2 ≤ 1 := by
          rcases jacobiSym.trichotomy a d' with h | h | h <;> simp [h]
        have hcs := norm_sum_mul_sq_le (Finset.range d')
          (fun t₀ => eExp (-(((k' : ℤ) * (t₀ : ℤ) * a : ℤ) : ℝ) / (d' : ℝ)))
          (fun t₀ => ∑ g ∈ oddSqf (2 * D / d'),
            (if g * d' ∈ Dset ∧ Nat.Coprime g d' then
              (1 / ((g * d' : ℕ) : ℂ)) * ∑ t ∈ (Finset.range (g * d')).filter (fun t => t % d' = t₀),
                c (g * d') t
            else 0) * (jacobiSym a g : ℂ))
        have h1sum : (∑ t₀ ∈ Finset.range d', ‖eExp (-(((k' : ℤ) * (t₀ : ℤ) * a : ℤ) : ℝ) / (d' : ℝ))‖ ^ 2) = (d' : ℝ) := by
          simp [eExp_norm]
        rw [h1sum] at hcs
        nlinarith [sq_nonneg ‖∑ t₀ ∈ Finset.range d',
          eExp (-(((k' : ℤ) * (t₀ : ℤ) * a : ℤ) : ℝ) / (d' : ℝ)) *
          ∑ g ∈ oddSqf (2 * D / d'),
            (if g * d' ∈ Dset ∧ Nat.Coprime g d' then
              (1 / ((g * d' : ℕ) : ℂ)) * ∑ t ∈ (Finset.range (g * d')).filter (fun t => t % d' = t₀),
                c (g * d') t
            else 0) * (jacobiSym a g : ℂ)‖]
      have hsupp_f : ∀ t₀ : ℕ, ∀ g ∈ oddSqf (2 * D / d'), T_τ < (Nat.divisors g).card →
          (if g * d' ∈ Dset ∧ Nat.Coprime g d' then
            (1 / ((g * d' : ℕ) : ℂ)) * ∑ t ∈ (Finset.range (g * d')).filter (fun t => t % d' = t₀),
              c (g * d') t
          else 0) = 0 := by
        intro t₀ g hg hgt
        refine ite_eq_right_iff.mpr fun hcond => False.elim ?_
        have htau : (Nat.divisors (g * d')).card ≤ T_τ := (Finset.mem_filter.mp hcond.1).2.2
        have hg1 : 1 ≤ g := (mem_oddSqf_iff.mp hg).1
        have hsub : Nat.divisors g ⊆ Nat.divisors (g * d') := fun u hu => by
          rcases Nat.mem_divisors.mp hu with ⟨hug, _⟩
          exact Nat.mem_divisors.mpr ⟨dvd_mul_of_dvd_left hug d', mul_ne_zero (by omega) (by omega)⟩
        have hle := (Finset.card_le_card hsub).trans htau
        omega
      calc (∑ a ∈ Finset.Icc (-(L : ℤ)) (L : ℤ), ‖C_coeff a ⟨d', k'⟩‖ ^ 2)
          ≤ (d' : ℝ) * ∑ t₀ ∈ Finset.range d', ∑ a ∈ Finset.Icc (-(L : ℤ)) (L : ℤ),
              ‖∑ g ∈ oddSqf (2 * D / d'),
                (if g * d' ∈ Dset ∧ Nat.Coprime g d' then
                  (1 / ((g * d' : ℕ) : ℂ)) * ∑ t ∈ (Finset.range (g * d')).filter (fun t => t % d' = t₀),
                    c (g * d') t
                else 0) * (jacobiSym a g : ℂ)‖ ^ 2 := by
            rw [Finset.sum_comm, Finset.mul_sum]
            exact Finset.sum_le_sum hcs_t0
        _ ≤ (d' : ℝ) * ∑ t₀ ∈ Finset.range d', B_jac d' * ∑ g ∈ oddSqf (2 * D / d'),
              ‖if g * d' ∈ Dset ∧ Nat.Coprime g d' then
                (1 / ((g * d' : ℕ) : ℂ)) * ∑ t ∈ (Finset.range (g * d')).filter (fun t => t % d' = t₀),
                  c (g * d') t
              else 0‖ ^ 2 :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t₀ _ => hJac d' hd' _ (hsupp_f t₀)) (by positivity)
        _ = (d' : ℝ) * B_jac d' * ∑ g ∈ (oddSqf (2 * D / d')).filter (fun g => g * d' ∈ Dset ∧ Nat.Coprime g d'),
              (1 / ((g * d' : ℕ) : ℝ) ^ 2) * ∑ t₀ ∈ Finset.range d',
                ‖∑ t ∈ (Finset.range (g * d')).filter (fun t => t % d' = t₀), c (g * d') t‖ ^ 2 := by
            rw [← Finset.mul_sum, ← mul_assoc]
            congr 1
            rw [Finset.sum_comm]
            have hfilt : (∑ g ∈ oddSqf (2 * D / d'), ∑ t₀ ∈ Finset.range d',
                  ‖if g * d' ∈ Dset ∧ Nat.Coprime g d' then
                    (1 / ((g * d' : ℕ) : ℂ)) * ∑ t ∈ (Finset.range (g * d')).filter (fun t => t % d' = t₀),
                      c (g * d') t
                  else 0‖ ^ 2) =
                ∑ g ∈ (oddSqf (2 * D / d')).filter (fun g => g * d' ∈ Dset ∧ Nat.Coprime g d'),
                  ∑ t₀ ∈ Finset.range d',
                    (1 / ((g * d' : ℕ) : ℝ) ^ 2) *
                      ‖∑ t ∈ (Finset.range (g * d')).filter (fun t => t % d' = t₀), c (g * d') t‖ ^ 2 := by
              rw [Finset.sum_filter]
              refine Finset.sum_congr rfl fun g _ => ?_
              by_cases hcond : g * d' ∈ Dset ∧ Nat.Coprime g d'
              · rw [ite_eq_left_iff.mpr (fun h => absurd hcond h)]
                refine Finset.sum_congr rfl fun t₀ _ => ?_
                rw [ite_eq_left_iff.mpr (fun h => absurd hcond h), norm_mul, norm_div, norm_one,
                  Complex.norm_natCast, mul_pow, one_div, inv_pow, one_div]
              · rw [ite_eq_right_iff.mpr (fun h => absurd h hcond)]
                refine Finset.sum_eq_zero fun t₀ _ => ?_
                rw [ite_eq_right_iff.mpr (fun h => absurd h hcond), norm_zero, zero_pow (by norm_num)]
            rw [hfilt]
            refine Finset.sum_congr rfl fun g _ => (Finset.mul_sum _ _ _).symm
        _ ≤ (d' : ℝ) * B_jac d' * ∑ g ∈ (oddSqf (2 * D / d')).filter (fun g => g * d' ∈ Dset ∧ Nat.Coprime g d'),
              (1 / ((d' : ℝ) * (D : ℝ))) * ∑ t ∈ Finset.range (g * d'), ‖c (g * d') t‖ ^ 2 := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun g hg => ?_) (mul_nonneg (by positivity) (hB_nn d' hd'))
            have hgd_D : D ≤ g * d' := (Finset.mem_filter.mp (Finset.mem_filter.mp hg).2.1).2.1
            have hg_pos : 1 ≤ g := (mem_oddSqf_iff.mp (Finset.mem_filter.mp hg).1).1
            have hcs_fib : ∀ t₀ ∈ Finset.range d',
                ‖∑ t ∈ (Finset.range (g * d')).filter (fun t => t % d' = t₀), c (g * d') t‖ ^ 2 ≤
                (g : ℝ) * ∑ t ∈ (Finset.range (g * d')).filter (fun t => t % d' = t₀), ‖c (g * d') t‖ ^ 2 := by
              intro t₀ _
              set F := (Finset.range (g * d')).filter (fun t => t % d' = t₀)
              have hcard_F : F.card ≤ g := by
                have hsub : F ⊆ (Finset.range g).image (fun q => q * d' + t₀) := by
                  intro t ht
                  rcases Finset.mem_filter.mp ht with ⟨htr, htm⟩
                  have hlt : t < g * d' := Finset.mem_range.mp htr
                  refine Finset.mem_image.mpr ⟨t / d', Finset.mem_range.mpr (Nat.div_lt_of_lt_mul (by rwa [mul_comm])), ?_⟩
                  have := Nat.div_add_mod t d'; rw [htm] at this; linarith
                exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp))
              calc ‖∑ t ∈ F, c (g * d') t‖ ^ 2
                  ≤ (∑ t ∈ F, ‖c (g * d') t‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le F _) 2
                _ = (∑ t ∈ F, (1 : ℝ) * ‖c (g * d') t‖) ^ 2 := by simp
                _ ≤ (∑ _t ∈ F, (1 : ℝ) ^ 2) * ∑ t ∈ F, ‖c (g * d') t‖ ^ 2 := Finset.sum_mul_sq_le_sq_mul_sq _ _ _
                _ = (F.card : ℝ) * ∑ t ∈ F, ‖c (g * d') t‖ ^ 2 := by simp
                _ ≤ (g : ℝ) * ∑ t ∈ F, ‖c (g * d') t‖ ^ 2 :=
                    mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_F) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
            have hsum_fib : (∑ t₀ ∈ Finset.range d', ∑ t ∈ (Finset.range (g * d')).filter (fun t => t % d' = t₀),
                  ‖c (g * d') t‖ ^ 2) = ∑ t ∈ Finset.range (g * d'), ‖c (g * d') t‖ ^ 2 :=
              Finset.sum_fiberwise_of_maps_to (g := fun t => t % d') (t := Finset.range d')
                (fun t _ => Finset.mem_range.mpr (Nat.mod_lt t (by omega))) _
            have hcoeff_le : (g : ℝ) / ((g * d' : ℕ) : ℝ) ^ 2 ≤ 1 / ((d' : ℝ) * (D : ℝ)) := by
              have hgdR : (D : ℝ) ≤ (g : ℝ) * (d' : ℝ) := by exact_mod_cast hgd_D
              have hgR : (0 : ℝ) < (g : ℝ) := by exact_mod_cast (by omega : 0 < g)
              have hd'R : (0 : ℝ) < (d' : ℝ) := by exact_mod_cast (by omega : 0 < d')
              push_cast
              calc (g : ℝ) / ((g : ℝ) * (d' : ℝ)) ^ 2
                  = 1 / ((d' : ℝ) * ((g : ℝ) * (d' : ℝ))) := by field_simp [hgR.ne', hd'R.ne']
                _ ≤ 1 / ((d' : ℝ) * (D : ℝ)) :=
                    div_le_div_of_nonneg_left (by norm_num) (by positivity) (by nlinarith)
            calc (1 / ((g * d' : ℕ) : ℝ) ^ 2) * ∑ t₀ ∈ Finset.range d',
                    ‖∑ t ∈ (Finset.range (g * d')).filter (fun t => t % d' = t₀), c (g * d') t‖ ^ 2
                ≤ (1 / ((g * d' : ℕ) : ℝ) ^ 2) * ((g : ℝ) * ∑ t ∈ Finset.range (g * d'), ‖c (g * d') t‖ ^ 2) := by
                  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
                  rw [← hsum_fib, Finset.mul_sum]; exact Finset.sum_le_sum hcs_fib
              _ = ((g : ℝ) / ((g * d' : ℕ) : ℝ) ^ 2) * ∑ t ∈ Finset.range (g * d'), ‖c (g * d') t‖ ^ 2 := by ring
              _ ≤ (1 / ((d' : ℝ) * (D : ℝ))) * ∑ t ∈ Finset.range (g * d'), ‖c (g * d') t‖ ^ 2 :=
                  mul_le_mul_of_nonneg_right hcoeff_le (Finset.sum_nonneg fun _ _ => sq_nonneg _)
        _ = (B_jac d' / (D : ℝ)) * ∑ g ∈ (oddSqf (2 * D / d')).filter (fun g => g * d' ∈ Dset ∧ Nat.Coprime g d'),
              ∑ t ∈ Finset.range (g * d'), ‖c (g * d') t‖ ^ 2 := by
            rw [← Finset.mul_sum]
            have hd'R : (d' : ℝ) ≠ 0 := by exact_mod_cast (by omega : d' ≠ 0)
            field_simp [hd'R, hD_pos.ne']
    calc (∑ d' ∈ Finset.Icc 1 D₀, ∑ k' ∈ (Finset.range d').filter (fun k => Nat.Coprime k d'),
            ∑ a ∈ Finset.Icc (-(L : ℤ)) (L : ℤ), ‖C_coeff a ⟨d', k'⟩‖ ^ 2)
        ≤ ∑ d' ∈ Finset.Icc 1 D₀, (d' : ℝ) * ((B_jac d' / (D : ℝ)) *
            ∑ g ∈ (oddSqf (2 * D / d')).filter (fun g => g * d' ∈ Dset ∧ Nat.Coprime g d'),
              ∑ t ∈ Finset.range (g * d'), ‖c (g * d') t‖ ^ 2) := by
          refine Finset.sum_le_sum fun d' hd' => ?_
          have h1 := Finset.sum_le_sum fun k' hk' => hper_x d' hd' k' hk'
          refine h1.trans ?_
          rw [Finset.sum_const, nsmul_eq_mul]
          have hcard : ((Finset.range d').filter (fun k => Nat.Coprime k d')).card ≤ d' :=
            (Finset.card_filter_le _ _).trans (by simp)
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard)
            (mul_nonneg (div_nonneg (hB_nn d' hd') hD_pos.le)
              (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _))
      _ ≤ ∑ d' ∈ Finset.Icc 1 D₀, (M_jac / (D : ℝ)) *
            ∑ d ∈ Dset.filter (fun d => d' ∣ d), ∑ t ∈ Finset.range d, ‖c d t‖ ^ 2 := by
          refine Finset.sum_le_sum fun d' hd' => ?_
          have hM1 : (d' : ℝ) * (B_jac d' / (D : ℝ)) ≤ M_jac / (D : ℝ) := by
            have := hM_ge d' hd'; rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right this hD_pos.le
          have hsum_le : (∑ g ∈ (oddSqf (2 * D / d')).filter (fun g => g * d' ∈ Dset ∧ Nat.Coprime g d'),
                ∑ t ∈ Finset.range (g * d'), ‖c (g * d') t‖ ^ 2) ≤
              ∑ d ∈ Dset.filter (fun d => d' ∣ d), ∑ t ∈ Finset.range d, ‖c d t‖ ^ 2 := by
            have hd'_pos : 1 ≤ d' := (Finset.mem_Icc.mp hd').1
            have himg : (∑ g ∈ (oddSqf (2 * D / d')).filter (fun g => g * d' ∈ Dset ∧ Nat.Coprime g d'),
                  ∑ t ∈ Finset.range (g * d'), ‖c (g * d') t‖ ^ 2) =
                ∑ d ∈ ((oddSqf (2 * D / d')).filter (fun g => g * d' ∈ Dset ∧ Nat.Coprime g d')).image (· * d'),
                  ∑ t ∈ Finset.range d, ‖c d t‖ ^ 2 := by
              rw [Finset.sum_image (fun g₁ _ g₂ _ h => Nat.mul_right_cancel (by omega : 0 < d') h)]
            rw [himg]
            refine Finset.sum_le_sum_of_subset_of_nonneg (fun d hd => ?_)
              (fun _ _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
            rcases Finset.mem_image.mp hd with ⟨g, hg, rfl⟩
            exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hg).2.1, ⟨g, mul_comm g d'⟩⟩
          rw [← mul_assoc]
          exact mul_le_mul hM1 hsum_le (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
            (div_nonneg hM_nn hD_pos.le)
      _ = (M_jac / (D : ℝ)) * ∑ d ∈ Dset,
            (((Finset.Icc 1 D₀).filter (fun d' => d' ∣ d)).card : ℝ) * ∑ t ∈ Finset.range d, ‖c d t‖ ^ 2 := by
          rw [← Finset.mul_sum]; congr 1
          simp_rw [Finset.sum_filter]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun d _ => ?_
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      _ ≤ (M_jac / (D : ℝ)) * ∑ d ∈ Dset, (T_τ : ℝ) * ∑ t ∈ Finset.range d, ‖c d t‖ ^ 2 := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun d hd => ?_) (div_nonneg hM_nn hD_pos.le)
          have hd_pos : 1 ≤ d := (mem_oddSqf_iff.mp (Finset.mem_filter.mp hd).1).1
          have hd_tau : (Nat.divisors d).card ≤ T_τ := (Finset.mem_filter.mp hd).2.2
          have hsub : (Finset.Icc 1 D₀).filter (fun d' => d' ∣ d) ⊆ Nat.divisors d := fun d' hd' =>
            Nat.mem_divisors.mpr ⟨(Finset.mem_filter.mp hd').2, by omega⟩
          have hc : ((Finset.Icc 1 D₀).filter (fun d' => d' ∣ d)).card ≤ T_τ :=
            (Finset.card_le_card hsub).trans hd_tau
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      _ = ((T_τ : ℝ) / (D : ℝ)) * M_jac * ∑ d ∈ Dset, ∑ t ∈ Finset.range d, ‖c d t‖ ^ 2 := by
          rw [← Finset.mul_sum]; ring
  calc (∑ a ∈ Finset.Icc (-(L : ℤ)) (L : ℤ), ∑ b ∈ Finset.Icc (-(L : ℤ)) (L : ℤ),
        ‖∑ d ∈ Dset, ∑ k ∈ (Finset.range d).filter (fun k => d / Nat.gcd k d ≤ D₀),
            (1 / (d : ℂ)) * (∑ t ∈ Finset.range d,
              c d t * eExp (((k : ℤ) * (b - (t : ℤ) * a) : ℤ) / (d : ℝ))) * (jacobiSym a d : ℂ)‖ ^ 2)
      = ∑ a ∈ Finset.Icc (-(L : ℤ)) (L : ℤ), ∑ b ∈ Finset.Icc (-(L : ℤ)) (L : ℤ),
          ‖∑ x ∈ R, C_coeff a x * eExp ((b : ℝ) * ((x.2 : ℝ) / (x.1 : ℝ)))‖ ^ 2 := by
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by rw [hrew a b]
    _ ≤ ∑ a ∈ Finset.Icc (-(L : ℤ)) (L : ℤ),
          2 * ((L_f : ℝ) + (D₀ : ℝ) ^ 6 / (4 * (L_f : ℝ))) * ∑ x ∈ R, ‖C_coeff a x‖ ^ 2 :=
        Finset.sum_le_sum hstep_b
    _ = 2 * ((L_f : ℝ) + (D₀ : ℝ) ^ 6 / (4 * (L_f : ℝ))) *
          ∑ a ∈ Finset.Icc (-(L : ℤ)) (L : ℤ), ∑ x ∈ R, ‖C_coeff a x‖ ^ 2 := (Finset.mul_sum _ _ _).symm
    _ ≤ 2 * ((L_f : ℝ) + (D₀ : ℝ) ^ 6 / (4 * (L_f : ℝ))) *
          (((T_τ : ℝ) / (D : ℝ)) * M_jac * ∑ d ∈ Dset, ∑ t ∈ Finset.range d, ‖c d t‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hstep_a (by positivity)
    _ = _ := by ring

/-- **Master Primal 2D Lattice Jacobi Line-Sum L2 Bound**:
for any box `[-L, L]²`, dyadic odd squarefree moduli `Dset = oddSqfDyadicDiv D T_τ`,
cutoff `D₀ ≥ 1`, and ANY L2 Jacobi bound `hJac` on `a ∈ [-L, L]` vs `g ∈ oddSqf (2 D / d')`:
`∑_{d ∈ Dset} ∑_{t < d} ‖∑_{a, b ∈ [-L, L], d ∣ (b - t a)} α (a, b) * (a / d)‖² ≤ B_total * ∑_{a, b} ‖α (a, b)‖²`. -/
theorem primal_jacobi_line_l2_bound {L D T_τ D₀ : ℕ} (hD : 1 ≤ D) (hD₀ : 1 ≤ D₀)
    {B_jac : ℕ → ℝ} (hB_nn : ∀ d' ∈ Finset.Icc 1 D₀, 0 ≤ B_jac d')
    (hJac : ∀ d' ∈ Finset.Icc 1 D₀, ∀ f : ℕ → ℂ,
      (∀ g ∈ oddSqf (2 * D / d'), T_τ < (Nat.divisors g).card → f g = 0) →
      (∑ a ∈ Finset.Icc (-(L : ℤ)) (L : ℤ),
          ‖∑ g ∈ oddSqf (2 * D / d'), f g * (jacobiSym a g : ℂ)‖ ^ 2) ≤
        B_jac d' * ∑ g ∈ oddSqf (2 * D / d'), ‖f g‖ ^ 2)
    {M_jac : ℝ} (hM_ge : ∀ d' ∈ Finset.Icc 1 D₀, (d' : ℝ) * B_jac d' ≤ M_jac)
    (α : ℤ × ℤ → ℂ) :
    let Dset := oddSqfDyadicDiv D T_τ
    let L_f := 2 * L + 2
    let B_tot : ℝ :=
      8 * (T_τ : ℝ) * ((2 / (D₀ : ℝ)) * ((L_f : ℝ) + 12 * (D : ℝ)) ^ 2 +
          48 * (D : ℝ) * ((L_f : ℝ) + 12 * (D : ℝ))) +
      4 * ((L_f : ℝ) + (D₀ : ℝ) ^ 6 / (4 * (L_f : ℝ))) * ((T_τ : ℝ) / (D : ℝ)) * M_jac
    (∑ d ∈ Dset, ∑ t ∈ Finset.range d,
        ‖∑ ab ∈ Finset.Icc (-(L : ℤ)) (L : ℤ) ×ˢ Finset.Icc (-(L : ℤ)) (L : ℤ),
            if (d : ℤ) ∣ (ab.2 - (t : ℤ) * ab.1) then α ab * (jacobiSym ab.1 d : ℂ) else 0‖ ^ 2) ≤
      B_tot * ∑ ab ∈ Finset.Icc (-(L : ℤ)) (L : ℤ) ×ˢ Finset.Icc (-(L : ℤ)) (L : ℤ), ‖α ab‖ ^ 2 := by
  dsimp only
  set Dset := oddSqfDyadicDiv D T_τ
  set L_f := 2 * L + 2
  set Box := Finset.Icc (-(L : ℤ)) (L : ℤ) ×ˢ Finset.Icc (-(L : ℤ)) (L : ℤ)
  set Idx := Dset.sigma (fun d => Finset.range d)
  let K : (ℤ × ℤ) → (Sigma fun _ : ℕ => ℕ) → ℂ := fun ab dt =>
    if (dt.1 : ℤ) ∣ (ab.2 - (dt.2 : ℤ) * ab.1) then (jacobiSym ab.1 dt.1 : ℂ) else 0
  have hM_nn : 0 ≤ M_jac := by
    have h1 := hM_ge 1 (Finset.mem_Icc.mpr ⟨le_rfl, hD₀⟩)
    have h2 := hB_nn 1 (Finset.mem_Icc.mpr ⟨le_rfl, hD₀⟩)
    nlinarith
  set B_tot : ℝ :=
    8 * (T_τ : ℝ) * ((2 / (D₀ : ℝ)) * ((L_f : ℝ) + 12 * (D : ℝ)) ^ 2 +
        48 * (D : ℝ) * ((L_f : ℝ) + 12 * (D : ℝ))) +
    4 * ((L_f : ℝ) + (D₀ : ℝ) ^ 6 / (4 * (L_f : ℝ))) * ((T_τ : ℝ) / (D : ℝ)) * M_jac
  have hB_tot_nn : 0 ≤ B_tot := by positivity
  have hdual : ∀ c : (Sigma fun _ : ℕ => ℕ) → ℂ,
      (∑ ab ∈ Box, ‖∑ dt ∈ Idx, c dt * K ab dt‖ ^ 2) ≤ B_tot * ∑ dt ∈ Idx, ‖c dt‖ ^ 2 := by
    intro c
    let c2 : ℕ → ℕ → ℂ := fun d t => c ⟨d, t⟩
    have hrew_K : ∀ ab : ℤ × ℤ,
        (∑ dt ∈ Idx, c dt * K ab dt) =
        (∑ d ∈ Dset, ∑ k ∈ (Finset.range d).filter (fun k => D₀ < d / Nat.gcd k d),
            (1 / (d : ℂ)) * (∑ t ∈ Finset.range d,
              c2 d t * eExp (((k : ℤ) * (ab.2 - (t : ℤ) * ab.1) : ℤ) / (d : ℝ))) * (jacobiSym ab.1 d : ℂ)) +
        (∑ d ∈ Dset, ∑ k ∈ (Finset.range d).filter (fun k => d / Nat.gcd k d ≤ D₀),
            (1 / (d : ℂ)) * (∑ t ∈ Finset.range d,
              c2 d t * eExp (((k : ℤ) * (ab.2 - (t : ℤ) * ab.1) : ℤ) / (d : ℝ))) * (jacobiSym ab.1 d : ℂ)) := by
      intro ab
      rw [← Finset.sum_add_distrib]
      dsimp only [Idx]
      rw [Finset.sum_sigma]
      refine Finset.sum_congr rfl fun d hd => ?_
      have hd1 : 1 ≤ d := (mem_oddSqf_iff.mp (Finset.mem_filter.mp hd).1).1
      have hdC : (d : ℂ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
      have hpart : (∑ k ∈ (Finset.range d).filter (fun k => D₀ < d / Nat.gcd k d),
            (1 / (d : ℂ)) * (∑ t ∈ Finset.range d,
              c2 d t * eExp (((k : ℤ) * (ab.2 - (t : ℤ) * ab.1) : ℤ) / (d : ℝ))) * (jacobiSym ab.1 d : ℂ)) +
          (∑ k ∈ (Finset.range d).filter (fun k => d / Nat.gcd k d ≤ D₀),
            (1 / (d : ℂ)) * (∑ t ∈ Finset.range d,
              c2 d t * eExp (((k : ℤ) * (ab.2 - (t : ℤ) * ab.1) : ℤ) / (d : ℝ))) * (jacobiSym ab.1 d : ℂ)) =
          ∑ k ∈ Finset.range d, (1 / (d : ℂ)) * (∑ t ∈ Finset.range d,
              c2 d t * eExp (((k : ℤ) * (ab.2 - (t : ℤ) * ab.1) : ℤ) / (d : ℝ))) * (jacobiSym ab.1 d : ℂ) := by
        have hnot : (Finset.range d).filter (fun k => d / Nat.gcd k d ≤ D₀) =
            (Finset.range d).filter (fun k => ¬ D₀ < d / Nat.gcd k d) := by
          ext k; simp only [Finset.mem_filter, not_lt]
        rw [hnot, Finset.sum_filter_add_sum_filter_not]
      rw [hpart]
      have hswap : (∑ k ∈ Finset.range d, (1 / (d : ℂ)) * (∑ t ∈ Finset.range d,
              c2 d t * eExp (((k : ℤ) * (ab.2 - (t : ℤ) * ab.1) : ℤ) / (d : ℝ))) * (jacobiSym ab.1 d : ℂ)) =
          ∑ t ∈ Finset.range d, c2 d t * (jacobiSym ab.1 d : ℂ) *
            ((1 / (d : ℂ)) * ∑ k ∈ Finset.range d, eExp (((k : ℤ) * (ab.2 - (t : ℤ) * ab.1) : ℤ) / (d : ℝ))) := by
        have h1 : ∀ k ∈ Finset.range d,
            (1 / (d : ℂ)) * (∑ t ∈ Finset.range d,
              c2 d t * eExp (((k : ℤ) * (ab.2 - (t : ℤ) * ab.1) : ℤ) / (d : ℝ))) * (jacobiSym ab.1 d : ℂ) =
            ∑ t ∈ Finset.range d, c2 d t * (jacobiSym ab.1 d : ℂ) * (1 / (d : ℂ)) *
              eExp (((k : ℤ) * (ab.2 - (t : ℤ) * ab.1) : ℤ) / (d : ℝ)) := by
          intro k _
          rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun t _ => by ring
        rw [Finset.sum_congr rfl h1, Finset.sum_comm]
        refine Finset.sum_congr rfl fun t _ => by
          rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
      rw [hswap]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [sum_eExp_div_eq_ite_int hd1 (ab.2 - (t : ℤ) * ab.1)]
      dsimp only [K, c2]
      by_cases hdvd : (d : ℤ) ∣ (ab.2 - (t : ℤ) * ab.1)
      · rw [ite_eq_left_iff.mpr (fun h => absurd hdvd h), ite_eq_left_iff.mpr (fun h => absurd hdvd h)]
        field_simp [hdC]
      · rw [ite_eq_right_iff.mpr (fun h => absurd h hdvd), ite_eq_right_iff.mpr (fun h => absurd h hdvd)]
        simp
    have hhigh := dual_jacobi_line_high_l2_le (L := L) (T_τ := T_τ) hD hD₀ c2
    have hlow := dual_jacobi_line_low_l2_le (L := L) (T_τ := T_τ) hD hD₀ hB_nn hJac hM_ge c2
    have hsum_c : (∑ dt ∈ Idx, ‖c dt‖ ^ 2) = ∑ d ∈ Dset, ∑ t ∈ Finset.range d, ‖c2 d t‖ ^ 2 := by
      dsimp only [Idx, c2]; rw [Finset.sum_sigma]
    rw [hsum_c]
    have hsq_add : ∀ u v : ℂ, ‖u + v‖ ^ 2 ≤ 2 * ‖u‖ ^ 2 + 2 * ‖v‖ ^ 2 := fun u v => by
      have := norm_add_le u v
      nlinarith [sq_nonneg (‖u‖ - ‖v‖), norm_nonneg u, norm_nonneg v, norm_nonneg (u + v)]
    dsimp only [Box]
    rw [Finset.sum_product]
    calc (∑ a ∈ Finset.Icc (-(L : ℤ)) (L : ℤ), ∑ b ∈ Finset.Icc (-(L : ℤ)) (L : ℤ),
            ‖∑ dt ∈ Idx, c dt * K (a, b) dt‖ ^ 2)
        ≤ 2 * (∑ a ∈ Finset.Icc (-(L : ℤ)) (L : ℤ), ∑ b ∈ Finset.Icc (-(L : ℤ)) (L : ℤ),
            ‖∑ d ∈ Dset, ∑ k ∈ (Finset.range d).filter (fun k => D₀ < d / Nat.gcd k d),
              (1 / (d : ℂ)) * (∑ t ∈ Finset.range d,
                c2 d t * eExp (((k : ℤ) * (b - (t : ℤ) * a) : ℤ) / (d : ℝ))) * (jacobiSym a d : ℂ)‖ ^ 2) +
          2 * (∑ a ∈ Finset.Icc (-(L : ℤ)) (L : ℤ), ∑ b ∈ Finset.Icc (-(L : ℤ)) (L : ℤ),
            ‖∑ d ∈ Dset, ∑ k ∈ (Finset.range d).filter (fun k => d / Nat.gcd k d ≤ D₀),
              (1 / (d : ℂ)) * (∑ t ∈ Finset.range d,
                c2 d t * eExp (((k : ℤ) * (b - (t : ℤ) * a) : ℤ) / (d : ℝ))) * (jacobiSym a d : ℂ)‖ ^ 2) := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_le_sum fun a _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_le_sum fun b _ => ?_
          rw [hrew_K (a, b)]; exact hsq_add _ _
      _ ≤ B_tot * ∑ d ∈ Dset, ∑ t ∈ Finset.range d, ‖c2 d t‖ ^ 2 := by
          dsimp only [B_tot]; linarith [hhigh, hlow]
  have hprimal := matrix_l2_duality Box Idx K B_tot hB_tot_nn hdual α
  have hK_real : ∀ ab dt, starRingEnd ℂ (K ab dt) = K ab dt := fun ab dt => by
    dsimp only [K]; split_ifs <;> simp
  have hLHS_eq : (∑ d ∈ Dset, ∑ t ∈ Finset.range d,
        ‖∑ ab ∈ Box, if (d : ℤ) ∣ (ab.2 - (t : ℤ) * ab.1) then α ab * (jacobiSym ab.1 d : ℂ) else 0‖ ^ 2) =
      ∑ dt ∈ Idx, ‖∑ ab ∈ Box, α ab * starRingEnd ℂ (K ab dt)‖ ^ 2 := by
    dsimp only [Idx]
    rw [Finset.sum_sigma]
    refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun t _ => ?_
    congr 1; congr 1
    refine Finset.sum_congr rfl fun ab _ => ?_
    rw [hK_real]; dsimp only [K]; split_ifs <;> simp
  rw [hLHS_eq]; exact hprimal

/-- **Zero-dependency Pólya–Vinogradov specialization** of `primal_jacobi_line_l2_bound`
(covers `(log M)^60 ≤ D ≤ M^(1/5)` with NO `M^ε` loss and NO Quadratic Large Sieve needed). -/
theorem primal_jacobi_line_l2_pv {L D T_τ D₀ : ℕ} (hD : 1 ≤ D) (hD₀ : 1 ≤ D₀) (hD₀_le : D₀ ≤ 2 * D)
    (α : ℤ × ℤ → ℂ) :
    let Dset := oddSqfDyadicDiv D T_τ
    let L_f := 2 * L + 2
    let M_pv : ℝ := (D₀ : ℝ) * (2 * (L : ℝ) + 1) +
      16 * (T_τ : ℝ) ^ 2 * (D : ℝ) ^ 2 * (Real.log ((2 * (D : ℝ)) ^ 2) + 2)
    let B_tot : ℝ :=
      8 * (T_τ : ℝ) * ((2 / (D₀ : ℝ)) * ((L_f : ℝ) + 12 * (D : ℝ)) ^ 2 +
          48 * (D : ℝ) * ((L_f : ℝ) + 12 * (D : ℝ))) +
      4 * ((L_f : ℝ) + (D₀ : ℝ) ^ 6 / (4 * (L_f : ℝ))) * ((T_τ : ℝ) / (D : ℝ)) * M_pv
    (∑ d ∈ Dset, ∑ t ∈ Finset.range d,
        ‖∑ ab ∈ Finset.Icc (-(L : ℤ)) (L : ℤ) ×ˢ Finset.Icc (-(L : ℤ)) (L : ℤ),
            if (d : ℤ) ∣ (ab.2 - (t : ℤ) * ab.1) then α ab * (jacobiSym ab.1 d : ℂ) else 0‖ ^ 2) ≤
      B_tot * ∑ ab ∈ Finset.Icc (-(L : ℤ)) (L : ℤ) ×ˢ Finset.Icc (-(L : ℤ)) (L : ℤ), ‖α ab‖ ^ 2 := by
  dsimp only
  let B_jac : ℕ → ℝ := fun d' =>
    (2 * (L : ℝ) + 1) + 4 * (T_τ : ℝ) ^ 2 * ((2 * D / d' : ℕ) : ℝ) ^ 2 *
      (Real.log (((2 * D / d' : ℕ) : ℝ) ^ 2) + 2)
  have hG_pos : ∀ d' ∈ Finset.Icc 1 D₀, 1 ≤ 2 * D / d' := fun d' hd' => by
    rcases Finset.mem_Icc.mp hd' with ⟨h1, h2⟩
    exact Nat.div_pos (by omega) (by omega)
  have hB_nn : ∀ d' ∈ Finset.Icc 1 D₀, 0 ≤ B_jac d' := fun d' hd' => by
    dsimp only [B_jac]
    have h1 : (1 : ℝ) ≤ ((2 * D / d' : ℕ) : ℝ) := by exact_mod_cast hG_pos d' hd'
    have hlog : 0 ≤ Real.log (((2 * D / d' : ℕ) : ℝ) ^ 2) := Real.log_nonneg (by nlinarith)
    positivity
  have hM_ge : ∀ d' ∈ Finset.Icc 1 D₀,
      (d' : ℝ) * B_jac d' ≤
        (D₀ : ℝ) * (2 * (L : ℝ) + 1) +
        16 * (T_τ : ℝ) ^ 2 * (D : ℝ) ^ 2 * (Real.log ((2 * (D : ℝ)) ^ 2) + 2) := by
    intro d' hd'
    rcases Finset.mem_Icc.mp hd' with ⟨hd1, hd2⟩
    have hd'R : (0 : ℝ) < (d' : ℝ) := by exact_mod_cast (by omega : 0 < d')
    have hG1 : (1 : ℝ) ≤ ((2 * D / d' : ℕ) : ℝ) := by exact_mod_cast hG_pos d' hd'
    have hGle : ((2 * D / d' : ℕ) : ℝ) ≤ 2 * (D : ℝ) / (d' : ℝ) := by
      rw [le_div_iff₀ hd'R]
      exact_mod_cast Nat.div_mul_le_self (2 * D) d'
    have hGle2 : ((2 * D / d' : ℕ) : ℝ) ≤ 2 * (D : ℝ) := by
      exact_mod_cast Nat.div_le_self (2 * D) d'
    have hlog_le : Real.log (((2 * D / d' : ℕ) : ℝ) ^ 2) ≤ Real.log ((2 * (D : ℝ)) ^ 2) :=
      Real.log_le_log (by positivity) (pow_le_pow_left₀ (by positivity) hGle2 2)
    have hD1R : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
    have hlog_nn : 0 ≤ Real.log ((2 * (D : ℝ)) ^ 2) := Real.log_nonneg (by nlinarith)
    have hsq_le : (d' : ℝ) * ((2 * D / d' : ℕ) : ℝ) ^ 2 ≤ 4 * (D : ℝ) ^ 2 := by
      calc (d' : ℝ) * ((2 * D / d' : ℕ) : ℝ) ^ 2
          ≤ (d' : ℝ) * (2 * (D : ℝ) / (d' : ℝ)) ^ 2 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hGle 2) hd'R.le
        _ = 4 * (D : ℝ) ^ 2 / (d' : ℝ) := by field_simp [hd'R.ne']; ring
        _ ≤ 4 * (D : ℝ) ^ 2 / 1 := div_le_div_of_nonneg_left (by positivity) (by norm_num) (by exact_mod_cast hd1)
        _ = 4 * (D : ℝ) ^ 2 := div_one _
    dsimp only [B_jac]
    have hd'_leR : (d' : ℝ) ≤ (D₀ : ℝ) := by exact_mod_cast hd2
    calc (d' : ℝ) * ((2 * (L : ℝ) + 1) + 4 * (T_τ : ℝ) ^ 2 * ((2 * D / d' : ℕ) : ℝ) ^ 2 *
            (Real.log (((2 * D / d' : ℕ) : ℝ) ^ 2) + 2))
        = (d' : ℝ) * (2 * (L : ℝ) + 1) +
            4 * (T_τ : ℝ) ^ 2 * ((d' : ℝ) * ((2 * D / d' : ℕ) : ℝ) ^ 2) *
              (Real.log (((2 * D / d' : ℕ) : ℝ) ^ 2) + 2) := by ring
      _ ≤ (D₀ : ℝ) * (2 * (L : ℝ) + 1) +
            4 * (T_τ : ℝ) ^ 2 * (4 * (D : ℝ) ^ 2) * (Real.log ((2 * (D : ℝ)) ^ 2) + 2) := by
          refine add_le_add (mul_le_mul_of_nonneg_right hd'_leR (by positivity)) ?_
          have h1 : Real.log (((2 * D / d' : ℕ) : ℝ) ^ 2) + 2 ≤ Real.log ((2 * (D : ℝ)) ^ 2) + 2 := by linarith
          have h2 : 0 ≤ Real.log (((2 * D / d' : ℕ) : ℝ) ^ 2) + 2 := by
            have := Real.log_nonneg (by nlinarith : (1 : ℝ) ≤ ((2 * D / d' : ℕ) : ℝ) ^ 2); linarith
          have h3 : (d' : ℝ) * ((2 * D / d' : ℕ) : ℝ) ^ 2 * (Real.log (((2 * D / d' : ℕ) : ℝ) ^ 2) + 2) ≤
              (4 * (D : ℝ) ^ 2) * (Real.log ((2 * (D : ℝ)) ^ 2) + 2) :=
            mul_le_mul hsq_le h1 h2 (by positivity)
          have h4 : 0 ≤ 4 * (T_τ : ℝ) ^ 2 := by positivity
          nlinarith
      _ = _ := by ring
  exact primal_jacobi_line_l2_bound hD hD₀ hB_nn
    (fun d' hd' f hsupp => jacobi_l2_polya_vinogradov_Icc (hG_pos d' hd') f hsupp) hM_ge α

/-- **Quadratic Large Sieve specialization** of `primal_jacobi_line_l2_bound`
(covers `M^(1/5) < D ≤ √(2 M) / (log M)^24` using `QuadSieveBound M G (C * (M + G) * K)`). -/
theorem primal_jacobi_line_l2_qls {L D T_τ D₀ : ℕ} (hD : 1 ≤ D) (hD₀ : 1 ≤ D₀) (hD₀_le : D₀ ≤ 2 * D)
    {C K : ℝ} (hC : 0 ≤ C) (hK : 0 ≤ K)
    (hQLS : ∀ G ≤ 2 * D, ∀ M ≤ L, QuadSieveBound M G (C * ((M : ℝ) + (G : ℝ)) * K))
    (α : ℤ × ℤ → ℂ) :
    let Dset := oddSqfDyadicDiv D T_τ
    let L_f := 2 * L + 2
    let M_qls : ℝ := (D₀ : ℝ) +
      4 * C * K * (4 * (D₀ : ℝ) * (L : ℝ) + ((Nat.log 2 L + 1 : ℕ) : ℝ) * Real.sqrt (L : ℝ) * (2 * (D : ℝ)))
    let B_tot : ℝ :=
      8 * (T_τ : ℝ) * ((2 / (D₀ : ℝ)) * ((L_f : ℝ) + 12 * (D : ℝ)) ^ 2 +
          48 * (D : ℝ) * ((L_f : ℝ) + 12 * (D : ℝ))) +
      4 * ((L_f : ℝ) + (D₀ : ℝ) ^ 6 / (4 * (L_f : ℝ))) * ((T_τ : ℝ) / (D : ℝ)) * M_qls
    (∑ d ∈ Dset, ∑ t ∈ Finset.range d,
        ‖∑ ab ∈ Finset.Icc (-(L : ℤ)) (L : ℤ) ×ˢ Finset.Icc (-(L : ℤ)) (L : ℤ),
            if (d : ℤ) ∣ (ab.2 - (t : ℤ) * ab.1) then α ab * (jacobiSym ab.1 d : ℂ) else 0‖ ^ 2) ≤
      B_tot * ∑ ab ∈ Finset.Icc (-(L : ℤ)) (L : ℤ) ×ˢ Finset.Icc (-(L : ℤ)) (L : ℤ), ‖α ab‖ ^ 2 := by
  dsimp only
  let B_jac : ℕ → ℝ := fun d' =>
    1 + 4 * C * K * (4 * (L : ℝ) + ((Nat.log 2 L + 1 : ℕ) : ℝ) * Real.sqrt (L : ℝ) * ((2 * D / d' : ℕ) : ℝ))
  have hG_pos : ∀ d' ∈ Finset.Icc 1 D₀, 1 ≤ 2 * D / d' := fun d' hd' => by
    rcases Finset.mem_Icc.mp hd' with ⟨h1, h2⟩
    exact Nat.div_pos (by omega) (by omega)
  have hM_ge : ∀ d' ∈ Finset.Icc 1 D₀,
      (d' : ℝ) * B_jac d' ≤ (D₀ : ℝ) +
        4 * C * K * (4 * (D₀ : ℝ) * (L : ℝ) + ((Nat.log 2 L + 1 : ℕ) : ℝ) * Real.sqrt (L : ℝ) * (2 * (D : ℝ))) := by
    intro d' hd'
    rcases Finset.mem_Icc.mp hd' with ⟨hd1, hd2⟩
    have hd'_le : (d' : ℝ) ≤ (D₀ : ℝ) := by exact_mod_cast hd2
    have hprod : (d' : ℝ) * ((2 * D / d' : ℕ) : ℝ) ≤ 2 * (D : ℝ) := by
      have : d' * (2 * D / d') ≤ 2 * D := Nat.mul_div_le (2 * D) d'
      exact_mod_cast this
    dsimp only [B_jac]
    calc (d' : ℝ) * (1 + 4 * C * K * (4 * (L : ℝ) + ((Nat.log 2 L + 1 : ℕ) : ℝ) * Real.sqrt (L : ℝ) * ((2 * D / d' : ℕ) : ℝ)))
        = (d' : ℝ) + 4 * C * K * (4 * (d' : ℝ) * (L : ℝ) +
            ((Nat.log 2 L + 1 : ℕ) : ℝ) * Real.sqrt (L : ℝ) * ((d' : ℝ) * ((2 * D / d' : ℕ) : ℝ))) := by ring
      _ ≤ (D₀ : ℝ) + 4 * C * K * (4 * (D₀ : ℝ) * (L : ℝ) +
            ((Nat.log 2 L + 1 : ℕ) : ℝ) * Real.sqrt (L : ℝ) * (2 * (D : ℝ))) := by gcongr
  exact primal_jacobi_line_l2_bound hD hD₀ (fun _ _ => by positivity)
    (fun d' hd' f _ => jacobi_l2_quadSieve_linear_Icc (hG_pos d' hd') hC hK
      (hQLS (2 * D / d') (Nat.div_le_self (2 * D) d')) f) hM_ge α


/-! ## Friedlander-Iwaniec 1998 Exported Aliases & Direct Heath-Brown QLS Specialization -/

/-- FI 1998 alias for `primal_jacobi_line_l2_pv`. -/
theorem primal_jacobi_line_l2_pv_FI {L D T_τ D₀ : ℕ} (hD : 1 ≤ D) (hD₀ : 1 ≤ D₀) (hD₀_le : D₀ ≤ 2 * D)
    (α : ℤ × ℤ → ℂ) :
    let Dset := oddSqfDyadicDiv D T_τ
    let L_f := 2 * L + 2
    let M_pv : ℝ := (D₀ : ℝ) * (2 * (L : ℝ) + 1) +
      16 * (T_τ : ℝ) ^ 2 * (D : ℝ) ^ 2 * (Real.log ((2 * (D : ℝ)) ^ 2) + 2)
    let B_tot : ℝ :=
      8 * (T_τ : ℝ) * ((2 / (D₀ : ℝ)) * ((L_f : ℝ) + 12 * (D : ℝ)) ^ 2 +
          48 * (D : ℝ) * ((L_f : ℝ) + 12 * (D : ℝ))) +
      4 * ((L_f : ℝ) + (D₀ : ℝ) ^ 6 / (4 * (L_f : ℝ))) * ((T_τ : ℝ) / (D : ℝ)) * M_pv
    (∑ d ∈ Dset, ∑ t ∈ Finset.range d,
        ‖∑ ab ∈ Finset.Icc (-(L : ℤ)) (L : ℤ) ×ˢ Finset.Icc (-(L : ℤ)) (L : ℤ),
            if (d : ℤ) ∣ (ab.2 - (t : ℤ) * ab.1) then α ab * (jacobiSym ab.1 d : ℂ) else 0‖ ^ 2) ≤
      B_tot * ∑ ab ∈ Finset.Icc (-(L : ℤ)) (L : ℤ) ×ˢ Finset.Icc (-(L : ℤ)) (L : ℤ), ‖α ab‖ ^ 2 :=
  primal_jacobi_line_l2_pv hD hD₀ hD₀_le α

/-- FI 1998 alias for `primal_jacobi_line_l2_qls`. -/
theorem primal_jacobi_line_l2_qls_FI {L D T_τ D₀ : ℕ} (hD : 1 ≤ D) (hD₀ : 1 ≤ D₀) (hD₀_le : D₀ ≤ 2 * D)
    {C K : ℝ} (hC : 0 ≤ C) (hK : 0 ≤ K)
    (hQLS : ∀ G ≤ 2 * D, ∀ M ≤ L, QuadSieveBound M G (C * ((M : ℝ) + (G : ℝ)) * K))
    (α : ℤ × ℤ → ℂ) :
    let Dset := oddSqfDyadicDiv D T_τ
    let L_f := 2 * L + 2
    let M_qls : ℝ := (D₀ : ℝ) +
      4 * C * K * (4 * (D₀ : ℝ) * (L : ℝ) + ((Nat.log 2 L + 1 : ℕ) : ℝ) * Real.sqrt (L : ℝ) * (2 * (D : ℝ)))
    let B_tot : ℝ :=
      8 * (T_τ : ℝ) * ((2 / (D₀ : ℝ)) * ((L_f : ℝ) + 12 * (D : ℝ)) ^ 2 +
          48 * (D : ℝ) * ((L_f : ℝ) + 12 * (D : ℝ))) +
      4 * ((L_f : ℝ) + (D₀ : ℝ) ^ 6 / (4 * (L_f : ℝ))) * ((T_τ : ℝ) / (D : ℝ)) * M_qls
    (∑ d ∈ Dset, ∑ t ∈ Finset.range d,
        ‖∑ ab ∈ Finset.Icc (-(L : ℤ)) (L : ℤ) ×ˢ Finset.Icc (-(L : ℤ)) (L : ℤ),
            if (d : ℤ) ∣ (ab.2 - (t : ℤ) * ab.1) then α ab * (jacobiSym ab.1 d : ℂ) else 0‖ ^ 2) ≤
      B_tot * ∑ ab ∈ Finset.Icc (-(L : ℤ)) (L : ℤ) ×ˢ Finset.Icc (-(L : ℤ)) (L : ℤ), ‖α ab‖ ^ 2 :=
  primal_jacobi_line_l2_qls hD hD₀ hD₀_le hC hK hQLS α

/-- **Ready-to-use Heath-Brown (1995) QLS specialization** of `primal_jacobi_line_l2_qls_FI`:
closes the `hQLS` hypothesis directly using `QuadLargeSieveFI.heath_brown_quad_large_sieve`!
For every `ε > 0`, there exists `C > 0` such that for all `L, D, D₀ ≥ 1` (`D₀ ≤ 2 * D`),
`T_τ : ℕ`, and `α : ℤ × ℤ → ℂ`, the 2D Jacobi line-sum L² norm is bounded with
`K = ((L : ℝ) * (2 * D : ℝ)) ^ ε`. -/
theorem primal_jacobi_line_l2_heath_brown_FI {ε : ℝ} (hε : 0 < ε) :
    ∃ C > 0, ∀ {L D T_τ D₀ : ℕ}, 1 ≤ L → 1 ≤ D → 1 ≤ D₀ → D₀ ≤ 2 * D →
      ∀ (α : ℤ × ℤ → ℂ),
        let Dset := oddSqfDyadicDiv D T_τ
        let L_f := 2 * L + 2
        let K : ℝ := ((L : ℝ) * (2 * (D : ℝ))) ^ ε
        let M_qls : ℝ := (D₀ : ℝ) +
          4 * C * K * (4 * (D₀ : ℝ) * (L : ℝ) +
            ((Nat.log 2 L + 1 : ℕ) : ℝ) * Real.sqrt (L : ℝ) * (2 * (D : ℝ)))
        let B_tot : ℝ :=
          8 * (T_τ : ℝ) * ((2 / (D₀ : ℝ)) * ((L_f : ℝ) + 12 * (D : ℝ)) ^ 2 +
              48 * (D : ℝ) * ((L_f : ℝ) + 12 * (D : ℝ))) +
          4 * ((L_f : ℝ) + (D₀ : ℝ) ^ 6 / (4 * (L_f : ℝ))) * ((T_τ : ℝ) / (D : ℝ)) * M_qls
        (∑ d ∈ Dset, ∑ t ∈ Finset.range d,
            ‖∑ ab ∈ Finset.Icc (-(L : ℤ)) (L : ℤ) ×ˢ Finset.Icc (-(L : ℤ)) (L : ℤ),
                if (d : ℤ) ∣ (ab.2 - (t : ℤ) * ab.1) then α ab * (jacobiSym ab.1 d : ℂ) else 0‖ ^ 2) ≤
          B_tot * ∑ ab ∈ Finset.Icc (-(L : ℤ)) (L : ℤ) ×ˢ Finset.Icc (-(L : ℤ)) (L : ℤ), ‖α ab‖ ^ 2 := by
  obtain ⟨C, hC_pos, hHB⟩ := heath_brown_quad_large_sieve hε
  refine ⟨C, hC_pos, fun {L D T_τ D₀} hL hD hD₀ hD₀_le α => ?_⟩
  set K : ℝ := ((L : ℝ) * (2 * (D : ℝ))) ^ ε
  have hK_nn : 0 ≤ K := by positivity
  have hQLS : ∀ G ≤ 2 * D, ∀ M ≤ L, QuadSieveBound M G (C * ((M : ℝ) + (G : ℝ)) * K) := by
    intro G hG M hM a
    by_cases hM0 : M = 0
    · subst hM0
      have h0 : oddSqf 0 = ∅ := by
        ext m; simp [oddSqf]
      simp only [h0, Finset.sum_empty, Nat.cast_zero, zero_add]
      exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    · by_cases hG0 : G = 0
      · subst hG0
        have h0 : oddSqf 0 = ∅ := by
          ext n; simp [oddSqf]
        simp [h0]
      · have hM1 : 1 ≤ M := Nat.pos_of_ne_zero hM0
        have hG1 : 1 ≤ G := Nat.pos_of_ne_zero hG0
        have hbd := hHB M G hM1 hG1 a
        have hMG_le : (M : ℝ) * (G : ℝ) ≤ (L : ℝ) * (2 * (D : ℝ)) := by
          have hMR : (M : ℝ) ≤ (L : ℝ) := by exact_mod_cast hM
          have hGR : (G : ℝ) ≤ 2 * (D : ℝ) := by exact_mod_cast hG
          exact mul_le_mul hMR hGR (by positivity) (by positivity)
        have hrpow : ((M : ℝ) * (G : ℝ)) ^ ε ≤ K :=
          Real.rpow_le_rpow (by positivity) hMG_le hε.le
        refine hbd.trans ?_
        have hcoeff : C * ((M : ℝ) * (G : ℝ)) ^ ε * ((M : ℝ) + (G : ℝ)) ≤
            C * ((M : ℝ) + (G : ℝ)) * K := by
          have h1 : C * ((M : ℝ) * (G : ℝ)) ^ ε * ((M : ℝ) + (G : ℝ)) ≤
              C * K * ((M : ℝ) + (G : ℝ)) := by gcongr
          linarith
        exact mul_le_mul_of_nonneg_right hcoeff (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  exact primal_jacobi_line_l2_qls_FI hD hD₀ hD₀_le hC_pos.le hK_nn hQLS α

end DualLineOperator

end Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4
