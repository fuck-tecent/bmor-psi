import Mathlib
import Conjectures.Tfc.Remark11SphereTransport

open MeasureTheory Set Filter
open scoped Topology

namespace TfcTf023

abbrev Euc (N : ℕ) := EuclideanSpace ℝ (Fin N)

/-! ### Part 1: Explicit Zonal Harmonic Polynomials on `ℝ^(N+1)` -/

noncomputable def zonalCoeff (N l : ℕ) : ℕ → ℝ
  | 0 => 1
  | s + 1 =>
    -zonalCoeff N l s * (((l - 2 * s : ℕ) : ℝ) * (((l - 2 * s : ℕ) : ℝ) - 1)) /
      (2 * ((s + 1 : ℕ) : ℝ) * (2 * (s : ℝ) + (N : ℝ)))

lemma zonalCoeff_sign_pos {N l : ℕ} (hN : 0 < N) :
    ∀ s : ℕ, 2 * s ≤ l → 0 < (-1 : ℝ) ^ s * zonalCoeff N l s := by
  intro s
  induction s with
  | zero =>
    intro _; simp [zonalCoeff]
  | succ s ih =>
    intro hs
    have hprev := ih (by omega)
    have hnum_pos : 0 < (((l - 2 * s : ℕ) : ℝ) * (((l - 2 * s : ℕ) : ℝ) - 1)) := by
      have h1 : (2 : ℝ) ≤ ((l - 2 * s : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ l - 2 * s)
      nlinarith
    have hden_pos : 0 < 2 * ((s + 1 : ℕ) : ℝ) * (2 * (s : ℝ) + (N : ℝ)) := by
      have hN' : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
      positivity
    have heq : (-1 : ℝ) ^ (s + 1) * zonalCoeff N l (s + 1) =
        ((-1 : ℝ) ^ s * zonalCoeff N l s) *
          (((l - 2 * s : ℕ) : ℝ) * (((l - 2 * s : ℕ) : ℝ) - 1)) /
          (2 * ((s + 1 : ℕ) : ℝ) * (2 * (s : ℝ) + (N : ℝ))) := by
      rw [zonalCoeff, pow_succ]; ring
    rw [heq]
    exact div_pos (mul_pos hprev hnum_pos) hden_pos

noncomputable def rSqPoly (N : ℕ) : MvPolynomial (Fin (N + 1)) ℝ :=
  ∑ i : Fin N, (MvPolynomial.X (Fin.castSucc i)) ^ (2 : ℕ)

noncomputable def zonalHarmonic (N l : ℕ) : MvPolynomial (Fin (N + 1)) ℝ :=
  ∑ s ∈ Finset.range (l / 2 + 1),
    MvPolynomial.C (zonalCoeff N l s) *
      (rSqPoly N) ^ s * (MvPolynomial.X (Fin.last N)) ^ (l - 2 * s)

noncomputable def zonalPoly (N l : ℕ) : Polynomial ℝ :=
  ∑ s ∈ Finset.range (l / 2 + 1),
    Polynomial.C (zonalCoeff N l s) *
      (1 - Polynomial.X ^ (2 : ℕ)) ^ s * Polynomial.X ^ (l - 2 * s)

lemma rSqPoly_isHomogeneous (N : ℕ) : (rSqPoly N).IsHomogeneous 2 := by
  unfold rSqPoly
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun i _ => ?_
  simpa using (MvPolynomial.isHomogeneous_X ℝ (Fin.castSucc i)).pow 2

lemma zonalHarmonic_isHomogeneous (N l : ℕ) : (zonalHarmonic N l).IsHomogeneous l := by
  unfold zonalHarmonic
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun s hs => ?_
  have hs_le : 2 * s ≤ l := by have := Finset.mem_range.mp hs; omega
  have h1 : (MvPolynomial.C (zonalCoeff N l s) * (rSqPoly N) ^ s).IsHomogeneous (0 + 2 * s) :=
    (MvPolynomial.isHomogeneous_C _ _).mul ((rSqPoly_isHomogeneous N).pow s)
  have h2 : ((MvPolynomial.X (Fin.last N) : MvPolynomial (Fin (N + 1)) ℝ) ^ (l - 2 * s)).IsHomogeneous
      (l - 2 * s) := by
    simpa using (MvPolynomial.isHomogeneous_X ℝ (Fin.last N)).pow (l - 2 * s)
  have h3 := h1.mul h2
  rwa [show 0 + 2 * s + (l - 2 * s) = l by omega] at h3

lemma pderiv_rSqPoly_last (N : ℕ) :
    MvPolynomial.pderiv (Fin.last N) (rSqPoly N) = 0 := by
  unfold rSqPoly
  rw [map_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [Derivation.leibniz_pow, MvPolynomial.pderiv_X]
  simp [Fin.castSucc_ne_last]

lemma pderiv_rSqPoly_castSucc (N : ℕ) (i : Fin N) :
    MvPolynomial.pderiv (Fin.castSucc i) (rSqPoly N) =
      MvPolynomial.C (2 : ℝ) * MvPolynomial.X (Fin.castSucc i) := by
  unfold rSqPoly
  rw [map_sum, Finset.sum_eq_single i]
  · rw [Derivation.leibniz_pow, MvPolynomial.pderiv_X_self]
    simp [smul_eq_mul, nsmul_eq_mul, map_ofNat]
  · intro j _ hji
    rw [Derivation.leibniz_pow, MvPolynomial.pderiv_X]
    have hne : Fin.castSucc j ≠ Fin.castSucc i := fun h => hji (Fin.castSucc_injective N h)
    simp [hne]
  · intro hi; exact absurd (Finset.mem_univ i) hi

lemma pderiv_pow_rSqPoly_last (N s : ℕ) :
    MvPolynomial.pderiv (Fin.last N) ((rSqPoly N) ^ s) = 0 := by
  rw [Derivation.leibniz_pow, pderiv_rSqPoly_last]
  simp

lemma pderiv_pow_X_last_castSucc (N k : ℕ) (i : Fin N) :
    MvPolynomial.pderiv (Fin.castSucc i)
      ((MvPolynomial.X (Fin.last N) : MvPolynomial (Fin (N + 1)) ℝ) ^ k) = 0 := by
  rw [Derivation.leibniz_pow, MvPolynomial.pderiv_X]
  simp [(Fin.castSucc_ne_last i).symm]

lemma laplacian_rSqPoly_pow (N s : ℕ) :
    ∑ i : Fin N, MvPolynomial.pderiv (Fin.castSucc i)
      (MvPolynomial.pderiv (Fin.castSucc i) ((rSqPoly N) ^ s)) =
      if s = 0 then 0 else MvPolynomial.C (2 * (s : ℝ) * (2 * (s : ℝ) + (N : ℝ) - 2)) *
        (rSqPoly N) ^ (s - 1) := by
  cases s with
  | zero => simp
  | succ s =>
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    have h1 : ∀ i : Fin N, MvPolynomial.pderiv (Fin.castSucc i) ((rSqPoly N) ^ (s + 1)) =
        MvPolynomial.C (2 * ((s + 1 : ℕ) : ℝ)) * (rSqPoly N) ^ s * MvPolynomial.X (Fin.castSucc i) := by
      intro i
      rw [Derivation.leibniz_pow, pderiv_rSqPoly_castSucc]
      simp only [Nat.add_sub_cancel, smul_eq_mul, nsmul_eq_mul, Nat.cast_add, Nat.cast_one,
        map_mul, map_add, map_one, map_ofNat, map_natCast]
      ring
    have h2 : ∀ i : Fin N, MvPolynomial.pderiv (Fin.castSucc i)
        (MvPolynomial.pderiv (Fin.castSucc i) ((rSqPoly N) ^ (s + 1))) =
        MvPolynomial.C (2 * ((s + 1 : ℕ) : ℝ)) * (rSqPoly N) ^ s +
        (if s = 0 then 0 else
          MvPolynomial.C (4 * ((s + 1 : ℕ) : ℝ) * (s : ℝ)) * (rSqPoly N) ^ (s - 1) *
            (MvPolynomial.X (Fin.castSucc i)) ^ (2 : ℕ)) := by
      intro i
      rw [h1 i, Derivation.leibniz, Derivation.leibniz, MvPolynomial.pderiv_C, smul_zero, add_zero,
        MvPolynomial.pderiv_X_self, smul_eq_mul, smul_eq_mul, smul_eq_mul, mul_one]
      cases s with
      | zero => simp
      | succ t =>
        simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
        rw [Derivation.leibniz_pow, pderiv_rSqPoly_castSucc]
        simp only [Nat.add_sub_cancel, smul_eq_mul, nsmul_eq_mul, Nat.cast_add, Nat.cast_one,
          map_mul, map_add, map_one, map_ofNat, map_natCast]
        ring
    simp_rw [h2, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    cases s with
    | zero =>
      simp only [↓reduceIte, Finset.sum_const_zero, add_zero, pow_zero, mul_one,
        map_mul, map_add, map_sub, map_ofNat, map_natCast]
      ring
    | succ t =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      rw [← Finset.mul_sum]
      change (N : MvPolynomial (Fin (N + 1)) ℝ) *
          (MvPolynomial.C (2 * ((t + 1 + 1 : ℕ) : ℝ)) * rSqPoly N ^ (t + 1)) +
        MvPolynomial.C (4 * ((t + 1 + 1 : ℕ) : ℝ) * ((t + 1 : ℕ) : ℝ)) *
          rSqPoly N ^ t * rSqPoly N = _
      rw [pow_succ (rSqPoly N) t]
      simp only [Nat.cast_add, Nat.cast_one, map_mul, map_add, map_sub, map_one, map_ofNat,
        map_natCast]
      ring

lemma pderiv2_X_last_pow (N k : ℕ) :
    MvPolynomial.pderiv (Fin.last N)
      (MvPolynomial.pderiv (Fin.last N) ((MvPolynomial.X (Fin.last N) : MvPolynomial (Fin (N + 1)) ℝ) ^ k)) =
      if k < 2 then 0 else MvPolynomial.C ((k : ℝ) * ((k : ℝ) - 1)) *
        (MvPolynomial.X (Fin.last N)) ^ (k - 2) := by
  cases k with
  | zero => simp
  | succ m =>
    cases m with
    | zero => simp
    | succ r =>
      have hge : ¬ (r + 2 < 2) := by omega
      simp only [hge, ↓reduceIte]
      have hsub1 : r + 2 - 1 = r + 1 := by omega
      have hsub2 : r + 2 - 2 = r := by omega
      rw [Derivation.leibniz_pow, MvPolynomial.pderiv_X_self, hsub1, hsub2]
      simp only [smul_eq_mul, nsmul_eq_mul, mul_one]
      rw [show ((r + 2 : ℕ) : MvPolynomial (Fin (N + 1)) ℝ) = MvPolynomial.C ((r + 2 : ℕ) : ℝ) by
            rw [map_natCast],
        Derivation.leibniz, MvPolynomial.pderiv_C, smul_zero, add_zero, smul_eq_mul,
        Derivation.leibniz_pow, MvPolynomial.pderiv_X_self]
      simp only [Nat.add_sub_cancel, smul_eq_mul, nsmul_eq_mul, mul_one,
        Nat.cast_add, Nat.cast_one, map_mul, map_add, map_sub, map_one, map_natCast]
      ring

lemma zonalHarmonic_harmonic {N l : ℕ} (hN : 0 < N) :
    ∑ i : Fin (N + 1), MvPolynomial.pderiv i (MvPolynomial.pderiv i (zonalHarmonic N l)) = 0 := by
  unfold zonalHarmonic
  simp_rw [map_sum]
  rw [Finset.sum_comm]
  have hterm : ∀ s ∈ Finset.range (l / 2 + 1),
      ∑ i : Fin (N + 1), MvPolynomial.pderiv i (MvPolynomial.pderiv i
        (MvPolynomial.C (zonalCoeff N l s) * rSqPoly N ^ s * MvPolynomial.X (Fin.last N) ^ (l - 2 * s))) =
      (if s = 0 then 0 else
        MvPolynomial.C (zonalCoeff N l s * (2 * (s : ℝ) * (2 * (s : ℝ) + (N : ℝ) - 2))) *
          rSqPoly N ^ (s - 1) * MvPolynomial.X (Fin.last N) ^ (l - 2 * s)) +
      (if l - 2 * s < 2 then 0 else
        MvPolynomial.C (zonalCoeff N l s * (((l - 2 * s : ℕ) : ℝ) * (((l - 2 * s : ℕ) : ℝ) - 1))) *
          rSqPoly N ^ s * MvPolynomial.X (Fin.last N) ^ (l - 2 * s - 2)) := by
    intro s _
    rw [Fin.sum_univ_castSucc]
    have hcast_part : ∀ i : Fin N,
        MvPolynomial.pderiv (Fin.castSucc i) (MvPolynomial.pderiv (Fin.castSucc i)
          (MvPolynomial.C (zonalCoeff N l s) * rSqPoly N ^ s * MvPolynomial.X (Fin.last N) ^ (l - 2 * s))) =
        MvPolynomial.C (zonalCoeff N l s) *
          (MvPolynomial.pderiv (Fin.castSucc i) (MvPolynomial.pderiv (Fin.castSucc i) (rSqPoly N ^ s))) *
          MvPolynomial.X (Fin.last N) ^ (l - 2 * s) := by
      intro i
      simp only [Derivation.leibniz, pderiv_pow_X_last_castSucc, MvPolynomial.pderiv_C,
        zero_add, add_zero, smul_eq_mul, mul_zero]
      ring
    have hlast_part :
        MvPolynomial.pderiv (Fin.last N) (MvPolynomial.pderiv (Fin.last N)
          (MvPolynomial.C (zonalCoeff N l s) * rSqPoly N ^ s * MvPolynomial.X (Fin.last N) ^ (l - 2 * s))) =
        MvPolynomial.C (zonalCoeff N l s) * rSqPoly N ^ s *
          MvPolynomial.pderiv (Fin.last N) (MvPolynomial.pderiv (Fin.last N) (MvPolynomial.X (Fin.last N) ^ (l - 2 * s))) := by
      simp only [Derivation.leibniz, pderiv_pow_rSqPoly_last, MvPolynomial.pderiv_C,
        smul_eq_mul, add_zero, mul_zero]
    simp_rw [hcast_part, ← Finset.sum_mul, ← Finset.mul_sum, laplacian_rSqPoly_pow,
      hlast_part, pderiv2_X_last_pow]
    congr 1
    · split_ifs
      · simp
      · simp only [map_mul]; ring
    · split_ifs
      · simp
      · simp only [map_mul]; ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
  have hsum1 : ∑ s ∈ Finset.range (l / 2 + 1),
      (if s = 0 then (0 : MvPolynomial (Fin (N + 1)) ℝ) else
        MvPolynomial.C (zonalCoeff N l s * (2 * (s : ℝ) * (2 * (s : ℝ) + (N : ℝ) - 2))) *
          rSqPoly N ^ (s - 1) * MvPolynomial.X (Fin.last N) ^ (l - 2 * s)) =
      ∑ t ∈ Finset.range (l / 2),
        MvPolynomial.C (zonalCoeff N l (t + 1) * (2 * ((t + 1 : ℕ) : ℝ) * (2 * (t : ℝ) + (N : ℝ)))) *
          rSqPoly N ^ t * MvPolynomial.X (Fin.last N) ^ (l - 2 * t - 2) := by
    rw [Finset.sum_range_succ']
    simp only [↓reduceIte, add_zero, Nat.succ_ne_zero, Nat.add_sub_cancel]
    refine Finset.sum_congr rfl fun t _ => ?_
    have heq1 : 2 * ((t + 1 : ℕ) : ℝ) * (2 * ((t + 1 : ℕ) : ℝ) + (N : ℝ) - 2) =
        2 * ((t + 1 : ℕ) : ℝ) * (2 * (t : ℝ) + (N : ℝ)) := by push_cast; ring
    have heq2 : l - 2 * (t + 1) = l - 2 * t - 2 := by omega
    rw [heq1, heq2]
  have hsum2 : ∑ s ∈ Finset.range (l / 2 + 1),
      (if l - 2 * s < 2 then (0 : MvPolynomial (Fin (N + 1)) ℝ) else
        MvPolynomial.C (zonalCoeff N l s * (((l - 2 * s : ℕ) : ℝ) * (((l - 2 * s : ℕ) : ℝ) - 1))) *
          rSqPoly N ^ s * MvPolynomial.X (Fin.last N) ^ (l - 2 * s - 2)) =
      ∑ t ∈ Finset.range (l / 2),
        MvPolynomial.C (zonalCoeff N l t * (((l - 2 * t : ℕ) : ℝ) * (((l - 2 * t : ℕ) : ℝ) - 1))) *
          rSqPoly N ^ t * MvPolynomial.X (Fin.last N) ^ (l - 2 * t - 2) := by
    rw [Finset.sum_range_succ]
    have hlast_lt : l - 2 * (l / 2) < 2 := by omega
    simp only [hlast_lt, ↓reduceIte, add_zero]
    refine Finset.sum_congr rfl fun t ht => ?_
    have hge : ¬ (l - 2 * t < 2) := by have := Finset.mem_range.mp ht; omega
    simp only [hge, ↓reduceIte]
  rw [hsum1, hsum2, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun t _ => ?_
  have hden : 2 * ((t + 1 : ℕ) : ℝ) * (2 * (t : ℝ) + (N : ℝ)) ≠ 0 := by
    have hN' : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
    positivity
  have hcancel : zonalCoeff N l (t + 1) * (2 * ((t + 1 : ℕ) : ℝ) * (2 * (t : ℝ) + (N : ℝ))) +
      zonalCoeff N l t * (((l - 2 * t : ℕ) : ℝ) * (((l - 2 * t : ℕ) : ℝ) - 1)) = 0 := by
    rw [zonalCoeff, div_mul_cancel₀ _ hden]
    ring
  calc _ = MvPolynomial.C (zonalCoeff N l (t + 1) * (2 * ((t + 1 : ℕ) : ℝ) * (2 * (t : ℝ) + (N : ℝ))) +
          zonalCoeff N l t * (((l - 2 * t : ℕ) : ℝ) * (((l - 2 * t : ℕ) : ℝ) - 1))) *
          rSqPoly N ^ t * MvPolynomial.X (Fin.last N) ^ (l - 2 * t - 2) := by rw [map_add]; ring
    _ = 0 := by rw [hcancel, map_zero, zero_mul, zero_mul]

lemma zonalHarmonic_eval_sphere {N l : ℕ} (y : Metric.sphere (0 : Euc (N + 1)) 1) :
    MvPolynomial.eval (fun i => (y : Euc (N + 1)) i) (zonalHarmonic N l) =
      (zonalPoly N l).eval ((y : Euc (N + 1)) (Fin.last N)) := by
  have hy_norm : ‖(y : Euc (N + 1))‖ = 1 := by
    simp
  have hr2 : MvPolynomial.eval (fun i => (y : Euc (N + 1)) i) (rSqPoly N) =
      1 - ((y : Euc (N + 1)) (Fin.last N)) ^ (2 : ℕ) := by
    unfold rSqPoly
    rw [map_sum]
    have hsq := TfcRemark11SphereAux.norm_sq_euc (y : Euc (N + 1))
    rw [hy_norm, one_pow, Fin.sum_univ_castSucc] at hsq
    simp only [map_pow, MvPolynomial.eval_X]
    linarith
  unfold zonalHarmonic zonalPoly
  have hpol_sum : (∑ s ∈ Finset.range (l / 2 + 1),
      Polynomial.C (zonalCoeff N l s) * (1 - Polynomial.X ^ (2 : ℕ)) ^ s * Polynomial.X ^ (l - 2 * s)).eval
      ((y : Euc (N + 1)) (Fin.last N)) =
      ∑ s ∈ Finset.range (l / 2 + 1),
        (Polynomial.C (zonalCoeff N l s) * (1 - Polynomial.X ^ (2 : ℕ)) ^ s * Polynomial.X ^ (l - 2 * s)).eval
          ((y : Euc (N + 1)) (Fin.last N)) :=
    map_sum (Polynomial.evalRingHom ((y : Euc (N + 1)) (Fin.last N))) _ _
  rw [map_sum, hpol_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  simp only [map_mul, map_pow, MvPolynomial.eval_C, MvPolynomial.eval_X,
    Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_sub,
    Polynomial.eval_one, Polynomial.eval_X, hr2]

lemma zonalPoly_zero (N : ℕ) : zonalPoly N 0 = 1 := by
  simp [zonalPoly, zonalCoeff]

lemma zonalPoly_one (N : ℕ) : zonalPoly N 1 = Polynomial.X := by
  simp [zonalPoly, zonalCoeff]

lemma zonalPoly_natDegree_and_coeff {N l : ℕ} (hN : 0 < N) :
    (zonalPoly N l).natDegree = l ∧ 0 < (zonalPoly N l).coeff l := by
  have h1X2_deg : (1 - (Polynomial.X : Polynomial ℝ) ^ (2 : ℕ)).natDegree ≤ 2 := by
    refine (Polynomial.natDegree_sub_le _ _).trans ?_
    simp
  have hpow_deg : ∀ k : ℕ, ((1 - (Polynomial.X : Polynomial ℝ) ^ (2 : ℕ)) ^ k).natDegree ≤ 2 * k := by
    intro k
    calc ((1 - (Polynomial.X : Polynomial ℝ) ^ (2 : ℕ)) ^ k).natDegree
        ≤ k * (1 - (Polynomial.X : Polynomial ℝ) ^ (2 : ℕ)).natDegree := Polynomial.natDegree_pow_le
      _ ≤ k * 2 := Nat.mul_le_mul_left k h1X2_deg
      _ = 2 * k := mul_comm k 2
  have hterm_deg : ∀ s ∈ Finset.range (l / 2 + 1),
      (Polynomial.C (zonalCoeff N l s) * (1 - Polynomial.X ^ (2 : ℕ)) ^ s *
        Polynomial.X ^ (l - 2 * s)).natDegree ≤ l := by
    intro s hs
    have hs_le : 2 * s ≤ l := by have := Finset.mem_range.mp hs; omega
    have h1 : (Polynomial.C (zonalCoeff N l s) * (1 - Polynomial.X ^ (2 : ℕ)) ^ s).natDegree ≤ 2 * s :=
      (Polynomial.natDegree_C_mul_le _ _).trans (hpow_deg s)
    have h2 : ((Polynomial.X : Polynomial ℝ) ^ (l - 2 * s)).natDegree ≤ l - 2 * s := by simp
    calc (Polynomial.C (zonalCoeff N l s) * (1 - Polynomial.X ^ (2 : ℕ)) ^ s *
            Polynomial.X ^ (l - 2 * s)).natDegree
        ≤ (Polynomial.C (zonalCoeff N l s) * (1 - Polynomial.X ^ (2 : ℕ)) ^ s).natDegree +
            ((Polynomial.X : Polynomial ℝ) ^ (l - 2 * s)).natDegree := Polynomial.natDegree_mul_le
      _ ≤ 2 * s + (l - 2 * s) := Nat.add_le_add h1 h2
      _ = l := by omega
  have hpow_coeff : ∀ k : ℕ, ((1 - (Polynomial.X : Polynomial ℝ) ^ (2 : ℕ)) ^ k).coeff (2 * k) = (-1 : ℝ) ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, mul_sub, mul_one, Polynomial.coeff_sub,
        show 2 * (k + 1) = 2 * k + 2 by omega, Polynomial.coeff_mul_X_pow]
      have hzero : ((1 - (Polynomial.X : Polynomial ℝ) ^ (2 : ℕ)) ^ k).coeff (2 * k + 2) = 0 :=
        Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (hpow_deg k) (by omega))
      rw [hzero, zero_sub, ih, pow_succ]
      ring
  have hcoeff_term : ∀ s ∈ Finset.range (l / 2 + 1),
      (Polynomial.C (zonalCoeff N l s) * (1 - Polynomial.X ^ (2 : ℕ)) ^ s *
        Polynomial.X ^ (l - 2 * s)).coeff l = (-1 : ℝ) ^ s * zonalCoeff N l s := by
    intro s hs
    have hs_le : 2 * s ≤ l := by have := Finset.mem_range.mp hs; omega
    have hidx : 2 * s + (l - 2 * s) = l := by omega
    have hstep : (Polynomial.C (zonalCoeff N l s) * (1 - Polynomial.X ^ (2 : ℕ)) ^ s *
        Polynomial.X ^ (l - 2 * s)).coeff l =
        (Polynomial.C (zonalCoeff N l s) * (1 - Polynomial.X ^ (2 : ℕ)) ^ s *
          Polynomial.X ^ (l - 2 * s)).coeff (2 * s + (l - 2 * s)) := by rw [hidx]
    rw [hstep, Polynomial.coeff_mul_X_pow, Polynomial.coeff_C_mul, hpow_coeff s, mul_comm]
  have hcoeff_pos : 0 < (zonalPoly N l).coeff l := by
    unfold zonalPoly
    have hsum_coeff : (∑ s ∈ Finset.range (l / 2 + 1),
        Polynomial.C (zonalCoeff N l s) * (1 - Polynomial.X ^ (2 : ℕ)) ^ s *
          Polynomial.X ^ (l - 2 * s)).coeff l =
        ∑ s ∈ Finset.range (l / 2 + 1),
          (Polynomial.C (zonalCoeff N l s) * (1 - Polynomial.X ^ (2 : ℕ)) ^ s *
            Polynomial.X ^ (l - 2 * s)).coeff l :=
      map_sum (Polynomial.lcoeff ℝ l) _ _
    rw [hsum_coeff, Finset.sum_congr rfl hcoeff_term]
    exact Finset.sum_pos (fun s hs => zonalCoeff_sign_pos hN s (by have := Finset.mem_range.mp hs; omega))
      ⟨0, Finset.mem_range.mpr (by omega)⟩
  refine ⟨?_, hcoeff_pos⟩
  apply le_antisymm
  · exact Polynomial.natDegree_sum_le_of_forall_le _ _ hterm_deg
  · exact Polynomial.le_natDegree_of_ne_zero hcoeff_pos.ne'

/-! ### Part 2: Zonal Spectral Uniqueness on `S^N` -/

theorem sphere_zonal_eigenspace_one {N : ℕ} {α : ℝ} (hN : 0 < N) (hα0 : 0 < α) (hαn : α < (N : ℝ))
    (F : Metric.sphere (0 : Euc (N + 1)) 1 → ℝ) (hF_cont : Continuous F)
    (φ : ℝ → ℝ) (hφ_cont : ContinuousOn φ (Set.Icc (-1 : ℝ) 1))
    (hF_zonal : ∀ y : Metric.sphere (0 : Euc (N + 1)) 1, F y = φ ((y : Euc (N + 1)) (Fin.last N)))
    (heig :
      let S := Metric.sphere (0 : Euc (N + 1)) 1
      let σ := (volume : Measure (Euc (N + 1))).toSphere
      let μ : Measure S := (σ Set.univ)⁻¹ • σ
      let m := (N : ℝ) - α
      let β := m / 2
      let k1 : ℝ := β / ((N : ℝ) - β)
      let chord : S → S → ℝ := fun x y => if x = y then 0 else ‖(x : Euc (N + 1)) - (y : Euc (N + 1))‖ ^ (-m)
      let np : S := ⟨TfcRemark11SphereAux.northPole N, TfcRemark11SphereAux.northPole_mem_sphere⟩
      let L : ℝ := ∫ y : S, chord np y ∂μ
      ∀ᵐ x : S ∂μ, (∫ y : S, chord x y * F y ∂μ) / L = k1 * F x) :
    ∃ γ : ℝ, ∀ y : Metric.sphere (0 : Euc (N + 1)) 1,
      F y = γ * (y : Euc (N + 1)) (Fin.last N) := by
  let S := Metric.sphere (0 : Euc (N + 1)) 1
  let σ := (volume : Measure (Euc (N + 1))).toSphere
  let μ : Measure S := (σ Set.univ)⁻¹ • σ
  let m := (N : ℝ) - α
  let β := m / 2
  let k : ℕ → ℝ := fun l => ∏ j ∈ Finset.range l, ((j : ℝ) + β) / ((j : ℝ) + (N : ℝ) - β)
  let chord : S → S → ℝ := fun x y => if x = y then 0 else ‖(x : Euc (N + 1)) - (y : Euc (N + 1))‖ ^ (-m)
  let np : S := ⟨TfcRemark11SphereAux.northPole N, TfcRemark11SphereAux.northPole_mem_sphere⟩
  let L : ℝ := ∫ y : S, chord np y ∂μ
  let op : (S → ℝ) → S → ℝ := fun G x => (∫ y : S, chord x y * G y ∂μ) / L
  have hlast_cont : Continuous (fun y : S => (y : Euc (N + 1)) (Fin.last N)) :=
    (EuclideanSpace.proj (Fin.last N)).continuous.comp continuous_subtype_val
  have hR := Conjectures.Tfc.Remark11SphereTransport N α hN hα0 hαn
  dsimp only at hR
  obtain ⟨_, _, _, hk_prop, hspec, _⟩ := hR
  obtain ⟨hL_pos, heig_harm⟩ := hspec np
  have hσ_pos : 0 < (σ Set.univ).toReal := by
    have h1 : σ Set.univ ≠ 0 := by
      intro h0
      have hL0 : L = 0 := by simp [L, μ, h0]
      linarith
    exact ENNReal.toReal_pos h1 (measure_ne_top σ Set.univ)
  have hprob : IsProbabilityMeasure μ := by
    constructor
    dsimp only [μ]
    rw [smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel]
    · intro h0; exact absurd (by simp [h0] : (σ Set.univ).toReal = 0) hσ_pos.ne'
    · exact measure_ne_top σ Set.univ
  have hk1_eq : k 1 = β / ((N : ℝ) - β) := by simp [k]
  have hk_strictAnti : StrictAnti k := strictAnti_nat_of_succ_lt fun l => (hk_prop l).2
  have hchord_symm : ∀ x y : S, chord x y = chord y x := by
    intro x y; dsimp only [chord]
    by_cases hxy : x = y
    · subst hxy; simp
    · have hyx : y ≠ x := Ne.symm hxy
      simp only [hxy, hyx, ↓reduceIte, norm_sub_rev]
  have hchord_nonneg : ∀ x y : S, 0 ≤ chord x y := by
    intro x y; dsimp only [chord]; split_ifs
    · exact le_rfl
    · exact Real.rpow_nonneg (norm_nonneg _) _
  have hchord_meas : Measurable (Function.uncurry chord) := by
    have hdiag : MeasurableSet {p : S × S | p.1 = p.2} := isClosed_diagonal.measurableSet
    refine Measurable.ite hdiag measurable_const ?_
    exact ((continuous_subtype_val.comp continuous_fst).sub
      (continuous_subtype_val.comp continuous_snd)).norm.measurable.pow_const (-m)
  have hchord_int_x : ∀ x : S, Integrable (fun y : S => chord x y) μ ∧ (∫ y : S, chord x y ∂μ) = L := by
    intro x
    have hx_norm : ‖(x : Euc (N + 1))‖ = 1 := by simp
    have hnp_norm : ‖(np : Euc (N + 1))‖ = 1 := TfcRemark11SphereAux.norm_northPole
    let U := TfcRemark11SphereAux.householderIso (np : Euc (N + 1)) (x : Euc (N + 1)) hnp_norm hx_norm
    let fU := TfcRemark11SphereAux.sphereMapOfIso U
    let fUinv := TfcRemark11SphereAux.sphereMapOfIso U.symm
    let eU : S ≃ᵐ S :=
      { toFun := fU
        invFun := fUinv
        left_inv := fun y => Subtype.ext (U.symm_apply_apply y.1)
        right_inv := fun y => Subtype.ext (U.apply_symm_apply y.1)
        measurable_toFun := (U.continuous.comp continuous_subtype_val).subtype_mk _ |>.measurable
        measurable_invFun := (U.symm.continuous.comp continuous_subtype_val).subtype_mk _ |>.measurable }
    have hmp_σ : MeasurePreserving eU σ σ := TfcRemark11SphereAux.measurePreserving_toSphere_of_iso U
    have hmp : MeasurePreserving eU μ μ := hmp_σ.smul_measure (σ Set.univ)⁻¹
    have hU_np : eU np = x := by
      apply Subtype.ext
      exact TfcRemark11SphereAux.householderIso_apply (np : Euc (N + 1)) (x : Euc (N + 1)) hnp_norm hx_norm
    have hcomp : ∀ y : S, chord x (eU y) = chord np y := by
      intro y
      dsimp only [chord]
      rw [← hU_np]
      by_cases hny : np = y
      · subst hny; simp
      · have hne : eU np ≠ eU y := fun h => hny (eU.injective h)
        simp only [hny, hne, ↓reduceIte]
        have hdist : ‖(eU np : Euc (N + 1)) - (eU y : Euc (N + 1))‖ =
            ‖(np : Euc (N + 1)) - (y : Euc (N + 1))‖ := by
          change ‖U (np : Euc (N + 1)) - U (y : Euc (N + 1))‖ = _
          rw [← map_sub, U.norm_map]
        rw [hdist]
    have hnp_int : Integrable (fun y : S => chord np y) μ :=
      Integrable.of_integral_ne_zero hL_pos.ne'
    have h_eq : ∫ y : S, chord x y ∂μ = L := by
      rw [← hmp.integral_comp' (g := fun y => chord x y)]
      simp_rw [hcomp]
      rfl
    have hint_x : Integrable (fun y : S => chord x y) μ := by
      have h1 : Integrable (fun y : S => chord x (eU y)) μ := by simpa only [hcomp] using hnp_int
      exact (hmp.integrable_comp_emb eU.measurableEmbedding).mp h1
    exact ⟨hint_x, h_eq⟩
  have hop_symm : ∀ G₁ G₂ : S → ℝ, Continuous G₁ → Continuous G₂ →
      ∫ x : S, op G₁ x * G₂ x ∂μ = ∫ x : S, G₁ x * op G₂ x ∂μ := by
    intro G₁ G₂ hG₁ hG₂
    obtain ⟨M₁, hM₁⟩ := isCompact_univ.exists_bound_of_continuousOn hG₁.continuousOn
    obtain ⟨M₂, hM₂⟩ := isCompact_univ.exists_bound_of_continuousOn hG₂.continuousOn
    have hprod_int : Integrable (fun p : S × S => chord p.1 p.2 * G₁ p.2 * G₂ p.1) (μ.prod μ) := by
      rw [integrable_prod_iff]
      · refine ⟨Eventually.of_forall fun x => ?_, ?_⟩
        · have hmeas_y : Measurable (fun y : S => chord x y * G₁ y * G₂ x) :=
            ((hchord_meas.comp (measurable_const.prodMk measurable_id)).mul hG₁.measurable).mul measurable_const
          refine ((hchord_int_x x).1.const_mul (|M₁| * |M₂|)).mono' hmeas_y.aestronglyMeasurable
            (Eventually.of_forall fun y => ?_)
          dsimp only
          rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (hchord_nonneg x y)]
          have hb1 : |G₁ y| ≤ |M₁| := (hM₁ y (Set.mem_univ y)).trans (le_abs_self M₁)
          have hb2 : |G₂ x| ≤ |M₂| := (hM₂ x (Set.mem_univ x)).trans (le_abs_self M₂)
          have := mul_le_mul hb1 hb2 (abs_nonneg _) (abs_nonneg _)
          nlinarith [hchord_nonneg x y]
        · refine (integrable_const (|M₁| * |M₂| * L)).mono' ?_ (Eventually.of_forall fun x => ?_)
          · exact ((((hchord_meas.mul (hG₁.measurable.comp measurable_snd)).mul
              (hG₂.measurable.comp measurable_fst)).norm).aestronglyMeasurable).integral_prod_right'
          · dsimp only
            rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
            calc ∫ y : S, ‖chord x y * G₁ y * G₂ x‖ ∂μ
                ≤ ∫ y : S, (|M₁| * |M₂|) * chord x y ∂μ := by
                  refine integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
                    ((hchord_int_x x).1.const_mul _) (Eventually.of_forall fun y => ?_)
                  dsimp only
                  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (hchord_nonneg x y)]
                  have hb1 : |G₁ y| ≤ |M₁| := (hM₁ y (Set.mem_univ y)).trans (le_abs_self M₁)
                  have hb2 : |G₂ x| ≤ |M₂| := (hM₂ x (Set.mem_univ x)).trans (le_abs_self M₂)
                  have := mul_le_mul hb1 hb2 (abs_nonneg _) (abs_nonneg _)
                  nlinarith [hchord_nonneg x y]
              _ = |M₁| * |M₂| * L := by rw [integral_const_mul, (hchord_int_x x).2]
      · exact (((hchord_meas.mul (hG₁.measurable.comp measurable_snd)).mul
          (hG₂.measurable.comp measurable_fst)).aestronglyMeasurable)
    have hLhs : ∫ x : S, op G₁ x * G₂ x ∂μ =
        (∫ x : S, ∫ y : S, chord x y * G₁ y * G₂ x ∂μ ∂μ) / L := by
      dsimp only [op]
      have h1 : ∀ x : S, (∫ y : S, chord x y * G₁ y ∂μ) / L * G₂ x =
          (∫ y : S, chord x y * G₁ y * G₂ x ∂μ) / L := fun x => by
        rw [div_mul_eq_mul_div, ← integral_mul_const]
      simp_rw [h1, integral_div]
    have hRhs : ∫ x : S, G₁ x * op G₂ x ∂μ =
        (∫ x : S, ∫ y : S, chord x y * G₁ x * G₂ y ∂μ ∂μ) / L := by
      dsimp only [op]
      have h1 : ∀ x : S, G₁ x * ((∫ y : S, chord x y * G₂ y ∂μ) / L) =
          (∫ y : S, chord x y * G₁ x * G₂ y ∂μ) / L := fun x => by
        rw [← mul_div_assoc, ← integral_const_mul]
        congr 1
        refine integral_congr_ae (Eventually.of_forall fun y => by ring)
      simp_rw [h1, integral_div]
    rw [hLhs, hRhs]
    congr 1
    rw [integral_integral_swap hprod_int]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    dsimp only
    rw [hchord_symm x y]
  have hzonal_eig : ∀ (l : ℕ) (x : S),
      op (fun y : S => (zonalPoly N l).eval ((y : Euc (N + 1)) (Fin.last N))) x =
      k l * (zonalPoly N l).eval ((x : Euc (N + 1)) (Fin.last N)) := by
    intro l x
    have h1 := heig_harm l (zonalHarmonic N l) (zonalHarmonic_isHomogeneous N l)
      (zonalHarmonic_harmonic hN) x
    simpa only [zonalHarmonic_eval_sphere] using h1
  have hF_orth : ∀ l : ℕ, l ≠ 1 →
      ∫ x : S, F x * (zonalPoly N l).eval ((x : Euc (N + 1)) (Fin.last N)) ∂μ = 0 := by
    intro l hl
    let Q : S → ℝ := fun y => (zonalPoly N l).eval ((y : Euc (N + 1)) (Fin.last N))
    have hQ_cont : Continuous Q := (zonalPoly N l).continuous.comp hlast_cont
    have h1 : ∫ x : S, op F x * Q x ∂μ = k 1 * ∫ x : S, F x * Q x ∂μ := by
      rw [← integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards [heig] with x hx
      have hx' : op F x = k 1 * F x := by dsimp only [op]; rw [hk1_eq]; exact hx
      rw [hx']
      ring
    have h2 : ∫ x : S, F x * op Q x ∂μ = k l * ∫ x : S, F x * Q x ∂μ := by
      rw [← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      dsimp only
      rw [hzonal_eig l x]; ring
    have h3 : k 1 * ∫ x : S, F x * Q x ∂μ = k l * ∫ x : S, F x * Q x ∂μ := by
      rw [← h1, hop_symm F Q hF_cont hQ_cont, h2]
    have hkne : k 1 - k l ≠ 0 := by
      rcases lt_or_gt_of_ne hl with hlt | hgt
      · exact (sub_neg.mpr (hk_strictAnti hlt)).ne
      · exact (sub_pos.mpr (hk_strictAnti hgt)).ne'
    exact (mul_eq_zero.mp (by linarith : (k 1 - k l) * ∫ x : S, F x * Q x ∂μ = 0)).resolve_left hkne
  have hX_orth : ∀ l : ℕ, l ≠ 1 →
      ∫ x : S, ((x : Euc (N + 1)) (Fin.last N)) *
        (zonalPoly N l).eval ((x : Euc (N + 1)) (Fin.last N)) ∂μ = 0 := by
    intro l hl
    let P1 : S → ℝ := fun y => (y : Euc (N + 1)) (Fin.last N)
    let Q : S → ℝ := fun y => (zonalPoly N l).eval ((y : Euc (N + 1)) (Fin.last N))
    have hQ_cont : Continuous Q := (zonalPoly N l).continuous.comp hlast_cont
    have hP1_eig : ∀ x : S, op P1 x = k 1 * P1 x := fun x => by
      simpa only [zonalPoly_one, Polynomial.eval_X] using hzonal_eig 1 x
    have h1 : ∫ x : S, op P1 x * Q x ∂μ = k 1 * ∫ x : S, P1 x * Q x ∂μ := by
      rw [← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      dsimp only
      rw [hP1_eig x]; ring
    have h2 : ∫ x : S, P1 x * op Q x ∂μ = k l * ∫ x : S, P1 x * Q x ∂μ := by
      rw [← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      dsimp only
      rw [hzonal_eig l x]; ring
    have h3 : k 1 * ∫ x : S, P1 x * Q x ∂μ = k l * ∫ x : S, P1 x * Q x ∂μ := by
      rw [← h1, hop_symm P1 Q hlast_cont hQ_cont, h2]
    have hkne : k 1 - k l ≠ 0 := by
      rcases lt_or_gt_of_ne hl with hlt | hgt
      · exact (sub_neg.mpr (hk_strictAnti hlt)).ne
      · exact (sub_pos.mpr (hk_strictAnti hgt)).ne'
    exact (mul_eq_zero.mp (by linarith : (k 1 - k l) * ∫ x : S, P1 x * Q x ∂μ = 0)).resolve_left hkne
  have hint_pos_of_pos : ∀ (H : S → ℝ), Continuous H → (∀ y : S, 0 ≤ H y) →
      (∃ y : S, 0 < H y) → 0 < ∫ y : S, H y ∂μ := by
    intro H hH_cont hH_nonneg ⟨y₀, hy₀⟩
    let ωS : Euc N → S := fun x => ⟨TfcRemark11SphereAux.omegaFun N x, TfcRemark11SphereAux.omegaFun_mem_sphere x⟩
    have hωS_cont : Continuous ωS := TfcRemark11SphereAux.continuous_omegaFun.subtype_mk _
    have hmap := TfcRemark11SphereAux.map_omegaFun_withDensity_eq_toSphere hN
      (fun x => TfcRemark11SphereAux.omegaFun_mem_sphere x)
    have hex_u : ∃ u₀ : Euc N, 0 < H (ωS u₀) := by
      by_cases hsp : (y₀ : Euc (N + 1)) = TfcRemark11SphereAux.southPole N
      · let e₀ : Euc N := EuclideanSpace.single ⟨0, hN⟩ (1 : ℝ)
        have he₀ : ‖e₀‖ = 1 := by simp [e₀]
        have htend : Tendsto (fun r : ℝ => ωS (r • e₀)) atTop (𝓝 y₀) := by
          rw [tendsto_subtype_rng, Metric.tendsto_nhds]
          intro ε hε
          have hdom : Tendsto (fun r : ℝ => 4 / (1 + r ^ (2 : ℕ))) atTop (𝓝 0) :=
            tendsto_const_nhds.div_atTop
              (Filter.tendsto_atTop_add_const_left _ (1 : ℝ) (tendsto_pow_atTop (by norm_num : 2 ≠ 0)))
          filter_upwards [hdom.eventually (Iio_mem_nhds (sq_pos_of_pos hε)),
            eventually_gt_atTop (0 : ℝ)] with r hr hr0
          rw [dist_eq_norm, hsp]
          have hsq_dist : ‖(ωS (r • e₀) : Euc (N + 1)) - TfcRemark11SphereAux.southPole N‖ ^ (2 : ℕ) =
              4 / (1 + r ^ (2 : ℕ)) := by
            have hnorm_re : ‖r • e₀‖ = r := by rw [norm_smul, Real.norm_of_nonneg hr0.le, he₀, mul_one]
            rw [TfcRemark11SphereAux.norm_sq_euc, Fin.sum_univ_castSucc]
            simp only [PiLp.sub_apply, ωS, TfcRemark11SphereAux.southPole,
              Fin.lastCases_castSucc, Fin.lastCases_last, sub_zero, sub_neg_eq_add,
              TfcRemark11SphereAux.omegaFun_castSucc, TfcRemark11SphereAux.omegaFun_last]
            have hsum_cast : ∑ i : Fin N, (TfcRemark11SphereAux.OmegaFun N (r • e₀) * (r • e₀) i) ^ (2 : ℕ) =
                (TfcRemark11SphereAux.OmegaFun N (r • e₀)) ^ (2 : ℕ) * r ^ (2 : ℕ) := by
              have h1 : ∑ i : Fin N, (TfcRemark11SphereAux.OmegaFun N (r • e₀) * (r • e₀) i) ^ (2 : ℕ) =
                  (TfcRemark11SphereAux.OmegaFun N (r • e₀)) ^ (2 : ℕ) * ∑ i : Fin N, ((r • e₀) i) ^ (2 : ℕ) := by
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
              rw [h1, ← TfcRemark11SphereAux.norm_sq_euc, hnorm_re]
            rw [hsum_cast]
            dsimp only [TfcRemark11SphereAux.OmegaFun]
            rw [hnorm_re]
            have hden : 1 + r ^ (2 : ℕ) ≠ 0 := by positivity
            field_simp [hden]; ring
          have hlt : ‖(ωS (r • e₀) : Euc (N + 1)) - TfcRemark11SphereAux.southPole N‖ ^ (2 : ℕ) < ε ^ (2 : ℕ) := by
            rw [hsq_dist]; exact hr
          nlinarith [norm_nonneg ((ωS (r • e₀) : Euc (N + 1)) - TfcRemark11SphereAux.southPole N)]
        have hcomp : Tendsto (fun r : ℝ => H (ωS (r • e₀))) atTop (𝓝 (H y₀)) :=
          (hH_cont.tendsto y₀).comp htend
        obtain ⟨r, hr⟩ := (hcomp.eventually (Ioi_mem_nhds hy₀)).exists
        exact ⟨r • e₀, hr⟩
      · have hmem : (y₀ : Euc (N + 1)) ∈ Set.range (TfcRemark11SphereAux.omegaFun N) := by
          rw [TfcRemark11SphereAux.range_omegaFun]; exact ⟨y₀.2, hsp⟩
        rcases hmem with ⟨u₀, hu₀⟩
        exact ⟨u₀, by convert hy₀ using 2; exact Subtype.ext hu₀⟩
    obtain ⟨u₀, hu₀⟩ := hex_u
    have hσ_eq : ∫ y : S, H y ∂σ =
        ∫ x : Euc N, TfcRemark11SphereAux.OmegaFun N x ^ N * H (ωS x) ∂volume := by
      dsimp only [σ, ωS]
      rw [← hmap, integral_map hωS_cont.measurable.aemeasurable hH_cont.aestronglyMeasurable,
        integral_withDensity_eq_integral_toReal_smul]
      · refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        dsimp only
        rw [ENNReal.toReal_ofReal (pow_nonneg (TfcRemark11SphereAux.OmegaFun_pos x).le N), smul_eq_mul]
      · exact ((TfcRemark11SphereAux.continuous_OmegaFun.pow N).measurable.ennreal_ofReal)
      · exact Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
    have hg_cont : Continuous (fun x : Euc N => TfcRemark11SphereAux.OmegaFun N x ^ N * H (ωS x)) :=
      (TfcRemark11SphereAux.continuous_OmegaFun.pow N).mul (hH_cont.comp hωS_cont)
    have hg_nonneg : ∀ x : Euc N, 0 ≤ TfcRemark11SphereAux.OmegaFun N x ^ N * H (ωS x) :=
      fun x => mul_nonneg (pow_nonneg (TfcRemark11SphereAux.OmegaFun_pos x).le N) (hH_nonneg _)
    have hg_pos : 0 < TfcRemark11SphereAux.OmegaFun N u₀ ^ N * H (ωS u₀) :=
      mul_pos (pow_pos (TfcRemark11SphereAux.OmegaFun_pos u₀) N) hu₀
    have hg_int : Integrable (fun x : Euc N => TfcRemark11SphereAux.OmegaFun N x ^ N * H (ωS x)) volume := by
      have hH_int_σ : Integrable H σ := hH_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace H)
      dsimp only [σ] at hH_int_σ
      rw [← hmap] at hH_int_σ
      have h1 := (integrable_map_measure hH_cont.aestronglyMeasurable hωS_cont.measurable.aemeasurable).mp hH_int_σ
      have h2 := (integrable_withDensity_iff_integrable_smul'
        ((TfcRemark11SphereAux.continuous_OmegaFun.pow N).measurable.ennreal_ofReal)
        (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)).mp h1
      refine h2.congr (Eventually.of_forall fun x => ?_)
      simp [ωS, ENNReal.toReal_ofReal (pow_nonneg (TfcRemark11SphereAux.OmegaFun_pos x).le N)]
    have hσ_pos_int : 0 < ∫ y : S, H y ∂σ := by
      rw [hσ_eq]
      exact (integral_pos_iff_support_of_nonneg hg_nonneg hg_int).mpr
        (hg_cont.isOpen_support.measure_pos volume ⟨u₀, ne_of_gt hg_pos⟩)
    dsimp only [μ]
    rw [integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul]
    exact mul_pos (inv_pos.mpr hσ_pos) hσ_pos_int
  have hden_pos : 0 < ∫ x : S, ((x : Euc (N + 1)) (Fin.last N)) ^ (2 : ℕ) ∂μ := by
    refine hint_pos_of_pos _ (hlast_cont.pow 2) (fun y => sq_nonneg _) ⟨np, ?_⟩
    simp [np, TfcRemark11SphereAux.northPole]
  let γ : ℝ := (∫ x : S, F x * (x : Euc (N + 1)) (Fin.last N) ∂μ) /
      (∫ x : S, ((x : Euc (N + 1)) (Fin.last N)) ^ (2 : ℕ) ∂μ)
  let G : S → ℝ := fun y => F y - γ * (y : Euc (N + 1)) (Fin.last N)
  have hG_cont : Continuous G := hF_cont.sub (continuous_const.mul hlast_cont)
  have hG_orth_zonal : ∀ l : ℕ,
      ∫ x : S, G x * (zonalPoly N l).eval ((x : Euc (N + 1)) (Fin.last N)) ∂μ = 0 := by
    intro l
    let Q : S → ℝ := fun y => (zonalPoly N l).eval ((y : Euc (N + 1)) (Fin.last N))
    have hQ_cont : Continuous Q := (zonalPoly N l).continuous.comp hlast_cont
    have hsplit : ∫ x : S, G x * Q x ∂μ =
        (∫ x : S, F x * Q x ∂μ) - γ * ∫ x : S, ((x : Euc (N + 1)) (Fin.last N)) * Q x ∂μ := by
      have h1 : Integrable (fun x : S => F x * Q x) μ :=
        (hF_cont.mul hQ_cont).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have h2 : Integrable (fun x : S => γ * (((x : Euc (N + 1)) (Fin.last N)) * Q x)) μ :=
        (continuous_const.mul (hlast_cont.mul hQ_cont)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have hcongr : (fun x : S => G x * Q x) =
          fun x : S => F x * Q x - γ * (((x : Euc (N + 1)) (Fin.last N)) * Q x) := by
        funext x; dsimp only [G]; ring
      rw [hcongr, integral_sub h1 h2, integral_const_mul]
    rw [hsplit]
    by_cases hl : l = 1
    · subst hl
      have hQ1 : ∀ x : S, Q x = (x : Euc (N + 1)) (Fin.last N) := fun x => by
        simp [Q, zonalPoly_one]
      simp_rw [hQ1, ← sq]
      dsimp only [γ]
      rw [div_mul_cancel₀ _ hden_pos.ne', sub_self]
    · rw [hF_orth l hl, hX_orth l hl, mul_zero, sub_zero]
  have hG_orth_poly : ∀ P : Polynomial ℝ,
      ∫ x : S, G x * P.eval ((x : Euc (N + 1)) (Fin.last N)) ∂μ = 0 := by
    intro P
    have hstrong : ∀ d : ℕ, ∀ P : Polynomial ℝ, P.natDegree ≤ d →
        ∫ x : S, G x * P.eval ((x : Euc (N + 1)) (Fin.last N)) ∂μ = 0 := by
      intro d
      induction d with
      | zero =>
        intro P hdeg
        have hP : P = Polynomial.C (P.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero (Nat.le_zero.mp hdeg)
        have h0 : ∫ x : S, G x * (1 : ℝ) ∂μ = 0 := by
          simpa [zonalPoly_zero] using hG_orth_zonal 0
        rw [hP]
        simp only [Polynomial.eval_C]
        calc ∫ x : S, G x * P.coeff 0 ∂μ
            = P.coeff 0 * ∫ x : S, G x * 1 ∂μ := by
              rw [← integral_const_mul]; refine integral_congr_ae (Eventually.of_forall fun x => by ring)
          _ = 0 := by rw [h0, mul_zero]
      | succ d ih =>
        intro P hdeg
        by_cases hle : P.natDegree ≤ d
        · exact ih P hle
        · obtain ⟨hzdeg, hzpos⟩ := zonalPoly_natDegree_and_coeff (l := d + 1) hN
          let c : ℝ := P.coeff (d + 1) / (zonalPoly N (d + 1)).coeff (d + 1)
          let R : Polynomial ℝ := P - Polynomial.C c * zonalPoly N (d + 1)
          have hR_deg : R.natDegree ≤ d := by
            have hR_le : R.natDegree ≤ d + 1 := by
              refine (Polynomial.natDegree_sub_le _ _).trans (max_le hdeg ?_)
              exact (Polynomial.natDegree_C_mul_le _ _).trans hzdeg.le
            have hR_top : R.coeff (d + 1) = 0 := by
              simp only [R, Polynomial.coeff_sub, Polynomial.coeff_C_mul, c]
              rw [div_mul_cancel₀ _ hzpos.ne', sub_self]
            by_contra hgt
            have hReq : R.natDegree = d + 1 := by omega
            have hne : R.coeff (d + 1) ≠ 0 := by
              rw [← hReq]; exact Polynomial.leadingCoeff_ne_zero.mpr (by
                intro h0; rw [h0] at hReq; simp at hReq)
            exact hne hR_top
          have hR_int := ih R hR_deg
          have hZ_int := hG_orth_zonal (d + 1)
          have hcongr : (fun x : S => G x * P.eval ((x : Euc (N + 1)) (Fin.last N))) =
              fun x : S => G x * R.eval ((x : Euc (N + 1)) (Fin.last N)) +
                c * (G x * (zonalPoly N (d + 1)).eval ((x : Euc (N + 1)) (Fin.last N))) := by
            funext x
            simp only [R, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C]
            ring
          rw [hcongr, integral_add, integral_const_mul, hR_int, hZ_int, mul_zero, add_zero]
          · exact (hG_cont.mul (R.continuous.comp hlast_cont)).integrable_of_hasCompactSupport
              (HasCompactSupport.of_compactSpace _)
          · exact (continuous_const.mul (hG_cont.mul ((zonalPoly N (d + 1)).continuous.comp hlast_cont))).integrable_of_hasCompactSupport
              (HasCompactSupport.of_compactSpace _)
    exact hstrong P.natDegree P le_rfl
  have hG_sq_zero : ∫ x : S, (G x) ^ (2 : ℕ) ∂μ = 0 := by
    let g_fn : Set.Icc (-1 : ℝ) 1 → ℝ := fun t => φ t.1 - γ * t.1
    have hg_cont : Continuous g_fn :=
      (hφ_cont.comp_continuous continuous_subtype_val (fun t => t.2)).sub
        (continuous_const.mul continuous_subtype_val)
    let gC : C(Set.Icc (-1 : ℝ) 1, ℝ) := ⟨g_fn, hg_cont⟩
    have hG_eq_g : ∀ x : S, G x = gC ⟨(x : Euc (N + 1)) (Fin.last N), by
        have h1 : |(x : Euc (N + 1)) (Fin.last N)| ≤ ‖(x : Euc (N + 1))‖ :=
          PiLp.norm_apply_le (x : Euc (N + 1)) (Fin.last N)
        have h2 : ‖(x : Euc (N + 1))‖ = 1 := by simp
        rw [h2] at h1
        exact abs_le.mp h1⟩ := by
      intro x; simp [G, gC, g_fn, hF_zonal x]
    have hnonneg : 0 ≤ ∫ x : S, (G x) ^ (2 : ℕ) ∂μ := integral_nonneg fun x => sq_nonneg _
    have hle_eps : ∀ ε : ℝ, 0 < ε → ∫ x : S, (G x) ^ (2 : ℕ) ∂μ ≤ ε * (∫ x : S, |G x| ∂μ + 1) := by
      intro ε hε
      have hdense := polynomialFunctions_closure_eq_top (a := (-1 : ℝ)) (b := 1)
      have hmem : gC ∈ (polynomialFunctions (Set.Icc (-1 : ℝ) 1)).topologicalClosure := by
        rw [hdense]; trivial
      change gC ∈ closure (polynomialFunctions (Set.Icc (-1 : ℝ) 1) : Set _) at hmem
      rw [Metric.mem_closure_iff] at hmem
      obtain ⟨qC, hqC_mem, hqC_dist⟩ := hmem ε hε
      change qC ∈ polynomialFunctions (Set.Icc (-1 : ℝ) 1) at hqC_mem
      rw [polynomialFunctions] at hqC_mem
      rcases hqC_mem with ⟨P, _, rfl⟩
      have hP_err : ∀ x : S, |G x - P.eval ((x : Euc (N + 1)) (Fin.last N))| ≤ ε := by
        intro x
        have hmem_Icc : (x : Euc (N + 1)) (Fin.last N) ∈ Set.Icc (-1 : ℝ) 1 := by
          have h1 : |(x : Euc (N + 1)) (Fin.last N)| ≤ ‖(x : Euc (N + 1))‖ :=
            PiLp.norm_apply_le (x : Euc (N + 1)) (Fin.last N)
          have h2 : ‖(x : Euc (N + 1))‖ = 1 := by simp
          rw [h2] at h1; exact abs_le.mp h1
        have hpt := ContinuousMap.dist_apply_le_dist (f := gC)
          (g := Polynomial.toContinuousMapOn P (Set.Icc (-1 : ℝ) 1)) ⟨_, hmem_Icc⟩
        rw [← hG_eq_g x, Real.dist_eq] at hpt
        exact hpt.trans hqC_dist.le
      have hsq_eq : ∫ x : S, (G x) ^ (2 : ℕ) ∂μ =
          ∫ x : S, G x * (G x - P.eval ((x : Euc (N + 1)) (Fin.last N))) ∂μ := by
        have h1 : Integrable (fun x : S => (G x) ^ (2 : ℕ)) μ :=
          (hG_cont.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
        have h2 : Integrable (fun x : S => G x * P.eval ((x : Euc (N + 1)) (Fin.last N))) μ :=
          (hG_cont.mul (P.continuous.comp hlast_cont)).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)
        have hcongr : (fun x : S => G x * (G x - P.eval ((x : Euc (N + 1)) (Fin.last N)))) =
            fun x : S => (G x) ^ (2 : ℕ) - G x * P.eval ((x : Euc (N + 1)) (Fin.last N)) := by
          funext x; ring
        rw [hcongr, integral_sub h1 h2, hG_orth_poly P, sub_zero]
      rw [hsq_eq]
      calc ∫ x : S, G x * (G x - P.eval ((x : Euc (N + 1)) (Fin.last N))) ∂μ
          ≤ ∫ x : S, ε * |G x| ∂μ := by
            refine integral_mono ?_ ?_ fun x => ?_
            · exact (hG_cont.mul (hG_cont.sub (P.continuous.comp hlast_cont))).integrable_of_hasCompactSupport
                (HasCompactSupport.of_compactSpace _)
            · exact (continuous_const.mul hG_cont.abs).integrable_of_hasCompactSupport
                (HasCompactSupport.of_compactSpace _)
            · have h1 := le_abs_self (G x * (G x - P.eval ((x : Euc (N + 1)) (Fin.last N))))
              rw [abs_mul] at h1
              have h2 := hP_err x
              nlinarith [abs_nonneg (G x)]
        _ = ε * ∫ x : S, |G x| ∂μ := integral_const_mul _ _
        _ ≤ ε * (∫ x : S, |G x| ∂μ + 1) := by linarith
    by_contra hne
    have hpos : 0 < ∫ x : S, (G x) ^ (2 : ℕ) ∂μ := lt_of_le_of_ne hnonneg (Ne.symm hne)
    have hMpos : 0 < ∫ x : S, |G x| ∂μ + 1 := by
      have : 0 ≤ ∫ x : S, |G x| ∂μ := integral_nonneg fun x => abs_nonneg _
      linarith
    have := hle_eps ((∫ x : S, (G x) ^ (2 : ℕ) ∂μ) / (2 * (∫ x : S, |G x| ∂μ + 1))) (by positivity)
    have hsimp : (∫ x : S, (G x) ^ (2 : ℕ) ∂μ) / (2 * (∫ x : S, |G x| ∂μ + 1)) *
        (∫ x : S, |G x| ∂μ + 1) = (∫ x : S, (G x) ^ (2 : ℕ) ∂μ) / 2 := by
      field_simp [hMpos.ne']
    rw [hsimp] at this
    linarith
  refine ⟨γ, fun y => ?_⟩
  have hGy : G y = 0 := by
    by_contra hne
    have hpos := hint_pos_of_pos (fun z => (G z) ^ (2 : ℕ)) (hG_cont.pow 2)
      (fun z => sq_nonneg _) ⟨y, sq_pos_of_ne_zero hne⟩
    linarith
  dsimp only [G] at hGy
  linarith

end TfcTf023
