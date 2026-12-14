import Mathlib.FieldTheory.Finite.Basic
import Conjectures.Goldbach.RedTeamAHeckeProgressionMoments.Height

-- Adapted from AxiomMath/RamanujanPetersson 370925d38490a88e5e8c302ea3a9086279eb8f2b.
-- Upstream material released under Apache-2.0, https://www.apache.org/licenses/LICENSE-2.0.
-- Modified for the pinned Mathlib, with selected proofs revised and source modules combined.

-- RamanujanPetersson.EllipticCurve.Hasse.FrobSub
section
section
namespace RamanujanPetersson.Hasse
open Polynomial WeierstrassCurve WeierstrassCurve.Affine
variable {F : Type*} [Field F] [Fintype F]
noncomputable def fPoly (a b : F) : F[X] := X ^ 3 + C a * X + C b
noncomputable def nPoly (a b : F) : F[X] :=
  X ^ (2 * Fintype.card F + 1) + X ^ (Fintype.card F + 2) + C a * X ^ Fintype.card F + C a * X
    + 2 * C b + 2 * fPoly a b * fPoly a b ^ ((Fintype.card F - 1) / 2)
variable [DecidableEq (RatFunc F)] (a b : F) [(twist a b).IsElliptic]
private theorem twistCoordinateIdentity {L : Type*} [Field L] (D Xq x₀ a₀ b₀ : L) (k : ℕ)
    (hDne : D ≠ 0) (hEne : Xq - x₀ ≠ 0)
    (hD : D = x₀ ^ 3 + a₀ * x₀ + b₀)
    (hDq : D * (D ^ k) ^ 2 = Xq ^ 3 + a₀ * Xq + b₀) :
    (![((D ^ (k + 2) + D ^ 2) ^ 2 -
        (D * Xq + D * x₀) * (D * Xq - D * x₀) ^ 2) /
      (D * Xq - D * x₀) ^ 2, D] : Fin 2 → L) =
      (D / (Xq - x₀) ^ 2) • ![Xq ^ 2 * x₀ + Xq * x₀ ^ 2 +
        a₀ * Xq + a₀ * x₀ +
        2 * b₀ + 2 * D * D ^ k, (Xq - x₀) ^ 2] := by
  have hN : (D ^ (k + 2) + D ^ 2) ^ 2 - (D * Xq + D * x₀) * (D * Xq - D * x₀) ^ 2 =
      D ^ 3 * (Xq ^ 2 * x₀ + Xq * x₀ ^ 2 + a₀ * Xq +
        a₀ * x₀ + 2 * b₀ +
        2 * D * D ^ k) := by
    rw [pow_add]
    linear_combination D ^ 3 * hDq + D ^ 3 * hD
  ext i
  fin_cases i
  · simp only [Fin.zero_eta, Matrix.cons_val_zero, Pi.smul_apply, smul_eq_mul]
    rw [hN, show (D * Xq - D * x₀) ^ 2 = D ^ 2 * (Xq - x₀) ^ 2 by ring]
    field_simp
  · simp only [Fin.mk_one, Matrix.cons_val_one, Pi.smul_apply, smul_eq_mul]
    field_simp
    simp
omit [DecidableEq (RatFunc F)] in
private theorem ratPowerNotX (hq3 : 3 ≤ Fintype.card F) : (RatFunc.X : RatFunc F) ^ Fintype.card F ≠ RatFunc.X := by
    intro h
    have h' : algebraMap F[X] (RatFunc F) (X ^ Fintype.card F) = algebraMap F[X] (RatFunc F) X := by
      simpa using h
    have := congrArg (fun p : F[X] => p.coeff (Fintype.card F))
      (IsFractionRing.injective F[X] (RatFunc F) h')
    simp [Polynomial.coeff_X] at this
    omega
private theorem twistDifferencePair (hq : Odd (Fintype.card F)) (hq3 : 3 ≤ Fintype.card F) :
    xrepD a b (Psi a b hq - P0 a b) =
    let D := dT a b
    let x := (RatFunc.X : RatFunc F)
    let y := x ^ Fintype.card F
    ![((D ^ ((Fintype.card F + 3) / 2) + D ^ 2) ^ 2 -
        (D * y + D * x) * (D * y - D * x) ^ 2) / (D * y - D * x) ^ 2, D] := by
  have hne := ratPowerNotX (F := F) hq3
  have hxx : dT a b * (RatFunc.X : RatFunc F) ^ Fintype.card F ≠ dT a b * RatFunc.X :=
    fun h => hne (mul_left_cancel₀ (dT_ne_zero a b) h)
  have hsub := Point.xRep_sub_of_X_ne (W := (twist a b).toAffine)
    (equation_iff_nonsingular.mp (equation_Psi a b hq))
    (equation_iff_nonsingular.mp (equation_P0 a b)) hxx
  unfold xrepD Psi P0
  rw [hsub]
  simp only [Nat.succ_eq_add_one, Nat.reduceAdd, twist, shortCurve, RatFunc.algebraMap_eq_C,
    zero_mul, add_zero, zero_add, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, one_mul]
omit [DecidableEq (RatFunc F)] [(twist a b).IsElliptic] in
private theorem numeratorSpecialize (k : ℕ) (hk1 : (Fintype.card F - 1) / 2 = k) : algebraMap F[X] (RatFunc F) (nPoly a b) =
      ((RatFunc.X : RatFunc F) ^ Fintype.card F) ^ 2 * RatFunc.X +
      (RatFunc.X : RatFunc F) ^ Fintype.card F * RatFunc.X ^ 2 +
      algebraMap F (RatFunc F) a * RatFunc.X ^ Fintype.card F +
      algebraMap F (RatFunc F) a * RatFunc.X + 2 * algebraMap F (RatFunc F) b +
      2 * dT a b * dT a b ^ k := by
    have hdA : dT a b = algebraMap F[X] (RatFunc F) (fPoly a b) := by simp [dT, fPoly]
    rw [hdA]
    simp only [nPoly, hk1, map_add, map_mul, map_pow, RatFunc.algebraMap_X, RatFunc.algebraMap_C,
      map_ofNat]
    rw [pow_add, pow_add, pow_succ, pow_mul]
    simp only [RatFunc.algebraMap_eq_C]
    ring
theorem ht_Psi_sub (hq : Odd (Fintype.card F)) (hq3 : 3 ≤ Fintype.card F) :
    ht a b (Psi a b hq - P0 a b) =
      projHeight ![algebraMap F[X] (RatFunc F) (nPoly a b),
        algebraMap F[X] (RatFunc F) ((X ^ Fintype.card F - X) ^ 2)] := by
  have hne := ratPowerNotX (F := F) hq3
  unfold ht
  rw [twistDifferencePair a b hq hq3]
  simp only [map_pow, map_sub, RatFunc.algebraMap_X]
  obtain ⟨k, hk⟩ := hq
  have hk2 : (Fintype.card F + 3) / 2 = k + 2 := by omega
  have hk1 : (Fintype.card F - 1) / 2 = k := by omega
  rw [hk2]
  have hd := dT_pow_card a b
  rw [numeratorSpecialize a b k hk1]
  have hDne := dT_ne_zero a b
  have hEne : ((RatFunc.X : RatFunc F) ^ Fintype.card F - RatFunc.X) ≠ 0 := sub_ne_zero.mpr hne
  set D := dT a b with hDdef
  set Xq : RatFunc F := RatFunc.X ^ Fintype.card F with hXq
  have hD : D = RatFunc.X ^ 3 + algebraMap F (RatFunc F) a * RatFunc.X +
    algebraMap F (RatFunc F) b := rfl
  have hDq : D * (D ^ k) ^ 2 =
      Xq ^ 3 + algebraMap F (RatFunc F) a * Xq + algebraMap F (RatFunc F) b := by
    have : D * (D ^ k) ^ 2 = D ^ Fintype.card F := by rw [hk]; ring
    rw [this, hd, hXq]; ring
  have key := twistCoordinateIdentity D Xq RatFunc.X (algebraMap F (RatFunc F) a)
    (algebraMap F (RatFunc F) b) k hDne hEne hD hDq
  rw [key]
  exact projHeight_smul _ (div_ne_zero hDne (pow_ne_zero _ hEne)) _
end RamanujanPetersson.Hasse
end
end

-- RamanujanPetersson.EllipticCurve.Hasse.FrobGcd
section
section
namespace RamanujanPetersson.Hasse
open Polynomial
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] (a b : F)
omit [DecidableEq F] in
theorem card_ge_three (hq : Odd (Fintype.card F)) : 3 ≤ Fintype.card F := by
  have := Fintype.one_lt_card (α := F)
  obtain ⟨k, hk⟩ := hq
  omega
omit [Fintype F] [DecidableEq F] in
theorem natDegree_fPoly_le : (fPoly a b).natDegree ≤ 3 := by
  unfold fPoly; compute_degree
omit [DecidableEq F] in
theorem natDegree_nPoly (hq3 : 3 ≤ Fintype.card F) (hq : Odd (Fintype.card F)) :
    (nPoly a b).natDegree = 2 * Fintype.card F + 1 := by
  obtain ⟨k, hk⟩ := hq
  have hk' : (Fintype.card F - 1) / 2 = k := by omega
  have hf : (2 * fPoly a b * fPoly a b ^ ((Fintype.card F - 1) / 2)).natDegree ≤
      2 * Fintype.card F := by
    rw [hk']
    have h1 : (fPoly a b ^ k).natDegree ≤ 3 * k :=
      (natDegree_pow_le).trans (by have := natDegree_fPoly_le a b; nlinarith)
    have h2 : (2 * fPoly a b).natDegree ≤ 3 := by
      refine (natDegree_mul_le).trans ?_
      have := natDegree_fPoly_le a b
      have : (2 : F[X]).natDegree ≤ 0 := by compute_degree
      omega
    have := natDegree_mul_le (p := 2 * fPoly a b) (q := fPoly a b ^ k)
    omega
  have hrest : (nPoly a b - X ^ (2 * Fintype.card F + 1)).natDegree < 2 * Fintype.card F + 1 := by
    have : nPoly a b - X ^ (2 * Fintype.card F + 1) = X ^ (Fintype.card F + 2) +
        C a * X ^ Fintype.card F + C a * X + 2 * C b +
        2 * fPoly a b * fPoly a b ^ ((Fintype.card F - 1) / 2) := by
      unfold nPoly; ring
    rw [this]
    have e1 : (X ^ (Fintype.card F + 2) : F[X]).natDegree ≤ 2 * Fintype.card F := by
      rw [natDegree_X_pow]; omega
    have e2 : (C a * X ^ Fintype.card F).natDegree ≤ 2 * Fintype.card F :=
      (natDegree_C_mul_le _ _).trans (by rw [natDegree_X_pow]; omega)
    have e3 : (C a * X : F[X]).natDegree ≤ 2 * Fintype.card F :=
      (natDegree_C_mul_le _ _).trans (by rw [natDegree_X]; omega)
    have e4 : (2 * C b : F[X]).natDegree ≤ 2 * Fintype.card F := by
      refine (natDegree_mul_le).trans ?_
      have : (2 : F[X]).natDegree ≤ 0 := by compute_degree
      rw [natDegree_C]; omega
    have := natDegree_add_le_of_degree_le (natDegree_add_le_of_degree_le
      (natDegree_add_le_of_degree_le (natDegree_add_le_of_degree_le e1 e2) e3) e4) hf
    omega
  have := natDegree_add_eq_left_of_natDegree_lt (p := (X ^ (2 * Fintype.card F + 1) : F[X]))
    (q := nPoly a b - X ^ (2 * Fintype.card F + 1)) (by rwa [natDegree_X_pow])
  rw [natDegree_X_pow] at this
  rw [show nPoly a b = X ^ (2 * Fintype.card F + 1) + (nPoly a b - X ^ (2 * Fintype.card F + 1))
    by ring]
  exact this
omit [DecidableEq F] in
theorem eval_nPoly (hq : Odd (Fintype.card F)) (c : F) :
    (nPoly a b).eval c =
      2 * (fPoly a b).eval c * (1 + (fPoly a b).eval c ^ (Fintype.card F / 2)) := by
  have hk : (Fintype.card F - 1) / 2 = Fintype.card F / 2 := by
    obtain ⟨k, hk⟩ := hq; omega
  have hc : c ^ Fintype.card F = c := FiniteField.pow_card c
  have e1 : c ^ (2 * Fintype.card F + 1) = c ^ 3 := by
    rw [pow_succ, pow_mul', hc]; ring
  have e2 : c ^ (Fintype.card F + 2) = c ^ 3 := by
    rw [pow_add, hc]; ring
  unfold nPoly
  simp only [eval_add, eval_mul, eval_pow, eval_X, eval_C, eval_ofNat, hk, e1, e2, hc]
  simp only [fPoly, eval_add, eval_mul, eval_pow, eval_X, eval_C]
  ring
omit [DecidableEq F] in
theorem eval_derivative_nPoly (hq : Odd (Fintype.card F)) (c : F) :
    (derivative (nPoly a b)).eval c =
      (derivative (fPoly a b)).eval c * (1 + (fPoly a b).eval c ^ (Fintype.card F / 2)) := by
  obtain ⟨k, hk⟩ := hq
  have hk1 : (Fintype.card F - 1) / 2 = k := by omega
  have hk2 : Fintype.card F / 2 = k := by omega
  have hq0 : ((Fintype.card F : ℕ) : F) = 0 := FiniteField.cast_card_eq_zero F
  have hc : c ^ Fintype.card F = c := FiniteField.pow_card c
  have hk0 : 1 ≤ k := by have := Fintype.one_lt_card (α := F); omega
  have e1 : c ^ (2 * Fintype.card F) = c ^ 2 := by rw [pow_mul', hc]
  have e2 : c ^ (Fintype.card F + 1) = c ^ 2 := by rw [pow_succ, hc]; ring
  have hfk : (fPoly a b ^ k) = fPoly a b * fPoly a b ^ (k - 1) := by
    rw [← pow_succ']; congr 1; omega
  have hq1 : ((2 * k : ℕ) : F) = -1 := by
    have : Fintype.card F = 2 * k + 1 := hk
    have h := hq0; rw [this] at h; push_cast at h ⊢; linear_combination h
  unfold nPoly
  rw [hk1]
  simp only [derivative_add, derivative_mul, derivative_pow, derivative_X, derivative_C,
    eval_add, eval_mul, eval_pow, eval_X, eval_C, eval_ofNat,
    derivative_ofNat, zero_mul, zero_add, add_zero, mul_one, mul_zero]
  have hD : (derivative (fPoly a b)).eval c = 3 * c ^ 2 + a := by
    simp [fPoly]; norm_num
  have hv : (fPoly a b).eval c * (fPoly a b).eval c ^ (k - 1) = (fPoly a b).eval c ^ k := by
    rw [← pow_succ']; congr 1; omega
  rw [hk2]
  simp only [Nat.add_sub_cancel, show Fintype.card F + 2 - 1 = Fintype.card F + 1 by omega,
    e1, e2]
  push_cast
  simp only [hq0]
  rw [hD]
  have hq1' : 2 * (k : F) = -1 := by exact_mod_cast hq1
  linear_combination ((3 * c ^ 2 + a) * (fPoly a b).eval c ^ k) * hq1' +
    (2 * (k : F) * (3 * c ^ 2 + a)) * hv
omit [Fintype F] [DecidableEq F] in
theorem fPoly_separable (_h2 : (2 : F) ≠ 0) (_h3 : (3 : F) ≠ 0) (hΔ : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0)
    (c : F) (hc : (fPoly a b).eval c = 0) : (derivative (fPoly a b)).eval c ≠ 0 := by
  intro hd
  simp only [fPoly, derivative_add, derivative_mul, derivative_pow, derivative_X, derivative_C,
    eval_add, eval_mul, eval_pow, eval_X, eval_C, eval_one, eval_zero] at hc hd
  have ha : a = -3 * c ^ 2 := by push_cast at hd; linear_combination hd
  have hb : b = 2 * c ^ 3 := by push_cast at hd hc; linear_combination hc - c * hd
  apply hΔ
  rw [ha, hb]; ring
omit [DecidableEq F] in
theorem rootMultiplicity_X_pow_card_sub_X (c : F) :
    rootMultiplicity c (X ^ Fintype.card F - X : F[X]) = 1 := by
  classical
  rw [← count_roots, FiniteField.roots_X_pow_card_sub_X]
  exact Multiset.count_eq_one_of_mem Finset.univ.nodup (Finset.mem_univ c)
omit [DecidableEq F] in
theorem X_pow_card_sub_X_ne_zero : (X ^ Fintype.card F - X : F[X]) ≠ 0 :=
  Polynomial.X_pow_sub_X_ne_zero Fintype.one_lt_card
omit [DecidableEq F] in
theorem rootMultiplicity_sq (c : F) :
    rootMultiplicity c ((X ^ Fintype.card F - X : F[X]) ^ 2) = 2 := by
  rw [pow_two, rootMultiplicity_mul (mul_ne_zero X_pow_card_sub_X_ne_zero X_pow_card_sub_X_ne_zero),
    rootMultiplicity_X_pow_card_sub_X]
omit [DecidableEq F] in
theorem splits_sq : ((X ^ Fintype.card F - X : F[X]) ^ 2).Splits := by
  refine Splits.pow ?_ 2
  rw [splits_iff_card_roots, FiniteField.roots_X_pow_card_sub_X,
    Polynomial.natDegree_X_pow_sub_X (Fintype.one_lt_card (α := F))]
  simp
omit [Fintype F] [DecidableEq F] in
theorem ringChar_ne_two (h2 : (2 : F) ≠ 0) : ringChar F ≠ 2 := by
  intro h
  apply h2
  have := ringChar.Nat.cast_ringChar (R := F)
  rw [h] at this
  simpa using this
theorem natDegree_gcd_nPoly (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0)
    (hΔ : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0) (hq : Odd (Fintype.card F)) :
    (EuclideanDomain.gcd (nPoly a b) ((X ^ Fintype.card F - X) ^ 2)).natDegree =
      2 * Fintype.card {c : F // (fPoly a b).eval c ≠ 0 ∧ ¬ IsSquare ((fPoly a b).eval c)} +
        Fintype.card {c : F // (fPoly a b).eval c = 0} := by
  have hq3 := card_ge_three (F := F) hq
  have hN0 : nPoly a b ≠ 0 := by
    intro h
    have := natDegree_nPoly a b hq3 hq
    rw [h] at this
    simp at this
  have hD0 : ((X ^ Fintype.card F - X : F[X]) ^ 2) ≠ 0 := pow_ne_zero _ X_pow_card_sub_X_ne_zero
  set g := EuclideanDomain.gcd (nPoly a b) ((X ^ Fintype.card F - X) ^ 2) with hg
  have hgN : g ∣ nPoly a b := EuclideanDomain.gcd_dvd_left _ _
  have hgD : g ∣ (X ^ Fintype.card F - X : F[X]) ^ 2 := EuclideanDomain.gcd_dvd_right _ _
  have hg0 : g ≠ 0 := by
    intro h; rw [h] at hgD; exact hD0 (zero_dvd_iff.1 hgD)
  have hmg : ∀ c, rootMultiplicity c g = min (rootMultiplicity c (nPoly a b)) 2 := by
    intro c
    apply le_antisymm
    · exact le_min (rootMultiplicity_le_rootMultiplicity_of_dvd hN0 hgN c)
        ((rootMultiplicity_le_rootMultiplicity_of_dvd hD0 hgD c).trans (rootMultiplicity_sq c).le)
    · rw [le_rootMultiplicity_iff hg0]
      refine EuclideanDomain.dvd_gcd ?_ ?_
      · exact (pow_dvd_pow _ (min_le_left _ _)).trans (pow_rootMultiplicity_dvd _ _)
      · exact (pow_dvd_pow _ (min_le_right _ _)).trans
          ((le_rootMultiplicity_iff hD0).1 (rootMultiplicity_sq c).ge)
  have hk1 : 1 ≤ Fintype.card F / 2 := by obtain ⟨k, hk⟩ := hq; omega
  have hm : ∀ c, rootMultiplicity c g =
      if (fPoly a b).eval c = 0 then 1 else if IsSquare ((fPoly a b).eval c) then 0 else 2 := by
    intro c
    rw [hmg]
    have hev := eval_nPoly a b hq c
    have hdev := eval_derivative_nPoly a b hq c
    by_cases h0 : (fPoly a b).eval c = 0
    · rw [ite_eq_left h0]
      have hroot : (nPoly a b).IsRoot c := by simp [IsRoot, hev, h0]
      have hpos := (rootMultiplicity_pos hN0).2 hroot
      have hnot : ¬ 1 < rootMultiplicity c (nPoly a b) := by
        rw [one_lt_rootMultiplicity_iff_isRoot hN0]
        rintro ⟨-, h⟩
        simp only [IsRoot, hdev, h0, zero_pow (by omega : Fintype.card F / 2 ≠ 0), add_zero,
          mul_one] at h
        exact fPoly_separable a b h2 h3 hΔ c h0 h
      omega
    · rw [ite_eq_right h0]
      have hd := FiniteField.pow_dichotomy (ringChar_ne_two h2) h0
      have hsq := FiniteField.isSquare_iff (ringChar_ne_two h2) h0
      by_cases hs : IsSquare ((fPoly a b).eval c)
      · rw [ite_eq_left hs]
        have h1 := hsq.1 hs
        have hnr : ¬ (nPoly a b).IsRoot c := by
          simp only [IsRoot, hev, h1]
          have h4 : (2 : F) * (fPoly a b).eval c * (1 + 1) ≠ 0 :=
            mul_ne_zero (mul_ne_zero h2 h0) (by rw [one_add_one_eq_two]; exact h2)
          exact h4
        rw [rootMultiplicity_eq_zero hnr]; simp
      · rw [ite_eq_right hs]
        have hm1 : (fPoly a b).eval c ^ (Fintype.card F / 2) = -1 := by
          rcases hd with h | h
          · exact absurd (hsq.2 h) hs
          · exact h
        have hroot : (nPoly a b).IsRoot c := by simp [IsRoot, hev, hm1]
        have hroot' : (derivative (nPoly a b)).IsRoot c := by simp [IsRoot, hdev, hm1]
        have := (one_lt_rootMultiplicity_iff_isRoot hN0).2 ⟨hroot, hroot'⟩
        omega
  have hspl : g.Splits := Splits.of_dvd (splits_sq (F := F)) hD0 hgD
  rw [hspl.natDegree_eq_card_roots, ← Multiset.sum_count_eq_card (s := Finset.univ)
    (fun x _ => Finset.mem_univ x)]
  simp_rw [count_roots, hm]
  have e : ∀ c : F,
      (if (fPoly a b).eval c = 0 then 1 else if IsSquare ((fPoly a b).eval c) then 0 else 2) =
        (if (fPoly a b).eval c ≠ 0 ∧ ¬ IsSquare ((fPoly a b).eval c) then 2 else 0) +
          (if (fPoly a b).eval c = 0 then 1 else 0) := by
    intro c
    by_cases h0 : (fPoly a b).eval c = 0 <;> by_cases hs : IsSquare ((fPoly a b).eval c) <;>
      simp [h0, hs]
  simp_rw [e]
  rw [Finset.sum_add_distrib, Fintype.card_subtype, Fintype.card_subtype, Finset.card_filter,
    Finset.card_filter, Finset.mul_sum]
  simp
end RamanujanPetersson.Hasse
end
end
