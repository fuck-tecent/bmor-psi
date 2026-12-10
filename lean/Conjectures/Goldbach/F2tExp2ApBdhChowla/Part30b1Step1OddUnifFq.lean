import Conjectures.Goldbach.F2tExp2ApBdhChowla.Part30aCoreAnfVdCFq

-- Ported from Char2Chowla.Part30bUniformMovingShiftFq (§1-§3a).

namespace GoldbachF2tExp2BdhAux.Part30b

open Polynomial Finset
open GoldbachF2tExp2CorrAux.Part1
open GoldbachF2tExp2CorrAux.Part27a1
open GoldbachF2tExp2CorrAux.Part27a2A
open GoldbachF2tExp2CorrAux.Part27a2B
open GoldbachF2tExp2CorrAux.Part27a3A
open GoldbachF2tExp2CorrAux.Part27a3B
open GoldbachF2tExp2CorrAux.Part27b1A
open GoldbachF2tExp2CorrAux.Part27b1
open GoldbachF2tExp2CorrAux.Part27b2A
open GoldbachF2tExp2CorrAux.Part27b2C
open GoldbachF2tExp2CorrAux.Part27b2CS
open GoldbachF2tExp2CorrAux.Part27b2D
open GoldbachF2tExp2CorrAux.Part29a
open GoldbachF2tExp2CorrAux.Part29b
open GoldbachF2tExp2CorrAux.Part29c1
open GoldbachF2tExp2CorrAux.Part29d
open GoldbachF2tExp2BdhAux.Part30a
open scoped Classical

section GeneralChar2Field

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

/-! ## §1. Moving-Shift Degree Splitting, Monicization & Large Bad-Shift Prime Avoidance -/

/-- Exact degree bounds for Frobenius splitting `p = split0K p ^ 2 + X * split1K p ^ 2`:
if `p.natDegree < 2 * m` (`1 ≤ m`), then `(split0K p).natDegree < m` and `(split1K p).natDegree < m`. -/
theorem splitK_natDegree_lt_of_even {m : ℕ} (hm : 1 ≤ m) {p : K[X]} (hp : p.natDegree < 2 * m) :
    (split0K p).natDegree < m ∧ (split1K p).natDegree < m := by
  set u := split0K p; set v := split1K p
  have hsp : p = u ^ 2 + Polynomial.X * v ^ 2 := frobenius_split_exists_K p
  by_cases hu : u = 0
  · refine ⟨by rw [hu, Polynomial.natDegree_zero]; omega, ?_⟩
    by_cases hv : v = 0
    · rw [hv, Polynomial.natDegree_zero]; omega
    · rw [hu, zero_pow (by decide), zero_add] at hsp
      have hd : p.natDegree = 2 * v.natDegree + 1 := by
        rw [hsp, Polynomial.natDegree_mul Polynomial.X_ne_zero (pow_ne_zero 2 hv),
          Polynomial.natDegree_X, Polynomial.natDegree_pow]; omega
      omega
  · by_cases hv : v = 0
    · refine ⟨?_, by rw [hv, Polynomial.natDegree_zero]; omega⟩
      rw [hv, zero_pow (by decide), mul_zero, add_zero] at hsp
      have hd : p.natDegree = 2 * u.natDegree := by
        rw [hsp, Polynomial.natDegree_pow]
      omega
    · have hd0 : (u ^ 2).natDegree = 2 * u.natDegree := Polynomial.natDegree_pow u 2
      have hd1 : (Polynomial.X * v ^ 2).natDegree = 2 * v.natDegree + 1 := by
        rw [Polynomial.natDegree_mul Polynomial.X_ne_zero (pow_ne_zero 2 hv),
          Polynomial.natDegree_X, Polynomial.natDegree_pow]; omega
      have hdeg_p : p.natDegree = max (2 * u.natDegree) (2 * v.natDegree + 1) := by
        rw [hsp]
        by_cases hlt : 2 * u.natDegree < 2 * v.natDegree + 1
        · rw [Polynomial.natDegree_add_eq_right_of_natDegree_lt (by omega), hd1, max_eq_right (by omega)]
        · rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (by omega), hd0, max_eq_left (by omega)]
      omega

/-- Exact degree bounds for Frobenius splitting in odd degree `2 * m + 1` (`1 ≤ m`):
if `p.natDegree < 2 * m + 1`, then `(split0K p).natDegree ≤ m` and `(split1K p).natDegree < m`. -/
theorem splitK_natDegree_of_odd {m : ℕ} (hm : 1 ≤ m) {p : K[X]} (hp : p.natDegree < 2 * m + 1) :
    (split0K p).natDegree ≤ m ∧ (split1K p).natDegree < m := by
  set u := split0K p; set v := split1K p
  have hsp : p = u ^ 2 + Polynomial.X * v ^ 2 := frobenius_split_exists_K p
  by_cases hu : u = 0
  · refine ⟨by rw [hu, Polynomial.natDegree_zero]; omega, ?_⟩
    by_cases hv : v = 0
    · rw [hv, Polynomial.natDegree_zero]; omega
    · rw [hu, zero_pow (by decide), zero_add] at hsp
      have hd : p.natDegree = 2 * v.natDegree + 1 := by
        rw [hsp, Polynomial.natDegree_mul Polynomial.X_ne_zero (pow_ne_zero 2 hv),
          Polynomial.natDegree_X, Polynomial.natDegree_pow]; omega
      omega
  · by_cases hv : v = 0
    · refine ⟨?_, by rw [hv, Polynomial.natDegree_zero]; omega⟩
      rw [hv, zero_pow (by decide), mul_zero, add_zero] at hsp
      have hd : p.natDegree = 2 * u.natDegree := by
        rw [hsp, Polynomial.natDegree_pow]
      omega
    · have hd0 : (u ^ 2).natDegree = 2 * u.natDegree := Polynomial.natDegree_pow u 2
      have hd1 : (Polynomial.X * v ^ 2).natDegree = 2 * v.natDegree + 1 := by
        rw [Polynomial.natDegree_mul Polynomial.X_ne_zero (pow_ne_zero 2 hv),
          Polynomial.natDegree_X, Polynomial.natDegree_pow]; omega
      have hdeg_p : p.natDegree = max (2 * u.natDegree) (2 * v.natDegree + 1) := by
        rw [hsp]
        by_cases hlt : 2 * u.natDegree < 2 * v.natDegree + 1
        · rw [Polynomial.natDegree_add_eq_right_of_natDegree_lt (by omega), hd1, max_eq_right (by omega)]
        · rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (by omega), hd0, max_eq_left (by omega)]
      omega

omit [Fintype K] [CharP K 2] in
theorem monicizePolyK_natDegree {p : K[X]} (hp : p ≠ 0) :
    (monicizePolyK p).natDegree = p.natDegree := by
  unfold monicizePolyK
  exact Polynomial.natDegree_C_mul (inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hp))

omit [Fintype K] [CharP K 2] in
theorem monicizePolyK_dvd_iff {p P : K[X]} (hp : p ≠ 0) :
    P ∣ monicizePolyK p ↔ P ∣ p := by
  have hu : IsUnit (Polynomial.C p.leadingCoeff⁻¹) :=
    Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr (inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hp)))
  unfold monicizePolyK; exact hu.dvd_mul_left

omit [Fintype K] [CharP K 2] in
theorem irredSuppK_monicizePolyK {p : K[X]} (hp : p ≠ 0) :
    irredSuppK (monicizePolyK p) = irredSuppK p :=
  irredSuppK_C_mul (inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hp)) p

omit [Fintype K] [CharP K 2] in
theorem sqfullPartK_monicizePolyK {p : K[X]} (hp : p ≠ 0) :
    sqfullPartK (monicizePolyK p) = sqfullPartK p :=
  sqfullPartK_C_mul (inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hp)) p

omit [Fintype K] [CharP K 2] in
theorem j0SmoothSqfK_monicizePolyK (j₀ : ℕ) {p : K[X]} (hp : p ≠ 0) :
    j0SmoothSqfK j₀ (monicizePolyK p) = j0SmoothSqfK j₀ p :=
  j0SmoothSqfK_C_mul (inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hp)) j₀ p

omit [Fintype K] [CharP K 2] in
private theorem card_irredSuppK_le_natDegree_of_monic {B : K[X]} (hBm : B.Monic) :
    (irredSuppK B).card ≤ B.natDegree := by
  have hprod : (∏ P ∈ irredSuppK B, P) ∣ B :=
    (prod_monic_primes_dvd_iff_K (fun _ hP => monic_of_mem_irredSuppK hP)
      (fun _ hP => prime_of_mem_irredSuppK hP) B).mpr
      (fun P hP => ((mem_irredSuppK_iff hBm.ne_zero).mp hP).2.2)
  have hdeg := Polynomial.natDegree_le_of_dvd hprod hBm.ne_zero
  rw [Polynomial.natDegree_prod_of_monic _ _ (fun _ hP => monic_of_mem_irredSuppK hP)] at hdeg
  calc (irredSuppK B).card = ∑ _P ∈ irredSuppK B, 1 := by simp
    _ ≤ ∑ P ∈ irredSuppK B, P.natDegree :=
        Finset.sum_le_sum (fun P hP => Irreducible.natDegree_pos (irreducible_of_mem_irredSuppK hP))
    _ ≤ B.natDegree := hdeg

/-- Degree upper bound `(badShiftPolyK h).natDegree ≤ (L² + L³) * m` whenever all split parts have
degree `≤ m`. -/
theorem badShiftPolyK_natDegree_le_of_deg_le {L m : ℕ} {h : Fin L → K[X]}
    (hdeg : ∀ j : Fin L, (split0K (h j)).natDegree ≤ m ∧ (split1K (h j)).natDegree ≤ m) :
    (badShiftPolyK h).natDegree ≤ (L ^ 2 + L ^ 3) * m := by
  have hmon1 : ∀ p ∈ (fibreShiftsK h ×ˢ fibreShiftsK h).filter (fun p => p.1 ≠ p.2),
      (Polynomial.C (p.1 + p.2).leadingCoeff⁻¹ * (p.1 + p.2)).Monic := fun p hp =>
    monicizePolyK_monic (fun h0 => (Finset.mem_filter.mp hp).2 (add_eq_zero_iff_eq_polyK.mp h0))
  have hmon2 : ∀ v ∈ fibreShiftsK h, ∀ p ∈ (uShiftsAtK h v ×ˢ uShiftsAtK h v).filter (fun p => p.1 ≠ p.2),
      (Polynomial.C (p.1 + p.2).leadingCoeff⁻¹ * (p.1 + p.2)).Monic := fun _ _ p hp =>
    monicizePolyK_monic (fun h0 => (Finset.mem_filter.mp hp).2 (add_eq_zero_iff_eq_polyK.mp h0))
  have hv_deg : ∀ v ∈ fibreShiftsK h, v.natDegree ≤ m := fun v hv => by
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hv; exact (hdeg j).2
  have hu_deg : ∀ v, ∀ u ∈ uShiftsAtK h v, u.natDegree ≤ m := fun v u hu => by
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hu; exact (hdeg j).1
  unfold badShiftPolyK
  refine Polynomial.natDegree_mul_le.trans ?_
  have h1 : (∏ p ∈ (fibreShiftsK h ×ˢ fibreShiftsK h).filter (fun p => p.1 ≠ p.2),
      Polynomial.C (p.1 + p.2).leadingCoeff⁻¹ * (p.1 + p.2)).natDegree ≤ L ^ 2 * m := by
    rw [Polynomial.natDegree_prod_of_monic _ _ hmon1]
    calc _ ≤ ∑ _p ∈ (fibreShiftsK h ×ˢ fibreShiftsK h).filter (fun p => p.1 ≠ p.2), m :=
          Finset.sum_le_sum (fun p hp => by
            have hpm := Finset.mem_product.mp (Finset.mem_filter.mp hp).1
            exact (Polynomial.natDegree_C_mul_le _ _).trans
              ((Polynomial.natDegree_add_le _ _).trans (max_le (hv_deg _ hpm.1) (hv_deg _ hpm.2))))
      _ = ((fibreShiftsK h ×ˢ fibreShiftsK h).filter (fun p => p.1 ≠ p.2)).card * m := by
          rw [Finset.sum_const, smul_eq_mul]
      _ ≤ (fibreShiftsK h ×ˢ fibreShiftsK h).card * m :=
          Nat.mul_le_mul_right m (Finset.card_le_card (Finset.filter_subset _ _))
      _ ≤ L ^ 2 * m := by
          rw [Finset.card_product, sq]
          exact Nat.mul_le_mul_right m (Nat.mul_le_mul (fibreShiftsK_card_le h) (fibreShiftsK_card_le h))
  have h2 : (∏ v ∈ fibreShiftsK h,
      ∏ p ∈ (uShiftsAtK h v ×ˢ uShiftsAtK h v).filter (fun p => p.1 ≠ p.2),
        Polynomial.C (p.1 + p.2).leadingCoeff⁻¹ * (p.1 + p.2)).natDegree ≤ L ^ 3 * m := by
    rw [Polynomial.natDegree_prod_of_monic _ _ (fun v hv => Polynomial.monic_prod_of_monic _ _ (hmon2 v hv))]
    calc _ ≤ ∑ _v ∈ fibreShiftsK h, L ^ 2 * m := Finset.sum_le_sum (fun v hv => by
          rw [Polynomial.natDegree_prod_of_monic _ _ (hmon2 v hv)]
          calc _ ≤ ∑ _p ∈ (uShiftsAtK h v ×ˢ uShiftsAtK h v).filter (fun p => p.1 ≠ p.2), m :=
                Finset.sum_le_sum (fun p hp => by
                  have hpm := Finset.mem_product.mp (Finset.mem_filter.mp hp).1
                  exact (Polynomial.natDegree_C_mul_le _ _).trans
                    ((Polynomial.natDegree_add_le _ _).trans (max_le (hu_deg v _ hpm.1) (hu_deg v _ hpm.2))))
            _ = ((uShiftsAtK h v ×ˢ uShiftsAtK h v).filter (fun p => p.1 ≠ p.2)).card * m := by
                rw [Finset.sum_const, smul_eq_mul]
            _ ≤ (uShiftsAtK h v ×ˢ uShiftsAtK h v).card * m :=
                Nat.mul_le_mul_right m (Finset.card_le_card (Finset.filter_subset _ _))
            _ ≤ L ^ 2 * m := by
                rw [Finset.card_product, sq]
                exact Nat.mul_le_mul_right m (Nat.mul_le_mul (uShiftsAtK_card_le h v) (uShiftsAtK_card_le h v)))
      _ = (fibreShiftsK h).card * (L ^ 2 * m) := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ L * (L ^ 2 * m) := Nat.mul_le_mul_right _ (fibreShiftsK_card_le h)
      _ = L ^ 3 * m := by ring
  calc _ ≤ L ^ 2 * m + L ^ 3 * m := add_le_add h1 h2
    _ = (L ^ 2 + L ^ 3) * m := by ring

/-- Degree upper bound `(tdualBadShiftPolyK h).natDegree ≤ (L² + L³) * m` whenever all split parts
have degree `≤ m`. -/
theorem tdualBadShiftPolyK_natDegree_le_of_deg_le {L m : ℕ} {h : Fin L → K[X]}
    (hdeg : ∀ j : Fin L, (split0K (h j)).natDegree ≤ m ∧ (split1K (h j)).natDegree ≤ m) :
    (tdualBadShiftPolyK h).natDegree ≤ (L ^ 2 + L ^ 3) * m := by
  have hmon1 : ∀ p ∈ (uShiftsK h ×ˢ uShiftsK h).filter (fun p => p.1 ≠ p.2),
      (monicizePolyK (p.1 + p.2)).Monic := fun p hp =>
    monicizePolyK_monic (fun h0 => (Finset.mem_filter.mp hp).2 (add_eq_zero_iff_eq_polyK.mp h0))
  have hmon2 : ∀ u ∈ uShiftsK h, ∀ p ∈ (vShiftsAtK h u ×ˢ vShiftsAtK h u).filter (fun p => p.1 ≠ p.2),
      (monicizePolyK (p.1 + p.2)).Monic := fun _ _ p hp =>
    monicizePolyK_monic (fun h0 => (Finset.mem_filter.mp hp).2 (add_eq_zero_iff_eq_polyK.mp h0))
  have hu_deg : ∀ u ∈ uShiftsK h, u.natDegree ≤ m := fun u hu => by
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hu; exact (hdeg j).1
  have hv_deg : ∀ u, ∀ v ∈ vShiftsAtK h u, v.natDegree ≤ m := fun u v hv => by
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hv; exact (hdeg j).2
  unfold tdualBadShiftPolyK
  refine Polynomial.natDegree_mul_le.trans ?_
  have h1 : (∏ p ∈ (uShiftsK h ×ˢ uShiftsK h).filter (fun p => p.1 ≠ p.2),
      monicizePolyK (p.1 + p.2)).natDegree ≤ L ^ 2 * m := by
    rw [Polynomial.natDegree_prod_of_monic _ _ hmon1]
    calc _ ≤ ∑ _p ∈ (uShiftsK h ×ˢ uShiftsK h).filter (fun p => p.1 ≠ p.2), m :=
          Finset.sum_le_sum (fun p hp => by
            have hpm := Finset.mem_product.mp (Finset.mem_filter.mp hp).1
            exact (Polynomial.natDegree_C_mul_le _ _).trans
              ((Polynomial.natDegree_add_le _ _).trans (max_le (hu_deg _ hpm.1) (hu_deg _ hpm.2))))
      _ = ((uShiftsK h ×ˢ uShiftsK h).filter (fun p => p.1 ≠ p.2)).card * m := by
          rw [Finset.sum_const, smul_eq_mul]
      _ ≤ (uShiftsK h ×ˢ uShiftsK h).card * m :=
          Nat.mul_le_mul_right m (Finset.card_le_card (Finset.filter_subset _ _))
      _ ≤ L ^ 2 * m := by
          rw [Finset.card_product, sq]
          exact Nat.mul_le_mul_right m (Nat.mul_le_mul (uShiftsK_card_le h) (uShiftsK_card_le h))
  have h2 : (∏ u ∈ uShiftsK h,
      ∏ p ∈ (vShiftsAtK h u ×ˢ vShiftsAtK h u).filter (fun p => p.1 ≠ p.2),
        monicizePolyK (p.1 + p.2)).natDegree ≤ L ^ 3 * m := by
    rw [Polynomial.natDegree_prod_of_monic _ _ (fun u hu => Polynomial.monic_prod_of_monic _ _ (hmon2 u hu))]
    calc _ ≤ ∑ _u ∈ uShiftsK h, L ^ 2 * m := Finset.sum_le_sum (fun u hu => by
          rw [Polynomial.natDegree_prod_of_monic _ _ (hmon2 u hu)]
          calc _ ≤ ∑ _p ∈ (vShiftsAtK h u ×ˢ vShiftsAtK h u).filter (fun p => p.1 ≠ p.2), m :=
                Finset.sum_le_sum (fun p hp => by
                  have hpm := Finset.mem_product.mp (Finset.mem_filter.mp hp).1
                  exact (Polynomial.natDegree_C_mul_le _ _).trans
                    ((Polynomial.natDegree_add_le _ _).trans (max_le (hv_deg u _ hpm.1) (hv_deg u _ hpm.2))))
            _ = ((vShiftsAtK h u ×ˢ vShiftsAtK h u).filter (fun p => p.1 ≠ p.2)).card * m := by
                rw [Finset.sum_const, smul_eq_mul]
            _ ≤ (vShiftsAtK h u ×ˢ vShiftsAtK h u).card * m :=
                Nat.mul_le_mul_right m (Finset.card_le_card (Finset.filter_subset _ _))
            _ ≤ L ^ 2 * m := by
                rw [Finset.card_product, sq]
                exact Nat.mul_le_mul_right m (Nat.mul_le_mul (vShiftsAtK_card_le h u) (vShiftsAtK_card_le h u)))
      _ = (uShiftsK h).card * (L ^ 2 * m) := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ L * (L ^ 2 * m) := Nat.mul_le_mul_right _ (uShiftsK_card_le h)
      _ = L ^ 3 * m := by ring
  calc _ ≤ L ^ 2 * m + L ^ 3 * m := add_le_add h1 h2
    _ = (L ^ 2 + L ^ 3) * m := by ring

/-- Step-1 large bad-shift prime collision predicate: some `F₁ + v` is divisible by a prime
`P ∣ badShiftPolyK h` of degree `> j₁`. -/
def HasLargeBadShiftPrimeStep1K {L : ℕ} (h : Fin L → K[X]) (j₁ : ℕ) (F₁ : K[X]) : Prop :=
  ∃ v ∈ fibreShiftsK h, ∃ P ∈ irredSuppK (F₁ + v), j₁ < P.natDegree ∧ P ∣ badShiftPolyK h

/-- Step-2 large bad-shift prime collision predicate: some `F₀ + u` is divisible by a prime
`P ∣ tdualBadShiftPolyK h` of degree `> j₂`. -/
def HasLargeBadShiftPrimeStep2K {L : ℕ} (h : Fin L → K[X]) (j₂ : ℕ) (F₀ : K[X]) : Prop :=
  ∃ u ∈ uShiftsK h, ∃ P ∈ irredSuppK (F₀ + u), j₂ < P.natDegree ∧ P ∣ tdualBadShiftPolyK h

/-- Exact shift-uniform density bound for large divisors of a monic polynomial `B` on `MonicDegK K d`. -/
theorem density_exists_large_dvd_monic {d j₀ : ℕ} {U : Finset K[X]} {B : K[X]}
    (hBm : B.Monic) (hUdeg : ∀ v ∈ U, v.natDegree < d) :
    letI : Fintype (MonicDegK K d) := fintypeMonicDegK K d
    (((Finset.univ : Finset (MonicDegK K d)).filter
        (fun M => ∃ v ∈ U, ∃ P ∈ irredSuppK (M.1 + v), j₀ < P.natDegree ∧ P ∣ B)).card : ℝ) /
      (qK K : ℝ) ^ d ≤
      (U.card : ℝ) * (B.natDegree : ℝ) * (qK K : ℝ) ^ (-(j₀ : ℤ)) := by
  let _ : Fintype (MonicDegK K d) := fintypeMonicDegK K d
  have hqpos : (0 : ℝ) < (qK K : ℝ) := qK_cast_pos (K := K)
  have hqge1 : (1 : ℝ) ≤ (qK K : ℝ) := by exact_mod_cast (le_trans (by decide : 1 ≤ 2) (two_le_qK (K := K)))
  set S_P := (irredSuppK B).filter (fun P => j₀ < P.natDegree ∧ P.natDegree ≤ d)
  have hcov : (Finset.univ : Finset (MonicDegK K d)).filter
      (fun M => ∃ v ∈ U, ∃ P ∈ irredSuppK (M.1 + v), j₀ < P.natDegree ∧ P ∣ B) ⊆
      U.biUnion (fun v => S_P.biUnion (fun P =>
        (Finset.univ : Finset (MonicDegK K d)).filter (fun M => P ∣ M.1 + v))) := by
    intro M hM
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hM
    obtain ⟨v, hv, P, hPm, hPj, hPB⟩ := hM
    have hMvd : (M.1 + v).natDegree = d := by
      rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (by rw [M.2.2]; exact hUdeg v hv), M.2.2]
    have hMv_ne : M.1 + v ≠ 0 := by
      have hd1 : 1 ≤ d := by have := hUdeg v hv; omega
      intro h0; rw [h0, Polynomial.natDegree_zero] at hMvd; omega
    have hP_dvd : P ∣ M.1 + v := ((mem_irredSuppK_iff hMv_ne).mp hPm).2.2
    have hPd_le : P.natDegree ≤ d := hMvd ▸ Polynomial.natDegree_le_of_dvd hP_dvd hMv_ne
    have hP_in_B : P ∈ irredSuppK B := (mem_irredSuppK_iff hBm.ne_zero).mpr
      ⟨monic_of_mem_irredSuppK hPm, irreducible_of_mem_irredSuppK hPm, hPB⟩
    exact Finset.mem_biUnion.mpr ⟨v, hv, Finset.mem_biUnion.mpr
      ⟨P, Finset.mem_filter.mpr ⟨hP_in_B, hPj, hPd_le⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ M, hP_dvd⟩⟩⟩
  have hcard_one : ∀ v ∈ U, ∀ P ∈ S_P,
      (((Finset.univ : Finset (MonicDegK K d)).filter (fun M => P ∣ M.1 + v)).card : ℝ) / (qK K : ℝ) ^ d ≤
        (qK K : ℝ) ^ (-(j₀ : ℤ)) := fun v hv P hP => by
    have hPf := Finset.mem_filter.mp hP
    have hPm := monic_of_mem_irredSuppK hPf.1
    set e := monicDegShiftEquivK (hUdeg v hv)
    have hbij : ((Finset.univ : Finset (MonicDegK K d)).filter (fun M => P ∣ M.1 + v)).card =
        (dvdFinsetK K d P).card := by
      refine Finset.card_bij (fun M _ => e M)
        (fun M hM => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hM).2⟩)
        (fun _ _ _ _ h => e.injective h)
        (fun M hM => ⟨e.symm M, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          have heq : (e.symm M).1 + v = M.1 := congrArg Subtype.val (e.apply_symm_apply M)
          exact heq.symm ▸ (Finset.mem_filter.mp hM).2⟩, e.apply_symm_apply M⟩)
    rw [hbij, card_monicDegK_dvd d hPm, ite_eq_left hPf.2.2]
    have hdiv : ((qK K ^ (d - P.natDegree) : ℕ) : ℝ) / (qK K : ℝ) ^ d = (qK K : ℝ) ^ (-(P.natDegree : ℤ)) := by
      push_cast; rw [zpow_neg, zpow_natCast]
      have hqd : (qK K : ℝ) ^ d = (qK K : ℝ) ^ (d - P.natDegree) * (qK K : ℝ) ^ P.natDegree := by
        rw [← pow_add, Nat.sub_add_cancel hPf.2.2]
      rw [hqd]; field_simp [hqpos.ne']
    rw [hdiv, zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
    exact inv_anti₀ (by positivity) (pow_le_pow_right₀ hqge1 (le_of_lt hPf.2.1))
  have hnat : ((Finset.univ : Finset (MonicDegK K d)).filter
      (fun M => ∃ v ∈ U, ∃ P ∈ irredSuppK (M.1 + v), j₀ < P.natDegree ∧ P ∣ B)).card ≤
      ∑ v ∈ U, ∑ P ∈ S_P, ((Finset.univ : Finset (MonicDegK K d)).filter (fun M => P ∣ M.1 + v)).card :=
    ((Finset.card_le_card hcov).trans Finset.card_biUnion_le).trans
      (Finset.sum_le_sum (fun _ _ => Finset.card_biUnion_le))
  have hSP_card : S_P.card ≤ B.natDegree :=
    (Finset.card_le_card (Finset.filter_subset _ _)).trans (card_irredSuppK_le_natDegree_of_monic hBm)
  calc _ ≤ ((∑ v ∈ U, ∑ P ∈ S_P,
            (((Finset.univ : Finset (MonicDegK K d)).filter (fun M => P ∣ M.1 + v)).card : ℝ))) / (qK K : ℝ) ^ d := by
        refine div_le_div_of_nonneg_right ?_ (by positivity)
        exact_mod_cast hnat
    _ = ∑ v ∈ U, ∑ P ∈ S_P,
          (((Finset.univ : Finset (MonicDegK K d)).filter (fun M => P ∣ M.1 + v)).card : ℝ) / (qK K : ℝ) ^ d := by
        rw [Finset.sum_div]; exact Finset.sum_congr rfl (fun _ _ => Finset.sum_div _ _ _)
    _ ≤ ∑ _v ∈ U, ∑ _P ∈ S_P, (qK K : ℝ) ^ (-(j₀ : ℤ)) :=
        Finset.sum_le_sum (fun v hv => Finset.sum_le_sum (fun P hP => hcard_one v hv P hP))
    _ = (U.card : ℝ) * (S_P.card : ℝ) * (qK K : ℝ) ^ (-(j₀ : ℤ)) := by
        simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]
    _ ≤ (U.card : ℝ) * (B.natDegree : ℝ) * (qK K : ℝ) ^ (-(j₀ : ℤ)) := by
        refine mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (by exact_mod_cast hSP_card) (Nat.cast_nonneg _)) (by positivity)

/-- Exact shift-uniform density bound for large divisors of a monic polynomial `B` on `degreeLT K D`. -/
theorem density_exists_large_dvd_degreeLT {D j₀ : ℕ} {U : Finset K[X]} {B : K[X]}
    (hBm : B.Monic) (hUdeg : ∀ v ∈ U, v.natDegree < D) :
    letI : Fintype (Polynomial.degreeLT K D) := fintypeDegreeLTK K D
    (((Finset.univ : Finset (Polynomial.degreeLT K D)).filter
        (fun F => ∃ v ∈ U, ∃ P ∈ irredSuppK (F.1 + v), j₀ < P.natDegree ∧ P ∣ B)).card : ℝ) /
      (qK K : ℝ) ^ D ≤
      (U.card : ℝ) * (B.natDegree : ℝ) * (qK K : ℝ) ^ (-(j₀ : ℤ)) := by
  let _ : Fintype (Polynomial.degreeLT K D) := fintypeDegreeLTK K D
  have hqpos : (0 : ℝ) < (qK K : ℝ) := qK_cast_pos (K := K)
  have hqge1 : (1 : ℝ) ≤ (qK K : ℝ) := by exact_mod_cast (le_trans (by decide : 1 ≤ 2) (two_le_qK (K := K)))
  set S_P := (irredSuppK B).filter (fun P => j₀ < P.natDegree ∧ P.natDegree ≤ D)
  have hcov : (Finset.univ : Finset (Polynomial.degreeLT K D)).filter
      (fun F => ∃ v ∈ U, ∃ P ∈ irredSuppK (F.1 + v), j₀ < P.natDegree ∧ P ∣ B) ⊆
      U.biUnion (fun v => S_P.biUnion (fun P =>
        (Finset.univ : Finset (Polynomial.degreeLT K D)).filter (fun F => P ∣ F.1 + v))) := by
    intro F hF
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hF
    obtain ⟨v, hv, P, hPm, hPj, hPB⟩ := hF
    have hFv_ne : F.1 + v ≠ 0 := by
      intro h0; rw [h0] at hPm; simp [irredSuppK] at hPm
    have hFv_mem : F.1 + v ∈ Polynomial.degreeLT K D :=
      Submodule.add_mem _ F.2 (mem_degreeLTK_of_natDegree_lt (hUdeg v hv))
    have hP_dvd : P ∣ F.1 + v := ((mem_irredSuppK_iff hFv_ne).mp hPm).2.2
    have hPd_le : P.natDegree ≤ D :=
      (Polynomial.natDegree_le_of_dvd hP_dvd hFv_ne).trans (le_of_lt (natDegree_lt_of_mem_degreeLTK hFv_mem hFv_ne))
    have hP_in_B : P ∈ irredSuppK B := (mem_irredSuppK_iff hBm.ne_zero).mpr
      ⟨monic_of_mem_irredSuppK hPm, irreducible_of_mem_irredSuppK hPm, hPB⟩
    exact Finset.mem_biUnion.mpr ⟨v, hv, Finset.mem_biUnion.mpr
      ⟨P, Finset.mem_filter.mpr ⟨hP_in_B, hPj, hPd_le⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ F, hP_dvd⟩⟩⟩
  have hcard_one : ∀ v ∈ U, ∀ P ∈ S_P,
      (((Finset.univ : Finset (Polynomial.degreeLT K D)).filter (fun F => P ∣ F.1 + v)).card : ℝ) / (qK K : ℝ) ^ D ≤
        (qK K : ℝ) ^ (-(j₀ : ℤ)) := fun v _ P hP => by
    have hPf := Finset.mem_filter.mp hP
    have hPm := monic_of_mem_irredSuppK hPf.1
    rw [card_degreeLTK_dvd_shift hPm hPf.2.2 v]
    have hdiv : ((qK K ^ (D - P.natDegree) : ℕ) : ℝ) / (qK K : ℝ) ^ D = (qK K : ℝ) ^ (-(P.natDegree : ℤ)) := by
      push_cast; rw [zpow_neg, zpow_natCast]
      have hqd : (qK K : ℝ) ^ D = (qK K : ℝ) ^ (D - P.natDegree) * (qK K : ℝ) ^ P.natDegree := by
        rw [← pow_add, Nat.sub_add_cancel hPf.2.2]
      rw [hqd]; field_simp [hqpos.ne']
    rw [hdiv, zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
    exact inv_anti₀ (by positivity) (pow_le_pow_right₀ hqge1 (le_of_lt hPf.2.1))
  have hnat : ((Finset.univ : Finset (Polynomial.degreeLT K D)).filter
      (fun F => ∃ v ∈ U, ∃ P ∈ irredSuppK (F.1 + v), j₀ < P.natDegree ∧ P ∣ B)).card ≤
      ∑ v ∈ U, ∑ P ∈ S_P, ((Finset.univ : Finset (Polynomial.degreeLT K D)).filter (fun F => P ∣ F.1 + v)).card :=
    ((Finset.card_le_card hcov).trans Finset.card_biUnion_le).trans
      (Finset.sum_le_sum (fun _ _ => Finset.card_biUnion_le))
  have hSP_card : S_P.card ≤ B.natDegree :=
    (Finset.card_le_card (Finset.filter_subset _ _)).trans (card_irredSuppK_le_natDegree_of_monic hBm)
  calc _ ≤ ((∑ v ∈ U, ∑ P ∈ S_P,
            (((Finset.univ : Finset (Polynomial.degreeLT K D)).filter (fun F => P ∣ F.1 + v)).card : ℝ))) / (qK K : ℝ) ^ D := by
        refine div_le_div_of_nonneg_right ?_ (by positivity)
        exact_mod_cast hnat
    _ = ∑ v ∈ U, ∑ P ∈ S_P,
          (((Finset.univ : Finset (Polynomial.degreeLT K D)).filter (fun F => P ∣ F.1 + v)).card : ℝ) / (qK K : ℝ) ^ D := by
        rw [Finset.sum_div]; exact Finset.sum_congr rfl (fun _ _ => Finset.sum_div _ _ _)
    _ ≤ ∑ _v ∈ U, ∑ _P ∈ S_P, (qK K : ℝ) ^ (-(j₀ : ℤ)) :=
        Finset.sum_le_sum (fun v hv => Finset.sum_le_sum (fun P hP => hcard_one v hv P hP))
    _ = (U.card : ℝ) * (S_P.card : ℝ) * (qK K : ℝ) ^ (-(j₀ : ℤ)) := by
        simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]
    _ ≤ (U.card : ℝ) * (B.natDegree : ℝ) * (qK K : ℝ) ^ (-(j₀ : ℤ)) := by
        refine mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (by exact_mod_cast hSP_card) (Nat.cast_nonneg _)) (by positivity)

/-! ## §2. Shift-Uniform Bad Row & Column Predicates and Exact Density Bounds -/

/-- Shift-by-shift bad predicate on `degreeLT K D` (degree drop OR bad sqfull/smooth/prime bands
for `F + v`), requiring ONLY `v.natDegree < D`. -/
def isBadShiftsDegLTK (U : Finset K[X]) (D κ₀ j₀ hstar D₀ aTop bTop aMid bMid : ℕ) (F : K[X]) : Prop :=
  ∃ v ∈ U,
    (F + v = 0 ∨ (F + v).natDegree < D - κ₀) ∨
    (hstar < (sqfullPartK (F + v)).natDegree ∨
     D₀ < (j0SmoothSqfK j₀ (F + v)).natDegree ∨
     (∃ P ∈ irredSuppK (F + v), aTop ≤ P.natDegree ∧ P.natDegree ≤ bTop) ∨
     (∃ P ∈ irredSuppK (F + v), aMid ≤ P.natDegree ∧ P.natDegree ≤ bMid))

/-- Exact density bound for `isBadShiftsDegLTK` via translation bijection `F ↦ F + v` on `degreeLT K D`,
valid for **all** shifts `v ∈ U` with `v.natDegree < D` (no `v.natDegree < D - κ₀` needed!). -/
theorem density_isBadShiftsDegLTK {D κ₀ j₀ hstar D₀ aTop bTop aMid bMid : ℕ}
    {U : Finset K[X]} (hκ : κ₀ < D) (hUdeg : ∀ v ∈ U, v.natDegree < D)
    (haTop : 1 ≤ aTop) (haMid : 1 ≤ aMid) {α : ℝ} (hα0 : 0 < α) :
    letI : Fintype (Polynomial.degreeLT K D) := fintypeDegreeLTK K D
    (((Finset.univ : Finset (Polynomial.degreeLT K D)).filter
        (fun F => isBadShiftsDegLTK U D κ₀ j₀ hstar D₀ aTop bTop aMid bMid F.1)).card : ℝ) /
      (qK K : ℝ) ^ D ≤
      (U.card : ℝ) *
        ((qK K : ℝ) ^ (-(κ₀ : ℤ)) +
         (1 - (qK K : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹ ^ 2 * (qK K : ℝ) ^ (-(hstar : ℝ) / 2) +
         (qK K : ℝ) ^ (-α * (D₀ : ℝ)) * Real.exp ((j₀ : ℝ) * (qK K : ℝ) ^ (α * (j₀ : ℝ))) +
         ((bTop + 1 - aTop : ℕ) : ℝ) / (aTop : ℝ) +
         ((bMid + 1 - aMid : ℕ) : ℝ) / (aMid : ℝ)) := by
  let _ : Fintype (Polynomial.degreeLT K D) := fintypeDegreeLTK K D
  have hqpos : (0 : ℝ) < (qK K : ℝ) := qK_cast_pos (K := K)
  let P0 : K[X] → Prop := fun G =>
    (G = 0 ∨ G.natDegree < D - κ₀) ∨
    isBadPolyBandsK ({0} : Finset K[X]) j₀ hstar D₀ aTop bTop aMid bMid G
  have hP0_iff : ∀ G : K[X],
      ((G = 0 ∨ G.natDegree < D - κ₀) ∨
       (hstar < (sqfullPartK G).natDegree ∨ D₀ < (j0SmoothSqfK j₀ G).natDegree ∨
        (∃ P ∈ irredSuppK G, aTop ≤ P.natDegree ∧ P.natDegree ≤ bTop) ∨
        (∃ P ∈ irredSuppK G, aMid ≤ P.natDegree ∧ P.natDegree ≤ bMid))) ↔ P0 G := fun G => by
    simp [P0, isBadPolyBandsK]
  have hbase : (((Finset.univ : Finset (Polynomial.degreeLT K D)).filter (fun G => P0 G.1)).card : ℝ) /
      (qK K : ℝ) ^ D ≤
      (qK K : ℝ) ^ (-(κ₀ : ℤ)) +
      (1 - (qK K : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹ ^ 2 * (qK K : ℝ) ^ (-(hstar : ℝ) / 2) +
      (qK K : ℝ) ^ (-α * (D₀ : ℝ)) * Real.exp ((j₀ : ℝ) * (qK K : ℝ) ^ (α * (j₀ : ℝ))) +
      ((bTop + 1 - aTop : ℕ) : ℝ) / (aTop : ℝ) +
      ((bMid + 1 - aMid : ℕ) : ℝ) / (aMid : ℝ) := by
    have h0 := density_degDrop_or_isBadPolyBandsK_degreeLT (K := K) (D := D) (κ₀ := κ₀)
      (j₀ := j₀) (hstar := hstar) (D₀ := D₀) (aTop := aTop) (bTop := bTop) (aMid := aMid) (bMid := bMid)
      (U := ({0} : Finset K[X])) (le_of_lt hκ)
      (fun v hv => by rw [Finset.mem_singleton.mp hv, Polynomial.natDegree_zero]; omega)
      haTop haMid hα0
    simp only [Finset.card_singleton, Nat.cast_one, one_mul] at h0
    linarith
  have hshift_card : ∀ v ∈ U,
      ((Finset.univ : Finset (Polynomial.degreeLT K D)).filter (fun F => P0 (F.1 + v))).card =
        ((Finset.univ : Finset (Polynomial.degreeLT K D)).filter (fun G => P0 G.1)).card := fun v hv => by
    let v_el : Polynomial.degreeLT K D := ⟨v, mem_degreeLTK_of_natDegree_lt (hUdeg v hv)⟩
    refine Finset.card_bij (fun F _ => F + v_el)
      (fun F hF => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hF).2⟩)
      (fun F₁ _ F₂ _ h => add_right_cancel h)
      (fun G hG => ⟨G + v_el, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        change P0 ((G.1 + v) + v)
        rw [add_assoc, add_self_polyK, add_zero]
        exact (Finset.mem_filter.mp hG).2⟩, Subtype.ext (by
        change (G.1 + v) + v = G.1; rw [add_assoc, add_self_polyK, add_zero])⟩)
  have hcov : (Finset.univ : Finset (Polynomial.degreeLT K D)).filter
      (fun F => isBadShiftsDegLTK U D κ₀ j₀ hstar D₀ aTop bTop aMid bMid F.1) ⊆
      U.biUnion (fun v => (Finset.univ : Finset (Polynomial.degreeLT K D)).filter (fun F => P0 (F.1 + v))) := by
    intro F hF
    obtain ⟨v, hv, hbad⟩ := (Finset.mem_filter.mp hF).2
    exact Finset.mem_biUnion.mpr ⟨v, hv, Finset.mem_filter.mpr ⟨Finset.mem_univ F, (hP0_iff _).mp hbad⟩⟩
  have hcard_le : ((Finset.univ : Finset (Polynomial.degreeLT K D)).filter
      (fun F => isBadShiftsDegLTK U D κ₀ j₀ hstar D₀ aTop bTop aMid bMid F.1)).card ≤
      U.card * ((Finset.univ : Finset (Polynomial.degreeLT K D)).filter (fun G => P0 G.1)).card := by
    calc _ ≤ ∑ v ∈ U, ((Finset.univ : Finset (Polynomial.degreeLT K D)).filter (fun F => P0 (F.1 + v))).card :=
          (Finset.card_le_card hcov).trans Finset.card_biUnion_le
      _ = ∑ _v ∈ U, ((Finset.univ : Finset (Polynomial.degreeLT K D)).filter (fun G => P0 G.1)).card :=
          Finset.sum_congr rfl hshift_card
      _ = _ := by rw [Finset.sum_const, smul_eq_mul]
  calc _ ≤ ((U.card : ℝ) * (((Finset.univ : Finset (Polynomial.degreeLT K D)).filter (fun G => P0 G.1)).card : ℝ)) /
            (qK K : ℝ) ^ D := by
        refine div_le_div_of_nonneg_right ?_ (by positivity)
        exact_mod_cast hcard_le
    _ = (U.card : ℝ) * ((((Finset.univ : Finset (Polynomial.degreeLT K D)).filter (fun G => P0 G.1)).card : ℝ) /
          (qK K : ℝ) ^ D) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hbase (Nat.cast_nonneg _)

/-- Shift-uniform bad row predicate for odd `n = 2m + 1` on `MonicDegK K m`. -/
def isBadRowOddUnifK {L : ℕ} (h : Fin L → K[X]) (m j₁ K_gap hstar D₀ : ℕ) (F₁ : K[X]) : Prop :=
  isBadRowOddK h m j₁ K_gap hstar D₀ F₁ ∨ HasLargeBadShiftPrimeStep1K h j₁ F₁

/-- Shift-uniform bad row predicate for even `n = 2m` on `Polynomial.degreeLT K m`. -/
def isBadRowEvenUnifK {L : ℕ} (h : Fin L → K[X]) (m κ₀ j₁ K_gap hstar D₀ : ℕ) (F₁ : K[X]) : Prop :=
  isBadShiftsDegLTK (fibreShiftsK h) m κ₀ j₁ hstar D₀
    (m - (2 * κ₀ + K_gap)) m ((m - (2 * κ₀ + K_gap)) / 2) ((m + 1) / 2) F₁ ∨
  HasLargeBadShiftPrimeStep1K h j₁ F₁

/-- Shift-uniform bad column predicate for even `n = 2m` on `MonicDegK K m`. -/
def isBadColEvenUnifK {L : ℕ} (h : Fin L → K[X]) (m j₂ K_gap hstar D₀ : ℕ) (F₀ : K[X]) : Prop :=
  isBadColEvenK h m j₂ K_gap hstar D₀ F₀ ∨ HasLargeBadShiftPrimeStep2K h j₂ F₀

/-- Shift-uniform bad column predicate for odd `n = 2m + 1` on `Polynomial.degreeLT K (m + 1)`. -/
def isBadColOddUnifK {L : ℕ} (h : Fin L → K[X]) (m κ₀ j₂ K_gap hstar D₀ : ℕ) (F₀ : K[X]) : Prop :=
  isBadShiftsDegLTK (uShiftsK h) (m + 1) κ₀ j₂ hstar D₀
    (m - (2 * κ₀ + K_gap)) (m + 1) ((m - (2 * κ₀ + K_gap)) / 2) ((m + 1) / 2) F₀ ∨
  HasLargeBadShiftPrimeStep2K h j₂ F₀

private theorem filter_or_card_le_30b {α : Type*} [DecidableEq α] (s : Finset α)
    (P Q : α → Prop) [DecidablePred P] [DecidablePred Q] :
    (s.filter (fun x => P x ∨ Q x)).card ≤ (s.filter P).card + (s.filter Q).card := by
  have hsub : s.filter (fun x => P x ∨ Q x) ⊆ s.filter P ∪ s.filter Q := by
    intro x hx
    obtain ⟨hxs, hp | hq⟩ := Finset.mem_filter.mp hx
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hxs, hp⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hxs, hq⟩)
  exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)

/-! ## §3. Step 1 Shift-Uniform CRT Splits & Good-Row `O(1 / m^3)` Bounds -/

omit [Fintype K] [CharP K 2] in
theorem list_prod_monic_30b {Bs : List K[X]} (hBs : ∀ B ∈ Bs, B.Monic) : Bs.prod.Monic := by
  induction Bs with
  | nil => exact Polynomial.monic_one
  | cons B rest ih => exact (hBs B List.mem_cons_self).mul (ih (fun Q hQ => hBs Q (List.mem_cons_of_mem B hQ)))

omit [Fintype K] [CharP K 2] in
theorem list_prod_isCoprime_30b {Bs : List K[X]} {M : K[X]}
    (hBs : ∀ B ∈ Bs, IsCoprime B M) : IsCoprime Bs.prod M := by
  induction Bs with
  | nil => exact isCoprime_one_left
  | cons B rest ih =>
    rw [List.prod_cons]
    exact (hBs B List.mem_cons_self).mul_left (ih (fun Q hQ => hBs Q (List.mem_cons_of_mem B hQ)))

theorem abs_finset_prod_le_one_int_30b {ι : Type*} (s : Finset ι) (f : ι → ℤ)
    (hf : ∀ i ∈ s, |f i| ≤ 1) : |∏ i ∈ s, f i| ≤ 1 := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, abs_mul]
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    nlinarith [abs_nonneg (f a), abs_nonneg (∏ i ∈ s, f i)]

omit [Fintype K] [CharP K 2] in
theorem prime_dvd_finset_prod_30b {ι : Type*} {s : Finset ι} {f : ι → K[X]} {P : K[X]}
    (hP : Prime P) (hdvd : P ∣ ∏ i ∈ s, f i) : ∃ i ∈ s, P ∣ f i := by
  induction s using Finset.induction_on with
  | empty => simp at hdvd; exact absurd (isUnit_of_dvd_one hdvd) hP.not_isUnit
  | insert a s ha ih =>
    rw [Finset.prod_insert ha] at hdvd
    rcases hP.dvd_or_dvd hdvd with h1 | h2
    · exact ⟨a, Finset.mem_insert_self a s, h1⟩
    · obtain ⟨i, hi, hPi⟩ := ih h2; exact ⟨i, Finset.mem_insert_of_mem hi, hPi⟩

theorem sum_biUnion_nat_le_30b {ι α : Type*} [DecidableEq α] (s : Finset ι)
    (t : ι → Finset α) (f : α → ℕ) :
    (∑ x ∈ s.biUnion t, f x) ≤ ∑ i ∈ s, ∑ x ∈ t i, f x := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have hu := Finset.sum_union_inter (s₁ := t a) (s₂ := s.biUnion t) (f := f)
    omega

omit [Fintype K] [CharP K 2] in
private theorem modByMonic_eq_of_dvd_sub_30b {P a b : K[X]} (hPm : P.Monic) (hdvd : P ∣ a - b) :
    a %ₘ P = b %ₘ P := by
  rw [← sub_eq_zero, ← Polynomial.sub_modByMonic, Polynomial.modByMonic_eq_zero_iff_dvd hPm]
  exact hdvd

private theorem chiProdK_mul_30b (Mof : K[X] → K[X]) (Uof : K[X] → Finset K[X])
    {A B : K[X]} (hA : A ≠ 0) (hB : B ≠ 0) (hcop : IsCoprime A B) (x : K[X] × K[X]) :
    chiProdK Mof Uof (A * B) x = chiProdK Mof Uof A x * chiProdK Mof Uof B x := by
  unfold chiProdK
  have hdisj : Disjoint (irredSuppK A) (irredSuppK B) := by
    rw [Finset.disjoint_left]; intro P hPA hPB
    have hPr := prime_of_mem_irredSuppK hPA; have hPm := monic_of_mem_irredSuppK hPA
    exact hPr.not_isUnit (hcop.isUnit_of_dvd'
      ((dvd_iff_multK_pos hPm hPr hA).mpr (multK_pos_of_mem_irredSuppK hPA))
      ((dvd_iff_multK_pos hPm hPr hB).mpr (multK_pos_of_mem_irredSuppK hPB)))
  have hun : irredSuppK (A * B) = irredSuppK A ∪ irredSuppK B := by
    ext P; simp only [Finset.mem_union, mem_irredSuppK_iff (mul_ne_zero hA hB),
      mem_irredSuppK_iff hA, mem_irredSuppK_iff hB]
    constructor
    · rintro ⟨hPm, hPirr, hdvd⟩
      rcases (UniqueFactorizationMonoid.irreducible_iff_prime.mp hPirr).dvd_or_dvd hdvd with h1 | h2
      · exact Or.inl ⟨hPm, hPirr, h1⟩
      · exact Or.inr ⟨hPm, hPirr, h2⟩
    · rintro (⟨hPm, hPirr, h1⟩ | ⟨hPm, hPirr, h2⟩)
      · exact ⟨hPm, hPirr, dvd_mul_of_dvd_left h1 B⟩
      · exact ⟨hPm, hPirr, dvd_mul_of_dvd_right h2 A⟩
  rw [hun, Finset.prod_union hdisj]

private theorem chiProdK_list_prod_30b (Mof : K[X] → K[X]) (Uof : K[X] → Finset K[X])
    (x : K[X] × K[X]) {Bs : List K[X]} (hBs_mon : ∀ B ∈ Bs, B.Monic) (hBs_pw : Bs.Pairwise IsCoprime) :
    chiProdK Mof Uof Bs.prod x = (Bs.map (fun B => chiProdK Mof Uof B x)).prod := by
  induction Bs with
  | nil =>
    simp only [List.prod_nil, List.map_nil, chiProdK]
    have h1 : irredSuppK (1 : K[X]) = ∅ := by
      ext P; simp only [Finset.notMem_empty, iff_false, mem_irredSuppK_iff one_ne_zero]
      rintro ⟨_, hIrr, hd⟩; exact hIrr.not_isUnit (isUnit_of_dvd_one hd)
    rw [h1, Finset.prod_empty]
  | cons B rest ih =>
    rcases List.pairwise_cons.mp hBs_pw with ⟨hBrest, hrestpw⟩
    have hBm := hBs_mon B List.mem_cons_self
    have hrestm := list_prod_monic_30b (fun Q hQ => hBs_mon Q (List.mem_cons_of_mem B hQ))
    have hcopB : IsCoprime B rest.prod :=
      (list_prod_isCoprime_30b (fun Q hQ => (hBrest Q hQ).symm)).symm
    rw [List.prod_cons, chiProdK_mul_30b Mof Uof hBm.ne_zero hrestm.ne_zero hcopB,
      List.map_cons, List.prod_cons, ih (fun Q hQ => hBs_mon Q (List.mem_cons_of_mem B hQ)) hrestpw]

theorem chiProdK_tdual_mul_30b (compγ : K[X] → K) (compIsTdiv : K[X] → Bool)
    (compCaff : K[X] → K[X] × K[X]) (compM : K[X] → K[X]) (compU : K[X] → Finset K[X])
    {A B : K[X]} (hA : A ≠ 0) (hB : B ≠ 0) (hcop : IsCoprime A B) (x : K[X] × K[X]) :
    chiProdK_tdual compγ compIsTdiv compCaff compM compU (A * B) x =
      chiProdK_tdual compγ compIsTdiv compCaff compM compU A x *
      chiProdK_tdual compγ compIsTdiv compCaff compM compU B x := by
  unfold chiProdK_tdual
  have hdisj : Disjoint (irredSuppK A) (irredSuppK B) := by
    rw [Finset.disjoint_left]; intro P hPA hPB
    have hPr := prime_of_mem_irredSuppK hPA; have hPm := monic_of_mem_irredSuppK hPA
    exact hPr.not_isUnit (hcop.isUnit_of_dvd'
      ((dvd_iff_multK_pos hPm hPr hA).mpr (multK_pos_of_mem_irredSuppK hPA))
      ((dvd_iff_multK_pos hPm hPr hB).mpr (multK_pos_of_mem_irredSuppK hPB)))
  have hun : irredSuppK (A * B) = irredSuppK A ∪ irredSuppK B := by
    ext P; simp only [Finset.mem_union, mem_irredSuppK_iff (mul_ne_zero hA hB),
      mem_irredSuppK_iff hA, mem_irredSuppK_iff hB]
    constructor
    · rintro ⟨hPm, hPirr, hdvd⟩
      rcases (UniqueFactorizationMonoid.irreducible_iff_prime.mp hPirr).dvd_or_dvd hdvd with h1 | h2
      · exact Or.inl ⟨hPm, hPirr, h1⟩
      · exact Or.inr ⟨hPm, hPirr, h2⟩
    · rintro (⟨hPm, hPirr, h1⟩ | ⟨hPm, hPirr, h2⟩)
      · exact ⟨hPm, hPirr, dvd_mul_of_dvd_left h1 B⟩
      · exact ⟨hPm, hPirr, dvd_mul_of_dvd_right h2 A⟩
  rw [hun, Finset.prod_union hdisj]

theorem chiProdK_tdual_list_prod_30b (compγ : K[X] → K) (compIsTdiv : K[X] → Bool)
    (compCaff : K[X] → K[X] × K[X]) (compM : K[X] → K[X]) (compU : K[X] → Finset K[X])
    (x : K[X] × K[X]) {Bs : List K[X]} (hBs_mon : ∀ B ∈ Bs, B.Monic) (hBs_pw : Bs.Pairwise IsCoprime) :
    chiProdK_tdual compγ compIsTdiv compCaff compM compU Bs.prod x =
      (Bs.map (fun B => chiProdK_tdual compγ compIsTdiv compCaff compM compU B x)).prod := by
  induction Bs with
  | nil =>
    simp only [List.prod_nil, List.map_nil, chiProdK_tdual]
    have h1 : irredSuppK (1 : K[X]) = ∅ := by
      ext P; simp only [Finset.notMem_empty, iff_false, mem_irredSuppK_iff one_ne_zero]
      rintro ⟨_, hIrr, hd⟩; exact hIrr.not_isUnit (isUnit_of_dvd_one hd)
    rw [h1, Finset.prod_empty]
  | cons B rest ih =>
    rcases List.pairwise_cons.mp hBs_pw with ⟨hBrest, hrestpw⟩
    have hBm := hBs_mon B List.mem_cons_self
    have hrestm := list_prod_monic_30b (fun Q hQ => hBs_mon Q (List.mem_cons_of_mem B hQ))
    have hcopB : IsCoprime B rest.prod :=
      (list_prod_isCoprime_30b (fun Q hQ => (hBrest Q hQ).symm)).symm
    rw [List.prod_cons, chiProdK_tdual_mul_30b _ _ _ _ _ hBm.ne_zero hrestm.ne_zero hcopB,
      List.map_cons, List.prod_cons, ih (fun Q hQ => hBs_mon Q (List.mem_cons_of_mem B hQ)) hrestpw]

/-! ### §3a. Step 1 Odd (`n = 2m + 1`): Shift-Uniform CRT Split Without `badShiftPolyK ∣ R` -/

/-- Shift-uniform admissible split for Step 1 Odd: replaces global `badShiftPolyK h ∣ R` by the
fibre-local condition `P ∈ irredSuppK (sqfreePartK (F₁ + v)) → P ∣ badShiftPolyK h → P ∣ R`. -/
structure UnifStep1OddSplitK {L : ℕ} (h : Fin L → K[X]) (F₁ : K[X]) (m_box j₀ : ℕ) where
  R : K[X]
  Bs : List K[X]
  Qstar : K[X]
  hRm : R.Monic
  hRdeg : 2 * R.natDegree + 2 ≤ m_box
  hbadR : ∀ v ∈ fibreShiftsK h, ∀ P ∈ irredSuppK (sqfreePartK (F₁ + v)),
    P ∣ badShiftPolyK h → P ∣ R
  hsqfR : ∀ v ∈ fibreShiftsK h, sqfullPartK (F₁ + v) ∣ R
  hBs_mon : ∀ B ∈ Bs, B.Monic
  hBs_pw : Bs.Pairwise IsCoprime
  hBsR : ∀ B ∈ Bs, IsCoprime B R
  hBsQ : ∀ B ∈ Bs, IsCoprime B Qstar
  hBs_deg : ∀ B ∈ Bs, B.natDegree + j₀ ≤ m_box
  hQmon : Qstar.Monic
  hQsqf : Squarefree Qstar
  hQR : IsCoprime Qstar R
  hQdeg_ge : (m_box + 1) / 2 ≤ Qstar.natDegree
  hQdeg_lt : Qstar.natDegree < m_box
  hQdeg1 : 1 ≤ Qstar.natDegree
  hQ_large : ∀ P ∈ irredSuppK Qstar, j₀ < P.natDegree
  hB_large : ∀ B ∈ Bs, ∀ P ∈ irredSuppK B, j₀ < P.natDegree
  hcover : ∀ v ∈ fibreShiftsK h, ∀ P ∈ irredSuppK (sqfreePartK (F₁ + v)),
    P ∣ R ∨ P ∣ Bs.prod ∨ P ∣ Qstar
  hsub : ∀ P ∈ irredSuppK (Bs.prod * Qstar),
    ∃ v ∈ fibreShiftsK h, P ∈ irredSuppK (sqfreePartK (F₁ + v))

/-- Abstract numeric VdC RHS for `UnifStep1OddSplitK`. -/
noncomputable def unifStep1OddVdCRhsK {L : ℕ} {h : Fin L → K[X]} {F₁ : K[X]} {m_box j₀ : ℕ}
    (S : UnifStep1OddSplitK h F₁ m_box j₀) : ℝ :=
  let t := S.Bs.length
  let k := 3 * t + 1
  let ω := (irredSuppK S.Qstar).card
  let E_ind := (2 : ℝ) ^ (k - 3) * (L : ℝ) *
    ∑ r : Fin t, ∑ P ∈ irredSuppK (S.Bs[r.1]), (qK K : ℝ) ^ (-(P.natDegree : ℤ))
  let diagT := (qK K : ℝ) ^ (-(m_box - S.Qstar.natDegree : ℤ))
  let divT := (ω : ℝ) * (qK K : ℝ) ^ (-(j₀ : ℤ))
  let maxB := (Finset.univ : Finset (Fin t)).fold max (0 : ℝ)
    (fun r => (qK K : ℝ) ^ (-(m_box - (S.Bs[r.1]).natDegree : ℤ)))
  let stabT := (ω : ℝ) * (2 : ℝ) ^ k * (L : ℝ) *
    ((qK K : ℝ) ^ (-(j₀ : ℤ)) + (qK K : ℝ) ^ (-(m_box - 2 * S.R.natDegree : ℤ)) + maxB)
  let walshT := ((2 : ℝ) ^ (k + 1) * (L : ℝ)) ^ ω * (qK K : ℝ) ^ (-(m_box - S.Qstar.natDegree : ℤ))
  (E_ind + Real.sqrt (diagT + divT + stabT + walshT)) ^ (1 / ((2 ^ k : ℕ) : ℝ))

private noncomputable def unifMultiFibreRK {L : ℕ} (h : Fin L → K[X]) (F₁ R : K[X])
    (x : K[X] × K[X]) : ℤ :=
  ∏ v ∈ fibreShiftsK h,
    (∏ u ∈ uShiftsAtK h v, chiSingleHcanK (F₁ + v) u x) *
    (∏ P ∈ (irredSuppK (sqfreePartK (F₁ + v))).filter (fun P => P ∣ R),
      chiMultiPK (F₁ + v) (uShiftsAtK h v) P x)

private theorem abs_unifMultiFibreRK_le_one {L : ℕ} (h : Fin L → K[X]) (F₁ R : K[X])
    (x : K[X] × K[X]) : |unifMultiFibreRK h F₁ R x| ≤ 1 := by
  unfold unifMultiFibreRK
  refine abs_finset_prod_le_one_int_30b (fibreShiftsK h) _ (fun v _ => ?_)
  rw [abs_mul]
  exact (mul_le_mul
    (abs_finset_prod_le_one_int_30b _ _ (fun _ _ => abs_chiSingleHcanK_le_one _ _ _))
    (abs_finset_prod_le_one_int_30b _ _ (fun _ _ => abs_chiMultiPK_le_one _ _ _ _))
    (abs_nonneg _) zero_le_one).trans_eq (mul_one 1)

private theorem unifMultiFibreRK_periodic {L : ℕ} {h : Fin L → K[X]} {F₁ R : K[X]}
    (hsqfR : ∀ v ∈ fibreShiftsK h, sqfullPartK (F₁ + v) ∣ R)
    (x δ : K[X] × K[X]) (h1 : R ∣ δ.1) (h2 : R ∣ δ.2) :
    unifMultiFibreRK h F₁ R (x + δ) = unifMultiFibreRK h F₁ R x := by
  have hsub1 : (x + δ).1 - x.1 = δ.1 := add_sub_cancel_left x.1 δ.1
  have hsub2 : (x + δ).2 - x.2 = δ.2 := add_sub_cancel_left x.2 δ.2
  unfold unifMultiFibreRK; refine Finset.prod_congr rfl (fun v hv => congrArg₂ (· * ·) ?_ ?_)
  · exact Finset.prod_congr rfl (fun u _ => chiSingleHcanK_periodic (hsqfR v hv) x δ h1 h2)
  · refine Finset.prod_congr rfl (fun P hP => ?_)
    have hPR := (Finset.mem_filter.mp hP).2
    have hPmon := monic_of_mem_irredSuppK (Finset.mem_filter.mp hP).1
    rw [chiMultiPK_modByMonic _ _ hPmon, chiMultiPK_modByMonic _ _ hPmon x]
    exact congrArg (chiMultiPK (F₁ + v) (uShiftsAtK h v) P) (Prod.ext
      (modByMonic_eq_of_dvd_sub_30b hPmon (hsub1.symm ▸ dvd_trans hPR h1))
      (modByMonic_eq_of_dvd_sub_30b hPmon (hsub2.symm ▸ dvd_trans hPR h2)))

/-- Shift-uniform Step-1 Odd phase-twisted sub-box VdC bound via `Part30a.prop_multifibre_vdc_twisted_Fq`. -/
theorem odd_unif_twisted_avg_le_vdc {L : ℕ} {h : Fin L → K[X]} (hinj : Function.Injective h)
    {m j₀ : ℕ} (hm : 1 ≤ m)
    (hdeg : ∀ j : Fin L, (split0K (h j)).natDegree ≤ m ∧ (split1K (h j)).natDegree < m)
    {F₁ : MonicDegK K m}
    (S : UnifStep1OddSplitK h F₁.1 (m + 1) j₀)
    {Φ : K[X] → ZMod 2} (hΦ : HasANFDegLeTwoK Φ) :
    (|oddPhaseFibreSumK h m Φ F₁.1| : ℝ) / (qK K : ℝ) ^ (m + 1) ≤ unifStep1OddVdCRhsK S := by
  let _ : Fintype (Polynomial.degreeLT K (m + 1)) := fintypeDegreeLTK K (m + 1)
  have hqpos : (0 : ℝ) < (qK K : ℝ) := qK_cast_pos (K := K)
  have hM_pos : ∀ v ∈ fibreShiftsK h, (F₁.1 + v).Monic ∧ 1 ≤ (F₁.1 + v).natDegree ∧ (F₁.1 + v).natDegree = m := by
    intro v hv; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv
    have hvd : (split1K (h i)).natDegree < m := (hdeg i).2
    have hlt : (split1K (h i)).degree < F₁.1.degree := by
      rw [Polynomial.degree_eq_natDegree F₁.2.1.ne_zero, F₁.2.2]
      exact lt_of_le_of_lt Polynomial.degree_le_natDegree (WithBot.coe_lt_coe.mpr hvd)
    have hd : (F₁.1 + split1K (h i)).natDegree = m := by
      rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (by rw [F₁.2.2]; exact hvd), F₁.2.2]
    exact ⟨F₁.2.1.add_of_left hlt, by omega, hd⟩
  set α := (m + 1 + 1) / 2; set β := (m + 1) / 2
  have hαβ : α + β = m + 1 := by dsimp only [α, β]; omega
  have hbal : α = β ∨ α = β + 1 := by dsimp only [α, β]; omega
  have hBpm : S.Bs.prod.Monic := list_prod_monic_30b S.hBs_mon
  have hcop_all : IsCoprime (S.Bs.prod * S.Qstar) S.R := (list_prod_isCoprime_30b S.hBsR).mul_left S.hQR
  have hPnb_of_mem : ∀ P ∈ irredSuppK (S.Bs.prod * S.Qstar), ¬ (P ∣ badShiftPolyK h) := by
    intro P hP hd
    obtain ⟨v, hv, hPmem⟩ := S.hsub P hP
    have hPpr := prime_of_mem_irredSuppK hP
    have hPdvd := ((mem_irredSuppK_iff (hBpm.mul S.hQmon).ne_zero).mp hP).2.2
    exact hPpr.not_isUnit (hcop_all.isUnit_of_dvd' hPdvd (S.hbadR v hv P hPmem hd))
  have hv_uniq : ∀ P, ¬ (P ∣ badShiftPolyK h) → ∀ v₁ ∈ fibreShiftsK h, ∀ v₂ ∈ fibreShiftsK h,
      P ∣ F₁.1 + v₁ → P ∣ F₁.1 + v₂ → v₁ = v₂ := fun P hPnb v₁ hv₁ v₂ hv₂ h1 h2 => by
    by_contra hne
    have hsum : v₁ + v₂ = (F₁.1 + v₁) + (F₁.1 + v₂) := by
      calc v₁ + v₂ = (F₁.1 + F₁.1) + (v₁ + v₂) := by rw [add_self_polyK, zero_add]
        _ = _ := by ring
    exact hPnb (dvd_trans (hsum ▸ dvd_add h1 h2) (dvd_badShiftPolyK_of_ne_fibre hv₁ hv₂ hne))
  let vOf : K[X] → K[X] := fun P =>
    if hex : ∃ v ∈ fibreShiftsK h, P ∈ irredSuppK (sqfreePartK (F₁.1 + v))
    then Classical.choose hex else 0
  let Mof : K[X] → K[X] := fun P => F₁.1 + vOf P
  let Uof : K[X] → Finset K[X] := fun P => uShiftsAtK h (vOf P)
  have hdisj : ∀ v₁ ∈ fibreShiftsK h, ∀ v₂ ∈ fibreShiftsK h, v₁ ≠ v₂ →
      Disjoint ((irredSuppK (sqfreePartK (F₁.1 + v₁))).filter (fun P => ¬ (P ∣ S.R)))
               ((irredSuppK (sqfreePartK (F₁.1 + v₂))).filter (fun P => ¬ (P ∣ S.R))) := by
    intro v₁ hv₁ v₂ hv₂ hne; rw [Finset.disjoint_left]; intro P h1 h2
    have hP1 := Finset.mem_filter.mp h1; have hP2 := Finset.mem_filter.mp h2
    have hPpr := prime_of_mem_irredSuppK hP1.1; have hPmon := monic_of_mem_irredSuppK hP1.1
    have hd1 : P ∣ F₁.1 + v₁ := (dvd_iff_multK_pos hPmon hPpr (hM_pos v₁ hv₁).1.ne_zero).mpr
      (multK_pos_of_mem_irredSuppK (mem_irredSuppK_sqfreePartK.mp hP1.1).1)
    have hd2 : P ∣ F₁.1 + v₂ := (dvd_iff_multK_pos hPmon hPpr (hM_pos v₂ hv₂).1.ne_zero).mpr
      (multK_pos_of_mem_irredSuppK (mem_irredSuppK_sqfreePartK.mp hP2.1).1)
    exact hne (hv_uniq P (fun hdb => hP1.2 (S.hbadR v₁ hv₁ P hP1.1 hdb)) v₁ hv₁ v₂ hv₂ hd1 hd2)
  have hunion : (fibreShiftsK h).biUnion (fun v =>
      (irredSuppK (sqfreePartK (F₁.1 + v))).filter (fun P => ¬ (P ∣ S.R))) =
      irredSuppK (S.Bs.prod * S.Qstar) := by
    ext P; simp only [Finset.mem_biUnion, Finset.mem_filter]
    constructor
    · rintro ⟨v, hv, hPmem, hPnr⟩
      have hdvd : P ∣ S.Bs.prod * S.Qstar := by
        rcases S.hcover v hv P hPmem with hR' | hB' | hQ'
        · exact absurd hR' hPnr
        · exact dvd_mul_of_dvd_left hB' _
        · exact dvd_mul_of_dvd_right hQ' _
      exact (mem_irredSuppK_iff (hBpm.mul S.hQmon).ne_zero).mpr
        ⟨monic_of_mem_irredSuppK hPmem, irreducible_of_mem_irredSuppK hPmem, hdvd⟩
    · intro hP; obtain ⟨v, hv, hPmem⟩ := S.hsub P hP
      have hPpr := prime_of_mem_irredSuppK hP
      have hPdvd := ((mem_irredSuppK_iff (hBpm.mul S.hQmon).ne_zero).mp hP).2.2
      exact ⟨v, hv, hPmem, fun hPR => hPpr.not_isUnit (hcop_all.isUnit_of_dvd' hPdvd hPR)⟩
  have hv_eq : ∀ v ∈ fibreShiftsK h, ∀ P ∈ (irredSuppK (sqfreePartK (F₁.1 + v))).filter
      (fun P => ¬ (P ∣ S.R)), vOf P = v := by
    intro v hv P hP; have hm := Finset.mem_filter.mp hP
    have hex : ∃ w ∈ fibreShiftsK h, P ∈ irredSuppK (sqfreePartK (F₁.1 + w)) := ⟨v, hv, hm.1⟩
    have hspec := Classical.choose_spec hex
    rw [show vOf P = Classical.choose hex by dsimp only [vOf]; rw [dite_eq_left hex]]
    have hPpr := prime_of_mem_irredSuppK hm.1; have hPmon := monic_of_mem_irredSuppK hm.1
    exact hv_uniq P (fun hdb => hm.2 (S.hbadR v hv P hm.1 hdb)) (Classical.choose hex) hspec.1 v hv
      ((dvd_iff_multK_pos hPmon hPpr (hM_pos _ hspec.1).1.ne_zero).mpr
        (multK_pos_of_mem_irredSuppK (mem_irredSuppK_sqfreePartK.mp hspec.2).1))
      ((dvd_iff_multK_pos hPmon hPpr (hM_pos v hv).1.ne_zero).mpr
        (multK_pos_of_mem_irredSuppK (mem_irredSuppK_sqfreePartK.mp hm.1).1))
  have hloc : ∀ P ∈ irredSuppK (S.Bs.prod * S.Qstar),
      P ∣ Mof P ∧ ¬ (P ^ 2 ∣ Mof P) ∧ (Uof P).Nonempty ∧ (Uof P).card ≤ L ∧
      (∀ u₁ ∈ Uof P, ∀ u₂ ∈ Uof P, u₁ ≠ u₂ → ¬ (P ∣ u₁ + u₂)) := by
    intro P hP
    have hex := S.hsub P hP
    have hspec : vOf P ∈ fibreShiftsK h ∧ P ∈ irredSuppK (sqfreePartK (F₁.1 + vOf P)) := by
      dsimp only [vOf]; rw [dite_eq_left hex]; exact Classical.choose_spec hex
    have hPpr := prime_of_mem_irredSuppK hP; have hPmon := monic_of_mem_irredSuppK hP
    have hM0 := (hM_pos (vOf P) hspec.1).1.ne_zero
    have hmem := mem_irredSuppK_sqfreePartK.mp hspec.2
    refine ⟨(dvd_iff_multK_pos hPmon hPpr hM0).mpr (multK_pos_of_mem_irredSuppK hmem.1),
      fun hsq => by
        have hm1 : multK (Mof P) P = 1 := hmem.2
        have hm2 : 2 ≤ multK (Mof P) P := (pow_dvd_iff_multK_le hPmon hPpr hM0 2).mp hsq
        omega,
      Finset.card_pos.mp (uShiftsAtK_card_pos hspec.1), uShiftsAtK_card_le h (vOf P),
      fun u₁ hu₁ u₂ hu₂ hne hd =>
        hPnb_of_mem P hP (dvd_trans hd (dvd_badShiftPolyK_of_ne_uShift hspec.1 hu₁ hu₂ hne))⟩
  let ε : ℤ := ∏ v ∈ fibreShiftsK h, ∏ _u ∈ uShiftsAtK h v, oddInfSignK K m
  have hε1 : |ε| = 1 := by
    unfold ε; rw [Finset.abs_prod]
    exact Finset.prod_eq_one (fun v _ => by rw [Finset.abs_prod]; exact Finset.prod_eq_one (fun _ _ => abs_oddInfSignK m))
  have hpt : ∀ x ∈ subBoxK α β 0,
      (∏ i : Fin L, muK (frobNormMapK x ^ 2 + Polynomial.X * F₁.1 ^ 2 + h i)) =
        ε * unifMultiFibreRK h F₁.1 S.R x *
          (∏ r : Fin S.Bs.length, chiProdK Mof Uof (S.Bs[r.1]) x) * chiProdK Mof Uof S.Qstar x := by
    intro x hx
    have hfx_mem : frobNormMapK x ∈ Polynomial.degreeLT K (m + 1) := by
      have hm' := (mem_subBoxK_zero_iff_frobNormMapK_mem hbal x).mp hx; rwa [hαβ] at hm'
    have hsingle : ∀ v ∈ fibreShiftsK h, ∀ u ∈ uShiftsAtK h v,
        muK ((frobNormMapK x + u) ^ 2 + Polynomial.X * (F₁.1 + v) ^ 2) =
          oddInfSignK K m * chiSingleHcanK (F₁.1 + v) u x *
            ∏ P ∈ irredSuppK (sqfreePartK (F₁.1 + v)), chiMultiPK (F₁.1 + v) {u} P x := by
      intro v hv u hu
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hu
      have hud : (split0K (h i)).natDegree ≤ m := (hdeg i).1
      have hle_m : (frobNormMapK x + split0K (h i)).natDegree ≤ m := by
        refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ hud)
        by_cases h0 : frobNormMapK x = 0
        · rw [h0, Polynomial.natDegree_zero]; omega
        · have := natDegree_lt_of_mem_degreeLTK hfx_mem h0; omega
      exact single_crt_split_of_sign_K (hM_pos v hv).1 _ _ (fun W hcop hW =>
        muK_frob_single_odd hm hle_m (hM_pos v hv).1 (hM_pos v hv).2.2 hcop hW)
    rw [prod_muK_eq_prod_fibres hinj]
    have hfib_eq : ∀ v ∈ fibreShiftsK h,
        (∏ u ∈ uShiftsAtK h v, muK ((frobNormMapK x + u) ^ 2 + Polynomial.X * (F₁.1 + v) ^ 2)) =
        (∏ _u ∈ uShiftsAtK h v, oddInfSignK K m) *
        ((∏ u ∈ uShiftsAtK h v, chiSingleHcanK (F₁.1 + v) u x) *
         (∏ P ∈ (irredSuppK (sqfreePartK (F₁.1 + v))).filter (fun P => P ∣ S.R),
            chiMultiPK (F₁.1 + v) (uShiftsAtK h v) P x)) *
        (∏ P ∈ (irredSuppK (sqfreePartK (F₁.1 + v))).filter (fun P => ¬ (P ∣ S.R)),
            chiMultiPK (F₁.1 + v) (uShiftsAtK h v) P x) := fun v hv => by
      rw [Finset.prod_congr rfl (fun u hu => hsingle v hv u hu), Finset.prod_mul_distrib,
        Finset.prod_mul_distrib, Finset.prod_comm,
        Finset.prod_congr rfl (fun P _ => prod_chiMultiPK_singleton (F₁.1 + v)
          (Finset.card_pos.mp (uShiftsAtK_card_pos hv)) P x),
        ← Finset.prod_filter_mul_prod_filter_not (irredSuppK (sqfreePartK (F₁.1 + v))) (fun P => P ∣ S.R)]
      simp only [mul_assoc]
    have hnonR : (∏ v ∈ fibreShiftsK h,
        ∏ P ∈ (irredSuppK (sqfreePartK (F₁.1 + v))).filter (fun P => ¬ (P ∣ S.R)),
          chiMultiPK (F₁.1 + v) (uShiftsAtK h v) P x) =
        (∏ r : Fin S.Bs.length, chiProdK Mof Uof (S.Bs[r.1]) x) * chiProdK Mof Uof S.Qstar x := by
      have h1 : (∏ v ∈ fibreShiftsK h,
          ∏ P ∈ (irredSuppK (sqfreePartK (F₁.1 + v))).filter (fun P => ¬ (P ∣ S.R)),
            chiMultiPK (F₁.1 + v) (uShiftsAtK h v) P x) =
          chiProdK Mof Uof (S.Bs.prod * S.Qstar) x := by
        unfold chiProdK; rw [← hunion, Finset.prod_biUnion hdisj]
        exact Finset.prod_congr rfl (fun v hv => Finset.prod_congr rfl (fun P hP => by
          dsimp only [Mof, Uof]; rw [hv_eq v hv P hP]))
      rw [h1, chiProdK_mul_30b Mof Uof hBpm.ne_zero S.hQmon.ne_zero
        (list_prod_isCoprime_30b S.hBsQ), chiProdK_list_prod_30b Mof Uof x S.hBs_mon S.hBs_pw]
      have hlist : (S.Bs.map (fun B => chiProdK Mof Uof B x)).prod =
          ∏ r : Fin S.Bs.length, chiProdK Mof Uof (S.Bs[r.1]) x := by
        rw [← List.prod_ofFn]
        congr 1
        exact List.ext_getElem (by simp) (fun i _ _ => by simp)
      rw [hlist]
    rw [Finset.prod_congr rfl hfib_eq, Finset.prod_mul_distrib, Finset.prod_mul_distrib, hnonR]
    have hε_def : (∏ v ∈ fibreShiftsK h, ∏ _u ∈ uShiftsAtK h v, oddInfSignK K m) = ε := rfl
    have hR_def : (∏ v ∈ fibreShiftsK h,
        ((∏ u ∈ uShiftsAtK h v, chiSingleHcanK (F₁.1 + v) u x) *
         (∏ P ∈ (irredSuppK (sqfreePartK (F₁.1 + v))).filter (fun P => P ∣ S.R),
            chiMultiPK (F₁.1 + v) (uShiftsAtK h v) P x))) = unifMultiFibreRK h F₁.1 S.R x := rfl
    rw [hε_def, hR_def]; ring
  let data : FibreSplitDataK K := {
    α := α, β := β, hbal := hbal, x₀ := 0, L := L, t := S.Bs.length, j₀ := j₀,
    R := S.R, B := fun r => S.Bs[r.1], Qstar := S.Qstar,
    fR := unifMultiFibreRK h F₁.1 S.R, compM := Mof, compU := Uof,
    hRm := S.hRm, hRdegA := by have := S.hRdeg; omega, hRdegB := by have := S.hRdeg; omega,
    hfR_abs := abs_unifMultiFibreRK_le_one h F₁.1 S.R,
    hfR_inv := fun x t₁ t₂ => unifMultiFibreRK_periodic S.hsqfR x (S.R * t₁, S.R * t₂) ⟨t₁, rfl⟩ ⟨t₂, rfl⟩,
    hBm := fun r => S.hBs_mon _ (List.getElem_mem r.2),
    hBdeg := fun r => by rw [hαβ]; exact S.hBs_deg _ (List.getElem_mem r.2),
    hQmon := S.hQmon, hQsqf := S.hQsqf,
    hQdegA := S.hQdeg_ge, hQdegB := by have := S.hQdeg_ge; omega,
    hQdeg_lt := by rw [hαβ]; exact S.hQdeg_lt, hQdeg1 := S.hQdeg1,
    hcopRQ := S.hQR.symm, hcopBQ := fun r => S.hBsQ _ (List.getElem_mem r.2),
    hQ_good := fun P hP => by
      have hPQ : P ∣ S.Bs.prod * S.Qstar := dvd_mul_of_dvd_right ((mem_irredSuppK_iff S.hQmon.ne_zero).mp hP).2.2 _
      have hPmem : P ∈ irredSuppK (S.Bs.prod * S.Qstar) :=
        (mem_irredSuppK_iff (hBpm.mul S.hQmon).ne_zero).mpr
          ⟨monic_of_mem_irredSuppK hP, irreducible_of_mem_irredSuppK hP, hPQ⟩
      obtain ⟨h1, h2, h3, h4, h5⟩ := hloc P hPmem
      exact ⟨h1, h2, S.hQ_large P hP, h3, h4, h5⟩,
    hB_U := fun r P hP => by
      have hBr := List.getElem_mem r.2
      have hPB : P ∣ S.Bs.prod * S.Qstar := dvd_mul_of_dvd_left
        (dvd_trans ((mem_irredSuppK_iff (S.hBs_mon _ hBr).ne_zero).mp hP).2.2 (List.dvd_prod hBr)) _
      have hPmem : P ∈ irredSuppK (S.Bs.prod * S.Qstar) :=
        (mem_irredSuppK_iff (hBpm.mul S.hQmon).ne_zero).mpr
          ⟨monic_of_mem_irredSuppK hP, irreducible_of_mem_irredSuppK hP, hPB⟩
      exact (hloc P hPmem).2.2.2.1 }
  let Ψ : (K[X] × K[X]) → ZMod 2 := fun x => Φ (frobNormMapK x ^ 2 + Polynomial.X * F₁.1 ^ 2)
  have hΨ : ANFDegreeLeK 2 Ψ := by
    have h1 := quad_step1_pullback_anf2 hΦ (1 : K) F₁.1
    simpa only [map_one, one_mul] using h1
  have hsum_eq : oddPhaseFibreSumK h m Φ F₁.1 = ε * subBoxTwistedSumK data Ψ := by
    have hbij : oddPhaseFibreSumK h m Φ F₁.1 =
        ∑ x ∈ subBoxK α β 0,
          (∏ i : Fin L, muK (frobNormMapK x ^ 2 + Polynomial.X * F₁.1 ^ 2 + h i)) * signZ2 (Ψ x) := by
      unfold oddPhaseFibreSumK
      refine Finset.sum_bij (fun F₀ _ => splitPairK F₀.1)
        (fun F₀ _ => (mem_subBoxK_zero_iff_frobNormMapK_mem hbal _).mpr
          (by rw [hαβ, frobNormMapK_splitPairK]; exact F₀.2))
        (fun a _ b _ heq => Subtype.ext (by rw [← frobNormMapK_splitPairK a.1, ← frobNormMapK_splitPairK b.1, heq]))
        (fun x hx => ⟨⟨frobNormMapK x, by have := (mem_subBoxK_zero_iff_frobNormMapK_mem hbal x).mp hx; rwa [hαβ] at this⟩,
          Finset.mem_univ _, splitPairK_frobNormMapK x⟩)
        (fun F₀ _ => by dsimp only [Ψ]; rw [frobNormMapK_splitPairK])
    rw [hbij]; unfold subBoxTwistedSumK; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun x hx => ?_)
    rw [hpt x hx]; dsimp only [data]; ring
  have hvdc := prop_multifibre_vdc_twisted_Fq data hΨ
  have hmBox : data.mBox = m + 1 := hαβ
  have hpow_le : ((|subBoxTwistedSumK data Ψ| : ℝ) / (qK K : ℝ) ^ (m + 1)) ^ (2 ^ data.kSteps) ≤
      data.E_ind + Real.sqrt (data.diagTerm + data.divTerm + data.stabTerm + data.walshTerm) := by
    simpa [hmBox] using hvdc
  have hroot : (|subBoxTwistedSumK data Ψ| : ℝ) / (qK K : ℝ) ^ (m + 1) ≤
      (data.E_ind + Real.sqrt (data.diagTerm + data.divTerm + data.stabTerm + data.walshTerm)) ^
        (1 / ((2 ^ data.kSteps : ℕ) : ℝ)) := by
    have hle := Real.rpow_le_rpow (by positivity) hpow_le (by positivity : (0 : ℝ) ≤ 1 / ((2 ^ data.kSteps : ℕ) : ℝ))
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
      mul_one_div_cancel (by positivity : ((2 ^ data.kSteps : ℕ) : ℝ) ≠ 0), Real.rpow_one] at hle
    exact hle
  rw [hsum_eq, Int.cast_mul, abs_mul, show |(ε : ℝ)| = 1 by exact_mod_cast hε1, one_mul]
  refine hroot.trans_eq ?_
  unfold unifStep1OddVdCRhsK FibreSplitDataK.E_ind FibreSplitDataK.diagTerm FibreSplitDataK.divTerm
    FibreSplitDataK.stabTerm FibreSplitDataK.walshTerm FibreSplitDataK.maxBinInv
    FibreSplitDataK.omegaStar FibreSplitDataK.kSteps
  simp only [hmBox]; rfl

/-- Numeric arbitrary-power bound on `unifStep1OddVdCRhsK`. -/
theorem unifStep1OddVdCRhsK_le_of_params_pow {L t_max M_cnt A E_A m mBox j₀ K_gap : ℕ}
    (hL : 1 ≤ L) (hM : 1 ≤ M_cnt) (hm1 : 1 ≤ m)
    {h : Fin L → K[X]} {F₁ : K[X]}
    (S : UnifStep1OddSplitK h F₁ mBox j₀)
    (ht : S.Bs.length ≤ t_max)
    (hE : 2 * A * 2 ^ (3 * t_max + 1) + 1 ≤ E_A)
    (hsumB : (∑ r : Fin S.Bs.length, (irredSuppK (S.Bs[r.1])).card) ≤ M_cnt * m)
    (hωm : (irredSuppK S.Qstar).card ≤ M_cnt * m)
    (hj0 : (qK K : ℝ) ^ (-(j₀ : ℤ)) ≤ (m : ℝ) ^ (-(E_A : ℤ)))
    (hRterm : (qK K : ℝ) ^ (-((mBox - 2 * S.R.natDegree : ℕ) : ℤ)) ≤ (m : ℝ) ^ (-(E_A : ℤ)))
    (hbranch :
      ((irredSuppK S.Qstar).card ≤ 2 ∧ K_gap ≤ mBox - S.Qstar.natDegree ∧
        (qK K : ℝ) ^ (-(K_gap : ℤ)) ≤ (m : ℝ) ^ (-(E_A : ℤ))) ∨
      (48 ≤ mBox ∧ mBox / 6 - 1 ≤ mBox - S.Qstar.natDegree ∧
        ((2 : ℝ) ^ (3 * t_max + 2) * (L : ℝ)) ^ 16 ≤ (qK K : ℝ) ^ j₀ ∧
        (qK K : ℝ) ^ (-((mBox / 16 : ℕ) : ℤ)) ≤ (m : ℝ) ^ (-(E_A : ℤ)))) :
    unifStep1OddVdCRhsK S ≤ vdcPowConst t_max L M_cnt / (m : ℝ) ^ A := by
  have hqpos : (0 : ℝ) < (qK K : ℝ) := qK_cast_pos (K := K)
  have hqge1 : (1 : ℝ) ≤ (qK K : ℝ) := by exact_mod_cast (le_trans (by decide : 1 ≤ 2) (two_le_qK (K := K)))
  set t := S.Bs.length; set k := 3 * t + 1; set r := mBox - S.Qstar.natDegree
  have hE_ind : (2 : ℝ) ^ (k - 3) * (L : ℝ) *
      (∑ i : Fin t, ∑ P ∈ irredSuppK (S.Bs[i.1]), (qK K : ℝ) ^ (-(P.natDegree : ℤ))) ≤
      (2 : ℝ) ^ (3 * t_max + 1) * (L : ℝ) * (M_cnt : ℝ) * (m : ℝ) * (m : ℝ) ^ (-(E_A : ℤ)) := by
    have hsum_le : (∑ i : Fin t, ∑ P ∈ irredSuppK (S.Bs[i.1]), (qK K : ℝ) ^ (-(P.natDegree : ℤ))) ≤
        ((M_cnt * m : ℕ) : ℝ) * (m : ℝ) ^ (-(E_A : ℤ)) := by
      calc _ ≤ ∑ i : Fin t, ∑ _P ∈ irredSuppK (S.Bs[i.1]), (qK K : ℝ) ^ (-(j₀ : ℤ)) :=
            Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun P hP => by
              have hPgt := S.hB_large _ (List.getElem_mem i.2) P hP
              rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
              exact inv_anti₀ (by positivity) (pow_le_pow_right₀ hqge1 (le_of_lt hPgt))))
        _ = ((∑ i : Fin t, (irredSuppK (S.Bs[i.1])).card : ℕ) : ℝ) * (qK K : ℝ) ^ (-(j₀ : ℤ)) := by
            simp_rw [Finset.sum_const, nsmul_eq_mul, ← Finset.sum_mul, Nat.cast_sum]
        _ ≤ ((M_cnt * m : ℕ) : ℝ) * (m : ℝ) ^ (-(E_A : ℤ)) :=
            mul_le_mul (by exact_mod_cast hsumB) hj0 (by positivity) (by positivity)
    have h2k_sub : (2 : ℝ) ^ (k - 3) ≤ (2 : ℝ) ^ (3 * t_max + 1) :=
      pow_le_pow_right₀ (by norm_num) (by dsimp only [k, t]; omega)
    calc _ ≤ (2 : ℝ) ^ (3 * t_max + 1) * (L : ℝ) * (((M_cnt * m : ℕ) : ℝ) * (m : ℝ) ^ (-(E_A : ℤ))) :=
          mul_le_mul (mul_le_mul_of_nonneg_right h2k_sub (Nat.cast_nonneg _)) hsum_le
            (Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => by positivity))) (by positivity)
      _ = _ := by push_cast; ring
  have hmaxB_nn : (0 : ℝ) ≤ (Finset.univ : Finset (Fin t)).fold max (0 : ℝ)
      (fun i => (qK K : ℝ) ^ (-(mBox - (S.Bs[i.1]).natDegree : ℤ))) := by
    have aux : ∀ s : Finset (Fin t), (0 : ℝ) ≤ s.fold max (0 : ℝ)
        (fun i => (qK K : ℝ) ^ (-(mBox - (S.Bs[i.1]).natDegree : ℤ))) := fun s => by
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih => rw [Finset.fold_insert ha]; exact ih.trans (le_max_right _ _)
    exact aux Finset.univ
  have hmaxB_le : (Finset.univ : Finset (Fin t)).fold max (0 : ℝ)
      (fun i => (qK K : ℝ) ^ (-(mBox - (S.Bs[i.1]).natDegree : ℤ))) ≤ (m : ℝ) ^ (-(E_A : ℤ)) := by
    have aux : ∀ s : Finset (Fin t), s.fold max (0 : ℝ)
        (fun i => (qK K : ℝ) ^ (-(mBox - (S.Bs[i.1]).natDegree : ℤ))) ≤ (m : ℝ) ^ (-(E_A : ℤ)) := fun s => by
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.fold_insert ha]; refine max_le ?_ ih
        have hBd := S.hBs_deg _ (List.getElem_mem a.2)
        have hsub : (-(↑mBox - ↑(S.Bs[a.1]).natDegree : ℤ)) =
            -((mBox - (S.Bs[a.1]).natDegree : ℕ) : ℤ) := by omega
        rw [hsub]
        have h1 : (qK K : ℝ) ^ (-((mBox - (S.Bs[a.1]).natDegree : ℕ) : ℤ)) ≤ (qK K : ℝ) ^ (-(j₀ : ℤ)) := by
          rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
          exact inv_anti₀ (by positivity) (pow_le_pow_right₀ hqge1 (by omega))
        exact h1.trans hj0
    exact aux Finset.univ
  have hQsub : (-(↑mBox - ↑S.Qstar.natDegree : ℤ)) = -(r : ℤ) := by have := S.hQdeg_lt; dsimp only [r]; omega
  have hsplit := vdc_rhs_split_le_pow (K := K) (t_max := t_max) (L_eff := L) (M_cnt := M_cnt)
    (A := A) (E_A := E_A) (m := m) (mBox := mBox) (j₀ := j₀) (t := t)
    (ω := (irredSuppK S.Qstar).card) (r := r) (Rdeg := S.R.natDegree)
    hL hM hm1 ht hE hωm (by have := S.hRdeg; omega)
    (mul_nonneg (mul_nonneg (pow_nonneg (by norm_num) _) (Nat.cast_nonneg _))
      (Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => zpow_nonneg hqpos.le _))))
    hmaxB_nn hE_ind hmaxB_le hj0 hRterm
  have hEq : unifStep1OddVdCRhsK S =
      ((2 : ℝ) ^ (k - 3) * (L : ℝ) *
        (∑ i : Fin t, ∑ P ∈ irredSuppK (S.Bs[i.1]), (qK K : ℝ) ^ (-(P.natDegree : ℤ))) +
      Real.sqrt ((qK K : ℝ) ^ (-(r : ℤ)) +
        ((irredSuppK S.Qstar).card : ℝ) * (qK K : ℝ) ^ (-(j₀ : ℤ)) +
        ((irredSuppK S.Qstar).card : ℝ) * (2 : ℝ) ^ k * (L : ℝ) *
          ((qK K : ℝ) ^ (-(j₀ : ℤ)) + (qK K : ℝ) ^ (-(mBox - 2 * S.R.natDegree : ℤ)) +
            (Finset.univ : Finset (Fin t)).fold max (0 : ℝ)
              (fun i => (qK K : ℝ) ^ (-(mBox - (S.Bs[i.1]).natDegree : ℤ)))) +
        ((2 : ℝ) ^ (k + 1) * (L : ℝ)) ^ (irredSuppK S.Qstar).card * (qK K : ℝ) ^ (-(r : ℤ)))) ^
      (1 / ((2 ^ k : ℕ) : ℝ)) := by unfold unifStep1OddVdCRhsK; dsimp only [t, k]; simp only [hQsub]
  have hE' : A * 2 ^ (3 * t_max + 2) ≤ E_A := by
    have : A * 2 ^ (3 * t_max + 2) = 2 * A * 2 ^ (3 * t_max + 1) := by rw [pow_succ]; ring
    omega
  have hbr : ((irredSuppK S.Qstar).card ≤ 2 ∧ K_gap ≤ r ∧
        (qK K : ℝ) ^ (-(K_gap : ℤ)) ≤ (m : ℝ) ^ (-(E_A : ℤ))) ∨
      ((irredSuppK S.Qstar).card * j₀ ≤ mBox ∧ 48 ≤ mBox ∧ mBox / 6 - 1 ≤ r ∧
        ((2 : ℝ) ^ (3 * t_max + 2) * (L : ℝ)) ^ 16 ≤ (qK K : ℝ) ^ j₀ ∧
        (qK K : ℝ) ^ (-((mBox / 16 : ℕ) : ℤ)) ≤ (m : ℝ) ^ (-(E_A : ℤ))) := by
    rcases hbranch with h1 | ⟨h48, hr6, hW16, hq16⟩
    · exact Or.inl h1
    · exact Or.inr ⟨(card_irredSuppK_mul_le_natDegree S.hQmon S.hQ_large).trans (le_of_lt S.hQdeg_lt),
        h48, hr6, hW16, hq16⟩
  have hw := vdc_walsh_root_le_const_div_pow (K := K) (t_max := t_max) (L_eff := L)
    (A := A) (E_A := E_A) (m := m) (mBox := mBox) (j₀ := j₀) (K_gap := K_gap)
    (t := t) (ω := (irredSuppK S.Qstar).card) (r := r) hL hm1 ht hE' hbr
  rw [hEq]
  calc _ ≤ vdcTailConst t_max L M_cnt / (m : ℝ) ^ A + vdcWalshConst t_max L / (m : ℝ) ^ A :=
        hsplit.trans (add_le_add le_rfl hw)
    _ = vdcPowConst t_max L M_cnt / (m : ℝ) ^ A := by unfold vdcPowConst; ring

/-- **Step 1 Odd Shift-Uniform Good-Row `O(1 / m^A)` Bound** (zero `badShiftPolyK` in `R`!). -/
theorem good_row_odd_unif_twisted_avg_le_pow {L A E_A m j₁ K_gap hstar D₀ : ℕ}
    {h : Fin L → K[X]} (hinj : Function.Injective h)
    (hL : 1 ≤ L) (hm48 : 48 ≤ m)
    (hdeg : ∀ j : Fin L, (split0K (h j)).natDegree ≤ m ∧ (split1K (h j)).natDegree < m)
    (hK1 : 1 ≤ K_gap) (hjK : j₁ ≤ K_gap) (hKm : K_gap ≤ m + 1)
    (hE : 2 * A * 2 ^ (6 * L + 1) + 1 ≤ E_A)
    (hR_sum : L * hstar + L * D₀ ≤ (m + 1) / 6)
    (hpack_fit : (2 * L + 1) * j₁ ≤ m)
    (hqj1 : (qK K : ℝ) ^ (-(j₁ : ℤ)) ≤ (m : ℝ) ^ (-(E_A : ℤ)))
    (hqK : (qK K : ℝ) ^ (-(K_gap : ℤ)) ≤ (m : ℝ) ^ (-(E_A : ℤ)))
    (hW16 : ((2 : ℝ) ^ (6 * L + 2) * (L : ℝ)) ^ 16 ≤ (qK K : ℝ) ^ j₁)
    (hqmb16 : (qK K : ℝ) ^ (-(((m + 1) / 16 : ℕ) : ℤ)) ≤ (m : ℝ) ^ (-(E_A : ℤ)))
    {F₁ : MonicDegK K m}
    (hgood : ¬ isBadRowOddUnifK h m j₁ K_gap hstar D₀ F₁.1)
    {Φ : K[X] → ZMod 2} (hΦ : HasANFDegLeTwoK Φ) :
    (|oddPhaseFibreSumK h m Φ F₁.1| : ℝ) / (qK K : ℝ) ^ (m + 1) ≤
      vdcPowConst (2 * L) L L / (m : ℝ) ^ A := by
  have hqpos : (0 : ℝ) < (qK K : ℝ) := qK_cast_pos (K := K)
  have hqge1 : (1 : ℝ) ≤ (qK K : ℝ) := by exact_mod_cast (le_trans (by decide : 1 ≤ 2) (two_le_qK (K := K)))
  unfold isBadRowOddUnifK at hgood; push Not at hgood
  obtain ⟨hgood0, hnobad⟩ := hgood
  unfold isBadRowOddK isBadPolyBandsK at hgood0; push Not at hgood0
  unfold HasLargeBadShiftPrimeStep1K at hnobad; push Not at hnobad
  have hM_mon : ∀ v ∈ fibreShiftsK h, (F₁.1 + v).Monic ∧ (F₁.1 + v).natDegree = m := by
    intro v hv; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv
    have hvd : (split1K (h i)).natDegree < m := (hdeg i).2
    have hlt : (split1K (h i)).degree < F₁.1.degree := by
      rw [Polynomial.degree_eq_natDegree F₁.2.1.ne_zero, F₁.2.2]
      exact lt_of_le_of_lt Polynomial.degree_le_natDegree (WithBot.coe_lt_coe.mpr hvd)
    exact ⟨F₁.2.1.add_of_left hlt,
      by rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (by rw [F₁.2.2]; exact hvd), F₁.2.2]⟩
  have hsqf : ∀ v ∈ fibreShiftsK h, (sqfullPartK (F₁.1 + v)).natDegree ≤ hstar := fun v hv => (hgood0 v hv).1
  have hsm : ∀ v ∈ fibreShiftsK h, (j0SmoothSqfK j₁ (F₁.1 + v)).natDegree ≤ D₀ := fun v hv => (hgood0 v hv).2.1
  set S_lp := (fibreShiftsK h).biUnion (fun v =>
    (irredSuppK (sqfreePartK (F₁.1 + v))).filter (fun P => j₁ < P.natDegree))
  set U_sm := (fibreShiftsK h).biUnion (fun v =>
    (irredSuppK (sqfreePartK (F₁.1 + v))).filter (fun P => P.natDegree ≤ j₁))
  set R := (∏ v ∈ fibreShiftsK h, sqfullPartK (F₁.1 + v)) * (∏ P ∈ U_sm, P)
  have hS_mon : ∀ P ∈ S_lp, P.Monic := fun P hP => by
    obtain ⟨_, _, hPm⟩ := Finset.mem_biUnion.mp hP; exact monic_of_mem_irredSuppK (Finset.mem_filter.mp hPm).1
  have hS_pr : ∀ P ∈ S_lp, Prime P := fun P hP => by
    obtain ⟨_, _, hPm⟩ := Finset.mem_biUnion.mp hP; exact prime_of_mem_irredSuppK (Finset.mem_filter.mp hPm).1
  have hU_mon : ∀ P ∈ U_sm, P.Monic := fun P hP => by
    obtain ⟨_, _, hPm⟩ := Finset.mem_biUnion.mp hP; exact monic_of_mem_irredSuppK (Finset.mem_filter.mp hPm).1
  have hU_pr : ∀ P ∈ U_sm, Prime P := fun P hP => by
    obtain ⟨_, _, hPm⟩ := Finset.mem_biUnion.mp hP; exact prime_of_mem_irredSuppK (Finset.mem_filter.mp hPm).1
  have hRmon : R.Monic :=
    (Polynomial.monic_prod_of_monic _ _ (fun _ _ => sqfullPartK_monic _)).mul
      (Polynomial.monic_prod_of_monic _ _ hU_mon)
  have hRdeg : R.natDegree ≤ L * hstar + L * D₀ := by
    have h1 : (∏ v ∈ fibreShiftsK h, sqfullPartK (F₁.1 + v)).natDegree ≤ L * hstar := by
      rw [Polynomial.natDegree_prod_of_monic _ _ (fun _ _ => sqfullPartK_monic _)]
      calc _ ≤ ∑ _v ∈ fibreShiftsK h, hstar := Finset.sum_le_sum hsqf
        _ = (fibreShiftsK h).card * hstar := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ L * hstar := Nat.mul_le_mul_right _ (fibreShiftsK_card_le h)
    have h2 : (∏ P ∈ U_sm, P).natDegree ≤ L * D₀ := by
      rw [Polynomial.natDegree_prod_of_monic _ _ hU_mon]
      calc ∑ P ∈ U_sm, P.natDegree
          ≤ ∑ v ∈ fibreShiftsK h, ∑ P ∈ (irredSuppK (sqfreePartK (F₁.1 + v))).filter (fun P => P.natDegree ≤ j₁), P.natDegree :=
            sum_biUnion_nat_le_30b _ _ Polynomial.natDegree
        _ ≤ ∑ _v ∈ fibreShiftsK h, D₀ := Finset.sum_le_sum (fun v hv => by
            have hdeg_sm : (j0SmoothSqfK j₁ (F₁.1 + v)).natDegree =
                ∑ P ∈ (irredSuppK (sqfreePartK (F₁.1 + v))).filter (fun P => P.natDegree ≤ j₁), P.natDegree := by
              unfold j0SmoothSqfK
              exact Polynomial.natDegree_prod_of_monic _ _ (fun _ hP => monic_of_mem_irredSuppK (Finset.mem_filter.mp hP).1)
            rw [← hdeg_sm]; exact hsm v hv)
        _ = (fibreShiftsK h).card * D₀ := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ L * D₀ := Nat.mul_le_mul_right _ (fibreShiftsK_card_le h)
    exact Polynomial.natDegree_mul_le.trans (add_le_add h1 h2)
  have hcop_PR : ∀ P ∈ S_lp, IsCoprime P R := fun P hP => by
    obtain ⟨v₁, hv₁, hPm⟩ := Finset.mem_biUnion.mp hP
    obtain ⟨hPsf, hPgt⟩ := Finset.mem_filter.mp hPm
    have hPpr := prime_of_mem_irredSuppK hPsf; have hPmon := monic_of_mem_irredSuppK hPsf
    refine hPpr.irreducible.coprime_iff_not_dvd.mpr (fun hd => ?_)
    rcases hPpr.dvd_or_dvd hd with hsq | hsm'
    · obtain ⟨v₂, hv₂, hPw⟩ := prime_dvd_finset_prod_30b hPpr hsq
      have hPw2 : P ^ 2 ∣ F₁.1 + v₂ := by
        unfold sqfullPartK at hPw
        obtain ⟨Q, hQm, hPQ⟩ := prime_dvd_finset_prod_30b hPpr hPw
        have hQf := Finset.mem_filter.mp hQm
        have heq := monic_prime_dvd_prime_eq hPmon (monic_of_mem_irredSuppK hQf.1)
          hPpr (prime_of_mem_irredSuppK hQf.1) (hPpr.dvd_of_dvd_pow hPQ)
        subst heq; exact (pow_dvd_iff_multK_le hPmon hPpr (hM_mon v₂ hv₂).1.ne_zero 2).mpr hQf.2
      by_cases hveq : v₁ = v₂
      · subst hveq
        have hm1 := (mem_irredSuppK_sqfreePartK.mp hPsf).2
        have hm2 := (pow_dvd_iff_multK_le hPmon hPpr (hM_mon v₁ hv₁).1.ne_zero 2).mp hPw2
        omega
      · have hd1 : P ∣ F₁.1 + v₁ := ((mem_irredSuppK_iff (hM_mon v₁ hv₁).1.ne_zero).mp (mem_irredSuppK_sqfreePartK.mp hPsf).1).2.2
        have hd2 : P ∣ F₁.1 + v₂ := dvd_trans ⟨P, sq P⟩ hPw2
        have hsum : v₁ + v₂ = (F₁.1 + v₁) + (F₁.1 + v₂) := by
          calc v₁ + v₂ = (F₁.1 + F₁.1) + (v₁ + v₂) := by rw [add_self_polyK, zero_add]
            _ = _ := by ring
        have hPb : P ∣ badShiftPolyK h := dvd_trans (hsum ▸ dvd_add hd1 hd2) (dvd_badShiftPolyK_of_ne_fibre hv₁ hv₂ hveq)
        exact hnobad v₁ hv₁ P (mem_irredSuppK_sqfreePartK.mp hPsf).1 hPgt hPb
    · obtain ⟨Q, hQ, hPQ⟩ := prime_dvd_finset_prod_30b hPpr hsm'
      have hQdeg : Q.natDegree ≤ j₁ := by
        obtain ⟨_, _, hQm⟩ := Finset.mem_biUnion.mp hQ; exact (Finset.mem_filter.mp hQm).2
      have heq := monic_prime_dvd_prime_eq hPmon (hU_mon Q hQ) hPpr (hU_pr Q hQ) hPQ
      subst heq; omega
  have hS_deg_le : ∀ P ∈ S_lp, P.natDegree ≤ m := fun P hP => by
    obtain ⟨v, hv, hPm⟩ := Finset.mem_biUnion.mp hP
    have hPsf := (mem_irredSuppK_sqfreePartK.mp (Finset.mem_filter.mp hPm).1).1
    rw [← (hM_mon v hv).2]
    exact Polynomial.natDegree_le_of_dvd ((mem_irredSuppK_iff (hM_mon v hv).1.ne_zero).mp hPsf).2.2 (hM_mon v hv).1.ne_zero
  have hS_no_top : ∀ P ∈ S_lp, ¬ ((m + 1) - K_gap ≤ P.natDegree ∧ P.natDegree ≤ m) := fun P hP ⟨h1, h2⟩ => by
    obtain ⟨v, hv, hPm⟩ := Finset.mem_biUnion.mp hP
    have hPsf := (mem_irredSuppK_sqfreePartK.mp (Finset.mem_filter.mp hPm).1).1
    have := (hgood0 v hv).2.2.1 P hPsf h1; omega
  have hS_no_mid : ∀ P ∈ S_lp, ¬ (((m + 1) - K_gap) / 2 ≤ P.natDegree ∧ P.natDegree ≤ (m + 2) / 2) := fun P hP ⟨h1, h2⟩ => by
    obtain ⟨v, hv, hPm⟩ := Finset.mem_biUnion.mp hP
    have hPsf := (mem_irredSuppK_sqfreePartK.mp (Finset.mem_filter.mp hPm).1).1
    have := (hgood0 v hv).2.2.2 P hPsf h1; omega
  have hS_sum_le : (∑ P ∈ S_lp, P.natDegree) ≤ L * m := by
    calc (∑ P ∈ S_lp, P.natDegree)
        ≤ ∑ v ∈ fibreShiftsK h, ∑ P ∈ (irredSuppK (sqfreePartK (F₁.1 + v))).filter (fun P => j₁ < P.natDegree), P.natDegree :=
          sum_biUnion_nat_le_30b _ _ Polynomial.natDegree
      _ ≤ ∑ _v ∈ fibreShiftsK h, m := Finset.sum_le_sum (fun v hv => by
          set Ssf := irredSuppK (sqfreePartK (F₁.1 + v))
          calc (∑ P ∈ Ssf.filter _, P.natDegree) ≤ ∑ P ∈ Ssf, P.natDegree :=
                Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
            _ = (sqfreePartK (F₁.1 + v)).natDegree := by
                rw [sqfreePartK_eq_prod_irredSuppK, Polynomial.natDegree_prod_of_monic Ssf _ (fun _ hP => monic_of_mem_irredSuppK hP)]
            _ ≤ (F₁.1 + v).natDegree :=
                Polynomial.natDegree_le_of_dvd ⟨sqfullPartK (F₁.1 + v), monic_eq_sqfreePartK_mul_sqfullPartK (hM_mon v hv).1⟩
                  (hM_mon v hv).1.ne_zero
            _ = m := (hM_mon v hv).2)
      _ = (fibreShiftsK h).card * m := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ L * m := Nat.mul_le_mul_right m (fibreShiftsK_card_le h)
  have hS_sum_ge : (m + 1 + 1) / 2 ≤ ∑ P ∈ S_lp, P.natDegree := by
    obtain ⟨v₀, hv₀⟩ := Finset.card_pos.mp (fibreShiftsK_card_pos hL h)
    set Ssf := irredSuppK (sqfreePartK (F₁.1 + v₀))
    set S₁ := Ssf.filter (fun P => j₁ < P.natDegree)
    have htot : m = (sqfullPartK (F₁.1 + v₀)).natDegree + ∑ P ∈ Ssf, P.natDegree := by
      have h1 := monic_eq_sqfreePartK_mul_sqfullPartK (hM_mon v₀ hv₀).1
      have h2 : (F₁.1 + v₀).natDegree = (sqfreePartK (F₁.1 + v₀)).natDegree + (sqfullPartK (F₁.1 + v₀)).natDegree := by
        conv_lhs => rw [h1]; exact Polynomial.natDegree_mul (sqfreePartK_monic _).ne_zero (sqfullPartK_monic _).ne_zero
      have h3 : (sqfreePartK (F₁.1 + v₀)).natDegree = ∑ P ∈ Ssf, P.natDegree := by
        rw [sqfreePartK_eq_prod_irredSuppK]
        exact Polynomial.natDegree_prod_of_monic Ssf _ (fun _ hP => monic_of_mem_irredSuppK hP)
      rw [(hM_mon v₀ hv₀).2] at h2; omega
    have hsm_le : (∑ P ∈ Ssf.filter (fun P => P.natDegree ≤ j₁), P.natDegree) ≤ D₀ := by
      have hdeg_sm : (j0SmoothSqfK j₁ (F₁.1 + v₀)).natDegree = ∑ P ∈ Ssf.filter (fun P => P.natDegree ≤ j₁), P.natDegree := by
        unfold j0SmoothSqfK
        exact Polynomial.natDegree_prod_of_monic _ _ (fun _ hP => monic_of_mem_irredSuppK (Finset.mem_filter.mp hP).1)
      rw [← hdeg_sm]; exact hsm v₀ hv₀
    have hcov : Ssf ⊆ S₁ ∪ Ssf.filter (fun P => P.natDegree ≤ j₁) := fun P hP => by
      by_cases h1 : P.natDegree ≤ j₁
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hP, h1⟩)
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hP, by omega⟩)
    have hsum_cov : ∑ P ∈ Ssf, P.natDegree ≤ (∑ P ∈ S₁, P.natDegree) +
        (∑ P ∈ Ssf.filter (fun P => P.natDegree ≤ j₁), P.natDegree) := by
      have h1 := Finset.sum_le_sum_of_subset hcov (f := Polynomial.natDegree)
      have h2 := Finset.sum_union_inter (s₁ := S₁) (s₂ := Ssf.filter (fun P => P.natDegree ≤ j₁)) (f := Polynomial.natDegree)
      omega
    have hS1_le : ∑ P ∈ S₁, P.natDegree ≤ ∑ P ∈ S_lp, P.natDegree :=
      Finset.sum_le_sum_of_subset (fun P hP => Finset.mem_biUnion.mpr ⟨v₀, hv₀, hP⟩)
    have := hsqf v₀ hv₀
    have hLh : hstar ≤ L * hstar := Nat.le_mul_of_pos_left hstar hL
    have hLD : D₀ ≤ L * D₀ := Nat.le_mul_of_pos_left D₀ hL
    omega
  obtain ⟨T, hTsub, hTge, hTlt, hT1, hTcase⟩ :=
    exists_three_case_target_K (mBox := m + 1) (K_gap := K_gap) (m := m)
      (by omega) hK1 hS_sum_ge hS_deg_le hS_no_top hS_no_mid
  have hrest_cap : ∀ P ∈ S_lp \ T, P.natDegree + j₁ ≤ m + 1 :=
    rest_cap_of_no_top_K hjK hKm hS_deg_le hS_no_top
  let Ps := (S_lp \ T).toList
  let Bs := greedyBinPackK (m + 1 - j₁) Ps
  let Qstar := ∏ P ∈ T, P
  have hPsmem : ∀ P ∈ Ps, P ∈ S_lp \ T := fun P hP => Finset.mem_toList.mp hP
  have hPs_pr : ∀ P ∈ Ps, Prime P := fun P hP => hS_pr P (Finset.mem_sdiff.mp (hPsmem P hP)).1
  have hPs_mon : ∀ P ∈ Ps, P.Monic := fun P hP => hS_mon P (Finset.mem_sdiff.mp (hPsmem P hP)).1
  have hQmon : Qstar.Monic := Polynomial.monic_prod_of_monic T _ (fun P hP => hS_mon P (hTsub hP))
  have hQdeg : Qstar.natDegree = ∑ P ∈ T, P.natDegree :=
    Polynomial.natDegree_prod_of_monic T _ (fun P hP => hS_mon P (hTsub hP))
  have hQirred : irredSuppK Qstar = T :=
    irredSuppK_prod_monic_primes T (fun P hP => ⟨hS_mon P (hTsub hP), hS_pr P (hTsub hP)⟩)
  let S : UnifStep1OddSplitK h F₁.1 (m + 1) j₁ := {
    R := R, Bs := Bs, Qstar := Qstar,
    hRm := hRmon, hRdeg := by omega,
    hbadR := fun v hv P hP hPb => by
      have hle : P.natDegree ≤ j₁ := by
        by_contra hgt; push Not at hgt
        exact hnobad v hv P (mem_irredSuppK_sqfreePartK.mp hP).1 hgt hPb
      exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _
        (Finset.mem_biUnion.mpr ⟨v, hv, Finset.mem_filter.mpr ⟨hP, hle⟩⟩)) _,
    hsqfR := fun v hv => dvd_mul_of_dvd_left (Finset.dvd_prod_of_mem _ hv) _,
    hBs_mon := greedyBinPackK_monic hPs_mon,
    hBs_pw := greedyBinPackK_pairwise_coprime hPs_mon hPs_pr (Finset.nodup_toList _),
    hBsR := greedyBinPackK_isCoprime_of_all (fun P hP => hcop_PR P (Finset.mem_sdiff.mp (hPsmem P hP)).1),
    hBsQ := greedyBinPackK_isCoprime_of_all (fun P hP => IsCoprime.prod_right (fun Q hQ => by
      have hne : P ≠ Q := fun hEq => (Finset.mem_sdiff.mp (hPsmem P hP)).2 (hEq ▸ hQ)
      exact (hPs_pr P hP).irreducible.coprime_iff_not_dvd.mpr (fun hd =>
        hne (monic_prime_dvd_prime_eq (hPs_mon P hP) (hS_mon Q (hTsub hQ)) (hPs_pr P hP) (hS_pr Q (hTsub hQ)) hd)))),
    hBs_deg := fun B hB => by
      have hle := greedyBinPackK_cap hPs_mon (fun P hP => by have := hrest_cap P (hPsmem P hP); omega) B hB
      omega,
    hQmon := hQmon,
    hQsqf := squarefree_of_monic_prod_primes_K T (fun P hP => hS_mon P (hTsub hP)) (fun P hP => hS_pr P (hTsub hP)),
    hQR := IsCoprime.prod_left (fun P hP => hcop_PR P (hTsub hP)),
    hQdeg_ge := by rw [hQdeg]; exact hTge,
    hQdeg_lt := by rw [hQdeg]; exact hTlt,
    hQdeg1 := by rw [hQdeg]; exact hT1,
    hQ_large := fun P hP => by
      rw [hQirred] at hP; obtain ⟨_, _, hPm⟩ := Finset.mem_biUnion.mp (hTsub hP); exact (Finset.mem_filter.mp hPm).2,
    hB_large := fun B hB P hP => by
      have hPps := greedyBinPackK_irredSuppK_subset hPs_mon hPs_pr B hB P hP
      obtain ⟨_, _, hPm⟩ := Finset.mem_biUnion.mp (Finset.mem_sdiff.mp (hPsmem P hPps)).1
      exact (Finset.mem_filter.mp hPm).2,
    hcover := fun v hv P hP => by
      by_cases h1 : P.natDegree ≤ j₁
      · left; exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _
          (Finset.mem_biUnion.mpr ⟨v, hv, Finset.mem_filter.mpr ⟨hP, h1⟩⟩)) _
      · have hPl : P ∈ S_lp := Finset.mem_biUnion.mpr ⟨v, hv, Finset.mem_filter.mpr ⟨hP, by omega⟩⟩
        by_cases hPT : P ∈ T
        · right; right; exact Finset.dvd_prod_of_mem _ hPT
        · right; left; rw [greedyBinPackK_prod]
          exact List.dvd_prod (Finset.mem_toList.mpr (Finset.mem_sdiff.mpr ⟨hPl, hPT⟩)),
    hsub := fun P hP => by
      have hPpr := prime_of_mem_irredSuppK hP; have hPmon := monic_of_mem_irredSuppK hP
      have hBpm : Bs.prod.Monic := list_prod_monic_30b (greedyBinPackK_monic hPs_mon)
      have hPdvd := ((mem_irredSuppK_iff (hBpm.mul hQmon).ne_zero).mp hP).2.2
      have hPl : P ∈ S_lp := by
        rcases hPpr.dvd_or_dvd hPdvd with hB | hQ
        · rw [greedyBinPackK_prod] at hB
          have aux : ∀ l : List K[X], P ∣ l.prod → ∃ Q ∈ l, P ∣ Q := fun l => by
            induction l with
            | nil => intro hd; exact absurd hd hPpr.not_dvd_one
            | cons Q rest ih =>
              intro hd; rcases hPpr.dvd_or_dvd hd with h1 | h2
              · exact ⟨Q, List.mem_cons_self, h1⟩
              · obtain ⟨W, hW, hPW⟩ := ih h2; exact ⟨W, List.mem_cons_of_mem Q hW, hPW⟩
          obtain ⟨Q, hQps, hPQ⟩ := aux Ps hB
          rw [monic_prime_dvd_prime_eq hPmon (hPs_mon Q hQps) hPpr (hPs_pr Q hQps) hPQ]
          exact (Finset.mem_sdiff.mp (hPsmem Q hQps)).1
        · obtain ⟨Q, hQT, hPQ⟩ := prime_dvd_finset_prod_30b hPpr hQ
          rw [monic_prime_dvd_prime_eq hPmon (hS_mon Q (hTsub hQT)) hPpr (hS_pr Q (hTsub hQT)) hPQ]
          exact hTsub hQT
      obtain ⟨v, hv, hPm⟩ := Finset.mem_biUnion.mp hPl
      exact ⟨v, hv, (Finset.mem_filter.mp hPm).1⟩ }
  have ht_le : S.Bs.length ≤ 2 * L :=
    card_greedyBinPackK_le_two_mul_M hL hTsub (by omega) hS_mon hS_sum_le hTge (by
      have : m - (m + 1) = 0 := by omega
      rw [this, zero_add]; exact hpack_fit)
  have hsumB : (∑ r : Fin S.Bs.length, (irredSuppK (S.Bs[r.1])).card) ≤ L * m :=
    (sum_irredSuppK_greedyBinPackK_le hS_mon).trans hS_sum_le
  have hωm : (irredSuppK S.Qstar).card ≤ L * m := by
    change (irredSuppK Qstar).card ≤ L * m; rw [hQirred]
    calc T.card = ∑ _P ∈ T, 1 := by simp
      _ ≤ ∑ P ∈ T, P.natDegree := Finset.sum_le_sum (fun P hP => Irreducible.natDegree_pos (hS_pr P (hTsub hP)).irreducible)
      _ ≤ ∑ P ∈ S_lp, P.natDegree := Finset.sum_le_sum_of_subset hTsub
      _ ≤ L * m := hS_sum_le
  have hRterm : (qK K : ℝ) ^ (-(((m + 1) - 2 * S.R.natDegree : ℕ) : ℤ)) ≤ (m : ℝ) ^ (-(E_A : ℤ)) := by
    refine le_trans ?_ hqmb16
    rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
    exact inv_anti₀ (by positivity) (pow_le_pow_right₀ hqge1 (by change (m + 1) / 16 ≤ m + 1 - 2 * R.natDegree; omega))
  have hbr :
      ((irredSuppK S.Qstar).card ≤ 2 ∧ K_gap ≤ (m + 1) - S.Qstar.natDegree ∧
        (qK K : ℝ) ^ (-(K_gap : ℤ)) ≤ (m : ℝ) ^ (-(E_A : ℤ))) ∨
      (48 ≤ m + 1 ∧ (m + 1) / 6 - 1 ≤ (m + 1) - S.Qstar.natDegree ∧
        ((2 : ℝ) ^ (3 * (2 * L) + 2) * (L : ℝ)) ^ 16 ≤ (qK K : ℝ) ^ j₁ ∧
        (qK K : ℝ) ^ (-(((m + 1) / 16 : ℕ) : ℤ)) ≤ (m : ℝ) ^ (-(E_A : ℤ))) := by
    rcases hTcase with ⟨hTc, hTgap⟩ | hT56
    · exact Or.inl ⟨by change (irredSuppK Qstar).card ≤ 2; rw [hQirred]; exact hTc,
        by change K_gap ≤ (m + 1) - Qstar.natDegree; rw [hQdeg]; omega, hqK⟩
    · exact Or.inr ⟨by omega, by change (m + 1) / 6 - 1 ≤ (m + 1) - Qstar.natDegree; rw [hQdeg]; omega,
        by simpa [show 3 * (2 * L) + 2 = 6 * L + 2 by ring] using hW16, hqmb16⟩
  exact (odd_unif_twisted_avg_le_vdc hinj (by omega) hdeg S hΦ).trans
    (unifStep1OddVdCRhsK_le_of_params_pow (t_max := 2 * L) (M_cnt := L) (A := A) (E_A := E_A)
      (m := m) (K_gap := K_gap) hL hL (by omega) S ht_le
      (by simpa [show 3 * (2 * L) + 1 = 6 * L + 1 by ring] using hE)
      hsumB hωm hqj1 hRterm hbr)


end GeneralChar2Field

end GoldbachF2tExp2BdhAux.Part30b
