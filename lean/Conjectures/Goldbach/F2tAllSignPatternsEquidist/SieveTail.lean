import Mathlib

namespace GoldbachF2SignSieve

open Finset Polynomial
open scoped Classical

abbrev A := (ZMod 2)[X]
abbrev MonicDeg (d : ℕ) := {F : A // F.Monic ∧ F.natDegree = d}

/-- All irreducibles of degrees one through the cutoff. -/
noncomputable def smallPrimes (primes : ℕ → Finset A) (R : ℕ) : Finset A :=
  (Icc 1 R).biUnion primes

theorem smallPrimes_degree_sum
    (primes : ℕ → Finset A) (hdeg : ∀ j, ∀ P ∈ primes j, P.natDegree = j)
    (hcount : ∀ j, 1 ≤ j → j * (primes j).card ≤ 2 ^ j) (R : ℕ) :
    ∑ P ∈ smallPrimes primes R, P.natDegree ≤ 2 ^ (R + 1) := by
  classical
  have hdj : Set.PairwiseDisjoint (↑(Finset.Icc 1 R)) primes := by
    intro i hi j hj hne
    refine Finset.disjoint_left.mpr (fun P hPi hPj => ?_)
    exact hne ((hdeg i P hPi).symm.trans (hdeg j P hPj))
  rw [smallPrimes, Finset.sum_biUnion hdj]
  calc
    ∑ j ∈ Icc 1 R, ∑ P ∈ primes j, P.natDegree
      = ∑ j ∈ Icc 1 R, j * (primes j).card := Finset.sum_congr rfl (fun j _ => by
        rw [Finset.sum_congr rfl (fun P hP => hdeg j P hP), Finset.sum_const, smul_eq_mul, mul_comm])
    _ ≤ ∑ j ∈ Icc 1 R, 2 ^ j := Finset.sum_le_sum (fun j hj => hcount j (Finset.mem_Icc.mp hj).1)
    _ ≤ ∑ j ∈ range (R + 1), 2 ^ j := Finset.sum_le_sum_of_subset (fun j hj =>
      Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp hj).2))
    _ ≤ 2 ^ (R + 1) := by
      have hgeom (t : ℕ) : (∑ j ∈ range t, 2 ^ j) + 1 = 2 ^ t := by
        induction t with
        | zero => simp
        | succ t ih => rw [Finset.sum_range_succ, pow_succ]; omega
      have := hgeom (R + 1)
      omega

/-- Every subproduct of small prime squares fits the progression theorem. -/
theorem small_modulus_degree
    (primes : ℕ → Finset A) (hdeg : ∀ j, ∀ P ∈ primes j, P.natDegree = j)
    (hcount : ∀ j, 1 ≤ j → j * (primes j).card ≤ 2 ^ j)
    {d R : ℕ} (hcut : 32 * 2 ^ R ≤ d) {s : Finset A} (hs : s ⊆ smallPrimes primes R) :
    6 * (∏ P ∈ s, P ^ 2).natDegree ≤ d := by
  have h := (Finset.sum_le_sum_of_subset (f := Polynomial.natDegree) hs).trans
    (smallPrimes_degree_sum primes hdeg hcount R)
  have hprod := Polynomial.natDegree_prod_le s (fun P : A => P ^ 2)
  simp only [Polynomial.natDegree_pow, ← Finset.mul_sum] at hprod
  rw [pow_succ] at h
  have hcombined := hprod.trans (Nat.mul_le_mul_left 2 h)
  omega

/-- A dyadic cutoff with a linear-size sieve modulus and a reciprocal-degree tail. -/
theorem cutoff_exists {d : ℕ} (hd : 32 ≤ d) :
    ∃ R : ℕ, 32 * 2 ^ R ≤ d ∧ (1 / 2 : ℝ) ^ R ≤ 64 / (d : ℝ) := by
  let R := Nat.log 2 (d / 32)
  have hpos : d / 32 ≠ 0 := by omega
  have hlo : 2 ^ R ≤ d / 32 := Nat.pow_log_le_self 2 hpos
  have hhi : d / 32 < 2 ^ (R + 1) := Nat.lt_pow_succ_log_self (by decide) (d / 32)
  rw [pow_succ] at hhi
  have hresult : d ≤ 64 * 2 ^ R := by omega
  refine ⟨R, by omega, ?_⟩
  rw [one_div_pow, div_le_div_iff₀ (by positivity) (by exact_mod_cast (by omega : 0 < d)), one_mul]
  exact_mod_cast hresult

/-- Monic inputs on which one of the shifts has a square divisor of degree above the cutoff. -/
noncomputable def largeSquareBad {k d : ℕ} [Fintype (MonicDeg d)]
    (h : Fin k → A) (R : ℕ) : Finset (MonicDeg d) :=
  Finset.univ.filter (fun F => ∃ (i : Fin k) (P : A),
    P.Monic ∧ R < P.natDegree ∧ P ^ 2 ∣ F.1 + h i)

theorem largeSquareBad_density {k d : ℕ} [∀ j : ℕ, Fintype (MonicDeg j)]
    (h : Fin k → A) (hdeg : ∀ i, (h i).natDegree < d)
    (hcard : ∀ j, Fintype.card (MonicDeg j) = 2 ^ j)
    (hdiv : ∀ i j, 2 * j ≤ d → ∀ p : MonicDeg j,
      ((Finset.univ : Finset (MonicDeg d)).filter (fun F => p.1 ^ 2 ∣ F.1 + h i)).card =
        2 ^ (d - 2 * j)) (R : ℕ) :
    ((largeSquareBad h R (d := d)).card : ℝ) / 2 ^ d ≤ (k : ℝ) * (1 / 2 : ℝ) ^ R := by
  classical
  let js := Finset.Ico (R + 1) (d / 2 + 1)
  let hit := fun (i : Fin k) (j : ℕ) (p : MonicDeg j) =>
    (Finset.univ : Finset (MonicDeg d)).filter (fun F => p.1 ^ 2 ∣ F.1 + h i)
  have hcov : largeSquareBad h R (d := d) ⊆
      (Finset.univ : Finset (Fin k)).biUnion (fun i => js.biUnion (fun j =>
        (Finset.univ : Finset (MonicDeg j)).biUnion (hit i j))) := by
    intro F hF
    obtain ⟨i, P, hPm, hPR, hdvd⟩ := (Finset.mem_filter.mp hF).2
    have hFd : (F.1 + h i).natDegree = d := by
      rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (by simpa [F.2.2] using hdeg i), F.2.2]
    have hF0 : F.1 + h i ≠ 0 := by
      intro heq
      rw [heq, Polynomial.natDegree_zero] at hFd
      have := hdeg i
      omega
    have hp_le := Polynomial.natDegree_le_of_dvd hdvd hF0
    rw [Polynomial.natDegree_pow, hFd] at hp_le
    refine Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_biUnion.mpr
      ⟨P.natDegree, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, Finset.mem_biUnion.mpr
        ⟨⟨P, hPm, rfl⟩, Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdvd⟩⟩⟩⟩
  have htotal : (largeSquareBad h R (d := d)).card ≤
      ∑ i : Fin k, ∑ j ∈ js, ∑ p : MonicDeg j, (hit i j p).card := by
    refine ((Finset.card_le_card hcov).trans Finset.card_biUnion_le).trans
      (Finset.sum_le_sum (fun i _ => ?_))
    exact Finset.card_biUnion_le.trans (Finset.sum_le_sum (fun j _ => Finset.card_biUnion_le))
  have hnat : (largeSquareBad h R (d := d)).card ≤ k * ∑ j ∈ js, 2 ^ j * 2 ^ (d - 2 * j) := by
    refine htotal.trans_eq ?_
    calc
      ∑ i : Fin k, ∑ j ∈ js, ∑ p : MonicDeg j, (hit i j p).card
        = ∑ _i : Fin k, ∑ j ∈ js, 2 ^ j * 2 ^ (d - 2 * j) := Finset.sum_congr rfl (fun i _ =>
          Finset.sum_congr rfl (fun j hj => by
            have hjd := (Finset.mem_Ico.mp hj).2
            rw [Finset.sum_congr rfl (fun p _ => hdiv i j (by omega) p),
              Finset.sum_const, Finset.card_univ, hcard, smul_eq_mul]))
      _ = _ := by simp
  have hreal : ((largeSquareBad h R (d := d)).card : ℝ) ≤
      (k : ℝ) * ∑ j ∈ js, (2 : ℝ) ^ j * 2 ^ (d - 2 * j) := by exact_mod_cast hnat
  have hscale : (∑ j ∈ js, (2 : ℝ) ^ j * 2 ^ (d - 2 * j)) / (2 : ℝ) ^ d =
      ∑ j ∈ js, (1 / 2 : ℝ) ^ j := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl (fun j hj => ?_)
    have hjd := (Finset.mem_Ico.mp hj).2
    have hpow : (2 : ℝ) ^ d = (2 : ℝ) ^ j * ((2 : ℝ) ^ j * (2 : ℝ) ^ (d - 2 * j)) := by
      rw [← pow_add, ← pow_add]
      congr 1
      omega
    rw [one_div_pow, hpow]
    field_simp
  have hsum := geom_sum_Ico_le_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) < 1) (m := R + 1) (n := d / 2 + 1)
  have hgeom : ∑ j ∈ js, (1 / 2 : ℝ) ^ j ≤ (1 / 2 : ℝ) ^ R := by
    refine hsum.trans_eq ?_
    rw [pow_succ]
    ring
  calc
    _ ≤ ((k : ℝ) * ∑ j ∈ js, (2 : ℝ) ^ j * 2 ^ (d - 2 * j)) / 2 ^ d :=
      div_le_div_of_nonneg_right hreal (by positivity)
    _ = (k : ℝ) * ∑ j ∈ js, (1 / 2 : ℝ) ^ j := by rw [mul_div_assoc, hscale]
    _ ≤ _ := mul_le_mul_of_nonneg_left hgeom (by positivity)


/-- Removing prime squares only up to the cutoff changes any bounded weighted sum by
at most the number of inputs having a large square divisor. -/
theorem abs_sift_sub_squarefree_le {k d R : ℕ} [Fintype (MonicDeg d)]
    (h : Fin k → A) (I : Finset (Fin k)) (s : Finset A)
    (hs : ∀ p, p ∈ s ↔ Irreducible p ∧ p.natDegree ≤ R)
    (hm : ∀ p : A, Irreducible p → p.Monic)
    (w : MonicDeg d → ℝ) (hw : ∀ F, |w F| ≤ 1) :
    |(∑ F : MonicDeg d, if ∀ i ∈ I, ∀ p ∈ s, ¬p ^ 2 ∣ F.1 + h i then w F else 0) -
      (∑ F : MonicDeg d, if ∀ i ∈ I, Squarefree (F.1 + h i) then w F else 0)| ≤
      ((largeSquareBad h R (d := d)).card : ℝ) := by
  classical
  have hiff (f : A) : Squarefree f ↔ ∀ p : A, Irreducible p → ¬p ^ 2 ∣ f := by
    simpa [pow_two] using (squarefree_iff_irreducible_sq_not_dvd_of_exists_irreducible
      (r := f) ⟨X, Polynomial.irreducible_X⟩)
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ F : MonicDeg d, if F ∈ largeSquareBad h R then (1 : ℝ) else 0 := by
      refine Finset.sum_le_sum (fun F _ => ?_)
      have hsmall : (∀ i ∈ I, Squarefree (F.1 + h i)) →
          ∀ i ∈ I, ∀ p ∈ s, ¬p ^ 2 ∣ F.1 + h i :=
        fun hh i hi p hp => (hiff _).mp (hh i hi) p ((hs p).mp hp).1
      by_cases hsf : ∀ i ∈ I, Squarefree (F.1 + h i)
      · simp only [ite_eq_left hsf, ite_eq_left (hsmall hsf), sub_self, abs_zero]
        split_ifs <;> norm_num
      · by_cases hsm : ∀ i ∈ I, ∀ p ∈ s, ¬p ^ 2 ∣ F.1 + h i
        · have hbad : F ∈ largeSquareBad h R := by
            obtain ⟨i, hi⟩ := Classical.not_forall.mp hsf
            push Not at hi
            obtain ⟨hiI, hi⟩ := hi
            rw [hiff] at hi
            push Not at hi
            obtain ⟨p, hpirr, hdvd⟩ := hi
            have hbig : R < p.natDegree := by
              by_contra! hle
              exact hsm i hiI p ((hs p).mpr ⟨hpirr, hle⟩) hdvd
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, i, p, hm p hpirr, hbig, hdvd⟩
          rw [ite_eq_left hsm, ite_eq_right hsf, ite_eq_left hbad, sub_zero]
          exact hw F
        · simp only [ite_eq_right hsf, ite_eq_right hsm, sub_self, abs_zero]
          split_ifs <;> norm_num
    _ = _ := by
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const]
      simp


private noncomputable def translateMonic {d : ℕ} (a : A) (ha : a.natDegree < d) (F : MonicDeg d) :
    MonicDeg d := by
  have hlt : a.degree < F.1.degree := by
    rw [Polynomial.degree_eq_natDegree F.2.1.ne_zero, F.2.2]
    exact lt_of_le_of_lt Polynomial.degree_le_natDegree (by exact_mod_cast ha)
  exact ⟨F.1 + a, F.2.1.add_of_left hlt, by
    rw [Polynomial.natDegree_add_eq_left_of_degree_lt hlt, F.2.2]⟩

private noncomputable def translateEquiv {d : ℕ} (a : A) (ha : a.natDegree < d) :
    MonicDeg d ≃ MonicDeg d where
  toFun := translateMonic a ha
  invFun := translateMonic (-a) (by simpa using ha)
  left_inv F := Subtype.ext (by change F.1 + a + -a = F.1; simp)
  right_inv F := Subtype.ext (by change F.1 + -a + a = F.1; simp)

theorem card_shift_dvd {d : ℕ} [Fintype (MonicDeg d)] (a : A) (ha : a.natDegree < d) (D : A) :
    ((Finset.univ : Finset (MonicDeg d)).filter (fun F => D ∣ F.1 + a)).card =
    ((Finset.univ : Finset (MonicDeg d)).filter (fun F => D ∣ F.1)).card := by
  classical
  exact Finset.card_equiv (translateEquiv a ha) (fun F => by simp [translateEquiv, translateMonic])

end GoldbachF2SignSieve
