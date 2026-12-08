import Conjectures.Goldbach.BenderTwoIrreducibles.Core
import Conjectures.Goldbach.BenderTwoIrreducibles.Track2A

open scoped BigOperators

namespace BenderTrack2

open BenderCore Polynomial

private noncomputable def p2_geomSum {R : Type*} [CommRing R] : ℕ → Polynomial (Polynomial R)
  | 0 => 0
  | k + 1 => X ^ k + C (X : Polynomial R) * p2_geomSum k

private lemma p2_mul_geomSum {R : Type*} [CommRing R] (k : ℕ) :
    (X - C (X : Polynomial R)) * p2_geomSum k = X ^ k - C ((X : Polynomial R) ^ k) := by
  induction k with
  | zero => simp [p2_geomSum]
  | succ k ih =>
    rw [p2_geomSum]
    calc
      (X - C (X : Polynomial R)) * (X ^ k + C (X : Polynomial R) * p2_geomSum k)
          = (X - C (X : Polynomial R)) * X ^ k +
              C (X : Polynomial R) * ((X - C (X : Polynomial R)) * p2_geomSum k) := by ring
      _ = (X - C (X : Polynomial R)) * X ^ k +
              C (X : Polynomial R) * (X ^ k - C ((X : Polynomial R) ^ k)) := by rw [ih]
      _ = X ^ (k + 1) - C ((X : Polynomial R) * (X : Polynomial R) ^ k) := by
            rw [pow_succ', C_mul]; ring
      _ = X ^ (k + 1) - C ((X : Polynomial R) ^ (k + 1)) := by
            congr 2; exact (pow_succ' (X : Polynomial R) k).symm

private lemma p2_geomSum_monic_deg {K : Type*} [Field K] (k : ℕ) :
    (p2_geomSum (k + 1) : Polynomial (Polynomial K)).Monic ∧
    (p2_geomSum (k + 1) : Polynomial (Polynomial K)).natDegree = k := by
  induction k with
  | zero =>
    simp [p2_geomSum, monic_one]
  | succ k ih =>
    rw [p2_geomSum]
    have hlt : (C (X : Polynomial K) * p2_geomSum (k + 1)).natDegree <
        ((X : Polynomial (Polynomial K)) ^ (k + 1)).natDegree := by
      rw [natDegree_X_pow]
      exact natDegree_mul_le.trans_lt (by rw [natDegree_C, zero_add, ih.2]; omega)
    exact ⟨(monic_X_pow (k + 1)).add_of_left (degree_lt_degree hlt),
           by rw [natDegree_add_eq_left_of_natDegree_lt hlt, natDegree_X_pow]⟩

/-- Total-degree upper bound predicate on `R[Y][X]`: every nonzero `X^j` coefficient has
`j + deg_Y ≤ m`. -/
private def p2_totDegLe {R : Type*} [CommRing R] (m : ℕ)
    (F : Polynomial (Polynomial R)) : Prop :=
  ∀ j : ℕ, F.coeff j = 0 ∨ j + (F.coeff j).natDegree ≤ m

private lemma p2_totDegLe_zero {R : Type*} [CommRing R] (m : ℕ) :
    p2_totDegLe m (0 : Polynomial (Polynomial R)) :=
  fun _ => Or.inl (coeff_zero _)

private lemma p2_totDegLe_mono {R : Type*} [CommRing R] {m₁ m₂ : ℕ} (h : m₁ ≤ m₂)
    {F : Polynomial (Polynomial R)} (hF : p2_totDegLe m₁ F) :
    p2_totDegLe m₂ F :=
  fun j => (hF j).imp_right fun hj => hj.trans h

private lemma p2_totDegLe_add {R : Type*} [CommRing R] {m : ℕ}
    {F G : Polynomial (Polynomial R)} (hF : p2_totDegLe m F) (hG : p2_totDegLe m G) :
    p2_totDegLe m (F + G) := by
  intro j
  rw [coeff_add]
  by_cases h0 : F.coeff j + G.coeff j = 0
  · exact Or.inl h0
  · right
    rcases hF j with hFj | hFj
    · rw [hFj, zero_add] at h0 ⊢
      exact (hG j).resolve_left h0
    · rcases hG j with hGj | hGj
      · rw [hGj, add_zero]
        exact hFj
      · exact (Nat.add_le_add_left (natDegree_add_le _ _) j).trans (by omega)

private lemma p2_totDegLe_sum {R : Type*} [CommRing R] {ι : Type*}
    (s : Finset ι) (f : ι → Polynomial (Polynomial R)) (m : ℕ)
    (hf : ∀ i ∈ s, p2_totDegLe m (f i)) :
    p2_totDegLe m (Finset.sum s f) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using p2_totDegLe_zero m
  | insert a s has ih =>
    rw [Finset.sum_insert has]
    exact p2_totDegLe_add (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma p2_totDegLe_C_C_mul {R : Type*} [CommRing R] {m : ℕ} (c : R)
    {F : Polynomial (Polynomial R)} (hF : p2_totDegLe m F) :
    p2_totDegLe m (C (C c) * F) := by
  intro j
  rw [coeff_C_mul]
  rcases hF j with hFj | hFj
  · rw [hFj, mul_zero]; exact Or.inl rfl
  · by_cases h0 : C c * F.coeff j = 0
    · exact Or.inl h0
    · right
      have hle : (C c * F.coeff j).natDegree ≤ (F.coeff j).natDegree :=
        natDegree_mul_le.trans (by simp)
      omega

private lemma p2_totDegLe_geomSum {R : Type*} [CommRing R] (k : ℕ) :
    p2_totDegLe k (p2_geomSum (k + 1) : Polynomial (Polynomial R)) := by
  induction k with
  | zero =>
    intro j
    rw [p2_geomSum, pow_zero, p2_geomSum, mul_zero, add_zero, coeff_one]
    split_ifs with hj
    · subst hj; exact Or.inr (by simp)
    · exact Or.inl rfl
  | succ k ih =>
    rw [p2_geomSum]
    refine p2_totDegLe_add ?_ ?_
    · intro j
      rw [coeff_X_pow]
      split_ifs with hj
      · subst hj; exact Or.inr (by simp)
      · exact Or.inl rfl
    · intro j
      rw [coeff_C_mul]
      rcases ih j with h0 | hle
      · rw [h0, mul_zero]; exact Or.inl rfl
      · right
        have hdeg : ((X : Polynomial R) * (p2_geomSum (k + 1)).coeff j).natDegree ≤
            1 + ((p2_geomSum (k + 1)).coeff j).natDegree :=
          natDegree_mul_le.trans (Nat.add_le_add_right natDegree_X_le _)
        omega

private lemma p2_totDegLe_totalDeg {R : Type*} [CommRing R] (F : Polynomial (Polynomial R)) :
    p2_totDegLe (totalDeg F) F := by
  intro j
  by_cases hj : F.coeff j = 0
  · exact Or.inl hj
  · right
    exact Finset.le_sup (f := fun i => i + (F.coeff i).natDegree) (mem_support_iff.mpr hj)

private lemma p2_coeff_eq_zero_of_totDegLe {R : Type*} [CommRing R] {m : ℕ}
    {F : Polynomial (Polynomial R)} (hF : p2_totDegLe m F) {j k : ℕ} (hgt : m < j + k) :
    (F.coeff j).coeff k = 0 := by
  rcases hF j with h0 | hle
  · rw [h0, coeff_zero]
  · exact coeff_eq_zero_of_natDegree_lt (by omega)

/-- Homogeneous degree-`m` specialization at `Y = 1`: `∑_{j=0}^m (coeff_Y^{m-j} (coeff_X^j F)) X^j`. -/
private noncomputable def p2_topAtOne {R : Type*} [CommRing R] (m : ℕ)
    (F : Polynomial (Polynomial R)) : Polynomial R :=
  Finset.sum (Finset.range (m + 1)) (fun j => C ((F.coeff j).coeff (m - j)) * X ^ j)

private lemma p2_topAtOne_coeff {R : Type*} [CommRing R] (m : ℕ)
    (F : Polynomial (Polynomial R)) (j : ℕ) :
    (p2_topAtOne m F).coeff j = if j ≤ m then (F.coeff j).coeff (m - j) else 0 := by
  dsimp only [p2_topAtOne]
  rw [p2_finset_sum_coeff]
  simp only [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
  by_cases hj : j ≤ m
  · rw [if_pos hj, Finset.sum_eq_single j]
    · simp
    · intro b _ hbj; exact if_neg hbj.symm
    · intro hnot; exact False.elim (hnot (Finset.mem_range.mpr (by omega)))
  · rw [if_neg hj]
    refine Finset.sum_eq_zero fun b hb => ?_
    rw [Finset.mem_range] at hb
    exact if_neg (by omega)

private lemma p2_topAtOne_mul {R : Type*} [CommRing R] {m₁ m₂ : ℕ}
    {A B : Polynomial (Polynomial R)} (hA : p2_totDegLe m₁ A) (hB : p2_totDegLe m₂ B) :
    p2_topAtOne (m₁ + m₂) (A * B) = p2_topAtOne m₁ A * p2_topAtOne m₂ B := by
  ext j
  rw [p2_topAtOne_coeff]
  by_cases hj : j ≤ m₁ + m₂
  · rw [if_pos hj, coeff_mul, coeff_mul, p2_finset_sum_coeff]
    refine Finset.sum_congr rfl fun jj hjj => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hjj
    rw [p2_topAtOne_coeff, p2_topAtOne_coeff]
    by_cases h12 : jj.1 ≤ m₁ ∧ jj.2 ≤ m₂
    · rw [if_pos h12.1, if_pos h12.2, coeff_mul]
      have hsub : m₁ + m₂ - j = (m₁ - jj.1) + (m₂ - jj.2) := by omega
      rw [hsub]
      refine Finset.sum_eq_single (m₁ - jj.1, m₂ - jj.2) ?_ ?_
      · intro kk hkk hne
        rw [Finset.HasAntidiagonal.mem_antidiagonal] at hkk
        by_cases hk1 : m₁ - jj.1 < kk.1
        · rw [p2_coeff_eq_zero_of_totDegLe hA (by omega), zero_mul]
        · have hk2 : m₂ - jj.2 < kk.2 := by
            by_contra hle2
            apply hne
            ext <;> omega
          rw [p2_coeff_eq_zero_of_totDegLe hB (by omega), mul_zero]
      · intro hnot
        exact False.elim (hnot (Finset.HasAntidiagonal.mem_antidiagonal.mpr rfl))
    · rw [not_and_or] at h12
      rcases h12 with h1 | h2
      · rw [if_neg h1, zero_mul, coeff_mul]
        refine Finset.sum_eq_zero fun kk _ => ?_
        rw [p2_coeff_eq_zero_of_totDegLe hA (by omega), zero_mul]
      · rw [if_neg h2, mul_zero, coeff_mul]
        refine Finset.sum_eq_zero fun kk _ => ?_
        rw [p2_coeff_eq_zero_of_totDegLe hB (by omega), mul_zero]
  · rw [if_neg hj, coeff_mul]
    symm
    refine Finset.sum_eq_zero fun jj hjj => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hjj
    rw [p2_topAtOne_coeff, p2_topAtOne_coeff]
    by_cases h1 : jj.1 ≤ m₁
    · rw [if_neg (show ¬ jj.2 ≤ m₂ by omega), mul_zero]
    · rw [if_neg h1, zero_mul]

private lemma p2_topAtOne_ne_zero_of_ne_zero {R : Type*} [CommRing R]
    {A : Polynomial (Polynomial R)} (hA : A ≠ 0) :
    p2_topAtOne (totalDeg A) A ≠ 0 := by
  have hne : A.support.Nonempty := support_nonempty.mpr hA
  obtain ⟨j, hj_mem, hj_sup⟩ := Finset.exists_mem_eq_sup A.support hne
    (fun i => i + (A.coeff i).natDegree)
  change totalDeg A = j + (A.coeff j).natDegree at hj_sup
  intro h0
  have hc := congr_arg (fun Q => Q.coeff j) h0
  rw [coeff_zero, p2_topAtOne_coeff, if_pos (by omega)] at hc
  have hsub : totalDeg A - j = (A.coeff j).natDegree := by omega
  rw [hsub, ← leadingCoeff] at hc
  exact (mem_support_iff.mp hj_mem) (leadingCoeff_eq_zero.mp hc)

private lemma p2_topAtOne_monic_deg {K : Type*} [Field K] {a : ℕ}
    {A : Polynomial (Polynomial K)} (hAm : A.Monic) (hAd : A.natDegree = a)
    (_hAtot : p2_totDegLe a A) :
    (p2_topAtOne a A).Monic ∧ (p2_topAtOne a A).natDegree = a := by
  have hgt : ∀ j : ℕ, a < j → (p2_topAtOne a A).coeff j = 0 := by
    intro j hj
    rw [p2_topAtOne_coeff, if_neg (by omega)]
  have htop : (p2_topAtOne a A).coeff a = 1 := by
    rw [p2_topAtOne_coeff, if_pos le_rfl, Nat.sub_self, ← hAd, ← leadingCoeff,
        hAm.leadingCoeff, coeff_one, if_pos rfl]
  have hle : (p2_topAtOne a A).natDegree ≤ a := natDegree_le_iff_coeff_eq_zero.mpr hgt
  have hdeg : (p2_topAtOne a A).natDegree = a :=
    le_antisymm hle (le_natDegree_of_ne_zero (htop ▸ one_ne_zero))
  exact ⟨by rw [Monic, leadingCoeff, hdeg, htop], hdeg⟩

/-- Weighted degree / top-coefficient lemma for a product indexed by `Fin m`. -/
private lemma p2_prod_weighted_top {R : Type*} [CommRing R] {ι : Type*}
    (s : Finset ι) (f : ι → Polynomial R) (w : ι → ℕ)
    (hf : ∀ i ∈ s, (f i).natDegree ≤ w i) :
    (Finset.prod s f).natDegree ≤ Finset.sum s w ∧
    (Finset.prod s f).coeff (Finset.sum s w) = Finset.prod s (fun i => (f i).coeff (w i)) := by
  classical
  induction s using Finset.induction with
  | empty =>
    simp
  | insert a s has ih =>
    obtain ⟨ih_deg, ih_top⟩ := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    have ha_deg : (f a).natDegree ≤ w a := hf a (Finset.mem_insert_self a s)
    rw [Finset.prod_insert has, Finset.sum_insert has, Finset.prod_insert has]
    refine ⟨natDegree_mul_le.trans (Nat.add_le_add ha_deg ih_deg), ?_⟩
    rw [coeff_mul_add_eq_of_natDegree_le ha_deg ih_deg, ih_top]

/-- Blueprint 1b: When `p2_totDegLe a A` and `p2_totDegLe b B`, the `Y^{a*b}` coefficient of
`resultant_X(A, B)` is `resultant_X(p2_topAtOne a A, p2_topAtOne b B)`. -/
private lemma p2_resultant_coeff_mul {K : Type*} [Field K] {a b : ℕ}
    {A B : Polynomial (Polynomial K)} (hA : p2_totDegLe a A) (hB : p2_totDegLe b B) :
    (Polynomial.resultant A B a b).coeff (a * b) =
      Polynomial.resultant (p2_topAtOne a A) (p2_topAtOne b B) a b := by
  classical
  let M := Polynomial.sylvester A B a b
  let M₀ := Polynomial.sylvester (p2_topAtOne a A) (p2_topAtOne b B) a b
  let wCol : Fin (a + b) → ℕ := fun j =>
    j.addCases (fun j₁ => b + j₁.1) (fun j₂ => a + j₂.1)
  have hEntry : ∀ (i j : Fin (a + b)),
      (M i j = 0 ∨ i.1 + (M i j).natDegree ≤ wCol j) ∧
      (if i.1 ≤ wCol j then (M i j).coeff (wCol j - i.1) else 0) = M₀ i j := by
    intro i j
    dsimp only [M, M₀, sylvester, wCol]
    rw [Matrix.of_apply, Matrix.of_apply]
    induction j using Fin.addCases with
    | left j₁ =>
      simp only [Fin.addCases_left, Set.mem_Icc]
      by_cases hmem : (j₁ : ℕ) ≤ (i : ℕ) ∧ (i : ℕ) ≤ (j₁ : ℕ) + b
      · rw [if_pos hmem, if_pos hmem, if_pos (by omega), p2_topAtOne_coeff, if_pos (by omega)]
        refine ⟨?_, ?_⟩
        · rcases hB ((i : ℕ) - (j₁ : ℕ)) with h0 | hle
          · exact Or.inl h0
          · exact Or.inr (by omega)
        · congr 1; omega
      · rw [if_neg hmem, if_neg hmem]
        exact ⟨Or.inl rfl, by split_ifs <;> simp⟩
    | right j₂ =>
      simp only [Fin.addCases_right, Set.mem_Icc]
      by_cases hmem : (j₂ : ℕ) ≤ (i : ℕ) ∧ (i : ℕ) ≤ (j₂ : ℕ) + a
      · rw [if_pos hmem, if_pos hmem, if_pos (by omega), p2_topAtOne_coeff, if_pos (by omega)]
        refine ⟨?_, ?_⟩
        · rcases hA ((i : ℕ) - (j₂ : ℕ)) with h0 | hle
          · exact Or.inl h0
          · exact Or.inr (by omega)
        · congr 1; omega
      · rw [if_neg hmem, if_neg hmem]
        exact ⟨Or.inl rfl, by split_ifs <;> simp⟩
  have hSumDiff : ∀ σ : Equiv.Perm (Fin (a + b)),
      (∀ j : Fin (a + b), (σ j).1 ≤ wCol j) →
      Finset.sum Finset.univ (fun j : Fin (a + b) => wCol j - (σ j).1) = a * b := by
    intro σ hle
    have hadd : Finset.sum Finset.univ (fun j : Fin (a + b) => (wCol j - (σ j).1) + (σ j).1) =
        Finset.sum Finset.univ wCol := by
      refine Finset.sum_congr rfl fun j _ => Nat.sub_add_cancel (hle j)
    rw [Finset.sum_add_distrib, Equiv.sum_comp σ (fun i : Fin (a + b) => i.1)] at hadd
    have hw : Finset.sum Finset.univ wCol =
        a * b + Finset.sum Finset.univ (fun i : Fin a => i.1) +
        (a * b + Finset.sum Finset.univ (fun i : Fin b => i.1)) := by
      rw [Fin.sum_univ_add]
      congr 1
      · simp [Finset.sum_add_distrib]
      · simp [Finset.sum_add_distrib, mul_comm b a]
    have hi : Finset.sum Finset.univ (fun i : Fin (a + b) => i.1) =
        Finset.sum Finset.univ (fun i : Fin a => i.1) +
        (a * b + Finset.sum Finset.univ (fun i : Fin b => i.1)) := by
      rw [Fin.sum_univ_add]
      simp [Finset.sum_add_distrib, mul_comm b a]
    omega
  change M.det.coeff (a * b) = M₀.det
  rw [Matrix.det_apply, Matrix.det_apply, p2_finset_sum_coeff]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [p2_units_zsmul_coeff]
  congr 1
  by_cases hle : ∀ j : Fin (a + b), (σ j).1 ≤ wCol j
  · have hdeg : ∀ j ∈ (Finset.univ : Finset (Fin (a + b))),
        (M (σ j) j).natDegree ≤ wCol j - (σ j).1 := by
      intro j _
      rcases (hEntry (σ j) j).1 with h0 | h1
      · rw [h0]; simp
      · omega
    obtain ⟨_, htop⟩ := p2_prod_weighted_top Finset.univ (fun j => M (σ j) j)
      (fun j => wCol j - (σ j).1) hdeg
    rw [← hSumDiff σ hle, htop]
    refine Finset.prod_congr rfl fun j _ => ?_
    have h2 := (hEntry (σ j) j).2
    rwa [if_pos (hle j)] at h2
  · rw [not_forall] at hle
    rcases hle with ⟨j₀, hj₀⟩
    rw [not_le] at hj₀
    have hMj0 : M (σ j₀) j₀ = 0 := by
      rcases (hEntry (σ j₀) j₀).1 with h0 | h1
      · exact h0
      · omega
    have hM0j0 : M₀ (σ j₀) j₀ = 0 := by
      have h2 := (hEntry (σ j₀) j₀).2
      rw [if_neg (by omega)] at h2
      exact h2.symm
    rw [Finset.prod_eq_zero (f := fun i => M (σ i) i) (Finset.mem_univ j₀) hMj0, coeff_zero,
        Finset.prod_eq_zero (f := fun i => M₀ (σ i) i) (Finset.mem_univ j₀) hM0j0]

/-- Difference quotient `V(Y, X) = (P(X) - P(Y)) / (X - Y)` in `K[Y][X]`. -/
private noncomputable def p2_diffQuot {K : Type*} [Field K]
    (P : Polynomial K) : Polynomial (Polynomial K) :=
  Finset.sum (Finset.Icc 1 P.natDegree) (fun k => C (C (P.coeff k)) * p2_geomSum k)

private lemma p2_mul_diffQuot {K : Type*} [Field K] (P : Polynomial K) :
    (X - C (X : Polynomial K)) * p2_diffQuot P =
      P.map (Polynomial.C : K →+* Polynomial K) - C P := by
  dsimp only [p2_diffQuot]
  rw [Finset.mul_sum]
  trans Finset.sum (Finset.Icc 1 P.natDegree)
      (fun k => C (C (P.coeff k)) * (X ^ k - C ((X : Polynomial K) ^ k)))
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [← mul_assoc, mul_comm _ (C (C (P.coeff k))), mul_assoc, p2_mul_geomSum]
  · trans Finset.sum (Finset.range (P.natDegree + 1))
        (fun k => C (C (P.coeff k)) * X ^ k - C (C (P.coeff k) * (X : Polynomial K) ^ k))
    · have hIcc : Finset.range (P.natDegree + 1) =
          insert 0 (Finset.Icc 1 P.natDegree) := by
        ext k
        simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
        omega
      rw [hIcc, Finset.sum_insert (by simp)]
      have h0 : C (C (P.coeff 0)) * (X : Polynomial (Polynomial K)) ^ 0 -
          C (C (P.coeff 0) * (X : Polynomial K) ^ 0) = 0 := by simp
      rw [h0, zero_add]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [mul_sub, ← C_mul]
    · rw [Finset.sum_sub_distrib, ← map_sum]
      congr 1
      · conv_rhs => rw [as_sum_range_C_mul_X_pow P]
        simp [Polynomial.map_sum]
      · congr 1
        exact (as_sum_range_C_mul_X_pow P).symm

set_option maxHeartbeats 800000 in
/-- Blueprint Lemma 3a: `p2_diffQuot P` is irreducible in `K[Y][X]`, hence in `(RatFunc K)[X]`. -/
private lemma p2_diffQuot_irreducible {K : Type*} [Field K] [IsAlgClosed K]
    {d : ℕ} (hd : 2 ≤ d) (hdK : (d : K) ≠ 0)
    (P : Polynomial K) (hPm : P.Monic) (hPd : P.natDegree = d)
    (hP'_sep : P.derivative.Separable)
    (hCritInj : ∀ c₁ c₂ : K,
      P.derivative.eval c₁ = 0 → P.derivative.eval c₂ = 0 → P.eval c₁ = P.eval c₂ → c₁ = c₂) :
    Irreducible ((p2_diffQuot P).map (algebraMap (Polynomial K) (RatFunc K))) ∧
    (p2_diffQuot P).Monic ∧ (p2_diffQuot P).natDegree = d - 1 := by
  classical
  let V := p2_diffQuot P
  -- Split off the top `k = d` term of `V`
  have hSplitIcc : Finset.Icc 1 d = insert d (Finset.Icc 1 (d - 1)) := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hd_notMem : d ∉ Finset.Icc 1 (d - 1) := by
    simp only [Finset.mem_Icc]; omega
  have hV_split : V = p2_geomSum d +
      Finset.sum (Finset.Icc 1 (d - 1)) (fun k => C (C (P.coeff k)) * p2_geomSum k) := by
    dsimp only [V, p2_diffQuot]
    rw [hPd, hSplitIcc, Finset.sum_insert hd_notMem, ← hPd, ← leadingCoeff,
        hPm.leadingCoeff, C_1, C_1, one_mul]
  have hd_eq : (d - 1) + 1 = d := by omega
  obtain ⟨hgd_monic, hgd_deg⟩ := p2_geomSum_monic_deg (K := K) (d - 1)
  rw [hd_eq] at hgd_monic hgd_deg
  have hlow_deg :
      (Finset.sum (Finset.Icc 1 (d - 1))
        (fun k => C (C (P.coeff k)) * p2_geomSum k)).natDegree < d - 1 := by
    have hle : (Finset.sum (Finset.Icc 1 (d - 1))
        (fun k => C (C (P.coeff k)) * p2_geomSum k)).natDegree ≤ d - 2 := by
      refine p2_natDegree_sum_le _ _ (d - 2) fun k hk => ?_
      rw [Finset.mem_Icc] at hk
      have hk_eq : (k - 1) + 1 = k := by omega
      obtain ⟨_, hgk_deg⟩ := p2_geomSum_monic_deg (K := K) (k - 1)
      rw [hk_eq] at hgk_deg
      exact natDegree_mul_le.trans (by rw [natDegree_C, zero_add, hgk_deg]; omega)
    omega
  have hV_monic : V.Monic := by
    rw [hV_split]
    exact hgd_monic.add_of_left (degree_lt_degree (hgd_deg ▸ hlow_deg))
  have hV_deg : V.natDegree = d - 1 := by
    rw [hV_split, natDegree_add_eq_left_of_natDegree_lt (hgd_deg ▸ hlow_deg), hgd_deg]
  have hV_tot : p2_totDegLe (d - 1) V := by
    dsimp only [V, p2_diffQuot]
    rw [hPd]
    refine p2_totDegLe_sum _ _ (d - 1) fun k hk => ?_
    rw [Finset.mem_Icc] at hk
    have hk_eq : (k - 1) + 1 = k := by omega
    have hgk := p2_totDegLe_geomSum (R := K) (k - 1)
    rw [hk_eq] at hgk
    exact p2_totDegLe_C_C_mul _ (p2_totDegLe_mono (by omega) hgk)
  -- Compute `(X - 1) * p2_topAtOne (d - 1) V = X ^ d - 1`
  have hlow_tot : p2_totDegLe (d - 2)
      (Finset.sum (Finset.Icc 1 (d - 1)) (fun k => C (C (P.coeff k)) * p2_geomSum k)) := by
    refine p2_totDegLe_sum _ _ (d - 2) fun k hk => ?_
    rw [Finset.mem_Icc] at hk
    have hk_eq : (k - 1) + 1 = k := by omega
    have hgk := p2_totDegLe_geomSum (R := K) (k - 1)
    rw [hk_eq] at hgk
    exact p2_totDegLe_C_C_mul _ (p2_totDegLe_mono (by omega) hgk)
  have hTop_geom : ∀ m : ℕ,
      (X - 1 : Polynomial K) * p2_topAtOne m (p2_geomSum (m + 1)) = X ^ (m + 1) - 1 := by
    let ev1 : Polynomial (Polynomial K) →+* Polynomial K :=
      Polynomial.mapRingHom (Polynomial.evalRingHom (1 : K))
    intro m
    have hSame : p2_topAtOne m (p2_geomSum (m + 1) : Polynomial (Polynomial K)) =
        ev1 (p2_geomSum (m + 1)) := by
      induction m with
      | zero =>
        ext j
        rw [p2_topAtOne_coeff]
        dsimp only [ev1]
        rw [p2_geomSum, pow_zero, p2_geomSum, mul_zero, add_zero,
            Polynomial.coe_mapRingHom, Polynomial.map_one]
        rcases eq_or_ne j 0 with rfl | hj
        · simp
        · rw [if_neg (by omega), coeff_one, if_neg hj]
      | succ m ih =>
        ext j
        rw [p2_topAtOne_coeff]
        dsimp only [ev1] at ih ⊢
        conv_rhs =>
          rw [p2_geomSum, RingHom.map_add, RingHom.map_pow, Polynomial.coe_mapRingHom,
              Polynomial.map_X, Polynomial.map_mul, Polynomial.map_C, p2_evalRingHom_apply,
              eval_X, C_1, one_mul, ← Polynomial.coe_mapRingHom, ← ih,
              coeff_add, coeff_X_pow, p2_topAtOne_coeff]
        by_cases hjm : j ≤ m
        · rw [if_pos (by omega), if_neg (by omega), zero_add, if_pos hjm,
              p2_geomSum, coeff_add, coeff_X_pow, if_neg (by omega), zero_add,
              coeff_C_mul, show m + 1 - j = (m - j) + 1 by omega, coeff_X_mul]
        · by_cases hj1 : j = m + 1
          · subst hj1
            have hc0 : (p2_geomSum (m + 1) : Polynomial (Polynomial K)).coeff (m + 1) = 0 :=
              coeff_eq_zero_of_natDegree_lt
                (by rw [(p2_geomSum_monic_deg (K := K) m).2]; omega)
            rw [if_pos le_rfl, Nat.sub_self, if_pos rfl, if_neg (by omega), add_zero,
                p2_geomSum, coeff_add, coeff_X_pow, if_pos rfl, coeff_C_mul,
                hc0, mul_zero, add_zero, coeff_one, if_pos rfl]
          · rw [if_neg (by omega), if_neg hj1, zero_add, if_neg hjm]
    rw [hSame]
    have hmul := congr_arg ev1 (p2_mul_geomSum (R := K) (m + 1))
    dsimp only [ev1] at hmul ⊢
    simpa [Polynomial.coe_mapRingHom] using hmul
  have hTopV : (X - 1 : Polynomial K) * p2_topAtOne (d - 1) V = X ^ d - 1 := by
    have hVtop_eq : p2_topAtOne (d - 1) V = p2_topAtOne (d - 1) (p2_geomSum d) := by
      ext j
      rw [p2_topAtOne_coeff, p2_topAtOne_coeff]
      split_ifs with hj
      · rw [hV_split, coeff_add, coeff_add,
            p2_coeff_eq_zero_of_totDegLe hlow_tot (by omega), add_zero]
      · rfl
    have htg := hTop_geom (d - 1)
    rw [hd_eq] at htg
    rw [hVtop_eq, htg]
  have hTopV_sep : (p2_topAtOne (d - 1) V).Separable := by
    have hXd_sep : ((X : Polynomial K) ^ d - 1).Separable := by
      have hXd_eq : (X : Polynomial K) ^ d - 1 = C (1 : K) * X ^ d + C (-1 : K) := by simp; ring
      obtain ⟨r, hr_inj, hr⟩ := p2_distinct_roots_ax_pow_add_b (m := d) (by omega) hdK
        (a := (1 : K)) (b := -1) one_ne_zero (neg_ne_zero.mpr one_ne_zero)
      have hdeg_Xd : ((X : Polynomial K) ^ d - 1).natDegree = d := by
        rw [hXd_eq, natDegree_add_eq_left_of_natDegree_lt]
        · exact natDegree_C_mul_X_pow d 1 one_ne_zero
        · rw [natDegree_C_mul_X_pow d 1 one_ne_zero, natDegree_C]; omega
      have hlc_Xd : ((X : Polynomial K) ^ d - 1).leadingCoeff = 1 := by
        rw [leadingCoeff, hdeg_Xd, coeff_sub, coeff_X_pow_self, coeff_one,
            if_neg (by omega), sub_zero]
      have hfac := p2_eq_C_mul_prod_of_roots ((X : Polynomial K) ^ d - 1) hdeg_Xd one_ne_zero
        hlc_Xd hr_inj (fun i => by rw [hXd_eq]; simpa using (hr i).2.1)
      rw [hfac]
      exact p2_separable_of_injective_prod one_ne_zero hr_inj
    rw [← hTopV] at hXd_sep
    exact hXd_sep.of_mul_right
  -- Prove `Irreducible V` in `K[Y][X]`
  have hV_irred : Irreducible V := by
    have hV_not_unit : ¬ IsUnit V := by
      intro hu
      have h0 : V.natDegree = 0 := natDegree_eq_zero_of_isUnit hu
      omega
    refine ⟨hV_not_unit, fun A₀ B₀ hAB₀ => ?_⟩
    by_contra hboth
    rw [not_or] at hboth
    rcases hboth with ⟨hA₀_nu, hB₀_nu⟩
    have hA₀_ne : A₀ ≠ 0 := fun h => by rw [h, zero_mul] at hAB₀; exact hV_monic.ne_zero hAB₀
    have hB₀_ne : B₀ ≠ 0 := fun h => by rw [h, mul_zero] at hAB₀; exact hV_monic.ne_zero hAB₀
    have hlc_mul : A₀.leadingCoeff * B₀.leadingCoeff = 1 := by
      rw [← leadingCoeff_mul, ← hAB₀, hV_monic.leadingCoeff]
    have hlc_mul' : B₀.leadingCoeff * A₀.leadingCoeff = 1 := by
      rw [mul_comm, hlc_mul]
    have hlcA_unit : IsUnit A₀.leadingCoeff :=
      ⟨⟨A₀.leadingCoeff, B₀.leadingCoeff, hlc_mul, hlc_mul'⟩, rfl⟩
    let A : Polynomial (Polynomial K) := C (B₀.leadingCoeff) * A₀
    let B : Polynomial (Polynomial K) := C (A₀.leadingCoeff) * B₀
    have hB_lc_unit : IsUnit B₀.leadingCoeff :=
      ⟨⟨B₀.leadingCoeff, A₀.leadingCoeff, hlc_mul', hlc_mul⟩, rfl⟩
    have hAm : A.Monic := by
      rw [Monic, leadingCoeff, natDegree_C_mul hB_lc_unit.ne_zero, coeff_C_mul,
          ← leadingCoeff, mul_comm, hlc_mul]
    have hBm : B.Monic := by
      rw [Monic, leadingCoeff, natDegree_C_mul hlcA_unit.ne_zero, coeff_C_mul,
          ← leadingCoeff, hlc_mul]
    have hAB : V = A * B := by
      dsimp only [A, B]
      calc
        V = 1 * (A₀ * B₀) := by rw [one_mul, hAB₀]
        _ = C (A₀.leadingCoeff * B₀.leadingCoeff) * (A₀ * B₀) := by rw [hlc_mul, C_1]
        _ = (C B₀.leadingCoeff * A₀) * (C A₀.leadingCoeff * B₀) := by rw [C_mul]; ring
    let a := A.natDegree
    let b := B.natDegree
    have ha_pos : 1 ≤ a := by
      by_contra h0
      have ha0 : a = 0 := by omega
      have hA_eq1 : A = 1 := eq_one_of_monic_natDegree_zero hAm ha0
      apply hA₀_nu
      have : C A₀.leadingCoeff * A = A₀ := by
        dsimp only [A]; rw [← mul_assoc, ← C_mul, hlc_mul, C_1, one_mul]
      rw [← this, hA_eq1, mul_one]
      exact hlcA_unit.map C
    have hb_pos : 1 ≤ b := by
      by_contra h0
      have hb0 : b = 0 := by omega
      have hB_eq1 : B = 1 := eq_one_of_monic_natDegree_zero hBm hb0
      apply hB₀_nu
      have : C B₀.leadingCoeff * B = B₀ := by
        dsimp only [B]; rw [← mul_assoc, ← C_mul, mul_comm B₀.leadingCoeff, hlc_mul, C_1, one_mul]
      rw [← this, hB_eq1, mul_one]
      exact hB_lc_unit.map C
    have hab_sum : a + b = d - 1 := by
      have := hAm.natDegree_mul hBm
      rw [← hAB, hV_deg] at this
      exact this.symm
    -- Show `totalDeg A = a` and `totalDeg B = b`, hence `p2_totDegLe a A` and `p2_totDegLe b B`
    have ha_le_tot : a ≤ totalDeg A := by
      have hmem : a ∈ A.support := mem_support_iff.mpr (by
        change A.leadingCoeff ≠ 0; rw [hAm.leadingCoeff]; exact one_ne_zero)
      have hsup : a + (A.coeff a).natDegree ≤ totalDeg A :=
        Finset.le_sup (f := fun j => j + (A.coeff j).natDegree) hmem
      omega
    have hb_le_tot : b ≤ totalDeg B := by
      have hmem : b ∈ B.support := mem_support_iff.mpr (by
        change B.leadingCoeff ≠ 0; rw [hBm.leadingCoeff]; exact one_ne_zero)
      have hsup : b + (B.coeff b).natDegree ≤ totalDeg B :=
        Finset.le_sup (f := fun j => j + (B.coeff j).natDegree) hmem
      omega
    have hTopAB_ne : p2_topAtOne (totalDeg A + totalDeg B) (A * B) ≠ 0 := by
      rw [p2_topAtOne_mul (p2_totDegLe_totalDeg A) (p2_totDegLe_totalDeg B)]
      exact mul_ne_zero (p2_topAtOne_ne_zero_of_ne_zero hAm.ne_zero)
        (p2_topAtOne_ne_zero_of_ne_zero hBm.ne_zero)
    have htot_sum_le : totalDeg A + totalDeg B ≤ d - 1 := by
      by_contra hgt
      apply hTopAB_ne
      rw [← hAB]
      ext j
      rw [coeff_zero, p2_topAtOne_coeff]
      split_ifs with hj
      · exact p2_coeff_eq_zero_of_totDegLe hV_tot (by omega)
      · rfl
    have hAtot : p2_totDegLe a A :=
      (show totalDeg A = a by omega) ▸ p2_totDegLe_totalDeg A
    have hBtot : p2_totDegLe b B :=
      (show totalDeg B = b by omega) ▸ p2_totDegLe_totalDeg B
    obtain ⟨hAtop_m, hAtop_d⟩ := p2_topAtOne_monic_deg hAm rfl hAtot
    obtain ⟨hBtop_m, hBtop_d⟩ := p2_topAtOne_monic_deg hBm rfl hBtot
    have hTop_fac : p2_topAtOne (d - 1) V = p2_topAtOne a A * p2_topAtOne b B := by
      rw [← hab_sum, hAB, p2_topAtOne_mul hAtot hBtot]
    have hTop_cop : IsCoprime (p2_topAtOne a A) (p2_topAtOne b B) := by
      refine p2_isCoprime_of_no_common_root hAtop_m.ne_zero fun x hxA hxB => ?_
      rcases dvd_iff_isRoot.mpr hxA with ⟨Q₁, hQ₁⟩
      rcases dvd_iff_isRoot.mpr hxB with ⟨Q₂, hQ₂⟩
      have hV_sq : p2_topAtOne (d - 1) V = (X - C x) * ((X - C x) * (Q₁ * Q₂)) := by
        rw [hTop_fac, hQ₁, hQ₂]; ring
      have he0 : (p2_topAtOne (d - 1) V).eval x = 0 := by rw [hV_sq]; simp
      have hd0 : (p2_topAtOne (d - 1) V).derivative.eval x = 0 := by
        rw [hV_sq, derivative_mul, derivative_mul]; simp
      rcases hTopV_sep with ⟨u₁, u₂, hu12⟩
      have h10 := congr_arg (Polynomial.eval x) hu12
      rw [eval_add, eval_mul, eval_mul, he0, hd0, mul_zero, mul_zero, add_zero, eval_one] at h10
      exact one_ne_zero h10.symm
    have hResTop_ne : Polynomial.resultant (p2_topAtOne a A) (p2_topAtOne b B) a b ≠ 0 := by
      have h1 := resultant_ne_zero (p2_topAtOne a A) (p2_topAtOne b B) hTop_cop
      have hdA : (p2_topAtOne a A).natDegree = a := hAtop_d
      have hdB : (p2_topAtOne b B).natDegree = b := hBtop_d
      rwa [Polynomial.resultant, hdA, hdB, ← Polynomial.resultant] at h1
    let R_Y : Polynomial K := Polynomial.resultant A B a b
    have hRY_coeff : R_Y.coeff (a * b) ≠ 0 := by
      dsimp only [R_Y]
      rw [p2_resultant_coeff_mul hAtot hBtot]
      exact hResTop_ne
    have hRY_deg_pos : 1 ≤ R_Y.natDegree :=
      (Nat.mul_le_mul ha_pos hb_pos).trans (le_natDegree_of_ne_zero hRY_coeff)
    obtain ⟨y₀, hy₀⟩ := IsAlgClosed.exists_root R_Y
      (degree_ne_of_natDegree_ne (by intro h0; rw [h0] at hRY_deg_pos; contradiction))
    rw [IsRoot.def] at hy₀
    -- Specialize `Y ↦ y₀`
    let Ay₀ : Polynomial K := A.map (Polynomial.evalRingHom y₀)
    let By₀ : Polynomial K := B.map (Polynomial.evalRingHom y₀)
    let Vy₀ : Polynomial K := V.map (Polynomial.evalRingHom y₀)
    have hAy₀_m : Ay₀.Monic := hAm.map _
    have hAy₀_d : Ay₀.natDegree = a := hAm.natDegree_map _
    have hBy₀_m : By₀.Monic := hBm.map _
    have hBy₀_d : By₀.natDegree = b := hBm.natDegree_map _
    have hRes_y0 : Polynomial.resultant Ay₀ By₀ = 0 := by
      rw [Polynomial.resultant, hAy₀_d, hBy₀_d, ← Polynomial.resultant,
          resultant_map_map _ _ _ _ (Polynomial.evalRingHom y₀)]
      exact hy₀
    have hNotCop : ¬ IsCoprime Ay₀ By₀ := by
      rw [resultant_eq_zero_iff] at hRes_y0
      exact hRes_y0.2
    have hCommonRoot : ∃ x₀ : K, Ay₀.eval x₀ = 0 ∧ By₀.eval x₀ = 0 := by
      by_contra hno
      have hno' : ∀ x : K, Ay₀.eval x = 0 → By₀.eval x ≠ 0 :=
        fun x hxA hxB => hno ⟨x, hxA, hxB⟩
      exact hNotCop (p2_isCoprime_of_no_common_root hAy₀_m.ne_zero hno')
    obtain ⟨x₀, hxA, hxB⟩ := hCommonRoot
    have hVy₀_AB : Vy₀ = Ay₀ * By₀ := by
      dsimp only [Vy₀, Ay₀, By₀]; rw [hAB, Polynomial.map_mul]
    have hVy₀_0 : Vy₀.eval x₀ = 0 := by
      rw [hVy₀_AB, eval_mul, hxA, zero_mul]
    have hVy₀'_0 : Vy₀.derivative.eval x₀ = 0 := by
      rw [hVy₀_AB, derivative_mul, eval_add, eval_mul, eval_mul, hxA, hxB, mul_zero,
          zero_mul, add_zero]
    have hRel_y0 : (X - C y₀) * Vy₀ = P - C (P.eval y₀) := by
      have hm := congr_arg (Polynomial.map (Polynomial.evalRingHom y₀)) (p2_mul_diffQuot P)
      rw [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C,
          p2_evalRingHom_apply, eval_X, Polynomial.map_sub, Polynomial.map_C,
          p2_evalRingHom_apply, Polynomial.map_map] at hm
      have hid : (Polynomial.evalRingHom y₀).comp (Polynomial.C : K →+* Polynomial K) =
          RingHom.id K := by apply RingHom.ext; intro c; simp
      rw [hid, Polynomial.map_id] at hm
      exact hm
    rcases eq_or_ne x₀ y₀ with rfl | hne
    · -- Diagonal case `x₀ = y₀`: `P'(x₀) = 0` and `P''(x₀) = 0`, contradicting `P'.Separable`
      have hRel' := congr_arg Polynomial.derivative hRel_y0
      rw [derivative_mul, derivative_sub, derivative_X, derivative_C, sub_zero, one_mul,
          derivative_sub, derivative_C, sub_zero] at hRel'
      have hP'0 : P.derivative.eval x₀ = 0 := by
        have := congr_arg (Polynomial.eval x₀) hRel'
        simpa [hVy₀_0] using this.symm
      have hRel'' := congr_arg Polynomial.derivative hRel'
      rw [derivative_add, derivative_mul, derivative_sub, derivative_X, derivative_C,
          sub_zero, one_mul] at hRel''
      have hP''0 : P.derivative.derivative.eval x₀ = 0 := by
        have := congr_arg (Polynomial.eval x₀) hRel''
        simpa [hVy₀'_0] using this.symm
      rcases hP'_sep with ⟨u₁, u₂, hu12⟩
      have h10 := congr_arg (Polynomial.eval x₀) hu12
      rw [eval_add, eval_mul, eval_mul, hP'0, hP''0, mul_zero, mul_zero, add_zero, eval_one] at h10
      exact one_ne_zero h10.symm
    · -- Off-diagonal case `x₀ ≠ y₀`: `P(x₀) = P(y₀)` and `P'(x₀) = P'(y₀) = 0`
      have hPeq : P.eval x₀ = P.eval y₀ := by
        have := congr_arg (Polynomial.eval x₀) hRel_y0
        rw [eval_mul, hVy₀_0, mul_zero, eval_sub, eval_C] at this
        exact sub_eq_zero.mp this.symm
      have hP'x0 : P.derivative.eval x₀ = 0 := by
        have hRel' := congr_arg Polynomial.derivative hRel_y0
        rw [derivative_mul, derivative_sub, derivative_X, derivative_C, sub_zero, one_mul,
            derivative_sub, derivative_C, sub_zero] at hRel'
        have := congr_arg (Polynomial.eval x₀) hRel'
        simpa [hVy₀_0, hVy₀'_0] using this.symm
      -- Fix outer `X = C x₀` to differentiate with respect to `Y` at `y₀`
      let evX : Polynomial (Polynomial K) →+* Polynomial K :=
        Polynomial.eval₂RingHom (RingHom.id (Polynomial K)) (C x₀)
      have hevX_eval : ∀ F : Polynomial (Polynomial K),
          (evX F).eval y₀ = (F.map (Polynomial.evalRingHom y₀)).eval x₀ := by
        intro F
        induction F using Polynomial.induction_on' with
        | add p q hp hq =>
          dsimp only [evX] at hp hq ⊢
          rw [RingHom.map_add, eval_add, Polynomial.map_add, eval_add, hp, hq]
        | monomial k c =>
          dsimp only [evX]
          simp
      have hxA' : (evX A).eval y₀ = 0 := by rw [hevX_eval]; exact hxA
      have hxB' : (evX B).eval y₀ = 0 := by rw [hevX_eval]; exact hxB
      have hVx0_AB : evX V = evX A * evX B := by rw [hAB, RingHom.map_mul]
      have hVx0_0 : (evX V).eval y₀ = 0 := by rw [hVx0_AB, eval_mul, hxA', zero_mul]
      have hVx0'_0 : (evX V).derivative.eval y₀ = 0 := by
        rw [hVx0_AB, derivative_mul, eval_add, eval_mul, eval_mul, hxA', hxB',
            mul_zero, zero_mul, add_zero]
      have hRel_x0 : (C x₀ - X) * evX V = C (P.eval x₀) - P := by
        have hm := congr_arg evX (p2_mul_diffQuot P)
        dsimp only [evX] at hm ⊢
        rw [RingHom.map_mul, RingHom.map_sub, p2_eval₂RingHom_apply, eval₂_X,
            p2_eval₂RingHom_apply, eval₂_C, RingHom.id_apply, RingHom.map_sub] at hm
        rw [hm]
        congr 1
        · rw [p2_eval₂RingHom_apply, eval₂_eq_eval_map, Polynomial.map_id]
          exact (p2_map_eval (Polynomial.C : K →+* Polynomial K) P x₀).symm
        · rw [p2_eval₂RingHom_apply, eval₂_C, RingHom.id_apply]
      have hP'y0 : P.derivative.eval y₀ = 0 := by
        have hRel' := congr_arg Polynomial.derivative hRel_x0
        rw [derivative_mul, derivative_sub, derivative_C, derivative_X, zero_sub,
            derivative_sub, derivative_C, zero_sub] at hRel'
        have := congr_arg (Polynomial.eval y₀) hRel'
        rw [eval_add, eval_mul, hVx0_0, mul_zero, zero_add, eval_mul, hVx0'_0,
            mul_zero, eval_neg, zero_eq_neg] at this
        exact this
      exact hne (hCritInj x₀ y₀ hP'x0 hP'y0 hPeq)
  exact ⟨(hV_monic.irreducible_iff_irreducible_map_fraction_map (K := RatFunc K)).mp hV_irred,
         hV_monic, hV_deg⟩

set_option maxHeartbeats 800000 in
/-- Blueprint Lemma 3b: Single-side 2-transitivity of `Gal(L / RatFunc K)` on the roots of
`P(Y) - ε * T` in `L = AlgebraicClosure (RatFunc K)`. -/
private lemma p2_pencil_two_transitive {K : Type*} [Field K] [IsAlgClosed K]
    {d : ℕ} (hd : 2 ≤ d) (hdK : (d : K) ≠ 0)
    (P : Polynomial K) (hPm : P.Monic) (hPd : P.natDegree = d)
    (hP'_sep : P.derivative.Separable)
    (hCritInj : ∀ c₁ c₂ : K,
      P.derivative.eval c₁ = 0 → P.derivative.eval c₂ = 0 → P.eval c₁ = P.eval c₂ → c₁ = c₂)
    (ε : K) (hε : ε ≠ 0) :
    let F := RatFunc K
    let L := AlgebraicClosure F
    let Φ : Polynomial F := P.map RatFunc.C - C (RatFunc.C ε * RatFunc.X)
    ∃ r : Fin d → L,
      Function.Injective r ∧
      Φ.map (algebraMap F L) = Finset.prod Finset.univ (fun i : Fin d => X - C (r i)) ∧
      (∀ (a₁ a₂ b₁ b₂ : Fin d), a₁ ≠ a₂ → b₁ ≠ b₂ →
        ∃ φ : L ≃ₐ[F] L, φ (r a₁) = r b₁ ∧ φ (r a₂) = r b₂) := by
  classical
  let F := RatFunc K
  let L := AlgebraicClosure F
  let Φ : Polynomial F := P.map RatFunc.C - C (RatFunc.C ε * RatFunc.X)
  have hPC_m : (P.map (RatFunc.C : K →+* F)).Monic := hPm.map _
  have hPC_d : (P.map (RatFunc.C : K →+* F)).natDegree = d := by rw [hPm.natDegree_map, hPd]
  have hΦ_lt : (C (RatFunc.C ε * RatFunc.X) : Polynomial F).natDegree <
      (P.map (RatFunc.C : K →+* F)).natDegree := by rw [hPC_d, natDegree_C]; omega
  have hΦ_m : Φ.Monic := hPC_m.sub_of_left (degree_lt_degree hΦ_lt)
  have hΦ_d : Φ.natDegree = d := by
    dsimp only [Φ]; rw [natDegree_sub_eq_left_of_natDegree_lt hΦ_lt, hPC_d]
  let ΦL : Polynomial L := Φ.map (algebraMap F L)
  have hΦL_m : ΦL.Monic := hΦ_m.map _
  have hΦL_d : ΦL.natDegree = d := by rw [hΦ_m.natDegree_map, hΦ_d]
  have hcompKL : (algebraMap F L).comp RatFunc.C = algebraMap K L := by
    apply RingHom.ext; intro x
    dsimp only [F]
    rw [RingHom.comp_apply, ← RatFunc.algebraMap_eq_C,
        ← IsScalarTower.algebraMap_apply K (RatFunc K) L]
  -- Key helper: no element of `algebraMap K L` can be a root of `ΦL`
  have hNotInK : ∀ c : K, ΦL.eval (algebraMap K L c) ≠ 0 := by
    intro c hc
    dsimp only [ΦL, Φ] at hc
    rw [Polynomial.map_sub, Polynomial.map_C, Polynomial.map_map, hcompKL,
        eval_sub, eval_C, ← p2_map_eval (algebraMap K L) P c] at hc
    have hEqF : algebraMap F L (RatFunc.C (P.eval c)) =
        algebraMap F L (RatFunc.C ε * RatFunc.X) := by
      rw [← RingHom.comp_apply, hcompKL]
      exact sub_eq_zero.mp hc
    have hEqF' := (algebraMap F L).injective hEqF
    have hEqP : (C (P.eval c) : Polynomial K) = C ε * X := by
      apply (IsFractionRing.injective (Polynomial K) (RatFunc K))
      rw [map_mul, RatFunc.algebraMap_C, RatFunc.algebraMap_C, RatFunc.algebraMap_X]
      exact hEqF'
    have h1 := congr_arg (fun Q : Polynomial K => Q.coeff 1) hEqP
    simp only [coeff_C, one_ne_zero, ↓reduceIte, coeff_C_mul, coeff_X_one, mul_one] at h1
    exact hε h1.symm
  -- Separability of `ΦL` over `L`
  have hΦL_sep : ΦL.Separable := by
    refine p2_separable_of_no_double_root hΦL_m.ne_zero fun z hz hder => ?_
    dsimp only [ΦL, Φ] at hder
    rw [Polynomial.map_sub, Polynomial.map_C, Polynomial.map_map, hcompKL,
        derivative_sub, derivative_C, sub_zero, Polynomial.derivative_map] at hder
    have hP'_d : P.derivative.natDegree = d - 1 := by
      have htop : P.derivative.coeff (d - 1) = (d : K) := by
        have hsub : d - 1 + 1 = d := by omega
        have hlc : P.coeff d = 1 := by
          have h := hPm.leadingCoeff
          rwa [leadingCoeff, hPd] at h
        rw [coeff_derivative, hsub, hlc, one_mul]
        norm_cast
        rw [hsub]
      exact le_antisymm (hPd ▸ natDegree_derivative_le P)
        (le_natDegree_of_ne_zero (htop ▸ hdK))
    have hP'_ne : P.derivative ≠ 0 := by
      intro h0; rw [h0, natDegree_zero] at hP'_d; omega
    obtain ⟨c_roots, hc_fac⟩ := p2_splits_tuple P.derivative hP'_ne hP'_d
    have hmap_fac := congr_arg (Polynomial.map (algebraMap K L)) hc_fac
    rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_prod] at hmap_fac
    rw [hmap_fac, eval_mul, eval_C, mul_eq_zero, eval_prod, Finset.prod_eq_zero_iff] at hder
    have hlc_ne : algebraMap K L P.derivative.leadingCoeff ≠ 0 :=
      p2_ringHom_map_ne_zero (algebraMap K L) (leadingCoeff_ne_zero.mpr hP'_ne)
    rcases hder.resolve_left hlc_ne with ⟨m, _, hm⟩
    simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C,
      eval_sub, eval_X, eval_C, sub_eq_zero] at hm
    exact hNotInK (c_roots m) (hm ▸ hz)
  obtain ⟨r, hr_inj, hr_fac, _⟩ :=
    p2_separable_distinct_roots ΦL hΦL_m.ne_zero hΦL_d hΦL_sep
  rw [hΦL_m.leadingCoeff, C_1, one_mul] at hr_fac
  have hr_root : ∀ i : Fin d, ΦL.eval (r i) = 0 := by
    intro i
    rw [hr_fac, eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
  have hr_P_eval : ∀ i : Fin d,
      (P.map (algebraMap K L)).eval (r i) = algebraMap F L (RatFunc.C ε * RatFunc.X) := by
    intro i
    have h0 := hr_root i
    dsimp only [ΦL, Φ] at h0
    rw [Polynomial.map_sub, Polynomial.map_C, Polynomial.map_map, hcompKL,
        eval_sub, eval_C, sub_eq_zero] at h0
    exact h0
  -- Each `r i` is transcendental over `K`, giving an injective `ι_r i : RatFunc K →+* L`
  have hev_inj : ∀ i : Fin d,
      Function.Injective (Polynomial.eval₂RingHom (algebraMap K L) (r i)) := by
    intro i
    rw [RingHom.injective_iff_ker_eq_bot, RingHom.ker_eq_bot_iff_eq_zero]
    intro Q hQ
    by_contra hQ0
    obtain ⟨zr, hzr⟩ := p2_splits_tuple Q hQ0 rfl
    rw [p2_eval₂RingHom_apply, eval₂_eq_eval_map, hzr, Polynomial.map_mul, Polynomial.map_C,
        Polynomial.map_prod, eval_mul, eval_C, mul_eq_zero, eval_prod,
        Finset.prod_eq_zero_iff] at hQ
    have hlc_ne : algebraMap K L Q.leadingCoeff ≠ 0 :=
      p2_ringHom_map_ne_zero (algebraMap K L) (leadingCoeff_ne_zero.mpr hQ0)
    rcases hQ.resolve_left hlc_ne with ⟨m, _, hm⟩
    simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C,
      eval_sub, eval_X, eval_C, sub_eq_zero] at hm
    exact hNotInK (zr m) (hm ▸ hr_root i)
  let ι_r : Fin d → (F →+* L) := fun i =>
    RatFunc.liftRingHom (Polynomial.eval₂RingHom (algebraMap K L) (r i))
      (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _ (hev_inj i))
  have hι_inj : ∀ i : Fin d, Function.Injective (ι_r i) :=
    fun i => RatFunc.liftRingHom_injective _ (hev_inj i)
  have hι_poly : ∀ (i : Fin d) (Q : Polynomial K),
      ι_r i (algebraMap (Polynomial K) F Q) = (Q.map (algebraMap K L)).eval (r i) := by
    intro i Q
    dsimp only [ι_r]
    rw [RatFunc.liftRingHom_algebraMap, p2_eval₂RingHom_apply, eval₂_eq_eval_map]
  have hι_C : ∀ (i : Fin d) (c : K), ι_r i (RatFunc.C c) = algebraMap K L c := by
    intro i c
    dsimp only [F] at *
    rw [← RatFunc.algebraMap_C, hι_poly, Polynomial.map_C, eval_C]
  have hι_X : ∀ i : Fin d, ι_r i RatFunc.X = r i := by
    intro i
    dsimp only [F] at *
    rw [← RatFunc.algebraMap_X, hι_poly]
    simp
  -- Construct `π̃_P : F →+* F` sending `X ↦ ε⁻¹ * P(X)` so `(ι_r i).comp π̃_P = algebraMap F L`
  let π_poly : Polynomial K →+* F :=
    Polynomial.eval₂RingHom RatFunc.C (RatFunc.C ε⁻¹ * algebraMap (Polynomial K) F P)
  have hπ_poly_eq : ∀ Q : Polynomial K,
      π_poly Q = algebraMap (Polynomial K) F (Q.comp (C ε⁻¹ * P)) := by
    intro Q
    induction Q using Polynomial.induction_on' with
    | add p q hp hq =>
      dsimp only [π_poly] at hp hq ⊢
      rw [RingHom.map_add, add_comp, map_add, hp, hq]
    | monomial k c =>
      dsimp only [π_poly, F]
      rw [p2_eval₂RingHom_apply, eval₂_monomial, monomial_comp,
          map_mul, map_pow, map_mul, RatFunc.algebraMap_C, RatFunc.algebraMap_C]
  have hπ_inj : Function.Injective π_poly := by
    rw [RingHom.injective_iff_ker_eq_bot, RingHom.ker_eq_bot_iff_eq_zero]
    intro Q hQ
    rw [hπ_poly_eq] at hQ
    have hcomp0 := (IsFractionRing.injective (Polynomial K) F)
      (hQ.trans (map_zero (algebraMap (Polynomial K) F)).symm)
    rcases comp_eq_zero_iff.mp hcomp0 with hQ0 | ⟨_, hdeg0⟩
    · exact hQ0
    · exfalso
      have hdegP : (C ε⁻¹ * P).natDegree = d := by
        rw [natDegree_C_mul (inv_ne_zero hε), hPd]
      have h1 := congr_arg (fun R : Polynomial K => R.natDegree) hdeg0
      rw [hdegP, natDegree_C] at h1
      omega
  let π_F : F →+* F :=
    RatFunc.liftRingHom π_poly (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _ hπ_inj)
  have hι_comp_π : ∀ i : Fin d, (ι_r i).comp π_F = algebraMap F L := by
    intro i
    apply RingHom.ext; intro x
    induction x using RatFunc.induction_on with
    | f p q hq =>
      simp only [RingHom.coe_comp, Function.comp_apply, map_div₀]
      dsimp only [π_F]
      rw [RatFunc.liftRingHom_algebraMap, RatFunc.liftRingHom_algebraMap]
      have hOnPoly : ∀ R : Polynomial K,
          ι_r i (π_poly R) = algebraMap F L (algebraMap (Polynomial K) F R) := by
        intro R
        induction R using Polynomial.induction_on' with
        | add r₁ r₂ hr₁ hr₂ => simp [hr₁, hr₂]
        | monomial k c =>
          dsimp only [π_poly, F] at *
          rw [p2_eval₂RingHom_apply, eval₂_monomial, map_mul, map_pow, map_mul,
              hι_C, hι_C, hι_poly, hr_P_eval i, map_mul,
              ← RingHom.comp_apply, ← RingHom.comp_apply, hcompKL]
          have hε_inv : algebraMap K L ε⁻¹ * algebraMap K L ε = 1 := by
            rw [← map_mul, inv_mul_cancel₀ hε, map_one]
          calc
            algebraMap K L c * (algebraMap K L ε⁻¹ * (algebraMap K L ε * algebraMap (RatFunc K) L RatFunc.X)) ^ k
                = algebraMap K L c * ((algebraMap K L ε⁻¹ * algebraMap K L ε) * algebraMap (RatFunc K) L RatFunc.X) ^ k := by
                  ring
            _ = algebraMap K L c * (algebraMap (RatFunc K) L RatFunc.X) ^ k := by rw [hε_inv, one_mul]
            _ = algebraMap (RatFunc K) L (algebraMap (Polynomial K) (RatFunc K) (monomial k c)) := by
                  rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow,
                      RatFunc.algebraMap_C, RatFunc.algebraMap_X,
                      map_mul, map_pow, ← RingHom.comp_apply, hcompKL]
      rw [hOnPoly p, hOnPoly q]
  let E_field : Fin d → IntermediateField F L := fun i =>
    { carrier := Set.range (ι_r i), add_mem' := by
        rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩; exact ⟨a + b, map_add (ι_r i) a b⟩
      zero_mem' := ⟨0, map_zero (ι_r i)⟩
      mul_mem' := by
        rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩; exact ⟨a * b, map_mul (ι_r i) a b⟩
      one_mem' := ⟨1, map_one (ι_r i)⟩
      inv_mem' := by
        rintro _ ⟨a, rfl⟩; exact ⟨a⁻¹, map_inv₀ (ι_r i) a⟩
      algebraMap_mem' := fun x => ⟨π_F x, by rw [← RingHom.comp_apply, hι_comp_π i]⟩ }
  -- Step 3b-1: 1-transitivity via `E_field i₁ ≃ₐ[F] E_field i₂` lifted by `AlgEquiv.liftNormal L`
  have hNormFL : Normal F L := IsAlgClosure.normal F L
  have h1Trans : ∀ i₁ i₂ : Fin d, ∃ φ : L ≃ₐ[F] L, φ (r i₁) = r i₂ := by
    intro i₁ i₂
    let e₁ : F ≃+* E_field i₁ := RingEquiv.ofBijective (ι_r i₁).rangeRestrict
      ⟨fun a b h => hι_inj i₁ (Subtype.ext_iff.mp h),
       fun y => ⟨y.2.choose, Subtype.ext y.2.choose_spec⟩⟩
    let e₂ : F ≃+* E_field i₂ := RingEquiv.ofBijective (ι_r i₂).rangeRestrict
      ⟨fun a b h => hι_inj i₂ (Subtype.ext_iff.mp h),
       fun y => ⟨y.2.choose, Subtype.ext y.2.choose_spec⟩⟩
    let χ : E_field i₁ ≃ₐ[F] E_field i₂ :=
      { e₁.symm.trans e₂ with
        commutes' := fun x => by
          apply Subtype.ext
          have hx₁ : e₁ (π_F x) = algebraMap F (E_field i₁) x := by
            apply Subtype.ext
            change ι_r i₁ (π_F x) = algebraMap F L x
            rw [← RingHom.comp_apply, hι_comp_π i₁]
          have hsymm : e₁.symm (algebraMap F (E_field i₁) x) = π_F x := by
            rw [← hx₁, RingEquiv.symm_apply_apply]
          change (e₂ (e₁.symm (algebraMap F (E_field i₁) x))).1 = algebraMap F L x
          rw [hsymm]
          change ι_r i₂ (π_F x) = algebraMap F L x
          rw [← RingHom.comp_apply, hι_comp_π i₂] }
    let φ : L ≃ₐ[F] L := χ.liftNormal L
    refine ⟨φ, ?_⟩
    let y₁ : E_field i₁ := e₁ RatFunc.X
    have hy₁ : (y₁ : L) = r i₁ := hι_X i₁
    have hχy : (χ y₁ : L) = r i₂ := by
      change (e₂ (e₁.symm (e₁ RatFunc.X))).1 = r i₂
      rw [RingEquiv.symm_apply_apply]
      exact hι_X i₂
    rw [← hy₁]
    change φ (algebraMap (E_field i₁) L y₁) = r i₂
    rw [AlgEquiv.liftNormal_commutes, ← hχy]
    rfl
  -- Step 3b-2: Point-stabilizer transitivity using `p2_diffQuot_irreducible`
  obtain ⟨hVF_irred, hV_monic, hV_deg⟩ :=
    p2_diffQuot_irreducible hd hdK P hPm hPd hP'_sep hCritInj
  have hStabTrans : ∀ (i₀ i₁ i₂ : Fin d), i₁ ≠ i₀ → i₂ ≠ i₀ →
      ∃ φ : L ≃ₐ[F] L, φ (r i₀) = r i₀ ∧ φ (r i₁) = r i₂ := by
    intro i₀ i₁ i₂ hi₁ hi₂
    let E₀ := E_field i₀
    let e₀ : F ≃+* E₀ := RingEquiv.ofBijective (ι_r i₀).rangeRestrict
      ⟨fun a b h => hι_inj i₀ (Subtype.ext_iff.mp h),
       fun y => ⟨y.2.choose, Subtype.ext y.2.choose_spec⟩⟩
    let VF : Polynomial F := (p2_diffQuot P).map (algebraMap (Polynomial K) F)
    have hVF_m : VF.Monic := hV_monic.map _
    let VE₀ : Polynomial E₀ := VF.map e₀.toRingHom
    have hVE₀_m : VE₀.Monic := hVF_m.map _
    have hVE₀_irred : Irreducible VE₀ :=
      (MulEquiv.irreducible_iff (Polynomial.mapEquiv e₀).toMulEquiv).mpr hVF_irred
    -- Compute `VE₀.map (algebraMap E₀ L)` in `L[X]`
    have hVE₀_L : (X - C (r i₀)) * VE₀.map (algebraMap E₀ L) =
        (X - C (r i₀)) * Finset.prod (Finset.univ.erase i₀) (fun i => X - C (r i)) := by
      have he₀_comp : (algebraMap E₀ L).comp e₀.toRingHom = ι_r i₀ := by
        apply RingHom.ext; intro x; rfl
      have hmap_eq : VE₀.map (algebraMap E₀ L) =
          (p2_diffQuot P).map (Polynomial.eval₂RingHom (algebraMap K L) (r i₀)) := by
        dsimp only [VE₀, VF]
        rw [Polynomial.map_map, he₀_comp, Polynomial.map_map]
        congr 1
        apply RingHom.ext; intro Q
        rw [RingHom.comp_apply, hι_poly, p2_eval₂RingHom_apply, eval₂_eq_eval_map]
      rw [hmap_eq]
      have hm := congr_arg
        (Polynomial.map (Polynomial.eval₂RingHom (algebraMap K L) (r i₀))) (p2_mul_diffQuot P)
      rw [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C,
          p2_eval₂RingHom_apply, eval₂_X] at hm
      rw [hm, Polynomial.map_sub, Polynomial.map_C, p2_eval₂RingHom_apply, eval₂_eq_eval_map,
          hr_P_eval i₀, Polynomial.map_map]
      have hid : (Polynomial.eval₂RingHom (algebraMap K L) (r i₀)).comp
          (Polynomial.C : K →+* Polynomial K) = algebraMap K L := by
        apply RingHom.ext; intro c; simp
      rw [hid]
      have hΦL_eq : P.map (algebraMap K L) - C (algebraMap F L (RatFunc.C ε * RatFunc.X)) = ΦL := by
        dsimp only [ΦL, Φ]
        rw [Polynomial.map_sub, Polynomial.map_C, Polynomial.map_map, hcompKL]
      rw [hΦL_eq, hr_fac, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
    have hVE₀_prod : VE₀.map (algebraMap E₀ L) =
        Finset.prod (Finset.univ.erase i₀) (fun i => X - C (r i)) :=
      mul_left_cancel₀ (monic_X_sub_C (r i₀)).ne_zero hVE₀_L
    have hRoot₁ : aeval (r i₁) VE₀ = 0 := by
      rw [aeval_def, ← eval_map, hVE₀_prod, eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hi₁, Finset.mem_univ i₁⟩) (by simp)
    have hRoot₂ : aeval (r i₂) VE₀ = 0 := by
      rw [aeval_def, ← eval_map, hVE₀_prod, eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hi₂, Finset.mem_univ i₂⟩) (by simp)
    have hmin₁ : minpoly E₀ (r i₁) = VE₀ :=
      (minpoly.eq_of_irreducible_of_monic hVE₀_irred hRoot₁ hVE₀_m).symm
    have hmin₂ : minpoly E₀ (r i₂) = VE₀ :=
      (minpoly.eq_of_irreducible_of_monic hVE₀_irred hRoot₂ hVE₀_m).symm
    have hConj : IsConjRoot E₀ (r i₂) (r i₁) := by
      rw [isConjRoot_def, hmin₂, hmin₁]
    have hAlgE₀L : Algebra.IsAlgebraic E₀ L := Algebra.IsAlgebraic.tower_top (K := F) E₀
    have hClosE₀L : IsAlgClosure E₀ L := ⟨inferInstance, hAlgE₀L⟩
    have hNormE₀L : Normal E₀ L := IsAlgClosure.normal E₀ L
    obtain ⟨ψ, hψ⟩ := hConj.exists_algEquiv
    let φ : L ≃ₐ[F] L := ψ.restrictScalars F
    refine ⟨φ, ?_, hψ⟩
    let y₀ : E₀ := e₀ RatFunc.X
    have hy₀ : (y₀ : L) = r i₀ := hι_X i₀
    rw [← hy₀]
    exact ψ.commutes y₀
  -- Step 3b-3: Combine 1-transitivity and stabilizer transitivity into full 2-transitivity
  refine ⟨r, hr_inj, hr_fac, fun a₁ a₂ b₁ b₂ ha hb => ?_⟩
  obtain ⟨φ₁, hφ₁⟩ := h1Trans a₁ b₁
  -- `φ₁ (r a₂)` must be some `r a₂'` with `a₂' ≠ b₁`
  have hmem_a2 : φ₁ (r a₂) ∈ (Finset.univ : Finset (Fin d)).image r := by
    have hroot2 : ΦL.eval (φ₁ (r a₂)) = 0 := by
      have hm := congr_arg (Polynomial.map φ₁.toRingHom) hr_fac
      have hΦ_fix : ΦL.map φ₁.toRingHom = ΦL := by
        dsimp only [ΦL]
        rw [Polynomial.map_map]
        congr 1
        ext x
        exact φ₁.commutes x
      rw [hΦ_fix, Polynomial.map_prod] at hm
      rw [hm, eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ a₂) (by simp)
    rw [hr_fac, eval_prod, Finset.prod_eq_zero_iff] at hroot2
    rcases hroot2 with ⟨a₂', _, ha₂'⟩
    rw [eval_sub, eval_X, eval_C, sub_eq_zero] at ha₂'
    exact Finset.mem_image.mpr ⟨a₂', Finset.mem_univ _, ha₂'.symm⟩
  rcases Finset.mem_image.mp hmem_a2 with ⟨a₂', _, ha₂'⟩
  have ha₂'_ne : a₂' ≠ b₁ := by
    intro hEq
    subst hEq
    rw [← hφ₁] at ha₂'
    exact ha (hr_inj (φ₁.injective ha₂'))
  obtain ⟨φ₂, hφ₂_fix, hφ₂_move⟩ := hStabTrans b₁ a₂' b₂ ha₂'_ne hb.symm
  refine ⟨φ₁.trans φ₂, ?_, ?_⟩
  · simp [hφ₁, hφ₂_fix]
  · simp [← ha₂', hφ₂_move]

/-! ### Section 4: Ramification Transpositions (`K⸨w⸩`) and Composite Group `S_n × S_{n-1}` -/

/-- The `w ↦ -w` ring involution on `LaurentSeries K = HahnSeries ℤ K`. -/
private noncomputable def p2_negRingEquiv {K : Type*} [Field K] :
    LaurentSeries K ≃+* LaurentSeries K := by
  let u : Kˣ := Units.mk0 (-1 : K) (neg_ne_zero.mpr one_ne_zero)
  have hu_sq : ∀ m : ℤ, ((u ^ m : Kˣ) : K) * ((u ^ m : Kˣ) : K) = 1 := by
    intro m
    rw [← Units.val_mul, ← mul_zpow]
    have uu1 : u * u = 1 := by ext; simp [u]
    rw [uu1, one_zpow, Units.val_one]
  let negF : LaurentSeries K → LaurentSeries K := fun f =>
    { coeff := fun m => ((u ^ m : Kˣ) : K) * f.coeff m
      isPWO_support' := f.isPWO_support.mono fun m hm => by
        rw [Function.mem_support] at hm
        rw [HahnSeries.mem_support]
        exact right_ne_zero_of_mul hm }
  refine
    { toFun := negF
      invFun := negF
      left_inv := fun f => by
        ext m
        dsimp only [negF]
        rw [← mul_assoc, hu_sq m, one_mul]
      right_inv := fun f => by
        ext m
        dsimp only [negF]
        rw [← mul_assoc, hu_sq m, one_mul]
      map_add' := fun f g => by
        ext m
        dsimp only [negF]
        simp [mul_add]
      map_mul' := fun f g => by
        ext m
        dsimp only [negF]
        rw [HahnSeries.coeff_mul, HahnSeries.coeff_mul, Finset.mul_sum]
        refine (Finset.sum_congr ?_ fun ij hij => ?_)
        · ext ij
          simp only [Finset.mem_antidiagonal, HahnSeries.mem_support, ne_eq,
            mul_eq_zero, Units.ne_zero, false_or]
        · have hsum : ij.1 + ij.2 = m :=
            (Finset.mem_antidiagonal.mp hij).2.2
          rw [← hsum, zpow_add, Units.val_mul]
          ring }

private lemma p2_negRingEquiv_coeff {K : Type*} [Field K] (f : LaurentSeries K) (m : ℤ) :
    (p2_negRingEquiv f).coeff m =
      ((Units.mk0 (-1 : K) (neg_ne_zero.mpr one_ne_zero) ^ m : Kˣ) : K) * f.coeff m :=
  rfl

private lemma p2_negRingEquiv_involution {K : Type*} [Field K] (f : LaurentSeries K) :
    p2_negRingEquiv (p2_negRingEquiv f) = f :=
  (p2_negRingEquiv (K := K)).left_inv f

private lemma p2_negRingEquiv_C {K : Type*} [Field K] (c : K) :
    p2_negRingEquiv (HahnSeries.C c : LaurentSeries K) = HahnSeries.C c := by
  ext m
  rw [p2_negRingEquiv_coeff, HahnSeries.C_apply, HahnSeries.coeff_single]
  split_ifs with hm
  · subst hm; simp
  · simp

private lemma p2_negRingEquiv_single_two {K : Type*} [Field K] :
    p2_negRingEquiv (HahnSeries.single (2 : ℤ) (1 : K) : LaurentSeries K) =
      HahnSeries.single (2 : ℤ) (1 : K) := by
  ext m
  rw [p2_negRingEquiv_coeff, HahnSeries.coeff_single]
  split_ifs with hm
  · subst hm; simp
  · simp

private lemma p2_negRingEquiv_subst_X_sq {K : Type*} [Field K] (g : PowerSeries K) :
    p2_negRingEquiv (((PowerSeries.subst (PowerSeries.X ^ 2) g : PowerSeries K) : LaurentSeries K)) =
      ((PowerSeries.subst (PowerSeries.X ^ 2) g : PowerSeries K) : LaurentSeries K) := by
  ext m
  rw [p2_negRingEquiv_coeff]
  cases m with
  | negSucc k =>
    rw [PowerSeries.coeff_coe, if_pos (Int.negSucc_lt_zero k), mul_zero]
  | ofNat k =>
    rw [Int.ofNat_eq_natCast, LaurentSeries.coeff_coe_powerSeries,
        PowerSeries.coeff_subst_X_pow (by decide : 2 ≠ 0)]
    split_ifs with hdvd
    · rcases hdvd with ⟨r, rfl⟩
      have hu2 : ((Units.mk0 (-1 : K) (neg_ne_zero.mpr one_ne_zero) ^ ((2 * r : ℕ) : ℤ) : Kˣ) : K) = 1 := by
        push_cast
        rw [zpow_mul, zpow_two]
        simp
      rw [hu2, one_mul]
    · rw [mul_zero]

set_option maxHeartbeats 800000 in
/-- Blueprint Lemma 4: At a simple critical value `T₀` of `P₁(Y) - ε₁ T` that is unramified for
`P₂(Y) - ε₂ T`, monodromy `w ↦ -w` in `K⸨w⸩` gives an automorphism `φ : L ≃ₐ[RatFunc K] L`
acting as a single transposition on `r₁` and as the identity on `r₂`. -/
private lemma p2_exists_independent_swap {K : Type*} [Field K] [IsAlgClosed K]
    (h2K : (2 : K) ≠ 0)
    {d₁ d₂ : ℕ} (hd₁ : 2 ≤ d₁) (hd₂ : 1 ≤ d₂)
    (P₁ P₂ : Polynomial K)
    (hP₁m : P₁.Monic) (hP₁d : P₁.natDegree = d₁)
    (hP₂m : P₂.Monic) (hP₂d : P₂.natDegree = d₂)
    (ε₁ ε₂ : K) (hε₁ : ε₁ ≠ 0) (hε₂ : ε₂ ≠ 0)
    (r₁ : Fin d₁ → AlgebraicClosure (RatFunc K)) (hr₁_inj : Function.Injective r₁)
    (hr₁_fac : (P₁.map RatFunc.C - C (RatFunc.C ε₁ * RatFunc.X)).map
        (algebraMap (RatFunc K) (AlgebraicClosure (RatFunc K))) =
      Finset.prod Finset.univ (fun i : Fin d₁ => X - C (r₁ i)))
    (r₂ : Fin d₂ → AlgebraicClosure (RatFunc K)) (hr₂_inj : Function.Injective r₂)
    (hr₂_fac : (P₂.map RatFunc.C - C (RatFunc.C ε₂ * RatFunc.X)).map
        (algebraMap (RatFunc K) (AlgebraicClosure (RatFunc K))) =
      Finset.prod Finset.univ (fun j : Fin d₂ => X - C (r₂ j)))
    (c₀ : K) (hc₀_der : P₁.derivative.eval c₀ = 0)
    (hc₀_der2 : P₁.derivative.derivative.eval c₀ ≠ 0)
    (hP₁_uniq : ∀ c : K, P₁.derivative.eval c = 0 → P₁.eval c = P₁.eval c₀ → c = c₀)
    (hP₂_unram : ∀ c : K, P₂.derivative.eval c = 0 → P₂.eval c ≠ ε₂ * (ε₁⁻¹ * P₁.eval c₀)) :
    let F := RatFunc K
    let L := AlgebraicClosure F
    ∃ (a b : Fin d₁) (φ : L ≃ₐ[F] L),
      a ≠ b ∧
      (∀ i : Fin d₁, φ (r₁ i) = r₁ (Equiv.swap a b i)) ∧
      (∀ j : Fin d₂, φ (r₂ j) = r₂ j) := by
  classical
  let F := RatFunc K
  let L := AlgebraicClosure F
  let Φ₁ : Polynomial F := P₁.map RatFunc.C - C (RatFunc.C ε₁ * RatFunc.X)
  let Φ₂ : Polynomial F := P₂.map RatFunc.C - C (RatFunc.C ε₂ * RatFunc.X)
  let T₀ : K := ε₁⁻¹ * P₁.eval c₀
  have hε₁T₀ : ε₁ * T₀ = P₁.eval c₀ := mul_inv_cancel_left₀ hε₁ (P₁.eval c₀)
  -- Step 4a: Embed `F = RatFunc K` into `F_w = LaurentSeries K` via `T ↦ C T₀ + w^2`
  let F_w := LaurentSeries K
  let t_w : F_w := HahnSeries.C T₀ + HahnSeries.single (2 : ℤ) (1 : K)
  have htw_fix : p2_negRingEquiv t_w = t_w := by
    dsimp only [t_w]
    rw [map_add, p2_negRingEquiv_C, p2_negRingEquiv_single_two]
  let ev_tw : Polynomial K →+* F_w := Polynomial.eval₂RingHom HahnSeries.C t_w
  have hev_tw_eq : ∀ Q : Polynomial K,
      ev_tw Q = ((Q.comp (C T₀ + X ^ 2) : Polynomial K) : PowerSeries K) := by
    intro Q
    induction Q using Polynomial.induction_on' with
    | add p q hp hq =>
      dsimp only [ev_tw] at hp hq ⊢
      rw [RingHom.map_add, hp, hq, add_comp, Polynomial.coe_add, PowerSeries.coe_add]
    | monomial k c =>
      dsimp only [ev_tw, t_w, F_w]
      rw [p2_eval₂RingHom_apply, eval₂_monomial, monomial_comp, Polynomial.coe_mul,
          Polynomial.coe_C, Polynomial.coe_pow, Polynomial.coe_add, Polynomial.coe_C,
          Polynomial.coe_pow, Polynomial.coe_X, PowerSeries.coe_mul, PowerSeries.coe_pow,
          PowerSeries.coe_add, HahnSeries.ofPowerSeries_C, HahnSeries.ofPowerSeries_C,
          HahnSeries.ofPowerSeries_X_pow]
      norm_num
  have hev_tw_inj : Function.Injective ev_tw := by
    rw [RingHom.injective_iff_ker_eq_bot, RingHom.ker_eq_bot_iff_eq_zero]
    intro Q hQ
    rw [hev_tw_eq] at hQ
    have h1 : (Q.comp (C T₀ + X ^ 2) : PowerSeries K) = 0 :=
      HahnSeries.ofPowerSeries_injective (hQ.trans PowerSeries.coe_zero.symm)
    have h2 : Q.comp (C T₀ + X ^ 2) = 0 :=
      Polynomial.coe_injective K (h1.trans Polynomial.coe_zero.symm)
    rcases comp_eq_zero_iff.mp h2 with hQ0 | ⟨_, hdeg0⟩
    · exact hQ0
    · exfalso
      have hc2 := congr_arg (fun R : Polynomial K => R.coeff 2) hdeg0
      simp at hc2
  let ι_Fw : F →+* F_w :=
    RatFunc.liftRingHom ev_tw (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _ hev_tw_inj)
  have hι_Fw_C : ∀ c : K, ι_Fw (RatFunc.C c) = HahnSeries.C c := by
    intro c
    dsimp only [ι_Fw, ev_tw, F, F_w]
    rw [← RatFunc.algebraMap_C, RatFunc.liftRingHom_algebraMap, p2_eval₂RingHom_apply, eval₂_C]
  have hι_Fw_X : ι_Fw RatFunc.X = t_w := by
    dsimp only [ι_Fw, ev_tw, F, F_w]
    rw [← RatFunc.algebraMap_X, RatFunc.liftRingHom_algebraMap, p2_eval₂RingHom_apply, eval₂_X]
  have hσ_comm_ι : ∀ x : F, p2_negRingEquiv (ι_Fw x) = ι_Fw x := by
    have hOnPoly : ∀ Q : Polynomial K, p2_negRingEquiv (ev_tw Q) = ev_tw Q := by
      intro Q
      induction Q using Polynomial.induction_on' with
      | add p q hp hq =>
        dsimp only [ev_tw] at hp hq ⊢
        rw [RingHom.map_add, map_add, hp, hq]
      | monomial k c =>
        dsimp only [ev_tw, F_w]
        rw [p2_eval₂RingHom_apply, eval₂_monomial, map_mul, map_pow, p2_negRingEquiv_C, htw_fix]
    intro x
    induction x using RatFunc.induction_on with
    | f p q hq =>
      rw [map_div₀, map_div₀]
      dsimp only [ι_Fw]
      rw [RatFunc.liftRingHom_algebraMap, RatFunc.liftRingHom_algebraMap, hOnPoly p, hOnPoly q]
  -- Helper: map `PowerSeries K` (`s`-variable) via `s ↦ w^2` into `F_w`
  let φ_s2w : PowerSeries K →+* F_w :=
    (HahnSeries.ofPowerSeries ℤ K).comp
      (PowerSeries.substAlgHom (PowerSeries.HasSubst.X_pow (by decide : 2 ≠ 0)) :
        PowerSeries K →ₐ[K] PowerSeries K).toRingHom
  have hφ_s2w_C : ∀ c : K, φ_s2w (PowerSeries.C c) = HahnSeries.C c := by
    intro c
    dsimp only [φ_s2w, F_w]
    rw [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        ← PowerSeries.algebraMap_eq, AlgHom.commutes, PowerSeries.algebraMap_eq,
        HahnSeries.ofPowerSeries_C]
  have hφ_s2w_X : φ_s2w PowerSeries.X = HahnSeries.single (2 : ℤ) (1 : K) := by
    dsimp only [φ_s2w]
    rw [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        PowerSeries.substAlgHom_X]
    change (((PowerSeries.X : PowerSeries K) ^ 2 : PowerSeries K) : F_w) = _
    rw [PowerSeries.coe_pow, PowerSeries.coe_X, p2_single_pow, mul_one, one_pow]
    norm_num
  have hφ_s2w_fix : ∀ g : PowerSeries K, p2_negRingEquiv (φ_s2w g) = φ_s2w g := by
    intro g
    dsimp only [φ_s2w]
    rw [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, PowerSeries.coe_substAlgHom]
    exact p2_negRingEquiv_subst_X_sq g
  have hφ_s2w_c0 : ∀ g : PowerSeries K, (φ_s2w g).coeff 0 = PowerSeries.constantCoeff g := by
    intro g
    dsimp only [φ_s2w]
    rw [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, PowerSeries.coe_substAlgHom]
    change (((PowerSeries.subst (PowerSeries.X ^ 2) g : PowerSeries K) : F_w)).coeff (0 : ℕ) = _
    rw [LaurentSeries.coeff_coe_powerSeries, PowerSeries.coeff_zero_eq_constantCoeff,
        PowerSeries.constantCoeff_subst_X_pow (by decide : 2 ≠ 0)]
    rfl
  -- Step 4b: Lift all `d₂` simple roots of `Φ₂` into `F_w` (all fixed by `p2_negRingEquiv`)
  let P₂₀ : Polynomial K := P₂ - C (ε₂ * T₀)
  have hP₂₀_lt : (C (ε₂ * T₀) : Polynomial K).natDegree < P₂.natDegree := by
    rw [hP₂d, natDegree_C]; omega
  have hP₂₀_m : P₂₀.Monic := hP₂m.sub_of_left (degree_lt_degree hP₂₀_lt)
  have hP₂₀_d : P₂₀.natDegree = d₂ := by
    dsimp only [P₂₀]; rw [natDegree_sub_eq_left_of_natDegree_lt hP₂₀_lt, hP₂d]
  have hP₂₀_sep : P₂₀.Separable := by
    refine p2_separable_of_no_double_root hP₂₀_m.ne_zero fun c hc hder => ?_
    dsimp only [P₂₀] at hc hder
    rw [derivative_sub, derivative_C, sub_zero] at hder
    rw [eval_sub, eval_C, sub_eq_zero] at hc
    exact hP₂_unram c hder hc
  obtain ⟨b₀, hb₀_inj, _, hb₀⟩ :=
    p2_separable_distinct_roots P₂₀ hP₂₀_m.ne_zero hP₂₀_d hP₂₀_sep
  let Q₂_s : Polynomial (PowerSeries K) :=
    P₂.map PowerSeries.C -
      C (PowerSeries.C (ε₂ * T₀) + PowerSeries.C ε₂ * (PowerSeries.X : PowerSeries K))
  have hQ₂_mod : Q₂_s.map (PowerSeries.constantCoeff : PowerSeries K →+* K) = P₂₀ := by
    dsimp only [Q₂_s, P₂₀]
    rw [Polynomial.map_sub, Polynomial.map_C, Polynomial.map_map]
    have hid : (PowerSeries.constantCoeff : PowerSeries K →+* K).comp PowerSeries.C =
        RingHom.id K := by ext c; simp
    rw [hid, Polynomial.map_id]
    simp
  have hBs_ex : ∀ j : Fin d₂,
      ∃ B : PowerSeries K, PowerSeries.constantCoeff B = b₀ j ∧ Q₂_s.eval B = 0 := by
    intro j
    apply p2_hensel_powerSeries Q₂_s (b₀ j)
    · rw [hQ₂_mod]; exact (hb₀ j).1
    · rw [hQ₂_mod]; exact (hb₀ j).2
  choose Bs hBs_const hBs_eval using hBs_ex
  let β_w : Fin d₂ → F_w := fun j => φ_s2w (Bs j)
  have hβ_w_inj : Function.Injective β_w := by
    intro j₁ j₂ h
    have hc := congr_arg (fun x : F_w => x.coeff 0) h
    rw [hφ_s2w_c0, hφ_s2w_c0, hBs_const, hBs_const] at hc
    exact hb₀_inj hc
  have hβ_w_fix : ∀ j : Fin d₂, p2_negRingEquiv (β_w j) = β_w j :=
    fun j => hφ_s2w_fix (Bs j)
  have hQ₂_map_Fw : Q₂_s.map φ_s2w = Φ₂.map ι_Fw := by
    dsimp only [Q₂_s, Φ₂]
    rw [Polynomial.map_sub, Polynomial.map_C, Polynomial.map_map,
        Polynomial.map_sub, Polynomial.map_C, Polynomial.map_map]
    have hc1 : φ_s2w.comp PowerSeries.C = ι_Fw.comp RatFunc.C := by
      apply RingHom.ext; intro c; simp [hφ_s2w_C, hι_Fw_C]
    rw [hc1]
    congr 2
    rw [φ_s2w.map_add, φ_s2w.map_mul, hφ_s2w_C, hφ_s2w_C, hφ_s2w_X,
        ι_Fw.map_mul, hι_Fw_C, hι_Fw_X]
    dsimp only [t_w]
    rw [mul_add, ← HahnSeries.C.map_mul]
  have hβ_w_root : ∀ j : Fin d₂, (Φ₂.map ι_Fw).eval (β_w j) = 0 := by
    intro j
    rw [← hQ₂_map_Fw, ← p2_map_eval φ_s2w Q₂_s (Bs j), hBs_eval j, map_zero]
  have hΦ₂_Fw_fac : Φ₂.map ι_Fw =
      Finset.prod Finset.univ (fun j : Fin d₂ => X - C (β_w j)) := by
    have hΦ₂_lt : (C (RatFunc.C ε₂ * RatFunc.X) : Polynomial F).natDegree <
        (P₂.map (RatFunc.C : K →+* F)).natDegree := by
      rw [hP₂m.natDegree_map, hP₂d, natDegree_C]; omega
    have hΦ₂_m : Φ₂.Monic := (hP₂m.map _).sub_of_left (degree_lt_degree hΦ₂_lt)
    have hΦ₂_d : Φ₂.natDegree = d₂ := by
      dsimp only [Φ₂]; rw [natDegree_sub_eq_left_of_natDegree_lt hΦ₂_lt, hP₂m.natDegree_map, hP₂d]
    have hmap_m : (Φ₂.map ι_Fw).Monic := hΦ₂_m.map _
    have hmap_d : (Φ₂.map ι_Fw).natDegree = d₂ := by rw [hΦ₂_m.natDegree_map, hΦ₂_d]
    have hfac := p2_eq_C_mul_prod_of_roots (Φ₂.map ι_Fw) hmap_d one_ne_zero hmap_m.leadingCoeff
      hβ_w_inj hβ_w_root
    simpa using hfac
  -- Step 4c: Factor `P₁₀ = P₁ - C (ε₁ * T₀) = (X - C c₀)^2 * R₁`, lift `d₁ - 2` simple roots & 2 ramified roots
  let P₁₀ : Polynomial K := P₁ - C (ε₁ * T₀)
  have hP₁₀_lt : (C (ε₁ * T₀) : Polynomial K).natDegree < P₁.natDegree := by
    rw [hP₁d, natDegree_C]; omega
  have hP₁₀_m : P₁₀.Monic := hP₁m.sub_of_left (degree_lt_degree hP₁₀_lt)
  have hP₁₀_d : P₁₀.natDegree = d₁ := by
    dsimp only [P₁₀]; rw [natDegree_sub_eq_left_of_natDegree_lt hP₁₀_lt, hP₁d]
  let Ptay : Polynomial K := P₁₀.taylor c₀
  have hPtay_d : Ptay.natDegree = d₁ := by
    dsimp only [Ptay]; rw [natDegree_taylor, hP₁₀_d]
  have hPtay_m : Ptay.Monic := by
    dsimp only [Ptay]
    rw [taylor_apply]
    exact hP₁₀_m.comp (monic_X_add_C c₀) (by rw [natDegree_X_add_C]; exact one_ne_zero)
  have hPtay_0 : Ptay.coeff 0 = 0 := by
    dsimp only [Ptay, P₁₀]
    rw [taylor_coeff_zero, eval_sub, eval_C, hε₁T₀, sub_self]
  have hPtay_1 : Ptay.coeff 1 = 0 := by
    dsimp only [Ptay, P₁₀]
    rw [taylor_coeff_one, derivative_sub, derivative_C, sub_zero, hc₀_der]
  let c₂ : K := Ptay.coeff 2
  have hc₂_ne : c₂ ≠ 0 := by
    have h2 : Ptay.derivative.derivative.coeff 0 = c₂ * (2 : K) := by
      rw [coeff_derivative, coeff_derivative]
      dsimp only [c₂]
      norm_num
    have htay2 : Ptay.derivative.derivative.coeff 0 = P₁.derivative.derivative.eval c₀ := by
      dsimp only [Ptay]
      rw [← taylor_derivative, ← taylor_derivative, taylor_coeff_zero]
      dsimp only [P₁₀]
      rw [derivative_sub, derivative_C, sub_zero]
    rw [htay2] at h2
    exact left_ne_zero_of_mul (h2 ▸ hc₀_der2)
  let R₀ : Polynomial K :=
    Finset.sum (Finset.range (d₁ - 1)) (fun m => C (Ptay.coeff (m + 2)) * X ^ m)
  have hPtay_eq : Ptay = X ^ 2 * R₀ := by
    have hsum2 : ∀ (g : ℕ → Polynomial K) (k : ℕ),
        Finset.sum (Finset.range (k + 2)) g =
          g 0 + g 1 + Finset.sum (Finset.range k) (fun m => g (m + 2)) := by
      intro g k
      induction k with
      | zero => simp [Finset.sum_range_succ]
      | succ k ih =>
        rw [show k + 1 + 2 = (k + 2) + 1 by omega, Finset.sum_range_succ, ih,
            Finset.sum_range_succ, add_assoc]
    conv_lhs => rw [as_sum_range_C_mul_X_pow' Ptay (n := d₁ + 1) (by rw [hPtay_d]; omega)]
    have hsplit : d₁ + 1 = (d₁ - 1) + 2 := by omega
    rw [hsplit, hsum2, hPtay_0, hPtay_1, C_0, zero_mul, zero_mul, add_zero, zero_add]
    dsimp only [R₀]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [pow_add]
    ring
  have hR₀_eval0 : R₀.eval 0 = c₂ := by
    dsimp only [R₀]
    rw [p2_eval_finset_sum]
    have hpos : 0 < d₁ - 1 := by omega
    rw [Finset.sum_eq_single 0]
    · simp [c₂]
    · intro m _ hm0; simp [zero_pow hm0]
    · intro hnot; exact False.elim (hnot (Finset.mem_range.mpr hpos))
  let R₁ : Polynomial K := R₀.comp (X - C c₀)
  have hP₁₀_fac : P₁₀ = (X - C c₀) ^ 2 * R₁ := by
    have hcomp_back : Ptay.comp (X - C c₀) = P₁₀ := by
      dsimp only [Ptay]
      rw [taylor_apply, comp_assoc, add_comp, X_comp, C_comp, sub_add_cancel, comp_X]
    rw [← hcomp_back, hPtay_eq, mul_comp, pow_comp, X_comp]
  have hR₁_ne : R₁ ≠ 0 := fun h => by
    rw [h, mul_zero] at hP₁₀_fac; exact hP₁₀_m.ne_zero hP₁₀_fac
  have hR₁_d : R₁.natDegree = d₁ - 2 := by
    have hsq_m : ((X - C c₀ : Polynomial K) ^ 2).Monic := (monic_X_sub_C c₀).pow 2
    have hsq_d : ((X - C c₀ : Polynomial K) ^ 2).natDegree = 2 := by
      rw [natDegree_pow, natDegree_X_sub_C, mul_one]
    have hmul := natDegree_mul hsq_m.ne_zero hR₁_ne
    rw [← hP₁₀_fac, hP₁₀_d, hsq_d] at hmul
    omega
  have hR₁_m : R₁.Monic := by
    have hsq_m : ((X - C c₀ : Polynomial K) ^ 2).Monic := (monic_X_sub_C c₀).pow 2
    exact Monic.of_mul_monic_left hsq_m (hP₁₀_fac ▸ hP₁₀_m)
  have hR₁_c0 : R₁.eval c₀ ≠ 0 := by
    dsimp only [R₁]
    rw [eval_comp, eval_sub, eval_X, eval_C, sub_self, hR₀_eval0]
    exact hc₂_ne
  have hR₁_no_P' : ∀ x : K, R₁.eval x = 0 → P₁₀.derivative.eval x ≠ 0 := by
    intro x hx hder
    have hPx : P₁₀.eval x = 0 := by rw [hP₁₀_fac, eval_mul, hx, mul_zero]
    dsimp only [P₁₀] at hPx hder
    rw [derivative_sub, derivative_C, sub_zero] at hder
    rw [eval_sub, eval_C, hε₁T₀, sub_eq_zero] at hPx
    have hxc0 := hP₁_uniq x hder hPx
    exact hR₁_c0 (hxc0 ▸ hx)
  have hR₁_sep : R₁.Separable := by
    refine p2_separable_of_no_double_root hR₁_m.ne_zero fun x hx hR'x => ?_
    apply hR₁_no_P' x hx
    rw [hP₁₀_fac, derivative_mul, eval_add, eval_mul, eval_mul, hx, hR'x,
        mul_zero, mul_zero, add_zero]
  obtain ⟨a₀, ha₀_inj, _, ha₀⟩ :=
    p2_separable_distinct_roots R₁ hR₁_m.ne_zero hR₁_d hR₁_sep
  -- Lift `a₀ : Fin (d₁ - 2) → K` to `α_w : Fin (d₁ - 2) → F_w`
  let Q₁_s : Polynomial (PowerSeries K) :=
    P₁.map PowerSeries.C -
      C (PowerSeries.C (ε₁ * T₀) + PowerSeries.C ε₁ * (PowerSeries.X : PowerSeries K))
  have hQ₁_mod : Q₁_s.map (PowerSeries.constantCoeff : PowerSeries K →+* K) = P₁₀ := by
    dsimp only [Q₁_s, P₁₀]
    rw [Polynomial.map_sub, Polynomial.map_C, Polynomial.map_map]
    have hid : (PowerSeries.constantCoeff : PowerSeries K →+* K).comp PowerSeries.C =
        RingHom.id K := by ext c; simp
    rw [hid, Polynomial.map_id]
    simp
  have hAs_ex : ∀ i : Fin (d₁ - 2),
      ∃ A : PowerSeries K, PowerSeries.constantCoeff A = a₀ i ∧ Q₁_s.eval A = 0 := by
    intro i
    apply p2_hensel_powerSeries Q₁_s (a₀ i)
    · rw [hQ₁_mod, hP₁₀_fac, eval_mul, (ha₀ i).1, mul_zero]
    · rw [hQ₁_mod]; exact hR₁_no_P' (a₀ i) (ha₀ i).1
  choose As hAs_const hAs_eval using hAs_ex
  let α_w : Fin (d₁ - 2) → F_w := fun i => φ_s2w (As i)
  have hα_w_inj : Function.Injective α_w := by
    intro i₁ i₂ h
    have hc := congr_arg (fun x : F_w => x.coeff 0) h
    rw [hφ_s2w_c0, hφ_s2w_c0, hAs_const, hAs_const] at hc
    exact ha₀_inj hc
  have hα_w_fix : ∀ i : Fin (d₁ - 2), p2_negRingEquiv (α_w i) = α_w i :=
    fun i => hφ_s2w_fix (As i)
  have hα_w_c0 : ∀ i : Fin (d₁ - 2), (α_w i).coeff 0 ≠ c₀ := by
    intro i h
    rw [hφ_s2w_c0, hAs_const] at h
    exact hR₁_c0 (h ▸ (ha₀ i).1)
  have hQ₁_map_Fw : Q₁_s.map φ_s2w = Φ₁.map ι_Fw := by
    dsimp only [Q₁_s, Φ₁]
    rw [Polynomial.map_sub, Polynomial.map_C, Polynomial.map_map,
        Polynomial.map_sub, Polynomial.map_C, Polynomial.map_map]
    have hc1 : φ_s2w.comp PowerSeries.C = ι_Fw.comp RatFunc.C := by
      apply RingHom.ext; intro c; simp [hφ_s2w_C, hι_Fw_C]
    rw [hc1]
    congr 2
    rw [φ_s2w.map_add, φ_s2w.map_mul, hφ_s2w_C, hφ_s2w_C, hφ_s2w_X,
        ι_Fw.map_mul, hι_Fw_C, hι_Fw_X]
    dsimp only [t_w]
    rw [mul_add, ← HahnSeries.C.map_mul]
  have hα_w_root : ∀ i : Fin (d₁ - 2), (Φ₁.map ι_Fw).eval (α_w i) = 0 := by
    intro i
    rw [← hQ₁_map_Fw, ← p2_map_eval φ_s2w Q₁_s (As i), hAs_eval i, map_zero]
  -- Lift the double root `c₀` via `Y = c₀ + w * V` in `PowerSeries K`
  let Q_dbl : Polynomial (PowerSeries K) :=
    C (PowerSeries.C (- ε₁)) +
      Finset.sum (Finset.range (d₁ - 1)) (fun m =>
        C (PowerSeries.C (Ptay.coeff (m + 2)) *
          (PowerSeries.X : PowerSeries K) ^ m) * X ^ (m + 2))
  have hQdbl_mod : Q_dbl.map (PowerSeries.constantCoeff : PowerSeries K →+* K) =
      C c₂ * X ^ 2 + C (- ε₁) := by
    dsimp only [Q_dbl]
    rw [Polynomial.map_add, Polynomial.map_C, PowerSeries.constantCoeff_C, Polynomial.map_sum]
    have hpos : 0 < d₁ - 1 := by omega
    rw [Finset.sum_eq_single 0]
    · simp [c₂, add_comm]
    · intro m _ hm0
      simp [zero_pow hm0]
    · intro hnot
      exact False.elim (hnot (Finset.mem_range.mpr hpos))
  obtain ⟨v_roots, _, hv_roots⟩ := p2_distinct_roots_ax_pow_add_b
    (m := 2) (by decide) h2K hc₂_ne (neg_ne_zero.mpr hε₁)
  let v₀ : K := v_roots 0
  have hv₀_ne : v₀ ≠ 0 := (hv_roots 0).1
  obtain ⟨Vw, hVw_const, hVw_eval⟩ := p2_hensel_powerSeries Q_dbl v₀
    (by rw [hQdbl_mod, eval_add, eval_mul, eval_C, eval_pow, eval_X, eval_C]; exact (hv_roots 0).2.1)
    (by rw [hQdbl_mod]; exact (hv_roots 0).2.2)
  let γ₁ : F_w := ((PowerSeries.C c₀ + (PowerSeries.X : PowerSeries K) * Vw : PowerSeries K) : F_w)
  let γ₂ : F_w := p2_negRingEquiv γ₁
  have hγ₁_root : (Φ₁.map ι_Fw).eval γ₁ = 0 := by
    -- Compute in `PowerSeries K` first, then map via `ofPowerSeries ℤ K`
    have hInPS : (P₁.map PowerSeries.C).eval
        (PowerSeries.C c₀ + (PowerSeries.X : PowerSeries K) * Vw) -
        (PowerSeries.C (ε₁ * T₀) + PowerSeries.C ε₁ * (PowerSeries.X : PowerSeries K) ^ 2) =
        (PowerSeries.X : PowerSeries K) ^ 2 * Q_dbl.eval Vw := by
      have h1 : (P₁.map PowerSeries.C).eval
          (PowerSeries.C c₀ + (PowerSeries.X : PowerSeries K) * Vw) -
          PowerSeries.C (ε₁ * T₀) =
          (P₁₀.map PowerSeries.C).eval
            ((PowerSeries.X : PowerSeries K) * Vw + PowerSeries.C c₀) := by
        dsimp only [P₁₀]
        rw [Polynomial.map_sub, Polynomial.map_C, eval_sub, eval_C, add_comm]
      have h2 : (P₁₀.map PowerSeries.C).eval
          ((PowerSeries.X : PowerSeries K) * Vw + PowerSeries.C c₀) =
          (Ptay.map PowerSeries.C).eval ((PowerSeries.X : PowerSeries K) * Vw) := by
        dsimp only [Ptay]
        rw [map_taylor, taylor_eval]
      have h3 : (Ptay.map PowerSeries.C).eval ((PowerSeries.X : PowerSeries K) * Vw) =
          (PowerSeries.X : PowerSeries K) ^ 2 *
            Finset.sum (Finset.range (d₁ - 1)) (fun m =>
              PowerSeries.C (Ptay.coeff (m + 2)) *
                (PowerSeries.X : PowerSeries K) ^ m * Vw ^ (m + 2)) := by
        conv_lhs => rw [hPtay_eq]
        rw [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X,
            eval_mul, eval_pow, eval_X, mul_pow]
        dsimp only [R₀]
        rw [Polynomial.map_sum, p2_eval_finset_sum]
        simp only [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X,
          eval_mul, eval_C, eval_pow, eval_X, mul_pow]
        calc
          (PowerSeries.X : PowerSeries K) ^ 2 * Vw ^ 2 *
              Finset.sum (Finset.range (d₁ - 1)) (fun m =>
                PowerSeries.C (Ptay.coeff (m + 2)) *
                  ((PowerSeries.X : PowerSeries K) ^ m * Vw ^ m))
              = (PowerSeries.X : PowerSeries K) ^ 2 *
                  (Vw ^ 2 * Finset.sum (Finset.range (d₁ - 1)) (fun m =>
                    PowerSeries.C (Ptay.coeff (m + 2)) *
                      ((PowerSeries.X : PowerSeries K) ^ m * Vw ^ m))) := by ring
          _ = _ := by
                congr 1
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun m _ => ?_
                rw [pow_add]; ring
      dsimp only [Q_dbl]
      rw [eval_add, eval_C, p2_eval_finset_sum]
      simp only [eval_mul, eval_C, eval_pow, eval_X]
      calc
        (P₁.map PowerSeries.C).eval (PowerSeries.C c₀ + (PowerSeries.X : PowerSeries K) * Vw) -
            (PowerSeries.C (ε₁ * T₀) + PowerSeries.C ε₁ * (PowerSeries.X : PowerSeries K) ^ 2)
            = ((P₁.map PowerSeries.C).eval (PowerSeries.C c₀ + (PowerSeries.X : PowerSeries K) * Vw) -
                PowerSeries.C (ε₁ * T₀)) -
              PowerSeries.C ε₁ * (PowerSeries.X : PowerSeries K) ^ 2 := by ring
        _ = (PowerSeries.X : PowerSeries K) ^ 2 *
              (PowerSeries.C (- ε₁) + Finset.sum (Finset.range (d₁ - 1)) (fun m =>
                PowerSeries.C (Ptay.coeff (m + 2)) *
                  (PowerSeries.X : PowerSeries K) ^ m * Vw ^ (m + 2))) := by
              rw [h1, h2, h3, map_neg]; ring
    rw [hVw_eval, mul_zero] at hInPS
    have hMapPS := congr_arg (HahnSeries.ofPowerSeries ℤ K) hInPS
    rw [(HahnSeries.ofPowerSeries ℤ K).map_zero, (HahnSeries.ofPowerSeries ℤ K).map_sub,
        (HahnSeries.ofPowerSeries ℤ K).map_add, (HahnSeries.ofPowerSeries ℤ K).map_mul,
        HahnSeries.ofPowerSeries_C, HahnSeries.ofPowerSeries_C,
        HahnSeries.ofPowerSeries_X_pow] at hMapPS
    norm_num at hMapPS
    dsimp only [Φ₁]
    rw [Polynomial.map_sub, Polynomial.map_C, Polynomial.map_map, eval_sub, eval_C,
        ι_Fw.map_mul, hι_Fw_C, hι_Fw_X]
    have hc1 : ι_Fw.comp RatFunc.C = (HahnSeries.ofPowerSeries ℤ K).comp PowerSeries.C := by
      apply RingHom.ext; intro c; simp [hι_Fw_C]
    rw [hc1, ← Polynomial.map_map, ← p2_map_eval (HahnSeries.ofPowerSeries ℤ K)]
    dsimp only [t_w]
    rw [mul_add, ← HahnSeries.C.map_mul, HahnSeries.C_apply, HahnSeries.C_apply,
        HahnSeries.single_mul_single, zero_add, mul_one]
    exact hMapPS
  have hΦ₁_σ_fix : (Φ₁.map ι_Fw).map p2_negRingEquiv.toRingHom = Φ₁.map ι_Fw := by
    rw [Polynomial.map_map]
    congr 1
    apply RingHom.ext; intro x
    exact hσ_comm_ι x
  have hγ₂_root : (Φ₁.map ι_Fw).eval γ₂ = 0 := by
    have hm := p2_map_eval p2_negRingEquiv.toRingHom (Φ₁.map ι_Fw) γ₁
    rw [hγ₁_root, map_zero, hΦ₁_σ_fix] at hm
    exact hm.symm
  have hγ₁_c0 : γ₁.coeff 0 = c₀ := by
    dsimp only [γ₁]
    change (((PowerSeries.C c₀ + (PowerSeries.X : PowerSeries K) * Vw : PowerSeries K) : F_w)).coeff
      (0 : ℕ) = c₀
    rw [LaurentSeries.coeff_coe_powerSeries, PowerSeries.coeff_zero_eq_constantCoeff]
    simp
  have hγ₂_c0 : γ₂.coeff 0 = c₀ := by
    dsimp only [γ₂]
    rw [p2_negRingEquiv_coeff, zpow_zero, Units.val_one, one_mul, hγ₁_c0]
  have hγ₁_c1 : γ₁.coeff 1 = v₀ := by
    dsimp only [γ₁]
    change (((PowerSeries.C c₀ + (PowerSeries.X : PowerSeries K) * Vw : PowerSeries K) : F_w)).coeff
      (1 : ℕ) = v₀
    rw [LaurentSeries.coeff_coe_powerSeries, map_add, PowerSeries.coeff_C, if_neg one_ne_zero,
        zero_add, PowerSeries.coeff_one_mul, PowerSeries.coeff_one_X, one_mul,
        PowerSeries.constantCoeff_X, mul_zero, add_zero, hVw_const]
  have hγ₂_c1 : γ₂.coeff 1 = - v₀ := by
    dsimp only [γ₂]
    rw [p2_negRingEquiv_coeff, zpow_one, hγ₁_c1]
    simp
  have hγ_ne : γ₁ ≠ γ₂ := by
    intro hEq
    have hc := congr_arg (fun x : F_w => x.coeff 1) hEq
    rw [hγ₁_c1, hγ₂_c1] at hc
    have h2v : (2 : K) * v₀ = 0 := by
      calc
        (2 : K) * v₀ = v₀ + v₀ := two_mul v₀
        _ = v₀ + (- v₀) := by nth_rw 2 [hc]
        _ = 0 := add_neg_cancel v₀
    exact mul_ne_zero h2K hv₀_ne h2v
  -- Assemble all `d₁` roots `ρ₁ : Fin d₁ → F_w` of `Φ₁`
  have hd₁_split : (d₁ - 2) + 2 = d₁ := by omega
  let e_d₁ : Fin ((d₁ - 2) + 2) ≃ Fin d₁ := finCongr hd₁_split
  let γ_pair : Fin 2 → F_w := fun k => if k = 0 then γ₁ else γ₂
  let ρ₁ : Fin d₁ → F_w := fun i =>
    Sum.elim α_w γ_pair (finSumFinEquiv.symm (e_d₁.symm i))
  let ia : Fin d₁ := e_d₁ (finSumFinEquiv (Sum.inr 0))
  let ib : Fin d₁ := e_d₁ (finSumFinEquiv (Sum.inr 1))
  have hia_ne_ib : ia ≠ ib := by
    intro h
    have h1 := finSumFinEquiv.injective (e_d₁.injective h)
    exact Fin.zero_ne_one (Sum.inr.inj h1)
  have hρ₁_inj : Function.Injective ρ₁ := by
    intro i₁ i₂ hEq
    suffices finSumFinEquiv.symm (e_d₁.symm i₁) = finSumFinEquiv.symm (e_d₁.symm i₂) from
      e_d₁.symm.injective (finSumFinEquiv.symm.injective this)
    dsimp only [ρ₁] at hEq
    rcases h1 : finSumFinEquiv.symm (e_d₁.symm i₁) with m₁ | k₁ <;>
      rcases h2 : finSumFinEquiv.symm (e_d₁.symm i₂) with m₂ | k₂
    · rw [h1, h2] at hEq
      exact congr_arg Sum.inl (hα_w_inj hEq)
    · rw [h1, h2] at hEq
      dsimp only [Sum.elim_inl, Sum.elim_inr, γ_pair] at hEq
      exfalso; apply hα_w_c0 m₁
      have hc := congr_arg (fun x : F_w => x.coeff 0) hEq
      split_ifs at hc <;> [rw [hγ₁_c0] at hc; rw [hγ₂_c0] at hc] <;> exact hc
    · rw [h1, h2] at hEq
      dsimp only [Sum.elim_inl, Sum.elim_inr, γ_pair] at hEq
      exfalso; apply hα_w_c0 m₂
      have hc := congr_arg (fun x : F_w => x.coeff 0) hEq
      split_ifs at hc <;> [rw [hγ₁_c0] at hc; rw [hγ₂_c0] at hc] <;> exact hc.symm
    · rw [h1, h2] at hEq
      dsimp only [Sum.elim_inr, γ_pair] at hEq
      congr 1
      fin_cases k₁ <;> fin_cases k₂
      · rfl
      · exfalso; exact hγ_ne (by simpa using hEq)
      · exfalso; exact hγ_ne (by simpa using hEq.symm)
      · rfl
  have hρ₁_root : ∀ i : Fin d₁, (Φ₁.map ι_Fw).eval (ρ₁ i) = 0 := by
    intro i
    dsimp only [ρ₁]
    rcases finSumFinEquiv.symm (e_d₁.symm i) with m | k
    · exact hα_w_root m
    · dsimp only [Sum.elim_inr, γ_pair]
      split_ifs <;> [exact hγ₁_root; exact hγ₂_root]
  have hρ₁_act : ∀ i : Fin d₁, p2_negRingEquiv (ρ₁ i) = ρ₁ (Equiv.swap ia ib i) := by
    intro i
    dsimp only [ρ₁]
    rcases h : finSumFinEquiv.symm (e_d₁.symm i) with m | k
    · have hi_ne_a : i ≠ ia := by
        intro hEq; subst hEq
        simp [ia] at h
      have hi_ne_b : i ≠ ib := by
        intro hEq; subst hEq
        simp [ib] at h
      rw [Equiv.swap_apply_of_ne_of_ne hi_ne_a hi_ne_b, h]
      exact hα_w_fix m
    · fin_cases k
      · have hi_eq : i = ia := by
          apply e_d₁.symm.injective; apply finSumFinEquiv.symm.injective
          simpa [ia] using h
        subst hi_eq
        rw [Equiv.swap_apply_left]
        simp [ib, γ_pair, γ₂]
      · have hi_eq : i = ib := by
          apply e_d₁.symm.injective; apply finSumFinEquiv.symm.injective
          simpa [ib] using h
        subst hi_eq
        rw [Equiv.swap_apply_right]
        simp [ia, γ_pair, γ₂, p2_negRingEquiv_involution]
  have hΦ₁_Fw_fac : Φ₁.map ι_Fw =
      Finset.prod Finset.univ (fun i : Fin d₁ => X - C (ρ₁ i)) := by
    have hΦ₁_lt : (C (RatFunc.C ε₁ * RatFunc.X) : Polynomial F).natDegree <
        (P₁.map (RatFunc.C : K →+* F)).natDegree := by
      rw [hP₁m.natDegree_map, hP₁d, natDegree_C]; omega
    have hΦ₁_m : Φ₁.Monic := (hP₁m.map _).sub_of_left (degree_lt_degree hΦ₁_lt)
    have hΦ₁_d : Φ₁.natDegree = d₁ := by
      dsimp only [Φ₁]; rw [natDegree_sub_eq_left_of_natDegree_lt hΦ₁_lt, hP₁m.natDegree_map, hP₁d]
    have hmap_m : (Φ₁.map ι_Fw).Monic := hΦ₁_m.map _
    have hmap_d : (Φ₁.map ι_Fw).natDegree = d₁ := by rw [hΦ₁_m.natDegree_map, hΦ₁_d]
    have hfac := p2_eq_C_mul_prod_of_roots (Φ₁.map ι_Fw) hmap_d one_ne_zero hmap_m.leadingCoeff
      hρ₁_inj hρ₁_root
    simpa using hfac
  -- Step 4d: Lift `p2_negRingEquiv` via `SplittingField (Φ₁ * Φ₂)` to `L ≃ₐ[F] L`
  let Ψ : Polynomial F := Φ₁ * Φ₂
  let _ : Algebra F F_w := ι_Fw.toAlgebra
  have hι_alg : algebraMap F F_w = ι_Fw := rfl
  have hΨ_splits_Fw : (Ψ.map (algebraMap F F_w)).Splits := by
    dsimp only [Ψ]
    rw [hι_alg, Polynomial.map_mul, hΦ₁_Fw_fac, hΦ₂_Fw_fac]
    exact (Splits.prod fun _ _ => Splits.X_sub_C _).mul
      (Splits.prod fun _ _ => Splits.X_sub_C _)
  let S := Ψ.SplittingField
  let j_w : S →ₐ[F] F_w := Polynomial.SplittingField.lift Ψ hΨ_splits_Fw
  let j_L : S →ₐ[F] L := Polynomial.SplittingField.lift Ψ (IsAlgClosed.splits _)
  have hjw_inj : Function.Injective j_w := j_w.toRingHom.injective
  have hjL_inj : Function.Injective j_L := j_L.toRingHom.injective
  -- Show `p2_negRingEquiv` preserves `Set.range j_w` on `S`
  have hΨ_ne0 : Ψ ≠ 0 := by
    intro h0
    have hm := congr_arg (Polynomial.map (algebraMap F L)) h0
    rw [Polynomial.map_zero, Polynomial.map_mul, hr₁_fac, hr₂_fac] at hm
    exact mul_ne_zero
      (monic_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)).ne_zero
      (monic_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)).ne_zero hm
  have hΦ₁_splits_S : (Φ₁.map (algebraMap F S)).Splits :=
    (Polynomial.SplittingField.splits Ψ).of_dvd (Polynomial.map_ne_zero hΨ_ne0)
      ((Polynomial.map_dvd_map' _).mpr (dvd_mul_right Φ₁ Φ₂))
  have hΦ₂_splits_S : (Φ₂.map (algebraMap F S)).Splits :=
    (Polynomial.SplittingField.splits Ψ).of_dvd (Polynomial.map_ne_zero hΨ_ne0)
      ((Polynomial.map_dvd_map' _).mpr (dvd_mul_left Φ₂ Φ₁))
  -- Every root in `F_w` lies in `Set.range j_w`
  have hρ₁_in_jw : ∀ i : Fin d₁, ρ₁ i ∈ Set.range j_w := by
    have hmapS : (Φ₁.map (algebraMap F S)).map j_w.toRingHom = Φ₁.map ι_Fw := by
      rw [Polynomial.map_map]
      congr 1; apply RingHom.ext; intro x; exact j_w.commutes x
    have hsp := hΦ₁_splits_S.eq_prod_roots
    intro i
    have hev0 := hρ₁_root i
    rw [← hmapS, hsp, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_multiset_prod,
        Multiset.map_map, eval_mul, eval_C, mul_eq_zero, eval_multiset_prod,
        Multiset.prod_eq_zero_iff] at hev0
    have hlc0 : j_w (Φ₁.map (algebraMap F S)).leadingCoeff ≠ 0 := by
      have hm := congr_arg leadingCoeff hmapS
      rw [leadingCoeff_map_of_injective hjw_inj, hΦ₁_Fw_fac,
          (monic_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)).leadingCoeff] at hm
      exact hm ▸ one_ne_zero
    have hmem0 : (0 : F_w) ∈
        ((Φ₁.map (algebraMap F S)).roots.map
          (fun s : S => ((X - C s : Polynomial S).map j_w.toRingHom).eval (ρ₁ i))) := by
      simpa [Multiset.map_map] using hev0.resolve_left hlc0
    rw [Multiset.mem_map] at hmem0
    rcases hmem0 with ⟨s, _, hs⟩
    simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C,
      eval_sub, eval_X, eval_C, sub_eq_zero] at hs
    exact ⟨s, hs.symm⟩
  have hβ_w_in_jw : ∀ j : Fin d₂, β_w j ∈ Set.range j_w := by
    have hmapS : (Φ₂.map (algebraMap F S)).map j_w.toRingHom = Φ₂.map ι_Fw := by
      rw [Polynomial.map_map]
      congr 1; apply RingHom.ext; intro x; exact j_w.commutes x
    have hsp := hΦ₂_splits_S.eq_prod_roots
    intro j
    have hev0 := hβ_w_root j
    rw [← hmapS, hsp, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_multiset_prod,
        Multiset.map_map, eval_mul, eval_C, mul_eq_zero, eval_multiset_prod,
        Multiset.prod_eq_zero_iff] at hev0
    have hlc0 : j_w (Φ₂.map (algebraMap F S)).leadingCoeff ≠ 0 := by
      have hm := congr_arg leadingCoeff hmapS
      rw [leadingCoeff_map_of_injective hjw_inj, hΦ₂_Fw_fac,
          (monic_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)).leadingCoeff] at hm
      exact hm ▸ one_ne_zero
    have hmem0 : (0 : F_w) ∈
        ((Φ₂.map (algebraMap F S)).roots.map
          (fun s : S => ((X - C s : Polynomial S).map j_w.toRingHom).eval (β_w j))) := by
      simpa [Multiset.map_map] using hev0.resolve_left hlc0
    rw [Multiset.mem_map] at hmem0
    rcases hmem0 with ⟨s, _, hs⟩
    simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C,
      eval_sub, eval_X, eval_C, sub_eq_zero] at hs
    exact ⟨s, hs.symm⟩
  have hRange_inv : ∀ s : S, p2_negRingEquiv (j_w s) ∈ Set.range j_w := by
    let SubS : Subalgebra F S :=
      { carrier := {s : S | p2_negRingEquiv (j_w s) ∈ Set.range j_w}
        mul_mem' := by
          rintro a b ⟨a', ha'⟩ ⟨b', hb'⟩
          exact ⟨a' * b', by rw [map_mul, ha', hb', ← map_mul, ← map_mul]⟩
        one_mem' := ⟨1, by rw [map_one, map_one]⟩, add_mem' := by
          rintro a b ⟨a', ha'⟩ ⟨b', hb'⟩
          exact ⟨a' + b', by rw [map_add, ha', hb', ← map_add, ← map_add]⟩
        zero_mem' := ⟨0, by rw [map_zero, map_zero]⟩
        algebraMap_mem' := fun x =>
          ⟨algebraMap F S x, by rw [j_w.commutes, hι_alg, hσ_comm_ι]⟩ }
    have hRoots_in : (Ψ.rootSet S : Set S) ⊆ SubS := by
      intro s hs
      rw [mem_rootSet] at hs
      have hev : (Ψ.map ι_Fw).eval (j_w s) = 0 := by
        have hmapS : (Ψ.map (algebraMap F S)).map j_w.toRingHom = Ψ.map ι_Fw := by
          rw [Polynomial.map_map]; congr 1; apply RingHom.ext; intro x; exact j_w.commutes x
        rw [← hmapS]
        change ((Ψ.map (algebraMap F S)).map j_w.toRingHom).eval (j_w.toRingHom s) = 0
        rw [← p2_map_eval j_w.toRingHom, eval_map, ← aeval_def, hs.2, map_zero]
      dsimp only [Ψ] at hev
      rw [Polynomial.map_mul, hΦ₁_Fw_fac, hΦ₂_Fw_fac, eval_mul, mul_eq_zero] at hev
      rcases hev with h1 | h2
      · rw [eval_prod, Finset.prod_eq_zero_iff] at h1
        rcases h1 with ⟨i, _, hi⟩
        rw [eval_sub, eval_X, eval_C, sub_eq_zero] at hi
        change p2_negRingEquiv (j_w s) ∈ Set.range j_w
        rw [hi, hρ₁_act i]
        exact hρ₁_in_jw _
      · rw [eval_prod, Finset.prod_eq_zero_iff] at h2
        rcases h2 with ⟨j, _, hj⟩
        rw [eval_sub, eval_X, eval_C, sub_eq_zero] at hj
        change p2_negRingEquiv (j_w s) ∈ Set.range j_w
        rw [hj, hβ_w_fix j]
        exact hβ_w_in_jw j
    have hTop : SubS = ⊤ := by
      rw [eq_top_iff, ← Polynomial.SplittingField.adjoin_rootSet Ψ, Algebra.adjoin_le_iff]
      exact hRoots_in
    intro s
    have : s ∈ SubS := hTop.symm ▸ Algebra.mem_top
    exact this
  choose τ_fun hτ_fun using hRange_inv
  have hτ_inv : ∀ s : S, τ_fun (τ_fun s) = s := by
    intro s
    apply hjw_inj
    rw [hτ_fun, hτ_fun, p2_negRingEquiv_involution]
  let τ_S : S ≃ₐ[F] S :=
    { toFun := τ_fun
      invFun := τ_fun
      left_inv := hτ_inv
      right_inv := hτ_inv
      map_mul' := fun x y => hjw_inj (by rw [hτ_fun, map_mul, map_mul, map_mul, hτ_fun, hτ_fun])
      map_add' := fun x y => hjw_inj (by rw [hτ_fun, map_add, map_add, map_add, hτ_fun, hτ_fun])
      commutes' := fun x => hjw_inj (by rw [hτ_fun, j_w.commutes, hι_alg, hσ_comm_ι]) }
  -- Transport `τ_S` along `j_L : S →ₐ[F] L` and lift via `AlgEquiv.liftNormal L`
  let E_L : IntermediateField F L := j_L.fieldRange
  let e_L : S ≃ₐ[F] E_L := AlgEquiv.ofInjectiveField j_L
  let τ_EL : E_L ≃ₐ[F] E_L := e_L.symm.trans (τ_S.trans e_L)
  have hNormFL : Normal F L := IsAlgClosure.normal F L
  let φ : L ≃ₐ[F] L := τ_EL.liftNormal L
  have hφ_jL : ∀ s : S, φ (j_L s) = j_L (τ_S s) := by
    intro s
    have h1 : j_L s = algebraMap E_L L (e_L s) := rfl
    rw [h1, AlgEquiv.liftNormal_commutes]
    change (e_L (τ_S (e_L.symm (e_L s))) : L) = j_L (τ_S s)
    rw [AlgEquiv.symm_apply_apply]
    rfl
  -- Match `ρ₁` in `F_w` -> `s₁` in `S` -> `r₁` in `L`
  choose s₁ hs₁ using hρ₁_in_jw
  choose s₂ hs₂ using hβ_w_in_jw
  have hs₁_inj : Function.Injective s₁ := fun i₁ i₂ h =>
    hρ₁_inj (by rw [← hs₁ i₁, ← hs₁ i₂, h])
  have hs₂_inj : Function.Injective s₂ := fun j₁ j₂ h =>
    hβ_w_inj (by rw [← hs₂ j₁, ← hs₂ j₂, h])
  -- Each `j_L (s₁ i)` is a root of `Φ₁` in `L`, hence equals `r₁ (π₁ i)` for a bijection `π₁`
  have hjL_s₁_mem : ∀ i : Fin d₁, ∃ i' : Fin d₁, j_L (s₁ i) = r₁ i' := by
    intro i
    have hs₁_root : (Φ₁.map (algebraMap F S)).eval (s₁ i) = 0 := by
      apply j_w.toRingHom.injective
      rw [map_zero, p2_map_eval j_w.toRingHom, Polynomial.map_map]
      have hcomp : j_w.toRingHom.comp (algebraMap F S) = ι_Fw := by
        apply RingHom.ext; intro x; exact j_w.commutes x
      rw [hcomp]
      change (Φ₁.map ι_Fw).eval (j_w (s₁ i)) = 0
      rw [hs₁ i]
      exact hρ₁_root i
    have hjL_root : (Φ₁.map (algebraMap F L)).eval (j_L (s₁ i)) = 0 := by
      have hcomp : j_L.toRingHom.comp (algebraMap F S) = algebraMap F L := by
        apply RingHom.ext; intro x; exact j_L.commutes x
      rw [← hcomp, ← Polynomial.map_map]
      change ((Φ₁.map (algebraMap F S)).map j_L.toRingHom).eval (j_L.toRingHom (s₁ i)) = 0
      rw [← p2_map_eval j_L.toRingHom, hs₁_root, map_zero]
    rw [hr₁_fac, eval_prod, Finset.prod_eq_zero_iff] at hjL_root
    rcases hjL_root with ⟨i', _, hi'⟩
    rw [eval_sub, eval_X, eval_C, sub_eq_zero] at hi'
    exact ⟨i', hi'⟩
  choose π₁_fun hπ₁_fun using hjL_s₁_mem
  have hπ₁_inj : Function.Injective π₁_fun := fun i₁ i₂ h =>
    hs₁_inj (hjL_inj (by rw [hπ₁_fun, hπ₁_fun, h]))
  let π₁ : Equiv.Perm (Fin d₁) := Equiv.ofBijective π₁_fun (Finite.injective_iff_bijective.mp hπ₁_inj)
  have hjL_s₂_mem : ∀ j : Fin d₂, ∃ j' : Fin d₂, j_L (s₂ j) = r₂ j' := by
    intro j
    have hs₂_root : (Φ₂.map (algebraMap F S)).eval (s₂ j) = 0 := by
      apply j_w.toRingHom.injective
      rw [map_zero, p2_map_eval j_w.toRingHom, Polynomial.map_map]
      have hcomp : j_w.toRingHom.comp (algebraMap F S) = ι_Fw := by
        apply RingHom.ext; intro x; exact j_w.commutes x
      rw [hcomp]
      change (Φ₂.map ι_Fw).eval (j_w (s₂ j)) = 0
      rw [hs₂ j]
      exact hβ_w_root j
    have hjL_root : (Φ₂.map (algebraMap F L)).eval (j_L (s₂ j)) = 0 := by
      have hcomp : j_L.toRingHom.comp (algebraMap F S) = algebraMap F L := by
        apply RingHom.ext; intro x; exact j_L.commutes x
      rw [← hcomp, ← Polynomial.map_map]
      change ((Φ₂.map (algebraMap F S)).map j_L.toRingHom).eval (j_L.toRingHom (s₂ j)) = 0
      rw [← p2_map_eval j_L.toRingHom, hs₂_root, map_zero]
    rw [hr₂_fac, eval_prod, Finset.prod_eq_zero_iff] at hjL_root
    rcases hjL_root with ⟨j', _, hj'⟩
    rw [eval_sub, eval_X, eval_C, sub_eq_zero] at hj'
    exact ⟨j', hj'⟩
  choose π₂_fun hπ₂_fun using hjL_s₂_mem
  have hπ₂_inj : Function.Injective π₂_fun := fun j₁ j₂ h =>
    hs₂_inj (hjL_inj (by rw [hπ₂_fun, hπ₂_fun, h]))
  let π₂ : Equiv.Perm (Fin d₂) := Equiv.ofBijective π₂_fun (Finite.injective_iff_bijective.mp hπ₂_inj)
  refine ⟨π₁ ia, π₁ ib, φ, fun h => hia_ne_ib (π₁.injective h), ?_, ?_⟩
  · intro i'
    obtain ⟨i, rfl⟩ : ∃ i, π₁ i = i' := π₁.surjective i'
    have hri : r₁ (π₁ i) = j_L (s₁ i) := (hπ₁_fun i).symm
    have hτ_s₁ : τ_S (s₁ i) = s₁ (Equiv.swap ia ib i) := by
      apply hjw_inj
      change j_w (τ_fun (s₁ i)) = j_w (s₁ (Equiv.swap ia ib i))
      rw [hτ_fun, hs₁ i, hs₁ (Equiv.swap ia ib i), hρ₁_act i]
    rw [hri, hφ_jL, hτ_s₁, hπ₁_fun]
    congr 1
    exact p2_perm_apply_swap π₁ ia ib i
  · intro j'
    obtain ⟨j, rfl⟩ : ∃ j, π₂ j = j' := π₂.surjective j'
    have hrj : r₂ (π₂ j) = j_L (s₂ j) := (hπ₂_fun j).symm
    have hτ_s₂ : τ_S (s₂ j) = s₂ j := by
      apply hjw_inj
      change j_w (τ_fun (s₂ j)) = j_w (s₂ j)
      rw [hτ_fun, hs₂ j, hβ_w_fix j]
    rw [hrj, hφ_jL, hτ_s₂, hπ₂_fun]

set_option maxHeartbeats 800000 in
/-- Blueprint Lemma 6 + Exported Track 2 Theorem:
Existence of a collision-free pencil `G + H = f` with full geometric Galois group
`S_n × S_{n-1}` acting transitively on all `n! * (n-1)!` ordered root tuples. -/
theorem exists_good_pencil_with_full_galois
    (n : ℕ) (hn : 3 ≤ n)
    (q : ℕ) [Fact q.Prime]
    (hq : max n ((4 * n - 7) * (4 * n - 4)) < q)
    (f : Polynomial (ZMod q)) (hf_monic : f.Monic) (hf_deg : f.natDegree = n) :
    ∃ (G H : Polynomial (ZMod q)) (BadGH : Finset (ZMod q)),
      G.Monic ∧ G.natDegree = n ∧
      H.Monic ∧ H.natDegree = n - 1 ∧
      G + H = f ∧
      BadGH.card ≤ 2 * n - 3 ∧
      (∀ t : ZMod q, t ∉ BadGH →
        (G - Polynomial.C t).Separable ∧ (H + Polynomial.C t).Separable) ∧
      TransitiveRootTuple n q G H := by
  classical
  let K := AlgebraicClosure (ZMod q)
  let F := RatFunc K
  let L := AlgebraicClosure F
  obtain ⟨G, H, BadGH, hGm, hGd, hHm, hHd, hGH, hBad_card, hBad_sep,
          hG'_sep, hG'_deg, hH'_sep, hH'_deg, hG_inj, hH_inj, hGH_disj⟩ :=
    p2_exists_good_pencil n hn q hq f hf_monic hf_deg
  refine ⟨G, H, BadGH, hGm, hGd, hHm, hHd, hGH, hBad_card, hBad_sep, ?_⟩
  let GK : Polynomial K := G.map (algebraMap (ZMod q) K)
  let HK : Polynomial K := H.map (algebraMap (ZMod q) K)
  have hGKm : GK.Monic := hGm.map _
  have hGKd : GK.natDegree = n := by rw [hGm.natDegree_map, hGd]
  have hHKm : HK.Monic := hHm.map _
  have hHKd : HK.natDegree = n - 1 := by rw [hHm.natDegree_map, hHd]
  have hn_lt_q : n < q := (le_max_left _ _).trans_lt hq
  have hnK : (n : K) ≠ 0 := p2_natCast_ne_zero (by omega) hn_lt_q
  have hn1K : ((n - 1 : ℕ) : K) ≠ 0 := p2_natCast_ne_zero (by omega) (by omega)
  have h2K : (2 : K) ≠ 0 := by
    simpa using (p2_natCast_ne_zero (R := K) (q := q) (m := 2) (by decide) (by omega))
  -- Apply Lemma 3 (2-transitivity) to `G(Y) - T` (`ε = 1`) and `H(Y) + T` (`ε = -1`)
  obtain ⟨rG, hrG_inj, hrG_fac, hrG_2trans⟩ :=
    p2_pencil_two_transitive (d := n) (by omega) hnK GK hGKm hGKd hG'_sep hG_inj
      (1 : K) one_ne_zero
  obtain ⟨rH, hrH_inj, hrH_fac, hrH_2trans⟩ :=
    p2_pencil_two_transitive (d := n - 1) (by omega) hn1K HK hHKm hHKd hH'_sep hH_inj
      (-1 : K) (neg_ne_zero.mpr one_ne_zero)
  have hpencilG : pencilSubT G = GK.map RatFunc.C - C (RatFunc.C (1 : K) * RatFunc.X) := by
    simp [pencilSubT, GK, K]
  have hpencilH : pencilAddT H = HK.map RatFunc.C - C (RatFunc.C (-1 : K) * RatFunc.X) := by
    simp [pencilAddT, HK, K, sub_neg_eq_add]
  -- Pick one critical point `cG` of `GK` (`deg GK' = n - 1 ≥ 2`) and `cH` of `HK` (`deg HK' = n - 2 ≥ 1`)
  have hG'_deg' : GK.derivative.natDegree = n - 1 := hG'_deg
  have hH'_deg' : HK.derivative.natDegree = n - 2 := hH'_deg
  obtain ⟨cG, hcG⟩ := IsAlgClosed.exists_root GK.derivative
    (degree_ne_of_natDegree_ne (by rw [hG'_deg']; change n - 1 ≠ 0; omega))
  rw [IsRoot.def] at hcG
  have hcG_der2 : GK.derivative.derivative.eval cG ≠ 0 := by
    intro h0
    rcases hG'_sep with ⟨u₁, u₂, hu12⟩
    have h10 := congr_arg (Polynomial.eval cG) hu12
    rw [eval_add, eval_mul, eval_mul, hcG, h0, mul_zero, mul_zero, add_zero, eval_one] at h10
    exact one_ne_zero h10.symm
  obtain ⟨cH, hcH⟩ := IsAlgClosed.exists_root HK.derivative
    (degree_ne_of_natDegree_ne (by rw [hH'_deg']; change n - 2 ≠ 0; omega))
  rw [IsRoot.def] at hcH
  have hcH_der2 : HK.derivative.derivative.eval cH ≠ 0 := by
    intro h0
    rcases hH'_sep with ⟨u₁, u₂, hu12⟩
    have h10 := congr_arg (Polynomial.eval cH) hu12
    rw [eval_add, eval_mul, eval_mul, hcH, h0, mul_zero, mul_zero, add_zero, eval_one] at h10
    exact one_ne_zero h10.symm
  -- Apply Lemma 4 in both directions to get `(swap aG bG, 1)` and `(1, swap aH bH)`
  obtain ⟨aG, bG, φ_swapG, habG, hφG_onG, hφG_onH⟩ :=
    p2_exists_independent_swap h2K (d₁ := n) (d₂ := n - 1) (by omega) (by omega)
      GK HK hGKm hGKd hHKm hHKd 1 (-1) one_ne_zero (neg_ne_zero.mpr one_ne_zero)
      rG hrG_inj hrG_fac rH hrH_inj hrH_fac cG hcG hcG_der2
      (fun c hc hev => hG_inj c cG hc hcG hev)
      (fun c hc hev => by
        have h1 : HK.eval c = - GK.eval cG := by
          rw [inv_one, one_mul, neg_one_mul] at hev; exact hev
        exact hGH_disj cG c hcG hc (by change GK.eval cG = - HK.eval c; rw [h1, neg_neg]))
  obtain ⟨aH, bH, φ_swapH, habH, hφH_onH, hφH_onG⟩ :=
    p2_exists_independent_swap h2K (d₁ := n - 1) (d₂ := n) (by omega) (by omega)
      HK GK hHKm hHKd hGKm hGKd (-1) 1 (neg_ne_zero.mpr one_ne_zero) one_ne_zero
      rH hrH_inj hrH_fac rG hrG_inj hrG_fac cH hcH hcH_der2
      (fun c hc hev => hH_inj c cH hc hcH hev)
      (fun c hc hev => by
        have h1 : GK.eval c = - HK.eval cH := by
          rw [one_mul, inv_neg, inv_one, neg_one_mul] at hev; exact hev
        exact hGH_disj c cH hc hcH h1)
  -- Build the permutation action homomorphism `Gal(L/F) →* Perm (Fin n) × Perm (Fin (n - 1))`
  have hPermG_ex : ∀ φ : L ≃ₐ[F] L, ∃ σ : Equiv.Perm (Fin n), ∀ i : Fin n, φ (rG i) = rG (σ i) := by
    intro φ
    have hmem : ∀ i : Fin n, ∃ i' : Fin n, φ (rG i) = rG i' := by
      intro i
      have hm := congr_arg (Polynomial.map φ.toRingHom) hrG_fac
      have hfix : ((GK.map RatFunc.C - C (RatFunc.C (1 : K) * RatFunc.X)).map
          (algebraMap F L)).map φ.toRingHom =
          (GK.map RatFunc.C - C (RatFunc.C (1 : K) * RatFunc.X)).map (algebraMap F L) := by
        rw [Polynomial.map_map]; congr 1; ext x; exact φ.commutes x
      rw [hfix, Polynomial.map_prod] at hm
      have hev : ((GK.map RatFunc.C - C (RatFunc.C (1 : K) * RatFunc.X)).map
          (algebraMap F L)).eval (φ (rG i)) = 0 := by
        rw [hm, eval_prod]
        exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
      rw [hrG_fac, eval_prod, Finset.prod_eq_zero_iff] at hev
      rcases hev with ⟨i', _, hi'⟩
      rw [eval_sub, eval_X, eval_C, sub_eq_zero] at hi'
      exact ⟨i', hi'⟩
    choose f hf using hmem
    have hfinj : Function.Injective f := fun i₁ i₂ h =>
      hrG_inj (φ.injective (by rw [hf, hf, h]))
    exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hfinj), hf⟩
  have hPermH_ex : ∀ φ : L ≃ₐ[F] L,
      ∃ τ : Equiv.Perm (Fin (n - 1)), ∀ j : Fin (n - 1), φ (rH j) = rH (τ j) := by
    intro φ
    have hmem : ∀ j : Fin (n - 1), ∃ j' : Fin (n - 1), φ (rH j) = rH j' := by
      intro j
      have hm := congr_arg (Polynomial.map φ.toRingHom) hrH_fac
      have hfix : ((HK.map RatFunc.C - C (RatFunc.C (-1 : K) * RatFunc.X)).map
          (algebraMap F L)).map φ.toRingHom =
          (HK.map RatFunc.C - C (RatFunc.C (-1 : K) * RatFunc.X)).map (algebraMap F L) := by
        rw [Polynomial.map_map]; congr 1; ext x; exact φ.commutes x
      rw [hfix, Polynomial.map_prod] at hm
      have hev : ((HK.map RatFunc.C - C (RatFunc.C (-1 : K) * RatFunc.X)).map
          (algebraMap F L)).eval (φ (rH j)) = 0 := by
        rw [hm, eval_prod]
        exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp)
      rw [hrH_fac, eval_prod, Finset.prod_eq_zero_iff] at hev
      rcases hev with ⟨j', _, hj'⟩
      rw [eval_sub, eval_X, eval_C, sub_eq_zero] at hj'
      exact ⟨j', hj'⟩
    choose f hf using hmem
    have hfinj : Function.Injective f := fun j₁ j₂ h =>
      hrH_inj (φ.injective (by rw [hf, hf, h]))
    exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hfinj), hf⟩
  choose actG hactG using hPermG_ex
  choose actH hactH using hPermH_ex
  -- Define the realized subgroup `Γ ≤ Perm (Fin n) × Perm (Fin (n - 1))`
  let Realized : Equiv.Perm (Fin n) × Equiv.Perm (Fin (n - 1)) → Prop := fun p =>
    ∃ φ : L ≃ₐ[F] L, (∀ i : Fin n, φ (rG i) = rG (p.1 i)) ∧
                     (∀ j : Fin (n - 1), φ (rH j) = rH (p.2 j))
  let Γ : Subgroup (Equiv.Perm (Fin n) × Equiv.Perm (Fin (n - 1))) :=
    { carrier := {p | Realized p}
      one_mem' := ⟨1, fun _ => rfl, fun _ => rfl⟩
      mul_mem' := by
        rintro p₁ p₂ ⟨φ₁, hG₁, hH₁⟩ ⟨φ₂, hG₂, hH₂⟩
        refine ⟨φ₁ * φ₂, fun i => ?_, fun j => ?_⟩
        · change φ₁ (φ₂ (rG i)) = rG (p₁.1 (p₂.1 i))
          rw [hG₂, hG₁]
        · change φ₁ (φ₂ (rH j)) = rH (p₁.2 (p₂.2 j))
          rw [hH₂, hH₁]
      inv_mem' := by
        rintro p ⟨φ, hG, hH⟩
        refine ⟨φ⁻¹, fun i => ?_, fun j => ?_⟩
        · apply φ.injective
          change φ (φ.symm (rG i)) = φ (rG (p.1⁻¹ i))
          rw [AlgEquiv.apply_symm_apply, hG, p2_perm_apply_inv_self]
        · apply φ.injective
          change φ (φ.symm (rH j)) = φ (rH (p.2⁻¹ j))
          rw [AlgEquiv.apply_symm_apply, hH, p2_perm_apply_inv_self] }
  have hSwapG_mem : (Equiv.swap aG bG, (1 : Equiv.Perm (Fin (n - 1)))) ∈ Γ :=
    ⟨φ_swapG, hφG_onG, hφG_onH⟩
  have hSwapH_mem : ((1 : Equiv.Perm (Fin n)), Equiv.swap aH bH) ∈ Γ :=
    ⟨φ_swapH, hφH_onG, hφH_onH⟩
  -- Every `(swap x y, 1)` lies in `Γ` by conjugating `(swap aG bG, 1)` using 2-transitivity on `rG`
  have hAllSwapsG : ∀ x y : Fin n, (Equiv.swap x y, (1 : Equiv.Perm (Fin (n - 1)))) ∈ Γ := by
    intro x y
    rcases eq_or_ne x y with rfl | hxy
    · rw [Equiv.swap_self]; exact Γ.one_mem
    · obtain ⟨φ₀, hφ₀a, hφ₀b⟩ := hrG_2trans aG bG x y habG hxy
      let g : Equiv.Perm (Fin n) × Equiv.Perm (Fin (n - 1)) := (actG φ₀, actH φ₀)
      have hg_mem : g ∈ Γ := ⟨φ₀, hactG φ₀, hactH φ₀⟩
      have hga : actG φ₀ aG = x := hrG_inj ((hactG φ₀ aG).symm.trans hφ₀a)
      have hgb : actG φ₀ bG = y := hrG_inj ((hactG φ₀ bG).symm.trans hφ₀b)
      have hconj_mem : g * (Equiv.swap aG bG, 1) * g⁻¹ ∈ Γ :=
        Γ.mul_mem (Γ.mul_mem hg_mem hSwapG_mem) (Γ.inv_mem hg_mem)
      have hconj_eq : g * (Equiv.swap aG bG, (1 : Equiv.Perm (Fin (n - 1)))) * g⁻¹ =
          (Equiv.swap x y, 1) := by
        ext1
        · dsimp only [g, Prod.fst_mul, Prod.fst_inv]
          rw [← hga, ← hgb]
          ext i
          simp only [Equiv.Perm.mul_apply]
          rw [p2_perm_apply_swap, p2_perm_apply_inv_self]
        · dsimp only [g, Prod.snd_mul, Prod.snd_inv]
          simp
      rwa [hconj_eq] at hconj_mem
  have hAllSwapsH : ∀ x y : Fin (n - 1),
      ((1 : Equiv.Perm (Fin n)), Equiv.swap x y) ∈ Γ := by
    intro x y
    rcases eq_or_ne x y with rfl | hxy
    · rw [Equiv.swap_self]; exact Γ.one_mem
    · obtain ⟨φ₀, hφ₀a, hφ₀b⟩ := hrH_2trans aH bH x y habH hxy
      let g : Equiv.Perm (Fin n) × Equiv.Perm (Fin (n - 1)) := (actG φ₀, actH φ₀)
      have hg_mem : g ∈ Γ := ⟨φ₀, hactG φ₀, hactH φ₀⟩
      have hga : actH φ₀ aH = x := hrH_inj ((hactH φ₀ aH).symm.trans hφ₀a)
      have hgb : actH φ₀ bH = y := hrH_inj ((hactH φ₀ bH).symm.trans hφ₀b)
      have hconj_mem : g * (1, Equiv.swap aH bH) * g⁻¹ ∈ Γ :=
        Γ.mul_mem (Γ.mul_mem hg_mem hSwapH_mem) (Γ.inv_mem hg_mem)
      have hconj_eq : g * ((1 : Equiv.Perm (Fin n)), Equiv.swap aH bH) * g⁻¹ =
          (1, Equiv.swap x y) := by
        ext1
        · dsimp only [g, Prod.fst_mul, Prod.fst_inv]
          simp
        · dsimp only [g, Prod.snd_mul, Prod.snd_inv]
          rw [← hga, ← hgb]
          ext j
          simp only [Equiv.Perm.mul_apply]
          rw [p2_perm_apply_swap, p2_perm_apply_inv_self]
      rwa [hconj_eq] at hconj_mem
  have hAllG : ∀ σ : Equiv.Perm (Fin n), (σ, (1 : Equiv.Perm (Fin (n - 1)))) ∈ Γ := by
    intro σ
    have hcl : σ ∈ Subgroup.closure {π : Equiv.Perm (Fin n) | π.IsSwap} :=
      mem_closure_isSwap'.mpr (Set.toFinite _)
    refine Subgroup.closure_induction (fun π hπ => ?_) Γ.one_mem
      (fun π₁ π₂ _ _ h₁ h₂ => ?_) (fun π _ hπ => ?_) hcl
    · rcases hπ with ⟨x, y, _, rfl⟩
      exact hAllSwapsG x y
    · simpa using Γ.mul_mem h₁ h₂
    · simpa using Γ.inv_mem hπ
  have hAllH : ∀ τ : Equiv.Perm (Fin (n - 1)), ((1 : Equiv.Perm (Fin n)), τ) ∈ Γ := by
    intro τ
    have hcl : τ ∈ Subgroup.closure {π : Equiv.Perm (Fin (n - 1)) | π.IsSwap} :=
      mem_closure_isSwap'.mpr (Set.toFinite _)
    refine Subgroup.closure_induction (fun π hπ => ?_) Γ.one_mem
      (fun π₁ π₂ _ _ h₁ h₂ => ?_) (fun π _ hπ => ?_) hcl
    · rcases hπ with ⟨x, y, _, rfl⟩
      exact hAllSwapsH x y
    · simpa using Γ.mul_mem h₁ h₂
    · simpa using Γ.inv_mem hπ
  refine ⟨rG, rH, hrG_inj, hrH_inj, hpencilG.symm ▸ hrG_fac, hpencilH.symm ▸ hrH_fac,
          fun σ τ => ?_⟩
  have hmem : (σ, τ) ∈ Γ := by
    have hmul := Γ.mul_mem (hAllG σ) (hAllH τ)
    simpa using hmul
  exact hmem

end BenderTrack2
