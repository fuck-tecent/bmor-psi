import Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4.PrimeToSmoothTypeIINonCop

open scoped BigOperators

namespace Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4

/-!
# Prime-to-Smooth Type II Assembly

Combines the Gaussian factorization, sub-box boundary decomposition, coprime L2
equidistribution, and non-coprime congruence bounds into the complete Type II
comparison estimate between `boxPrimeCount` and `boxRoughSeqPiecewise`.
-/

/-- Absolute discrepancy between `setPairCount` and its coprime main term. -/
noncomputable def pairErr (A₁ A₂ : Finset ℕ) (m u : ℕ) : ℝ :=
  |(setPairCount A₁ A₂ m u : ℝ) -
    ((coprimeCard A₁ m : ℝ) * (coprimeCard A₂ m : ℝ)) / (Nat.totient m : ℝ)|

/-- Non-coprime congruence pair count on sub-box `(j1, j2)`. -/
noncomputable def subBoxNonCopCount (X z₀ H q lam₂ j₁ j₂ : ℕ) : ℕ := by
  letI := Classical.propDecidable
  exact ((subRoughs X z₀ H j₁ ×ˢ subRoughs X z₀ H j₂).filter (fun bb =>
    ¬(Nat.Coprime bb.1 (2 * q) ∧ Nat.Coprime bb.2 (2 * q)) ∧
    ((2 * q : ℕ) : ℤ) ∣ ((bb.2 : ℤ) ^ 2 - (lam₂ : ℤ) * (bb.1 : ℤ) ^ 2))).card

lemma subBoxNonCopCount_eq_sum (X z₀ H q lam₂ j₁ j₂ : ℕ) :
    (subBoxNonCopCount X z₀ H q lam₂ j₁ j₂ : ℝ) =
      ∑ b₁ ∈ subRoughs X z₀ H j₁, ∑ b₂ ∈ subRoughs X z₀ H j₂,
        if ¬(Nat.Coprime b₁ (2 * q) ∧ Nat.Coprime b₂ (2 * q)) ∧
           ((2 * q : ℕ) : ℤ) ∣ ((b₂ : ℤ) ^ 2 - (lam₂ : ℤ) * (b₁ : ℤ) ^ 2)
        then (1 : ℝ) else 0 := by
  classical
  unfold subBoxNonCopCount
  rw [Finset.card_filter, Nat.cast_sum, Finset.sum_product]
  apply Finset.sum_congr rfl; intro b₁ _
  apply Finset.sum_congr rfl; intro b₂ _
  split_ifs <;> simp

/-- Summing `subBoxNonCopCount` over all sub-boxes `(j1, j2)` equals `boxNonCopCongCount`
    when `Coprime lam2 q` and `3 ≤ z0`. -/
lemma sum_subBoxNonCopCount_eq {X z₀ H q lam₂ : ℕ}
    (hX : 100000 ≤ X) (hz₀ : 3 ≤ z₀) (hH : 1 ≤ H) (hcop : Nat.Coprime lam₂ q) :
    (∑ j₁ ∈ Finset.range H, ∑ j₂ ∈ Finset.range H,
      (subBoxNonCopCount X z₀ H q lam₂ j₁ j₂ : ℝ)) =
      (boxNonCopCongCount X z₀ q lam₂ : ℝ) := by
  rw [boxNonCopCongCount_eq_sum]
  simp_rw [subBoxNonCopCount_eq_sum]
  have hU := biUnion_subRoughs_eq (X := X) (z₀ := z₀) (H := H) hX hH
  have hD := subRoughs_pairwiseDisjoint X z₀ H
  conv_rhs => rw [← hU]
  rw [Finset.sum_biUnion (fun a ha b hb hab => hD ha hb hab)]
  apply Finset.sum_congr rfl; intro j₁ hj₁
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro b₁ hb₁
  rw [Finset.sum_biUnion (fun a ha b hb hab => hD ha hb hab)]
  apply Finset.sum_congr rfl; intro j₂ hj₂
  apply Finset.sum_congr rfl; intro b₂ hb₂
  have hb₁_box : b₁ ∈ boxRoughs X z₀ := by
    rw [← hU]; exact Finset.mem_biUnion.mpr ⟨j₁, hj₁, hb₁⟩
  have hb₂_box : b₂ ∈ boxRoughs X z₀ := by
    rw [← hU]; exact Finset.mem_biUnion.mpr ⟨j₂, hj₂, hb₂⟩
  have hodd1 : Odd b₁ := odd_of_mem_boxRoughs hz₀ hb₁_box
  have hodd2 : Odd b₂ := odd_of_mem_boxRoughs hz₀ hb₂_box
  by_cases hdvd : ((2 * q : ℕ) : ℤ) ∣ ((b₂ : ℤ) ^ 2 - (lam₂ : ℤ) * (b₁ : ℤ) ^ 2)
  · have hiff := coprime_iff_of_cong2 hodd1 hodd2 hcop hdvd
    by_cases hc1 : Nat.Coprime b₁ (2 * q)
    · have hc2 : Nat.Coprime b₂ (2 * q) := hiff.mp hc1
      simp [hc1, hc2]
    · simp [hc1]
  · rw [if_neg (fun h => hdvd h.2), if_neg (fun h => hdvd h.2)]

/-- Cardinality of `subRoughs X z0 H j` is at most `(boxP2 - (boxP1 - 1)) / H + 1`. -/
lemma card_subRoughs_le {X z₀ H j : ℕ} (hH : 1 ≤ H) :
    (subRoughs X z₀ H j).card ≤ (boxP2 X - (boxP1 X - 1)) / H + 1 := by
  have hsub : subRoughs X z₀ H j ⊆ Finset.Icc (subLeft X H j + 1) (subRight X H j) := by
    intro b hb
    unfold subRoughs roughInterval at hb
    exact (Finset.mem_filter.mp hb).1
  have hcard_le : (Finset.Icc (subLeft X H j + 1) (subRight X H j)).card ≤
      subRight X H j - subLeft X H j := by
    rw [Nat.card_Icc]; omega
  exact le_trans (Finset.card_le_card hsub) (le_trans hcard_le (subRight_sub_subLeft_le hH))

/-- Helper: bound the coprime signed combination of `setPairCount` over `sqRoots (2*q) lam2`. -/
lemma abs_subBoxCongSum_coprime_part_le {X z₀ H q lam₂ j₁ j₂ : ℕ}
    (hX : 100000 ≤ X) (hz₀ : 3 ≤ z₀) (hz_le : z₀ ≤ boxP1 X) (hH : 1 ≤ H) (hq : 1 ≤ q) :
    let P₁ := subPrimes X H j₁
    let P₂ := subPrimes X H j₂
    let R₁ := subRoughs X z₀ H j₁
    let R₂ := subRoughs X z₀ H j₂
    let w₁ := piecewiseWeight X z₀ H j₁
    let w₂ := piecewiseWeight X z₀ H j₂
    let W := (boxP2 X - (boxP1 X - 1)) / H + 1
    |∑ u ∈ sqRoots (2 * q) lam₂,
      ((setPairCount P₁ P₂ (2 * q) u : ℝ) - w₁ * (setPairCount R₁ P₂ (2 * q) u : ℝ) -
       w₂ * (setPairCount P₁ R₂ (2 * q) u : ℝ) + w₁ * w₂ * (setPairCount R₁ R₂ (2 * q) u : ℝ))| ≤
      (2 * ((Nat.divisors (2 * q)).card : ℝ) / (Nat.totient (2 * q) : ℝ)) *
        ((Nat.log 2 (2 * q) : ℝ) * ((W : ℝ) / (z₀ : ℝ) + 2)) ^ 2 +
      ∑ u ∈ sqRoots (2 * q) lam₂,
        (pairErr P₁ P₂ (2 * q) u + pairErr R₁ P₂ (2 * q) u +
         pairErr P₁ R₂ (2 * q) u + pairErr R₁ R₂ (2 * q) u) := by
  dsimp only
  set P₁ := subPrimes X H j₁
  set P₂ := subPrimes X H j₂
  set R₁ := subRoughs X z₀ H j₁
  set R₂ := subRoughs X z₀ H j₂
  set w₁ := piecewiseWeight X z₀ H j₁
  set w₂ := piecewiseWeight X z₀ H j₂
  set W := (boxP2 X - (boxP1 X - 1)) / H + 1
  set m := 2 * q
  have hm : 1 ≤ m := by omega
  have hphi_pos : (0 : ℝ) < (Nat.totient m : ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr (by omega : 0 < m)
  have hw₁_nn : 0 ≤ w₁ := piecewiseWeight_nonneg X z₀ H j₁
  have hw₁_le : w₁ ≤ 1 := piecewiseWeight_le_one hX hz_le
  have hw₂_nn : 0 ≤ w₂ := piecewiseWeight_nonneg X z₀ H j₂
  have hw₂_le : w₂ ≤ 1 := piecewiseWeight_le_one hX hz_le
  set M_def : ℝ := (Nat.log 2 m : ℝ) * ((W : ℝ) / (z₀ : ℝ) + 2)
  have hMdef_nn : 0 ≤ M_def := by positivity
  have hd₁ : |(coprimeCard P₁ m : ℝ) - w₁ * (coprimeCard R₁ m : ℝ)| ≤ M_def :=
    abs_coprime_main_defect_le hX hz₀ hz_le hH hq
  have hd₂ : |(coprimeCard P₂ m : ℝ) - w₂ * (coprimeCard R₂ m : ℝ)| ≤ M_def :=
    abs_coprime_main_defect_le hX hz₀ hz_le hH hq
  have hterm : ∀ u ∈ sqRoots m lam₂,
      |(setPairCount P₁ P₂ m u : ℝ) - w₁ * (setPairCount R₁ P₂ m u : ℝ) -
       w₂ * (setPairCount P₁ R₂ m u : ℝ) + w₁ * w₂ * (setPairCount R₁ R₂ m u : ℝ)| ≤
      M_def ^ 2 / (Nat.totient m : ℝ) +
        (pairErr P₁ P₂ m u + pairErr R₁ P₂ m u +
         pairErr P₁ R₂ m u + pairErr R₁ R₂ m u) := by
    intro u _
    set e11 : ℝ := (setPairCount P₁ P₂ m u : ℝ) -
      ((coprimeCard P₁ m : ℝ) * (coprimeCard P₂ m : ℝ)) / (Nat.totient m : ℝ)
    set e21 : ℝ := (setPairCount R₁ P₂ m u : ℝ) -
      ((coprimeCard R₁ m : ℝ) * (coprimeCard P₂ m : ℝ)) / (Nat.totient m : ℝ)
    set e12 : ℝ := (setPairCount P₁ R₂ m u : ℝ) -
      ((coprimeCard P₁ m : ℝ) * (coprimeCard R₂ m : ℝ)) / (Nat.totient m : ℝ)
    set e22 : ℝ := (setPairCount R₁ R₂ m u : ℝ) -
      ((coprimeCard R₁ m : ℝ) * (coprimeCard R₂ m : ℝ)) / (Nat.totient m : ℝ)
    set d₁ : ℝ := (coprimeCard P₁ m : ℝ) - w₁ * (coprimeCard R₁ m : ℝ)
    set d₂ : ℝ := (coprimeCard P₂ m : ℝ) - w₂ * (coprimeCard R₂ m : ℝ)
    have hid : (setPairCount P₁ P₂ m u : ℝ) - w₁ * (setPairCount R₁ P₂ m u : ℝ) -
        w₂ * (setPairCount P₁ R₂ m u : ℝ) + w₁ * w₂ * (setPairCount R₁ R₂ m u : ℝ) =
        d₁ * d₂ / (Nat.totient m : ℝ) + (e11 - w₁ * e21 - w₂ * e12 + w₁ * w₂ * e22) := by
      dsimp only [e11, e21, e12, e22, d₁, d₂]; ring
    rw [hid]
    have h1 : |d₁ * d₂ / (Nat.totient m : ℝ)| ≤ M_def ^ 2 / (Nat.totient m : ℝ) := by
      rw [abs_div, abs_mul, abs_of_pos hphi_pos]
      apply div_le_div_of_nonneg_right _ (le_of_lt hphi_pos)
      calc |d₁| * |d₂| ≤ M_def * M_def := mul_le_mul hd₁ hd₂ (abs_nonneg _) hMdef_nn
        _ = M_def ^ 2 := (sq M_def).symm
    have h2 : |e11 - w₁ * e21 - w₂ * e12 + w₁ * w₂ * e22| ≤
        |e11| + |e21| + |e12| + |e22| := by
      have ha1 : |e11 - w₁ * e21 - w₂ * e12 + w₁ * w₂ * e22| ≤
          |e11 - w₁ * e21 - w₂ * e12| + |w₁ * w₂ * e22| := abs_add_le _ _
      have ha2 : |e11 - w₁ * e21 - w₂ * e12| ≤ |e11 - w₁ * e21| + |w₂ * e12| := abs_sub _ _
      have ha3 : |e11 - w₁ * e21| ≤ |e11| + |w₁ * e21| := abs_sub _ _
      have hb1 : |w₁ * e21| ≤ |e21| := by
        rw [abs_mul, abs_of_nonneg hw₁_nn]; exact mul_le_of_le_one_left (abs_nonneg _) hw₁_le
      have hb2 : |w₂ * e12| ≤ |e12| := by
        rw [abs_mul, abs_of_nonneg hw₂_nn]; exact mul_le_of_le_one_left (abs_nonneg _) hw₂_le
      have hb3 : |w₁ * w₂ * e22| ≤ |e22| := by
        rw [abs_mul, abs_of_nonneg (mul_nonneg hw₁_nn hw₂_nn)]
        have hw12 : w₁ * w₂ ≤ 1 := by nlinarith
        exact mul_le_of_le_one_left (abs_nonneg _) hw12
      linarith
    exact le_trans (abs_add_le _ _) (add_le_add h1 h2)
  have hcard : ((sqRoots m lam₂).card : ℝ) ≤ 2 * ((Nat.divisors m).card : ℝ) := by
    unfold sqRoots
    exact_mod_cast sq_roots_mod_count_le m lam₂ hm
  calc |∑ u ∈ sqRoots m lam₂,
          ((setPairCount P₁ P₂ m u : ℝ) - w₁ * (setPairCount R₁ P₂ m u : ℝ) -
           w₂ * (setPairCount P₁ R₂ m u : ℝ) + w₁ * w₂ * (setPairCount R₁ R₂ m u : ℝ))|
      ≤ ∑ u ∈ sqRoots m lam₂,
          |(setPairCount P₁ P₂ m u : ℝ) - w₁ * (setPairCount R₁ P₂ m u : ℝ) -
           w₂ * (setPairCount P₁ R₂ m u : ℝ) + w₁ * w₂ * (setPairCount R₁ R₂ m u : ℝ)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ u ∈ sqRoots m lam₂,
          (M_def ^ 2 / (Nat.totient m : ℝ) +
            (pairErr P₁ P₂ m u + pairErr R₁ P₂ m u +
             pairErr P₁ R₂ m u + pairErr R₁ R₂ m u)) :=
        Finset.sum_le_sum hterm
    _ = ((sqRoots m lam₂).card : ℝ) * (M_def ^ 2 / (Nat.totient m : ℝ)) +
        ∑ u ∈ sqRoots m lam₂,
          (pairErr P₁ P₂ m u + pairErr R₁ P₂ m u +
           pairErr P₁ R₂ m u + pairErr R₁ R₂ m u) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
    _ ≤ (2 * ((Nat.divisors m).card : ℝ) / (Nat.totient m : ℝ)) * M_def ^ 2 +
        ∑ u ∈ sqRoots m lam₂,
          (pairErr P₁ P₂ m u + pairErr R₁ P₂ m u +
           pairErr P₁ R₂ m u + pairErr R₁ R₂ m u) := by
        refine add_le_add ?_ le_rfl
        calc ((sqRoots m lam₂).card : ℝ) * (M_def ^ 2 / (Nat.totient m : ℝ))
            ≤ (2 * ((Nat.divisors m).card : ℝ)) * (M_def ^ 2 / (Nat.totient m : ℝ)) :=
              mul_le_mul_of_nonneg_right hcard (by positivity)
          _ = (2 * ((Nat.divisors m).card : ℝ) / (Nat.totient m : ℝ)) * M_def ^ 2 := by ring

/-- Pointwise bound on `|subBoxCongSum|` splitting into non-coprime, coprime main defect,
    and four `pairErr` sums over `sqRoots (2*q) lam2`. -/
lemma abs_subBoxCongSum_le {X z₀ H q lam₂ j₁ j₂ : ℕ}
    (hX : 100000 ≤ X) (hz₀ : 3 ≤ z₀) (hz_le : z₀ ≤ boxP1 X) (hH : 1 ≤ H)
    (hj₁ : j₁ < H) (hj₂ : j₂ < H) (hq : 1 ≤ q) :
    let P₁ := subPrimes X H j₁
    let P₂ := subPrimes X H j₂
    let R₁ := subRoughs X z₀ H j₁
    let R₂ := subRoughs X z₀ H j₂
    let W := (boxP2 X - (boxP1 X - 1)) / H + 1
    |subBoxCongSum X z₀ H q lam₂ j₁ j₂| ≤
      (subBoxNonCopCount X z₀ H q lam₂ j₁ j₂ : ℝ) +
      (2 * ((Nat.divisors (2 * q)).card : ℝ) / (Nat.totient (2 * q) : ℝ)) *
        ((Nat.log 2 (2 * q) : ℝ) * ((W : ℝ) / (z₀ : ℝ) + 2)) ^ 2 +
      ∑ u ∈ sqRoots (2 * q) lam₂,
        (pairErr P₁ P₂ (2 * q) u + pairErr R₁ P₂ (2 * q) u +
         pairErr P₁ R₂ (2 * q) u + pairErr R₁ R₂ (2 * q) u) := by
  classical
  dsimp only
  set P₁ := subPrimes X H j₁
  set P₂ := subPrimes X H j₂
  set R₁ := subRoughs X z₀ H j₁
  set R₂ := subRoughs X z₀ H j₂
  set w₁ := piecewiseWeight X z₀ H j₁
  set w₂ := piecewiseWeight X z₀ H j₂
  set m := 2 * q
  have hm : 1 ≤ m := by omega
  have hP₁_sub : P₁ ⊆ R₁ := subPrimes_subset_subRoughs hX hz_le
  have hP₂_sub : P₂ ⊆ R₂ := subPrimes_subset_subRoughs hX hz_le
  set S_nc : ℝ := ∑ b₁ ∈ R₁, ∑ b₂ ∈ R₂,
    if ¬(Nat.Coprime b₁ m ∧ Nat.Coprime b₂ m) ∧
       (m : ℤ) ∣ ((b₂ : ℤ) ^ 2 - (lam₂ : ℤ) * (b₁ : ℤ) ^ 2) then
      bWeight X z₀ H b₁ * bWeight X z₀ H b₂
    else 0
  set S_cop : ℝ := ∑ b₁ ∈ R₁, ∑ b₂ ∈ R₂,
    if (Nat.Coprime b₁ m ∧ Nat.Coprime b₂ m) ∧
       (m : ℤ) ∣ ((b₂ : ℤ) ^ 2 - (lam₂ : ℤ) * (b₁ : ℤ) ^ 2) then
      bWeight X z₀ H b₁ * bWeight X z₀ H b₂
    else 0
  have hsplit : subBoxCongSum X z₀ H q lam₂ j₁ j₂ = S_nc + S_cop := by
    unfold subBoxCongSum
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro b₁ _
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro b₂ _
    by_cases h1 : Nat.Coprime b₁ m ∧ Nat.Coprime b₂ m <;>
    by_cases h2 : (m : ℤ) ∣ ((b₂ : ℤ) ^ 2 - (lam₂ : ℤ) * (b₁ : ℤ) ^ 2) <;>
    (split_ifs <;> simp_all [m])
  have hnc_le : |S_nc| ≤ (subBoxNonCopCount X z₀ H q lam₂ j₁ j₂ : ℝ) := by
    have hU := biUnion_subRoughs_eq (X := X) (z₀ := z₀) (H := H) hX hH
    rw [subBoxNonCopCount_eq_sum]
    calc |S_nc|
        ≤ ∑ b₁ ∈ R₁, |∑ b₂ ∈ R₂,
            if ¬(Nat.Coprime b₁ m ∧ Nat.Coprime b₂ m) ∧
               (m : ℤ) ∣ ((b₂ : ℤ) ^ 2 - (lam₂ : ℤ) * (b₁ : ℤ) ^ 2) then
              bWeight X z₀ H b₁ * bWeight X z₀ H b₂ else 0| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ b₁ ∈ R₁, ∑ b₂ ∈ R₂,
            |if ¬(Nat.Coprime b₁ m ∧ Nat.Coprime b₂ m) ∧
                (m : ℤ) ∣ ((b₂ : ℤ) ^ 2 - (lam₂ : ℤ) * (b₁ : ℤ) ^ 2) then
              bWeight X z₀ H b₁ * bWeight X z₀ H b₂ else 0| := by
          apply Finset.sum_le_sum; intro b₁ _
          exact Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ b₁ ∈ R₁, ∑ b₂ ∈ R₂,
            if ¬(Nat.Coprime b₁ m ∧ Nat.Coprime b₂ m) ∧
               (m : ℤ) ∣ ((b₂ : ℤ) ^ 2 - (lam₂ : ℤ) * (b₁ : ℤ) ^ 2)
            then (1 : ℝ) else 0 := by
          apply Finset.sum_le_sum; intro b₁ hb₁
          apply Finset.sum_le_sum; intro b₂ hb₂
          split_ifs
          · rw [abs_mul]
            have hb₁_box : b₁ ∈ boxRoughs X z₀ := by
              rw [← hU]; exact Finset.mem_biUnion.mpr ⟨j₁, Finset.mem_range.mpr hj₁, hb₁⟩
            have hb₂_box : b₂ ∈ boxRoughs X z₀ := by
              rw [← hU]; exact Finset.mem_biUnion.mpr ⟨j₂, Finset.mem_range.mpr hj₂, hb₂⟩
            have h1 := abs_bWeight_le_one (X := X) (z₀ := z₀) (H := H) (b := b₁) hX hz_le hH hb₁_box
            have h2 := abs_bWeight_le_one (X := X) (z₀ := z₀) (H := H) (b := b₂) hX hz_le hH hb₂_box
            nlinarith [abs_nonneg (bWeight X z₀ H b₁), abs_nonneg (bWeight X z₀ H b₂)]
          · simp
  have hcop_count : ∀ (A₁ A₂ : Finset ℕ),
      (∑ b₁ ∈ A₁, ∑ b₂ ∈ A₂,
        if (Nat.Coprime b₁ m ∧ Nat.Coprime b₂ m) ∧
           (m : ℤ) ∣ ((b₂ : ℤ) ^ 2 - (lam₂ : ℤ) * (b₁ : ℤ) ^ 2) then (1 : ℝ) else 0) =
      ∑ u ∈ sqRoots m lam₂, (setPairCount A₁ A₂ m u : ℝ) := by
    intro A₁ A₂
    have h1 := coprime_cong_count_eq_sum_setPairCount A₁ A₂ (m := m) (lam := lam₂) hm
    have h2 : (((A₁ ×ˢ A₂).filter (fun bb =>
        Nat.Coprime bb.1 m ∧ Nat.Coprime bb.2 m ∧
        (m : ℤ) ∣ ((bb.2 : ℤ) ^ 2 - (lam₂ : ℤ) * (bb.1 : ℤ) ^ 2))).card : ℝ) =
        ∑ u ∈ sqRoots m lam₂, (setPairCount A₁ A₂ m u : ℝ) := by
      unfold sqRoots; exact_mod_cast h1
    rw [← h2, Finset.card_filter, Nat.cast_sum, Finset.sum_product]
    apply Finset.sum_congr rfl; intro b₁ _
    apply Finset.sum_congr rfl; intro b₂ _
    by_cases hc : Nat.Coprime b₁ m ∧ Nat.Coprime b₂ m ∧
        (m : ℤ) ∣ ((b₂ : ℤ) ^ 2 - (lam₂ : ℤ) * (b₁ : ℤ) ^ 2)
    · rcases hc with ⟨h1c, h2c, h3c⟩; simp [h1c, h2c, h3c]
    · have hc' : ¬((Nat.Coprime b₁ m ∧ Nat.Coprime b₂ m) ∧
        (m : ℤ) ∣ ((b₂ : ℤ) ^ 2 - (lam₂ : ℤ) * (b₁ : ℤ) ^ 2)) := fun ⟨⟨a, b⟩, c⟩ => hc ⟨a, b, c⟩
      simp [hc, hc']
  have hScop_eq : S_cop =
      ∑ u ∈ sqRoots m lam₂,
        ((setPairCount P₁ P₂ m u : ℝ) - w₁ * (setPairCount R₁ P₂ m u : ℝ) -
         w₂ * (setPairCount P₁ R₂ m u : ℝ) + w₁ * w₂ * (setPairCount R₁ R₂ m u : ℝ)) := by
    have hbw₁ : ∀ b₁ ∈ R₁, bWeight X z₀ H b₁ = (if b₁ ∈ P₁ then (1 : ℝ) else 0) - w₁ := by
      intro b₁ hb₁; simpa [P₁, w₁] using bWeight_on_subRoughs hX hH hj₁ hb₁
    have hbw₂ : ∀ b₂ ∈ R₂, bWeight X z₀ H b₂ = (if b₂ ∈ P₂ then (1 : ℝ) else 0) - w₂ := by
      intro b₂ hb₂; simpa [P₂, w₂] using bWeight_on_subRoughs hX hH hj₂ hb₂
    let ind : ℕ → ℕ → ℝ := fun b₁ b₂ =>
      if (Nat.Coprime b₁ m ∧ Nat.Coprime b₂ m) ∧
         (m : ℤ) ∣ ((b₂ : ℤ) ^ 2 - (lam₂ : ℤ) * (b₁ : ℤ) ^ 2) then (1 : ℝ) else 0
    have h1_sum : (∑ b₁ ∈ P₁, ∑ b₂ ∈ P₂, ind b₁ b₂) =
        ∑ b₁ ∈ R₁, ∑ b₂ ∈ R₂, (if b₁ ∈ P₁ then (1 : ℝ) else 0) * (if b₂ ∈ P₂ then (1 : ℝ) else 0) * ind b₁ b₂ := by
      rw [← Finset.sum_subset hP₁_sub (fun b₁ _ hb₁ => by simp [hb₁])]
      apply Finset.sum_congr rfl; intro b₁ hb₁
      rw [← Finset.sum_subset hP₂_sub (fun b₂ _ hb₂ => by simp [hb₂])]
      apply Finset.sum_congr rfl; intro b₂ hb₂
      simp [hb₁, hb₂]
    have h2_sum : (∑ b₁ ∈ R₁, ∑ b₂ ∈ P₂, ind b₁ b₂) =
        ∑ b₁ ∈ R₁, ∑ b₂ ∈ R₂, (if b₂ ∈ P₂ then (1 : ℝ) else 0) * ind b₁ b₂ := by
      apply Finset.sum_congr rfl; intro b₁ _
      rw [← Finset.sum_subset hP₂_sub (fun b₂ _ hb₂ => by simp [hb₂])]
      apply Finset.sum_congr rfl; intro b₂ hb₂
      simp [hb₂]
    have h3_sum : (∑ b₁ ∈ P₁, ∑ b₂ ∈ R₂, ind b₁ b₂) =
        ∑ b₁ ∈ R₁, ∑ b₂ ∈ R₂, (if b₁ ∈ P₁ then (1 : ℝ) else 0) * ind b₁ b₂ := by
      rw [← Finset.sum_subset hP₁_sub (fun b₁ _ hb₁ => by simp [hb₁])]
      apply Finset.sum_congr rfl; intro b₁ hb₁
      apply Finset.sum_congr rfl; intro b₂ _
      simp [hb₁]
    have hexp : S_cop =
        (∑ b₁ ∈ P₁, ∑ b₂ ∈ P₂, ind b₁ b₂) - w₁ * (∑ b₁ ∈ R₁, ∑ b₂ ∈ P₂, ind b₁ b₂) -
        w₂ * (∑ b₁ ∈ P₁, ∑ b₂ ∈ R₂, ind b₁ b₂) + w₁ * w₂ * (∑ b₁ ∈ R₁, ∑ b₂ ∈ R₂, ind b₁ b₂) := by
      rw [h1_sum, h2_sum, h3_sum]
      simp_rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro b₁ hb₁
      apply Finset.sum_congr rfl; intro b₂ hb₂
      rw [hbw₁ b₁ hb₁, hbw₂ b₂ hb₂]
      dsimp only [ind]
      split_ifs <;> ring
    rw [hexp, hcop_count P₁ P₂, hcop_count R₁ P₂, hcop_count P₁ R₂, hcop_count R₁ R₂]
    simp_rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  have hScop_le := abs_subBoxCongSum_coprime_part_le (X := X) (z₀ := z₀) (H := H) (q := q)
    (lam₂ := lam₂) (j₁ := j₁) (j₂ := j₂) hX hz₀ hz_le hH hq
  dsimp only at hScop_le
  rw [← hScop_eq] at hScop_le
  calc |subBoxCongSum X z₀ H q lam₂ j₁ j₂|
      = |S_nc + S_cop| := by rw [hsplit]
    _ ≤ |S_nc| + |S_cop| := abs_add_le _ _
    _ ≤ (subBoxNonCopCount X z₀ H q lam₂ j₁ j₂ : ℝ) +
        ((2 * ((Nat.divisors m).card : ℝ) / (Nat.totient m : ℝ)) *
          ((Nat.log 2 m : ℝ) * ((((boxP2 X - (boxP1 X - 1)) / H + 1 : ℕ) : ℝ) / (z₀ : ℝ) + 2)) ^ 2 +
         ∑ u ∈ sqRoots m lam₂,
           (pairErr P₁ P₂ m u + pairErr R₁ P₂ m u +
            pairErr P₁ R₂ m u + pairErr R₁ R₂ m u)) := add_le_add hnc_le hScop_le
    _ = _ := by ring

/-- Pointwise bound on `subBoxPosCongCount` splitting into non-coprime, coprime main term,
    and one `pairErr` sum over `sqRoots (2*q) lam2`. -/
lemma subBoxPosCongCount_le {X z₀ H q lam₂ j₁ j₂ : ℕ}
    (hH : 1 ≤ H) (hq : 1 ≤ q) :
    let R₁ := subRoughs X z₀ H j₁
    let R₂ := subRoughs X z₀ H j₂
    let W := (boxP2 X - (boxP1 X - 1)) / H + 1
    (subBoxPosCongCount X z₀ H q lam₂ j₁ j₂ : ℝ) ≤
      (subBoxNonCopCount X z₀ H q lam₂ j₁ j₂ : ℝ) +
      (2 * ((Nat.divisors (2 * q)).card : ℝ) / (Nat.totient (2 * q) : ℝ)) * (W : ℝ) ^ 2 +
      ∑ u ∈ sqRoots (2 * q) lam₂, pairErr R₁ R₂ (2 * q) u := by
  classical
  dsimp only
  set R₁ := subRoughs X z₀ H j₁
  set R₂ := subRoughs X z₀ H j₂
  set W := (boxP2 X - (boxP1 X - 1)) / H + 1
  set m := 2 * q
  have hm : 1 ≤ m := by omega
  have hphi_pos : (0 : ℝ) < (Nat.totient m : ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr (by omega : 0 < m)
  have hsplit : (subBoxPosCongCount X z₀ H q lam₂ j₁ j₂ : ℝ) =
      (subBoxNonCopCount X z₀ H q lam₂ j₁ j₂ : ℝ) +
      ∑ u ∈ sqRoots m lam₂, (setPairCount R₁ R₂ m u : ℝ) := by
    rw [subBoxPosCongCount_eq_sum, subBoxNonCopCount_eq_sum]
    have hcop_eq : (∑ u ∈ sqRoots m lam₂, (setPairCount R₁ R₂ m u : ℝ)) =
        ∑ b₁ ∈ R₁, ∑ b₂ ∈ R₂,
          if (Nat.Coprime b₁ m ∧ Nat.Coprime b₂ m) ∧
             (m : ℤ) ∣ ((b₂ : ℤ) ^ 2 - (lam₂ : ℤ) * (b₁ : ℤ) ^ 2)
          then (1 : ℝ) else 0 := by
      have h1 := coprime_cong_count_eq_sum_setPairCount R₁ R₂ (m := m) (lam := lam₂) hm
      have h2 : (((R₁ ×ˢ R₂).filter (fun bb =>
          Nat.Coprime bb.1 m ∧ Nat.Coprime bb.2 m ∧
          (m : ℤ) ∣ ((bb.2 : ℤ) ^ 2 - (lam₂ : ℤ) * (bb.1 : ℤ) ^ 2))).card : ℝ) =
          ∑ u ∈ sqRoots m lam₂, (setPairCount R₁ R₂ m u : ℝ) := by
        unfold sqRoots; exact_mod_cast h1
      rw [← h2, Finset.card_filter, Nat.cast_sum, Finset.sum_product]
      apply Finset.sum_congr rfl; intro b₁ _
      apply Finset.sum_congr rfl; intro b₂ _
      by_cases hc : Nat.Coprime b₁ m ∧ Nat.Coprime b₂ m ∧
          (m : ℤ) ∣ ((b₂ : ℤ) ^ 2 - (lam₂ : ℤ) * (b₁ : ℤ) ^ 2)
      · rcases hc with ⟨h1c, h2c, h3c⟩; simp [h1c, h2c, h3c]
      · have hc' : ¬((Nat.Coprime b₁ m ∧ Nat.Coprime b₂ m) ∧
          (m : ℤ) ∣ ((b₂ : ℤ) ^ 2 - (lam₂ : ℤ) * (b₁ : ℤ) ^ 2)) := fun ⟨⟨a, b⟩, c⟩ => hc ⟨a, b, c⟩
        simp [hc, hc']
    rw [hcop_eq, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro b₁ _
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro b₂ _
    by_cases h1 : Nat.Coprime b₁ m ∧ Nat.Coprime b₂ m <;>
    by_cases h2 : (m : ℤ) ∣ ((b₂ : ℤ) ^ 2 - (lam₂ : ℤ) * (b₁ : ℤ) ^ 2) <;>
    (split_ifs <;> simp_all [m])
  rw [hsplit]
  have hc1 : (coprimeCard R₁ m : ℝ) ≤ (W : ℝ) := by
    exact_mod_cast le_trans (Finset.card_filter_le _ _) (card_subRoughs_le hH)
  have hc2 : (coprimeCard R₂ m : ℝ) ≤ (W : ℝ) := by
    exact_mod_cast le_trans (Finset.card_filter_le _ _) (card_subRoughs_le hH)
  have hterm : ∀ u ∈ sqRoots m lam₂,
      (setPairCount R₁ R₂ m u : ℝ) ≤
        (W : ℝ) ^ 2 / (Nat.totient m : ℝ) + pairErr R₁ R₂ m u := by
    intro u _
    have h1 : (setPairCount R₁ R₂ m u : ℝ) ≤
        ((coprimeCard R₁ m : ℝ) * (coprimeCard R₂ m : ℝ)) / (Nat.totient m : ℝ) +
          pairErr R₁ R₂ m u := by
      unfold pairErr
      linarith [le_abs_self ((setPairCount R₁ R₂ m u : ℝ) -
        ((coprimeCard R₁ m : ℝ) * (coprimeCard R₂ m : ℝ)) / (Nat.totient m : ℝ))]
    have h2 : ((coprimeCard R₁ m : ℝ) * (coprimeCard R₂ m : ℝ)) / (Nat.totient m : ℝ) ≤
        (W : ℝ) ^ 2 / (Nat.totient m : ℝ) := by
      apply div_le_div_of_nonneg_right _ (le_of_lt hphi_pos)
      calc (coprimeCard R₁ m : ℝ) * (coprimeCard R₂ m : ℝ)
          ≤ (W : ℝ) * (W : ℝ) := mul_le_mul hc1 hc2 (Nat.cast_nonneg _) (Nat.cast_nonneg _)
        _ = (W : ℝ) ^ 2 := (sq (W : ℝ)).symm
    linarith
  have hcard : ((sqRoots m lam₂).card : ℝ) ≤ 2 * ((Nat.divisors m).card : ℝ) := by
    unfold sqRoots; exact_mod_cast sq_roots_mod_count_le m lam₂ hm
  have hsum_le : ∑ u ∈ sqRoots m lam₂, (setPairCount R₁ R₂ m u : ℝ) ≤
      (2 * ((Nat.divisors m).card : ℝ) / (Nat.totient m : ℝ)) * (W : ℝ) ^ 2 +
      ∑ u ∈ sqRoots m lam₂, pairErr R₁ R₂ m u := by
    calc ∑ u ∈ sqRoots m lam₂, (setPairCount R₁ R₂ m u : ℝ)
        ≤ ∑ u ∈ sqRoots m lam₂, ((W : ℝ) ^ 2 / (Nat.totient m : ℝ) + pairErr R₁ R₂ m u) :=
          Finset.sum_le_sum hterm
      _ = ((sqRoots m lam₂).card : ℝ) * ((W : ℝ) ^ 2 / (Nat.totient m : ℝ)) +
          ∑ u ∈ sqRoots m lam₂, pairErr R₁ R₂ m u := by
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
      _ ≤ (2 * ((Nat.divisors m).card : ℝ) / (Nat.totient m : ℝ)) * (W : ℝ) ^ 2 +
          ∑ u ∈ sqRoots m lam₂, pairErr R₁ R₂ m u := by
          refine add_le_add ?_ le_rfl
          calc ((sqRoots m lam₂).card : ℝ) * ((W : ℝ) ^ 2 / (Nat.totient m : ℝ))
              ≤ (2 * ((Nat.divisors m).card : ℝ)) * ((W : ℝ) ^ 2 / (Nat.totient m : ℝ)) :=
                mul_le_mul_of_nonneg_right hcard (by positivity)
            _ = (2 * ((Nat.divisors m).card : ℝ) / (Nat.totient m : ℝ)) * (W : ℝ) ^ 2 := by ring
  linarith

/-- Sum of `gaussPairMult2 M q lam2` over `lam2 < 2*q` is at most `360 * M`. -/
lemma sum_gaussPairMult2_fixed_q_le {M q : ℕ} (hM : 1 ≤ M) (hq : 1 ≤ q) :
    ∑ lam₂ ∈ Finset.range (2 * q), gaussPairMult2 M q lam₂ ≤ 360 * M := by
  have h1 : ∑ lam₂ ∈ Finset.range (2 * q), gaussPairMult2 M q lam₂ ≤
      ∑ lam₂ ∈ Finset.range (2 * q), gaussPairMult M q (lam₂ % q) :=
    Finset.sum_le_sum (fun lam₂ _ => gaussPairMult2_le_gaussPairMult M q lam₂)
  have h2 : ∑ lam₂ ∈ Finset.range (2 * q), gaussPairMult M q (lam₂ % q) =
      2 * ∑ lam ∈ Finset.range q, gaussPairMult M q lam := by
    rw [two_mul, Finset.sum_range_add]
    have ha : ∑ x ∈ Finset.range q, gaussPairMult M q (x % q) =
        ∑ lam ∈ Finset.range q, gaussPairMult M q lam :=
      Finset.sum_congr rfl (fun x hx => by rw [Nat.mod_eq_of_lt (Finset.mem_range.mp hx)])
    have hb : ∑ x ∈ Finset.range q, gaussPairMult M q ((q + x) % q) =
        ∑ lam ∈ Finset.range q, gaussPairMult M q lam :=
      Finset.sum_congr rfl (fun x hx => by
        rw [Nat.add_mod_left, Nat.mod_eq_of_lt (Finset.mem_range.mp hx)])
    rw [ha, hb, two_mul]
  have h3 := sum_gaussPairMult_fixed_q_le hM hq
  omega

/-- Bound `(detIm w1 w2).natAbs ≤ 2 * M` for `w1, w2 ∈ primaryPrimitiveSet M`. -/
lemma detIm_natAbs_le_two_mul {M : ℕ} {w₁ w₂ : GaussianInt}
    (hw₁ : w₁ ∈ primaryPrimitiveSet M) (hw₂ : w₂ ∈ primaryPrimitiveSet M) :
    (detIm w₁ w₂).natAbs ≤ 2 * M := by
  have h1 := (mem_primaryPrimitiveSet_iff.mp hw₁).2.1
  have h2 := (mem_primaryPrimitiveSet_iff.mp hw₂).2.1
  have hnorm1 : w₁.re ^ 2 + w₁.im ^ 2 ≤ (2 * M : ℤ) := by
    have hrew : w₁.norm = w₁.re ^ 2 + w₁.im ^ 2 := by simp [Zsqrtd.norm_def]; ring
    linarith
  have hnorm2 : w₂.re ^ 2 + w₂.im ^ 2 ≤ (2 * M : ℤ) := by
    have hrew : w₂.norm = w₂.re ^ 2 + w₂.im ^ 2 := by simp [Zsqrtd.norm_def]; ring
    linarith
  have hcs : (detIm w₁ w₂) ^ 2 ≤ (w₁.re ^ 2 + w₁.im ^ 2) * (w₂.re ^ 2 + w₂.im ^ 2) := by
    unfold detIm
    have hnonneg : 0 ≤ (w₁.re * w₂.re + w₁.im * w₂.im) ^ 2 := sq_nonneg _
    nlinarith
  have hsq : (detIm w₁ w₂) ^ 2 ≤ ((2 * M : ℕ) : ℤ) ^ 2 := by
    have hnn1 : 0 ≤ w₁.re ^ 2 + w₁.im ^ 2 := by positivity
    have hnn2 : 0 ≤ w₂.re ^ 2 + w₂.im ^ 2 := by positivity
    have hprod : (w₁.re ^ 2 + w₁.im ^ 2) * (w₂.re ^ 2 + w₂.im ^ 2) ≤ (2 * M : ℤ) * (2 * M : ℤ) :=
      mul_le_mul hnorm1 hnorm2 hnn2 (by omega)
    have hcast : ((2 * M : ℕ) : ℤ) ^ 2 = (2 * M : ℤ) * (2 * M : ℤ) := by push_cast; ring
    linarith
  have hnat_sq : ((detIm w₁ w₂).natAbs) ^ 2 ≤ (2 * M) ^ 2 := by
    zify
    rw [sq_abs]
    simpa [Nat.cast_mul, Nat.cast_ofNat] using hsq
  nlinarith

/-- Grouping bound for any non-negative function `f q lam2` over off-diagonal pairs `(w1, w2)`
    in `primaryPrimitiveSet M × primaryPrimitiveSet M` with `detIm w1 w2 ≠ 0`. -/
lemma offdiag_sum_le_sum_gaussPairMult2 {M : ℕ}
    (g : GaussianInt → GaussianInt → ℝ) (f : ℕ → ℕ → ℝ)
    (hf_nn : ∀ q lam₂, 0 ≤ f q lam₂)
    (hg_le : ∀ w₁ ∈ primaryPrimitiveSet M, ∀ w₂ ∈ primaryPrimitiveSet M,
      ∀ q lam₂, 1 ≤ q → q ≤ 2 * M → lam₂ < 2 * q → Nat.Coprime lam₂ q →
        gaussPairCong2 q lam₂ w₁ w₂ → g w₁ w₂ ≤ f q lam₂) :
    (∑ w₁ ∈ primaryPrimitiveSet M,
      ∑ w₂ ∈ (primaryPrimitiveSet M).filter (fun w₂ => detIm w₁ w₂ ≠ 0), g w₁ w₂) ≤
    ∑ q ∈ Finset.Icc 1 (2 * M), ∑ lam₂ ∈ Finset.range (2 * q),
      if Nat.Coprime lam₂ q then (gaussPairMult2 M q lam₂ : ℝ) * f q lam₂ else 0 := by
  classical
  set PP := primaryPrimitiveSet M
  set P_off := (PP ×ˢ PP).filter (fun p => detIm p.1 p.2 ≠ 0)
  have hlhs : (∑ w₁ ∈ PP, ∑ w₂ ∈ PP.filter (fun w₂ => detIm w₁ w₂ ≠ 0), g w₁ w₂) =
      ∑ p ∈ P_off, g p.1 p.2 := by
    rw [Finset.sum_filter, Finset.sum_product]
    apply Finset.sum_congr rfl; intro w₁ _
    rw [Finset.sum_filter]
  rw [hlhs]
  have hex : ∀ p ∈ P_off, ∃ q ∈ Finset.Icc 1 (2 * M), ∃ lam₂ ∈ Finset.range (2 * q),
      Nat.Coprime lam₂ q ∧ gaussPairCong2 q lam₂ p.1 p.2 := by
    intro p hp
    have hp' := Finset.mem_filter.mp hp
    have hw₁ : p.1 ∈ PP := (Finset.mem_product.mp hp'.1).1
    have hw₂ : p.2 ∈ PP := (Finset.mem_product.mp hp'.1).2
    have hdet_ne : detIm p.1 p.2 ≠ 0 := hp'.2
    set q := (detIm p.1 p.2).natAbs
    have hq_ge : 1 ≤ q := Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hdet_ne)
    have hq_le : q ≤ 2 * M := detIm_natAbs_le_two_mul hw₁ hw₂
    have hpri1 : IsPrimary p.1 := (mem_primaryPrimitiveSet_iff.mp hw₁).2.2.1
    have hprim1 : IsPrimitive p.1 := (mem_primaryPrimitiveSet_iff.mp hw₁).2.2.2
    have hprim2 : IsPrimitive p.2 := (mem_primaryPrimitiveSet_iff.mp hw₂).2.2.2
    obtain ⟨lam, ⟨hlam_lt, hcong⟩, _⟩ := exists_unique_lam_of_detIm hprim1 hq_ge rfl
    obtain ⟨lam₂, hlam₂_lt, _, hcong2⟩ := exists_lam2_of_gaussPairCong hpri1 hq_ge hlam_lt hcong
    have hcop := coprime_lam2_of_gaussPairCong2 hprim2 hq_ge hcong2
    exact ⟨q, Finset.mem_Icc.mpr ⟨hq_ge, hq_le⟩, lam₂, Finset.mem_range.mpr hlam₂_lt, hcop, hcong2⟩
  have hpoint : ∀ p ∈ P_off, g p.1 p.2 ≤
      ∑ q ∈ Finset.Icc 1 (2 * M), ∑ lam₂ ∈ Finset.range (2 * q),
        if Nat.Coprime lam₂ q ∧ gaussPairCong2 q lam₂ p.1 p.2 then f q lam₂ else 0 := by
    intro p hp
    obtain ⟨q₀, hq₀, lam₀, hlam₀, hcop₀, hcong₀⟩ := hex p hp
    have hp' := Finset.mem_filter.mp hp
    have hw₁ : p.1 ∈ PP := (Finset.mem_product.mp hp'.1).1
    have hw₂ : p.2 ∈ PP := (Finset.mem_product.mp hp'.1).2
    have hq₀' := Finset.mem_Icc.mp hq₀
    have hlam₀' := Finset.mem_range.mp hlam₀
    have hg0 : g p.1 p.2 ≤ f q₀ lam₀ :=
      hg_le p.1 hw₁ p.2 hw₂ q₀ lam₀ hq₀'.1 hq₀'.2 hlam₀' hcop₀ hcong₀
    have hterm_le : f q₀ lam₀ ≤
        ∑ lam₂ ∈ Finset.range (2 * q₀),
          if Nat.Coprime lam₂ q₀ ∧ gaussPairCong2 q₀ lam₂ p.1 p.2 then f q₀ lam₂ else 0 := by
      have h1 := Finset.single_le_sum
        (f := fun lam₂ => if Nat.Coprime lam₂ q₀ ∧ gaussPairCong2 q₀ lam₂ p.1 p.2 then f q₀ lam₂ else 0)
        (fun lam₂ _ => by split_ifs; exact hf_nn q₀ lam₂; exact le_rfl) hlam₀
      rw [if_pos ⟨hcop₀, hcong₀⟩] at h1
      exact h1
    have houter_le : (∑ lam₂ ∈ Finset.range (2 * q₀),
          if Nat.Coprime lam₂ q₀ ∧ gaussPairCong2 q₀ lam₂ p.1 p.2 then f q₀ lam₂ else 0) ≤
        ∑ q ∈ Finset.Icc 1 (2 * M), ∑ lam₂ ∈ Finset.range (2 * q),
          if Nat.Coprime lam₂ q ∧ gaussPairCong2 q lam₂ p.1 p.2 then f q lam₂ else 0 := by
      exact Finset.single_le_sum
        (f := fun q => ∑ lam₂ ∈ Finset.range (2 * q),
          if Nat.Coprime lam₂ q ∧ gaussPairCong2 q lam₂ p.1 p.2 then f q lam₂ else 0)
        (fun q _ => Finset.sum_nonneg (fun lam₂ _ => by
          split_ifs; exact hf_nn q lam₂; exact le_rfl)) hq₀
    linarith
  calc ∑ p ∈ P_off, g p.1 p.2
      ≤ ∑ p ∈ P_off, ∑ q ∈ Finset.Icc 1 (2 * M), ∑ lam₂ ∈ Finset.range (2 * q),
          if Nat.Coprime lam₂ q ∧ gaussPairCong2 q lam₂ p.1 p.2 then f q lam₂ else 0 :=
        Finset.sum_le_sum hpoint
    _ ≤ ∑ p ∈ PP ×ˢ PP, ∑ q ∈ Finset.Icc 1 (2 * M), ∑ lam₂ ∈ Finset.range (2 * q),
          if Nat.Coprime lam₂ q ∧ gaussPairCong2 q lam₂ p.1 p.2 then f q lam₂ else 0 := by
        apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        intro p _ _
        exact Finset.sum_nonneg (fun q _ => Finset.sum_nonneg (fun lam₂ _ => by
          split_ifs; exact hf_nn q lam₂; exact le_rfl))
    _ = ∑ q ∈ Finset.Icc 1 (2 * M), ∑ lam₂ ∈ Finset.range (2 * q),
          if Nat.Coprime lam₂ q then (gaussPairMult2 M q lam₂ : ℝ) * f q lam₂ else 0 := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro q _
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro lam₂ _
        by_cases hcop : Nat.Coprime lam₂ q
        · rw [if_pos hcop]
          have hrew : (∑ p ∈ PP ×ˢ PP, if Nat.Coprime lam₂ q ∧ gaussPairCong2 q lam₂ p.1 p.2 then f q lam₂ else 0) =
              ∑ p ∈ PP ×ˢ PP, if gaussPairCong2 q lam₂ p.1 p.2 then f q lam₂ else 0 :=
            Finset.sum_congr rfl (fun p _ => by
              by_cases hg : gaussPairCong2 q lam₂ p.1 p.2
              · rw [ite_eq_left_iff.mpr (fun hn => absurd ⟨hcop, hg⟩ hn),
                    ite_eq_left_iff.mpr (fun hn => absurd hg hn)]
              · rw [ite_eq_right_iff.mpr (fun h => absurd h.2 hg),
                    ite_eq_right_iff.mpr (fun h => absurd h hg)])
          rw [hrew, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
          rfl
        · rw [if_neg hcop]
          exact Finset.sum_eq_zero (fun p _ => by rw [if_neg (fun h => hcop h.1)])

/-- Elementary bound `(Nat.log 2 n : ℝ) ≤ 2 * (Real.log n + 1)` for `1 ≤ n`. -/
lemma nat_log2_le_two_mul_log {n : ℕ} (hn : 1 ≤ n) :
    (Nat.log 2 n : ℝ) ≤ 2 * (Real.log (n : ℝ) + 1) := by
  have hpow : (2 : ℝ) ^ (Nat.log 2 n) ≤ (n : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 (by omega : n ≠ 0)
  have hlog : Real.log ((2 : ℝ) ^ (Nat.log 2 n)) ≤ Real.log (n : ℝ) :=
    Real.log_le_log (by positivity) hpow
  rw [Real.log_pow] at hlog
  have hlog2 : (1 : ℝ) / 2 < Real.log 2 := by
    have := Real.log_two_gt_d9
    linarith
  have hnn : (0 : ℝ) ≤ (Nat.log 2 n : ℝ) := Nat.cast_nonneg _
  nlinarith

/-- Normalized L2 fourth-moment error term (without leading constant) for sub-box pairs. -/
noncomputable def offdiagL2Term (ε : ℝ) (X z₀ M k Q₀ : ℕ) : ℝ :=
  let P₂ := boxP2 X
  let Q4 := 4 * M
  let E : ℝ := (Real.log (z₀ : ℝ) + 1) ^ (2 * k + 1) / ((Nat.factorial (2 * k + 1) : ℕ) : ℝ)
  (Q4 : ℝ) ^ (3 * ε) * (Real.log (Q4 : ℝ) + 1) *
    ((Q₀ : ℝ) ^ 6 * (Real.log (Q₀ : ℝ) + 1) ^ 4 * (P₂ : ℝ) ^ ((25 : ℝ) / 8) +
      (Q₀ : ℝ) * ((P₂ : ℝ) * E) ^ 4 +
      (Q₀ : ℝ) * (Real.log (P₂ : ℝ) + 1) * (((Q₀ : ℝ) + (z₀ : ℝ)) * (z₀ : ℝ) ^ (2 * k)) ^ 4 +
      (P₂ : ℝ) ^ (6 * ε) * ((P₂ : ℝ) ^ 4 / (Q₀ : ℝ) + (Q4 : ℝ) * (P₂ : ℝ) ^ 2) +
      (Q4 : ℝ) * (Real.log (Q4 : ℝ) + 1) ^ 4)

/-- Complete normalized off-diagonal bound term (without leading constant). -/
noncomputable def offdiagBoundTerm (ε : ℝ) (X z₀ H M k Q₀ : ℕ) : ℝ :=
  let P₂ := boxP2 X
  let W : ℕ := (P₂ - (boxP1 X - 1)) / H + 1
  let Q := 2 * M
  let Q4 := 4 * M
  let E : ℝ := (Real.log (z₀ : ℝ) + 1) ^ (2 * k + 1) / ((Nat.factorial (2 * k + 1) : ℕ) : ℝ)
  (M : ℝ) ^ 2 +
  (M : ℝ) * (P₂ : ℝ) ^ 2 * (Real.log (Q : ℝ) + 1) ^ 2 / (Nat.sqrt z₀ : ℝ) +
  (Q : ℝ) ^ (2 * ε) * (M : ℝ) * (Real.log (Q : ℝ) + 1) *
    (Real.sqrt (Q₀ : ℝ) * (P₂ : ℝ) ^ 2 * E ^ 2 / (Nat.sqrt z₀ : ℝ) +
      Real.sqrt (Q₀ : ℝ) * Real.sqrt (Real.log (P₂ : ℝ) + 1) *
        (((Q₀ : ℝ) + (z₀ : ℝ)) * (z₀ : ℝ) ^ (2 * k)) ^ 2 * (P₂ : ℝ) * (Real.log (P₂ : ℝ) + 1) +
      (P₂ : ℝ) ^ (3 * ε) * (P₂ : ℝ) ^ 2 / (Real.sqrt (Q₀ : ℝ) * (Nat.sqrt z₀ : ℝ)) +
      (P₂ : ℝ) ^ (3 * ε) * Real.sqrt (Q : ℝ) * (P₂ : ℝ) * (Real.log (P₂ : ℝ) + 1) ^ 2) +
  (M : ℝ) * (H : ℝ) ^ 2 * (Real.log (Q4 : ℝ) + 1) ^ 4 * ((W : ℝ) / (z₀ : ℝ) + 2) ^ 2 +
  (M : ℝ) * (H : ℝ) * (W : ℝ) ^ 2 * (Real.log (Q4 : ℝ) + 1) ^ 2 +
  (H : ℝ) ^ 2 * Real.sqrt ((Q4 : ℝ) ^ ε * (M : ℝ) ^ 2 *
    (Real.log (Q : ℝ) + 1) * offdiagL2Term ε X z₀ M k Q₀)

/-- Helper: bound the pointwise off-diagonal inner sum for a fixed `(w1, w2)` with `gaussPairCong2`. -/
lemma abs_offdiag_inner_sum_le_f {X z₀ H M q lam₂ : ℕ} {w₁ w₂ : GaussianInt}
    (hX : 100000 ≤ X) (hz₀ : 3 ≤ z₀) (hz_le : z₀ ≤ boxP1 X) (hH : 1 ≤ H)
    (hLH : 4 * H ≤ boxP2 X - (boxP1 X - 1)) (hM : 1 ≤ M) (hq : 1 ≤ q) (hq_le : q ≤ 2 * M)
    (hcop : Nat.Coprime lam₂ q)
    (hw₁ : w₁ ∈ primaryPrimitiveSet M) (hw₂ : w₂ ∈ primaryPrimitiveSet M)
    (hcong : gaussPairCong2 q lam₂ w₁ w₂) :
    let W : ℕ := (boxP2 X - (boxP1 X - 1)) / H + 1
    let Q4 := 4 * M
    |∑ z ∈ zBox X M, gaussWeight X z₀ H w₁ z * gaussWeight X z₀ H w₂ z| ≤
      2 * (boxNonCopCongCount X z₀ q lam₂ : ℝ) +
      (H : ℝ) ^ 2 * (2 * ((Nat.divisors (2 * q)).card : ℝ) / (Nat.totient (2 * q) : ℝ)) *
        (4 * (Real.log (Q4 : ℝ) + 1) ^ 2 * ((W : ℝ) / (z₀ : ℝ) + 2) ^ 2) +
      32 * (H : ℝ) * (2 * ((Nat.divisors (2 * q)).card : ℝ) / (Nat.totient (2 * q) : ℝ)) * (W : ℝ) ^ 2 +
      ∑ j₁ ∈ Finset.range H, ∑ j₂ ∈ Finset.range H, ∑ u ∈ sqRoots (2 * q) lam₂,
        (pairErr (subPrimes X H j₁) (subPrimes X H j₂) (2 * q) u +
         pairErr (subRoughs X z₀ H j₁) (subPrimes X H j₂) (2 * q) u +
         pairErr (subPrimes X H j₁) (subRoughs X z₀ H j₂) (2 * q) u +
         2 * pairErr (subRoughs X z₀ H j₁) (subRoughs X z₀ H j₂) (2 * q) u) := by
  dsimp only
  set W : ℕ := (boxP2 X - (boxP1 X - 1)) / H + 1
  set Q4 := 4 * M
  have habs := abs_offdiag_inner_sum_le_interior_add_boundary hX hz₀ hz_le hH hM hq hw₁ hw₂ hcong
  have hlog_sq : ((Nat.log 2 (2 * q) : ℝ) * ((W : ℝ) / (z₀ : ℝ) + 2)) ^ 2 ≤
      4 * (Real.log (Q4 : ℝ) + 1) ^ 2 * ((W : ℝ) / (z₀ : ℝ) + 2) ^ 2 := by
    have hl1 : (Nat.log 2 (2 * q) : ℝ) ≤ 2 * (Real.log ((2 * q : ℕ) : ℝ) + 1) :=
      nat_log2_le_two_mul_log (by omega)
    have hl2 : Real.log ((2 * q : ℕ) : ℝ) ≤ Real.log (Q4 : ℝ) :=
      Real.log_le_log (by exact_mod_cast (by omega : 0 < 2 * q))
        (by exact_mod_cast (by omega : 2 * q ≤ Q4))
    have hl3 : (Nat.log 2 (2 * q) : ℝ) ≤ 2 * (Real.log (Q4 : ℝ) + 1) := by linarith
    have hl3_sq : (Nat.log 2 (2 * q) : ℝ) ^ 2 ≤ (2 * (Real.log (Q4 : ℝ) + 1)) ^ 2 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) hl3 2
    have hsq : ((Nat.log 2 (2 * q) : ℝ) * ((W : ℝ) / (z₀ : ℝ) + 2)) ^ 2 =
        (Nat.log 2 (2 * q) : ℝ) ^ 2 * ((W : ℝ) / (z₀ : ℝ) + 2) ^ 2 := by ring
    rw [hsq]
    nlinarith [sq_nonneg ((W : ℝ) / (z₀ : ℝ) + 2)]
  have hint : (∑ j₁ ∈ Finset.range H, ∑ j₂ ∈ Finset.range H, |subBoxCongSum X z₀ H q lam₂ j₁ j₂|) ≤
      (boxNonCopCongCount X z₀ q lam₂ : ℝ) +
      (H : ℝ) ^ 2 * (2 * ((Nat.divisors (2 * q)).card : ℝ) / (Nat.totient (2 * q) : ℝ)) *
        (4 * (Real.log (Q4 : ℝ) + 1) ^ 2 * ((W : ℝ) / (z₀ : ℝ) + 2) ^ 2) +
      ∑ j₁ ∈ Finset.range H, ∑ j₂ ∈ Finset.range H, ∑ u ∈ sqRoots (2 * q) lam₂,
        (pairErr (subPrimes X H j₁) (subPrimes X H j₂) (2 * q) u +
         pairErr (subRoughs X z₀ H j₁) (subPrimes X H j₂) (2 * q) u +
         pairErr (subPrimes X H j₁) (subRoughs X z₀ H j₂) (2 * q) u +
         pairErr (subRoughs X z₀ H j₁) (subRoughs X z₀ H j₂) (2 * q) u) := by
    have hsum_le : (∑ j₁ ∈ Finset.range H, ∑ j₂ ∈ Finset.range H, |subBoxCongSum X z₀ H q lam₂ j₁ j₂|) ≤
        ∑ j₁ ∈ Finset.range H, ∑ j₂ ∈ Finset.range H,
          ((subBoxNonCopCount X z₀ H q lam₂ j₁ j₂ : ℝ) +
           (2 * ((Nat.divisors (2 * q)).card : ℝ) / (Nat.totient (2 * q) : ℝ)) *
             (4 * (Real.log (Q4 : ℝ) + 1) ^ 2 * ((W : ℝ) / (z₀ : ℝ) + 2) ^ 2) +
           ∑ u ∈ sqRoots (2 * q) lam₂,
             (pairErr (subPrimes X H j₁) (subPrimes X H j₂) (2 * q) u +
              pairErr (subRoughs X z₀ H j₁) (subPrimes X H j₂) (2 * q) u +
              pairErr (subPrimes X H j₁) (subRoughs X z₀ H j₂) (2 * q) u +
              pairErr (subRoughs X z₀ H j₁) (subRoughs X z₀ H j₂) (2 * q) u)) := by
      apply Finset.sum_le_sum; intro j₁ hj₁
      apply Finset.sum_le_sum; intro j₂ hj₂
      have hb := abs_subBoxCongSum_le (X := X) (z₀ := z₀) (H := H) (q := q) (lam₂ := lam₂)
        hX hz₀ hz_le hH (Finset.mem_range.mp hj₁) (Finset.mem_range.mp hj₂) hq
      dsimp only at hb
      have hmul : (2 * ((Nat.divisors (2 * q)).card : ℝ) / (Nat.totient (2 * q) : ℝ)) *
          ((Nat.log 2 (2 * q) : ℝ) * ((W : ℝ) / (z₀ : ℝ) + 2)) ^ 2 ≤
          (2 * ((Nat.divisors (2 * q)).card : ℝ) / (Nat.totient (2 * q) : ℝ)) *
          (4 * (Real.log (Q4 : ℝ) + 1) ^ 2 * ((W : ℝ) / (z₀ : ℝ) + 2) ^ 2) :=
        mul_le_mul_of_nonneg_left hlog_sq (by positivity)
      linarith
    simp_rw [Finset.sum_add_distrib] at hsum_le
    rw [sum_subBoxNonCopCount_eq hX hz₀ hH hcop] at hsum_le
    have hconst : (∑ _j₁ ∈ Finset.range H, ∑ _j₂ ∈ Finset.range H,
        (2 * ((Nat.divisors (2 * q)).card : ℝ) / (Nat.totient (2 * q) : ℝ)) *
          (4 * (Real.log (Q4 : ℝ) + 1) ^ 2 * ((W : ℝ) / (z₀ : ℝ) + 2) ^ 2)) =
        (H : ℝ) ^ 2 * (2 * ((Nat.divisors (2 * q)).card : ℝ) / (Nat.totient (2 * q) : ℝ)) *
          (4 * (Real.log (Q4 : ℝ) + 1) ^ 2 * ((W : ℝ) / (z₀ : ℝ) + 2) ^ 2) := by
      simp [Finset.sum_const]; ring
    rw [hconst] at hsum_le
    simpa only [Finset.sum_add_distrib] using hsum_le
  have hbdry : (letI := Classical.propDecidable;
      ∑ j₁ ∈ Finset.range H, ∑ j₂ ∈ Finset.range H,
        if isBoundaryBox X z₀ H w₁ w₂ j₁ j₂ then
          (subBoxPosCongCount X z₀ H q lam₂ j₁ j₂ : ℝ)
        else 0) ≤
      (boxNonCopCongCount X z₀ q lam₂ : ℝ) +
      32 * (H : ℝ) * (2 * ((Nat.divisors (2 * q)).card : ℝ) / (Nat.totient (2 * q) : ℝ)) * (W : ℝ) ^ 2 +
      ∑ j₁ ∈ Finset.range H, ∑ j₂ ∈ Finset.range H, ∑ u ∈ sqRoots (2 * q) lam₂,
        pairErr (subRoughs X z₀ H j₁) (subRoughs X z₀ H j₂) (2 * q) u := by
    classical
    have h1 : (∑ j₁ ∈ Finset.range H, ∑ j₂ ∈ Finset.range H,
        if isBoundaryBox X z₀ H w₁ w₂ j₁ j₂ then
          (subBoxPosCongCount X z₀ H q lam₂ j₁ j₂ : ℝ) else 0) ≤
        ∑ j₁ ∈ Finset.range H, ∑ j₂ ∈ Finset.range H,
          ((subBoxNonCopCount X z₀ H q lam₂ j₁ j₂ : ℝ) +
           (if isBoundaryBox X z₀ H w₁ w₂ j₁ j₂ then
             (2 * ((Nat.divisors (2 * q)).card : ℝ) / (Nat.totient (2 * q) : ℝ)) * (W : ℝ) ^ 2
            else 0) +
           ∑ u ∈ sqRoots (2 * q) lam₂,
             pairErr (subRoughs X z₀ H j₁) (subRoughs X z₀ H j₂) (2 * q) u) := by
      apply Finset.sum_le_sum; intro j₁ _
      apply Finset.sum_le_sum; intro j₂ _
      split_ifs with hbb
      · exact subBoxPosCongCount_le hH hq
      · have hpe : 0 ≤ ∑ u ∈ sqRoots (2 * q) lam₂,
            pairErr (subRoughs X z₀ H j₁) (subRoughs X z₀ H j₂) (2 * q) u :=
          Finset.sum_nonneg (fun u _ => by unfold pairErr; exact abs_nonneg _)
        have hnc_nn : (0 : ℝ) ≤ (subBoxNonCopCount X z₀ H q lam₂ j₁ j₂ : ℝ) := Nat.cast_nonneg _
        linarith
    simp_rw [Finset.sum_add_distrib] at h1
    rw [sum_subBoxNonCopCount_eq hX hz₀ hH hcop] at h1
    have hbdry_card : (∑ j₁ ∈ Finset.range H, ∑ j₂ ∈ Finset.range H,
        if isBoundaryBox X z₀ H w₁ w₂ j₁ j₂ then
          (2 * ((Nat.divisors (2 * q)).card : ℝ) / (Nat.totient (2 * q) : ℝ)) * (W : ℝ) ^ 2
        else 0) ≤
        32 * (H : ℝ) * (2 * ((Nat.divisors (2 * q)).card : ℝ) / (Nat.totient (2 * q) : ℝ)) * (W : ℝ) ^ 2 := by
      have hrew : (∑ j₁ ∈ Finset.range H, ∑ j₂ ∈ Finset.range H,
          if isBoundaryBox X z₀ H w₁ w₂ j₁ j₂ then
            (2 * ((Nat.divisors (2 * q)).card : ℝ) / (Nat.totient (2 * q) : ℝ)) * (W : ℝ) ^ 2
          else 0) =
          ((((Finset.range H ×ˢ Finset.range H).filter
              (fun jj => isBoundaryBox X z₀ H w₁ w₂ jj.1 jj.2)).card : ℝ)) *
            ((2 * ((Nat.divisors (2 * q)).card : ℝ) / (Nat.totient (2 * q) : ℝ)) * (W : ℝ) ^ 2) := by
        rw [← Finset.sum_product', ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      rw [hrew]
      have hcard : (((Finset.range H ×ˢ Finset.range H).filter
          (fun jj => isBoundaryBox X z₀ H w₁ w₂ jj.1 jj.2)).card : ℝ) ≤ 32 * (H : ℝ) := by
        exact_mod_cast card_boundaryBoxes_le (z₀ := z₀) w₁ w₂ hX hH hLH
      have hmul := mul_le_mul_of_nonneg_right hcard
        (show 0 ≤ (2 * ((Nat.divisors (2 * q)).card : ℝ) / (Nat.totient (2 * q) : ℝ)) * (W : ℝ) ^ 2 by positivity)
      linarith
    exact le_trans h1 (add_le_add (add_le_add le_rfl hbdry_card) le_rfl)
  have hcomb : (∑ j₁ ∈ Finset.range H, ∑ j₂ ∈ Finset.range H, ∑ u ∈ sqRoots (2 * q) lam₂,
        (pairErr (subPrimes X H j₁) (subPrimes X H j₂) (2 * q) u +
         pairErr (subRoughs X z₀ H j₁) (subPrimes X H j₂) (2 * q) u +
         pairErr (subPrimes X H j₁) (subRoughs X z₀ H j₂) (2 * q) u +
         pairErr (subRoughs X z₀ H j₁) (subRoughs X z₀ H j₂) (2 * q) u)) +
      (∑ j₁ ∈ Finset.range H, ∑ j₂ ∈ Finset.range H, ∑ u ∈ sqRoots (2 * q) lam₂,
        pairErr (subRoughs X z₀ H j₁) (subRoughs X z₀ H j₂) (2 * q) u) =
      ∑ j₁ ∈ Finset.range H, ∑ j₂ ∈ Finset.range H, ∑ u ∈ sqRoots (2 * q) lam₂,
        (pairErr (subPrimes X H j₁) (subPrimes X H j₂) (2 * q) u +
         pairErr (subRoughs X z₀ H j₁) (subPrimes X H j₂) (2 * q) u +
         pairErr (subPrimes X H j₁) (subRoughs X z₀ H j₂) (2 * q) u +
         2 * pairErr (subRoughs X z₀ H j₁) (subRoughs X z₀ H j₂) (2 * q) u) := by
    simp_rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro j₁ _
    apply Finset.sum_congr rfl; intro j₂ _
    apply Finset.sum_congr rfl; intro u _
    ring
  have htot := le_trans habs (add_le_add hint hbdry)
  linarith

/-- Complete off-diagonal Gaussian sum bound over `(w1, w2) ∈ primaryPrimitiveSet M^2`
    with `detIm w1 w2 ≠ 0`. -/
theorem offdiag_gauss_sum_bound (ε : ℝ) (hε : 0 < ε) :
    ∃ C_off : ℝ, 0 < C_off ∧ ∀ (X z₀ H M k Q₀ : ℕ),
      100000 ≤ X → 3 ≤ z₀ → z₀ ≤ boxP1 X → 1 ≤ H →
      4 * H ≤ boxP2 X - (boxP1 X - 1) → 1 ≤ M → 2 ≤ Q₀ → Q₀ ≤ 2 * M →
      (∑ w₁ ∈ primaryPrimitiveSet M,
        ∑ w₂ ∈ (primaryPrimitiveSet M).filter (fun w₂ => detIm w₁ w₂ ≠ 0),
          |∑ z ∈ zBox X M, gaussWeight X z₀ H w₁ z * gaussWeight X z₀ H w₂ z|) ≤
      C_off * offdiagBoundTerm ε X z₀ H M k Q₀ := by
  obtain ⟨Cd, hCd_pos, hdiv⟩ := divisor_card_le_rpow (ε := ε) hε
  obtain ⟨C_pair, hCpair_pos, hpair⟩ := subBox_pair_l2_sum_le ε hε
  obtain ⟨C_nc, hCnc_pos, hnc⟩ := sum_gaussPairMult2_boxNonCopCongCount_le ε hε
  set K_l2 : ℝ := 5 * Real.sqrt (691200 * Cd * C_pair)
  set C_off : ℝ := max (max (2 * max 92160 C_nc) 368640) K_l2
  have hCoff_pos : 0 < C_off := by positivity
  refine ⟨C_off, hCoff_pos, fun X z₀ H M k Q₀ hX hz₀ hz_le hH hLH hM hQ₀ hQ₀Q => ?_⟩
  set P₂ := boxP2 X
  set W : ℕ := (P₂ - (boxP1 X - 1)) / H + 1
  set Q := 2 * M
  set Q4 := 4 * M
  set E : ℝ := (Real.log (z₀ : ℝ) + 1) ^ (2 * k + 1) / ((Nat.factorial (2 * k + 1) : ℕ) : ℝ)
  have hQ_ge1 : (1 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast (by omega : 1 ≤ Q)
  have hQ4_ge1 : (1 : ℝ) ≤ (Q4 : ℝ) := by exact_mod_cast (by omega : 1 ≤ Q4)
  have hlogQ_nn : 0 ≤ Real.log (Q : ℝ) + 1 := by linarith [Real.log_nonneg hQ_ge1]
  have hlogQ4_nn : 0 ≤ Real.log (Q4 : ℝ) + 1 := by linarith [Real.log_nonneg hQ4_ge1]
  let f : ℕ → ℕ → ℝ := fun q lam₂ =>
    2 * (boxNonCopCongCount X z₀ q lam₂ : ℝ) +
    (H : ℝ) ^ 2 * (2 * ((Nat.divisors (2 * q)).card : ℝ) / (Nat.totient (2 * q) : ℝ)) *
      (4 * (Real.log (Q4 : ℝ) + 1) ^ 2 * ((W : ℝ) / (z₀ : ℝ) + 2) ^ 2) +
    32 * (H : ℝ) * (2 * ((Nat.divisors (2 * q)).card : ℝ) / (Nat.totient (2 * q) : ℝ)) * (W : ℝ) ^ 2 +
    ∑ j₁ ∈ Finset.range H, ∑ j₂ ∈ Finset.range H, ∑ u ∈ sqRoots (2 * q) lam₂,
      (pairErr (subPrimes X H j₁) (subPrimes X H j₂) (2 * q) u +
       pairErr (subRoughs X z₀ H j₁) (subPrimes X H j₂) (2 * q) u +
       pairErr (subPrimes X H j₁) (subRoughs X z₀ H j₂) (2 * q) u +
       2 * pairErr (subRoughs X z₀ H j₁) (subRoughs X z₀ H j₂) (2 * q) u)
  have hf_nn : ∀ q lam₂, 0 ≤ f q lam₂ := by
    intro q lam₂
    dsimp only [f]
    have h4 : 0 ≤ ∑ j₁ ∈ Finset.range H, ∑ j₂ ∈ Finset.range H, ∑ u ∈ sqRoots (2 * q) lam₂,
        (pairErr (subPrimes X H j₁) (subPrimes X H j₂) (2 * q) u +
         pairErr (subRoughs X z₀ H j₁) (subPrimes X H j₂) (2 * q) u +
         pairErr (subPrimes X H j₁) (subRoughs X z₀ H j₂) (2 * q) u +
         2 * pairErr (subRoughs X z₀ H j₁) (subRoughs X z₀ H j₂) (2 * q) u) := by
      apply Finset.sum_nonneg; intro j₁ _
      apply Finset.sum_nonneg; intro j₂ _
      apply Finset.sum_nonneg; intro u _
      unfold pairErr; positivity
    have h123 : 0 ≤ 2 * (boxNonCopCongCount X z₀ q lam₂ : ℝ) +
      (H : ℝ) ^ 2 * (2 * ((Nat.divisors (2 * q)).card : ℝ) / (Nat.totient (2 * q) : ℝ)) *
        (4 * (Real.log (Q4 : ℝ) + 1) ^ 2 * ((W : ℝ) / (z₀ : ℝ) + 2) ^ 2) +
      32 * (H : ℝ) * (2 * ((Nat.divisors (2 * q)).card : ℝ) / (Nat.totient (2 * q) : ℝ)) * (W : ℝ) ^ 2 := by
      positivity
    exact add_nonneg h123 h4
  have hg_le : ∀ w₁ ∈ primaryPrimitiveSet M, ∀ w₂ ∈ primaryPrimitiveSet M,
      ∀ q lam₂, 1 ≤ q → q ≤ 2 * M → lam₂ < 2 * q → Nat.Coprime lam₂ q →
        gaussPairCong2 q lam₂ w₁ w₂ →
        |∑ z ∈ zBox X M, gaussWeight X z₀ H w₁ z * gaussWeight X z₀ H w₂ z| ≤ f q lam₂ := by
    intro w₁ hw₁ w₂ hw₂ q lam₂ hq hq_le _ hcop hcong
    exact abs_offdiag_inner_sum_le_f hX hz₀ hz_le hH hLH hM hq hq_le hcop hw₁ hw₂ hcong
  have hgroup := offdiag_sum_le_sum_gaussPairMult2 (M := M)
    (fun w₁ w₂ => |∑ z ∈ zBox X M, gaussWeight X z₀ H w₁ z * gaussWeight X z₀ H w₂ z|) f hf_nn hg_le
  set S1 : ℝ := ∑ q ∈ Finset.Icc 1 Q, ∑ lam₂ ∈ Finset.range (2 * q),
    if Nat.Coprime lam₂ q then (gaussPairMult2 M q lam₂ : ℝ) * (2 * (boxNonCopCongCount X z₀ q lam₂ : ℝ)) else 0
  set S2 : ℝ := ∑ q ∈ Finset.Icc 1 Q, ∑ lam₂ ∈ Finset.range (2 * q),
    if Nat.Coprime lam₂ q then (gaussPairMult2 M q lam₂ : ℝ) *
      ((H : ℝ) ^ 2 * (2 * ((Nat.divisors (2 * q)).card : ℝ) / (Nat.totient (2 * q) : ℝ)) *
        (4 * (Real.log (Q4 : ℝ) + 1) ^ 2 * ((W : ℝ) / (z₀ : ℝ) + 2) ^ 2)) else 0
  set S3 : ℝ := ∑ q ∈ Finset.Icc 1 Q, ∑ lam₂ ∈ Finset.range (2 * q),
    if Nat.Coprime lam₂ q then (gaussPairMult2 M q lam₂ : ℝ) *
      (32 * (H : ℝ) * (2 * ((Nat.divisors (2 * q)).card : ℝ) / (Nat.totient (2 * q) : ℝ)) * (W : ℝ) ^ 2) else 0
  set S4 : ℝ := ∑ q ∈ Finset.Icc 1 Q, ∑ lam₂ ∈ Finset.range (2 * q),
    if Nat.Coprime lam₂ q then (gaussPairMult2 M q lam₂ : ℝ) *
      (∑ j₁ ∈ Finset.range H, ∑ j₂ ∈ Finset.range H, ∑ u ∈ sqRoots (2 * q) lam₂,
        (pairErr (subPrimes X H j₁) (subPrimes X H j₂) (2 * q) u +
         pairErr (subRoughs X z₀ H j₁) (subPrimes X H j₂) (2 * q) u +
         pairErr (subPrimes X H j₁) (subRoughs X z₀ H j₂) (2 * q) u +
         2 * pairErr (subRoughs X z₀ H j₁) (subRoughs X z₀ H j₂) (2 * q) u)) else 0
  have hsplit4 : (∑ q ∈ Finset.Icc 1 Q, ∑ lam₂ ∈ Finset.range (2 * q),
      if Nat.Coprime lam₂ q then (gaussPairMult2 M q lam₂ : ℝ) * f q lam₂ else 0) =
      S1 + S2 + S3 + S4 := by
    dsimp only [S1, S2, S3, S4, f]
    simp_rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro q _
    apply Finset.sum_congr rfl; intro lam₂ _
    split_ifs <;> ring
  -- Name the 6 normalized terms of offdiagBoundTerm
  set T1 : ℝ := (M : ℝ) ^ 2
  set T2 : ℝ := (M : ℝ) * (P₂ : ℝ) ^ 2 * (Real.log (Q : ℝ) + 1) ^ 2 / (Nat.sqrt z₀ : ℝ)
  set T3 : ℝ := (Q : ℝ) ^ (2 * ε) * (M : ℝ) * (Real.log (Q : ℝ) + 1) *
    (Real.sqrt (Q₀ : ℝ) * (P₂ : ℝ) ^ 2 * E ^ 2 / (Nat.sqrt z₀ : ℝ) +
      Real.sqrt (Q₀ : ℝ) * Real.sqrt (Real.log (P₂ : ℝ) + 1) *
        (((Q₀ : ℝ) + (z₀ : ℝ)) * (z₀ : ℝ) ^ (2 * k)) ^ 2 * (P₂ : ℝ) * (Real.log (P₂ : ℝ) + 1) +
      (P₂ : ℝ) ^ (3 * ε) * (P₂ : ℝ) ^ 2 / (Real.sqrt (Q₀ : ℝ) * (Nat.sqrt z₀ : ℝ)) +
      (P₂ : ℝ) ^ (3 * ε) * Real.sqrt (Q : ℝ) * (P₂ : ℝ) * (Real.log (P₂ : ℝ) + 1) ^ 2)
  set T4 : ℝ := (M : ℝ) * (H : ℝ) ^ 2 * (Real.log (Q4 : ℝ) + 1) ^ 4 * ((W : ℝ) / (z₀ : ℝ) + 2) ^ 2
  set T5 : ℝ := (M : ℝ) * (H : ℝ) * (W : ℝ) ^ 2 * (Real.log (Q4 : ℝ) + 1) ^ 2
  set T6 : ℝ := (H : ℝ) ^ 2 * Real.sqrt ((Q4 : ℝ) ^ ε * (M : ℝ) ^ 2 *
    (Real.log (Q : ℝ) + 1) * offdiagL2Term ε X z₀ M k Q₀)
  have hoff_eq : offdiagBoundTerm ε X z₀ H M k Q₀ = T1 + T2 + T3 + T4 + T5 + T6 := rfl
  -- Piece 1: S1 ≤ C_off * (T1 + T2 + T3)
  have hS1 : S1 ≤ 38880 * T1 + 184320 * T2 + (2 * C_nc) * T3 := by
    have hnc_app := hnc X z₀ M k Q₀ hX hz₀ hM hQ₀ hQ₀Q
    dsimp only at hnc_app
    have hS1_eq : S1 = 2 * (∑ q ∈ Finset.Icc 1 Q, ∑ lam₂ ∈ Finset.range (2 * q),
        if Nat.Coprime lam₂ q then (gaussPairMult2 M q lam₂ : ℝ) * (boxNonCopCongCount X z₀ q lam₂ : ℝ) else 0) := by
      dsimp only [S1]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro q _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro lam₂ _
      split_ifs <;> ring
    rw [hS1_eq]
    have hnc_app' : (∑ q ∈ Finset.Icc 1 Q, ∑ lam₂ ∈ Finset.range (2 * q),
        if Nat.Coprime lam₂ q then (gaussPairMult2 M q lam₂ : ℝ) * (boxNonCopCongCount X z₀ q lam₂ : ℝ) else 0) ≤
        19440 * T1 + 92160 * T2 + C_nc * T3 := by
      refine le_trans hnc_app (le_of_eq ?_)
      dsimp only [T1, T2, T3, P₂, Q, E]
      ring
    have hmul := mul_le_mul_of_nonneg_left hnc_app' (by norm_num : (0 : ℝ) ≤ 2)
    have hrew : 2 * (19440 * T1 + 92160 * T2 + C_nc * T3) = 38880 * T1 + 184320 * T2 + (2 * C_nc) * T3 := by ring
    exact le_trans hmul (le_of_eq hrew)
  -- Helper for S2 and S3
  have htau_sum : (∑ q ∈ Finset.Icc 1 Q, ∑ lam₂ ∈ Finset.range (2 * q),
      if Nat.Coprime lam₂ q then
        (gaussPairMult2 M q lam₂ : ℝ) * (((Nat.divisors (2 * q)).card : ℝ) / (Nat.totient (2 * q) : ℝ))
      else 0) ≤ 5760 * (M : ℝ) * (Real.log (Q4 : ℝ) + 1) ^ 2 := by
    have h1 : (∑ q ∈ Finset.Icc 1 Q, ∑ lam₂ ∈ Finset.range (2 * q),
        if Nat.Coprime lam₂ q then
          (gaussPairMult2 M q lam₂ : ℝ) * (((Nat.divisors (2 * q)).card : ℝ) / (Nat.totient (2 * q) : ℝ))
        else 0) ≤
        ∑ q ∈ Finset.Icc 1 Q, (360 * (M : ℝ)) * (((Nat.divisors (2 * q)).card : ℝ) / (Nat.totient (2 * q) : ℝ)) := by
      apply Finset.sum_le_sum; intro q hq
      have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq).1
      have hinner : (∑ lam₂ ∈ Finset.range (2 * q),
          if Nat.Coprime lam₂ q then
            (gaussPairMult2 M q lam₂ : ℝ) * (((Nat.divisors (2 * q)).card : ℝ) / (Nat.totient (2 * q) : ℝ))
          else 0) ≤
          (∑ lam₂ ∈ Finset.range (2 * q), (gaussPairMult2 M q lam₂ : ℝ)) *
            (((Nat.divisors (2 * q)).card : ℝ) / (Nat.totient (2 * q) : ℝ)) := by
        rw [Finset.sum_mul]
        apply Finset.sum_le_sum; intro lam₂ _
        split_ifs; exact le_rfl; positivity
      have hgm : (∑ lam₂ ∈ Finset.range (2 * q), (gaussPairMult2 M q lam₂ : ℝ)) ≤ 360 * (M : ℝ) := by
        exact_mod_cast sum_gaussPairMult2_fixed_q_le hM hq1
      exact le_trans hinner (mul_le_mul_of_nonneg_right hgm (by positivity))
    rw [← Finset.mul_sum] at h1
    have h2 : (∑ q ∈ Finset.Icc 1 Q, ((Nat.divisors (2 * q)).card : ℝ) / (Nat.totient (2 * q) : ℝ)) ≤
        16 * (Real.log ((2 * Q : ℕ) : ℝ) + 1) ^ 2 :=
      sum_divisors_div_totient_two_mul_le (by omega : 1 ≤ Q)
    have h2Q : ((2 * Q : ℕ) : ℝ) = (Q4 : ℝ) := by dsimp only [Q, Q4]; push_cast; ring
    rw [h2Q] at h2
    have h3 := mul_le_mul_of_nonneg_left h2 (show (0 : ℝ) ≤ 360 * (M : ℝ) by positivity)
    calc _ ≤ _ := le_trans h1 h3
      _ = 5760 * (M : ℝ) * (Real.log (Q4 : ℝ) + 1) ^ 2 := by ring
  have hS2 : S2 ≤ 46080 * T4 := by
    have hS2_eq : S2 = ((H : ℝ) ^ 2 * 8 * (Real.log (Q4 : ℝ) + 1) ^ 2 * ((W : ℝ) / (z₀ : ℝ) + 2) ^ 2) *
        (∑ q ∈ Finset.Icc 1 Q, ∑ lam₂ ∈ Finset.range (2 * q),
          if Nat.Coprime lam₂ q then
            (gaussPairMult2 M q lam₂ : ℝ) * (((Nat.divisors (2 * q)).card : ℝ) / (Nat.totient (2 * q) : ℝ))
          else 0) := by
      dsimp only [S2]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro q _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro lam₂ _
      split_ifs <;> ring
    rw [hS2_eq]
    calc _ ≤ ((H : ℝ) ^ 2 * 8 * (Real.log (Q4 : ℝ) + 1) ^ 2 * ((W : ℝ) / (z₀ : ℝ) + 2) ^ 2) *
          (5760 * (M : ℝ) * (Real.log (Q4 : ℝ) + 1) ^ 2) :=
          mul_le_mul_of_nonneg_left htau_sum (by positivity)
      _ = 46080 * T4 := by dsimp only [T4]; ring
  have hS3 : S3 ≤ 368640 * T5 := by
    have hS3_eq : S3 = (64 * (H : ℝ) * (W : ℝ) ^ 2) *
        (∑ q ∈ Finset.Icc 1 Q, ∑ lam₂ ∈ Finset.range (2 * q),
          if Nat.Coprime lam₂ q then
            (gaussPairMult2 M q lam₂ : ℝ) * (((Nat.divisors (2 * q)).card : ℝ) / (Nat.totient (2 * q) : ℝ))
          else 0) := by
      dsimp only [S3]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro q _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro lam₂ _
      split_ifs <;> ring
    rw [hS3_eq]
    calc _ ≤ (64 * (H : ℝ) * (W : ℝ) ^ 2) * (5760 * (M : ℝ) * (Real.log (Q4 : ℝ) + 1) ^ 2) :=
          mul_le_mul_of_nonneg_left htau_sum (by positivity)
      _ = 368640 * T5 := by dsimp only [T5]; ring
  -- Piece 4: S4 ≤ K_l2 * T6
  have hS4_single : ∀ (j₁ j₂ : ℕ), j₁ < H → j₂ < H →
      ∀ (A₁ A₂ : Finset ℕ),
        (A₁ = subPrimes X H j₁ ∨ A₁ = subRoughs X z₀ H j₁) →
        (A₂ = subPrimes X H j₂ ∨ A₂ = subRoughs X z₀ H j₂) →
        (∑ q ∈ Finset.Icc 1 Q, ∑ lam₂ ∈ Finset.range (2 * q),
          (if Nat.Coprime lam₂ q then (gaussPairMult2 M q lam₂ : ℝ) else 0) *
            ∑ u ∈ sqRoots (2 * q) lam₂, pairErr A₁ A₂ (2 * q) u) ≤
        Real.sqrt (691200 * Cd * C_pair) *
          Real.sqrt ((Q4 : ℝ) ^ ε * (M : ℝ) ^ 2 * (Real.log (Q : ℝ) + 1) * offdiagL2Term ε X z₀ M k Q₀) := by
    intro j₁ j₂ hj₁ hj₂ A₁ A₂ hA₁ hA₂
    set w : ℕ → ℕ → ℝ := fun q lam₂ => if Nat.Coprime lam₂ q then (gaussPairMult2 M q lam₂ : ℝ) else 0
    have hw_nn : ∀ q lam₂, 0 ≤ w q lam₂ := fun q lam₂ => by dsimp only [w]; split_ifs; positivity; exact le_rfl
    have hw_le : ∀ q lam₂, w q lam₂ ≤ (gaussPairMult M q (lam₂ % q) : ℝ) := fun q lam₂ => by
      dsimp only [w]; split_ifs
      · exact_mod_cast gaussPairMult2_le_gaussPairMult M q lam₂
      · exact Nat.cast_nonneg _
    have hcs := sum_weighted_sqRoots_err_sq_le hε hCd_pos hdiv hM (by norm_num : 1 ≤ 1) A₁ A₂ w hw_nn hw_le
    have hfilt : (Finset.Icc 1 (2 * M)).filter (fun q => 1 ∣ q) = Finset.Icc 1 Q := by ext q; simp [Q]
    rw [hfilt] at hcs
    have hl2 := hpair X z₀ H j₁ j₂ k Q₀ Q4 hX (by omega) hH hj₁ hj₂ hQ₀ (by omega) A₁ A₂ hA₁ hA₂
    have hB_l2_nn : 0 ≤ offdiagL2Term ε X z₀ M k Q₀ := by
      unfold offdiagL2Term
      have hP2_ge1 : (1 : ℝ) ≤ (P₂ : ℝ) := by
        have := (box_params_ge hX).1; have := (box_params_ge hX).2.1; exact_mod_cast (by omega : 1 ≤ P₂)
      have hQ0_ge1 : (1 : ℝ) ≤ (Q₀ : ℝ) := by exact_mod_cast (by omega : 1 ≤ Q₀)
      have hlogP2_nn : 0 ≤ Real.log (P₂ : ℝ) + 1 := by linarith [Real.log_nonneg hP2_ge1]
      have hlogQ0_nn : 0 ≤ Real.log (Q₀ : ℝ) + 1 := by linarith [Real.log_nonneg hQ0_ge1]
      positivity
    have hl2' : (∑ m ∈ Finset.Icc 1 (4 * M),
        ∑ u ∈ (Finset.range m).filter (fun u => Nat.Coprime u m),
          ((setPairCount A₁ A₂ m u : ℝ) -
            ((coprimeCard A₁ m : ℝ) * (coprimeCard A₂ m : ℝ)) / (Nat.totient m : ℝ)) ^ 2) ≤
        C_pair * offdiagL2Term ε X z₀ M k Q₀ := by
      have hrew : C_pair * offdiagL2Term ε X z₀ M k Q₀ =
          C_pair * (Q4 : ℝ) ^ (3 * ε) * (Real.log (Q4 : ℝ) + 1) *
            ((Q₀ : ℝ) ^ 6 * (Real.log (Q₀ : ℝ) + 1) ^ 4 * (P₂ : ℝ) ^ ((25 : ℝ) / 8) +
              (Q₀ : ℝ) * ((P₂ : ℝ) * E) ^ 4 +
              (Q₀ : ℝ) * (Real.log (P₂ : ℝ) + 1) * (((Q₀ : ℝ) + (z₀ : ℝ)) * (z₀ : ℝ) ^ (2 * k)) ^ 4 +
              (P₂ : ℝ) ^ (6 * ε) * ((P₂ : ℝ) ^ 4 / (Q₀ : ℝ) + (Q4 : ℝ) * (P₂ : ℝ) ^ 2) +
              (Q4 : ℝ) * (Real.log (Q4 : ℝ) + 1) ^ 4) := by
        unfold offdiagL2Term; dsimp only [P₂, Q4, E]; ring
      rw [hrew]; exact hl2
    have hsq_le : (∑ q ∈ Finset.Icc 1 Q, ∑ lam₂ ∈ Finset.range (2 * q),
        w q lam₂ * ∑ u ∈ sqRoots (2 * q) lam₂, pairErr A₁ A₂ (2 * q) u) ^ 2 ≤
        (691200 * Cd * C_pair) * ((Q4 : ℝ) ^ ε * (M : ℝ) ^ 2 *
          (Real.log (Q : ℝ) + 1) * offdiagL2Term ε X z₀ M k Q₀) := by
      have hfac_nn : 0 ≤ 4 * Cd * ((4 * M : ℕ) : ℝ) ^ ε *
          (172800 * (M : ℝ) ^ 2 * (Real.log ((2 * M : ℕ) : ℝ) + 1) / ((1 : ℕ) : ℝ)) := by
        have : 0 ≤ Real.log ((2 * M : ℕ) : ℝ) + 1 := hlogQ_nn
        positivity
      have hmul := le_trans hcs (mul_le_mul_of_nonneg_left hl2' hfac_nn)
      have hrew : 4 * Cd * ((4 * M : ℕ) : ℝ) ^ ε *
          (172800 * (M : ℝ) ^ 2 * (Real.log ((2 * M : ℕ) : ℝ) + 1) / ((1 : ℕ) : ℝ)) *
          (C_pair * offdiagL2Term ε X z₀ M k Q₀) =
          (691200 * Cd * C_pair) * ((Q4 : ℝ) ^ ε * (M : ℝ) ^ 2 *
            (Real.log (Q : ℝ) + 1) * offdiagL2Term ε X z₀ M k Q₀) := by
        simp only [Nat.cast_one, div_one]; ring
      exact le_trans hmul (le_of_eq hrew)
    have hprod_nn : 0 ≤ (Q4 : ℝ) ^ ε * (M : ℝ) ^ 2 * (Real.log (Q : ℝ) + 1) * offdiagL2Term ε X z₀ M k Q₀ := by
      positivity
    have hsq_rhs : (Real.sqrt (691200 * Cd * C_pair) *
        Real.sqrt ((Q4 : ℝ) ^ ε * (M : ℝ) ^ 2 * (Real.log (Q : ℝ) + 1) * offdiagL2Term ε X z₀ M k Q₀)) ^ 2 =
        (691200 * Cd * C_pair) * ((Q4 : ℝ) ^ ε * (M : ℝ) ^ 2 *
          (Real.log (Q : ℝ) + 1) * offdiagL2Term ε X z₀ M k Q₀) := by
      rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hprod_nn]
    exact le_of_pow_le_pow_left₀ (by norm_num : 2 ≠ 0) (by positivity) (by rw [hsq_rhs]; exact hsq_le)
  have hS4 : S4 ≤ K_l2 * T6 := by
    set w : ℕ → ℕ → ℝ := fun q lam₂ => if Nat.Coprime lam₂ q then (gaussPairMult2 M q lam₂ : ℝ) else 0
    have hS4_rew : S4 = ∑ j₁ ∈ Finset.range H, ∑ j₂ ∈ Finset.range H,
        ((∑ q ∈ Finset.Icc 1 Q, ∑ lam₂ ∈ Finset.range (2 * q),
            w q lam₂ * ∑ u ∈ sqRoots (2 * q) lam₂, pairErr (subPrimes X H j₁) (subPrimes X H j₂) (2 * q) u) +
         (∑ q ∈ Finset.Icc 1 Q, ∑ lam₂ ∈ Finset.range (2 * q),
            w q lam₂ * ∑ u ∈ sqRoots (2 * q) lam₂, pairErr (subRoughs X z₀ H j₁) (subPrimes X H j₂) (2 * q) u) +
         (∑ q ∈ Finset.Icc 1 Q, ∑ lam₂ ∈ Finset.range (2 * q),
            w q lam₂ * ∑ u ∈ sqRoots (2 * q) lam₂, pairErr (subPrimes X H j₁) (subRoughs X z₀ H j₂) (2 * q) u) +
         2 * (∑ q ∈ Finset.Icc 1 Q, ∑ lam₂ ∈ Finset.range (2 * q),
            w q lam₂ * ∑ u ∈ sqRoots (2 * q) lam₂, pairErr (subRoughs X z₀ H j₁) (subRoughs X z₀ H j₂) (2 * q) u)) := by
      dsimp only [S4, w]
      have hstep : ∀ q lam₂,
          (if Nat.Coprime lam₂ q then (gaussPairMult2 M q lam₂ : ℝ) *
            (∑ j₁ ∈ Finset.range H, ∑ j₂ ∈ Finset.range H, ∑ u ∈ sqRoots (2 * q) lam₂,
              (pairErr (subPrimes X H j₁) (subPrimes X H j₂) (2 * q) u +
               pairErr (subRoughs X z₀ H j₁) (subPrimes X H j₂) (2 * q) u +
               pairErr (subPrimes X H j₁) (subRoughs X z₀ H j₂) (2 * q) u +
               2 * pairErr (subRoughs X z₀ H j₁) (subRoughs X z₀ H j₂) (2 * q) u)) else 0) =
          ∑ j₁ ∈ Finset.range H, ∑ j₂ ∈ Finset.range H,
            ((if Nat.Coprime lam₂ q then (gaussPairMult2 M q lam₂ : ℝ) else 0) *
              ∑ u ∈ sqRoots (2 * q) lam₂, pairErr (subPrimes X H j₁) (subPrimes X H j₂) (2 * q) u +
             (if Nat.Coprime lam₂ q then (gaussPairMult2 M q lam₂ : ℝ) else 0) *
              ∑ u ∈ sqRoots (2 * q) lam₂, pairErr (subRoughs X z₀ H j₁) (subPrimes X H j₂) (2 * q) u +
             (if Nat.Coprime lam₂ q then (gaussPairMult2 M q lam₂ : ℝ) else 0) *
              ∑ u ∈ sqRoots (2 * q) lam₂, pairErr (subPrimes X H j₁) (subRoughs X z₀ H j₂) (2 * q) u +
             2 * ((if Nat.Coprime lam₂ q then (gaussPairMult2 M q lam₂ : ℝ) else 0) *
              ∑ u ∈ sqRoots (2 * q) lam₂, pairErr (subRoughs X z₀ H j₁) (subRoughs X z₀ H j₂) (2 * q) u)) := by
        intro q lam₂
        by_cases hcop : Nat.Coprime lam₂ q
        · rw [if_pos hcop]
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro j₁ _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro j₂ _
          simp_rw [if_pos hcop, Finset.sum_add_distrib, ← Finset.mul_sum]
          ring
        · rw [if_neg hcop]
          symm
          apply Finset.sum_eq_zero; intro j₁ _
          apply Finset.sum_eq_zero; intro j₂ _
          simp only [if_neg hcop, zero_mul, mul_zero, add_zero]
      simp_rw [hstep]
      conv_lhs => arg 2; ext q; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro j₁ _
      conv_lhs => arg 2; ext q; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro j₂ _
      simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hS4_rew]
    calc _ ≤ ∑ _j₁ ∈ Finset.range H, ∑ _j₂ ∈ Finset.range H,
            (K_l2 * Real.sqrt ((Q4 : ℝ) ^ ε * (M : ℝ) ^ 2 * (Real.log (Q : ℝ) + 1) * offdiagL2Term ε X z₀ M k Q₀)) := by
          apply Finset.sum_le_sum; intro j₁ hj₁
          apply Finset.sum_le_sum; intro j₂ hj₂
          have hj₁' := Finset.mem_range.mp hj₁
          have hj₂' := Finset.mem_range.mp hj₂
          have h1 := hS4_single j₁ j₂ hj₁' hj₂' _ _ (Or.inl rfl) (Or.inl rfl)
          have h2 := hS4_single j₁ j₂ hj₁' hj₂' _ _ (Or.inr rfl) (Or.inl rfl)
          have h3 := hS4_single j₁ j₂ hj₁' hj₂' _ _ (Or.inl rfl) (Or.inr rfl)
          have h4 := hS4_single j₁ j₂ hj₁' hj₂' _ _ (Or.inr rfl) (Or.inr rfl)
          dsimp only [K_l2]; linarith
      _ = K_l2 * T6 := by dsimp only [T6]; simp [Finset.sum_const]; ring
  -- Combine S1 + S2 + S3 + S4 under C_off * (T1 + T2 + T3 + T4 + T5 + T6)
  have hC1 : (38880 : ℝ) ≤ C_off := by
    have ha : 2 * max (92160 : ℝ) C_nc ≤ C_off := le_trans (le_max_left _ _) (le_max_left _ _)
    have hb : (92160 : ℝ) ≤ max (92160 : ℝ) C_nc := le_max_left _ _
    linarith
  have hC2 : (184320 : ℝ) ≤ C_off := by
    have ha : 2 * max (92160 : ℝ) C_nc ≤ C_off := le_trans (le_max_left _ _) (le_max_left _ _)
    have hb : (92160 : ℝ) ≤ max (92160 : ℝ) C_nc := le_max_left _ _
    linarith
  have hC3 : 2 * C_nc ≤ C_off := by
    have ha : 2 * max (92160 : ℝ) C_nc ≤ C_off := le_trans (le_max_left _ _) (le_max_left _ _)
    have hb : C_nc ≤ max (92160 : ℝ) C_nc := le_max_right _ _
    linarith
  have hC4 : (46080 : ℝ) ≤ C_off := by
    have : (368640 : ℝ) ≤ C_off := le_trans (le_max_right _ _) (le_max_left _ _)
    linarith
  have hC5 : (368640 : ℝ) ≤ C_off := le_trans (le_max_right _ _) (le_max_left _ _)
  have hC6 : K_l2 ≤ C_off := le_max_right _ _
  have hT1 : 0 ≤ T1 := by positivity
  have hT2 : 0 ≤ T2 := by positivity
  have hT3 : 0 ≤ T3 := by
    have hP2_ge1 : (1 : ℝ) ≤ (P₂ : ℝ) := by
      have := (box_params_ge hX).1; have := (box_params_ge hX).2.1; exact_mod_cast (by omega : 1 ≤ P₂)
    have hlogP2_nn : 0 ≤ Real.log (P₂ : ℝ) + 1 := by linarith [Real.log_nonneg hP2_ge1]
    have hE_nn : 0 ≤ E := by
      dsimp only [E]
      have : 0 ≤ Real.log (z₀ : ℝ) + 1 := by
        linarith [Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ z₀) : (1 : ℝ) ≤ (z₀ : ℝ))]
      positivity
    dsimp only [T3]; positivity
  have hT4 : 0 ≤ T4 := by positivity
  have hT5 : 0 ≤ T5 := by positivity
  have hT6 : 0 ≤ T6 := by positivity
  have hm1 := mul_le_mul_of_nonneg_right hC1 hT1
  have hm2 := mul_le_mul_of_nonneg_right hC2 hT2
  have hm3 := mul_le_mul_of_nonneg_right hC3 hT3
  have hm4 := mul_le_mul_of_nonneg_right hC4 hT4
  have hm5 := mul_le_mul_of_nonneg_right hC5 hT5
  have hm6 := mul_le_mul_of_nonneg_right hC6 hT6
  rw [hoff_eq]
  calc ∑ w₁ ∈ primaryPrimitiveSet M,
        ∑ w₂ ∈ (primaryPrimitiveSet M).filter (fun w₂ => detIm w₁ w₂ ≠ 0),
          |∑ z ∈ zBox X M, gaussWeight X z₀ H w₁ z * gaussWeight X z₀ H w₂ z|
      ≤ S1 + S2 + S3 + S4 := by rw [← hsplit4]; exact hgroup
    _ ≤ (38880 * T1 + 184320 * T2 + (2 * C_nc) * T3) + 46080 * T4 + 368640 * T5 + K_l2 * T6 :=
        by exact add_le_add (add_le_add (add_le_add hS1 hS2) hS3) hS4
    _ ≤ (C_off * T1 + C_off * T2 + C_off * T3) + C_off * T4 + C_off * T5 + C_off * T6 :=
        by exact add_le_add (add_le_add (add_le_add (add_le_add (add_le_add hm1 hm2) hm3) hm4) hm5) hm6
    _ = C_off * (T1 + T2 + T3 + T4 + T5 + T6) := by ring

/-- Parametric Type II comparison estimate between `boxPrimeCount` and `boxRoughSeqPiecewise`. -/
theorem prime_to_smooth_typeII_parametric (ε : ℝ) (hε : 0 < ε) :
    ∃ C_off : ℝ, 0 < C_off ∧ ∀ (X z₀ H M k Q₀ C_div C_gauss : ℕ) (B : ℝ) (α β : ℕ → ℝ),
      100000 ≤ X → 3 ≤ z₀ → z₀ ≤ boxP1 X → 1 ≤ H →
      4 * H ≤ boxP2 X - (boxP1 X - 1) → 1 ≤ M → 1 ≤ X / M → 2 ≤ Q₀ → Q₀ ≤ 2 * M →
      0 ≤ B → (∀ m, |α m| ≤ B) → (∀ r, |β r| ≤ B) →
      (∀ n ∈ Finset.Icc 2 X,
        ((Finset.Icc M (2 * M)).filter (fun m => α m ≠ 0 ∧ m ∣ n)).card ≤ C_div) →
      (∀ n ∈ Finset.Icc 2 X,
        ((primaryPrimitiveSet M).filter (fun w => α w.norm.natAbs ≠ 0 ∧ w.norm.natAbs ∣ n)).card ≤ C_gauss) →
      |∑ m ∈ Finset.Icc M (2 * M), ∑ r ∈ Finset.Icc 1 (X / M),
        if 2 ≤ m * r ∧ m * r ≤ X then
          α m * β r * ((boxPrimeCount X (m * r) : ℝ) - boxRoughSeqPiecewise X z₀ H (m * r))
        else 0| ≤
      B ^ 2 * ((C_div : ℝ) + (C_gauss : ℝ)) * (2 * (boxK X : ℝ) * (boxP2 X : ℝ) / (z₀ : ℝ)) +
      3 * B ^ 2 * Real.sqrt (((X / M : ℕ) : ℝ) *
        ((C_gauss : ℝ) * (boxK X : ℝ) * (boxP2 X : ℝ) + C_off * offdiagBoundTerm ε X z₀ H M k Q₀)) := by
  obtain ⟨C_off, hCoff_pos, hoff⟩ := offdiag_gauss_sum_bound ε hε
  refine ⟨C_off, hCoff_pos, fun X z₀ H M k Q₀ C_div C_gauss B α β hX hz₀ hz_le hH hLH hM hXM hQ₀ hQ₀Q hB hα hβ hC_div hC_gauss => ?_⟩
  let S_diff : ℝ := ∑ m ∈ Finset.Icc M (2 * M), ∑ r ∈ Finset.Icc 1 (X / M),
    if 2 ≤ m * r ∧ m * r ≤ X then
      α m * β r * ((boxPrimeCount X (m * r) : ℝ) - boxRoughSeqPiecewise X z₀ H (m * r))
    else 0
  let S_gauss : ℝ := ∑ z ∈ zBox X M, β z.norm.natAbs *
    ∑ w ∈ primaryPrimitiveSet M, α w.norm.natAbs * gaussWeight X z₀ H w z
  let Off_raw : ℝ := ∑ w₁ ∈ primaryPrimitiveSet M,
    ∑ w₂ ∈ (primaryPrimitiveSet M).filter (fun w₂ => detIm w₁ w₂ ≠ 0),
      |∑ z ∈ zBox X M, gaussWeight X z₀ H w₁ z * gaussWeight X z₀ H w₂ z|
  let Off_bnd : ℝ := C_off * offdiagBoundTerm ε X z₀ H M k Q₀
  let K_diag : ℝ := (C_gauss : ℝ) * (boxK X : ℝ) * (boxP2 X : ℝ)
  have h1 : |S_diff - S_gauss| ≤
      B ^ 2 * ((C_div : ℝ) + (C_gauss : ℝ)) * (2 * (boxK X : ℝ) * (boxP2 X : ℝ) / (z₀ : ℝ)) :=
    typeII_diff_sub_gauss_le hX hz₀ hz_le hH hM hB α β hα hβ hC_div hC_gauss
  have h2 : S_gauss ^ 2 ≤ B ^ 4 * ((zBox X M).card : ℝ) * (K_diag + Off_raw) :=
    gauss_bilinear_sq_le_diag_add_offdiag hX hz₀ hz_le hH hM hB α β hα hβ hC_gauss
  have h3 : Off_raw ≤ Off_bnd := hoff X z₀ H M k Q₀ hX hz₀ hz_le hH hLH hM hQ₀ hQ₀Q
  have hzcard : ((zBox X M).card : ℝ) ≤ 9 * ((X / M : ℕ) : ℝ) := by
    exact_mod_cast card_zBox_le hXM
  have hOff_nn : 0 ≤ Off_raw :=
    Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => abs_nonneg _))
  have hdiag_nn : 0 ≤ K_diag + Off_raw := add_nonneg (by positivity) hOff_nn
  have hrad_nn : 0 ≤ ((X / M : ℕ) : ℝ) * (K_diag + Off_bnd) :=
    mul_nonneg (Nat.cast_nonneg _) (le_trans hdiag_nn (add_le_add le_rfl h3))
  have hSgauss_sq : S_gauss ^ 2 ≤
      (3 * B ^ 2 * Real.sqrt (((X / M : ℕ) : ℝ) * (K_diag + Off_bnd))) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt hrad_nn]
    have hstep1 : B ^ 4 * ((zBox X M).card : ℝ) * (K_diag + Off_raw) ≤
        B ^ 4 * (9 * ((X / M : ℕ) : ℝ)) * (K_diag + Off_raw) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hzcard (by positivity)) hdiag_nn
    have hstep2 : B ^ 4 * (9 * ((X / M : ℕ) : ℝ)) * (K_diag + Off_raw) ≤
        (3 : ℝ) ^ 2 * (B ^ 2) ^ 2 * (((X / M : ℕ) : ℝ) * (K_diag + Off_bnd)) := by
      have hmul := mul_le_mul_of_nonneg_left (add_le_add (le_refl K_diag) h3)
        (show 0 ≤ B ^ 4 * (9 * ((X / M : ℕ) : ℝ)) by positivity)
      calc B ^ 4 * (9 * ((X / M : ℕ) : ℝ)) * (K_diag + Off_raw)
          ≤ B ^ 4 * (9 * ((X / M : ℕ) : ℝ)) * (K_diag + Off_bnd) := hmul
        _ = (3 : ℝ) ^ 2 * (B ^ 2) ^ 2 * (((X / M : ℕ) : ℝ) * (K_diag + Off_bnd)) := by ring
    exact le_trans h2 (le_trans hstep1 hstep2)
  have hSgauss_abs : |S_gauss| ≤ 3 * B ^ 2 * Real.sqrt (((X / M : ℕ) : ℝ) * (K_diag + Off_bnd)) := by
    apply le_of_pow_le_pow_left₀ (by norm_num : 2 ≠ 0) (by positivity)
    rw [sq_abs]; exact hSgauss_sq
  have htri : |S_diff| ≤ |S_diff - S_gauss| + |S_gauss| := by
    have := abs_add_le (S_diff - S_gauss) S_gauss
    simpa using this
  exact le_trans htri (add_le_add h1 hSgauss_abs)

end Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4
