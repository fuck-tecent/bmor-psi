import Mathlib
import Main
import Conjectures.Goldbach.Soundararajan2008Harper2012SmoothBombieriVinogradov.SmoothLower
import Conjectures.Goldbach.Maynard2025UniformApAndPascadiSmooth5over8.SmoothGrh
import Conjectures.Goldbach.Maynard2025UniformApAndPascadiSmooth5over8.Part3Aux
import Conjectures.Goldbach.Maynard2025UniformApAndPascadiSmooth5over8.Part3Boxes

namespace MaynardPascadi

open Complex Filter Finset SoundararajanHarperBV
open scoped BigOperators Classical

/-! ### 1. Exact statements of Part 2 and Part 3 -/

/-- Exact statement of Part 2 (Pascadi 2025 Theorem 1.5). -/
def Part2Stmt : Prop :=
  ∀ (a : ℤ), a ≠ 0 →
    ∀ (A ε : ℝ), 0 < A → 0 < ε →
      ∃ (C_exp C_bound : ℝ), 1 ≤ C_exp ∧ 0 < C_bound ∧
        ∀ (x y Q : ℝ),
          3 ≤ x →
          ((Real.log x) ^ C_exp) ≤ y → y ≤ (x ^ (1 / C_exp)) →
          1 ≤ Q → Q ≤ (x ^ (((5 : ℝ) / 8) - ε)) →
          (let Smooth : Finset ℕ :=
             (Finset.Icc 1 ⌊x⌋₊).filter (fun n : ℕ => ∀ p : ℕ, p.Prime → p ∣ n → (p : ℝ) ≤ y);
           ∑ q ∈ (Finset.Icc 1 ⌊Q⌋₊).filter (fun q : ℕ => Nat.Coprime q (Int.natAbs a)),
             |((Smooth.filter (fun n : ℕ => ((q : ℤ) ∣ ((n : ℤ) - a)))).card : ℝ) -
              ((Smooth.filter (fun n : ℕ => Nat.Coprime n q)).card : ℝ) / (Nat.totient q : ℝ)| ≤
           C_bound * (Smooth.card : ℝ) / ((Real.log x) ^ A))

/-- Exact statement of Part 3 (Fouvry-Tenenbaum-Drappeau wide smooth BV). -/
def Part3Stmt : Prop :=
  ∀ (a : ℤ), a ≠ 0 →
    ∀ (A ε : ℝ), 0 < A → 0 < ε →
      ∃ (B_exp C_ft : ℝ), 0 < B_exp ∧ 0 < C_ft ∧
        ∀ (x y Q : ℝ),
          3 ≤ x →
          Real.exp ((Real.log x) ^ (((2 : ℝ) / 3) + ε)) ≤ y → y ≤ x →
          1 ≤ Q → Q ≤ Real.sqrt x / ((Real.log x) ^ B_exp) →
          (let Smooth : Finset ℕ :=
             (Finset.Icc 1 ⌊x⌋₊).filter (fun n : ℕ => ∀ p : ℕ, p.Prime → p ∣ n → (p : ℝ) ≤ y);
           ∑ q ∈ (Finset.Icc 1 ⌊Q⌋₊).filter (fun q : ℕ => Nat.Coprime q (Int.natAbs a)),
             |((Smooth.filter (fun n : ℕ => ((q : ℤ) ∣ ((n : ℤ) - a)))).card : ℝ) -
              ((Smooth.filter (fun n : ℕ => Nat.Coprime n q)).card : ℝ) / (Nat.totient q : ℝ)| ≤
           C_ft * (Smooth.card : ℝ) / ((Real.log x) ^ A))

/-! ### 2. Discrepancy triangle inequalities for set complements and disjoint unions -/

/-- Shorthand for the `L¹` AP discrepancy of a finite set `S ⊆ ℕ`. -/
noncomputable def apDisc (S : Finset ℕ) (Q : ℕ) (a : ℤ) : ℝ :=
  ∑ q ∈ (Finset.Icc 1 Q).filter (fun q : ℕ => Nat.Coprime q (Int.natAbs a)),
    |((S.filter (fun n : ℕ => (q : ℤ) ∣ ((n : ℤ) - a))).card : ℝ) -
      ((S.filter (fun n : ℕ => Nat.Coprime n q)).card : ℝ) / (Nat.totient q : ℝ)|

theorem apDisc_zero_at_one (S : Finset ℕ) (a : ℤ) : apDisc S 1 a = 0 := by
  unfold apDisc
  refine Finset.sum_eq_zero fun q hq => ?_
  have hq1 : q = 1 := by
    have := Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1; omega
  subst hq1
  simp

theorem apDisc_sdiff_le {U S : Finset ℕ} (hS : S ⊆ U) (Q : ℕ) (a : ℤ) :
    apDisc S Q a ≤ apDisc U Q a + apDisc (U \ S) Q a := by
  unfold apDisc
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun q _ => ?_
  have h1 : (U.filter (fun n : ℕ => (q : ℤ) ∣ ((n : ℤ) - a))).card =
      (S.filter (fun n : ℕ => (q : ℤ) ∣ ((n : ℤ) - a))).card +
      ((U \ S).filter (fun n : ℕ => (q : ℤ) ∣ ((n : ℤ) - a))).card := by
    have hdisj : Disjoint S (U \ S) := Finset.disjoint_sdiff
    have hunion : S ∪ (U \ S) = U := Finset.union_sdiff_of_subset hS
    conv_lhs => rw [← hunion]
    rw [Finset.filter_union, Finset.card_union_of_disjoint
      (hdisj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))]
  have h2 : (U.filter (fun n : ℕ => Nat.Coprime n q)).card =
      (S.filter (fun n : ℕ => Nat.Coprime n q)).card +
      ((U \ S).filter (fun n : ℕ => Nat.Coprime n q)).card := by
    have hdisj : Disjoint S (U \ S) := Finset.disjoint_sdiff
    have hunion : S ∪ (U \ S) = U := Finset.union_sdiff_of_subset hS
    conv_lhs => rw [← hunion]
    rw [Finset.filter_union, Finset.card_union_of_disjoint
      (hdisj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))]
  have h1R : ((U.filter (fun n : ℕ => (q : ℤ) ∣ ((n : ℤ) - a))).card : ℝ) =
      ((S.filter (fun n : ℕ => (q : ℤ) ∣ ((n : ℤ) - a))).card : ℝ) +
      (((U \ S).filter (fun n : ℕ => (q : ℤ) ∣ ((n : ℤ) - a))).card : ℝ) := by exact_mod_cast h1
  have h2R : ((U.filter (fun n : ℕ => Nat.Coprime n q)).card : ℝ) =
      ((S.filter (fun n : ℕ => Nat.Coprime n q)).card : ℝ) +
      (((U \ S).filter (fun n : ℕ => Nat.Coprime n q)).card : ℝ) := by exact_mod_cast h2
  have hEq : ((S.filter (fun n : ℕ => (q : ℤ) ∣ ((n : ℤ) - a))).card : ℝ) -
      ((S.filter (fun n : ℕ => Nat.Coprime n q)).card : ℝ) / (Nat.totient q : ℝ) =
      (((U.filter (fun n : ℕ => (q : ℤ) ∣ ((n : ℤ) - a))).card : ℝ) -
        ((U.filter (fun n : ℕ => Nat.Coprime n q)).card : ℝ) / (Nat.totient q : ℝ)) -
      ((((U \ S).filter (fun n : ℕ => (q : ℤ) ∣ ((n : ℤ) - a))).card : ℝ) -
        (((U \ S).filter (fun n : ℕ => Nat.Coprime n q)).card : ℝ) / (Nat.totient q : ℝ)) := by
    rw [h1R, h2R, add_div]; ring
  rw [hEq]
  exact abs_sub _ _

theorem apDisc_union_le {S₁ S₂ : Finset ℕ} (hdisj : Disjoint S₁ S₂) (Q : ℕ) (a : ℤ) :
    apDisc (S₁ ∪ S₂) Q a ≤ apDisc S₁ Q a + apDisc S₂ Q a := by
  unfold apDisc
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun q _ => ?_
  have h1 : ((S₁ ∪ S₂).filter (fun n : ℕ => (q : ℤ) ∣ ((n : ℤ) - a))).card =
      (S₁.filter (fun n : ℕ => (q : ℤ) ∣ ((n : ℤ) - a))).card +
      (S₂.filter (fun n : ℕ => (q : ℤ) ∣ ((n : ℤ) - a))).card := by
    rw [Finset.filter_union, Finset.card_union_of_disjoint
      (hdisj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))]
  have h2 : ((S₁ ∪ S₂).filter (fun n : ℕ => Nat.Coprime n q)).card =
      (S₁.filter (fun n : ℕ => Nat.Coprime n q)).card +
      (S₂.filter (fun n : ℕ => Nat.Coprime n q)).card := by
    rw [Finset.filter_union, Finset.card_union_of_disjoint
      (hdisj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))]
  have h1R : (((S₁ ∪ S₂).filter (fun n : ℕ => (q : ℤ) ∣ ((n : ℤ) - a))).card : ℝ) =
      ((S₁.filter (fun n : ℕ => (q : ℤ) ∣ ((n : ℤ) - a))).card : ℝ) +
      ((S₂.filter (fun n : ℕ => (q : ℤ) ∣ ((n : ℤ) - a))).card : ℝ) := by exact_mod_cast h1
  have h2R : (((S₁ ∪ S₂).filter (fun n : ℕ => Nat.Coprime n q)).card : ℝ) =
      ((S₁.filter (fun n : ℕ => Nat.Coprime n q)).card : ℝ) +
      ((S₂.filter (fun n : ℕ => Nat.Coprime n q)).card : ℝ) := by exact_mod_cast h2
  have hEq : (((S₁ ∪ S₂).filter (fun n : ℕ => (q : ℤ) ∣ ((n : ℤ) - a))).card : ℝ) -
      (((S₁ ∪ S₂).filter (fun n : ℕ => Nat.Coprime n q)).card : ℝ) / (Nat.totient q : ℝ) =
      (((S₁.filter (fun n : ℕ => (q : ℤ) ∣ ((n : ℤ) - a))).card : ℝ) -
        ((S₁.filter (fun n : ℕ => Nat.Coprime n q)).card : ℝ) / (Nat.totient q : ℝ)) +
      (((S₂.filter (fun n : ℕ => (q : ℤ) ∣ ((n : ℤ) - a))).card : ℝ) -
        ((S₂.filter (fun n : ℕ => Nat.Coprime n q)).card : ℝ) / (Nat.totient q : ℝ)) := by
    rw [h1R, h2R, add_div]; ring
  rw [hEq]
  exact abs_add_le _ _

theorem apDisc_biUnion_le {ι : Type*} (I : Finset ι) (F : ι → Finset ℕ)
    (hdisj : (I : Set ι).PairwiseDisjoint F) (Q : ℕ) (a : ℤ) :
    apDisc (I.biUnion F) Q a ≤ ∑ i ∈ I, apDisc (F i) Q a := by
  induction I using Finset.induction_on with
  | empty => simp [apDisc]
  | @insert i s his ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert his]
    have hdisj_is : Disjoint (F i) (s.biUnion F) := by
      rw [Finset.disjoint_biUnion_right]
      intro j hj
      exact hdisj (Finset.mem_insert_self i s) (Finset.mem_insert_of_mem hj) (fun h => his (h ▸ hj))
    have hdisj_s : (s : Set ι).PairwiseDisjoint F :=
      hdisj.subset (by intro x hx; exact Finset.mem_insert_of_mem hx)
    linarith [apDisc_union_le hdisj_is Q a, ih hdisj_s]

/-! ### 3. Geometric box partition of `(Icc 1 N) \ smoothSet x y` -/

private theorem smooth_complement_partition
    (x y Δ : ℝ) (N J : ℕ) (hN_eq : N = ⌊x⌋₊) (hN1 : 1 ≤ N)
    (hy4 : 4 ≤ y) (hΔ0 : 0 < Δ) (hΔ_half : Δ ≤ 1 / 2)
    (hΔy : 1 ≤ Δ * y) (hPJ : (N : ℝ) < y * (1 + Δ) ^ J) :
    let P : ℕ → ℝ := fun j => y * (1 + Δ) ^ j
    let L : ℕ → ℕ := fun j => ⌊P j⌋₊
    let U : ℕ → ℕ := fun j => min N ⌊P (j + 1)⌋₊
    let M_len : ℕ → ℕ := fun j => N / (⌊P (j + 1)⌋₊ + 1)
    let P_set : ℕ → Finset ℕ := fun j => (Finset.Icc (L j + 1) (U j)).filter Nat.Prime
    let M_set : ℕ → Finset ℕ := fun j =>
      (Finset.Icc 1 (M_len j)).filter (fun m : ℕ => ∀ p ∈ m.primeFactors, p ≤ L j)
    let B_img : ℕ → Finset ℕ := fun j => (P_set j ×ˢ M_set j).image (fun pm => pm.1 * pm.2)
    let T_set : Finset ℕ := (Finset.Icc 1 N) \ smoothSet x y
    let R_bad : Finset ℕ := T_set \ (Finset.range J).biUnion B_img
    (∀ j ∈ Finset.range J, B_img j ⊆ T_set) ∧
    ((Finset.range J : Set ℕ).PairwiseDisjoint B_img) ∧
    (R_bad.card : ℝ) ≤ 7 * Δ * (N : ℝ) * (Real.log (N : ℝ) + 1) + 2 := by
  intro P L U M_len P_set M_set B_img T_set R_bad
  have hP_mono : ∀ j₁ j₂, j₁ ≤ j₂ → P j₁ ≤ P j₂ := fun j₁ j₂ h => by
    dsimp only [P]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith) h) (by linarith)
  have hL_mono : ∀ j₁ j₂, j₁ ≤ j₂ → L j₁ ≤ L j₂ := fun j₁ j₂ h => Nat.floor_mono (hP_mono j₁ j₂ h)
  have hPy_le : ∀ j, y ≤ P j := fun j => by
    have := hP_mono 0 j (Nat.zero_le j); simpa [P] using this
  -- 1. Each B_img j ⊆ T_set
  have hB_sub : ∀ j ∈ Finset.range J, B_img j ⊆ T_set := by
    intro j _ n hn
    obtain ⟨pm, hpm, rfl⟩ := Finset.mem_image.mp hn
    obtain ⟨hp, hm⟩ := Finset.mem_product.mp hpm
    obtain ⟨hpI, hpr⟩ := Finset.mem_filter.mp hp
    obtain ⟨hmI, _⟩ := Finset.mem_filter.mp hm
    have hp_gt : L j + 1 ≤ pm.1 := (Finset.mem_Icc.mp hpI).1
    have hp_le : pm.1 ≤ ⌊P (j + 1)⌋₊ := le_trans (Finset.mem_Icc.mp hpI).2 (min_le_right _ _)
    have hm1 : 1 ≤ pm.2 := (Finset.mem_Icc.mp hmI).1
    have hm_le : pm.2 ≤ N / (⌊P (j + 1)⌋₊ + 1) := (Finset.mem_Icc.mp hmI).2
    have hprod_le : pm.1 * pm.2 ≤ N := by
      calc pm.1 * pm.2 ≤ (⌊P (j + 1)⌋₊ + 1) * (N / (⌊P (j + 1)⌋₊ + 1)) :=
            Nat.mul_le_mul (by omega) hm_le
        _ ≤ N := Nat.mul_div_le N _
    have hprod_pos : 1 ≤ pm.1 * pm.2 := Nat.mul_pos hpr.pos (by omega)
    have hnot_sm : pm.1 * pm.2 ∉ smoothSet x y := by
      intro hsm
      have hpy := (Finset.mem_filter.mp hsm).2 pm.1 hpr (dvd_mul_right pm.1 pm.2)
      have hPj_lt : P j < (pm.1 : ℝ) := by
        have h1 : P j < (L j : ℝ) + 1 := Nat.lt_floor_add_one (P j)
        have h2 : (L j : ℝ) + 1 ≤ (pm.1 : ℝ) := by exact_mod_cast hp_gt
        linarith
      linarith [hPy_le j]
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_Icc.mpr ⟨hprod_pos, hprod_le⟩, hnot_sm⟩
  -- 2. Pairwise disjointness of B_img
  have hB_disj : (Finset.range J : Set ℕ).PairwiseDisjoint B_img := by
    intro j₁ _ j₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro n hn₁ hn₂
    obtain ⟨pm₁, hpm₁, rfl⟩ := Finset.mem_image.mp hn₁
    obtain ⟨pm₂, hpm₂, hEq⟩ := Finset.mem_image.mp hn₂
    have hcase : ∀ (a b : ℕ) (p₁ m₁ p₂ m₂ : ℕ), a < b →
        (p₁, m₁) ∈ P_set a ×ˢ M_set a → (p₂, m₂) ∈ P_set b ×ˢ M_set b →
        p₁ * m₁ = p₂ * m₂ → False := by
      intro a b p₁ m₁ p₂ m₂ hab h1 h2 heq
      obtain ⟨hp₁, hm₁⟩ := Finset.mem_product.mp h1
      obtain ⟨hp₂, hm₂⟩ := Finset.mem_product.mp h2
      have hpr₁ : p₁.Prime := (Finset.mem_filter.mp hp₁).2
      have hpr₂ : p₂.Prime := (Finset.mem_filter.mp hp₂).2
      have hp₁_le : p₁ ≤ ⌊P (a + 1)⌋₊ := le_trans (Finset.mem_Icc.mp (Finset.mem_filter.mp hp₁).1).2 (min_le_right _ _)
      have hL_le : ⌊P (a + 1)⌋₊ ≤ L b := hL_mono (a + 1) b (by omega)
      have hp₂_gt : L b + 1 ≤ p₂ := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp₂).1).1
      have hlt : p₁ < p₂ := by omega
      have hdvd : p₂ ∣ p₁ * m₁ := heq ▸ dvd_mul_right p₂ m₂
      rcases hpr₂.dvd_mul.mp hdvd with hdp | hdm
      · have := (Nat.prime_dvd_prime_iff_eq hpr₂ hpr₁).mp hdp; omega
      · have hm₁_pos : 1 ≤ m₁ := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm₁).1).1
        have hmem : p₂ ∈ m₁.primeFactors := Nat.mem_primeFactors.mpr ⟨hpr₂, hdm, by omega⟩
        have hle : p₂ ≤ L a := (Finset.mem_filter.mp hm₁).2 p₂ hmem
        have hLa_le : L a ≤ L b := hL_mono a b (by omega)
        omega
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hcase j₁ j₂ pm₁.1 pm₁.2 pm₂.1 pm₂.2 hlt hpm₁ hpm₂ hEq.symm
    · exact hcase j₂ j₁ pm₂.1 pm₂.2 pm₁.1 pm₁.2 hgt hpm₂ hpm₁ hEq
  -- 3. Cardinality bound on R_bad via E_bdry ∪ E_coll
  set E_bdry : Finset ℕ := (Finset.Icc 1 N).filter (fun n : ℕ => (N : ℝ) / (1 + 2 * Δ) < (n : ℝ))
  set E_coll : Finset ℕ := (Finset.range J).biUnion (fun j =>
    (Finset.Icc (L j + 1) (U j) ×ˢ Finset.Icc (L j + 1) (U j)).biUnion (fun ab =>
      (Finset.Icc 1 N).filter (fun n : ℕ => ab.1 * ab.2 ∣ n)))
  have hR_sub : R_bad ⊆ E_bdry ∪ E_coll := by
    intro n hn
    obtain ⟨hnT, hn_not_bi⟩ := Finset.mem_sdiff.mp hn
    obtain ⟨hnI, hn_not_sm⟩ := Finset.mem_sdiff.mp hnT
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hnI).1
    have hnN : n ≤ N := (Finset.mem_Icc.mp hnI).2
    have hex_p : ∃ p₀ ∈ n.primeFactors, y < (p₀ : ℝ) := by
      by_contra hall
      push Not at hall
      apply hn_not_sm
      refine Finset.mem_filter.mpr ⟨hN_eq ▸ hnI, fun p hp hpdvd => ?_⟩
      exact hall p (Nat.mem_primeFactors.mpr ⟨hp, hpdvd, by omega⟩)
    obtain ⟨p₀, hp₀_mem, hp₀_gt⟩ := hex_p
    have hpf_ne : n.primeFactors.Nonempty := ⟨p₀, hp₀_mem⟩
    set p : ℕ := n.primeFactors.max' hpf_ne
    have hp_mem : p ∈ n.primeFactors := Finset.max'_mem n.primeFactors hpf_ne
    have hp_pr : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
    have hp_dvd : p ∣ n := Nat.dvd_of_mem_primeFactors hp_mem
    have hp_gt_y : y < (p : ℝ) := lt_of_lt_of_le hp₀_gt (by exact_mod_cast Finset.le_max' _ p₀ hp₀_mem)
    have hp_le_N : p ≤ N := (Nat.le_of_dvd (by omega) hp_dvd).trans hnN
    -- Choose unique j < J with P j < p ≤ P (j + 1)
    set S_idx := (Finset.range J).filter (fun k => P k < (p : ℝ))
    have h0_mem : 0 ∈ S_idx := by
      have hJpos : 0 < J := by
        by_contra hJ0
        have hJeq : J = 0 := by omega
        rw [hJeq] at hPJ; simp only [pow_zero, mul_one] at hPJ
        have : (p : ℝ) ≤ (N : ℝ) := by exact_mod_cast hp_le_N
        linarith
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hJpos, by simpa [P] using hp_gt_y⟩
    set j : ℕ := S_idx.max' ⟨0, h0_mem⟩
    have hj_mem : j ∈ S_idx := Finset.max'_mem S_idx ⟨0, h0_mem⟩
    have hjJ : j < J := Finset.mem_range.mp (Finset.mem_filter.mp hj_mem).1
    have hPj_lt : P j < (p : ℝ) := (Finset.mem_filter.mp hj_mem).2
    have hp_le_Pj1 : (p : ℝ) ≤ P (j + 1) := by
      by_cases hj1J : j + 1 < J
      · by_contra hgt
        have hgt' : P (j + 1) < (p : ℝ) := lt_of_not_ge hgt
        have hmem1 : j + 1 ∈ S_idx := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj1J, hgt'⟩
        have hle := Finset.le_max' S_idx (j + 1) hmem1
        omega
      · have hj1_ge : J ≤ j + 1 := by omega
        have h1 : (p : ℝ) ≤ (N : ℝ) := by exact_mod_cast hp_le_N
        have h2 : P J ≤ P (j + 1) := hP_mono J (j + 1) hj1_ge
        linarith
    have hp_in_P : p ∈ P_set j := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨?_, le_min hp_le_N (Nat.le_floor hp_le_Pj1)⟩, hp_pr⟩
      have hfl : L j < p := (Nat.floor_lt (by linarith [hPy_le j])).mpr hPj_lt
      omega
    set m : ℕ := n / p
    have hpm_eq : p * m = n := Nat.mul_div_cancel' hp_dvd
    have hm1 : 1 ≤ m := Nat.div_pos (Nat.le_of_dvd (by omega) hp_dvd) hp_pr.pos
    have hm_not_M : m ∉ M_set j := by
      intro hmM
      apply hn_not_bi
      exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_range.mpr hjJ,
        Finset.mem_image.mpr ⟨(p, m), Finset.mem_product.mpr ⟨hp_in_P, hmM⟩, hpm_eq⟩⟩
    by_cases hm_big : M_len j < m
    · apply Finset.mem_union_left
      refine Finset.mem_filter.mpr ⟨hnI, ?_⟩
      have hN_lt : N < (⌊P (j + 1)⌋₊ + 1) * m := by
        have h1 : N < (⌊P (j + 1)⌋₊ + 1) * (M_len j + 1) := Nat.lt_mul_div_succ N (Nat.succ_pos _)
        have h2 : (⌊P (j + 1)⌋₊ + 1) * (M_len j + 1) ≤ (⌊P (j + 1)⌋₊ + 1) * m :=
          Nat.mul_le_mul_left _ (by omega)
        omega
      have hNR_lt : (N : ℝ) < ((⌊P (j + 1)⌋₊ : ℝ) + 1) * (m : ℝ) := by exact_mod_cast hN_lt
      have hPj1_le : (⌊P (j + 1)⌋₊ : ℝ) + 1 ≤ (1 + 2 * Δ) * P j := by
        have hfl : (⌊P (j + 1)⌋₊ : ℝ) ≤ P (j + 1) := Nat.floor_le (by linarith [hPy_le (j + 1)])
        have h1 : P (j + 1) = (1 + Δ) * P j := by dsimp only [P]; rw [pow_succ]; ring
        have h2 : 1 ≤ Δ * P j := hΔy.trans (mul_le_mul_of_nonneg_left (hPy_le j) hΔ0.le)
        linarith
      have hprod_cast : (p : ℝ) * (m : ℝ) = (n : ℝ) := by exact_mod_cast hpm_eq
      rw [div_lt_iff₀ (by linarith)]
      calc (N : ℝ) < ((⌊P (j + 1)⌋₊ : ℝ) + 1) * (m : ℝ) := hNR_lt
        _ ≤ ((1 + 2 * Δ) * P j) * (m : ℝ) := mul_le_mul_of_nonneg_right hPj1_le (Nat.cast_nonneg m)
        _ < ((1 + 2 * Δ) * (p : ℝ)) * (m : ℝ) := by
            have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
            have h12 : 0 < 1 + 2 * Δ := by linarith
            exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hPj_lt h12) hm_pos
        _ = (n : ℝ) * (1 + 2 * Δ) := by rw [← hprod_cast]; ring
    · have hm_le : m ≤ M_len j := le_of_not_gt hm_big
      have hex_p' : ∃ p' ∈ m.primeFactors, L j < p' := by
        by_contra hall
        push Not at hall
        exact hm_not_M (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hm1, hm_le⟩, hall⟩)
      obtain ⟨p', hp'_mem, hp'_gt⟩ := hex_p'
      have hp'_dvd_m : p' ∣ m := Nat.dvd_of_mem_primeFactors hp'_mem
      have hp'_in_n : p' ∈ n.primeFactors := Nat.mem_primeFactors.mpr
        ⟨Nat.prime_of_mem_primeFactors hp'_mem, hp'_dvd_m.trans (hpm_eq ▸ dvd_mul_left m p), by omega⟩
      have hp'_le_p : p' ≤ p := Finset.le_max' n.primeFactors p' hp'_in_n
      have hp'_in_I : p' ∈ Finset.Icc (L j + 1) (U j) :=
        Finset.mem_Icc.mpr ⟨by omega, hp'_le_p.trans (Finset.mem_Icc.mp (Finset.mem_filter.mp hp_in_P).1).2⟩
      have hp_in_I : p ∈ Finset.Icc (L j + 1) (U j) := (Finset.mem_filter.mp hp_in_P).1
      apply Finset.mem_union_right
      exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_range.mpr hjJ,
        Finset.mem_biUnion.mpr ⟨(p, p'), Finset.mem_product.mpr ⟨hp_in_I, hp'_in_I⟩,
          Finset.mem_filter.mpr ⟨hnI, hpm_eq ▸ mul_dvd_mul_left p hp'_dvd_m⟩⟩⟩
  have hE_bdry : (E_bdry.card : ℝ) ≤ 2 * Δ * (N : ℝ) + 2 := by
    have hsub : E_bdry ⊆ Finset.Icc (⌊(N : ℝ) / (1 + 2 * Δ)⌋₊ + 1) N := by
      intro n hn
      obtain ⟨hnI, hgt⟩ := Finset.mem_filter.mp hn
      have hfl : ⌊(N : ℝ) / (1 + 2 * Δ)⌋₊ < n := (Nat.floor_lt (by positivity)).mpr hgt
      exact Finset.mem_Icc.mpr ⟨by omega, (Finset.mem_Icc.mp hnI).2⟩
    have hcard : E_bdry.card ≤ N - ⌊(N : ℝ) / (1 + 2 * Δ)⌋₊ := by
      calc E_bdry.card ≤ (Finset.Icc (⌊(N : ℝ) / (1 + 2 * Δ)⌋₊ + 1) N).card := Finset.card_le_card hsub
        _ = N - ⌊(N : ℝ) / (1 + 2 * Δ)⌋₊ := by simp
    have hfl_le : ⌊(N : ℝ) / (1 + 2 * Δ)⌋₊ ≤ N := Nat.floor_le_of_le
      (div_le_self (Nat.cast_nonneg N) (by linarith))
    have hcast : (E_bdry.card : ℝ) ≤ (N : ℝ) - (⌊(N : ℝ) / (1 + 2 * Δ)⌋₊ : ℝ) := by
      have h1 : (E_bdry.card : ℝ) ≤ ((N - ⌊(N : ℝ) / (1 + 2 * Δ)⌋₊ : ℕ) : ℝ) := by exact_mod_cast hcard
      rwa [Nat.cast_sub hfl_le] at h1
    have hfl_gt : (N : ℝ) / (1 + 2 * Δ) - 1 < (⌊(N : ℝ) / (1 + 2 * Δ)⌋₊ : ℝ) := by
      linarith [Nat.lt_floor_add_one ((N : ℝ) / (1 + 2 * Δ))]
    have hdiff : (N : ℝ) - (N : ℝ) / (1 + 2 * Δ) ≤ 2 * Δ * (N : ℝ) := by
      have h1 : (N : ℝ) - (N : ℝ) / (1 + 2 * Δ) = (2 * Δ * (N : ℝ)) / (1 + 2 * Δ) := by
        field_simp [(show 1 + 2 * Δ ≠ 0 by linarith)]; ring
      rw [h1]
      exact div_le_self (by positivity) (by linarith)
    linarith
  have hE_coll : (E_coll.card : ℝ) ≤ 4 * Δ * (N : ℝ) * (Real.log (N : ℝ) + 1) := by
    have hcard_bi : (E_coll.card : ℝ) ≤ ∑ j ∈ Finset.range J,
        ∑ ab ∈ Finset.Icc (L j + 1) (U j) ×ˢ Finset.Icc (L j + 1) (U j),
          (((Finset.Icc 1 N).filter (fun n : ℕ => ab.1 * ab.2 ∣ n)).card : ℝ) := by
      have hnat : E_coll.card ≤ ∑ j ∈ Finset.range J,
          ∑ ab ∈ Finset.Icc (L j + 1) (U j) ×ˢ Finset.Icc (L j + 1) (U j),
            ((Finset.Icc 1 N).filter (fun n : ℕ => ab.1 * ab.2 ∣ n)).card :=
        (Finset.card_biUnion_le).trans (Finset.sum_le_sum fun _ _ => Finset.card_biUnion_le)
      exact_mod_cast hnat
    have hstep1 : ∑ j ∈ Finset.range J,
        ∑ ab ∈ Finset.Icc (L j + 1) (U j) ×ˢ Finset.Icc (L j + 1) (U j),
          (((Finset.Icc 1 N).filter (fun n : ℕ => ab.1 * ab.2 ∣ n)).card : ℝ) ≤
        (N : ℝ) * ∑ j ∈ Finset.range J,
          (∑ a ∈ Finset.Icc (L j + 1) (U j), (1 : ℝ) / (a : ℝ)) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      rw [Finset.sum_product, sq, Finset.sum_mul_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun a ha => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun b hb => ?_
      have ha1 : 1 ≤ a := by have := (Finset.mem_Icc.mp ha).1; omega
      have hb1 : 1 ≤ b := by have := (Finset.mem_Icc.mp hb).1; omega
      have hab1 : 1 ≤ a * b := Nat.mul_pos (by omega) (by omega)
      rw [filter_dvd_Icc_eq_image N (a * b) hab1]
      have hcard_le : (((Finset.Icc 1 (N / (a * b))).image (fun k => a * b * k)).card : ℝ) ≤
          (N : ℝ) / ((a * b : ℕ) : ℝ) := by
        have h1 : ((Finset.Icc 1 (N / (a * b))).image (fun k => a * b * k)).card ≤ N / (a * b) :=
          Finset.card_image_le.trans (by simp)
        exact (Nat.cast_le.mpr h1).trans Nat.cast_div_le
      calc _ ≤ (N : ℝ) / ((a * b : ℕ) : ℝ) := hcard_le
        _ = (N : ℝ) * ((1 : ℝ) / (a : ℝ) * ((1 : ℝ) / (b : ℝ))) := by push_cast; ring
    have hper_j : ∀ j ∈ Finset.range J,
        ∑ a ∈ Finset.Icc (L j + 1) (U j), (1 : ℝ) / (a : ℝ) ≤ 4 * Δ := by
      intro j _
      have hPj4 : 4 ≤ P j := le_trans hy4 (hPy_le j)
      have hLj_ge : P j / 2 ≤ (L j : ℝ) := by linarith [Nat.lt_floor_add_one (P j)]
      have hterm : ∀ a ∈ Finset.Icc (L j + 1) (U j), (1 : ℝ) / (a : ℝ) ≤ 2 / P j := by
        intro a ha
        have ha_gt : P j / 2 ≤ (a : ℝ) := by
          have : (L j : ℝ) ≤ (a : ℝ) := by
            have := (Finset.mem_Icc.mp ha).1; exact_mod_cast (show L j ≤ a by omega)
          linarith
        calc (1 : ℝ) / (a : ℝ) ≤ 1 / (P j / 2) := one_div_le_one_div_of_le (by linarith) ha_gt
          _ = 2 / P j := by ring
      have hcard_le : ((Finset.Icc (L j + 1) (U j)).card : ℝ) ≤ 2 * Δ * P j := by
        by_cases hLU : L j ≤ U j
        · have h1 : (Finset.Icc (L j + 1) (U j)).card = U j - L j := by simp
          rw [h1, Nat.cast_sub hLU]
          have hU_le : (U j : ℝ) ≤ P (j + 1) :=
            (Nat.cast_le.mpr (min_le_right _ _)).trans (Nat.floor_le (by linarith [hPy_le (j + 1)]))
          have hL_gt : P j - 1 < (L j : ℝ) := by linarith [Nat.lt_floor_add_one (P j)]
          have hPj1 : P (j + 1) = (1 + Δ) * P j := by dsimp only [P]; rw [pow_succ]; ring
          have h1_le : 1 ≤ Δ * P j := hΔy.trans (mul_le_mul_of_nonneg_left (hPy_le j) hΔ0.le)
          linarith
        · have hemp : Finset.Icc (L j + 1) (U j) = ∅ := Finset.Icc_eq_empty (by omega)
          rw [hemp, Finset.card_empty, Nat.cast_zero]
          positivity
      calc ∑ a ∈ Finset.Icc (L j + 1) (U j), (1 : ℝ) / (a : ℝ)
          ≤ ∑ _a ∈ Finset.Icc (L j + 1) (U j), (2 / P j) := Finset.sum_le_sum hterm
        _ = ((Finset.Icc (L j + 1) (U j)).card : ℝ) * (2 / P j) := by simp
        _ ≤ (2 * Δ * P j) * (2 / P j) := mul_le_mul_of_nonneg_right hcard_le (by positivity)
        _ = 4 * Δ := by field_simp [(show P j ≠ 0 by linarith)]; ring
    have hdisj_I : (Finset.range J : Set ℕ).PairwiseDisjoint (fun j => Finset.Icc (L j + 1) (U j)) := by
      intro j₁ _ j₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro a ha₁ ha₂
      have h1 := Finset.mem_Icc.mp ha₁
      have h2 := Finset.mem_Icc.mp ha₂
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have : U j₁ ≤ L j₂ := (min_le_right _ _).trans (hL_mono (j₁ + 1) j₂ (by omega))
        omega
      · have : U j₂ ≤ L j₁ := (min_le_right _ _).trans (hL_mono (j₂ + 1) j₁ (by omega))
        omega
    have hsum_I : ∑ j ∈ Finset.range J, ∑ a ∈ Finset.Icc (L j + 1) (U j), (1 : ℝ) / (a : ℝ) ≤
        Real.log (N : ℝ) + 1 := by
      rw [← Finset.sum_biUnion hdisj_I]
      have hsub : (Finset.range J).biUnion (fun j => Finset.Icc (L j + 1) (U j)) ⊆ Finset.Icc 1 N := by
        intro a ha
        obtain ⟨j, _, haI⟩ := Finset.mem_biUnion.mp ha
        have h1 := Finset.mem_Icc.mp haI
        exact Finset.mem_Icc.mpr ⟨by omega, h1.2.trans (min_le_left _ _)⟩
      exact (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)).trans
        (sum_inv_Icc_le N hN1)
    have hstep2 : ∑ j ∈ Finset.range J, (∑ a ∈ Finset.Icc (L j + 1) (U j), (1 : ℝ) / (a : ℝ)) ^ 2 ≤
        4 * Δ * (Real.log (N : ℝ) + 1) := by
      calc ∑ j ∈ Finset.range J, (∑ a ∈ Finset.Icc (L j + 1) (U j), (1 : ℝ) / (a : ℝ)) ^ 2
          ≤ ∑ j ∈ Finset.range J, (4 * Δ) * (∑ a ∈ Finset.Icc (L j + 1) (U j), (1 : ℝ) / (a : ℝ)) := by
            refine Finset.sum_le_sum fun j hj => ?_
            rw [sq]
            exact mul_le_mul_of_nonneg_right (hper_j j hj)
              (Finset.sum_nonneg fun _ _ => by positivity)
        _ = (4 * Δ) * ∑ j ∈ Finset.range J, ∑ a ∈ Finset.Icc (L j + 1) (U j), (1 : ℝ) / (a : ℝ) :=
            (Finset.mul_sum _ _ _).symm
        _ ≤ 4 * Δ * (Real.log (N : ℝ) + 1) := mul_le_mul_of_nonneg_left hsum_I (by positivity)
    calc (E_coll.card : ℝ)
        ≤ (N : ℝ) * ∑ j ∈ Finset.range J,
            (∑ a ∈ Finset.Icc (L j + 1) (U j), (1 : ℝ) / (a : ℝ)) ^ 2 := hcard_bi.trans hstep1
      _ ≤ (N : ℝ) * (4 * Δ * (Real.log (N : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_left hstep2 (Nat.cast_nonneg N)
      _ = 4 * Δ * (N : ℝ) * (Real.log (N : ℝ) + 1) := by ring
  have hR_card : (R_bad.card : ℝ) ≤ (E_bdry.card : ℝ) + (E_coll.card : ℝ) := by
    have hnat : R_bad.card ≤ E_bdry.card + E_coll.card :=
      (Finset.card_le_card hR_sub).trans (Finset.card_union_le _ _)
    exact_mod_cast hnat
  have hlogN_nn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast hN1)
  have h2le : 2 * Δ * (N : ℝ) ≤ 3 * Δ * (N : ℝ) * (Real.log (N : ℝ) + 1) := by
    have hnn : 0 ≤ Δ * (N : ℝ) := by positivity
    nlinarith
  exact ⟨hB_sub, hB_disj, by linarith⟩

/-! ### 4. Large-`y` smooth BV (`x^δ ≤ y ≤ x`, `Q ≤ √x / (log x)^B_exp`) -/

set_option maxHeartbeats 2400000 in
/-- Smooth BV in the polynomial-smoothness range `x^δ ≤ y ≤ x` for `Q ≤ √x / (log x)^B_exp`. -/
theorem smooth_large_y_discrepancy (a : ℤ) (A δ : ℝ)
    (hA : 0 < A) (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ (B_exp C_big : ℝ), 0 < B_exp ∧ 0 < C_big ∧
      ∀ (x y Q : ℝ), 3 ≤ x → x ^ δ ≤ y → y ≤ x →
        1 ≤ Q → Q ≤ Real.sqrt x / (Real.log x) ^ B_exp →
        apDisc (smoothSet x y) ⌊Q⌋₊ a ≤
          C_big * ((smoothSet x y).card : ℝ) / (Real.log x) ^ A := by
  obtain ⟨C_p1, hC_p1, hAP⟩ := grh_prime_Icc_ap_error
  obtain ⟨C_p2, hC_p2, hChar⟩ := grh_prime_Icc_char_bound
  set C_p : ℝ := max C_p1 C_p2
  have hC_p : 0 < C_p := lt_of_lt_of_le hC_p1 (le_max_left _ _)
  obtain ⟨c_low, hc_low, X_low, _hX_low16, hLow⟩ :=
    SoundararajanHarperBV.psiSmooth_lower (δ / 2) (by positivity) (by linarith)
  set K_box : ℝ := 2 * A + 20
  set C₁ : ℝ := 6 * A + 64
  set R_exp : ℝ := 3 * A + 32
  set B_exp : ℝ := 9 * A + 120
  have hev : ∀ᶠ x : ℝ in atTop,
      (Real.log x) ^ K_box ≤ x ^ (δ / 2) / 4 ∧
      (Real.log x) ^ (12 * A + 220) ≤ x ^ (δ / 4) ∧
      (Real.log x) ^ (A + 10) ≤ Real.sqrt x ∧
      (Real.log x) ^ (12 * A + 220) ≤ x ^ (δ / 2) ∧
      (16 : ℝ) ≤ (Real.log x) ^ R_exp ∧
      (4 : ℝ) ≤ Real.log x := by
    have h1 := (isLittleO_log_rpow_rpow_atTop K_box (show 0 < δ / 2 by positivity)).bound
      (show (0 : ℝ) < 1 / 4 by norm_num)
    have h2 := (isLittleO_log_rpow_rpow_atTop (12 * A + 220) (show 0 < δ / 4 by positivity)).bound
      (show (0 : ℝ) < 1 by norm_num)
    have h3 := (isLittleO_log_rpow_rpow_atTop (A + 10) (show (0 : ℝ) < 1 / 2 by norm_num)).bound
      (show (0 : ℝ) < 1 by norm_num)
    have h4 := (isLittleO_log_rpow_rpow_atTop (12 * A + 220) (show 0 < δ / 2 by positivity)).bound
      (show (0 : ℝ) < 1 by norm_num)
    have h5 : ∀ᶠ x : ℝ in atTop, (16 : ℝ) ≤ (Real.log x) ^ R_exp :=
      ((tendsto_rpow_atTop (show 0 < R_exp by positivity)).comp Real.tendsto_log_atTop).eventually_ge_atTop 16
    have h6 : ∀ᶠ x : ℝ in atTop, (4 : ℝ) ≤ Real.log x :=
      Real.tendsto_log_atTop.eventually_ge_atTop 4
    filter_upwards [h1, h2, h3, h4, h5, h6, eventually_ge_atTop (16 : ℝ)] with x hx1 hx2 hx3 hx4 hx5 hx6 hx16
    have hlog_nn : 0 ≤ Real.log x := by linarith
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hlog_nn _),
      Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _)] at hx1 hx2 hx3 hx4
    rw [one_mul] at hx2 hx3 hx4
    rw [← Real.sqrt_eq_rpow] at hx3
    refine ⟨by linarith, hx2, hx3, hx4, hx5, hx6⟩
  obtain ⟨X_ev, hX_ev⟩ := eventually_atTop.mp hev
  let X_big : ℝ := max (max X_ev (max (X_low : ℝ) (a.natAbs : ℝ))) (max (Real.exp 4) 100)
  have hX_big3 : 3 ≤ X_big := by
    have : (100 : ℝ) ≤ X_big := le_trans (le_max_right _ _) (le_max_right _ _)
    linarith
  let C_triv : ℝ := 2 * X_big ^ 2 * (Real.log X_big) ^ A
  let C_asym : ℝ := (20000 * C_p + 200000) / c_low
  refine ⟨B_exp, max C_asym (max C_triv 1), by positivity, by positivity, ?_⟩
  intro x y Q hx hy_low hy_high hQ1 hQ_ub
  by_cases hbig : X_big ≤ x
  · have hx_ev : X_ev ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hbig
    have hx_low : (X_low : ℝ) ≤ x :=
      le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _))) hbig
    have hx_a : (a.natAbs : ℝ) ≤ x :=
      le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _))) hbig
    have hx100 : 100 ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hbig
    have hxpos : 0 < x := by linarith
    set ℓ : ℝ := Real.log x
    obtain ⟨hlogK, hlogBig4, hlogSqrt, hlogBig2, hlogR16, hlog4⟩ := hX_ev x hx_ev
    change ℓ ^ K_box ≤ x ^ (δ / 2) / 4 at hlogK
    change ℓ ^ (12 * A + 220) ≤ x ^ (δ / 4) at hlogBig4
    change ℓ ^ (A + 10) ≤ Real.sqrt x at hlogSqrt
    change ℓ ^ (12 * A + 220) ≤ x ^ (δ / 2) at hlogBig2
    change (16 : ℝ) ≤ ℓ ^ R_exp at hlogR16
    change (4 : ℝ) ≤ ℓ at hlog4
    have hℓpos : 0 < ℓ := by linarith
    have hℓ1 : 1 ≤ ℓ := by linarith
    set N : ℕ := ⌊x⌋₊
    set Q_int : ℕ := ⌊Q⌋₊
    have hN_le_x : (N : ℝ) ≤ x := Nat.floor_le hxpos.le
    have hx_lt_N1 : x < (N : ℝ) + 1 := Nat.lt_floor_add_one x
    have hN_ge_half : x / 2 ≤ (N : ℝ) := by linarith
    have hN1 : 1 ≤ N := by
      have : (1 : ℝ) ≤ (N : ℝ) := by linarith
      exact_mod_cast this
    have hN_low : X_low ≤ N := Nat.le_floor hx_low
    have hQ_int1 : 1 ≤ Q_int := (Nat.one_le_floor_iff Q).mpr hQ1
    have hQ_int_le : (Q_int : ℝ) ≤ Q := Nat.floor_le (by linarith)
    have hQ_le_sqrt : Q ≤ Real.sqrt x :=
      hQ_ub.trans (div_le_self (Real.sqrt_nonneg _) (Real.one_le_rpow hℓ1 (by positivity)))
    have hQ_le_x : Q ≤ x := by
      calc Q ≤ Real.sqrt x := hQ_le_sqrt
        _ ≤ Real.sqrt (x ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
        _ = x := Real.sqrt_sq hxpos.le
    -- Step A: Lower bound on smoothSet card via psiSmooth_lower (δ / 2)
    have hxδ2_ge4 : 4 ≤ x ^ (δ / 2) := by
      have hK1 : 1 ≤ ℓ ^ K_box := Real.one_le_rpow hℓ1 (by positivity)
      linarith
    have hy_ge16 : 16 ≤ y := by
      have hsq : x ^ δ = x ^ (δ / 2) * x ^ (δ / 2) := by
        rw [← Real.rpow_add hxpos]; congr 1; ring
      nlinarith
    have hSmooth_low : (c_low / 2) * x ≤ ((smoothSet x y).card : ℝ) := by
      have hY_le_N : ⌊y⌋₊ ≤ N := Nat.floor_mono hy_high
      have hN_pow : (N : ℝ) ^ (δ / 2) ≤ (⌊y⌋₊ : ℝ) := by
        have h1 : (N : ℝ) ^ (δ / 2) ≤ x ^ (δ / 2) :=
          Real.rpow_le_rpow (Nat.cast_nonneg N) hN_le_x (by positivity)
        have h2 : x ^ (δ / 2) ≤ x ^ δ / 2 := by
          have hsq : x ^ δ = x ^ (δ / 2) * x ^ (δ / 2) := by
            rw [← Real.rpow_add hxpos]; congr 1; ring
          nlinarith
        have h3 : y / 2 ≤ (⌊y⌋₊ : ℝ) := by linarith [Nat.lt_floor_add_one y]
        linarith
      have hpsi := hLow N ⌊y⌋₊ hN_low hN_pow hY_le_N
      have hcard_eq : psiSmooth N ⌊y⌋₊ = ((smoothSet x y).card : ℝ) := by
        rw [smoothSet_eq_primeFactors x y (by linarith)]
        unfold psiSmooth isSmooth
        congr 2; ext n; simp [N]
      rw [hcard_eq] at hpsi
      nlinarith
    -- Step B: If Q_int = 1, discrepancy is identically 0
    by_cases hQ2 : Q_int < 2
    · have hQeq1 : Q_int = 1 := by omega
      rw [hQeq1, apDisc_zero_at_one]
      positivity
    have hQ_ge2 : 2 ≤ Q_int := by omega
    -- Step C: Geometric partition parameters
    set Δ : ℝ := ℓ ^ (-K_box)
    have hΔ0 : 0 < Δ := Real.rpow_pos_of_pos hℓpos _
    have hΔ_half : Δ ≤ 1 / 2 := by
      rw [show Δ = (ℓ ^ K_box)⁻¹ from Real.rpow_neg hℓpos.le K_box]
      have h1 : (2 : ℝ) ≤ ℓ ^ K_box := by
        calc (2 : ℝ) ≤ ℓ := by linarith
          _ = ℓ ^ (1 : ℝ) := (Real.rpow_one ℓ).symm
          _ ≤ ℓ ^ K_box := Real.rpow_le_rpow_of_exponent_le hℓ1 (by dsimp only [K_box]; linarith)
      exact (inv_anti₀ (by norm_num) h1).trans_eq (by norm_num)
    have hΔy : 1 ≤ Δ * y := by
      have h1 : 4 * ℓ ^ K_box ≤ x ^ (δ / 2) := by linarith
      have h2 : x ^ (δ / 2) ≤ y :=
        (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)).trans hy_low
      have h3 : ℓ ^ K_box ≤ y := by linarith
      rw [show Δ = (ℓ ^ K_box)⁻¹ from Real.rpow_neg hℓpos.le K_box]
      rw [inv_mul_eq_div]
      exact (one_le_div (Real.rpow_pos_of_pos hℓpos K_box)).mpr h3
    have hlog1Δ : Δ / 2 ≤ Real.log (1 + Δ) := by
      have h1 := Real.one_sub_inv_le_log_of_pos (show 0 < 1 + Δ by linarith)
      have h2 : Δ / 2 ≤ 1 - (1 + Δ)⁻¹ := by
        have hEq : 1 - (1 + Δ)⁻¹ = Δ / (1 + Δ) := by
          field_simp [(show 1 + Δ ≠ 0 by linarith)]; ring
        rw [hEq]
        exact div_le_div_of_nonneg_left hΔ0.le (by linarith) (by linarith)
      linarith
    set J : ℕ := ⌈ℓ / Real.log (1 + Δ)⌉₊ + 1
    have hlog1Δ_pos : 0 < Real.log (1 + Δ) := by linarith
    have hPJ : (N : ℝ) < y * (1 + Δ) ^ J := by
      have hJ_gt : ℓ / Real.log (1 + Δ) < (J : ℝ) := by
        have h1 : ℓ / Real.log (1 + Δ) ≤ (⌈ℓ / Real.log (1 + Δ)⌉₊ : ℝ) := Nat.le_ceil _
        have h2 : (J : ℝ) = (⌈ℓ / Real.log (1 + Δ)⌉₊ : ℝ) + 1 := by simp [J]
        linarith
      have hmul : ℓ < (J : ℝ) * Real.log (1 + Δ) := (div_lt_iff₀ hlog1Δ_pos).mp hJ_gt
      have hexp : x < (1 + Δ) ^ J := by
        calc x = Real.exp ℓ := (Real.exp_log hxpos).symm
          _ < Real.exp ((J : ℝ) * Real.log (1 + Δ)) := Real.exp_lt_exp.mpr hmul
          _ = (1 + Δ) ^ (J : ℝ) := by
              rw [Real.rpow_def_of_pos (by linarith : (0 : ℝ) < 1 + Δ), mul_comm]
          _ = (1 + Δ) ^ J := Real.rpow_natCast _ _
      have hy1 : 1 ≤ y := by linarith
      nlinarith
    have hJ_le : (J : ℝ) ≤ 4 * ℓ ^ (2 * A + 21) := by
      have hceil : (⌈ℓ / Real.log (1 + Δ)⌉₊ : ℝ) < ℓ / Real.log (1 + Δ) + 1 :=
        Nat.ceil_lt_add_one (by positivity)
      have hdiv : ℓ / Real.log (1 + Δ) ≤ 2 * ℓ / Δ := by
        calc ℓ / Real.log (1 + Δ) ≤ ℓ / (Δ / 2) :=
              div_le_div_of_nonneg_left hℓpos.le (by positivity) hlog1Δ
          _ = 2 * ℓ / Δ := by ring
      have hℓΔ : ℓ / Δ = ℓ ^ (2 * A + 21) := by
        rw [show Δ = (ℓ ^ K_box)⁻¹ from Real.rpow_neg hℓpos.le K_box, div_inv_eq_mul]
        conv_lhs => arg 1; rw [← Real.rpow_one ℓ]
        rw [← Real.rpow_add hℓpos]; congr 1; dsimp only [K_box]; ring
      have hpow1 : 1 ≤ ℓ ^ (2 * A + 21) := Real.one_le_rpow hℓ1 (by positivity)
      have hJcast : (J : ℝ) = (⌈ℓ / Real.log (1 + Δ)⌉₊ : ℝ) + 1 := by simp [J]
      have h2ℓΔ : 2 * ℓ / Δ = 2 * ℓ ^ (2 * A + 21) := by rw [mul_div_assoc, hℓΔ]
      linarith
    -- Apply partition lemma
    set P : ℕ → ℝ := fun j => y * (1 + Δ) ^ j
    set L : ℕ → ℕ := fun j => ⌊P j⌋₊
    set U : ℕ → ℕ := fun j => min N ⌊P (j + 1)⌋₊
    set M_len : ℕ → ℕ := fun j => N / (⌊P (j + 1)⌋₊ + 1)
    set P_set : ℕ → Finset ℕ := fun j => (Finset.Icc (L j + 1) (U j)).filter Nat.Prime
    set M_set : ℕ → Finset ℕ := fun j =>
      (Finset.Icc 1 (M_len j)).filter (fun m : ℕ => ∀ p ∈ m.primeFactors, p ≤ L j)
    set B_img : ℕ → Finset ℕ := fun j => (P_set j ×ˢ M_set j).image (fun pm => pm.1 * pm.2)
    set T_set : Finset ℕ := (Finset.Icc 1 N) \ smoothSet x y
    set R_bad : Finset ℕ := T_set \ (Finset.range J).biUnion B_img
    obtain ⟨hB_sub, hB_disj, hR_card⟩ :=
      smooth_complement_partition x y Δ N J rfl hN1 (by linarith) hΔ0 hΔ_half hΔy hPJ
    change ∀ j ∈ Finset.range J, B_img j ⊆ T_set at hB_sub
    change (Finset.range J : Set ℕ).PairwiseDisjoint B_img at hB_disj
    change (R_bad.card : ℝ) ≤ 7 * Δ * (N : ℝ) * (Real.log (N : ℝ) + 1) + 2 at hR_card
    -- Step D: Decompose apDisc (smoothSet x y) ≤ apDisc (Icc 1 N) + ∑ apDisc (B_img j) + apDisc R_bad
    have hdisc_split : apDisc (smoothSet x y) Q_int a ≤
        apDisc (Finset.Icc 1 N) Q_int a +
        (∑ j ∈ Finset.range J, apDisc (B_img j) Q_int a) +
        apDisc R_bad Q_int a := by
      have hsm_sub : smoothSet x y ⊆ Finset.Icc 1 N := Finset.filter_subset _ _
      have hbi_sub : (Finset.range J).biUnion B_img ⊆ T_set :=
        Finset.biUnion_subset.mpr hB_sub
      have hT_eq : T_set = (Finset.range J).biUnion B_img ∪ R_bad :=
        (Finset.union_sdiff_of_subset hbi_sub).symm
      have h1 := apDisc_sdiff_le hsm_sub Q_int a
      have h2 : apDisc T_set Q_int a ≤
          apDisc ((Finset.range J).biUnion B_img) Q_int a + apDisc R_bad Q_int a := by
        rw [hT_eq]
        exact apDisc_union_le Finset.disjoint_sdiff Q_int a
      have h3 := apDisc_biUnion_le (Finset.range J) B_img hB_disj Q_int a
      linarith
    -- Step E: Bound each piece by O(x / ℓ^A)
    have hlogN_le : Real.log (N : ℝ) ≤ ℓ := Real.log_le_log (by positivity) hN_le_x
    have hlogQ_le : Real.log (Q_int : ℝ) ≤ ℓ := Real.log_le_log (by positivity) (hQ_int_le.trans hQ_le_x)
    have hlogQ_nn : 0 ≤ Real.log (Q_int : ℝ) := Real.log_nonneg (by exact_mod_cast hQ_int1)
    have hsqrt_div : Real.sqrt x ≤ x / ℓ ^ A := by
      rw [le_div_iff₀ (Real.rpow_pos_of_pos hℓpos A)]
      have h1 : ℓ ^ A ≤ ℓ ^ (A + 10) := Real.rpow_le_rpow_of_exponent_le hℓ1 (by linarith)
      have h2 : Real.sqrt x * ℓ ^ A ≤ Real.sqrt x * Real.sqrt x :=
        mul_le_mul_of_nonneg_left (h1.trans hlogSqrt) (Real.sqrt_nonneg _)
      rwa [Real.mul_self_sqrt hxpos.le] at h2
    -- E1: Full interval Icc 1 N
    have hIcc_bd : apDisc (Finset.Icc 1 N) Q_int a ≤ x / ℓ ^ A :=
      (ap_discrepancy_Icc_bound N Q_int a).trans ((hQ_int_le.trans hQ_le_sqrt).trans hsqrt_div)
    -- E2: Remainder R_bad
    have hR_bd : apDisc R_bad Q_int a ≤ 200 * x / ℓ ^ A := by
      have hR_sub_Icc : R_bad ⊆ Finset.Icc 1 N :=
        Finset.sdiff_subset.trans Finset.sdiff_subset
      have hsub_bd := ap_discrepancy_subset_bound R_bad N Q_int a hN1 hQ_int1 hR_sub_Icc
      have hR_card' : (R_bad.card : ℝ) ≤ 16 * x / ℓ ^ (2 * A + 19) := by
        have hΔ_eq : Δ * ℓ = ℓ ^ (-(2 * A + 19)) := by
          dsimp only [Δ, K_box]
          conv_lhs => arg 2; rw [← Real.rpow_one ℓ]
          rw [← Real.rpow_add hℓpos]; congr 1; ring
        have h1 : 7 * Δ * (N : ℝ) * (Real.log (N : ℝ) + 1) ≤ 14 * x / ℓ ^ (2 * A + 19) := by
          have hlog1 : Real.log (N : ℝ) + 1 ≤ 2 * ℓ := by linarith
          calc 7 * Δ * (N : ℝ) * (Real.log (N : ℝ) + 1)
              ≤ 7 * Δ * x * (2 * ℓ) := by gcongr
            _ = 14 * x * (Δ * ℓ) := by ring
            _ = 14 * x / ℓ ^ (2 * A + 19) := by
                rw [hΔ_eq, Real.rpow_neg hℓpos.le, div_eq_mul_inv]
        have h2 : (2 : ℝ) ≤ 2 * x / ℓ ^ (2 * A + 19) := by
          rw [le_div_iff₀ (Real.rpow_pos_of_pos hℓpos _)]
          have hle1 : ℓ ^ (2 * A + 19) ≤ ℓ ^ (12 * A + 220) :=
            Real.rpow_le_rpow_of_exponent_le hℓ1 (by linarith)
          have hle2 : x ^ (δ / 2) ≤ x :=
            (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)).trans_eq (Real.rpow_one x)
          linarith
        rw [mul_div_assoc] at h1 h2 ⊢
        linarith
      have hM_le : ((N + a.natAbs : ℕ) : ℝ) ≤ 2 * x := by push_cast; linarith
      have hlogM_le : Real.log ((N + a.natAbs : ℕ) : ℝ) + 1 ≤ 2 * ℓ := by
        have h1 : Real.log ((N + a.natAbs : ℕ) : ℝ) ≤ Real.log (2 * x) :=
          Real.log_le_log (by exact_mod_cast (show 0 < N + a.natAbs by omega)) hM_le
        have h2 : Real.log (2 * x) = Real.log 2 + ℓ := Real.log_mul (by norm_num) hxpos.ne'
        have h3 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
        linarith
      have hcs_bd : Real.sqrt (2 * (R_bad.card : ℝ)) *
          Real.sqrt (((N + a.natAbs : ℕ) : ℝ) * (Real.log ((N + a.natAbs : ℕ) : ℝ) + 1) ^ 3) ≤
          32 * x / ℓ ^ A := by
        have hsq1 : 2 * (R_bad.card : ℝ) ≤ 32 * x / ℓ ^ (2 * A + 19) := by
          rw [mul_div_assoc]
          have hr' := hR_card'
          rw [mul_div_assoc] at hr'
          linarith only [hr']
        have hsq2 : ((N + a.natAbs : ℕ) : ℝ) * (Real.log ((N + a.natAbs : ℕ) : ℝ) + 1) ^ 3 ≤
            16 * x * ℓ ^ 3 := by
          calc _ ≤ (2 * x) * (2 * ℓ) ^ 3 := by gcongr
            _ = 16 * x * ℓ ^ 3 := by ring
        have hprod : (32 * x / ℓ ^ (2 * A + 19)) * (16 * x * ℓ ^ 3) ≤ (32 * x / ℓ ^ A) ^ 2 := by
          have hdiv : ℓ ^ 3 / ℓ ^ (2 * A + 19) ≤ (ℓ ^ A) ^ (-2 : ℝ) := by
            rw [← Real.rpow_natCast ℓ 3, ← Real.rpow_sub hℓpos, ← Real.rpow_mul hℓpos.le]
            exact Real.rpow_le_rpow_of_exponent_le hℓ1 (by push_cast; linarith)
          have hpow2 : (ℓ ^ A) ^ (-2 : ℝ) = ((ℓ ^ A) ^ 2)⁻¹ := by
            rw [Real.rpow_neg (Real.rpow_pos_of_pos hℓpos A).le, Real.rpow_two]
          rw [hpow2] at hdiv
          have hEq : (32 * x / ℓ ^ (2 * A + 19)) * (16 * x * ℓ ^ 3) =
              512 * x ^ 2 * (ℓ ^ 3 / ℓ ^ (2 * A + 19)) := by ring
          rw [hEq, div_pow, div_eq_mul_inv]
          calc 512 * x ^ 2 * (ℓ ^ 3 / ℓ ^ (2 * A + 19))
              ≤ 512 * x ^ 2 * ((ℓ ^ A) ^ 2)⁻¹ := mul_le_mul_of_nonneg_left hdiv (by positivity)
            _ ≤ (32 * x) ^ 2 * ((ℓ ^ A) ^ 2)⁻¹ := by
                have : 512 * x ^ 2 ≤ (32 * x) ^ 2 := by nlinarith
                exact mul_le_mul_of_nonneg_right this (by positivity)
        have hsq_le : (Real.sqrt (2 * (R_bad.card : ℝ)) *
            Real.sqrt (((N + a.natAbs : ℕ) : ℝ) * (Real.log ((N + a.natAbs : ℕ) : ℝ) + 1) ^ 3)) ^ 2 ≤
            (32 * x / ℓ ^ A) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
          exact (mul_le_mul hsq1 hsq2 (by positivity) (by positivity)).trans hprod
        exact le_of_sq_le_sq hsq_le (by positivity)
      have hthird : 4 * (R_bad.card : ℝ) * (Real.log (Q_int : ℝ) + 1) ≤ 128 * x / ℓ ^ A := by
        have h1 : Real.log (Q_int : ℝ) + 1 ≤ 2 * ℓ := by linarith
        have h2 : ℓ / ℓ ^ (2 * A + 19) ≤ 1 / ℓ ^ A := by
          rw [div_le_div_iff₀ (Real.rpow_pos_of_pos hℓpos _) (Real.rpow_pos_of_pos hℓpos _), one_mul]
          conv_lhs => arg 1; rw [← Real.rpow_one ℓ]
          rw [← Real.rpow_add hℓpos]
          exact Real.rpow_le_rpow_of_exponent_le hℓ1 (by linarith)
        calc 4 * (R_bad.card : ℝ) * (Real.log (Q_int : ℝ) + 1)
            ≤ 4 * (16 * x / ℓ ^ (2 * A + 19)) * (2 * ℓ) := by gcongr
          _ = 128 * x * (ℓ / ℓ ^ (2 * A + 19)) := by ring
          _ ≤ 128 * x * (1 / ℓ ^ A) := mul_le_mul_of_nonneg_left h2 (by positivity)
          _ = 128 * x / ℓ ^ A := by ring
      have hQ_bd : (Q_int : ℝ) ≤ x / ℓ ^ A := (hQ_int_le.trans hQ_le_sqrt).trans hsqrt_div
      have hcomb : apDisc R_bad Q_int a ≤
          (Q_int : ℝ) +
            Real.sqrt (2 * (R_bad.card : ℝ)) *
              Real.sqrt (((N + a.natAbs : ℕ) : ℝ) * (Real.log ((N + a.natAbs : ℕ) : ℝ) + 1) ^ 3) +
            4 * (R_bad.card : ℝ) * (Real.log (Q_int : ℝ) + 1) := hsub_bd
      have h161 : (1 : ℝ) * (x / ℓ ^ A) + 32 * x / ℓ ^ A + 128 * x / ℓ ^ A ≤ 200 * x / ℓ ^ A := by
        have : 0 ≤ x / ℓ ^ A := by positivity
        rw [mul_div_assoc, mul_div_assoc, mul_div_assoc]
        linarith
      linarith
    -- E3: Per-box bound for each j < J
    have hbox_bd : ∀ j ∈ Finset.range J,
        apDisc (B_img j) Q_int a ≤ (2000 * C_p + 20000) * x / ℓ ^ (3 * A + 25) := by
      intro j hj
      have hPj_ge : x ^ δ ≤ P j := by
        have h1 : (1 : ℝ) ≤ (1 + Δ) ^ j := one_le_pow₀ (by linarith)
        have h2 : y ≤ P j := by dsimp only [P]; nlinarith
        exact hy_low.trans h2
      have hPj16 : 16 ≤ P j := by
        have hsq : x ^ δ = x ^ (δ / 2) * x ^ (δ / 2) := by
          rw [← Real.rpow_add hxpos]; congr 1; ring
        nlinarith
      have hLj2 : 2 ≤ L j := Nat.le_floor (by push_cast; linarith)
      by_cases hLU : L j ≤ U j
      · have hUj_le_N : U j ≤ N := min_le_left _ _
        have hUj_le_x : (U j : ℝ) ≤ x := (Nat.cast_le.mpr hUj_le_N).trans hN_le_x
        have hlog2QU : Real.log (2 * (Q_int : ℝ) * (U j : ℝ)) ≤ 3 * ℓ := by
          have harg : 2 * (Q_int : ℝ) * (U j : ℝ) ≤ x ^ 3 := by
            have hq_le : (Q_int : ℝ) ≤ x := hQ_int_le.trans hQ_le_x
            have h1 : 2 * (Q_int : ℝ) * (U j : ℝ) ≤ 2 * x * x := by
              have hq_nn : (0 : ℝ) ≤ (Q_int : ℝ) := Nat.cast_nonneg _
              have hu_nn : (0 : ℝ) ≤ (U j : ℝ) := Nat.cast_nonneg _
              nlinarith
            have h2 : 2 * x * x ≤ x ^ 3 := by
              have h3 : x ^ 3 = x * x * x := by ring
              nlinarith
            linarith
          have hpos : 0 < 2 * (Q_int : ℝ) * (U j : ℝ) := by
            have : (2 : ℝ) ≤ (U j : ℝ) := by exact_mod_cast (show 2 ≤ U j by omega)
            positivity
          calc Real.log (2 * (Q_int : ℝ) * (U j : ℝ)) ≤ Real.log (x ^ 3) := Real.log_le_log hpos harg
            _ = 3 * ℓ := by rw [Real.log_pow]; push_cast; ring
        have hlog2QU_nn : 0 ≤ Real.log (2 * (Q_int : ℝ) * (U j : ℝ)) :=
          Real.log_nonneg (by
            have : (2 : ℝ) ≤ (U j : ℝ) := by exact_mod_cast (show 2 ≤ U j by omega)
            have : (1 : ℝ) ≤ (Q_int : ℝ) := by exact_mod_cast hQ_int1
            nlinarith)
        by_cases hCaseA : (M_len j : ℝ) ≤ ℓ ^ C₁
        · -- Case A: small M_len j via box_discrepancy_caseA
          have hA_ap := box_discrepancy_caseA C_p hC_p
            (fun q b L' U' hq hb hL' hLU' => (hAP q b L' U' hq hb hL' hLU').trans (by
              gcongr; exact le_max_left _ _))
            (L j) (U j) (M_len j) Q_int a hLj2 hLU hQ_int1 (M_set j) subset_rfl
          change apDisc (B_img j) Q_int a ≤
            (Q_int : ℝ) * ((M_set j).card : ℝ) *
              (C_p * Real.sqrt (U j : ℝ) * (Real.log (2 * (Q_int : ℝ) * (U j : ℝ))) ^ 2 +
                (2 * Real.log (Q_int : ℝ) + 1)) at hA_ap
          have hMcard : ((M_set j).card : ℝ) ≤ ℓ ^ C₁ := by
            have h1 : (M_set j).card ≤ M_len j :=
              (Finset.card_filter_le (Finset.Icc 1 (M_len j)) _).trans (by rw [Nat.card_Icc]; omega)
            exact (Nat.cast_le.mpr h1).trans hCaseA
          have hsqrtU : Real.sqrt (U j : ℝ) ≤ Real.sqrt x := Real.sqrt_le_sqrt hUj_le_x
          have hinner : C_p * Real.sqrt (U j : ℝ) * (Real.log (2 * (Q_int : ℝ) * (U j : ℝ))) ^ 2 +
              (2 * Real.log (Q_int : ℝ) + 1) ≤ (9 * C_p + 3) * Real.sqrt x * ℓ ^ 2 := by
            have h1 : C_p * Real.sqrt (U j : ℝ) * (Real.log (2 * (Q_int : ℝ) * (U j : ℝ))) ^ 2 ≤
                9 * C_p * Real.sqrt x * ℓ ^ 2 := by
              calc _ ≤ C_p * Real.sqrt x * (3 * ℓ) ^ 2 := by gcongr
                _ = 9 * C_p * Real.sqrt x * ℓ ^ 2 := by ring
            have h2 : 2 * Real.log (Q_int : ℝ) + 1 ≤ 3 * Real.sqrt x * ℓ ^ 2 := by
              have hsq1 : 1 ≤ Real.sqrt x := by
                rw [Real.le_sqrt zero_le_one hxpos.le]; linarith
              nlinarith
            linarith
          have hQ_ub' : (Q_int : ℝ) ≤ Real.sqrt x / ℓ ^ B_exp := hQ_int_le.trans hQ_ub
          calc apDisc (B_img j) Q_int a
              ≤ (Q_int : ℝ) * ((M_set j).card : ℝ) *
                  (C_p * Real.sqrt (U j : ℝ) * (Real.log (2 * (Q_int : ℝ) * (U j : ℝ))) ^ 2 +
                    (2 * Real.log (Q_int : ℝ) + 1)) := hA_ap
            _ ≤ (Real.sqrt x / ℓ ^ B_exp) * ℓ ^ C₁ * ((9 * C_p + 3) * Real.sqrt x * ℓ ^ 2) :=
                mul_le_mul (mul_le_mul hQ_ub' hMcard (Nat.cast_nonneg _) (by positivity))
                  hinner (by positivity) (by positivity)
            _ = (9 * C_p + 3) * (Real.sqrt x * Real.sqrt x) * (ℓ ^ C₁ * ℓ ^ 2 / ℓ ^ B_exp) := by ring
            _ = (9 * C_p + 3) * x * (ℓ ^ (C₁ + 2 - B_exp)) := by
                rw [Real.mul_self_sqrt hxpos.le, ← Real.rpow_natCast ℓ 2,
                  ← Real.rpow_add hℓpos, ← Real.rpow_sub hℓpos]; push_cast; ring
            _ ≤ (9 * C_p + 3) * x * ℓ ^ (-(3 * A + 25)) := by
                refine mul_le_mul_of_nonneg_left
                  (Real.rpow_le_rpow_of_exponent_le hℓ1 (by dsimp only [C₁, B_exp]; linarith))
                  (by positivity)
            _ = (9 * C_p + 3) * x / ℓ ^ (3 * A + 25) := by
                rw [Real.rpow_neg hℓpos.le, div_eq_mul_inv]
            _ ≤ (2000 * C_p + 20000) * x / ℓ ^ (3 * A + 25) :=
                div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hxpos.le) (by positivity)
        · -- Case B: large M_len j via box_discrepancy_caseB
          have hM_gt : ℓ ^ C₁ < (M_len j : ℝ) := not_le.mp hCaseA
          have hM1 : 1 ≤ M_len j := by
            have h1 : (1 : ℝ) ≤ ℓ ^ C₁ := Real.one_le_rpow hℓ1 (by positivity)
            have : (1 : ℝ) < (M_len j : ℝ) := lt_of_le_of_lt h1 hM_gt
            exact_mod_cast this.le
          set R₀ : ℕ := ⌊ℓ ^ R_exp⌋₊
          have hR₀2 : 2 ≤ R₀ := Nat.le_floor (by push_cast; linarith)
          have hR₀_le : (R₀ : ℝ) ≤ ℓ ^ R_exp := Nat.floor_le (by positivity)
          have hR₀_ge : ℓ ^ R_exp / 2 ≤ (R₀ : ℝ) := by linarith [Nat.lt_floor_add_one (ℓ ^ R_exp)]
          have hB_ap := box_discrepancy_caseB C_p hC_p
            (fun q _ χ L' U' hχ hL' hLU' => (hChar q χ L' U' hχ hL' hLU').trans (by
              gcongr; exact le_max_right _ _))
            (L j) (U j) (M_len j) Q_int R₀ a hLj2 hLU hM1 hQ_ge2 hR₀2 (M_set j) subset_rfl
          set P_len : ℕ := U j - L j
          change apDisc (B_img j) Q_int a ≤
            16 * (Real.log (Q_int : ℝ) + 1) ^ 2 *
              (C_p * ((R₀ : ℝ) ^ 2) * (M_len j : ℝ) * Real.sqrt (U j : ℝ) *
                  (Real.log (2 * (Q_int : ℝ) * (U j : ℝ))) ^ 2 +
                4 * (2 * Real.log (Q_int : ℝ) + 2) *
                  ((P_len : ℝ) * (M_len j : ℝ) / (R₀ : ℝ) +
                    (P_len : ℝ) * Real.sqrt (M_len j : ℝ) +
                    Real.sqrt (P_len : ℝ) * (M_len j : ℝ) +
                    (Q_int : ℝ) * Real.sqrt ((P_len : ℝ) * (M_len j : ℝ)))) +
            64 * ((P_len : ℝ) / (L j : ℝ)) * (Real.log (Q_int : ℝ) + 1) ^ 2 *
              Real.sqrt (Real.log (Q_int : ℝ) + 1) *
              (2 * (M_len j : ℝ) + ((Q_int : ℝ) / (L j : ℝ)) * Real.sqrt (M_len j : ℝ)) at hB_ap
          have hPj_le_Pj1 : P j ≤ P (j + 1) := by
            have h1 : P (j + 1) = (1 + Δ) * P j := by dsimp only [P]; rw [pow_succ]; ring
            nlinarith only [h1, hΔ0, hPj16]
          have hM_le_xP : (M_len j : ℝ) ≤ x / P j := by
            have h1 : (M_len j : ℝ) ≤ (N : ℝ) / ((⌊P (j + 1)⌋₊ + 1 : ℕ) : ℝ) := Nat.cast_div_le
            have h2 : P j ≤ ((⌊P (j + 1)⌋₊ + 1 : ℕ) : ℝ) := by
              push_cast; linarith only [hPj_le_Pj1, Nat.lt_floor_add_one (P (j + 1))]
            exact h1.trans (div_le_div₀ hxpos.le hN_le_x (by linarith only [hPj16]) h2)
          have hPlen_le : (P_len : ℝ) ≤ 2 * Δ * P j := by
            rw [show (P_len : ℝ) = (U j : ℝ) - (L j : ℝ) from Nat.cast_sub hLU]
            have hU_le : (U j : ℝ) ≤ P (j + 1) :=
              (Nat.cast_le.mpr (min_le_right _ _)).trans (Nat.floor_le (by linarith only [hPj16, hPj_le_Pj1]))
            have hL_gt : P j - 1 < (L j : ℝ) := by linarith only [Nat.lt_floor_add_one (P j)]
            have hPj1 : P (j + 1) = (1 + Δ) * P j := by dsimp only [P]; rw [pow_succ]; ring
            have hy_le_Pj : y ≤ P j := by
              have h1 : (1 : ℝ) ≤ (1 + Δ) ^ j := one_le_pow₀ (by linarith only [hΔ0])
              dsimp only [P]
              nlinarith only [h1, hy_ge16]
            have h1_le : 1 ≤ Δ * P j := hΔy.trans (mul_le_mul_of_nonneg_left hy_le_Pj hΔ0.le)
            linarith only [hU_le, hL_gt, hPj1, h1_le]
          have hPlen_le_2P : (P_len : ℝ) ≤ P j := by
            have h1 : 2 * Δ * P j ≤ P j := by nlinarith only [hΔ_half, hPj16]
            linarith only [hPlen_le, h1]
          have hPM_le : (P_len : ℝ) * (M_len j : ℝ) ≤ 2 * x := by
            calc (P_len : ℝ) * (M_len j : ℝ) ≤ (2 * Δ * P j) * (x / P j) :=
                  mul_le_mul hPlen_le hM_le_xP (Nat.cast_nonneg _) (by positivity)
              _ = 2 * Δ * x := by field_simp [(show P j ≠ 0 by linarith only [hPj16])]
              _ ≤ 2 * x := mul_le_mul_of_nonneg_right (by linarith only [hΔ_half]) hxpos.le
          have hU_le_2P : (U j : ℝ) ≤ 2 * P j := by
            have h1 : (U j : ℝ) ≤ P (j + 1) :=
              (Nat.cast_le.mpr (min_le_right _ _)).trans (Nat.floor_le (by linarith only [hPj16, hPj_le_Pj1]))
            have hPj1 : P (j + 1) = (1 + Δ) * P j := by dsimp only [P]; rw [pow_succ]; ring
            nlinarith only [h1, hPj1, hΔ_half, hPj16]
          have hM_sqrtU : (M_len j : ℝ) * Real.sqrt (U j : ℝ) ≤ 2 * x / x ^ (δ / 2) := by
            have hsqP : x ^ (δ / 2) ≤ Real.sqrt (P j) := by
              rw [Real.le_sqrt (by positivity) (by linarith), ← Real.rpow_two,
                ← Real.rpow_mul hxpos.le, show δ / 2 * 2 = δ by ring]
              exact hPj_ge
            calc (M_len j : ℝ) * Real.sqrt (U j : ℝ)
                ≤ (x / P j) * Real.sqrt (2 * P j) :=
                  mul_le_mul hM_le_xP (Real.sqrt_le_sqrt hU_le_2P) (Real.sqrt_nonneg _) (by positivity)
              _ = (x / (Real.sqrt (P j) * Real.sqrt (P j))) * (Real.sqrt 2 * Real.sqrt (P j)) := by
                  rw [Real.mul_self_sqrt (by linarith), Real.sqrt_mul (by norm_num)]
              _ = Real.sqrt 2 * x / Real.sqrt (P j) := by
                  field_simp [(Real.sqrt_pos.mpr (by linarith : 0 < P j)).ne']
              _ ≤ 2 * x / Real.sqrt (P j) := by
                  have hrt2 : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_iff]; norm_num
                  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hrt2 hxpos.le) (Real.sqrt_nonneg _)
              _ ≤ 2 * x / x ^ (δ / 2) :=
                  div_le_div_of_nonneg_left (by positivity) (by positivity) hsqP
          have hlogQ1_le : Real.log (Q_int : ℝ) + 1 ≤ 2 * ℓ := by linarith
          -- Bound each of the 6 pieces in box_discrepancy_caseB
          have hT1 : 16 * (Real.log (Q_int : ℝ) + 1) ^ 2 *
              (C_p * ((R₀ : ℝ) ^ 2) * (M_len j : ℝ) * Real.sqrt (U j : ℝ) *
                (Real.log (2 * (Q_int : ℝ) * (U j : ℝ))) ^ 2) ≤
              2000 * C_p * x / ℓ ^ (3 * A + 25) := by
            have hRsq : (R₀ : ℝ) ^ 2 ≤ ℓ ^ (2 * R_exp) := by
              calc (R₀ : ℝ) ^ 2 ≤ (ℓ ^ R_exp) ^ 2 := by gcongr
                _ = ℓ ^ (2 * R_exp) := by rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hℓpos.le]; congr 1; push_cast; ring
            have hpow_beat : ℓ ^ (2 * R_exp + 4) / x ^ (δ / 2) ≤ 1 / ℓ ^ (3 * A + 25) := by
              rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← Real.rpow_add hℓpos]
              exact (Real.rpow_le_rpow_of_exponent_le hℓ1
                (by dsimp only [R_exp]; linarith)).trans hlogBig2
            calc _ ≤ 16 * (2 * ℓ) ^ 2 * (C_p * ℓ ^ (2 * R_exp) * (2 * x / x ^ (δ / 2)) * (3 * ℓ) ^ 2) := by
                    have hmul1 : (M_len j : ℝ) * Real.sqrt (U j : ℝ) ≤ 2 * x / x ^ (δ / 2) := hM_sqrtU
                    have : C_p * ((R₀ : ℝ) ^ 2) * (M_len j : ℝ) * Real.sqrt (U j : ℝ) *
                        (Real.log (2 * (Q_int : ℝ) * (U j : ℝ))) ^ 2 =
                        C_p * ((R₀ : ℝ) ^ 2) * ((M_len j : ℝ) * Real.sqrt (U j : ℝ)) *
                        (Real.log (2 * (Q_int : ℝ) * (U j : ℝ))) ^ 2 := by ring
                    rw [this]
                    gcongr
              _ = 1152 * C_p * x * ((ℓ ^ (2 * R_exp) * ℓ ^ 4) / x ^ (δ / 2)) := by ring
              _ = 1152 * C_p * x * (ℓ ^ (2 * R_exp + 4) / x ^ (δ / 2)) := by
                    rw [← Real.rpow_natCast ℓ 4, ← Real.rpow_add hℓpos]; push_cast; ring
              _ ≤ 1152 * C_p * x * (1 / ℓ ^ (3 * A + 25)) :=
                    mul_le_mul_of_nonneg_left hpow_beat (by positivity)
              _ ≤ 2000 * C_p * x / ℓ ^ (3 * A + 25) := by
                    rw [mul_one_div]
                    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hxpos.le) (by positivity)
          have hFLS : 16 * (Real.log (Q_int : ℝ) + 1) ^ 2 * (4 * (2 * Real.log (Q_int : ℝ) + 2)) ≤
              1024 * ℓ ^ 3 := by
            have h1 : 2 * Real.log (Q_int : ℝ) + 2 ≤ 4 * ℓ := by linarith
            calc _ ≤ 16 * (2 * ℓ) ^ 2 * (4 * (4 * ℓ)) := by gcongr
              _ = 1024 * ℓ ^ 3 := by ring
          have hPM_R : (P_len : ℝ) * (M_len j : ℝ) / (R₀ : ℝ) ≤ 4 * x / ℓ ^ (3 * A + 32) := by
            calc _ ≤ (2 * x) / (ℓ ^ R_exp / 2) :=
                  div_le_div₀ (by positivity) hPM_le (by positivity) hR₀_ge
              _ = 4 * x / ℓ ^ (3 * A + 32) := by dsimp only [R_exp]; ring
          have hP_sqrtM : (P_len : ℝ) * Real.sqrt (M_len j : ℝ) ≤ 2 * x / ℓ ^ (3 * A + 32) := by
            have hsqM : ℓ ^ (3 * A + 32) ≤ Real.sqrt (M_len j : ℝ) := by
              rw [Real.le_sqrt (by positivity) (Nat.cast_nonneg _), ← Real.rpow_two,
                ← Real.rpow_mul hℓpos.le, show (3 * A + 32) * 2 = C₁ by dsimp only [C₁]; ring]
              exact hM_gt.le
            have hM_pos : (0 : ℝ) < Real.sqrt (M_len j : ℝ) :=
              Real.sqrt_pos.mpr (by exact_mod_cast (show 0 < M_len j by omega))
            calc (P_len : ℝ) * Real.sqrt (M_len j : ℝ)
                = ((P_len : ℝ) * (M_len j : ℝ)) / Real.sqrt (M_len j : ℝ) := by
                  rw [eq_div_iff hM_pos.ne', mul_assoc, Real.mul_self_sqrt (Nat.cast_nonneg (M_len j))]
              _ ≤ (2 * x) / ℓ ^ (3 * A + 32) :=
                  div_le_div₀ (by positivity) hPM_le (by positivity) hsqM
          have hsqrtP_M : Real.sqrt (P_len : ℝ) * (M_len j : ℝ) ≤ 2 * x / x ^ (δ / 2) := by
            have hP_le_U : (P_len : ℝ) ≤ (U j : ℝ) := by
              have : P_len ≤ U j := Nat.sub_le (U j) (L j)
              exact_mod_cast this
            calc Real.sqrt (P_len : ℝ) * (M_len j : ℝ)
                ≤ Real.sqrt (U j : ℝ) * (M_len j : ℝ) :=
                  mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hP_le_U) (Nat.cast_nonneg _)
              _ = (M_len j : ℝ) * Real.sqrt (U j : ℝ) := mul_comm _ _
              _ ≤ 2 * x / x ^ (δ / 2) := hM_sqrtU
          have hQ_sqrtPM : (Q_int : ℝ) * Real.sqrt ((P_len : ℝ) * (M_len j : ℝ)) ≤
              2 * x / ℓ ^ B_exp := by
            have hsq : Real.sqrt ((P_len : ℝ) * (M_len j : ℝ)) ≤ 2 * Real.sqrt x := by
              calc _ ≤ Real.sqrt (2 * x) := Real.sqrt_le_sqrt hPM_le
                _ = Real.sqrt 2 * Real.sqrt x := Real.sqrt_mul (by norm_num) x
                _ ≤ 2 * Real.sqrt x := by
                    have hrt2 : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_iff]; norm_num
                    exact mul_le_mul_of_nonneg_right hrt2 (Real.sqrt_nonneg _)
            calc (Q_int : ℝ) * Real.sqrt ((P_len : ℝ) * (M_len j : ℝ))
                ≤ (Real.sqrt x / ℓ ^ B_exp) * (2 * Real.sqrt x) :=
                  mul_le_mul (hQ_int_le.trans hQ_ub) hsq (Real.sqrt_nonneg _) (by positivity)
              _ = 2 * (Real.sqrt x * Real.sqrt x) / ℓ ^ B_exp := by ring
              _ = 2 * x / ℓ ^ B_exp := by rw [Real.mul_self_sqrt hxpos.le]
          have hsum4 : (P_len : ℝ) * (M_len j : ℝ) / (R₀ : ℝ) +
              (P_len : ℝ) * Real.sqrt (M_len j : ℝ) +
              Real.sqrt (P_len : ℝ) * (M_len j : ℝ) +
              (Q_int : ℝ) * Real.sqrt ((P_len : ℝ) * (M_len j : ℝ)) ≤
              10 * x / ℓ ^ (3 * A + 28) := by
            have h1 : ℓ ^ (3 * A + 28) ≤ ℓ ^ (3 * A + 32) :=
              Real.rpow_le_rpow_of_exponent_le hℓ1 (by linarith)
            have h2 : ℓ ^ (3 * A + 28) ≤ x ^ (δ / 2) :=
              (Real.rpow_le_rpow_of_exponent_le hℓ1 (by linarith)).trans hlogBig2
            have h3 : ℓ ^ (3 * A + 28) ≤ ℓ ^ B_exp :=
              Real.rpow_le_rpow_of_exponent_le hℓ1 (by dsimp only [B_exp]; linarith)
            have b1 : 4 * x / ℓ ^ (3 * A + 32) ≤ 4 * x / ℓ ^ (3 * A + 28) :=
              div_le_div_of_nonneg_left (by positivity) (by positivity) h1
            have b2 : 2 * x / ℓ ^ (3 * A + 32) ≤ 2 * x / ℓ ^ (3 * A + 28) :=
              div_le_div_of_nonneg_left (by positivity) (by positivity) h1
            have b3 : 2 * x / x ^ (δ / 2) ≤ 2 * x / ℓ ^ (3 * A + 28) :=
              div_le_div_of_nonneg_left (by positivity) (by positivity) h2
            have b4 : 2 * x / ℓ ^ B_exp ≤ 2 * x / ℓ ^ (3 * A + 28) :=
              div_le_div_of_nonneg_left (by positivity) (by positivity) h3
            have h10 : 4 * x / ℓ ^ (3 * A + 28) + 2 * x / ℓ ^ (3 * A + 28) +
                2 * x / ℓ ^ (3 * A + 28) + 2 * x / ℓ ^ (3 * A + 28) =
                10 * x / ℓ ^ (3 * A + 28) := by ring
            linarith
          have hT2345 : 16 * (Real.log (Q_int : ℝ) + 1) ^ 2 *
              (4 * (2 * Real.log (Q_int : ℝ) + 2) *
                ((P_len : ℝ) * (M_len j : ℝ) / (R₀ : ℝ) +
                  (P_len : ℝ) * Real.sqrt (M_len j : ℝ) +
                  Real.sqrt (P_len : ℝ) * (M_len j : ℝ) +
                  (Q_int : ℝ) * Real.sqrt ((P_len : ℝ) * (M_len j : ℝ)))) ≤
              10240 * x / ℓ ^ (3 * A + 25) := by
            have hdiv3 : ℓ ^ 3 / ℓ ^ (3 * A + 28) = 1 / ℓ ^ (3 * A + 25) := by
              rw [div_eq_div_iff (by positivity) (by positivity), one_mul,
                ← Real.rpow_natCast ℓ 3, ← Real.rpow_add hℓpos]
              congr 1; push_cast; ring
            have hrew : 16 * (Real.log (Q_int : ℝ) + 1) ^ 2 *
                (4 * (2 * Real.log (Q_int : ℝ) + 2) *
                  ((P_len : ℝ) * (M_len j : ℝ) / (R₀ : ℝ) +
                    (P_len : ℝ) * Real.sqrt (M_len j : ℝ) +
                    Real.sqrt (P_len : ℝ) * (M_len j : ℝ) +
                    (Q_int : ℝ) * Real.sqrt ((P_len : ℝ) * (M_len j : ℝ)))) =
                (16 * (Real.log (Q_int : ℝ) + 1) ^ 2 * (4 * (2 * Real.log (Q_int : ℝ) + 2))) *
                  ((P_len : ℝ) * (M_len j : ℝ) / (R₀ : ℝ) +
                    (P_len : ℝ) * Real.sqrt (M_len j : ℝ) +
                    Real.sqrt (P_len : ℝ) * (M_len j : ℝ) +
                    (Q_int : ℝ) * Real.sqrt ((P_len : ℝ) * (M_len j : ℝ))) := by ring
            rw [hrew]
            calc _ ≤ (1024 * ℓ ^ 3) * (10 * x / ℓ ^ (3 * A + 28)) :=
                  mul_le_mul hFLS hsum4 (by positivity) (by positivity)
              _ = 10240 * x * (ℓ ^ 3 / ℓ ^ (3 * A + 28)) := by ring
              _ = 10240 * x / ℓ ^ (3 * A + 25) := by rw [hdiv3]; ring
          have hT6 : 64 * ((P_len : ℝ) / (L j : ℝ)) * (Real.log (Q_int : ℝ) + 1) ^ 2 *
              Real.sqrt (Real.log (Q_int : ℝ) + 1) *
              (2 * (M_len j : ℝ) + ((Q_int : ℝ) / (L j : ℝ)) * Real.sqrt (M_len j : ℝ)) ≤
              8000 * x / ℓ ^ (3 * A + 25) := by
            have hLj_ge : P j / 2 ≤ (L j : ℝ) := by linarith [Nat.lt_floor_add_one (P j)]
            have hPL_le : (P_len : ℝ) / (L j : ℝ) ≤ 2 := by
              calc (P_len : ℝ) / (L j : ℝ) ≤ P j / (P j / 2) :=
                    div_le_div₀ (by linarith) hPlen_le_2P (by linarith) hLj_ge
                _ = 2 := by field_simp [(show P j ≠ 0 by linarith)]
            have hsqlog : Real.sqrt (Real.log (Q_int : ℝ) + 1) ≤ 2 * ℓ := by
              calc _ ≤ Real.sqrt (2 * ℓ) := Real.sqrt_le_sqrt hlogQ1_le
                _ ≤ 2 * ℓ := by
                    calc Real.sqrt (2 * ℓ) ≤ Real.sqrt ((2 * ℓ) ^ 2) :=
                          Real.sqrt_le_sqrt (by nlinarith only [hlog4])
                      _ = 2 * ℓ := Real.sqrt_sq (by linarith only [hℓpos])
            have hM_bd : (M_len j : ℝ) ≤ x / ℓ ^ (3 * A + 28) := by
              have h1 : ℓ ^ (3 * A + 28) ≤ P j :=
                ((Real.rpow_le_rpow_of_exponent_le hℓ1 (by linarith)).trans hlogBig2).trans
                  ((Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)).trans hPj_ge)
              exact hM_le_xP.trans (div_le_div_of_nonneg_left hxpos.le (by positivity) h1)
            have hQM_bd : ((Q_int : ℝ) / (L j : ℝ)) * Real.sqrt (M_len j : ℝ) ≤
                x / ℓ ^ (3 * A + 28) := by
              have hQL : (Q_int : ℝ) / (L j : ℝ) ≤ Real.sqrt x / ℓ ^ B_exp :=
                (div_le_self (Nat.cast_nonneg _) (by exact_mod_cast (show 1 ≤ L j by omega))).trans
                  (hQ_int_le.trans hQ_ub)
              have hM_le_x : (M_len j : ℝ) ≤ x := hM_le_xP.trans (div_le_self hxpos.le (by linarith))
              have hB_ge : ℓ ^ (3 * A + 28) ≤ ℓ ^ B_exp :=
                Real.rpow_le_rpow_of_exponent_le hℓ1 (by dsimp only [B_exp]; linarith)
              calc _ ≤ (Real.sqrt x / ℓ ^ B_exp) * Real.sqrt x :=
                    mul_le_mul hQL (Real.sqrt_le_sqrt hM_le_x) (Real.sqrt_nonneg _) (by positivity)
                _ = (Real.sqrt x * Real.sqrt x) / ℓ ^ B_exp := by ring
                _ = x / ℓ ^ B_exp := by rw [Real.mul_self_sqrt hxpos.le]
                _ ≤ x / ℓ ^ (3 * A + 28) :=
                    div_le_div_of_nonneg_left hxpos.le (by positivity) hB_ge
            have hdiv3 : ℓ ^ 3 / ℓ ^ (3 * A + 28) = 1 / ℓ ^ (3 * A + 25) := by
              rw [div_eq_div_iff (by positivity) (by positivity), one_mul,
                ← Real.rpow_natCast ℓ 3, ← Real.rpow_add hℓpos]
              congr 1; push_cast; ring
            have hsum_in : 2 * (M_len j : ℝ) + ((Q_int : ℝ) / (L j : ℝ)) * Real.sqrt (M_len j : ℝ) ≤
                3 * x / ℓ ^ (3 * A + 28) := by
              have h3 : 2 * (x / ℓ ^ (3 * A + 28)) + x / ℓ ^ (3 * A + 28) =
                  3 * x / ℓ ^ (3 * A + 28) := by ring
              linarith
            calc _ ≤ 64 * 2 * (2 * ℓ) ^ 2 * (2 * ℓ) * (3 * x / ℓ ^ (3 * A + 28)) := by
                  have hsq1 : (Real.log (Q_int : ℝ) + 1) ^ 2 ≤ (2 * ℓ) ^ 2 := by
                    have hnn : 0 ≤ Real.log (Q_int : ℝ) + 1 := by linarith only [hlogQ_nn]
                    nlinarith only [hlogQ1_le, hnn, hℓpos]
                  have ha : 64 * ((P_len : ℝ) / (L j : ℝ)) ≤ 64 * 2 :=
                    mul_le_mul_of_nonneg_left hPL_le (by norm_num)
                  have hb := mul_le_mul ha hsq1 (by positivity) (by positivity)
                  have hc := mul_le_mul hb hsqlog (Real.sqrt_nonneg _) (by positivity)
                  exact mul_le_mul hc hsum_in (by positivity) (by positivity)
              _ = 3072 * x * (ℓ ^ 3 / ℓ ^ (3 * A + 28)) := by ring
              _ = 3072 * x / ℓ ^ (3 * A + 25) := by rw [hdiv3]; ring
              _ ≤ 8000 * x / ℓ ^ (3 * A + 25) :=
                  div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) hxpos.le) (by positivity)
          have hB_ap' : apDisc (B_img j) Q_int a ≤
              16 * (Real.log (Q_int : ℝ) + 1) ^ 2 *
                (C_p * ((R₀ : ℝ) ^ 2) * (M_len j : ℝ) * Real.sqrt (U j : ℝ) *
                    (Real.log (2 * (Q_int : ℝ) * (U j : ℝ))) ^ 2) +
              16 * (Real.log (Q_int : ℝ) + 1) ^ 2 *
                (4 * (2 * Real.log (Q_int : ℝ) + 2) *
                  ((P_len : ℝ) * (M_len j : ℝ) / (R₀ : ℝ) +
                    (P_len : ℝ) * Real.sqrt (M_len j : ℝ) +
                    Real.sqrt (P_len : ℝ) * (M_len j : ℝ) +
                    (Q_int : ℝ) * Real.sqrt ((P_len : ℝ) * (M_len j : ℝ)))) +
              64 * ((P_len : ℝ) / (L j : ℝ)) * (Real.log (Q_int : ℝ) + 1) ^ 2 *
                Real.sqrt (Real.log (Q_int : ℝ) + 1) *
                (2 * (M_len j : ℝ) + ((Q_int : ℝ) / (L j : ℝ)) * Real.sqrt (M_len j : ℝ)) :=
            hB_ap.trans_eq (by ring)
          have hsum_fin : 2000 * C_p * x / ℓ ^ (3 * A + 25) +
              10240 * x / ℓ ^ (3 * A + 25) + 8000 * x / ℓ ^ (3 * A + 25) ≤
              (2000 * C_p + 20000) * x / ℓ ^ (3 * A + 25) := by
            have : 0 ≤ x / ℓ ^ (3 * A + 25) := by positivity
            have h1 : 2000 * C_p * x / ℓ ^ (3 * A + 25) +
                10240 * x / ℓ ^ (3 * A + 25) + 8000 * x / ℓ ^ (3 * A + 25) =
                (2000 * C_p + 18240) * (x / ℓ ^ (3 * A + 25)) := by ring
            have h2 : (2000 * C_p + 20000) * x / ℓ ^ (3 * A + 25) =
                (2000 * C_p + 20000) * (x / ℓ ^ (3 * A + 25)) := by ring
            rw [h1, h2]; nlinarith only [this]
          linarith only [hB_ap', hT1, hT2345, hT6, hsum_fin]
      · -- L j > U j: P_set j is empty, so B_img j = ∅ and apDisc = 0!
        have hemp : P_set j = ∅ := by
          dsimp only [P_set]
          rw [Finset.Icc_eq_empty (by omega), Finset.filter_empty]
        have hBemp : B_img j = ∅ := by simp [B_img, hemp]
        rw [hBemp]
        simp only [apDisc, Finset.filter_empty, Finset.card_empty, Nat.cast_zero, zero_div,
          sub_zero, abs_zero, Finset.sum_const_zero]
        positivity
    -- Combine E1, E2, E3
    have hboxes_sum : ∑ j ∈ Finset.range J, apDisc (B_img j) Q_int a ≤
        (8000 * C_p + 80000) * x / ℓ ^ A := by
      have hdiv : ℓ ^ (2 * A + 21) / ℓ ^ (3 * A + 25) ≤ 1 / ℓ ^ A := by
        rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← Real.rpow_add hℓpos]
        exact Real.rpow_le_rpow_of_exponent_le hℓ1 (by linarith)
      calc ∑ j ∈ Finset.range J, apDisc (B_img j) Q_int a
          ≤ ∑ _j ∈ Finset.range J, ((2000 * C_p + 20000) * x / ℓ ^ (3 * A + 25)) :=
            Finset.sum_le_sum hbox_bd
        _ = (J : ℝ) * ((2000 * C_p + 20000) * x / ℓ ^ (3 * A + 25)) := by simp
        _ ≤ (4 * ℓ ^ (2 * A + 21)) * ((2000 * C_p + 20000) * x / ℓ ^ (3 * A + 25)) :=
            mul_le_mul_of_nonneg_right hJ_le (by positivity)
        _ = (8000 * C_p + 80000) * x * (ℓ ^ (2 * A + 21) / ℓ ^ (3 * A + 25)) := by ring
        _ ≤ (8000 * C_p + 80000) * x * (1 / ℓ ^ A) :=
            mul_le_mul_of_nonneg_left hdiv (by positivity)
        _ = (8000 * C_p + 80000) * x / ℓ ^ A := by ring
    have htot : apDisc (smoothSet x y) Q_int a ≤ (8000 * C_p + 80201) * x / ℓ ^ A := by
      have h1 : x / ℓ ^ A + (8000 * C_p + 80000) * x / ℓ ^ A + 200 * x / ℓ ^ A =
          (8000 * C_p + 80201) * x / ℓ ^ A := by ring
      linarith
    have hfinal : (8000 * C_p + 80201) * x / ℓ ^ A ≤
        max C_asym (max C_triv 1) * ((smoothSet x y).card : ℝ) / ℓ ^ A := by
      refine div_le_div_of_nonneg_right ?_ (Real.rpow_nonneg hℓpos.le A)
      calc (8000 * C_p + 80201) * x ≤ (10000 * C_p + 100000) * x :=
            mul_le_mul_of_nonneg_right (by linarith only [hC_p]) hxpos.le
        _ = C_asym * ((c_low / 2) * x) := by
            dsimp only [C_asym]; field_simp [hc_low.ne']; ring
        _ ≤ C_asym * ((smoothSet x y).card : ℝ) :=
            mul_le_mul_of_nonneg_left hSmooth_low (by positivity)
        _ ≤ max C_asym (max C_triv 1) * ((smoothSet x y).card : ℝ) :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg _)
    exact htot.trans hfinal
  · -- Small x < X_big: trivial bound using 1 ≤ (smoothSet x y).card
    have hx_lt : x < X_big := not_le.mp hbig
    have hxpos : 0 < x := by linarith
    have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
    have hlogA_pos : 0 < (Real.log x) ^ A := Real.rpow_pos_of_pos hlogx_pos A
    have hQ_le_x : Q ≤ x := by
      have hℓ1 : 1 ≤ Real.log x := by
        have : Real.exp 1 ≤ 3 := Real.exp_one_lt_d9.le.trans (by norm_num)
        exact (Real.le_log_iff_exp_le hxpos).mpr (by linarith)
      have h1 : Q ≤ Real.sqrt x := hQ_ub.trans (div_le_self (Real.sqrt_nonneg _)
        (Real.one_le_rpow hℓ1 (by positivity)))
      have h2 : Real.sqrt x ≤ x := by
        calc Real.sqrt x ≤ Real.sqrt (x ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
          _ = x := Real.sqrt_sq hxpos.le
      exact h1.trans h2
    have hterm : ∀ q ∈ (Finset.Icc 1 ⌊Q⌋₊).filter (fun q : ℕ => Nat.Coprime q (Int.natAbs a)),
        |(((smoothSet x y).filter (fun n : ℕ => (q : ℤ) ∣ ((n : ℤ) - a))).card : ℝ) -
          (((smoothSet x y).filter (fun n : ℕ => Nat.Coprime n q)).card : ℝ) /
            (Nat.totient q : ℝ)| ≤ 2 * x := by
      intro q hq
      have hq1 : 1 ≤ q := (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).1
      have hphi1 : (1 : ℝ) ≤ (Nat.totient q : ℝ) := by
        exact_mod_cast Nat.totient_pos.mpr (by omega)
      have hc1 : (((smoothSet x y).filter (fun n : ℕ => (q : ℤ) ∣ ((n : ℤ) - a))).card : ℝ) ≤ x := by
        have hsub : (smoothSet x y).filter (fun n : ℕ => (q : ℤ) ∣ ((n : ℤ) - a)) ⊆ Finset.Icc 1 ⌊x⌋₊ :=
          (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
        have hle := Finset.card_le_card hsub
        simp only [Nat.card_Icc, Nat.add_sub_cancel] at hle
        exact (Nat.cast_le.mpr hle).trans (Nat.floor_le hxpos.le)
      have hc2 : (((smoothSet x y).filter (fun n : ℕ => Nat.Coprime n q)).card : ℝ) /
          (Nat.totient q : ℝ) ≤ x := by
        have hsub : (smoothSet x y).filter (fun n : ℕ => Nat.Coprime n q) ⊆ Finset.Icc 1 ⌊x⌋₊ :=
          (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
        have hle := Finset.card_le_card hsub
        simp only [Nat.card_Icc, Nat.add_sub_cancel] at hle
        have hnum : (((smoothSet x y).filter (fun n : ℕ => Nat.Coprime n q)).card : ℝ) ≤ x :=
          (Nat.cast_le.mpr hle).trans (Nat.floor_le hxpos.le)
        exact (div_le_self (by positivity) hphi1).trans hnum
      exact (abs_sub _ _).trans (by
        rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]; linarith)
    have hsum_le : apDisc (smoothSet x y) ⌊Q⌋₊ a ≤ 2 * x ^ 2 := by
      unfold apDisc
      calc _ ≤ ∑ _q ∈ (Finset.Icc 1 ⌊Q⌋₊).filter (fun q : ℕ => Nat.Coprime q (Int.natAbs a)),
              (2 * x) := Finset.sum_le_sum hterm
        _ = ((((Finset.Icc 1 ⌊Q⌋₊).filter (fun q : ℕ => Nat.Coprime q (Int.natAbs a))).card : ℝ)) *
              (2 * x) := by simp
        _ ≤ x * (2 * x) := by
            have hcard : (((Finset.Icc 1 ⌊Q⌋₊).filter (fun q : ℕ => Nat.Coprime q (Int.natAbs a))).card : ℝ) ≤ x := by
              have h1 : ((Finset.Icc 1 ⌊Q⌋₊).filter (fun q : ℕ => Nat.Coprime q (Int.natAbs a))).card ≤ ⌊Q⌋₊ := by
                simpa using Finset.card_filter_le (Finset.Icc 1 ⌊Q⌋₊) _
              exact ((Nat.cast_le.mpr h1).trans (Nat.floor_le (by linarith))).trans hQ_le_x
            gcongr
        _ = 2 * x ^ 2 := by ring
    have hcard1 : (1 : ℝ) ≤ ((smoothSet x y).card : ℝ) := one_le_smoothSet_card (by linarith)
    rw [le_div_iff₀ hlogA_pos]
    calc apDisc (smoothSet x y) ⌊Q⌋₊ a * (Real.log x) ^ A
        ≤ 2 * x ^ 2 * (Real.log x) ^ A := by gcongr
      _ ≤ 2 * X_big ^ 2 * (Real.log X_big) ^ A := by gcongr
      _ = C_triv * 1 := by ring
      _ ≤ max C_asym (max C_triv 1) * ((smoothSet x y).card : ℝ) :=
          mul_le_mul (le_trans (le_max_left _ _) (le_max_right _ _)) hcard1 zero_le_one (by positivity)

/-! ### 5. Part 3 from Part 2 -/

/-- Part 3 (Fouvry-Tenenbaum-Drappeau wide smooth BV) follows from Part 2 and
    `smooth_large_y_discrepancy`. -/
theorem part3_of_part2 (hP2 : Part2Stmt) : Part3Stmt := by
  intro a ha A ε hA hε
  obtain ⟨C_exp, C_bound, hC_exp1, hC_bound0, hPart2⟩ := hP2 a ha A (1 / 16) hA (by norm_num)
  have hδ_pos : 0 < 1 / C_exp := by positivity
  have hδ_le1 : 1 / C_exp ≤ 1 := (div_le_one (by linarith)).mpr hC_exp1
  obtain ⟨B_exp, C_big, hB_exp0, hC_big0, hLarge⟩ :=
    smooth_large_y_discrepancy a A (1 / C_exp) hA hδ_pos hδ_le1
  have hglue_ev : ∀ᶠ x : ℝ in atTop,
      (Real.log x) ^ C_exp ≤ Real.exp ((Real.log x) ^ (((2 : ℝ) / 3) + ε)) := by
    have ho := (isLittleO_log_rpow_atTop (show (0 : ℝ) < 2 / 3 + ε by positivity)).bound
      (show (0 : ℝ) < 1 / C_exp by positivity)
    have hcomp := Real.tendsto_log_atTop.eventually (ho.and (eventually_ge_atTop (2 : ℝ)))
    filter_upwards [hcomp, eventually_ge_atTop (Real.exp 2)] with x hx hx2
    have hlogx_ge2 : 2 ≤ Real.log x := hx.2
    have hlogx_pos : 0 < Real.log x := by linarith
    have hlog_bd := hx.1
    rw [Real.norm_of_nonneg (Real.log_nonneg (by linarith)),
      Real.norm_of_nonneg (Real.rpow_nonneg hlogx_pos.le _)] at hlog_bd
    have hmul : C_exp * Real.log (Real.log x) ≤ (Real.log x) ^ (((2 : ℝ) / 3) + ε) := by
      have h1 := mul_le_mul_of_nonneg_left hlog_bd (by linarith : 0 ≤ C_exp)
      have h2 : C_exp * (1 / C_exp * (Real.log x) ^ (((2 : ℝ) / 3) + ε)) =
          (Real.log x) ^ (((2 : ℝ) / 3) + ε) := by field_simp [(show C_exp ≠ 0 by linarith)]
      linarith
    calc (Real.log x) ^ C_exp = Real.exp (Real.log (Real.log x) * C_exp) :=
          Real.rpow_def_of_pos hlogx_pos C_exp
      _ ≤ Real.exp ((Real.log x) ^ (((2 : ℝ) / 3) + ε)) := Real.exp_le_exp.mpr (by linarith)
  obtain ⟨X_glue, hX_glue⟩ := eventually_atTop.mp hglue_ev
  let X_cut : ℝ := max X_glue 10
  let C_small : ℝ := 2 * X_cut ^ 2 * (Real.log X_cut) ^ A
  refine ⟨B_exp, max (max C_bound C_big) (max C_small 1), hB_exp0, by positivity, ?_⟩
  intro x y Q hx hy_low hy_high hQ1 hQ_ub
  dsimp only
  change apDisc (smoothSet x y) ⌊Q⌋₊ a ≤
    max (max C_bound C_big) (max C_small 1) * ((smoothSet x y).card : ℝ) / (Real.log x) ^ A
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
  by_cases hcut : X_cut ≤ x
  · by_cases hy_split : y ≤ x ^ (1 / C_exp)
    · have hy_poly : (Real.log x) ^ C_exp ≤ y :=
        (hX_glue x (le_trans (le_max_left _ _) hcut)).trans hy_low
      have hQ_58 : Q ≤ x ^ (((5 : ℝ) / 8) - 1 / 16) := by
        have hxpos : 0 < x := by linarith
        have hℓ1 : 1 ≤ Real.log x := by
          have : Real.exp 1 ≤ 3 := Real.exp_one_lt_d9.le.trans (by norm_num)
          exact (Real.le_log_iff_exp_le hxpos).mpr (by linarith)
        have h1 : Q ≤ Real.sqrt x := hQ_ub.trans
          (div_le_self (Real.sqrt_nonneg _) (Real.one_le_rpow hℓ1 hB_exp0.le))
        have h2 : Real.sqrt x ≤ x ^ (((5 : ℝ) / 8) - 1 / 16) := by
          rw [Real.sqrt_eq_rpow]
          exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
        exact h1.trans h2
      have hp2 := hPart2 x y Q hx hy_poly hy_split hQ1 hQ_58
      dsimp only at hp2
      change apDisc (smoothSet x y) ⌊Q⌋₊ a ≤
        C_bound * ((smoothSet x y).card : ℝ) / (Real.log x) ^ A at hp2
      refine hp2.trans (div_le_div_of_nonneg_right ?_ (by positivity))
      exact mul_le_mul_of_nonneg_right (le_trans (le_max_left _ _) (le_max_left _ _)) (Nat.cast_nonneg _)
    · have hy_ge : x ^ (1 / C_exp) ≤ y := le_of_not_ge hy_split
      have hlg := hLarge x y Q hx hy_ge hy_high hQ1 hQ_ub
      refine hlg.trans (div_le_div_of_nonneg_right ?_ (by positivity))
      exact mul_le_mul_of_nonneg_right (le_trans (le_max_right _ _) (le_max_left _ _)) (Nat.cast_nonneg _)
  · have hx_lt : x < X_cut := not_le.mp hcut
    have hxpos : 0 < x := by linarith
    have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
    have hlogA_pos : 0 < (Real.log x) ^ A := Real.rpow_pos_of_pos hlogx_pos A
    have hQ_le_x : Q ≤ x := by
      have hℓ1 : 1 ≤ Real.log x := by
        have : Real.exp 1 ≤ 3 := Real.exp_one_lt_d9.le.trans (by norm_num)
        exact (Real.le_log_iff_exp_le hxpos).mpr (by linarith)
      have h1 : Q ≤ Real.sqrt x := hQ_ub.trans
        (div_le_self (Real.sqrt_nonneg _) (Real.one_le_rpow hℓ1 hB_exp0.le))
      calc Q ≤ Real.sqrt x := h1
        _ ≤ Real.sqrt (x ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
        _ = x := Real.sqrt_sq hxpos.le
    have hterm : ∀ q ∈ (Finset.Icc 1 ⌊Q⌋₊).filter (fun q : ℕ => Nat.Coprime q (Int.natAbs a)),
        |(((smoothSet x y).filter (fun n : ℕ => (q : ℤ) ∣ ((n : ℤ) - a))).card : ℝ) -
          (((smoothSet x y).filter (fun n : ℕ => Nat.Coprime n q)).card : ℝ) /
            (Nat.totient q : ℝ)| ≤ 2 * x := by
      intro q hq
      have hq1 : 1 ≤ q := (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).1
      have hphi1 : (1 : ℝ) ≤ (Nat.totient q : ℝ) := by
        exact_mod_cast Nat.totient_pos.mpr (by omega)
      have hc1 : (((smoothSet x y).filter (fun n : ℕ => (q : ℤ) ∣ ((n : ℤ) - a))).card : ℝ) ≤ x := by
        have hsub : (smoothSet x y).filter (fun n : ℕ => (q : ℤ) ∣ ((n : ℤ) - a)) ⊆ Finset.Icc 1 ⌊x⌋₊ :=
          (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
        have hle := Finset.card_le_card hsub
        simp only [Nat.card_Icc, Nat.add_sub_cancel] at hle
        exact (Nat.cast_le.mpr hle).trans (Nat.floor_le hxpos.le)
      have hc2 : (((smoothSet x y).filter (fun n : ℕ => Nat.Coprime n q)).card : ℝ) /
          (Nat.totient q : ℝ) ≤ x := by
        have hsub : (smoothSet x y).filter (fun n : ℕ => Nat.Coprime n q) ⊆ Finset.Icc 1 ⌊x⌋₊ :=
          (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
        have hle := Finset.card_le_card hsub
        simp only [Nat.card_Icc, Nat.add_sub_cancel] at hle
        have hnum : (((smoothSet x y).filter (fun n : ℕ => Nat.Coprime n q)).card : ℝ) ≤ x :=
          (Nat.cast_le.mpr hle).trans (Nat.floor_le hxpos.le)
        exact (div_le_self (by positivity) hphi1).trans hnum
      exact (abs_sub _ _).trans (by
        rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]; linarith)
    have hsum_le : apDisc (smoothSet x y) ⌊Q⌋₊ a ≤ 2 * x ^ 2 := by
      unfold apDisc
      calc _ ≤ ∑ _q ∈ (Finset.Icc 1 ⌊Q⌋₊).filter (fun q : ℕ => Nat.Coprime q (Int.natAbs a)),
              (2 * x) := Finset.sum_le_sum hterm
        _ = ((((Finset.Icc 1 ⌊Q⌋₊).filter (fun q : ℕ => Nat.Coprime q (Int.natAbs a))).card : ℝ)) *
              (2 * x) := by simp
        _ ≤ x * (2 * x) := by
            have hcard : (((Finset.Icc 1 ⌊Q⌋₊).filter (fun q : ℕ => Nat.Coprime q (Int.natAbs a))).card : ℝ) ≤ x := by
              have h1 : ((Finset.Icc 1 ⌊Q⌋₊).filter (fun q : ℕ => Nat.Coprime q (Int.natAbs a))).card ≤ ⌊Q⌋₊ := by
                simpa using Finset.card_filter_le (Finset.Icc 1 ⌊Q⌋₊) _
              exact ((Nat.cast_le.mpr h1).trans (Nat.floor_le (by linarith))).trans hQ_le_x
            gcongr
        _ = 2 * x ^ 2 := by ring
    have hcard1 : (1 : ℝ) ≤ ((smoothSet x y).card : ℝ) := one_le_smoothSet_card (by linarith)
    rw [le_div_iff₀ hlogA_pos]
    calc apDisc (smoothSet x y) ⌊Q⌋₊ a * (Real.log x) ^ A
        ≤ 2 * x ^ 2 * (Real.log x) ^ A := by gcongr
      _ ≤ 2 * X_cut ^ 2 * (Real.log X_cut) ^ A := by gcongr
      _ = C_small * 1 := by ring
      _ ≤ max (max C_bound C_big) (max C_small 1) * ((smoothSet x y).card : ℝ) :=
          mul_le_mul (le_trans (le_max_left _ _) (le_max_right _ _)) hcard1 zero_le_one (by positivity)

end MaynardPascadi
