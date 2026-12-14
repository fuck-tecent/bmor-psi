import Conjectures.Goldbach.Siegel1929MordellEquationFinitelyManySolutions.RothSource.RothLemma
import Mathlib

-- SPDX-License-Identifier: Apache-2.0
-- Proof source from Goldbach-Proofs, credited to @lapluma86, verified commit 9a27a7c92.
-- Repository revision: 7000415504280c6fe46b4a8e6153e8fc313155f2; original file lean/Conjectures/Goldbach/Roth1955RationalApproximationAlgebraicIrrationals.lean
-- Original SHA256: 6996a48fe9cf455a9d491310d3d2dfad2ecf8392f741e4319cfc5500141d9761.
-- Adaptation: change module and namespace names only; see the repository LICENSE.


namespace Conjectures.Goldbach.Siegel1929MordellEquationFinitelyManySolutions.Roth1955

open scoped BigOperators

/-! ### Power reduction for algebraic integers -/

lemma algInt_pow_repr {α : ℝ} {F : Polynomial ℤ} (hmonic : F.Monic)
    (hF0 : Polynomial.aeval α F = 0) (hr : 1 ≤ F.natDegree) :
    let r := F.natDegree
    let A : ℕ := 2 + ∑ u ∈ Finset.range r, (F.coeff u).natAbs
    ∀ n : ℕ, ∃ c : Fin r → ℤ,
      α ^ n = ∑ u : Fin r, (c u : ℝ) * α ^ u.val ∧ ∀ u : Fin r, (c u).natAbs ≤ A ^ n := by
  intro r A
  have hr_pos : 0 < r := hr
  have hA_ge : ∀ u : Fin r, 1 + (F.coeff u.val).natAbs ≤ A := by
    intro u
    have hle : (F.coeff u.val).natAbs ≤ ∑ v ∈ Finset.range r, (F.coeff v).natAbs :=
      Finset.single_le_sum (f := fun v => (F.coeff v).natAbs) (fun _ _ => Nat.zero_le _)
        (Finset.mem_range.mpr u.isLt)
    dsimp only [A]
    omega
  have hαr : α ^ r = -∑ u : Fin r, (F.coeff u.val : ℝ) * α ^ u.val := by
    have hsum := Polynomial.aeval_eq_sum_range (x := α) (p := F)
    rw [hF0, Finset.sum_range_succ, hmonic.coeff_natDegree, one_zsmul] at hsum
    simp only [zsmul_eq_mul] at hsum
    have hfin : ∑ u ∈ Finset.range r, (F.coeff u : ℝ) * α ^ u =
        ∑ u : Fin r, (F.coeff u.val : ℝ) * α ^ u.val :=
      (Fin.sum_univ_eq_sum_range (fun u => (F.coeff u : ℝ) * α ^ u) r).symm
    dsimp only [r] at hfin ⊢
    rw [hfin] at hsum
    linarith
  intro n
  induction n with
  | zero =>
    refine ⟨fun u => if u.val = 0 then 1 else 0, ?_, ?_⟩
    · rw [Finset.sum_eq_single (⟨0, hr_pos⟩ : Fin r)]
      · simp
      · intro u _ hu
        have hne : u.val ≠ 0 := fun h => hu (Fin.ext h)
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro u
      dsimp only
      split_ifs <;> simp
  | succ k ih =>
    obtain ⟨c, hc_eq, hc_bd⟩ := ih
    let lastIdx : Fin r := ⟨r - 1, by omega⟩
    let c' : Fin r → ℤ := fun v =>
      (if h : 0 < v.val then c ⟨v.val - 1, by omega⟩ else 0) - c lastIdx * F.coeff v.val
    refine ⟨c', ?_, ?_⟩
    · have hmul : α ^ (k + 1) = ∑ u : Fin r, (c u : ℝ) * α ^ (u.val + 1) := by
        rw [pow_succ, hc_eq, Finset.sum_mul]
        refine Finset.sum_congr rfl fun u _ => by rw [pow_succ]; ring
      rw [hmul]
      have hsplit : ∑ u : Fin r, (c u : ℝ) * α ^ (u.val + 1) =
          (∑ u ∈ Finset.univ.erase lastIdx, (c u : ℝ) * α ^ (u.val + 1)) +
            (c lastIdx : ℝ) * α ^ r := by
        rw [← Finset.sum_erase_add Finset.univ _ (Finset.mem_univ lastIdx)]
        have hlast : lastIdx.val + 1 = r := by simp [lastIdx]; omega
        rw [hlast]
      rw [hsplit, hαr]
      have hshift : ∑ u ∈ Finset.univ.erase lastIdx, (c u : ℝ) * α ^ (u.val + 1) =
          ∑ v : Fin r, (if h : 0 < v.val then (c ⟨v.val - 1, by omega⟩ : ℝ) else 0) * α ^ v.val := by
        symm
        rw [← Finset.sum_erase_add Finset.univ _ (Finset.mem_univ (⟨0, hr_pos⟩ : Fin r))]
        simp only [lt_self_iff_false, dite_false, zero_mul, add_zero]
        refine Finset.sum_bij (fun v hv => ⟨v.val - 1, by
            have hne : v ≠ ⟨0, hr_pos⟩ := (Finset.mem_erase.mp hv).1
            have : v.val ≠ 0 := fun h => hne (Fin.ext h)
            omega⟩)
          (fun v hv => by
            rw [Finset.mem_erase]
            refine ⟨?_, Finset.mem_univ _⟩
            intro heq
            have hv0 : v.val ≠ 0 := fun h => (Finset.mem_erase.mp hv).1 (Fin.ext h)
            have hval := congrArg Fin.val heq
            simp only [lastIdx] at hval
            have hv_lt := v.isLt
            omega)
          (fun v₁ hv₁ v₂ hv₂ heq => by
            have h1 : v₁.val ≠ 0 := fun h => (Finset.mem_erase.mp hv₁).1 (Fin.ext h)
            have h2 : v₂.val ≠ 0 := fun h => (Finset.mem_erase.mp hv₂).1 (Fin.ext h)
            have hval := congrArg Fin.val heq
            dsimp at hval
            exact Fin.ext (by omega))
          (fun u hu => by
            have hu_ne : u.val ≠ r - 1 := fun h => (Finset.mem_erase.mp hu).1 (Fin.ext h)
            refine ⟨⟨u.val + 1, by omega⟩, ?_, ?_⟩
            · rw [Finset.mem_erase]
              refine ⟨fun h => by have := congrArg Fin.val h; dsimp at this; omega, Finset.mem_univ _⟩
            · ext; simp)
          (fun v hv => by
            have hpos : 0 < v.val := by
              have hne : v ≠ ⟨0, hr_pos⟩ := (Finset.mem_erase.mp hv).1
              have : v.val ≠ 0 := fun h => hne (Fin.ext h)
              omega
            simp only [hpos, dite_true]
            congr 2
            omega)
      rw [hshift, mul_neg, Finset.mul_sum, ← sub_eq_add_neg, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun v _ => ?_
      dsimp only [c']
      split_ifs with hv <;> push_cast <;> ring
    · intro v
      dsimp only [c']
      have h1 : (if h : 0 < v.val then c ⟨v.val - 1, by omega⟩ else 0).natAbs ≤ A ^ k := by
        split_ifs with hv
        · exact hc_bd ⟨v.val - 1, by omega⟩
        · exact Nat.zero_le _
      have h2 : (c lastIdx * F.coeff v.val).natAbs ≤ A ^ k * (F.coeff v.val).natAbs := by
        rw [Int.natAbs_mul]
        exact Nat.mul_le_mul_right _ (hc_bd lastIdx)
      calc ((if h : 0 < v.val then c ⟨v.val - 1, by omega⟩ else 0) - c lastIdx * F.coeff v.val).natAbs
          ≤ (if h : 0 < v.val then c ⟨v.val - 1, by omega⟩ else 0).natAbs +
              (c lastIdx * F.coeff v.val).natAbs := Int.natAbs_sub_le _ _
        _ ≤ A ^ k + A ^ k * (F.coeff v.val).natAbs := Nat.add_le_add h1 h2
        _ = A ^ k * (1 + (F.coeff v.val).natAbs) := by ring
        _ ≤ A ^ k * A := Nat.mul_le_mul_left _ (hA_ge v)
        _ = A ^ (k + 1) := by rw [pow_succ]

/-! ### Auxiliary polynomial with high index at (α, ..., α) via Siegel's Lemma -/

theorem exists_auxiliary_poly {α : ℝ} {F : Polynomial ℤ} (hmonic : F.Monic)
    (hF0 : Polynomial.aeval α F = 0) (hr : 2 ≤ F.natDegree)
    {m : ℕ} (hm : 0 < m) {δ : ℝ} (hδ : 0 < δ) (hδ_half : δ < 1 / 2)
    (hm_big : (F.natDegree : ℝ) / (4 * δ ^ 2 * (m : ℝ)) ≤ 1 / 2)
    (d : Fin m → ℕ) (hd : ∀ j, 0 < d j) :
    let A : ℕ := 2 + ∑ u ∈ Finset.range F.natDegree, (F.coeff u).natAbs
    ∃ P : MvPolynomial (Fin m) ℤ,
      P ≠ 0 ∧
      (∀ j, P.degreeOf j ≤ d j) ∧
      polyL1 P ≤ (8 * A) ^ (∑ j : Fin m, d j) ∧
      (1 / 2 - δ) * (m : ℝ) ≤ polyIndex (MvPolynomial.map (Int.castRingHom ℝ) P) (fun _ => α) d := by
  intro A
  let r : ℕ := F.natDegree
  have hr1 : 1 ≤ r := by omega
  have hr_pos : 0 < r := by omega
  have hA_ge2 : 2 ≤ A := by dsimp [A]; omega
  have hA_pos : 0 < A := by omega
  obtain ⟨cPow, hcPow_eq, hcPow_bd⟩ :
      ∃ cPow : ℕ → Fin r → ℤ,
        (∀ n, α ^ n = ∑ u : Fin r, (cPow n u : ℝ) * α ^ u.val) ∧
        (∀ n u, (cPow n u).natAbs ≤ A ^ n) := by
    have h := algInt_pow_repr hmonic hF0 hr1
    choose cPow hc using h
    exact ⟨cPow, fun n => (hc n).1, fun n => (hc n).2⟩
  let I : Finset (Fin m → ℕ) := (degBox d).filter fun i => indexWeight d i < (1 / 2 - δ) * (m : ℝ)
  have h0_mem_I : (0 : Fin m → ℕ) ∈ I := by
    rw [Finset.mem_filter, mem_degBox]
    refine ⟨fun _ => Nat.zero_le _, ?_⟩
    have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
    have hwt0 : indexWeight d 0 = 0 := by simp [indexWeight]
    rw [hwt0]
    nlinarith
  have hI_pos : 0 < I.card := Finset.card_pos.mpr ⟨0, h0_mem_I⟩
  let M : ℕ := I.card * r
  let N : ℕ := (degBox d).card
  have hM_pos : 0 < M := Nat.mul_pos hI_pos hr_pos
  have hMN : 2 * M ≤ N := by
    have hI_le := card_low_index_box_le hm d hd hδ
    have hM_le : (M : ℝ) ≤ (N : ℝ) / 2 := by
      have h1 : (I.card : ℝ) ≤ (N : ℝ) / (4 * δ ^ 2 * (m : ℝ)) := hI_le
      have hr_nn : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
      have hN_nn : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
      calc (M : ℝ) = (I.card : ℝ) * (r : ℝ) := by simp [M]
        _ ≤ ((N : ℝ) / (4 * δ ^ 2 * (m : ℝ))) * (r : ℝ) := mul_le_mul_of_nonneg_right h1 hr_nn
        _ = (N : ℝ) * ((r : ℝ) / (4 * δ ^ 2 * (m : ℝ))) := by ring
        _ ≤ (N : ℝ) * (1 / 2) := mul_le_mul_of_nonneg_left hm_big hN_nn
        _ = (N : ℝ) / 2 := by ring
    have h2M : ((2 * M : ℕ) : ℝ) ≤ (N : ℝ) := by push_cast; linarith
    exact_mod_cast h2M
  let D : ℕ := ∑ j : Fin m, d j
  let B : ℕ := (2 * A) ^ D
  have hB_pos : 0 < B := pow_pos (by omega) D
  let eI : Fin I.card ≃ {i // i ∈ I} := (Fintype.equivFinOfCardEq (Fintype.card_coe I)).symm
  let eN : Fin N ≃ {k // k ∈ degBox d} := (Fintype.equivFinOfCardEq (Fintype.card_coe (degBox d))).symm
  let eM : Fin M ≃ Fin I.card × Fin r := finProdFinEquiv.symm
  let Mat : Fin M → Fin N → ℤ := fun row col =>
    let i := (eI (eM row).1).1
    let u := (eM row).2
    let k := (eN col).1
    if ∀ j, i j ≤ k j then
      (∏ j : Fin m, (Nat.choose (k j) (i j) : ℤ)) * cPow (∑ j : Fin m, (k j - i j)) u
    else 0
  have hMat_bd : ∀ row col, (Mat row col).natAbs ≤ B := by
    intro row col
    dsimp only [Mat]
    split_ifs with hle
    · rw [Int.natAbs_mul]
      have hchoose : (∏ j : Fin m, (Nat.choose ((eN col).1 j) ((eI (eM row).1).1 j) : ℤ)).natAbs ≤ 2 ^ D := by
        have hcast : (∏ j : Fin m, (Nat.choose ((eN col).1 j) ((eI (eM row).1).1 j) : ℤ)).natAbs =
            ∏ j : Fin m, Nat.choose ((eN col).1 j) ((eI (eM row).1).1 j) := by
          rw [← Nat.cast_prod, Int.natAbs_natCast]
        rw [hcast, ← Finset.prod_pow_eq_pow_sum]
        refine Finset.prod_le_prod fun j _ => ?_
        have hkj : (eN col).1 j ≤ d j := mem_degBox.mp (eN col).2 j
        exact (Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right (by omega) hkj)
      have hc : (cPow (∑ j : Fin m, ((eN col).1 j - (eI (eM row).1).1 j)) (eM row).2).natAbs ≤ A ^ D := by
        have hsum_le : (∑ j : Fin m, ((eN col).1 j - (eI (eM row).1).1 j)) ≤ D :=
          Finset.sum_le_sum fun j _ => (Nat.sub_le _ _).trans (mem_degBox.mp (eN col).2 j)
        exact (hcPow_bd _ _).trans (Nat.pow_le_pow_right (by omega) hsum_le)
      calc (∏ j : Fin m, (Nat.choose ((eN col).1 j) ((eI (eM row).1).1 j) : ℤ)).natAbs *
            (cPow (∑ j : Fin m, ((eN col).1 j - (eI (eM row).1).1 j)) (eM row).2).natAbs
          ≤ 2 ^ D * A ^ D := Nat.mul_le_mul hchoose hc
        _ = (2 * A) ^ D := (mul_pow 2 A D).symm
    · simp
  obtain ⟨x, ⟨col₀, hx₀⟩, hAx, hx_bd⟩ := siegel_lemma_half hM_pos hMN Mat hB_pos hMat_bd
  let P : MvPolynomial (Fin m) ℤ :=
    ∑ col : Fin N, MvPolynomial.monomial (toExp (eN col).1) (x col)
  have hP_ne : P ≠ 0 := by
    intro h0
    have hc := congrArg (fun f : MvPolynomial (Fin m) ℤ => f.coeff (toExp (eN col₀).1)) h0
    simp only [P, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial] at hc
    change (∑ col : Fin N, if toExp (eN col).1 = toExp (eN col₀).1 then x col else 0) = 0 at hc
    rw [Finset.sum_eq_single col₀] at hc
    · simp only [ite_true] at hc; exact hx₀ hc
    · intro col _ hne
      rw [if_neg]
      intro hexp
      apply hne
      apply eN.injective
      ext j
      exact congrArg (fun f : Fin m →₀ ℕ => f j) hexp
    · intro h; exact absurd (Finset.mem_univ col₀) h
  have hP_deg : ∀ j : Fin m, P.degreeOf j ≤ d j := by
    intro j
    refine degreeOf_sum_le Finset.univ _ j (d j) fun col _ => ?_
    rw [degreeOf_le_iff]
    intro a ha
    have ha_eq : a = toExp (eN col).1 := by
      have := MvPolynomial.support_monomial_subset ha
      exact Finset.mem_singleton.mp this
    rw [ha_eq, toExp_apply]
    exact mem_degBox.mp (eN col).2 j
  have hP_L1 : polyL1 P ≤ (8 * A) ^ D := by
    have hN_le : N ≤ 2 ^ D := by
      dsimp only [N, D]
      rw [card_degBox, ← Finset.prod_pow_eq_pow_sum]
      refine Finset.prod_le_prod fun j _ => ?_
      have := Nat.lt_two_pow_self (n := d j)
      omega
    calc polyL1 P ≤ ∑ col : Fin N, polyL1 (MvPolynomial.monomial (toExp (eN col).1) (x col)) :=
          polyL1_sum_le _ _
      _ = ∑ col : Fin N, (x col).natAbs := Finset.sum_congr rfl fun col _ => polyL1_monomial _ _
      _ ≤ ∑ _col : Fin N, (N * B) := Finset.sum_le_sum fun col _ => hx_bd col
      _ = N * (N * B) := by simp
      _ ≤ 2 ^ D * (2 ^ D * (2 * A) ^ D) :=
          Nat.mul_le_mul hN_le (Nat.mul_le_mul_right _ hN_le)
      _ = (8 * A) ^ D := by
          rw [← mul_assoc, ← mul_pow, ← mul_pow]
          congr 1; ring
  have hPR_ne : MvPolynomial.map (Int.castRingHom ℝ) P ≠ 0 := fun h0 =>
    hP_ne (MvPolynomial.map_injective (Int.castRingHom ℝ) Int.cast_injective (by rwa [map_zero]))
  have hP_ind : (1 / 2 - δ) * (m : ℝ) ≤
      polyIndex (MvPolynomial.map (Int.castRingHom ℝ) P) (fun _ => α) d := by
    refine le_polyIndex_of_forall_eq_zero hPR_ne fun i hi => ?_
    by_cases hbox : ∀ j, i j ≤ d j
    · have hi_mem : i ∈ I := Finset.mem_filter.mpr ⟨mem_degBox.mpr hbox, hi⟩
      let iIdx : Fin I.card := eI.symm ⟨i, hi_mem⟩
      have hi_eq : (eI iIdx).1 = i := by simp [iIdx]
      rw [← hasseDeriv_map]
      simp only [P, hasseDeriv_sum, map_sum]
      have hterm : ∀ col : Fin N,
          MvPolynomial.eval (fun _ => α) (MvPolynomial.map (Int.castRingHom ℝ)
            (hasseDeriv i (MvPolynomial.monomial (toExp (eN col).1) (x col)))) =
          ∑ u : Fin r, ((Mat (eM.symm (iIdx, u)) col * x col : ℤ) : ℝ) * α ^ u.val := by
        intro col
        rw [hasseDeriv_monomial]
        simp only [toExp_apply]
        by_cases hle : ∀ j, i j ≤ (eN col).1 j
        · rw [if_pos hle, MvPolynomial.map_monomial, MvPolynomial.eval_monomial]
          rw [Finsupp.prod_fintype _ _ (fun _ => by simp)]
          simp only [toExp_apply, Finset.prod_pow_eq_pow_sum, Int.coe_castRingHom, Int.cast_mul,
            Int.cast_prod, Int.cast_natCast]
          rw [hcPow_eq (∑ j : Fin m, ((eN col).1 j - i j)), Finset.mul_sum]
          refine Finset.sum_congr rfl fun u _ => ?_
          dsimp only [Mat]
          rw [Equiv.apply_symm_apply, hi_eq, if_pos hle]
          push_cast; ring
        · rw [if_neg hle, map_zero, map_zero]
          symm
          refine Finset.sum_eq_zero fun u _ => ?_
          dsimp only [Mat]
          rw [Equiv.apply_symm_apply, hi_eq, if_neg hle]
          simp
      calc ∑ col : Fin N, MvPolynomial.eval (fun _ => α) (MvPolynomial.map (Int.castRingHom ℝ)
              (hasseDeriv i (MvPolynomial.monomial (toExp (eN col).1) (x col))))
          = ∑ col : Fin N, ∑ u : Fin r, ((Mat (eM.symm (iIdx, u)) col * x col : ℤ) : ℝ) * α ^ u.val :=
            Finset.sum_congr rfl fun col _ => hterm col
        _ = ∑ u : Fin r, (∑ col : Fin N, ((Mat (eM.symm (iIdx, u)) col * x col : ℤ) : ℝ)) * α ^ u.val := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun u _ => (Finset.sum_mul _ _ _).symm
        _ = ∑ u : Fin r, (((∑ col : Fin N, Mat (eM.symm (iIdx, u)) col * x col : ℤ) : ℝ)) * α ^ u.val := by
            refine Finset.sum_congr rfl fun u _ => by push_cast; rfl
        _ = ∑ u : Fin r, ((0 : ℤ) : ℝ) * α ^ u.val := by
            refine Finset.sum_congr rfl fun u _ => by rw [hAx (eM.symm (iIdx, u))]
        _ = 0 := by simp
    · push_neg at hbox
      obtain ⟨j₀, hj₀⟩ := hbox
      have hdegR : (MvPolynomial.map (Int.castRingHom ℝ) P).degreeOf j₀ < i j₀ :=
        lt_of_le_of_lt ((degreeOf_map_le _ _ _).trans (hP_deg j₀)) hj₀
      rw [hasseDeriv_eq_zero_of_degreeOf_lt hdegR, map_zero]
  exact ⟨P, hP_ne, hP_deg, hP_L1, hP_ind⟩

/-! ### Roth's Theorem for irrational algebraic integers -/

lemma coprime_approx_reduction {α ε : ℝ} (hε : 0 < ε)
    (hcop : ∃ C : ℝ, 0 < C ∧ ∀ p : ℤ, ∀ q : ℕ, 1 ≤ q → p.natAbs.Coprime q →
      C / ((q : ℝ) ^ (2 + ε)) ≤ |α - (p : ℝ) / (q : ℝ)|) :
    ∃ C : ℝ, 0 < C ∧ ∀ p : ℤ, ∀ q : ℕ, 1 ≤ q →
      C / ((q : ℝ) ^ (2 + ε)) ≤ |α - (p : ℝ) / (q : ℝ)| := by
  obtain ⟨C, hC, hbd⟩ := hcop
  refine ⟨C, hC, fun p q hq => ?_⟩
  let g : ℕ := Nat.gcd p.natAbs q
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right p.natAbs hq
  let p' : ℤ := p / (g : ℤ)
  let q' : ℕ := q / g
  have hq'_pos : 1 ≤ q' := Nat.div_pos (Nat.le_of_dvd hq (Nat.gcd_dvd_right _ _)) hg_pos
  have hp_dvd : (g : ℤ) ∣ p := Int.natCast_dvd.mpr (Nat.gcd_dvd_left _ _)
  have hq_dvd : g ∣ q := Nat.gcd_dvd_right _ _
  have hp'_abs : p'.natAbs = p.natAbs / g := by
    have hmul : (g : ℤ) * p' = p := Int.mul_ediv_cancel' hp_dvd
    have habs := congrArg Int.natAbs hmul
    rw [Int.natAbs_mul, Int.natAbs_natCast] at habs
    exact Nat.eq_div_of_mul_eq_right (Nat.ne_of_gt hg_pos) habs
  have hcop' : p'.natAbs.Coprime q' := by
    rw [hp'_abs]
    exact Nat.coprime_div_gcd_div_gcd hg_pos
  have hfrac : (p : ℝ) / (q : ℝ) = (p' : ℝ) / (q' : ℝ) := by
    have hp_eq : (p : ℝ) = (g : ℝ) * (p' : ℝ) := by exact_mod_cast (Int.mul_ediv_cancel' hp_dvd).symm
    have hq_eq : (q : ℝ) = (g : ℝ) * (q' : ℝ) := by exact_mod_cast (Nat.mul_div_cancel' hq_dvd).symm
    have hg_ne : (g : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hg_pos)
    rw [hp_eq, hq_eq, mul_div_mul_left _ _ hg_ne]
  have hq'_le : (q' : ℝ) ≤ (q : ℝ) := by exact_mod_cast Nat.div_le_self q g
  have hpow_le : (q' : ℝ) ^ (2 + ε) ≤ (q : ℝ) ^ (2 + ε) :=
    Real.rpow_le_rpow (Nat.cast_nonneg _) hq'_le (by linarith)
  have hq'_pos_r : (0 : ℝ) < (q' : ℝ) ^ (2 + ε) := Real.rpow_pos_of_pos (by exact_mod_cast hq'_pos) _
  calc C / (q : ℝ) ^ (2 + ε) ≤ C / (q' : ℝ) ^ (2 + ε) :=
        div_le_div_of_nonneg_left hC.le hq'_pos_r hpow_le
    _ ≤ |α - (p' : ℝ) / (q' : ℝ)| := hbd p' q' hq'_pos hcop'
    _ = |α - (p : ℝ) / (q : ℝ)| := by rw [← hfrac]

lemma exists_inf_coprime_approx_of_not_roth {α ε : ℝ} (hirr : Irrational α) (hε : 0 < ε)
    (hnot : ¬ ∃ C : ℝ, 0 < C ∧ ∀ p : ℤ, ∀ q : ℕ, 1 ≤ q →
      C / ((q : ℝ) ^ (2 + ε)) ≤ |α - (p : ℝ) / (q : ℝ)|) :
    ∀ Q : ℕ, ∃ p : ℤ, ∃ q : ℕ,
      Q ≤ q ∧ 1 ≤ q ∧ p.natAbs.Coprime q ∧ |α - (p : ℝ) / (q : ℝ)| < 1 / ((q : ℝ) ^ (2 + ε)) := by
  by_contra h
  push_neg at h
  obtain ⟨Q₀, hQ₀⟩ := h
  apply hnot
  apply coprime_approx_reduction hε
  let M : ℕ := Q₀ * (Nat.ceil |α| + 2)
  let S : Finset (ℤ × ℕ) := (Finset.Icc (-(M : ℤ)) (M : ℤ)) ×ˢ (Finset.Icc 1 Q₀)
  let vals : Finset ℝ := insert (1 : ℝ) (S.image fun pq => |α - (pq.1 : ℝ) / (pq.2 : ℝ)| * (pq.2 : ℝ) ^ (2 + ε))
  have hvals_ne : vals.Nonempty := Finset.insert_nonempty _ _
  let C : ℝ := vals.min' hvals_ne
  have hC_pos : 0 < C := by
    have hmem := Finset.min'_mem vals hvals_ne
    rcases Finset.mem_insert.mp hmem with h1 | himg
    · dsimp only [C]; rw [h1]; norm_num
    · obtain ⟨⟨p, q⟩, hpq, heq⟩ := Finset.mem_image.mp himg
      dsimp only [C]; rw [← heq]
      have hq1 : 1 ≤ q := (Finset.mem_Icc.mp (Finset.mem_product.mp hpq).2).1
      have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq1
      have hne_rat : α ≠ (p : ℝ) / (q : ℝ) := by
        intro heq_r
        apply hirr
        exact ⟨(p : ℚ) / (q : ℚ), by push_cast; exact heq_r.symm⟩
      have habs_pos : 0 < |α - (p : ℝ) / (q : ℝ)| := abs_pos.mpr (sub_ne_zero.mpr hne_rat)
      exact mul_pos habs_pos (Real.rpow_pos_of_pos hq_pos _)
  have hC_le1 : C ≤ 1 := Finset.min'_le vals 1 (Finset.mem_insert_self _ _)
  refine ⟨C, hC_pos, fun p q hq hcop => ?_⟩
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hpow_pos : (0 : ℝ) < (q : ℝ) ^ (2 + ε) := Real.rpow_pos_of_pos hq_pos _
  by_cases hbig : Q₀ ≤ q
  · calc C / (q : ℝ) ^ (2 + ε) ≤ 1 / (q : ℝ) ^ (2 + ε) := div_le_div_of_nonneg_right hC_le1 hpow_pos.le
      _ ≤ |α - (p : ℝ) / (q : ℝ)| := hQ₀ p q hbig hq hcop
  · push_neg at hbig
    by_cases hp_bd : -(M : ℤ) ≤ p ∧ p ≤ (M : ℤ)
    · have hmemS : (p, q) ∈ S :=
        Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr hp_bd, Finset.mem_Icc.mpr ⟨hq, hbig.le⟩⟩
      have hle : C ≤ |α - (p : ℝ) / (q : ℝ)| * (q : ℝ) ^ (2 + ε) :=
        Finset.min'_le vals _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hmemS))
      exact (div_le_iff₀ hpow_pos).mpr hle
    · have hp_gt : (M : ℝ) < |(p : ℝ)| := by
        by_cases h1 : p < -(M : ℤ)
        · have : (p : ℝ) < -(M : ℝ) := by exact_mod_cast h1
          rw [abs_of_neg (by have : (0 : ℝ) ≤ M := Nat.cast_nonneg _; linarith)]; linarith
        · have h2 : (M : ℤ) < p := by omega
          have : (M : ℝ) < (p : ℝ) := by exact_mod_cast h2
          rw [abs_of_pos (by have : (0 : ℝ) ≤ M := Nat.cast_nonneg _; linarith)]; linarith
      have hfrac_gt : |α| + 1 ≤ |(p : ℝ) / (q : ℝ)| := by
        rw [abs_div, abs_of_pos hq_pos, le_div_iff₀ hq_pos]
        have hq_le : (q : ℝ) ≤ (Q₀ : ℝ) := by exact_mod_cast hbig.le
        have hceil : |α| ≤ (Nat.ceil |α| : ℝ) := Nat.le_ceil |α|
        have hM_eq : (M : ℝ) = (Q₀ : ℝ) * ((Nat.ceil |α| : ℝ) + 2) := by simp [M]
        nlinarith [abs_nonneg α]
      have hdiff_ge1 : 1 ≤ |α - (p : ℝ) / (q : ℝ)| := by
        have htri : |(p : ℝ) / (q : ℝ)| - |α| ≤ |α - (p : ℝ) / (q : ℝ)| := by
          rw [abs_sub_comm]
          exact abs_sub_abs_le_abs_sub _ _
        linarith
      have hpow_ge1 : (1 : ℝ) ≤ (q : ℝ) ^ (2 + ε) := Real.one_le_rpow (by exact_mod_cast hq) (by linarith)
      calc C / (q : ℝ) ^ (2 + ε) ≤ 1 / 1 := div_le_div₀ zero_le_one hC_le1 zero_lt_one hpow_ge1
        _ = 1 := div_one 1
        _ ≤ |α - (p : ℝ) / (q : ℝ)| := hdiff_ge1

lemma clear_denoms_eval_int {m : ℕ} (Q : MvPolynomial (Fin m) ℤ) (d : Fin m → ℕ)
    (hdeg : ∀ j, Q.degreeOf j ≤ d j) (p : Fin m → ℤ) (q : Fin m → ℕ) (hq : ∀ j, 0 < q j) :
    ∃ z : ℤ, (∏ j : Fin m, (q j : ℝ) ^ (d j)) *
        MvPolynomial.eval (fun j => (p j : ℝ) / (q j : ℝ)) (MvPolynomial.map (Int.castRingHom ℝ) Q) = (z : ℝ) := by
  let z : ℤ := ∑ a ∈ Q.support, Q.coeff a * ∏ j : Fin m, p j ^ a j * (q j : ℤ) ^ (d j - a j)
  refine ⟨z, ?_⟩
  rw [MvPolynomial.eval_map, MvPolynomial.eval₂_eq', Finset.mul_sum]
  simp only [z, Int.cast_sum, Int.cast_mul, Int.cast_prod, Int.cast_pow, Int.cast_natCast, Int.coe_castRingHom]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [mul_left_comm, ← Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl fun j _ => ?_
  have hle : a j ≤ d j := (le_degreeOf_of_mem_support j ha).trans (hdeg j)
  have hq_ne : (q j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (hq j))
  rw [div_pow, ← mul_div_assoc, mul_comm ((q j : ℝ) ^ d j), mul_div_assoc]
  congr 1
  rw [div_eq_iff (pow_ne_zero _ hq_ne), ← pow_add, Nat.sub_add_cancel hle]

lemma roth_eval_lower_bound {m : ℕ}
    {Q : MvPolynomial (Fin m) ℤ} {d : Fin m → ℕ} (hQ_deg : ∀ j, Q.degreeOf j ≤ d j)
    {p : Fin m → ℤ} {q : Fin m → ℕ} (hq_pos : ∀ j, 0 < q j)
    {q₀ d₁ : ℕ} (hq₀_pos : 0 < q₀) {δ : ℝ}
    (hqd_hi : ∀ j, (q j : ℝ) ^ (d j : ℝ) ≤ (q₀ : ℝ) ^ ((1 + δ) * (d₁ : ℝ)))
    (hQR_eval_ne : MvPolynomial.eval (fun j => (p j : ℝ) / (q j : ℝ))
      (MvPolynomial.map (Int.castRingHom ℝ) Q) ≠ 0) :
    (q₀ : ℝ) ^ (-((1 + δ) * (m : ℝ) * (d₁ : ℝ))) ≤
      |MvPolynomial.eval (fun j => (p j : ℝ) / (q j : ℝ))
        (MvPolynomial.map (Int.castRingHom ℝ) Q)| := by
  let ξ : Fin m → ℝ := fun j => (p j : ℝ) / (q j : ℝ)
  let QR : MvPolynomial (Fin m) ℝ := MvPolynomial.map (Int.castRingHom ℝ) Q
  obtain ⟨z, hz⟩ := clear_denoms_eval_int Q d hQ_deg p q hq_pos
  have hprod_pos : (0 : ℝ) < ∏ j : Fin m, (q j : ℝ) ^ (d j) :=
    Finset.prod_pos fun j _ => pow_pos (by exact_mod_cast hq_pos j) _
  have hz_ne : z ≠ 0 := by
    intro hz0
    rw [hz0, Int.cast_zero] at hz
    exact mul_ne_zero hprod_pos.ne' hQR_eval_ne hz
  have habs_z : (1 : ℝ) ≤ |(z : ℝ)| := by
    have h1 : 1 ≤ z.natAbs := Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr hz_ne)
    rw [← Int.cast_abs, ← Int.natCast_natAbs]
    exact_mod_cast h1
  have hprod_le : (∏ j : Fin m, (q j : ℝ) ^ (d j)) ≤ (q₀ : ℝ) ^ ((1 + δ) * (m : ℝ) * (d₁ : ℝ)) := by
    calc ∏ j : Fin m, (q j : ℝ) ^ (d j)
        = ∏ j : Fin m, (q j : ℝ) ^ (d j : ℝ) := Finset.prod_congr rfl fun j _ => (Real.rpow_natCast _ _).symm
      _ ≤ ∏ _j : Fin m, (q₀ : ℝ) ^ ((1 + δ) * (d₁ : ℝ)) :=
          Finset.prod_le_prod₀ (fun _ _ => by positivity) fun j _ => hqd_hi j
      _ = ((q₀ : ℝ) ^ ((1 + δ) * (d₁ : ℝ))) ^ m := by simp
      _ = (q₀ : ℝ) ^ ((1 + δ) * (m : ℝ) * (d₁ : ℝ)) := by
          rw [← Real.rpow_natCast ((q₀ : ℝ) ^ _), ← Real.rpow_mul (Nat.cast_nonneg _)]
          congr 1; ring
  have h1_le : (1 : ℝ) ≤ (q₀ : ℝ) ^ ((1 + δ) * (m : ℝ) * (d₁ : ℝ)) * |MvPolynomial.eval ξ QR| := by
    calc (1 : ℝ) ≤ |(z : ℝ)| := habs_z
      _ = |(∏ j : Fin m, (q j : ℝ) ^ (d j)) * MvPolynomial.eval ξ QR| := by rw [hz]
      _ = (∏ j : Fin m, (q j : ℝ) ^ (d j)) * |MvPolynomial.eval ξ QR| := by
          rw [abs_mul, abs_of_pos hprod_pos]
      _ ≤ (q₀ : ℝ) ^ ((1 + δ) * (m : ℝ) * (d₁ : ℝ)) * |MvPolynomial.eval ξ QR| :=
          mul_le_mul_of_nonneg_right hprod_le (abs_nonneg _)
  have hq0_pos_r : (0 : ℝ) < (q₀ : ℝ) := by exact_mod_cast hq₀_pos
  rw [Real.rpow_neg hq0_pos_r.le, ← one_div, div_le_iff₀ (Real.rpow_pos_of_pos hq0_pos_r _)]
  linarith

lemma roth_eval_upper_bound {m : ℕ}
    {α Bα ε δ : ℝ} (hBα_ge1 : 1 ≤ Bα) (hα_le_Bα : |α| ≤ Bα) (hε_pos : 0 < ε)
    {C₀ : ℕ} (hC₀_pos : 1 ≤ C₀)
    {Q : MvPolynomial (Fin m) ℤ} {d : Fin m → ℕ} (hd_pos : ∀ j, 0 < d j)
    (hQ_deg : ∀ j, Q.degreeOf j ≤ d j)
    (hQ_L1 : polyL1 Q ≤ (2 * C₀) ^ (∑ j : Fin m, d j))
    (hQ_ind_α : (1 / 2 - 2 * δ) * (m : ℝ) ≤
      polyIndex (MvPolynomial.map (Int.castRingHom ℝ) Q) (fun _ => α) d)
    {p : Fin m → ℤ} {q : Fin m → ℕ} (hq_approx : ∀ j, |α - (p j : ℝ) / (q j : ℝ)| < 1 / (q j : ℝ) ^ (2 + ε))
    {q₀ d₁ : ℕ} (hq₀_pos : 0 < q₀) (hsum_d : ∑ j : Fin m, d j ≤ 2 * d₁)
    (hqd_lo : ∀ j, (q₀ : ℝ) ^ (d₁ : ℝ) ≤ (q j : ℝ) ^ (d j : ℝ)) :
    |MvPolynomial.eval (fun j => (p j : ℝ) / (q j : ℝ))
        (MvPolynomial.map (Int.castRingHom ℝ) Q)| ≤
      (8 * Bα * (C₀ : ℝ)) ^ (2 * d₁) *
        (q₀ : ℝ) ^ (-((2 + ε) * (1 / 2 - 2 * δ) * (m : ℝ) * (d₁ : ℝ))) := by
  let ξ : Fin m → ℝ := fun j => (p j : ℝ) / (q j : ℝ)
  let QR : MvPolynomial (Fin m) ℝ := MvPolynomial.map (Int.castRingHom ℝ) Q
  have hQR_deg : ∀ j : Fin m, QR.degreeOf j ≤ d j := fun j =>
    (degreeOf_map_le _ _ _).trans (hQ_deg j)
  rw [taylor_eval QR d hQR_deg (fun _ => α) ξ]
  let D : ℕ := ∑ j : Fin m, d j
  have hterm_bd : ∀ k ∈ degBox d,
      |MvPolynomial.eval (fun _ => α) (hasseDeriv k QR) * ∏ j : Fin m, (ξ j - α) ^ (k j)| ≤
        (4 * Bα * (C₀ : ℝ)) ^ D *
          (q₀ : ℝ) ^ (-((2 + ε) * (1 / 2 - 2 * δ) * (m : ℝ) * (d₁ : ℝ))) := by
    intro k _
    by_cases hlt : indexWeight d k < (1 / 2 - 2 * δ) * (m : ℝ)
    · have h0 : MvPolynomial.eval (fun _ => α) (hasseDeriv k QR) = 0 :=
        hasseDeriv_eval_eq_zero_of_lt_polyIndex (lt_of_lt_of_le hlt hQ_ind_α)
      rw [h0, zero_mul, abs_zero]
      positivity
    · push_neg at hlt
      rw [abs_mul, Finset.abs_prod]
      have hderiv_bd : |MvPolynomial.eval (fun _ => α) (hasseDeriv k QR)| ≤ (4 * Bα * (C₀ : ℝ)) ^ D := by
        have hmap : hasseDeriv k QR = MvPolynomial.map (Int.castRingHom ℝ) (hasseDeriv k Q) := by
          simp only [QR, hasseDeriv_map]
        have hval : MvPolynomial.eval (fun _ => α) (MvPolynomial.map (Int.castRingHom ℝ) (hasseDeriv k Q)) =
            MvPolynomial.aeval (fun _ => α) (hasseDeriv k Q) := by
          rw [MvPolynomial.eval_map, MvPolynomial.aeval_def]
          rfl
        rw [hmap, hval]
        have hdk_deg : ∀ j, (hasseDeriv k Q).degreeOf j ≤ d j := fun j =>
          (degreeOf_hasseDeriv_le k Q j).trans ((Nat.sub_le _ _).trans (hQ_deg j))
        have h1 := abs_eval_le_polyL1 (hasseDeriv k Q) d hdk_deg (fun _ => α) hBα_ge1 (fun _ => hα_le_Bα)
        have h2 : polyL1 (hasseDeriv k Q) ≤ (4 * C₀) ^ D := by
          calc polyL1 (hasseDeriv k Q) ≤ 2 ^ D * polyL1 Q := polyL1_hasseDeriv_le k Q d hQ_deg
            _ ≤ 2 ^ D * (2 * C₀) ^ D := Nat.mul_le_mul_left _ hQ_L1
            _ = (4 * C₀) ^ D := by rw [← mul_pow]; congr 1; ring
        calc |MvPolynomial.aeval (fun _ => α) (hasseDeriv k Q)|
            ≤ (polyL1 (hasseDeriv k Q) : ℝ) * Bα ^ D := h1
          _ ≤ ((4 * C₀ : ℕ) : ℝ) ^ D * Bα ^ D := by
              refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              exact_mod_cast h2
          _ = (4 * Bα * (C₀ : ℝ)) ^ D := by push_cast; rw [← mul_pow]; congr 1; ring
      have hdiff_bd : (∏ j : Fin m, |(ξ j - α) ^ (k j)|) ≤
          (q₀ : ℝ) ^ (-((2 + ε) * (1 / 2 - 2 * δ) * (m : ℝ) * (d₁ : ℝ))) := by
        have hq0_ge1 : (1 : ℝ) ≤ (q₀ : ℝ) := by exact_mod_cast hq₀_pos
        have hq0_pos : (0 : ℝ) < (q₀ : ℝ) := by exact_mod_cast hq₀_pos
        have hfac : ∀ j : Fin m, |(ξ j - α) ^ (k j)| ≤
            (q₀ : ℝ) ^ (-((2 + ε) * ((k j : ℝ) / (d j : ℝ)) * (d₁ : ℝ))) := by
          intro j
          rw [abs_pow, abs_sub_comm]
          have happrox : |α - ξ j| ≤ (q j : ℝ) ^ (-(2 + ε)) := by
            have h := hq_approx j
            rw [Real.rpow_neg (Nat.cast_nonneg _), ← one_div]
            exact h.le
          have hpow1 : |α - ξ j| ^ (k j) ≤ ((q j : ℝ) ^ (-(2 + ε))) ^ (k j) :=
            pow_le_pow_left₀ (abs_nonneg _) happrox (k j)
          have hpow2 : ((q j : ℝ) ^ (-(2 + ε))) ^ (k j) =
              ((q j : ℝ) ^ (d j : ℝ)) ^ (-((2 + ε) * ((k j : ℝ) / (d j : ℝ)))) := by
            rw [← Real.rpow_natCast ((q j : ℝ) ^ _), ← Real.rpow_mul (Nat.cast_nonneg _),
              ← Real.rpow_mul (Nat.cast_nonneg _)]
            congr 1
            have hdj_ne : (d j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (hd_pos j))
            field_simp [hdj_ne]
          have hexp_np : -((2 + ε) * ((k j : ℝ) / (d j : ℝ))) ≤ 0 := neg_nonpos.mpr (by positivity)
          have hpow3 : ((q j : ℝ) ^ (d j : ℝ)) ^ (-((2 + ε) * ((k j : ℝ) / (d j : ℝ)))) ≤
              ((q₀ : ℝ) ^ (d₁ : ℝ)) ^ (-((2 + ε) * ((k j : ℝ) / (d j : ℝ)))) :=
            Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hq0_pos _) (hqd_lo j) hexp_np
          have hpow4 : ((q₀ : ℝ) ^ (d₁ : ℝ)) ^ (-((2 + ε) * ((k j : ℝ) / (d j : ℝ)))) =
              (q₀ : ℝ) ^ (-((2 + ε) * ((k j : ℝ) / (d j : ℝ)) * (d₁ : ℝ))) := by
            rw [← Real.rpow_mul hq0_pos.le]
            congr 1; ring
          exact hpow1.trans (hpow2 ▸ (hpow3.trans_eq hpow4))
        calc ∏ j : Fin m, |(ξ j - α) ^ (k j)|
            ≤ ∏ j : Fin m, (q₀ : ℝ) ^ (-((2 + ε) * ((k j : ℝ) / (d j : ℝ)) * (d₁ : ℝ))) :=
              Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun j _ => hfac j
          _ = (q₀ : ℝ) ^ (∑ j : Fin m, -((2 + ε) * ((k j : ℝ) / (d j : ℝ)) * (d₁ : ℝ))) :=
              (Real.rpow_sum_of_pos hq0_pos _ _).symm
          _ = (q₀ : ℝ) ^ (-((2 + ε) * indexWeight d k * (d₁ : ℝ))) := by
              congr 1
              rw [Finset.sum_neg_distrib]
              congr 1
              unfold indexWeight
              rw [Finset.mul_sum, Finset.sum_mul]
          _ ≤ (q₀ : ℝ) ^ (-((2 + ε) * (1 / 2 - 2 * δ) * (m : ℝ) * (d₁ : ℝ))) := by
              refine Real.rpow_le_rpow_of_exponent_le hq0_ge1 ?_
              have h2e : 0 ≤ (2 + ε) * (d₁ : ℝ) := by positivity
              nlinarith
      exact mul_le_mul hderiv_bd hdiff_bd (Finset.prod_nonneg fun _ _ => abs_nonneg _) (by positivity)
  have hcard_le : ((degBox d).card : ℝ) ≤ (2 : ℝ) ^ D := by
    have hnat : (degBox d).card ≤ 2 ^ D := by
      rw [card_degBox, ← Finset.prod_pow_eq_pow_sum]
      refine Finset.prod_le_prod fun j _ => ?_
      have := Nat.lt_two_pow_self (n := d j)
      omega
    exact_mod_cast hnat
  have hbase_ge1 : 1 ≤ 8 * Bα * (C₀ : ℝ) := by
    have hC1 : (1 : ℝ) ≤ (C₀ : ℝ) := by exact_mod_cast hC₀_pos
    nlinarith
  calc |∑ k ∈ degBox d, MvPolynomial.eval (fun _ => α) (hasseDeriv k QR) * ∏ j : Fin m, (ξ j - α) ^ (k j)|
      ≤ ∑ k ∈ degBox d, |MvPolynomial.eval (fun _ => α) (hasseDeriv k QR) * ∏ j : Fin m, (ξ j - α) ^ (k j)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k ∈ degBox d, ((4 * Bα * (C₀ : ℝ)) ^ D *
          (q₀ : ℝ) ^ (-((2 + ε) * (1 / 2 - 2 * δ) * (m : ℝ) * (d₁ : ℝ)))) :=
        Finset.sum_le_sum hterm_bd
    _ = ((degBox d).card : ℝ) * ((4 * Bα * (C₀ : ℝ)) ^ D *
          (q₀ : ℝ) ^ (-((2 + ε) * (1 / 2 - 2 * δ) * (m : ℝ) * (d₁ : ℝ)))) := by simp
    _ ≤ (2 : ℝ) ^ D * ((4 * Bα * (C₀ : ℝ)) ^ D *
          (q₀ : ℝ) ^ (-((2 + ε) * (1 / 2 - 2 * δ) * (m : ℝ) * (d₁ : ℝ)))) :=
        mul_le_mul_of_nonneg_right hcard_le (by positivity)
    _ = (8 * Bα * (C₀ : ℝ)) ^ D *
          (q₀ : ℝ) ^ (-((2 + ε) * (1 / 2 - 2 * δ) * (m : ℝ) * (d₁ : ℝ))) := by
        rw [← mul_assoc, ← mul_pow]; congr 2; ring
    _ ≤ (8 * Bα * (C₀ : ℝ)) ^ (2 * d₁) *
          (q₀ : ℝ) ^ (-((2 + ε) * (1 / 2 - 2 * δ) * (m : ℝ) * (d₁ : ℝ))) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hbase_ge1 hsum_d) (by positivity)

theorem roth_algebraic_integer {α : ℝ} (hirr : Irrational α)
    {F : Polynomial ℤ} (hmonic : F.Monic) (hF0 : Polynomial.aeval α F = 0)
    {ε : ℝ} (hε_pos : 0 < ε) (hε_le : ε ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ p : ℤ, ∀ q : ℕ, 1 ≤ q →
      C / ((q : ℝ) ^ (2 + ε)) ≤ |α - (p : ℝ) / (q : ℝ)| := by
  by_contra hnot
  have hinf := exists_inf_coprime_approx_of_not_roth hirr hε_pos hnot
  -- Show degree r = F.natDegree >= 2
  let r : ℕ := F.natDegree
  have hr : 2 ≤ r := by
    by_contra hlt
    push_neg at hlt
    by_cases hr0 : r = 0
    · have hF1 : F = 1 := Polynomial.eq_one_of_monic_natDegree_zero hmonic hr0
      rw [hF1, map_one] at hF0
      exact one_ne_zero hF0
    · have hr1 : r = 1 := by omega
      have hF_lin : F = Polynomial.X + Polynomial.C (F.coeff 0) := by
        ext k
        by_cases hk0 : k = 0
        · subst hk0; simp
        · by_cases hk1 : k = 1
          · subst hk1
            have hlc : F.coeff 1 = 1 := by rw [← hr1]; exact hmonic.coeff_natDegree
            rw [Polynomial.coeff_add, Polynomial.coeff_X_one, Polynomial.coeff_C_succ, add_zero, hlc]
          · have hgt : F.natDegree < k := by omega
            rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt, Polynomial.coeff_add,
              Polynomial.coeff_X, Polynomial.coeff_C, if_neg (Ne.symm hk1), if_neg hk0, add_zero]
      rw [hF_lin, map_add, Polynomial.aeval_X, Polynomial.aeval_C] at hF0
      simp only [eq_intCast] at hF0
      apply hirr
      exact ⟨-(F.coeff 0 : ℚ), by push_cast; linarith⟩
  -- Fix constants A, Bα, C₀, δ, m, ω
  let A : ℕ := 2 + ∑ u ∈ Finset.range r, (F.coeff u).natAbs
  have hA_ge2 : 2 ≤ A := by dsimp [A]; omega
  let Bα : ℝ := max 1 |α|
  have hBα_ge1 : 1 ≤ Bα := le_max_left 1 |α|
  have hα_le_Bα : |α| ≤ Bα := le_max_right 1 |α|
  let C₀ : ℕ := 8 * A
  have hC₀_ge16 : 16 ≤ C₀ := by dsimp [C₀]; omega
  let δ : ℝ := ε / 20
  have hδ_pos : 0 < δ := by positivity
  have hδ_le : δ ≤ 1 / 20 := by dsimp [δ]; linarith
  have hδ_half : δ < 1 / 2 := by linarith
  let m : ℕ := Nat.ceil ((r : ℝ) / (2 * δ ^ 2)) + 1
  have hm_pos : 0 < m := Nat.succ_pos _
  have hm_big : (r : ℝ) / (4 * δ ^ 2 * (m : ℝ)) ≤ 1 / 2 := by
    have hm_ge : (r : ℝ) / (2 * δ ^ 2) ≤ (m : ℝ) := by
      have h1 : (r : ℝ) / (2 * δ ^ 2) ≤ (Nat.ceil ((r : ℝ) / (2 * δ ^ 2)) : ℝ) := Nat.le_ceil _
      have h2 : ((Nat.ceil ((r : ℝ) / (2 * δ ^ 2)) : ℕ) : ℝ) ≤ (m : ℝ) := by
        dsimp [m]; push_cast; linarith
      exact h1.trans h2
    have hden_pos : 0 < 4 * δ ^ 2 * (m : ℝ) := by positivity
    rw [div_le_iff₀ hden_pos]
    have hmul : (r : ℝ) ≤ (m : ℝ) * (2 * δ ^ 2) := (div_le_iff₀ (by positivity)).mp hm_ge
    linarith
  let ω : ℝ := (δ / 16) ^ (2 ^ (m - 1))
  have hω_pos : 0 < ω := pow_pos (by positivity) _
  have hω_small : ω < (8 : ℝ) ^ (-((2 ^ (m - 1) : ℕ) : ℝ)) := by
    have hbase : δ / 16 < 1 / 8 := by linarith
    have hpow : (δ / 16) ^ (2 ^ (m - 1)) < (1 / 8 : ℝ) ^ (2 ^ (m - 1)) :=
      pow_lt_pow_left₀ hbase (by positivity) (pow_ne_zero _ (by norm_num))
    have heq : (1 / 8 : ℝ) ^ (2 ^ (m - 1)) = (8 : ℝ) ^ (-((2 ^ (m - 1) : ℕ) : ℝ)) := by
      rw [one_div, inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg (by norm_num)]
    exact heq ▸ hpow
  have hω_root : 8 * ω ^ ((1 : ℝ) / (2 ^ (m - 1) : ℕ)) = δ / 2 := by
    dsimp only [ω]
    rw [← Real.rpow_natCast (δ / 16), ← Real.rpow_mul (by positivity)]
    have hne : ((2 ^ (m - 1) : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (pow_ne_zero _ (by norm_num))
    rw [show ((2 ^ (m - 1) : ℕ) : ℝ) * ((1 : ℝ) / (2 ^ (m - 1) : ℕ)) = 1 by field_simp [hne],
      Real.rpow_one]
    ring
  -- Choose threshold Q₀ and rapidly growing sequence of coprime approximations (p_j, q_j)
  let Q1 : ℕ := Nat.ceil (((16 : ℝ) ^ m * (C₀ : ℝ) ^ 2) ^ (1 / ω)) + 1
  let Q2 : ℕ := Nat.ceil (((8 * Bα * (C₀ : ℝ)) ^ 2) ^ (1 / (3 * δ * (m : ℝ)))) + 1
  let Q₀ : ℕ := max 2 (max Q1 Q2)
  let K_gap : ℕ := Nat.ceil (2 / ω) + 1
  have hK_ge : 2 / ω ≤ (K_gap : ℝ) := by
    have h1 : 2 / ω ≤ (Nat.ceil (2 / ω) : ℝ) := Nat.le_ceil _
    dsimp [K_gap]; push_cast; linarith
  have hK_pos : 1 ≤ K_gap := Nat.succ_pos _
  -- Build infinite sequence of rapidly growing coprime approximations
  have hseq_step : ∀ Q : ℕ, ∃ pq : ℤ × ℕ,
      Q ≤ pq.2 ∧ 1 ≤ pq.2 ∧ pq.1.natAbs.Coprime pq.2 ∧
        |α - (pq.1 : ℝ) / (pq.2 : ℝ)| < 1 / ((pq.2 : ℝ) ^ (2 + ε)) := fun Q => by
    obtain ⟨p, q, h1, h2, h3, h4⟩ := hinf Q
    exact ⟨(p, q), h1, h2, h3, h4⟩
  choose nextPQ hnextPQ using hseq_step
  let seq : ℕ → ℤ × ℕ := Nat.rec (nextPQ Q₀) (fun _ prev => nextPQ (prev.2 ^ K_gap))
  let p : Fin m → ℤ := fun j => (seq j.val).1
  let q : Fin m → ℕ := fun j => (seq j.val).2
  have hq_spec : ∀ n : ℕ, 1 ≤ (seq n).2 ∧ (seq n).1.natAbs.Coprime (seq n).2 ∧
      |α - ((seq n).1 : ℝ) / ((seq n).2 : ℝ)| < 1 / (((seq n).2 : ℝ) ^ (2 + ε)) := by
    intro n
    cases n with
    | zero => exact ⟨(hnextPQ Q₀).2.1, (hnextPQ Q₀).2.2.1, (hnextPQ Q₀).2.2.2⟩
    | succ k => exact ⟨(hnextPQ _).2.1, (hnextPQ _).2.2.1, (hnextPQ _).2.2.2⟩
  have hq0_ge : Q₀ ≤ q ⟨0, hm_pos⟩ := (hnextPQ Q₀).1
  have hq_step : ∀ n : ℕ, (seq n).2 ^ K_gap ≤ (seq (n + 1)).2 := fun n => (hnextPQ _).1
  have hq_mono : ∀ n : ℕ, Q₀ ≤ (seq n).2 ∧ (seq n).2 ≤ (seq (n + 1)).2 := by
    intro n
    induction n with
    | zero =>
      have h0 : Q₀ ≤ (seq 0).2 := (hnextPQ Q₀).1
      have h2 : 2 ≤ (seq 0).2 := (le_max_left 2 _).trans h0
      have hpow : (seq 0).2 ≤ (seq 0).2 ^ K_gap := Nat.le_self_pow (Nat.ne_of_gt hK_pos) _
      exact ⟨h0, hpow.trans (hq_step 0)⟩
    | succ k ih =>
      have hk : Q₀ ≤ (seq (k + 1)).2 := ih.1.trans ih.2
      have hpow : (seq (k + 1)).2 ≤ (seq (k + 1)).2 ^ K_gap := Nat.le_self_pow (Nat.ne_of_gt hK_pos) _
      exact ⟨hk, hpow.trans (hq_step (k + 1))⟩
  have hq_ge_2 : ∀ j : Fin m, 2 ≤ q j := fun j => (le_max_left 2 _).trans (hq_mono j.val).1
  have hq_pos : ∀ j : Fin m, 0 < q j := fun j => by have := hq_ge_2 j; omega
  have hlog_pos : ∀ j : Fin m, 0 < Real.log (q j : ℝ) := fun j => by
    have h2 : (2 : ℝ) ≤ (q j : ℝ) := by exact_mod_cast hq_ge_2 j
    exact Real.log_pos (by linarith)
  have hq_le_last : ∀ j : Fin m, q j ≤ q ⟨m - 1, by omega⟩ := by
    have hmono_le : ∀ a b : ℕ, a ≤ b → (seq a).2 ≤ (seq b).2 := by
      intro a b hab
      induction b with
      | zero =>
        have ha : a = 0 := by omega
        subst ha; exact le_rfl
      | succ k ih =>
        by_cases h : a ≤ k
        · exact (ih h).trans (hq_mono k).2
        · have ha : a = k + 1 := by omega
          subst ha; exact le_rfl
    intro j
    exact hmono_le j.val (m - 1) (by have := j.isLt; omega)
  -- Choose balancing degree vector d : Fin m → ℕ
  let q₀ : ℕ := q ⟨0, hm_pos⟩
  let d₁ : ℕ := Nat.ceil (Real.log (q ⟨m - 1, by omega⟩ : ℝ) / (δ * Real.log (q₀ : ℝ))) + 1
  have hd₁_pos : 0 < d₁ := Nat.succ_pos _
  let d : Fin m → ℕ := fun j => Nat.ceil ((d₁ : ℝ) * Real.log (q₀ : ℝ) / Real.log (q j : ℝ))
  have hd0_eq : d ⟨0, hm_pos⟩ = d₁ := by
    dsimp only [d, q₀]
    rw [mul_div_cancel_right₀ _ (hlog_pos ⟨0, hm_pos⟩).ne']
    exact Nat.ceil_natCast d₁
  have hd_pos : ∀ j : Fin m, 0 < d j := by
    intro j
    have hpos : (0 : ℝ) < (d₁ : ℝ) * Real.log (q₀ : ℝ) / Real.log (q j : ℝ) :=
      div_pos (mul_pos (by exact_mod_cast hd₁_pos) (hlog_pos ⟨0, hm_pos⟩)) (hlog_pos j)
    have hlt : (0 : ℝ) < (d j : ℝ) := hpos.trans_le (Nat.le_ceil _)
    exact_mod_cast hlt
  have hd_log_bounds : ∀ j : Fin m,
      (d₁ : ℝ) * Real.log (q₀ : ℝ) ≤ (d j : ℝ) * Real.log (q j : ℝ) ∧
      (d j : ℝ) * Real.log (q j : ℝ) ≤ (1 + δ) * (d₁ : ℝ) * Real.log (q₀ : ℝ) := by
    intro j
    have hlj := hlog_pos j
    have hl0 := hlog_pos ⟨0, hm_pos⟩
    have hceil_ge : (d₁ : ℝ) * Real.log (q₀ : ℝ) / Real.log (q j : ℝ) ≤ (d j : ℝ) := Nat.le_ceil _
    have hceil_lt : (d j : ℝ) < (d₁ : ℝ) * Real.log (q₀ : ℝ) / Real.log (q j : ℝ) + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    have hlow : (d₁ : ℝ) * Real.log (q₀ : ℝ) ≤ (d j : ℝ) * Real.log (q j : ℝ) :=
      (div_le_iff₀ hlj).mp hceil_ge
    have hhigh1 : (d j : ℝ) * Real.log (q j : ℝ) ≤ (d₁ : ℝ) * Real.log (q₀ : ℝ) + Real.log (q j : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_right hceil_lt.le hlj.le
      rw [add_mul, div_mul_cancel₀ _ hlj.ne', one_mul] at hmul
      exact hmul
    have hlj_le : Real.log (q j : ℝ) ≤ δ * (d₁ : ℝ) * Real.log (q₀ : ℝ) := by
      have h1 : Real.log (q j : ℝ) ≤ Real.log (q ⟨m - 1, by omega⟩ : ℝ) :=
        Real.log_le_log (by exact_mod_cast hq_pos j) (by exact_mod_cast hq_le_last j)
      have h2 : Real.log (q ⟨m - 1, by omega⟩ : ℝ) / (δ * Real.log (q₀ : ℝ)) ≤ (d₁ : ℝ) := by
        have ha := Nat.le_ceil (Real.log (q ⟨m - 1, by omega⟩ : ℝ) / (δ * Real.log (q₀ : ℝ)))
        dsimp only [d₁]; push_cast; linarith
      have h3 : Real.log (q ⟨m - 1, by omega⟩ : ℝ) ≤ (d₁ : ℝ) * (δ * Real.log (q₀ : ℝ)) :=
        (div_le_iff₀ (by positivity)).mp h2
      linarith
    exact ⟨hlow, by linarith⟩
  have hqd_bounds : ∀ j : Fin m,
      (q₀ : ℝ) ^ (d₁ : ℝ) ≤ (q j : ℝ) ^ (d j : ℝ) ∧
      (q j : ℝ) ^ (d j : ℝ) ≤ (q₀ : ℝ) ^ ((1 + δ) * (d₁ : ℝ)) := by
    intro j
    have hq0_pos : (0 : ℝ) < (q₀ : ℝ) := by exact_mod_cast hq_pos ⟨0, hm_pos⟩
    have hqj_pos : (0 : ℝ) < (q j : ℝ) := by exact_mod_cast hq_pos j
    have h := hd_log_bounds j
    constructor
    · rw [Real.rpow_def_of_pos hq0_pos, Real.rpow_def_of_pos hqj_pos, Real.exp_le_exp]
      linarith
    · rw [Real.rpow_def_of_pos hqj_pos, Real.rpow_def_of_pos hq0_pos, Real.exp_le_exp]
      linarith
  have hgap : ∀ j : Fin m, (h : j.val + 1 < m) → (d ⟨j.val + 1, h⟩ : ℝ) ≤ ω * (d j : ℝ) := by
    intro j h
    have hlog_step : (K_gap : ℝ) * Real.log (q j : ℝ) ≤ Real.log (q ⟨j.val + 1, h⟩ : ℝ) := by
      have hp : ((q j : ℝ) ^ K_gap) ≤ (q ⟨j.val + 1, h⟩ : ℝ) := by exact_mod_cast hq_step j.val
      have h1 := Real.log_le_log (pow_pos (by exact_mod_cast hq_pos j) K_gap) hp
      rwa [Real.log_pow] at h1
    have hlj := hlog_pos j
    have hlj1 := hlog_pos ⟨j.val + 1, h⟩
    have hlow := (hd_log_bounds j).1
    have hhigh := (hd_log_bounds ⟨j.val + 1, h⟩).2
    have h1 : (d ⟨j.val + 1, h⟩ : ℝ) * ((2 / ω) * Real.log (q j : ℝ)) ≤
        (d ⟨j.val + 1, h⟩ : ℝ) * Real.log (q ⟨j.val + 1, h⟩ : ℝ) := by
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
      exact (mul_le_mul_of_nonneg_right hK_ge hlj.le).trans hlog_step
    have h2 : (d ⟨j.val + 1, h⟩ : ℝ) * ((2 / ω) * Real.log (q j : ℝ)) ≤
        (1 + δ) * ((d j : ℝ) * Real.log (q j : ℝ)) := by
      have hlow' : (1 + δ) * ((d₁ : ℝ) * Real.log (q₀ : ℝ)) ≤
          (1 + δ) * ((d j : ℝ) * Real.log (q j : ℝ)) :=
        mul_le_mul_of_nonneg_left hlow (by positivity)
      linarith
    have h3 : (d ⟨j.val + 1, h⟩ : ℝ) * (2 / ω) ≤ (1 + δ) * (d j : ℝ) := by
      have hdiv := (mul_le_mul_iff_left₀ hlj).mp (by linarith : (d ⟨j.val + 1, h⟩ : ℝ) * (2 / ω) * Real.log (q j : ℝ) ≤ (1 + δ) * (d j : ℝ) * Real.log (q j : ℝ))
      exact hdiv
    have h4 : (d ⟨j.val + 1, h⟩ : ℝ) * 2 ≤ ω * (1 + δ) * (d j : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_right h3 hω_pos.le
      rw [mul_assoc, div_mul_cancel₀ _ hω_pos.ne'] at hmul
      linarith
    have h1d : 1 + δ ≤ 2 := by linarith
    have h5 : ω * (1 + δ) * (d j : ℝ) ≤ 2 * (ω * (d j : ℝ)) := by
      have hωd : 0 ≤ ω * (d j : ℝ) := mul_nonneg hω_pos.le (Nat.cast_nonneg _)
      nlinarith only [h1d, hωd]
    linarith
  have hsum_d : ∑ j : Fin m, d j ≤ 2 * d₁ := by
    have hω_half : ω ≤ 1 / 2 := by
      have h1 : (8 : ℝ) ^ (-((2 ^ (m - 1) : ℕ) : ℝ)) ≤ (8 : ℝ) ^ (-(1 : ℝ)) := by
        refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
        have : (1 : ℕ) ≤ 2 ^ (m - 1) := Nat.one_le_pow _ 2 (by norm_num)
        have hcast : (1 : ℝ) ≤ ((2 ^ (m - 1) : ℕ) : ℝ) := by exact_mod_cast this
        linarith
      have h2 : (8 : ℝ) ^ (-(1 : ℝ)) = 1 / 8 := by norm_num
      calc ω ≤ (8 : ℝ) ^ (-((2 ^ (m - 1) : ℕ) : ℝ)) := hω_small.le
        _ ≤ (8 : ℝ) ^ (-(1 : ℝ)) := h1
        _ = 1 / 8 := h2
        _ ≤ 1 / 2 := by norm_num
    rw [← hd0_eq]
    exact sum_deg_le_two_mul_first hm_pos d fun j h =>
      (hgap j h).trans (mul_le_mul_of_nonneg_right hω_half (Nat.cast_nonneg _))
  -- Step 1: Auxiliary polynomial via Siegel's Lemma
  obtain ⟨P, hP_ne, hP_deg, hP_L1, hP_ind_α⟩ :=
    exists_auxiliary_poly hmonic hF0 hr hm_pos hδ_pos hδ_half hm_big d hd_pos
  -- Step 2: Roth's Lemma upper bound on index at ξ = p / q
  have hP_big : ∀ j : Fin m,
      (16 : ℝ) ^ (m * d ⟨0, hm_pos⟩) * (polyL1 P : ℝ) < (q j : ℝ) ^ (ω * (d j : ℝ)) := by
    intro j
    have hq0_gt_Q1 : ((16 : ℝ) ^ m * (C₀ : ℝ) ^ 2) < (q₀ : ℝ) ^ ω := by
      have h1 : (((16 : ℝ) ^ m * (C₀ : ℝ) ^ 2) ^ (1 / ω)) < (q₀ : ℝ) := by
        have hceil : (((16 : ℝ) ^ m * (C₀ : ℝ) ^ 2) ^ (1 / ω)) ≤ (Nat.ceil (((16 : ℝ) ^ m * (C₀ : ℝ) ^ 2) ^ (1 / ω)) : ℝ) :=
          Nat.le_ceil _
        have hQ1_le : (Q1 : ℝ) ≤ (q₀ : ℝ) := by
          exact_mod_cast ((le_max_left Q1 Q2).trans (le_max_right 2 _)).trans hq0_ge
        dsimp only [Q1] at hQ1_le
        push_cast at hQ1_le
        linarith
      have h2 := Real.rpow_lt_rpow (by positivity) h1 hω_pos
      rwa [← Real.rpow_mul (by positivity), one_div_mul_cancel hω_pos.ne', Real.rpow_one] at h2
    have hL1_le : (polyL1 P : ℝ) ≤ ((C₀ : ℝ) ^ 2) ^ d₁ := by
      calc (polyL1 P : ℝ) ≤ ((C₀ : ℝ)) ^ (∑ j : Fin m, d j) := by exact_mod_cast hP_L1
        _ ≤ ((C₀ : ℝ)) ^ (2 * d₁) := pow_le_pow_right₀ (by exact_mod_cast (show 1 ≤ C₀ by omega)) hsum_d
        _ = ((C₀ : ℝ) ^ 2) ^ d₁ := by rw [pow_mul]
    have hbase_lt : ((16 : ℝ) ^ m * (C₀ : ℝ) ^ 2) ^ d₁ < ((q₀ : ℝ) ^ ω) ^ d₁ :=
      pow_lt_pow_left₀ hq0_gt_Q1 (by positivity) (Nat.ne_of_gt hd₁_pos)
    have hq0_to_qj : ((q₀ : ℝ) ^ ω) ^ d₁ ≤ (q j : ℝ) ^ (ω * (d j : ℝ)) := by
      rw [← Real.rpow_natCast ((q₀ : ℝ) ^ ω), ← Real.rpow_mul (Nat.cast_nonneg _), mul_comm ω,
        Real.rpow_mul (Nat.cast_nonneg _), mul_comm ω, Real.rpow_mul (Nat.cast_nonneg _)]
      exact Real.rpow_le_rpow (by positivity) (hqd_bounds j).1 hω_pos.le
    calc (16 : ℝ) ^ (m * d ⟨0, hm_pos⟩) * (polyL1 P : ℝ)
        ≤ (16 : ℝ) ^ (m * d₁) * ((C₀ : ℝ) ^ 2) ^ d₁ := by
          rw [hd0_eq]
          exact mul_le_mul_of_nonneg_left hL1_le (by positivity)
      _ = ((16 : ℝ) ^ m * (C₀ : ℝ) ^ 2) ^ d₁ := by rw [pow_mul, ← mul_pow]
      _ < ((q₀ : ℝ) ^ ω) ^ d₁ := hbase_lt
      _ ≤ (q j : ℝ) ^ (ω * (d j : ℝ)) := hq0_to_qj
  let ξ : Fin m → ℝ := fun j => (p j : ℝ) / (q j : ℝ)
  let PR : MvPolynomial (Fin m) ℝ := MvPolynomial.map (Int.castRingHom ℝ) P
  have hP_ind_ξ : polyIndex PR ξ d < δ := by
    have h := roth_lemma m hm_pos P hP_ne d hd_pos hP_deg p q hq_pos
      (fun j => (hq_spec j.val).2.1) ω hω_pos hω_small hgap hP_big
    rw [hω_root] at h
    linarith
  -- Step 3: Pick derivative Q = ∂^{i₀} P nonvanishing at ξ
  have hPR_ne : PR ≠ 0 := fun h0 =>
    hP_ne (MvPolynomial.map_injective (Int.castRingHom ℝ) Int.cast_injective (by rwa [map_zero]))
  obtain ⟨i₀, _, hi₀_ne, hi₀_wt⟩ := exists_hasseDeriv_ne_zero_of_polyIndex hPR_ne ξ d
  let Q : MvPolynomial (Fin m) ℤ := hasseDeriv i₀ P
  let QR : MvPolynomial (Fin m) ℝ := MvPolynomial.map (Int.castRingHom ℝ) Q
  have hQR_eq : QR = hasseDeriv i₀ PR := by simp only [QR, Q, PR, hasseDeriv_map]
  have hQR_eval_ne : MvPolynomial.eval ξ QR ≠ 0 := hQR_eq ▸ hi₀_ne
  have hQR_ne : QR ≠ 0 := fun h0 => hQR_eval_ne (by rw [h0, map_zero])
  have hQ_deg : ∀ j : Fin m, Q.degreeOf j ≤ d j := fun j =>
    (degreeOf_hasseDeriv_le i₀ P j).trans ((Nat.sub_le _ _).trans (hP_deg j))
  have hQ_L1 : polyL1 Q ≤ (2 * C₀) ^ (∑ j : Fin m, d j) := by
    calc polyL1 Q ≤ 2 ^ (∑ j : Fin m, d j) * polyL1 P := polyL1_hasseDeriv_le i₀ P d hP_deg
      _ ≤ 2 ^ (∑ j : Fin m, d j) * C₀ ^ (∑ j : Fin m, d j) := Nat.mul_le_mul_left _ hP_L1
      _ = (2 * C₀) ^ (∑ j : Fin m, d j) := (mul_pow 2 C₀ _).symm
  have hQ_ind_α : (1 / 2 - 2 * δ) * (m : ℝ) ≤ polyIndex QR (fun _ => α) d := by
    have h1 := polyIndex_hasseDeriv_ge (hQR_eq ▸ hQR_ne) (fun _ => α) d
    rw [← hQR_eq] at h1
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_pos
    have hi₀_lt : indexWeight d i₀ < δ := by linarith
    nlinarith only [h1, hP_ind_α, hi₀_lt, hm1, hδ_pos]
  -- Step 4: Lower bound on |eval ξ QR|
  have hlow_Q : (q₀ : ℝ) ^ (-((1 + δ) * (m : ℝ) * (d₁ : ℝ))) ≤ |MvPolynomial.eval ξ QR| :=
    roth_eval_lower_bound hQ_deg hq_pos (hq_pos ⟨0, hm_pos⟩)
      (fun j => (hqd_bounds j).2) hQR_eval_ne
  -- Step 5: Upper bound on |eval ξ QR| via Taylor expansion around (α, ..., α)
  have hhigh_Q : |MvPolynomial.eval ξ QR| ≤
      (8 * Bα * (C₀ : ℝ)) ^ (2 * d₁) *
        (q₀ : ℝ) ^ (-((2 + ε) * (1 / 2 - 2 * δ) * (m : ℝ) * (d₁ : ℝ))) :=
    roth_eval_upper_bound hBα_ge1 hα_le_Bα hε_pos (by omega) hd_pos hQ_deg hQ_L1 hQ_ind_α
      (fun j => (hq_spec j.val).2.2) (hq_pos ⟨0, hm_pos⟩) hsum_d (fun j => (hqd_bounds j).1)
  -- Step 6: Contradiction between hlow_Q, hhigh_Q, and Q2 <= q₀
  have hq0_pos : (0 : ℝ) < (q₀ : ℝ) := by exact_mod_cast hq_pos ⟨0, hm_pos⟩
  have hq0_ge1 : (1 : ℝ) ≤ (q₀ : ℝ) := by exact_mod_cast hq_pos ⟨0, hm_pos⟩
  have hexp_gap : 3 * δ ≤ (2 + ε) * (1 / 2 - 2 * δ) - (1 + δ) := by
    dsimp only [δ]
    nlinarith only [hε_pos, hε_le]
  have hcomb : (q₀ : ℝ) ^ (-((1 + δ) * (m : ℝ) * (d₁ : ℝ))) ≤
      (8 * Bα * (C₀ : ℝ)) ^ (2 * d₁) *
        (q₀ : ℝ) ^ (-((2 + ε) * (1 / 2 - 2 * δ) * (m : ℝ) * (d₁ : ℝ))) :=
    hlow_Q.trans hhigh_Q
  have hmul_pos : 0 < (q₀ : ℝ) ^ ((2 + ε) * (1 / 2 - 2 * δ) * (m : ℝ) * (d₁ : ℝ)) :=
    Real.rpow_pos_of_pos hq0_pos _
  have hle_pow : (q₀ : ℝ) ^ (3 * δ * (m : ℝ) * (d₁ : ℝ)) ≤ (8 * Bα * (C₀ : ℝ)) ^ (2 * d₁) := by
    have h1 := mul_le_mul_of_nonneg_right hcomb hmul_pos.le
    rw [← Real.rpow_add hq0_pos] at h1
    rw [mul_assoc ((8 * Bα * (C₀ : ℝ)) ^ (2 * d₁)), ← Real.rpow_add hq0_pos, neg_add_cancel,
      Real.rpow_zero, mul_one] at h1
    have h2 : (q₀ : ℝ) ^ (3 * δ * (m : ℝ) * (d₁ : ℝ)) ≤
        (q₀ : ℝ) ^ (-((1 + δ) * (m : ℝ) * (d₁ : ℝ)) + (2 + ε) * (1 / 2 - 2 * δ) * (m : ℝ) * (d₁ : ℝ)) := by
      refine Real.rpow_le_rpow_of_exponent_le hq0_ge1 ?_
      have hmd : (0 : ℝ) ≤ (m : ℝ) * (d₁ : ℝ) := by positivity
      nlinarith only [hexp_gap, hmd]
    exact h2.trans h1
  have hq0_gt_Q2 : (8 * Bα * (C₀ : ℝ)) ^ 2 < (q₀ : ℝ) ^ (3 * δ * (m : ℝ)) := by
    have h1 : (((8 * Bα * (C₀ : ℝ)) ^ 2) ^ (1 / (3 * δ * (m : ℝ)))) < (q₀ : ℝ) := by
      have hceil := Nat.le_ceil (((8 * Bα * (C₀ : ℝ)) ^ 2) ^ (1 / (3 * δ * (m : ℝ))))
      have hQ2_le : (Q2 : ℝ) ≤ (q₀ : ℝ) := by
        exact_mod_cast ((le_max_right Q1 Q2).trans (le_max_right 2 _)).trans hq0_ge
      dsimp only [Q2] at hQ2_le
      push_cast at hQ2_le
      linarith
    have hexp_pos : 0 < 3 * δ * (m : ℝ) := by positivity
    have h2 := Real.rpow_lt_rpow (by positivity) h1 hexp_pos
    rwa [← Real.rpow_mul (by positivity), one_div_mul_cancel hexp_pos.ne', Real.rpow_one] at h2
  have hlt_pow : (8 * Bα * (C₀ : ℝ)) ^ (2 * d₁) < (q₀ : ℝ) ^ (3 * δ * (m : ℝ) * (d₁ : ℝ)) := by
    have h1 : ((8 * Bα * (C₀ : ℝ)) ^ 2) ^ d₁ < ((q₀ : ℝ) ^ (3 * δ * (m : ℝ))) ^ d₁ :=
      pow_lt_pow_left₀ hq0_gt_Q2 (by positivity) (Nat.ne_of_gt hd₁_pos)
    rw [← pow_mul] at h1
    rw [← Real.rpow_natCast ((q₀ : ℝ) ^ _), ← Real.rpow_mul hq0_pos.le] at h1
    exact h1
  exact not_lt_of_ge hle_pow hlt_pow

/-! ### Reduction from general algebraic irrational to algebraic integer -/

lemma exists_monic_int_poly_of_algebraic {α : ℝ} (halg : IsAlgebraic ℚ α) :
    ∃ (a : ℕ) (F : Polynomial ℤ), 0 < a ∧ F.Monic ∧ Polynomial.aeval ((a : ℝ) * α) F = 0 := by
  obtain ⟨g, hg_ne, hg0⟩ := halg
  let D : ℕ := ∏ k ∈ g.support, (g.coeff k).den
  have hD_pos : 0 < D := Finset.prod_pos fun k _ => (g.coeff k).pos
  have hclear : ∀ k : ℕ, ∃ z : ℤ, (D : ℚ) * g.coeff k = (z : ℚ) := by
    intro k
    by_cases hk : k ∈ g.support
    · obtain ⟨t, ht⟩ := Finset.dvd_prod_of_mem (fun j => (g.coeff j).den) hk
      refine ⟨(t : ℤ) * (g.coeff k).num, ?_⟩
      dsimp only [D]
      rw [ht, Nat.cast_mul, mul_comm ((g.coeff k).den : ℚ), mul_assoc,
        mul_comm ((g.coeff k).den : ℚ) (g.coeff k), Rat.mul_den_eq_num]
      push_cast; rfl
    · refine ⟨0, ?_⟩
      rw [Polynomial.notMem_support_iff.mp hk, mul_zero, Int.cast_zero]
  choose z hz using hclear
  let h0 : Polynomial ℤ := ∑ k ∈ g.support, Polynomial.monomial k (z k)
  have hh0_map : h0.map (Int.castRingHom ℚ) = Polynomial.C (D : ℚ) * g := by
    ext k
    rw [Polynomial.coeff_map, Polynomial.coeff_C_mul]
    have hsum_c : h0.coeff k = ∑ b ∈ g.support, (Polynomial.monomial b (z b)).coeff k :=
      map_sum (Polynomial.lcoeff ℤ k) (fun b => Polynomial.monomial b (z b)) g.support
    rw [hsum_c]
    simp only [Polynomial.coeff_monomial]
    by_cases hk : k ∈ g.support
    · rw [Finset.sum_eq_single k]
      · simp only [Finsupp.single_eq_same, Int.coe_castRingHom]; exact (hz k).symm
      · intro b _ hb; simp [hb]
      · intro h; exact absurd hk h
    · rw [Finset.sum_eq_zero (fun b hb => by simp [show b ≠ k from fun h => hk (h ▸ hb)])]
      rw [Polynomial.notMem_support_iff.mp hk, mul_zero]
      simp
  have hh0_ne : h0 ≠ 0 := by
    intro hzero
    rw [hzero, Polynomial.map_zero] at hh0_map
    have hC_ne : Polynomial.C (D : ℚ) ≠ 0 :=
      Polynomial.C_ne_zero.mpr (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hD_pos))
    exact hg_ne ((mul_eq_zero.mp hh0_map.symm).resolve_left hC_ne)
  let h : Polynomial ℤ := if 0 < h0.leadingCoeff then h0 else -h0
  have hh_ne : h ≠ 0 := by
    dsimp only [h]
    split_ifs
    · exact hh0_ne
    · exact neg_ne_zero.mpr hh0_ne
  have hh_lc_pos : 0 < h.leadingCoeff := by
    dsimp only [h]
    have hne := Polynomial.leadingCoeff_ne_zero.mpr hh0_ne
    split_ifs with hp
    · exact hp
    · rw [Polynomial.leadingCoeff_neg]; omega
  have hh_eval : Polynomial.aeval α h = 0 := by
    have hh0_eval : Polynomial.aeval α h0 = 0 := by
      have h1 : Polynomial.aeval α (h0.map (Int.castRingHom ℚ)) = Polynomial.aeval α h0 := by
        show Polynomial.aeval α (h0.map (algebraMap ℤ ℚ)) = Polynomial.aeval α h0
        rw [Polynomial.aeval_map_algebraMap]
      rw [← h1, hh0_map, map_mul, hg0, mul_zero]
    dsimp only [h]
    split_ifs
    · exact hh0_eval
    · rw [map_neg, hh0_eval, neg_zero]
  let a : ℕ := h.leadingCoeff.toNat
  have ha_pos : 0 < a := by omega
  have ha_cast : (a : ℤ) = h.leadingCoeff := Int.toNat_of_nonneg hh_lc_pos.le
  let n : ℕ := h.natDegree
  by_cases hn0 : n = 0
  · exfalso
    have hconst : h = Polynomial.C (h.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hn0
    have hlc_eq : h.coeff 0 = h.leadingCoeff := by
      rw [Polynomial.leadingCoeff]
      exact congrArg h.coeff hn0.symm
    rw [hconst, hlc_eq, Polynomial.aeval_C] at hh_eval
    have hlc_ne : (h.leadingCoeff : ℝ) ≠ 0 := Int.cast_ne_zero.mpr (ne_of_gt hh_lc_pos)
    exact hlc_ne hh_eval
  · let F : Polynomial ℤ :=
      Polynomial.X ^ n + ∑ k ∈ Finset.range n, Polynomial.monomial k (h.coeff k * (a : ℤ) ^ (n - 1 - k))
    have hF_monic : F.Monic := by
      rw [Polynomial.Monic, Polynomial.leadingCoeff]
      have hdeg_sum : (∑ k ∈ Finset.range n, Polynomial.monomial k (h.coeff k * (a : ℤ) ^ (n - 1 - k))).natDegree < n := by
        have hle : ∀ s : Finset ℕ, (∀ k ∈ s, k < n) →
            (∑ k ∈ s, Polynomial.monomial k (h.coeff k * (a : ℤ) ^ (n - 1 - k))).natDegree ≤ n - 1 := by
          intro s
          induction s using Finset.induction_on with
          | empty => intro _; simp
          | @insert k s hk ih =>
            intro hmem
            rw [Finset.sum_insert hk]
            refine (Polynomial.natDegree_add_le _ _).trans
              (max_le ?_ (ih fun j hj => hmem j (Finset.mem_insert_of_mem hj)))
            have hklt := hmem k (Finset.mem_insert_self k s)
            exact (Polynomial.natDegree_monomial_le _).trans (by omega)
        have := hle (Finset.range n) fun k hk => Finset.mem_range.mp hk
        omega
      have hdeg_F : F.natDegree = n := by
        dsimp only [F]
        rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt]
        · exact Polynomial.natDegree_X_pow n
        · rwa [Polynomial.natDegree_X_pow]
      rw [hdeg_F]
      dsimp only [F]
      rw [Polynomial.coeff_add, Polynomial.coeff_X_pow_self]
      have hsum_c : (∑ k ∈ Finset.range n, Polynomial.monomial k (h.coeff k * (a : ℤ) ^ (n - 1 - k))).coeff n =
          ∑ k ∈ Finset.range n, (Polynomial.monomial k (h.coeff k * (a : ℤ) ^ (n - 1 - k))).coeff n :=
        map_sum (Polynomial.lcoeff ℤ n) _ (Finset.range n)
      rw [hsum_c]
      have hsum0 : ∑ k ∈ Finset.range n, (Polynomial.monomial k (h.coeff k * (a : ℤ) ^ (n - 1 - k))).coeff n = 0 := by
        refine Finset.sum_eq_zero fun k hk => ?_
        simp [Polynomial.coeff_monomial, Nat.ne_of_lt (Finset.mem_range.mp hk)]
      rw [hsum0, add_zero]
    have hF_eval : Polynomial.aeval ((a : ℝ) * α) F = 0 := by
      have hev := Polynomial.aeval_eq_sum_range (x := α) (p := h)
      rw [hh_eval, Finset.sum_range_succ, Polynomial.coeff_natDegree, ← ha_cast] at hev
      have hmul := congrArg (fun x : ℝ => (a : ℝ) ^ (n - 1) * x) hev
      simp only [mul_zero, mul_add, Finset.mul_sum] at hmul
      dsimp only [F]
      rw [map_add, map_pow, Polynomial.aeval_X, map_sum]
      have hlead : ((a : ℝ) * α) ^ n = (a : ℝ) ^ (n - 1) * ((a : ℝ) * α ^ n) := by
        rw [mul_pow, ← mul_assoc, ← pow_succ, Nat.sub_add_cancel (by omega)]
      have htail : ∑ k ∈ Finset.range n, Polynomial.aeval ((a : ℝ) * α)
            (Polynomial.monomial k (h.coeff k * (a : ℤ) ^ (n - 1 - k))) =
          ∑ k ∈ Finset.range n, (a : ℝ) ^ (n - 1) * ((h.coeff k : ℝ) * α ^ k) := by
        refine Finset.sum_congr rfl fun k hk => ?_
        have hklt := Finset.mem_range.mp hk
        rw [Polynomial.aeval_monomial]
        simp only [eq_intCast, Int.cast_mul, Int.cast_pow, Int.cast_natCast, mul_pow]
        have hexp : (a : ℝ) ^ (n - 1 - k) * (a : ℝ) ^ k = (a : ℝ) ^ (n - 1) := by
          rw [← pow_add, Nat.sub_add_cancel (by omega)]
        calc (h.coeff k : ℝ) * (a : ℝ) ^ (n - 1 - k) * ((a : ℝ) ^ k * α ^ k)
            = (h.coeff k : ℝ) * ((a : ℝ) ^ (n - 1 - k) * (a : ℝ) ^ k) * α ^ k := by ring
          _ = (h.coeff k : ℝ) * (a : ℝ) ^ (n - 1) * α ^ k := by rw [hexp]
          _ = (a : ℝ) ^ (n - 1) * ((h.coeff k : ℝ) * α ^ k) := by ring
      rw [hlead, htail, add_comm]
      simpa using hmul.symm
    exact ⟨a, F, ha_pos, hF_monic, hF_eval⟩

end Conjectures.Goldbach.Siegel1929MordellEquationFinitelyManySolutions.Roth1955

theorem Conjectures.Goldbach.Siegel1929MordellEquationFinitelyManySolutions.RothSource : (letI := Classical.propDecidable;
∀ α : ℝ, Irrational α → IsAlgebraic ℚ α →
  ∀ ε : ℝ, 0 < ε →
    ∃ C : ℝ, 0 < C ∧
      ∀ p : ℤ, ∀ q : ℕ, 1 ≤ q →
        C / ((q : ℝ) ^ (2 + ε)) ≤ |α - (p : ℝ) / (q : ℝ)|) := by
  classical
  intro α hirr halg ε hε
  let ε' : ℝ := min ε 1
  have hε'_pos : 0 < ε' := lt_min hε zero_lt_one
  have hε'_le1 : ε' ≤ 1 := min_le_right ε 1
  have hε'_le : ε' ≤ ε := min_le_left ε 1
  obtain ⟨a, F, ha_pos, hmonic, hF0⟩ :=
    Conjectures.Goldbach.Siegel1929MordellEquationFinitelyManySolutions.Roth1955.exists_monic_int_poly_of_algebraic halg
  have hβ_irr : Irrational ((a : ℝ) * α) := by
    intro ⟨r, hr⟩
    apply hirr
    refine ⟨r / (a : ℚ), ?_⟩
    have ha_ne : (a : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt ha_pos)
    push_cast
    rw [div_eq_iff ha_ne, mul_comm, hr]
  obtain ⟨Cβ, hCβ_pos, hCβ⟩ :=
    Conjectures.Goldbach.Siegel1929MordellEquationFinitelyManySolutions.Roth1955.roth_algebraic_integer hβ_irr hmonic hF0 hε'_pos hε'_le1
  have ha_r_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha_pos
  refine ⟨Cβ / (a : ℝ), div_pos hCβ_pos ha_r_pos, fun p q hq => ?_⟩
  have hbd := hCβ ((a : ℤ) * p) q hq
  have hpow_le : (q : ℝ) ^ (2 + ε') ≤ (q : ℝ) ^ (2 + ε) :=
    Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hq) (by linarith)
  have hpow_pos : (0 : ℝ) < (q : ℝ) ^ (2 + ε') :=
    Real.rpow_pos_of_pos (by exact_mod_cast hq) _
  have hscale : |(a : ℝ) * α - (((a : ℤ) * p : ℤ) : ℝ) / (q : ℝ)| = (a : ℝ) * |α - (p : ℝ) / (q : ℝ)| := by
    have heq : (a : ℝ) * α - (((a : ℤ) * p : ℤ) : ℝ) / (q : ℝ) = (a : ℝ) * (α - (p : ℝ) / (q : ℝ)) := by
      push_cast; ring
    rw [heq, abs_mul, abs_of_pos ha_r_pos]
  rw [hscale] at hbd
  calc Cβ / (a : ℝ) / (q : ℝ) ^ (2 + ε)
      ≤ Cβ / (a : ℝ) / (q : ℝ) ^ (2 + ε') :=
        div_le_div_of_nonneg_left (div_pos hCβ_pos ha_r_pos).le hpow_pos hpow_le
    _ = (Cβ / (q : ℝ) ^ (2 + ε')) / (a : ℝ) := by rw [div_right_comm]
    _ ≤ ((a : ℝ) * |α - (p : ℝ) / (q : ℝ)|) / (a : ℝ) := div_le_div_of_nonneg_right hbd ha_r_pos.le
    _ = |α - (p : ℝ) / (q : ℝ)| := mul_div_cancel_left₀ _ ha_r_pos.ne'
