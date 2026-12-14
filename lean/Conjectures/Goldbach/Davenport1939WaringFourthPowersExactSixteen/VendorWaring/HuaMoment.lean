import Conjectures.Goldbach.Davenport1939WaringFourthPowersExactSixteen.VendorWaring.MeanValueBase


/- SPDX-License-Identifier: Apache-2.0
Original source: https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/8639aa2a71f44296f6514b2fbaf3464ba565a987/lean/Conjectures/Goldbach/HardyLittlewood1922WaringAsymptoticMajorMinor/HuaMoment.lean
Relocated as a private standalone proof dependency; original source credit retained.
License terms: https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/8639aa2a71f44296f6514b2fbaf3464ba565a987/LICENSE
-/
/- Adapted from the analytic number theory library by lixiang90 (Apache-2.0), as vendored in goldbach-proofs. -/
noncomputable section
open Complex Finset
open scoped BigOperators
namespace AnalyticNumberTheory.ExponentialSums
private def vmvPolyStep (P : Polynomial ℤ) (h : ℤ) : Polynomial ℤ :=
  P.comp (Polynomial.X + Polynomial.C h) - P

private def vmvPolyIter : ∀ j : ℕ, (Fin j → ℤ) → Polynomial ℤ → Polynomial ℤ
  | 0, _, P => P
  | j + 1, h, P => vmvPolyStep (vmvPolyIter j (Fin.init h) P) (h (Fin.last j))

private def vmvWeylDom : ∀ j : ℕ, (Fin j → ℤ) → ℕ → Finset ℤ
  | 0, _, N => Finset.Icc (1 : ℤ) N
  | j + 1, h, N =>
      let D := vmvWeylDom j (Fin.init h) N
      D.filter (fun n => n + h (Fin.last j) ∈ D)

private lemma vmvWeylDom_subset_Icc :
    ∀ (j : ℕ) (h : Fin j → ℤ) (N : ℕ), vmvWeylDom j h N ⊆ Finset.Icc (1 : ℤ) N
  | 0, _, _ => le_rfl
  | j + 1, h, N => (Finset.filter_subset _ _).trans (vmvWeylDom_subset_Icc j (Fin.init h) N)

private lemma C_dvd_vmvPolyStep (P : Polynomial ℤ) (h : ℤ) :
    Polynomial.C h ∣ vmvPolyStep P h := by
  dsimp only [vmvPolyStep]
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
      rw [Polynomial.add_comp, add_sub_add_comm]
      exact dvd_add hp hq
  | monomial n a =>
      have hcomp : (Polynomial.monomial n a).comp (Polynomial.X + Polynomial.C h) -
          Polynomial.monomial n a =
            Polynomial.C a * ((Polynomial.X + Polynomial.C h) ^ n - Polynomial.X ^ n) := by
        rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.mul_comp, Polynomial.C_comp,
          Polynomial.X_pow_comp]
        ring
      rw [hcomp]
      refine dvd_mul_of_dvd_right ?_ _
      have hdvd := sub_dvd_pow_sub_pow (Polynomial.X + Polynomial.C h) Polynomial.X n
      simpa only [add_sub_cancel_left] using hdvd

private lemma C_dvd_vmvPolyStep_mul (P : Polynomial ℤ) {d h : ℤ} (hd : Polynomial.C d ∣ P) :
    Polynomial.C (d * h) ∣ vmvPolyStep P h := by
  rcases hd with ⟨Q, rfl⟩
  have hrew : vmvPolyStep (Polynomial.C d * Q) h = Polynomial.C d * vmvPolyStep Q h := by
    simp only [vmvPolyStep, Polynomial.mul_comp, Polynomial.C_comp]
    ring
  rw [hrew, map_mul]
  exact mul_dvd_mul_left _ (C_dvd_vmvPolyStep Q h)

private lemma prod_dvd_vmvPolyIter :
    ∀ (j : ℕ) (h : Fin j → ℤ) (P : Polynomial ℤ),
      Polynomial.C (∏ i : Fin j, h i) ∣ vmvPolyIter j h P
  | 0, _, P => by simp [vmvPolyIter]
  | j + 1, h, P => by
      rw [vmvPolyIter, Fin.prod_univ_castSucc]
      exact C_dvd_vmvPolyStep_mul _ (prod_dvd_vmvPolyIter j (Fin.init h) P)

private lemma eval_prod_dvd_vmvPolyIter (j : ℕ) (h : Fin j → ℤ) (P : Polynomial ℤ) (n : ℤ) :
    (∏ i : Fin j, h i) ∣ (vmvPolyIter j h P).eval n := by
  rcases prod_dvd_vmvPolyIter j h P with ⟨Q, hQ⟩
  refine ⟨Q.eval n, ?_⟩
  have hev := congrArg (Polynomial.eval n) hQ
  rw [Polynomial.eval_mul, Polynomial.eval_C] at hev
  exact hev

private lemma vmvPolyStep_C_mul_X_pow_coeff (a : ℤ) (r : ℕ) (h : ℤ) (i : ℕ) :
    (vmvPolyStep (Polynomial.C a * Polynomial.X ^ r) h).coeff i =
      a * ((if i ≤ r then (r.choose i : ℤ) * h ^ (r - i) else 0) - if i = r then 1 else 0) := by
  have hcomp : vmvPolyStep (Polynomial.C a * Polynomial.X ^ r) h =
      Polynomial.C a * ((Polynomial.X + Polynomial.C h) ^ r - Polynomial.X ^ r) := by
    simp only [vmvPolyStep, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.X_pow_comp]
    ring
  rw [hcomp, Polynomial.coeff_C_mul, Polynomial.coeff_sub, Polynomial.coeff_X_pow]
  congr 1
  congr 1
  by_cases hi : i ≤ r
  · simp only [hi, ↓reduceIte, Polynomial.coeff_X_add_C_pow, mul_comm]
  · simp only [hi, ↓reduceIte]
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt]
    have hdeg : ((Polynomial.X + Polynomial.C h : Polynomial ℤ) ^ r).natDegree ≤ r :=
      (Polynomial.natDegree_pow_le).trans (by
        rw [Polynomial.natDegree_X_add_C, mul_one])
    exact lt_of_le_of_lt hdeg (not_le.mp hi)

private lemma vmvPolyStep_coeff_eq_zero_of_le {P : Polynomial ℤ} (h : ℤ) {i : ℕ}
    (hi : P.natDegree ≤ i) :
    (vmvPolyStep P h).coeff i = 0 := by
  have hsum : P = ∑ r ∈ Finset.range (P.natDegree + 1),
      Polynomial.C (P.coeff r) * Polynomial.X ^ r :=
    Polynomial.as_sum_range_C_mul_X_pow P
  have hstep : vmvPolyStep P h = ∑ r ∈ Finset.range (P.natDegree + 1),
      vmvPolyStep (Polynomial.C (P.coeff r) * Polynomial.X ^ r) h := by
    conv_lhs => rw [hsum]
    simp only [vmvPolyStep, Polynomial.sum_comp]
    rw [Finset.sum_sub_distrib]
  rw [hstep, Polynomial.finsetSum_coeff]
  refine Finset.sum_eq_zero fun r hr => ?_
  have hr_le : r ≤ P.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
  rw [vmvPolyStep_C_mul_X_pow_coeff]
  by_cases hir : i = r
  · subst hir
    simp
  · by_cases hle : i ≤ r
    · exact False.elim (hir (le_antisymm hle (hr_le.trans hi)))
    · simp [hle, hir]

private lemma vmvPolyStep_coeff_pred {P : Polynomial ℤ} (hdeg : 1 ≤ P.natDegree) (h : ℤ) :
    (vmvPolyStep P h).coeff (P.natDegree - 1) =
      (P.natDegree : ℤ) * h * P.leadingCoeff := by
  let d := P.natDegree
  have hsum : P = ∑ r ∈ Finset.range (d + 1), Polynomial.C (P.coeff r) * Polynomial.X ^ r :=
    Polynomial.as_sum_range_C_mul_X_pow P
  have hstep : vmvPolyStep P h = ∑ r ∈ Finset.range (d + 1),
      vmvPolyStep (Polynomial.C (P.coeff r) * Polynomial.X ^ r) h := by
    conv_lhs => rw [hsum]
    simp only [vmvPolyStep, Polynomial.sum_comp]
    rw [Finset.sum_sub_distrib]
  rw [hstep, Polynomial.finsetSum_coeff, Finset.sum_range_succ]
  have hlow : ∑ r ∈ Finset.range d,
      (vmvPolyStep (Polynomial.C (P.coeff r) * Polynomial.X ^ r) h).coeff (d - 1) = 0 := by
    refine Finset.sum_eq_zero fun r hr => ?_
    have hr_lt : r < d := Finset.mem_range.mp hr
    rw [vmvPolyStep_C_mul_X_pow_coeff]
    by_cases hdr : d - 1 = r
    · subst hdr
      simp
    · have hle : ¬ d - 1 ≤ r := by omega
      simp [hle, hdr]
  rw [hlow, zero_add, vmvPolyStep_C_mul_X_pow_coeff]
  have hd1 : d - 1 ≤ d := Nat.sub_le d 1
  have hd_ne : d - 1 ≠ d := by omega
  have hchoose : d.choose (d - 1) = d :=
    (Nat.choose_symm (by omega : 1 ≤ d)).trans (Nat.choose_one_right d)
  have hexp : d - (d - 1) = 1 := by omega
  dsimp only [d] at hd1 hd_ne hchoose hexp ⊢
  simp only [hd1, ↓reduceIte, hd_ne, hchoose, hexp, pow_one, sub_zero]
  rw [Polynomial.leadingCoeff, mul_comm]

private lemma vmvPolyStep_natDegree_and_leadingCoeff {P : Polynomial ℤ}
    (hdeg : 1 ≤ P.natDegree) {h : ℤ} (hh : h ≠ 0) :
    (vmvPolyStep P h).natDegree = P.natDegree - 1 ∧
      (vmvPolyStep P h).leadingCoeff = (P.natDegree : ℤ) * h * P.leadingCoeff := by
  have hP0 : P ≠ 0 := by
    intro h0
    subst h0
    simp at hdeg
  have hlc0 : P.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP0
  have hcoeff0 : (vmvPolyStep P h).coeff (P.natDegree - 1) ≠ 0 := by
    rw [vmvPolyStep_coeff_pred hdeg h]
    exact mul_ne_zero (mul_ne_zero (by exact_mod_cast (by omega : P.natDegree ≠ 0)) hh) hlc0
  have hndeg : (vmvPolyStep P h).natDegree = P.natDegree - 1 := by
    refine le_antisymm ?_ (Polynomial.le_natDegree_of_ne_zero hcoeff0)
    refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun N hN => ?_
    exact vmvPolyStep_coeff_eq_zero_of_le h (by omega)
  refine ⟨hndeg, ?_⟩
  rw [Polynomial.leadingCoeff, hndeg, vmvPolyStep_coeff_pred hdeg h]

private lemma vmvPolyIter_X_pow_natDegree_and_leadingCoeff {k : ℕ} :
    ∀ (j : ℕ) (_hj : j ≤ k) (h : Fin j → ℤ), (∏ i : Fin j, h i) ≠ 0 →
      (vmvPolyIter j h (Polynomial.X ^ k)).natDegree = k - j ∧
        (vmvPolyIter j h (Polynomial.X ^ k)).leadingCoeff =
          (Nat.descFactorial k j : ℤ) * ∏ i : Fin j, h i
  | 0, _, _, _ => by
      simp [vmvPolyIter]
  | j + 1, hj, h, hprod => by
      rw [Fin.prod_univ_castSucc] at hprod
      have hprod_init : (∏ i : Fin j, Fin.init h i) ≠ 0 := left_ne_zero_of_mul hprod
      have hlast : h (Fin.last j) ≠ 0 := right_ne_zero_of_mul hprod
      have ih := @vmvPolyIter_X_pow_natDegree_and_leadingCoeff k j (by omega) (Fin.init h) hprod_init
      have hdeg1 : 1 ≤ (vmvPolyIter j (Fin.init h) (Polynomial.X ^ k)).natDegree := by
        rw [ih.1]; omega
      have hstep := vmvPolyStep_natDegree_and_leadingCoeff hdeg1 hlast
      rw [vmvPolyIter]
      refine ⟨?_, ?_⟩
      · rw [hstep.1, ih.1]; omega
      · rw [hstep.2, ih.1, ih.2, Nat.descFactorial_succ, Fin.prod_univ_castSucc]
        have hinit : (∏ i : Fin j, Fin.init h i) = ∏ i : Fin j, h i.castSucc := rfl
        rw [hinit]
        push_cast
        ring

private lemma vmv_card_roots_Icc_le {Q : Polynomial ℤ} (hQ : Q ≠ 0) (N : ℕ) :
    ((Finset.Icc (1 : ℤ) N).filter (fun n => Q.eval n = 0)).card ≤ Q.natDegree := by
  let S := (Finset.Icc (1 : ℤ) N).filter (fun n => Q.eval n = 0)
  have hsub : S.val ⊆ Q.roots := by
    intro n hn
    rw [Finset.mem_val, Finset.mem_filter] at hn
    exact (Polynomial.mem_roots hQ).mpr hn.2
  have hle : S.val ≤ Q.roots := (Multiset.le_iff_subset S.nodup).mpr hsub
  exact (Multiset.card_le_card hle).trans (Polynomial.card_roots' Q)

private lemma vmv_sq_finset_sum_exp (S : Finset ℤ) (f : ℤ → ℤ) (α : ℝ) :
    ‖∑ n ∈ S, hlWaring_vmvE (α * (f n : ℝ))‖ ^ 2 =
      (∑ p ∈ S ×ˢ S, hlWaring_vmvE (α * ((f p.1 - f p.2 : ℤ) : ℝ))).re := by
  have hnorm : ((‖∑ n ∈ S, hlWaring_vmvE (α * (f n : ℝ))‖ ^ 2 : ℝ) : ℂ) =
      (∑ n ∈ S, hlWaring_vmvE (α * (f n : ℝ))) * star (∑ n ∈ S, hlWaring_vmvE (α * (f n : ℝ))) :=
    hlWaring_vmv_norm_sq_eq_mul_star _
  have hmul : (∑ n ∈ S, hlWaring_vmvE (α * (f n : ℝ))) * star (∑ n ∈ S, hlWaring_vmvE (α * (f n : ℝ))) =
      ∑ p ∈ S ×ˢ S, hlWaring_vmvE (α * ((f p.1 - f p.2 : ℤ) : ℝ)) := by
    rw [star_sum, Finset.sum_mul_sum, Finset.sum_product]
    refine Finset.sum_congr rfl fun n₁ _ => Finset.sum_congr rfl fun n₂ _ => ?_
    rw [hlWaring_star_vmvE, ← hlWaring_vmvE_add]
    congr 1
    push_cast
    ring
  exact congrArg Complex.re (hnorm.trans hmul)

private lemma vmv_weyl_squaring_step (S : Finset ℤ) {N : ℕ} (hS : S ⊆ Finset.Icc (1 : ℤ) N)
    (P : Polynomial ℤ) (α : ℝ) :
    ‖∑ n ∈ S, hlWaring_vmvE (α * ((P.eval n : ℤ) : ℝ))‖ ^ 2 =
      (∑ h ∈ Finset.Ioo (-N : ℤ) N, ∑ n ∈ S.filter (fun n => n + h ∈ S),
        hlWaring_vmvE (α * (((vmvPolyStep P h).eval n : ℤ) : ℝ))).re := by
  rw [vmv_sq_finset_sum_exp S (fun n => P.eval n) α]
  congr 1
  let B := Finset.Ioo (-N : ℤ) N
  let Sigma := B.sigma (fun h => S.filter (fun n => n + h ∈ S))
  let φ : (Σ _h : ℤ, ℤ) → ℤ × ℤ := fun hn => (hn.2 + hn.1, hn.2)
  have hbij : (Sigma.image φ) = S ×ˢ S := by
    ext p
    simp only [Finset.mem_image, Finset.mem_sigma, Sigma, B, Finset.mem_Ioo,
      Finset.mem_filter, Finset.mem_product, φ]
    constructor
    · rintro ⟨⟨h, n⟩, ⟨⟨_, _⟩, hnS, hnhS⟩, hp⟩
      rw [← hp]
      exact ⟨hnhS, hnS⟩
    · rintro ⟨hp1, hp2⟩
      have hp1_mem := Finset.mem_Icc.mp (hS hp1)
      have hp2_mem := Finset.mem_Icc.mp (hS hp2)
      refine ⟨⟨p.1 - p.2, p.2⟩, ⟨⟨by dsimp only; omega, by dsimp only; omega⟩, hp2, ?_⟩, ?_⟩
      · dsimp only; rw [add_comm, sub_add_cancel]; exact hp1
      · ext <;> simp
  have hφ_inj : Set.InjOn φ (Sigma : Set _) := by
    intro a _ b _ h
    simp only [φ, Prod.mk.injEq] at h
    rcases a with ⟨h1, n1⟩
    rcases b with ⟨h2, n2⟩
    have hn : n1 = n2 := h.2
    subst hn
    have hh : h1 = h2 := by linarith [h.1]
    subst hh
    rfl
  rw [← hbij, Finset.sum_image (fun a ha b hb h => hφ_inj ha hb h), Finset.sum_sigma]
  refine Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun n _ => ?_
  simp only [φ, vmvPolyStep, Polynomial.eval_sub, Polynomial.eval_comp,
    Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]

private lemma vmvWeylDom_snoc (j : ℕ) (h : Fin j → ℤ) (h0 : ℤ) (N : ℕ) :
    vmvWeylDom (j + 1) (Fin.snoc (α := fun _ => ℤ) h h0) N =
      (vmvWeylDom j h N).filter (fun n => n + h0 ∈ vmvWeylDom j h N) := by
  change (vmvWeylDom j (Fin.init (Fin.snoc (α := fun _ => ℤ) h h0)) N).filter
      (fun n => n + (Fin.snoc (α := fun _ => ℤ) h h0) (Fin.last j) ∈
        vmvWeylDom j (Fin.init (Fin.snoc (α := fun _ => ℤ) h h0)) N) = _
  rw [Fin.init_snoc, Fin.snoc_last]

private lemma vmvPolyIter_snoc (j : ℕ) (h : Fin j → ℤ) (h0 : ℤ) (P : Polynomial ℤ) :
    vmvPolyIter (j + 1) (Fin.snoc (α := fun _ => ℤ) h h0) P =
      vmvPolyStep (vmvPolyIter j h P) h0 := by
  change vmvPolyStep (vmvPolyIter j (Fin.init (Fin.snoc (α := fun _ => ℤ) h h0)) P)
      ((Fin.snoc (α := fun _ => ℤ) h h0) (Fin.last j)) = _
  rw [Fin.init_snoc, Fin.snoc_last]

private lemma vmv_weyl_squaring_ineq (P : Polynomial ℤ) (α : ℝ) :
    ∀ (j : ℕ) (_hj : 1 ≤ j) (N : ℕ) (_hN : 1 ≤ N),
      ‖∑ n ∈ Finset.Icc (1 : ℤ) N, hlWaring_vmvE (α * ((P.eval n : ℤ) : ℝ))‖ ^ (2 ^ j) ≤
        (2 * (N : ℝ)) ^ (2 ^ j - j - 1) *
          (∑ h ∈ Fintype.piFinset (fun _ : Fin j => Finset.Ioo (-N : ℤ) N),
            ∑ n ∈ vmvWeylDom j h N, hlWaring_vmvE (α * (((vmvPolyIter j h P).eval n : ℤ) : ℝ))).re
  | 0, hj, _, _ => by omega
  | 1, _, N, _ => by
      have hexp : 2 ^ 1 - 1 - 1 = 0 := by norm_num
      rw [hexp, pow_zero, one_mul, pow_one]
      have hstep := vmv_weyl_squaring_step (Finset.Icc (1 : ℤ) N) le_rfl P α
      let I1 := Fintype.piFinset (fun _ : Fin 1 => Finset.Ioo (-N : ℤ) N)
      let φ : ℤ → Fin 1 → ℤ := fun h _ => h
      have hI1 : (Finset.Ioo (-N : ℤ) N).image φ = I1 := by
        ext f
        simp only [Finset.mem_image, I1, Fintype.mem_piFinset, Finset.mem_Ioo]
        constructor
        · rintro ⟨h, hh, rfl⟩ _
          exact hh
        · intro hf
          refine ⟨f 0, hf 0, ?_⟩
          ext i
          fin_cases i
          rfl
      have hφ_inj : Set.InjOn φ (Finset.Ioo (-N : ℤ) N : Set ℤ) := by
        intro a _ b _ h
        exact congrFun h 0
      rw [hstep]
      refine le_of_eq (congrArg Complex.re ?_)
      change _ = ∑ h ∈ I1, ∑ n ∈ vmvWeylDom 1 h N, hlWaring_vmvE (α * (((vmvPolyIter 1 h P).eval n : ℤ) : ℝ))
      rw [← hI1, Finset.sum_image (fun a ha b hb h => hφ_inj ha hb h)]
      refine Finset.sum_congr rfl fun h _ => ?_
      have hdom : vmvWeylDom 1 (φ h) N =
          (Finset.Icc (1 : ℤ) N).filter (fun n => n + h ∈ Finset.Icc (1 : ℤ) N) := rfl
      have hpoly : vmvPolyIter 1 (φ h) P = vmvPolyStep P h := rfl
      rw [hdom, hpoly]
  | j + 2, _, N, hN => by
      have ih := vmv_weyl_squaring_ineq P α (j + 1) (by omega) N hN
      have hsq :
          ‖∑ n ∈ Finset.Icc (1 : ℤ) N, hlWaring_vmvE (α * ((P.eval n : ℤ) : ℝ))‖ ^ (2 ^ (j + 2)) =
            (‖∑ n ∈ Finset.Icc (1 : ℤ) N, hlWaring_vmvE (α * ((P.eval n : ℤ) : ℝ))‖ ^ (2 ^ (j + 1))) ^ 2 := by
        rw [pow_succ, pow_mul]
      have h2N_nn : 0 ≤ (2 * (N : ℝ)) := by positivity
      let B := Finset.Ioo (-N : ℤ) N
      let Ij := Fintype.piFinset (fun _ : Fin (j + 1) => B)
      let innerSum : (Fin (j + 1) → ℤ) → ℂ := fun h =>
        ∑ n ∈ vmvWeylDom (j + 1) h N, hlWaring_vmvE (α * (((vmvPolyIter (j + 1) h P).eval n : ℤ) : ℝ))
      have hI_card : (Ij.card : ℝ) ≤ (2 * (N : ℝ)) ^ (j + 1) := by
        have hc : Ij.card = B.card ^ (j + 1) := by
          dsimp only [Ij]
          rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        have hB : B.card ≤ 2 * N := by
          dsimp only [B]
          rw [Int.card_Ioo]
          omega
        rw [hc]
        exact_mod_cast Nat.pow_le_pow_left hB (j + 1)
      have hinner_cs :
          ((∑ h ∈ Ij, innerSum h).re) ^ 2 ≤
            (Ij.card : ℝ) * ∑ h ∈ Ij, ‖innerSum h‖ ^ 2 := by
        have hre_le : |(∑ h ∈ Ij, innerSum h).re| ≤ ∑ h ∈ Ij, ‖innerSum h‖ :=
          (Complex.abs_re_le_norm _).trans (norm_sum_le _ _)
        have hsq_re : ((∑ h ∈ Ij, innerSum h).re) ^ 2 ≤ (∑ h ∈ Ij, ‖innerSum h‖) ^ 2 := by
          rw [← sq_abs ((∑ h ∈ Ij, innerSum h).re)]
          exact pow_le_pow_left₀ (abs_nonneg _) hre_le 2
        exact hsq_re.trans sq_sum_le_card_mul_sum_sq
      have hsq_step : ∀ h ∈ Ij,
          ‖innerSum h‖ ^ 2 =
            (∑ h0 ∈ B, ∑ n ∈ vmvWeylDom (j + 2) (Fin.snoc (α := fun _ => ℤ) h h0) N,
              hlWaring_vmvE (α * (((vmvPolyIter (j + 2) (Fin.snoc (α := fun _ => ℤ) h h0) P).eval n : ℤ) : ℝ))).re := by
        intro h _
        dsimp only [innerSum]
        rw [vmv_weyl_squaring_step (vmvWeylDom (j + 1) h N) (vmvWeylDom_subset_Icc (j + 1) h N)
          (vmvPolyIter (j + 1) h P) α]
        refine congrArg Complex.re (Finset.sum_congr rfl fun h0 _ => ?_)
        rw [vmvWeylDom_snoc (j + 1) h h0 N, vmvPolyIter_snoc (j + 1) h h0 P]
      let Ij1 := Fintype.piFinset (fun _ : Fin (j + 2) => B)
      let ψ : (Fin (j + 1) → ℤ) × ℤ → Fin (j + 2) → ℤ := fun p => Fin.snoc p.1 p.2
      have hψ_img : (Ij ×ˢ B).image ψ = Ij1 := by
        ext f
        simp only [Finset.mem_image, Finset.mem_product, Ij, Ij1, Fintype.mem_piFinset, ψ]
        constructor
        · rintro ⟨⟨h, h0⟩, ⟨hh, hh0⟩, rfl⟩ i
          induction i using Fin.lastCases with
          | last => simpa using hh0
          | cast i => simpa using hh i
        · intro hf
          refine ⟨⟨Fin.init f, f (Fin.last (j + 1))⟩,
            ⟨fun i => hf i.castSucc, hf (Fin.last (j + 1))⟩, Fin.snoc_init_self f⟩
      have hψ_inj : Set.InjOn ψ ↑(Ij ×ˢ B) := by
        intro p₁ _ p₂ _ h
        ext i
        · have h1 := congrArg (fun f => Fin.init f) h
          dsimp only [ψ] at h1
          rw [Fin.init_snoc, Fin.init_snoc] at h1
          exact congrFun h1 i
        · have h2 := congrArg (fun f => f (Fin.last (j + 1))) h
          dsimp only [ψ] at h2
          rw [Fin.snoc_last, Fin.snoc_last] at h2
          exact h2
      have hsum_combine :
          ∑ h ∈ Ij, ‖innerSum h‖ ^ 2 =
            (∑ h ∈ Ij1, ∑ n ∈ vmvWeylDom (j + 2) h N,
              hlWaring_vmvE (α * (((vmvPolyIter (j + 2) h P).eval n : ℤ) : ℝ))).re := by
        have hstep1 : ∑ h ∈ Ij, ‖innerSum h‖ ^ 2 =
            ∑ h ∈ Ij, (∑ h0 ∈ B, ∑ n ∈ vmvWeylDom (j + 2) (ψ (h, h0)) N,
              hlWaring_vmvE (α * (((vmvPolyIter (j + 2) (ψ (h, h0)) P).eval n : ℤ) : ℝ))).re :=
          Finset.sum_congr rfl fun h hh => hsq_step h hh
        rw [hstep1, ← Complex.re_sum]
        refine congrArg Complex.re ?_
        rw [← hψ_img, Finset.sum_image (fun p₁ hp₁ p₂ hp₂ h => hψ_inj hp₁ hp₂ h), Finset.sum_product]
      have hpow_arith : 2 * (2 ^ (j + 1) - (j + 1) - 1) + (j + 1) =
          2 ^ (j + 2) - (j + 2) - 1 := by
        have hge : j + 2 ≤ 2 ^ (j + 1) := hlWaring_vmv_succ_le_two_pow (j + 1)
        have hp1 : 2 ^ (j + 1) = 2 * 2 ^ j := by rw [pow_succ, mul_comm]
        have hp2 : 2 ^ (j + 2) = 4 * 2 ^ j := by rw [pow_succ, pow_succ]; ring
        omega
      calc ‖∑ n ∈ Finset.Icc (1 : ℤ) N, hlWaring_vmvE (α * ((P.eval n : ℤ) : ℝ))‖ ^ (2 ^ (j + 2))
          = (‖∑ n ∈ Finset.Icc (1 : ℤ) N, hlWaring_vmvE (α * ((P.eval n : ℤ) : ℝ))‖ ^ (2 ^ (j + 1))) ^ 2 := hsq
        _ ≤ ((2 * (N : ℝ)) ^ (2 ^ (j + 1) - (j + 1) - 1) * (∑ h ∈ Ij, innerSum h).re) ^ 2 :=
            pow_le_pow_left₀ (by positivity) ih 2
        _ = (2 * (N : ℝ)) ^ (2 * (2 ^ (j + 1) - (j + 1) - 1)) * ((∑ h ∈ Ij, innerSum h).re) ^ 2 := by
            rw [mul_pow, ← pow_mul, mul_comm _ 2]
        _ ≤ (2 * (N : ℝ)) ^ (2 * (2 ^ (j + 1) - (j + 1) - 1)) *
              ((Ij.card : ℝ) * ∑ h ∈ Ij, ‖innerSum h‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hinner_cs (by positivity)
        _ ≤ (2 * (N : ℝ)) ^ (2 * (2 ^ (j + 1) - (j + 1) - 1)) *
              ((2 * (N : ℝ)) ^ (j + 1) * ∑ h ∈ Ij, ‖innerSum h‖ ^ 2) := by
            have hsum_nn : 0 ≤ ∑ h ∈ Ij, ‖innerSum h‖ ^ 2 :=
              Finset.sum_nonneg fun _ _ => sq_nonneg _
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hI_card hsum_nn) (by positivity)
        _ = (2 * (N : ℝ)) ^ (2 ^ (j + 2) - (j + 2) - 1) *
              (∑ h ∈ Ij1, ∑ n ∈ vmvWeylDom (j + 2) h N,
                hlWaring_vmvE (α * (((vmvPolyIter (j + 2) h P).eval n : ℤ) : ℝ))).re := by
            rw [← mul_assoc, ← pow_add, hpow_arith, hsum_combine]

private lemma card_piFinset_int_divisors (j : ℕ) (N : ℕ) {m : ℤ} (hm : m ≠ 0) :
    ((Fintype.piFinset (fun _ : Fin j => Finset.Ioo (-N : ℤ) N)).filter
      (fun h : Fin j → ℤ => (∏ i : Fin j, h i) ∣ m)).card ≤
      (2 * m.natAbs.divisors.card) ^ j := by
  let Ij := Fintype.piFinset (fun _ : Fin j => Finset.Ioo (-N : ℤ) N)
  let D := (m.natAbs.divisors ×ˢ ({true, false} : Finset Bool))
  let F := Fintype.piFinset (fun _ : Fin j => D)
  let dec : (Fin j → ℕ × Bool) → (Fin j → ℤ) :=
    fun f i => if (f i).2 then ((f i).1 : ℤ) else -((f i).1 : ℤ)
  have hsub : Ij.filter (fun h => (∏ i : Fin j, h i) ∣ m) ⊆ F.image dec := by
    intro h hh
    simp only [Finset.mem_filter, Ij, Fintype.mem_piFinset] at hh
    rw [Finset.mem_image]
    have hdvd_i : ∀ i : Fin j, h i ∣ m := fun i =>
      dvd_trans (Finset.dvd_prod_of_mem h (Finset.mem_univ i)) hh.2
    have hne_i : ∀ i : Fin j, h i ≠ 0 := fun i hi => by
      have : (0 : ℤ) ∣ m := hi ▸ hdvd_i i
      exact hm (zero_dvd_iff.mp this)
    refine ⟨fun i => ((h i).natAbs, decide (0 ≤ h i)), ?_, ?_⟩
    · simp only [F, Fintype.mem_piFinset, D, Finset.mem_product, Nat.mem_divisors,
        Finset.mem_insert, Finset.mem_singleton]
      intro i
      exact ⟨⟨Int.natAbs_dvd_natAbs.mpr (hdvd_i i), Int.natAbs_ne_zero.mpr hm⟩, by cases h0 : decide (0 ≤ h i) <;> simp⟩
    · ext i
      dsimp only [dec]
      by_cases hnonneg : 0 ≤ h i
      · simp [hnonneg, Int.natAbs_of_nonneg hnonneg]
      · have hneg : h i < 0 := not_le.mp hnonneg
        simp [hnonneg, Int.ofNat_natAbs_of_nonpos hneg.le]
  calc (Ij.filter (fun h => (∏ i : Fin j, h i) ∣ m)).card
      ≤ (F.image dec).card := Finset.card_le_card hsub
    _ ≤ F.card := Finset.card_image_le
    _ = D.card ^ j := by
        dsimp only [F]
        rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    _ = (2 * m.natAbs.divisors.card) ^ j := by
        dsimp only [D]
        rw [Finset.card_product, show ({true, false} : Finset Bool).card = 2 by decide, mul_comm]

private lemma card_piFinset_prod_eq_zero (j : ℕ) (N : ℕ) :
    ((Fintype.piFinset (fun _ : Fin j => Finset.Ioo (-N : ℤ) N)).filter
      (fun h : Fin j → ℤ => ∏ i : Fin j, h i = 0)).card ≤
      j * (2 * N) ^ (j - 1) := by
  cases j with
  | zero => simp
  | succ j =>
      let B := Finset.Ioo (-N : ℤ) N
      let Ij1 := Fintype.piFinset (fun _ : Fin (j + 1) => B)
      have hcov : Ij1.filter (fun h => ∏ i : Fin (j + 1), h i = 0) ⊆
          Finset.univ.biUnion (fun i₀ : Fin (j + 1) => Ij1.filter (fun h => h i₀ = 0)) := by
        intro h hh
        simp only [Finset.mem_filter] at hh
        rcases Finset.prod_eq_zero_iff.mp hh.2 with ⟨i₀, _, hi₀⟩
        exact Finset.mem_biUnion.mpr ⟨i₀, Finset.mem_univ _, Finset.mem_filter.mpr ⟨hh.1, hi₀⟩⟩
      have hslice : ∀ i₀ : Fin (j + 1),
          (Ij1.filter (fun h => h i₀ = 0)).card ≤ (2 * N) ^ j := by
        intro i₀
        let rest := Fintype.piFinset (fun _ : Fin j => B)
        let ins : (Fin j → ℤ) → (Fin (j + 1) → ℤ) := fun g => Fin.insertNth i₀ 0 g
        have hsub : Ij1.filter (fun h => h i₀ = 0) ⊆ rest.image ins := by
          intro h hh
          simp only [Finset.mem_filter, Ij1, Fintype.mem_piFinset] at hh
          refine Finset.mem_image.mpr ⟨Fin.removeNth i₀ h, ?_, ?_⟩
          · simp only [rest, Fintype.mem_piFinset]
            intro r
            exact hh.1 (i₀.succAbove r)
          · ext t
            dsimp only [ins]
            by_cases ht : t = i₀
            · subst ht
              simpa [Fin.insertNth_apply_same] using hh.2.symm
            · obtain ⟨r, rfl⟩ := Fin.exists_succAbove_eq ht
              rw [Fin.insertNth_apply_succAbove, Fin.removeNth_apply]
        calc (Ij1.filter (fun h => h i₀ = 0)).card
            ≤ (rest.image ins).card := Finset.card_le_card hsub
          _ ≤ rest.card := Finset.card_image_le
          _ = B.card ^ j := by
              dsimp only [rest]
              rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
          _ ≤ (2 * N) ^ j := by
              have hB : B.card ≤ 2 * N := by
                dsimp only [B]
                rw [Int.card_Ioo]
                omega
              exact Nat.pow_le_pow_left hB j
      calc (Ij1.filter (fun h => ∏ i : Fin (j + 1), h i = 0)).card
          ≤ (Finset.univ.biUnion (fun i₀ : Fin (j + 1) =>
              Ij1.filter (fun h => h i₀ = 0))).card := Finset.card_le_card hcov
        _ ≤ ∑ i₀ : Fin (j + 1), (Ij1.filter (fun h => h i₀ = 0)).card := Finset.card_biUnion_le
        _ ≤ ∑ _i₀ : Fin (j + 1), (2 * N) ^ j := Finset.sum_le_sum fun i₀ _ => hslice i₀
        _ = (j + 1) * (2 * N) ^ ((j + 1) - 1) := by
            simp

/-- Partial Hua inequality: for `1 ≤ j ≤ k` and `ε > 0`, the `2^j`-th moment of the
degree-`k` exponential sum over `[1, N]` satisfies
`∫ α in (0 : ℝ)..1, ‖∑ n ∈ Finset.Icc 1 N, exp (2πi α n^k)‖ ^ (2 ^ j) ≤ C * N ^ (2^j - j + ε)`. -/
theorem hua_lemma_step {k j : ℕ} (hk : 1 ≤ k) (hj1 : 1 ≤ j) (hjk : j ≤ k)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ,
      ∫ α in (0 : ℝ)..1,
        ‖∑ n ∈ Finset.Icc 1 N, Complex.exp (2 * Real.pi * (α * (n : ℝ) ^ k) * Complex.I)‖ ^
          (2 ^ j) ≤
        C * (N : ℝ) ^ ((2 ^ j : ℝ) - (j : ℝ) + ε) := by
  induction j using Nat.strongRecOn with
  | ind j ih =>
      rcases Nat.eq_or_lt_of_le hj1 with rfl | hj2
      · refine ⟨1, zero_lt_one, fun N => ?_⟩
        by_cases hN0 : N = 0
        · subst hN0
          simp only [Nat.cast_zero, Finset.Icc_eq_empty_of_lt (by norm_num : 0 < 1),
            Finset.sum_empty, norm_zero]
          rw [zero_pow (by norm_num)]
          simp only [intervalIntegral.integral_zero, one_mul]
          exact Real.rpow_nonneg le_rfl _
        · have hN1 : 1 ≤ N := Nat.one_le_iff_ne_zero.mpr hN0
          have hrew : ∀ α : ℝ,
              ‖∑ n ∈ Finset.Icc 1 N, Complex.exp (2 * Real.pi * (α * (n : ℝ) ^ k) * Complex.I)‖ ^
                  (2 ^ 1) =
                (∑ p ∈ Finset.Icc 1 N ×ˢ Finset.Icc 1 N,
                  hlWaring_vmvE (α * (((p.1 : ℤ) ^ k - (p.2 : ℤ) ^ k : ℤ) : ℝ))).re := by
            intro α
            rw [pow_one]
            have hT : ∑ n ∈ Finset.Icc 1 N,
                Complex.exp (2 * Real.pi * (α * (n : ℝ) ^ k) * Complex.I) =
                ∑ n ∈ Finset.Icc 1 N, hlWaring_vmvE (α * ((n : ℤ) ^ k : ℝ)) := by
              refine Finset.sum_congr rfl fun n _ => ?_
              simp [hlWaring_vmvE]
            rw [hT]
            have hnorm : ((‖∑ n ∈ Finset.Icc 1 N, hlWaring_vmvE (α * ((n : ℤ) ^ k : ℝ))‖ ^ 2 : ℝ) : ℂ) =
                (∑ n ∈ Finset.Icc 1 N, hlWaring_vmvE (α * ((n : ℤ) ^ k : ℝ))) *
                  star (∑ n ∈ Finset.Icc 1 N, hlWaring_vmvE (α * ((n : ℤ) ^ k : ℝ))) :=
              hlWaring_vmv_norm_sq_eq_mul_star _
            have hmul :
                (∑ n ∈ Finset.Icc 1 N, hlWaring_vmvE (α * ((n : ℤ) ^ k : ℝ))) *
                    star (∑ n ∈ Finset.Icc 1 N, hlWaring_vmvE (α * ((n : ℤ) ^ k : ℝ))) =
                  ∑ p ∈ Finset.Icc 1 N ×ˢ Finset.Icc 1 N,
                    hlWaring_vmvE (α * (((p.1 : ℤ) ^ k - (p.2 : ℤ) ^ k : ℤ) : ℝ)) := by
              rw [star_sum, Finset.sum_mul_sum, Finset.sum_product]
              refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
              rw [hlWaring_star_vmvE, ← hlWaring_vmvE_add]
              congr 1
              push_cast
              ring
            exact congrArg Complex.re (hnorm.trans hmul)
          simp_rw [hrew]
          have hint : IntervalIntegrable
              (fun α : ℝ => ∑ p ∈ Finset.Icc 1 N ×ˢ Finset.Icc 1 N,
                hlWaring_vmvE (α * (((p.1 : ℤ) ^ k - (p.2 : ℤ) ^ k : ℤ) : ℝ)))
              MeasureTheory.volume 0 1 := by
            refine Continuous.intervalIntegrable ?_ 0 1
            refine continuous_finsetSum _ fun p _ => ?_
            exact hlWaring_continuous_vmvE.comp (continuous_id.mul continuous_const)
          rw [hlWaring_vmv_intervalIntegral_re hint]
          have hsum_int : ∀ α : ℝ,
              (∑ p ∈ Finset.Icc 1 N ×ˢ Finset.Icc 1 N,
                hlWaring_vmvE (α * (((p.1 : ℤ) ^ k - (p.2 : ℤ) ^ k : ℤ) : ℝ))) =
              ∑ p ∈ Finset.Icc 1 N ×ˢ Finset.Icc 1 N,
                hlWaring_vmvE ((((p.1 : ℤ) ^ k - (p.2 : ℤ) ^ k : ℤ) : ℝ) * α) := by
            intro α
            refine Finset.sum_congr rfl fun p _ => by rw [mul_comm]
          simp_rw [hsum_int]
          have hint2 : ∀ p ∈ Finset.Icc 1 N ×ˢ Finset.Icc 1 N,
              IntervalIntegrable
                (fun α : ℝ => hlWaring_vmvE ((((p.1 : ℤ) ^ k - (p.2 : ℤ) ^ k : ℤ) : ℝ) * α))
                MeasureTheory.volume 0 1 := fun p _ =>
            Continuous.intervalIntegrable
              (hlWaring_continuous_vmvE.comp (continuous_const.mul continuous_id)) 0 1
          rw [intervalIntegral.integral_finsetSum hint2]
          simp_rw [hlWaring_intervalIntegral_vmvE_int]
          rw [Complex.re_sum]
          have hdiag_le :
              ∑ p ∈ Finset.Icc 1 N ×ˢ Finset.Icc 1 N,
                (if (p.1 : ℤ) ^ k - (p.2 : ℤ) ^ k = 0 then (1 : ℂ) else 0).re ≤ (N : ℝ) := by
            have hfilt :
                ((Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter
                  (fun p : ℕ × ℕ => (p.1 : ℤ) ^ k - (p.2 : ℤ) ^ k = 0)).card = N := by
              have heq : (Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter
                  (fun p : ℕ × ℕ => (p.1 : ℤ) ^ k - (p.2 : ℤ) ^ k = 0) =
                  (Finset.Icc 1 N).image (fun n => (n, n)) := by
                ext ⟨x, y⟩
                simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_image,
                  Finset.mem_Icc, Prod.mk.injEq]
                constructor
                · rintro ⟨⟨hx, hy⟩, hpow⟩
                  have heq_pow : x ^ k = y ^ k := by exact_mod_cast sub_eq_zero.mp hpow
                  have hxy : x = y := Nat.pow_left_injective (by omega : k ≠ 0) heq_pow
                  subst hxy
                  exact ⟨x, hx, rfl, rfl⟩
                · rintro ⟨n, hn, rfl, rfl⟩
                  exact ⟨⟨hn, hn⟩, sub_self _⟩
              rw [heq, Finset.card_image_of_injective _ (fun a b h => (Prod.mk.inj h).1),
                Nat.card_Icc]
              omega
            have hsum_eq :
                ∑ p ∈ Finset.Icc 1 N ×ˢ Finset.Icc 1 N,
                    (if (p.1 : ℤ) ^ k - (p.2 : ℤ) ^ k = 0 then (1 : ℂ) else 0).re =
                  (((Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter
                    (fun p : ℕ × ℕ => (p.1 : ℤ) ^ k - (p.2 : ℤ) ^ k = 0)).card : ℝ) := by
              rw [Finset.card_filter, Nat.cast_sum]
              refine Finset.sum_congr rfl fun p _ => ?_
              split_ifs <;> simp
            rw [hsum_eq, hfilt]
          have hN_rpow : (N : ℝ) ≤ 1 * (N : ℝ) ^ ((2 ^ 1 : ℝ) - (1 : ℕ) + ε) := by
            rw [one_mul]
            have hN1R : (1 : ℝ) ≤ N := by exact_mod_cast hN1
            calc (N : ℝ) = (N : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
              _ ≤ (N : ℝ) ^ ((2 ^ 1 : ℝ) - (1 : ℕ) + ε) :=
                  Real.rpow_le_rpow_of_exponent_le hN1R (by norm_num; linarith [hε])
          exact hdiag_le.trans hN_rpow
      · obtain ⟨j₀, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
        have hj₀1 : 1 ≤ j₀ := by omega
        have hj₀_lt : j₀ < j₀ + 1 := Nat.lt_succ_self j₀
        have hj₀k : j₀ < k := by omega
        obtain ⟨C₀, hC₀_pos, hIH⟩ := ih j₀ hj₀_lt hj₀1 (by omega)
        let δ : ℝ := ε / ((j₀ : ℝ) * (k : ℝ))
        have hδ_pos : 0 < δ := by positivity
        obtain ⟨Cδ, hCδ_pos, hdiv_bd⟩ := hlWaring_vmv_card_divisors_le_rpow hδ_pos
        let C_zero : ℝ := ((j₀ : ℝ) + (k : ℝ)) * (2 : ℝ) ^ j₀ * C₀
        let C_nz_div : ℝ := (k : ℝ) * (2 * Cδ * (2 : ℝ) ^ (((j₀ : ℝ) - 1) * δ)) ^ j₀
        let C : ℝ := (2 : ℝ) ^ (2 ^ j₀ - j₀ - 1) * (C_zero + C_nz_div)
        have hC_pos : 0 < C := by
          have hc0 : 0 < C_zero := by positivity
          have hcnz : 0 ≤ C_nz_div := by positivity
          have hz : 0 < C_zero + C_nz_div := add_pos_of_pos_of_nonneg hc0 hcnz
          have hpow : 0 < (2 : ℝ) ^ (2 ^ j₀ - j₀ - 1) := by positivity
          exact mul_pos hpow hz
        refine ⟨C, hC_pos, fun N => ?_⟩
        by_cases hN0 : N = 0
        · subst hN0
          have hIcc0 : Finset.Icc 1 0 = ∅ := by ext; simp
          simp only [hIcc0, Finset.sum_empty, norm_zero, Nat.cast_zero]
          rw [zero_pow (by positivity)]
          simp only [intervalIntegral.integral_zero]
          positivity
        · have hN1 : 1 ≤ N := Nat.one_le_iff_ne_zero.mpr hN0
          have hNR : (0 : ℝ) < N := by exact_mod_cast hN1
          have hN1R : (1 : ℝ) ≤ N := by exact_mod_cast hN1
          let T : ℝ → ℂ := fun α =>
            ∑ n ∈ Finset.Icc 1 N, Complex.exp (2 * Real.pi * (α * (n : ℝ) ^ k) * Complex.I)
          let m₀ := 2 ^ (j₀ - 1)
          have hm₀_eq : 2 * m₀ = 2 ^ j₀ := by
            dsimp only [m₀]
            rw [← pow_succ']
            congr 1
            omega
          let S_N := Finset.Icc 1 N
          let Pj := Fintype.piFinset (fun _ : Fin m₀ => S_N)
          let Ij := Fintype.piFinset (fun _ : Fin j₀ => Finset.Ioo (-N : ℤ) N)
          let Q : (Fin j₀ → ℤ) → Polynomial ℤ := fun h => vmvPolyIter j₀ h (Polynomial.X ^ k)
          have hT_pow : ∀ α : ℝ,
              ((‖T α‖ ^ (2 ^ j₀) : ℝ) : ℂ) =
                ∑ x ∈ Pj, ∑ y ∈ Pj,
                  hlWaring_vmvE (α * ((∑ i : Fin m₀, (x i : ℤ) ^ k - ∑ i : Fin m₀, (y i : ℤ) ^ k : ℤ) : ℝ)) := by
            intro α
            have hT_eq : T α = ∑ n ∈ S_N, hlWaring_vmvE (α * ((n : ℤ) ^ k : ℝ)) := by
              dsimp only [T, S_N]
              refine Finset.sum_congr rfl fun n _ => ?_
              simp [hlWaring_vmvE]
            have hnorm2 : ((‖T α‖ ^ 2 : ℝ) : ℂ) =
                ∑ p ∈ S_N ×ˢ S_N, hlWaring_vmvE (α * (((p.1 : ℤ) ^ k - (p.2 : ℤ) ^ k : ℤ) : ℝ)) := by
              rw [hlWaring_vmv_norm_sq_eq_mul_star, hT_eq, star_sum, Finset.sum_mul_sum, Finset.sum_product]
              refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
              rw [hlWaring_star_vmvE, ← hlWaring_vmvE_add]
              congr 1
              push_cast
              ring
            calc ((‖T α‖ ^ (2 ^ j₀) : ℝ) : ℂ)
                = (((‖T α‖ ^ 2 : ℝ) ^ m₀ : ℝ) : ℂ) := by
                    congr 1
                    rw [← pow_mul, hm₀_eq]
              _ = (((‖T α‖ ^ 2 : ℝ) : ℂ)) ^ m₀ := Complex.ofReal_pow _ m₀
              _ = (∑ p ∈ S_N ×ˢ S_N,
                    hlWaring_vmvE (α * (((p.1 : ℤ) ^ k - (p.2 : ℤ) ^ k : ℤ) : ℝ))) ^ m₀ := by
                    rw [hnorm2]
              _ = ∑ x ∈ Pj, ∑ y ∈ Pj,
                    hlWaring_vmvE (α * ((∑ i : Fin m₀, (x i : ℤ) ^ k - ∑ i : Fin m₀, (y i : ℤ) ^ k : ℤ) : ℝ)) := by
                    rw [Finset.sum_pow', ← Finset.sum_product']
                    let Qm := Fintype.piFinset (fun _ : Fin m₀ => S_N ×ˢ S_N)
                    let φ : (Fin m₀ → ℕ) × (Fin m₀ → ℕ) → Fin m₀ → ℕ × ℕ :=
                      fun p i => (p.1 i, p.2 i)
                    have hQm : (Pj ×ˢ Pj).image φ = Qm := by
                      ext f
                      simp only [Finset.mem_image, Finset.mem_product, Pj, Qm,
                        Fintype.mem_piFinset, Prod.exists]
                      constructor
                      · rintro ⟨x, y, ⟨hx, hy⟩, rfl⟩ i
                        exact ⟨hx i, hy i⟩
                      · intro hf
                        refine ⟨fun i => (f i).1, fun i => (f i).2,
                          ⟨fun i => (hf i).1, fun i => (hf i).2⟩, rfl⟩
                    have hφ_inj : Set.InjOn φ ↑(Pj ×ˢ Pj) := by
                      intro p₁ _ p₂ _ h
                      ext i
                      · exact congrArg (fun g => (g i).1) h
                      · exact congrArg (fun g => (g i).2) h
                    change (∑ p ∈ Qm, _) = _
                    rw [← hQm, Finset.sum_image (fun p₁ hp₁ p₂ hp₂ h => hφ_inj hp₁ hp₂ h)]
                    refine Finset.sum_congr rfl fun p _ => ?_
                    dsimp only [φ]
                    have hsumE : ∀ g : Fin m₀ → ℝ,
                        (∏ i : Fin m₀, hlWaring_vmvE (g i)) = hlWaring_vmvE (∑ i : Fin m₀, g i) := by
                      intro g
                      induction Finset.univ (α := Fin m₀) using Finset.induction_on with
                      | empty => simp [hlWaring_vmvE_zero]
                      | insert a t ha ih' =>
                          rw [Finset.prod_insert ha, Finset.sum_insert ha, hlWaring_vmvE_add, ih']
                    rw [hsumE]
                    congr 1
                    push_cast
                    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
          have hpointwise : ∀ α : ℝ,
              ‖T α‖ ^ (2 ^ (j₀ + 1)) ≤
                (2 * (N : ℝ)) ^ (2 ^ j₀ - j₀ - 1) *
                  (∑ h ∈ Ij, ∑ n ∈ vmvWeylDom j₀ h N, ∑ x ∈ Pj, ∑ y ∈ Pj,
                    hlWaring_vmvE (α * ((((Q h).eval n + ∑ i : Fin m₀, (x i : ℤ) ^ k -
                      ∑ i : Fin m₀, (y i : ℤ) ^ k : ℤ)) : ℝ))).re := by
            intro α
            have hT_eq : T α = ∑ n ∈ Finset.Icc (1 : ℤ) N,
                hlWaring_vmvE (α * (((Polynomial.X ^ k : Polynomial ℤ).eval n : ℤ) : ℝ)) := by
              dsimp only [T]
              refine Finset.sum_nbij' (fun n : ℕ => (n : ℤ)) (fun n : ℤ => n.toNat)
                (fun n hn => by
                  simp only [Finset.mem_Icc] at hn ⊢
                  omega)
                (fun n hn => by
                  simp only [Finset.mem_Icc] at hn ⊢
                  omega)
                (fun n _ => Int.toNat_natCast n)
                (fun n hn => by
                  simp only [Finset.mem_Icc] at hn
                  omega)
                (fun n hn => by
                  simp only [Finset.mem_Icc] at hn
                  simp [hlWaring_vmvE])
            have hweyl := vmv_weyl_squaring_ineq (Polynomial.X ^ k) α j₀ hj₀1 N hN1
            rw [← hT_eq] at hweyl
            have hpow_split : ‖T α‖ ^ (2 ^ (j₀ + 1)) = ‖T α‖ ^ (2 ^ j₀) * ‖T α‖ ^ (2 ^ j₀) := by
              rw [← pow_add]
              congr 1
              omega
            have hmul_weyl :
                ‖T α‖ ^ (2 ^ (j₀ + 1)) ≤
                  (2 * (N : ℝ)) ^ (2 ^ j₀ - j₀ - 1) *
                    ((∑ h ∈ Ij, ∑ n ∈ vmvWeylDom j₀ h N,
                      hlWaring_vmvE (α * (((Q h).eval n : ℤ) : ℝ))).re * ‖T α‖ ^ (2 ^ j₀)) := by
              rw [hpow_split]
              calc ‖T α‖ ^ (2 ^ j₀) * ‖T α‖ ^ (2 ^ j₀)
                  ≤ ((2 * (N : ℝ)) ^ (2 ^ j₀ - j₀ - 1) *
                      (∑ h ∈ Ij, ∑ n ∈ vmvWeylDom j₀ h N,
                        hlWaring_vmvE (α * (((Q h).eval n : ℤ) : ℝ))).re) * ‖T α‖ ^ (2 ^ j₀) :=
                      mul_le_mul_of_nonneg_right hweyl (by positivity)
                _ = _ := by ring
            have hre_mul :
                (∑ h ∈ Ij, ∑ n ∈ vmvWeylDom j₀ h N,
                    hlWaring_vmvE (α * (((Q h).eval n : ℤ) : ℝ))).re * ‖T α‖ ^ (2 ^ j₀) =
                  (∑ h ∈ Ij, ∑ n ∈ vmvWeylDom j₀ h N, ∑ x ∈ Pj, ∑ y ∈ Pj,
                    hlWaring_vmvE (α * ((((Q h).eval n + ∑ i : Fin m₀, (x i : ℤ) ^ k -
                      ∑ i : Fin m₀, (y i : ℤ) ^ k : ℤ)) : ℝ))).re := by
              have h1 : ∀ z : ℂ, z.re * ‖T α‖ ^ (2 ^ j₀) =
                  (z * ((‖T α‖ ^ (2 ^ j₀) : ℝ) : ℂ)).re := by
                intro z
                rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
              rw [h1, hT_pow α]
              congr 1
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun h _ => ?_
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun n _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun x _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun y _ => ?_
              rw [← hlWaring_vmvE_add]
              congr 1
              push_cast
              ring
            rw [hre_mul] at hmul_weyl
            exact hmul_weyl
          let F_sum : ℝ → ℂ := fun α =>
            ∑ h ∈ Ij, ∑ n ∈ vmvWeylDom j₀ h N, ∑ x ∈ Pj, ∑ y ∈ Pj,
              hlWaring_vmvE (α * (((Q h).eval n + ∑ i : Fin m₀, (x i : ℤ) ^ k -
                ∑ i : Fin m₀, (y i : ℤ) ^ k : ℤ) : ℝ))
          have hT_cont : Continuous T := by
            dsimp only [T]
            refine continuous_finsetSum _ fun n _ => ?_
            exact Complex.continuous_exp.comp
              (((continuous_const.mul (continuous_ofReal.mul continuous_const)).mul
                continuous_const))
          have hint_T : IntervalIntegrable (fun α : ℝ => ‖T α‖ ^ (2 ^ (j₀ + 1)))
              MeasureTheory.volume 0 1 :=
            Continuous.intervalIntegrable ((continuous_norm.comp hT_cont).pow _) 0 1
          have hint_F : IntervalIntegrable (fun α : ℝ => (2 * (N : ℝ)) ^ (2 ^ j₀ - j₀ - 1) *
              (F_sum α).re) MeasureTheory.volume 0 1 := by
            refine Continuous.intervalIntegrable ?_ 0 1
            refine continuous_const.mul (Complex.continuous_re.comp ?_)
            refine continuous_finsetSum Ij fun h _ => continuous_finsetSum (vmvWeylDom j₀ h N) fun n _ =>
              continuous_finsetSum Pj fun x _ => continuous_finsetSum Pj fun y _ => ?_
            exact hlWaring_continuous_vmvE.comp (continuous_id.mul continuous_const)
          have hint_F_C : IntervalIntegrable F_sum MeasureTheory.volume 0 1 := by
            refine Continuous.intervalIntegrable ?_ 0 1
            refine continuous_finsetSum Ij fun h _ => continuous_finsetSum (vmvWeylDom j₀ h N) fun n _ =>
              continuous_finsetSum Pj fun x _ => continuous_finsetSum Pj fun y _ => ?_
            exact hlWaring_continuous_vmvE.comp (continuous_id.mul continuous_const)
          have hint_mono :
              ∫ α in (0 : ℝ)..1, ‖T α‖ ^ (2 ^ (j₀ + 1)) ≤
                (2 * (N : ℝ)) ^ (2 ^ j₀ - j₀ - 1) * (∫ α in (0 : ℝ)..1, F_sum α).re := by
            have hm := intervalIntegral.integral_mono_on zero_le_one hint_T hint_F
              fun α _ => hpointwise α
            rw [intervalIntegral.integral_const_mul, hlWaring_vmv_intervalIntegral_re hint_F_C]
              at hm
            exact hm
          let ind : (Fin j₀ → ℤ) → ℤ → (Fin m₀ → ℕ) → (Fin m₀ → ℕ) → ℝ := fun h n x y =>
            if (Q h).eval n = ∑ i : Fin m₀, (y i : ℤ) ^ k - ∑ i : Fin m₀, (x i : ℤ) ^ k
            then 1 else 0
          have hF_eval : (∫ α in (0 : ℝ)..1, F_sum α).re =
              ∑ h ∈ Ij, ∑ n ∈ vmvWeylDom j₀ h N, ∑ x ∈ Pj, ∑ y ∈ Pj, ind h n x y := by
            dsimp only [F_sum]
            have hrew_F : ∀ α : ℝ,
                (∑ h ∈ Ij, ∑ n ∈ vmvWeylDom j₀ h N, ∑ x ∈ Pj, ∑ y ∈ Pj,
                  hlWaring_vmvE (α * (((Q h).eval n + ∑ i : Fin m₀, (x i : ℤ) ^ k -
                    ∑ i : Fin m₀, (y i : ℤ) ^ k : ℤ) : ℝ))) =
                ∑ p ∈ (Ij ×ˢ Finset.Icc (1 : ℤ) N) ×ˢ (Pj ×ˢ Pj),
                  if p.1.2 ∈ vmvWeylDom j₀ p.1.1 N then
                    hlWaring_vmvE ((((Q p.1.1).eval p.1.2 + ∑ i : Fin m₀, (p.2.1 i : ℤ) ^ k -
                      ∑ i : Fin m₀, (p.2.2 i : ℤ) ^ k : ℤ) : ℝ) * α)
                  else (0 : ℂ) := by
              intro α
              simp_rw [Finset.sum_product]
              refine Finset.sum_congr rfl fun h _ => ?_
              have hsum_if : ∀ n : ℤ,
                  (∑ x ∈ Pj, ∑ y ∈ Pj,
                    if n ∈ vmvWeylDom j₀ h N then
                      hlWaring_vmvE ((((Q h).eval n + ∑ i : Fin m₀, (x i : ℤ) ^ k -
                        ∑ i : Fin m₀, (y i : ℤ) ^ k : ℤ) : ℝ) * α)
                    else (0 : ℂ)) =
                  if n ∈ vmvWeylDom j₀ h N then
                    ∑ x ∈ Pj, ∑ y ∈ Pj,
                      hlWaring_vmvE ((((Q h).eval n + ∑ i : Fin m₀, (x i : ℤ) ^ k -
                        ∑ i : Fin m₀, (y i : ℤ) ^ k : ℤ) : ℝ) * α)
                  else 0 := fun n => by split_ifs <;> simp
              simp_rw [hsum_if]
              rw [← Finset.sum_filter]
              have hfilt_eq : (Finset.Icc (1 : ℤ) N).filter (fun n => n ∈ vmvWeylDom j₀ h N) =
                  vmvWeylDom j₀ h N := by
                ext n
                simp only [Finset.mem_filter, and_iff_right_iff_imp]
                exact fun hn => vmvWeylDom_subset_Icc j₀ h N hn
              rw [hfilt_eq]
              refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun x _ =>
                Finset.sum_congr rfl fun y _ => ?_
              rw [mul_comm]
            have hint_term : ∀ p ∈ (Ij ×ˢ Finset.Icc (1 : ℤ) N) ×ˢ (Pj ×ˢ Pj),
                IntervalIntegrable (fun α : ℝ =>
                  if p.1.2 ∈ vmvWeylDom j₀ p.1.1 N then
                    hlWaring_vmvE ((((Q p.1.1).eval p.1.2 + ∑ i : Fin m₀, (p.2.1 i : ℤ) ^ k -
                      ∑ i : Fin m₀, (p.2.2 i : ℤ) ^ k : ℤ) : ℝ) * α)
                  else (0 : ℂ)) MeasureTheory.volume 0 1 := by
              intro p _
              split_ifs
              · exact Continuous.intervalIntegrable
                  (hlWaring_continuous_vmvE.comp (continuous_const.mul continuous_id)) 0 1
              · exact intervalIntegrable_const
            simp_rw [hrew_F]
            rw [intervalIntegral.integral_finsetSum hint_term, Complex.re_sum]
            have heval_term : ∀ p ∈ (Ij ×ˢ Finset.Icc (1 : ℤ) N) ×ˢ (Pj ×ˢ Pj),
                (∫ α in (0 : ℝ)..1,
                  if p.1.2 ∈ vmvWeylDom j₀ p.1.1 N then
                    hlWaring_vmvE ((((Q p.1.1).eval p.1.2 + ∑ i : Fin m₀, (p.2.1 i : ℤ) ^ k -
                      ∑ i : Fin m₀, (p.2.2 i : ℤ) ^ k : ℤ) : ℝ) * α)
                  else (0 : ℂ)).re =
                  if p.1.2 ∈ vmvWeylDom j₀ p.1.1 N then ind p.1.1 p.1.2 p.2.1 p.2.2 else 0 := by
              intro p _
              split_ifs with hmem
              · rw [hlWaring_intervalIntegral_vmvE_int]
                have hiff : (Q p.1.1).eval p.1.2 + ∑ i : Fin m₀, (p.2.1 i : ℤ) ^ k -
                      ∑ i : Fin m₀, (p.2.2 i : ℤ) ^ k = 0 ↔
                    (Q p.1.1).eval p.1.2 =
                      ∑ i : Fin m₀, (p.2.2 i : ℤ) ^ k - ∑ i : Fin m₀, (p.2.1 i : ℤ) ^ k := by
                  omega
                dsimp only [ind]
                by_cases h1 : (Q p.1.1).eval p.1.2 + ∑ i : Fin m₀, (p.2.1 i : ℤ) ^ k -
                    ∑ i : Fin m₀, (p.2.2 i : ℤ) ^ k = 0
                · simp [hiff.mp h1]
                · simp [h1, show (Q p.1.1).eval p.1.2 ≠
                      ∑ i : Fin m₀, (p.2.2 i : ℤ) ^ k - ∑ i : Fin m₀, (p.2.1 i : ℤ) ^ k from
                      fun h2 => h1 (hiff.mpr h2)]
              · simp
            calc ∑ p ∈ (Ij ×ˢ Finset.Icc (1 : ℤ) N) ×ˢ (Pj ×ˢ Pj),
                    (∫ α in (0 : ℝ)..1,
                      if p.1.2 ∈ vmvWeylDom j₀ p.1.1 N then _ else (0 : ℂ)).re
                = ∑ p ∈ (Ij ×ˢ Finset.Icc (1 : ℤ) N) ×ˢ (Pj ×ˢ Pj),
                    if p.1.2 ∈ vmvWeylDom j₀ p.1.1 N then
                      ind p.1.1 p.1.2 p.2.1 p.2.2
                    else 0 := Finset.sum_congr rfl heval_term
              _ = ∑ h ∈ Ij, ∑ n ∈ vmvWeylDom j₀ h N, ∑ x ∈ Pj, ∑ y ∈ Pj, ind h n x y := by
                  simp_rw [Finset.sum_product]
                  refine Finset.sum_congr rfl fun h _ => ?_
                  have hsum_if : ∀ n : ℤ,
                      (∑ x ∈ Pj, ∑ y ∈ Pj, if n ∈ vmvWeylDom j₀ h N then ind h n x y else 0) =
                        if n ∈ vmvWeylDom j₀ h N then ∑ x ∈ Pj, ∑ y ∈ Pj, ind h n x y else 0 :=
                    fun n => by split_ifs <;> simp
                  simp_rw [hsum_if]
                  rw [← Finset.sum_filter]
                  have hfilt_eq : (Finset.Icc (1 : ℤ) N).filter (fun n => n ∈ vmvWeylDom j₀ h N) =
                      vmvWeylDom j₀ h N := by
                    ext n
                    simp only [Finset.mem_filter, and_iff_right_iff_imp]
                    exact fun hn => vmvWeylDom_subset_Icc j₀ h N hn
                  rw [hfilt_eq]
          let m_xy : (Fin m₀ → ℕ) × (Fin m₀ → ℕ) → ℤ :=
            fun p => ∑ i : Fin m₀, (p.2 i : ℤ) ^ k - ∑ i : Fin m₀, (p.1 i : ℤ) ^ k
          have hswap :
              ∑ h ∈ Ij, ∑ n ∈ vmvWeylDom j₀ h N, ∑ x ∈ Pj, ∑ y ∈ Pj, ind h n x y ≤
                (∑ p ∈ (Pj ×ˢ Pj).filter (fun p => m_xy p = 0),
                    ∑ h ∈ Ij, ∑ n ∈ Finset.Icc (1 : ℤ) N,
                      if (Q h).eval n = 0 then (1 : ℝ) else 0) +
                (∑ p ∈ (Pj ×ˢ Pj).filter (fun p => m_xy p ≠ 0),
                    ∑ h ∈ Ij, ∑ n ∈ Finset.Icc (1 : ℤ) N,
                      if (Q h).eval n = m_xy p then (1 : ℝ) else 0) := by
            have hle1 :
                ∑ h ∈ Ij, ∑ n ∈ vmvWeylDom j₀ h N, ∑ x ∈ Pj, ∑ y ∈ Pj, ind h n x y ≤
                  ∑ h ∈ Ij, ∑ n ∈ Finset.Icc (1 : ℤ) N, ∑ x ∈ Pj, ∑ y ∈ Pj, ind h n x y := by
              refine Finset.sum_le_sum fun h _ => Finset.sum_le_sum_of_subset_of_nonneg
                (vmvWeylDom_subset_Icc j₀ h N) fun _ _ _ => ?_
              exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by
                dsimp only [ind]; split_ifs <;> norm_num
            have hswap_eq :
                ∑ h ∈ Ij, ∑ n ∈ Finset.Icc (1 : ℤ) N, ∑ x ∈ Pj, ∑ y ∈ Pj, ind h n x y =
                  ∑ p ∈ Pj ×ˢ Pj, ∑ h ∈ Ij, ∑ n ∈ Finset.Icc (1 : ℤ) N,
                    if (Q h).eval n = m_xy p then (1 : ℝ) else 0 := by
              calc ∑ h ∈ Ij, ∑ n ∈ Finset.Icc (1 : ℤ) N, ∑ x ∈ Pj, ∑ y ∈ Pj, ind h n x y
                  = ∑ hn ∈ Ij ×ˢ Finset.Icc (1 : ℤ) N, ∑ p ∈ Pj ×ˢ Pj, ind hn.1 hn.2 p.1 p.2 := by
                      rw [Finset.sum_product]
                      refine Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun n _ => ?_
                      rw [Finset.sum_product]
                _ = ∑ p ∈ Pj ×ˢ Pj, ∑ hn ∈ Ij ×ˢ Finset.Icc (1 : ℤ) N, ind hn.1 hn.2 p.1 p.2 :=
                      Finset.sum_comm
                _ = ∑ p ∈ Pj ×ˢ Pj, ∑ h ∈ Ij, ∑ n ∈ Finset.Icc (1 : ℤ) N,
                      if (Q h).eval n = m_xy p then (1 : ℝ) else 0 := by
                      refine Finset.sum_congr rfl fun p _ => ?_
                      rw [Finset.sum_product]
            rw [← Finset.sum_filter_add_sum_filter_not (Pj ×ˢ Pj) (fun p => m_xy p = 0)] at hswap_eq
            have hcongr0 :
                ∑ p ∈ (Pj ×ˢ Pj).filter (fun p => m_xy p = 0),
                    ∑ h ∈ Ij, ∑ n ∈ Finset.Icc (1 : ℤ) N,
                      (if (Q h).eval n = m_xy p then (1 : ℝ) else 0) =
                  ∑ p ∈ (Pj ×ˢ Pj).filter (fun p => m_xy p = 0),
                    ∑ h ∈ Ij, ∑ n ∈ Finset.Icc (1 : ℤ) N,
                      if (Q h).eval n = 0 then (1 : ℝ) else 0 := by
              refine Finset.sum_congr rfl fun p hp => ?_
              rw [(Finset.mem_filter.mp hp).2]
            rw [hcongr0] at hswap_eq
            exact hle1.trans_eq hswap_eq
          have hdiag_hn :
              ∑ h ∈ Ij, ∑ n ∈ Finset.Icc (1 : ℤ) N, (if (Q h).eval n = 0 then (1 : ℝ) else 0) ≤
                ((j₀ : ℝ) + (k : ℝ)) * (2 : ℝ) ^ j₀ * (N : ℝ) ^ j₀ := by
            let Ij0 := Ij.filter (fun h => ∏ i : Fin j₀, h i = 0)
            let Ij1 := Ij.filter (fun h => ∏ i : Fin j₀, h i ≠ 0)
            rw [← Finset.sum_filter_add_sum_filter_not Ij (fun h => ∏ i : Fin j₀, h i = 0)]
            have hpart1 :
                ∑ h ∈ Ij0, ∑ n ∈ Finset.Icc (1 : ℤ) N, (if (Q h).eval n = 0 then (1 : ℝ) else 0) ≤
                  (j₀ : ℝ) * (2 * (N : ℝ)) ^ (j₀ - 1) * (N : ℝ) := by
              have hterm : ∀ h ∈ Ij0,
                  ∑ n ∈ Finset.Icc (1 : ℤ) N, (if (Q h).eval n = 0 then (1 : ℝ) else 0) ≤
                    (N : ℝ) := by
                intro h _
                calc ∑ n ∈ Finset.Icc (1 : ℤ) N, (if (Q h).eval n = 0 then (1 : ℝ) else 0)
                    ≤ ∑ _n ∈ Finset.Icc (1 : ℤ) N, (1 : ℝ) := by
                        refine Finset.sum_le_sum fun n _ => ?_
                        split_ifs <;> norm_num
                  _ = ((Finset.Icc (1 : ℤ) N).card : ℝ) := by simp
                  _ = (N : ℝ) := by
                        rw [Int.card_Icc]
                        have hsub : ((N : ℤ) + 1 - 1).toNat = N := by omega
                        rw [hsub]
              have hcard_le : (Ij0.card : ℝ) ≤ (j₀ : ℝ) * (2 * (N : ℝ)) ^ (j₀ - 1) := by
                have h := card_piFinset_prod_eq_zero j₀ N
                exact_mod_cast h
              calc ∑ h ∈ Ij0, _ ≤ ∑ _h ∈ Ij0, (N : ℝ) := Finset.sum_le_sum hterm
                _ = (Ij0.card : ℝ) * (N : ℝ) := by simp
                _ ≤ ((j₀ : ℝ) * (2 * (N : ℝ)) ^ (j₀ - 1)) * (N : ℝ) :=
                    mul_le_mul_of_nonneg_right hcard_le (Nat.cast_nonneg N)
            have hpart2 :
                ∑ h ∈ Ij1, ∑ n ∈ Finset.Icc (1 : ℤ) N, (if (Q h).eval n = 0 then (1 : ℝ) else 0) ≤
                  (k : ℝ) * (2 * (N : ℝ)) ^ j₀ := by
              have hterm : ∀ h ∈ Ij1,
                  ∑ n ∈ Finset.Icc (1 : ℤ) N, (if (Q h).eval n = 0 then (1 : ℝ) else 0) ≤
                    (k : ℝ) := by
                intro h hh
                have hprod_ne : (∏ i : Fin j₀, h i) ≠ 0 := (Finset.mem_filter.mp hh).2
                have hdeg_lc := @vmvPolyIter_X_pow_natDegree_and_leadingCoeff k j₀ hj₀k.le h hprod_ne
                have hQ_ne : Q h ≠ 0 := by
                  intro h0
                  have hlc : (Q h).leadingCoeff = 0 := by simp [h0]
                  rw [hdeg_lc.2] at hlc
                  have hdf : Nat.descFactorial k j₀ ≠ 0 :=
                    (Nat.descFactorial_pos.mpr (by omega : j₀ ≤ k)).ne'
                  exact mul_ne_zero (by exact_mod_cast hdf) hprod_ne hlc
                have hroots := vmv_card_roots_Icc_le hQ_ne N
                have hdeg_le : (Q h).natDegree ≤ k := by
                  dsimp only [Q]
                  rw [hdeg_lc.1]
                  exact Nat.sub_le k j₀
                have hsum_card :
                    ∑ n ∈ Finset.Icc (1 : ℤ) N, (if (Q h).eval n = 0 then (1 : ℝ) else 0) =
                      (((Finset.Icc (1 : ℤ) N).filter (fun n => (Q h).eval n = 0)).card : ℝ) := by
                  rw [Finset.card_filter, Nat.cast_sum]
                  refine Finset.sum_congr rfl fun n _ => ?_
                  split_ifs <;> simp
                rw [hsum_card]
                exact_mod_cast hroots.trans hdeg_le
              have hcard_le : (Ij1.card : ℝ) ≤ (2 * (N : ℝ)) ^ j₀ := by
                have h1 : Ij1.card ≤ Ij.card := Finset.card_filter_le _ _
                have hc : Ij.card = (Finset.Ioo (-N : ℤ) N).card ^ j₀ := by
                  dsimp only [Ij]
                  rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
                have hB : (Finset.Ioo (-N : ℤ) N).card ≤ 2 * N := by
                  rw [Int.card_Ioo]; omega
                have h2 : Ij1.card ≤ (2 * N) ^ j₀ :=
                  h1.trans (hc ▸ Nat.pow_le_pow_left hB j₀)
                exact_mod_cast h2
              calc ∑ h ∈ Ij1, _ ≤ ∑ _h ∈ Ij1, (k : ℝ) := Finset.sum_le_sum hterm
                _ = (Ij1.card : ℝ) * (k : ℝ) := by simp
                _ ≤ (2 * (N : ℝ)) ^ j₀ * (k : ℝ) :=
                    mul_le_mul_of_nonneg_right hcard_le (Nat.cast_nonneg k)
                _ = (k : ℝ) * (2 * (N : ℝ)) ^ j₀ := mul_comm _ _
            have hpow_rewrite : (2 * (N : ℝ)) ^ (j₀ - 1) * (N : ℝ) ≤
                (2 : ℝ) ^ j₀ * (N : ℝ) ^ j₀ := by
              rw [mul_pow]
              have hNpow : (N : ℝ) ^ (j₀ - 1) * (N : ℝ) = (N : ℝ) ^ j₀ := by
                conv_rhs => rw [show j₀ = (j₀ - 1) + 1 by omega]
                rw [pow_succ]
              have h2pow : (2 : ℝ) ^ (j₀ - 1) ≤ (2 : ℝ) ^ j₀ :=
                pow_le_pow_right₀ one_le_two (Nat.sub_le j₀ 1)
              calc (2 : ℝ) ^ (j₀ - 1) * (N : ℝ) ^ (j₀ - 1) * (N : ℝ)
                  = (2 : ℝ) ^ (j₀ - 1) * ((N : ℝ) ^ (j₀ - 1) * (N : ℝ)) := by ring
                _ = (2 : ℝ) ^ (j₀ - 1) * (N : ℝ) ^ j₀ := by rw [hNpow]
                _ ≤ (2 : ℝ) ^ j₀ * (N : ℝ) ^ j₀ :=
                    mul_le_mul_of_nonneg_right h2pow (by positivity)
            calc ∑ h ∈ Ij0, _ + ∑ h ∈ Ij1, _
                ≤ (j₀ : ℝ) * ((2 * (N : ℝ)) ^ (j₀ - 1) * (N : ℝ)) + (k : ℝ) * (2 * (N : ℝ)) ^ j₀ := by
                    have := add_le_add hpart1 hpart2
                    linarith only [this]
              _ ≤ (j₀ : ℝ) * ((2 : ℝ) ^ j₀ * (N : ℝ) ^ j₀) + (k : ℝ) * ((2 : ℝ) ^ j₀ * (N : ℝ) ^ j₀) := by
                    have h1 : (j₀ : ℝ) * ((2 * (N : ℝ)) ^ (j₀ - 1) * (N : ℝ)) ≤
                        (j₀ : ℝ) * ((2 : ℝ) ^ j₀ * (N : ℝ) ^ j₀) :=
                      mul_le_mul_of_nonneg_left hpow_rewrite (Nat.cast_nonneg j₀)
                    have h2 : (k : ℝ) * (2 * (N : ℝ)) ^ j₀ =
                        (k : ℝ) * ((2 : ℝ) ^ j₀ * (N : ℝ) ^ j₀) := by rw [mul_pow]
                    linarith only [h1, h2]
              _ = ((j₀ : ℝ) + (k : ℝ)) * (2 : ℝ) ^ j₀ * (N : ℝ) ^ j₀ := by ring
          have hdiag_xy :
              (((Pj ×ˢ Pj).filter (fun p => m_xy p = 0)).card : ℝ) ≤
                C₀ * (N : ℝ) ^ ((2 ^ j₀ : ℝ) - (j₀ : ℝ) + ε) := by
            have hT_int_eq :
                (((Pj ×ˢ Pj).filter (fun p => m_xy p = 0)).card : ℝ) =
                  ∫ α in (0 : ℝ)..1, ‖T α‖ ^ (2 ^ j₀) := by
              have hint_Tj : IntervalIntegrable
                  (fun α : ℝ => ∑ p ∈ Pj ×ˢ Pj,
                    hlWaring_vmvE (α * ((∑ i : Fin m₀, (p.1 i : ℤ) ^ k - ∑ i : Fin m₀, (p.2 i : ℤ) ^ k : ℤ) : ℝ)))
                  MeasureTheory.volume 0 1 := by
                refine Continuous.intervalIntegrable ?_ 0 1
                refine continuous_finsetSum _ fun p _ => ?_
                exact hlWaring_continuous_vmvE.comp (continuous_id.mul continuous_const)
              have hre_T : ∀ α : ℝ, ‖T α‖ ^ (2 ^ j₀) =
                  (∑ p ∈ Pj ×ˢ Pj,
                    hlWaring_vmvE (α * ((∑ i : Fin m₀, (p.1 i : ℤ) ^ k - ∑ i : Fin m₀, (p.2 i : ℤ) ^ k : ℤ) : ℝ))).re := by
                intro α
                have hc := congrArg Complex.re (hT_pow α)
                simp only [Complex.ofReal_re] at hc
                rw [hc, Finset.sum_product]
              simp_rw [hre_T]
              rw [hlWaring_vmv_intervalIntegral_re hint_Tj]
              have hswap_α : (fun α : ℝ => ∑ p ∈ Pj ×ˢ Pj,
                  hlWaring_vmvE (α * ((∑ i : Fin m₀, (p.1 i : ℤ) ^ k - ∑ i : Fin m₀, (p.2 i : ℤ) ^ k : ℤ) : ℝ))) =
                  fun α : ℝ => ∑ p ∈ Pj ×ˢ Pj,
                    hlWaring_vmvE ((((∑ i : Fin m₀, (p.1 i : ℤ) ^ k - ∑ i : Fin m₀, (p.2 i : ℤ) ^ k : ℤ) : ℝ)) * α) := by
                ext α
                refine Finset.sum_congr rfl fun p _ => by rw [mul_comm]
              have hint_prod : ∀ p ∈ Pj ×ˢ Pj, IntervalIntegrable
                  (fun α : ℝ =>
                    hlWaring_vmvE ((((∑ i : Fin m₀, (p.1 i : ℤ) ^ k - ∑ i : Fin m₀, (p.2 i : ℤ) ^ k : ℤ) : ℝ)) * α))
                  MeasureTheory.volume 0 1 := fun p _ =>
                Continuous.intervalIntegrable
                  (hlWaring_continuous_vmvE.comp (continuous_const.mul continuous_id)) 0 1
              rw [hswap_α, intervalIntegral.integral_finsetSum hint_prod]
              simp_rw [hlWaring_intervalIntegral_vmvE_int, Complex.re_sum]
              rw [Finset.card_filter, Nat.cast_sum]
              refine Finset.sum_congr rfl fun p _ => ?_
              have hiff : ∑ i : Fin m₀, (p.1 i : ℤ) ^ k - ∑ i : Fin m₀, (p.2 i : ℤ) ^ k = 0 ↔
                  m_xy p = 0 := by
                dsimp only [m_xy]
                omega
              by_cases h1 : ∑ i : Fin m₀, (p.1 i : ℤ) ^ k - ∑ i : Fin m₀, (p.2 i : ℤ) ^ k = 0
              · simp [h1, hiff.mp h1]
              · simp [h1, show m_xy p ≠ 0 from fun h2 => h1 (hiff.mpr h2)]
            rw [hT_int_eq]
            exact hIH N
          have hnz_term : ∀ p ∈ (Pj ×ˢ Pj).filter (fun p => m_xy p ≠ 0),
              ∑ h ∈ Ij, ∑ n ∈ Finset.Icc (1 : ℤ) N,
                (if (Q h).eval n = m_xy p then (1 : ℝ) else 0) ≤
                C_nz_div * (N : ℝ) ^ ε := by
            intro p hp
            have hm_ne : m_xy p ≠ 0 := (Finset.mem_filter.mp hp).2
            have hp_mem : p ∈ Pj ×ˢ Pj := (Finset.mem_filter.mp hp).1
            have hm_nat_le : (m_xy p).natAbs ≤ m₀ * N ^ k := by
              have hp1 := Finset.mem_product.mp hp_mem
              have hb1 : ∀ g ∈ Pj, ∑ i : Fin m₀, (g i : ℤ) ^ k ≤ ((m₀ * N ^ k : ℕ) : ℤ) := by
                intro g hg
                simp only [Pj, Fintype.mem_piFinset, S_N, Finset.mem_Icc] at hg
                calc ∑ i : Fin m₀, (g i : ℤ) ^ k
                    ≤ ∑ _i : Fin m₀, (N : ℤ) ^ k := by
                        refine Finset.sum_le_sum fun i _ => ?_
                        exact pow_le_pow_left₀ (Nat.cast_nonneg _)
                          (by exact_mod_cast (hg i).2) k
                  _ = ((m₀ * N ^ k : ℕ) : ℤ) := by simp [mul_comm]
              have h01 : 0 ≤ ∑ i : Fin m₀, (p.1 i : ℤ) ^ k :=
                Finset.sum_nonneg fun i _ => pow_nonneg (Nat.cast_nonneg _) k
              have h02 : 0 ≤ ∑ i : Fin m₀, (p.2 i : ℤ) ^ k :=
                Finset.sum_nonneg fun i _ => pow_nonneg (Nat.cast_nonneg _) k
              have hbd1 := hb1 p.1 hp1.1
              have hbd2 := hb1 p.2 hp1.2
              have habs : |m_xy p| ≤ ((m₀ * N ^ k : ℕ) : ℤ) := by
                dsimp only [m_xy]
                rw [abs_le]
                constructor <;> linarith only [h01, h02, hbd1, hbd2]
              exact Int.ofNat_le.mp (Int.abs_eq_natAbs _ ▸ habs)
            have hm_nat_pos : 1 ≤ (m_xy p).natAbs := Int.natAbs_pos.mpr hm_ne
            have hdiv_rpow :
                ((m_xy p).natAbs.divisors.card : ℝ) ≤
                  Cδ * (2 : ℝ) ^ (((j₀ : ℝ) - 1) * δ) * (N : ℝ) ^ ((k : ℝ) * δ) := by
              have h1 := hdiv_bd (m_xy p).natAbs hm_nat_pos
              have h2 : ((m_xy p).natAbs : ℝ) ≤ (m₀ : ℝ) * (N : ℝ) ^ k := by
                exact_mod_cast hm_nat_le
              have hm₀_le : (m₀ : ℝ) ≤ (2 : ℝ) ^ ((j₀ : ℝ) - 1) := by
                dsimp only [m₀]
                push_cast
                rw [← Real.rpow_natCast (2 : ℝ) (j₀ - 1), Nat.cast_sub hj₀1, Nat.cast_one]
              have h3 : ((m_xy p).natAbs : ℝ) ^ δ ≤
                  ((2 : ℝ) ^ ((j₀ : ℝ) - 1) * (N : ℝ) ^ (k : ℝ)) ^ δ := by
                refine Real.rpow_le_rpow (Nat.cast_nonneg _) ?_ hδ_pos.le
                calc ((m_xy p).natAbs : ℝ) ≤ (m₀ : ℝ) * (N : ℝ) ^ k := h2
                  _ ≤ (2 : ℝ) ^ ((j₀ : ℝ) - 1) * (N : ℝ) ^ k :=
                      mul_le_mul_of_nonneg_right hm₀_le (by positivity)
                  _ = (2 : ℝ) ^ ((j₀ : ℝ) - 1) * (N : ℝ) ^ (k : ℝ) := by
                      rw [Real.rpow_natCast]
              have h4 : ((2 : ℝ) ^ ((j₀ : ℝ) - 1) * (N : ℝ) ^ (k : ℝ)) ^ δ =
                  (2 : ℝ) ^ (((j₀ : ℝ) - 1) * δ) * (N : ℝ) ^ ((k : ℝ) * δ) := by
                rw [Real.mul_rpow (by positivity) (by positivity),
                  ← Real.rpow_mul zero_le_two, ← Real.rpow_mul hNR.le]
              calc ((m_xy p).natAbs.divisors.card : ℝ) ≤ Cδ * ((m_xy p).natAbs : ℝ) ^ δ := h1
                _ ≤ Cδ * ((2 : ℝ) ^ (((j₀ : ℝ) - 1) * δ) * (N : ℝ) ^ ((k : ℝ) * δ)) :=
                    mul_le_mul_of_nonneg_left (h3.trans_eq h4) hCδ_pos.le
                _ = Cδ * (2 : ℝ) ^ (((j₀ : ℝ) - 1) * δ) * (N : ℝ) ^ ((k : ℝ) * δ) := by ring
            have hfilter_h :
                ∑ h ∈ Ij, ∑ n ∈ Finset.Icc (1 : ℤ) N,
                    (if (Q h).eval n = m_xy p then (1 : ℝ) else 0) =
                  ∑ h ∈ Ij.filter (fun h => (∏ i : Fin j₀, h i) ∣ m_xy p),
                    ∑ n ∈ Finset.Icc (1 : ℤ) N,
                      (if (Q h).eval n = m_xy p then (1 : ℝ) else 0) := by
              rw [Finset.sum_filter]
              refine Finset.sum_congr rfl fun h _ => ?_
              split_ifs with hdvd
              · rfl
              · refine Finset.sum_eq_zero fun n _ => ?_
                have hndvd := eval_prod_dvd_vmvPolyIter j₀ h (Polynomial.X ^ k) n
                have hne_eval : (Q h).eval n ≠ m_xy p := fun heq =>
                  hdvd (heq ▸ hndvd)
                simp [hne_eval]
            have hterm_n : ∀ h ∈ Ij.filter (fun h => (∏ i : Fin j₀, h i) ∣ m_xy p),
                ∑ n ∈ Finset.Icc (1 : ℤ) N, (if (Q h).eval n = m_xy p then (1 : ℝ) else 0) ≤
                  (k : ℝ) := by
              intro h hh
              have hprod_ne : (∏ i : Fin j₀, h i) ≠ 0 := by
                intro h0
                have h0dvd := (Finset.mem_filter.mp hh).2
                rw [h0] at h0dvd
                exact hm_ne (zero_dvd_iff.mp h0dvd)
              have hdeg_lc := @vmvPolyIter_X_pow_natDegree_and_leadingCoeff k j₀ hj₀k.le h hprod_ne
              let Qm := Q h - Polynomial.C (m_xy p)
              have hdeg_Qm : Qm.natDegree = (Q h).natDegree := by
                have hdeg1 : 1 ≤ (Q h).natDegree := by
                  dsimp only [Q]; rw [hdeg_lc.1]; omega
                refine Polynomial.natDegree_sub_eq_left_of_natDegree_lt ?_
                rw [Polynomial.natDegree_C]
                exact hdeg1
              have hQm_deg_pos : 0 < Qm.natDegree := by
                rw [hdeg_Qm]; dsimp only [Q]; rw [hdeg_lc.1]; omega
              have hQm_ne : Qm ≠ 0 := Polynomial.ne_zero_of_natDegree_gt hQm_deg_pos
              have hroots := vmv_card_roots_Icc_le hQm_ne N
              have hsum_card :
                  ∑ n ∈ Finset.Icc (1 : ℤ) N, (if (Q h).eval n = m_xy p then (1 : ℝ) else 0) =
                    (((Finset.Icc (1 : ℤ) N).filter (fun n => Qm.eval n = 0)).card : ℝ) := by
                rw [Finset.card_filter, Nat.cast_sum]
                refine Finset.sum_congr rfl fun n _ => ?_
                have hev : Qm.eval n = 0 ↔ (Q h).eval n = m_xy p := by
                  dsimp only [Qm]
                  simp [sub_eq_zero]
                split_ifs with h1 h2 h2
                · simp
                · exact False.elim (h2 (hev.mpr h1))
                · exact False.elim (h1 (hev.mp h2))
                · simp
              rw [hsum_card]
              have hdeg_le : Qm.natDegree ≤ k := by
                rw [hdeg_Qm]; dsimp only [Q]; rw [hdeg_lc.1]; exact Nat.sub_le k j₀
              exact_mod_cast hroots.trans hdeg_le
            have hcard_h :
                ((Ij.filter (fun h => (∏ i : Fin j₀, h i) ∣ m_xy p)).card : ℝ) ≤
                  (2 * Cδ * (2 : ℝ) ^ (((j₀ : ℝ) - 1) * δ)) ^ j₀ * (N : ℝ) ^ ε := by
              have hc := card_piFinset_int_divisors j₀ N hm_ne
              have hcR : ((Ij.filter (fun h => (∏ i : Fin j₀, h i) ∣ m_xy p)).card : ℝ) ≤
                  (2 * ((m_xy p).natAbs.divisors.card : ℝ)) ^ j₀ := by
                exact_mod_cast hc
              have hpow_le : (2 * ((m_xy p).natAbs.divisors.card : ℝ)) ^ j₀ ≤
                  (2 * (Cδ * (2 : ℝ) ^ (((j₀ : ℝ) - 1) * δ) * (N : ℝ) ^ ((k : ℝ) * δ))) ^ j₀ :=
                pow_le_pow_left₀ (by positivity)
                  (mul_le_mul_of_nonneg_left hdiv_rpow zero_le_two) j₀
              have hrpow_j₀ : ((N : ℝ) ^ ((k : ℝ) * δ)) ^ j₀ = (N : ℝ) ^ ε := by
                rw [← Real.rpow_natCast ((N : ℝ) ^ ((k : ℝ) * δ)) j₀, ← Real.rpow_mul hNR.le]
                congr 1
                dsimp only [δ]
                have hj0 : (j₀ : ℝ) ≠ 0 := by exact_mod_cast (by omega : j₀ ≠ 0)
                have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
                field_simp [hj0, hk0]
              calc ((Ij.filter (fun h => (∏ i : Fin j₀, h i) ∣ m_xy p)).card : ℝ)
                  ≤ (2 * ((m_xy p).natAbs.divisors.card : ℝ)) ^ j₀ := hcR
                _ ≤ (2 * (Cδ * (2 : ℝ) ^ (((j₀ : ℝ) - 1) * δ) * (N : ℝ) ^ ((k : ℝ) * δ))) ^ j₀ :=
                    hpow_le
                _ = (2 * Cδ * (2 : ℝ) ^ (((j₀ : ℝ) - 1) * δ)) ^ j₀ *
                      ((N : ℝ) ^ ((k : ℝ) * δ)) ^ j₀ := by rw [mul_pow]; ring
                _ = _ := by rw [hrpow_j₀]
            calc ∑ h ∈ Ij, ∑ n ∈ Finset.Icc (1 : ℤ) N,
                    (if (Q h).eval n = m_xy p then (1 : ℝ) else 0)
                = ∑ h ∈ Ij.filter (fun h => (∏ i : Fin j₀, h i) ∣ m_xy p),
                    ∑ n ∈ Finset.Icc (1 : ℤ) N,
                      (if (Q h).eval n = m_xy p then (1 : ℝ) else 0) := hfilter_h
              _ ≤ ∑ _h ∈ Ij.filter (fun h => (∏ i : Fin j₀, h i) ∣ m_xy p), (k : ℝ) :=
                  Finset.sum_le_sum hterm_n
              _ = ((Ij.filter (fun h => (∏ i : Fin j₀, h i) ∣ m_xy p)).card : ℝ) * (k : ℝ) := by
                  simp
              _ ≤ ((2 * Cδ * (2 : ℝ) ^ (((j₀ : ℝ) - 1) * δ)) ^ j₀ * (N : ℝ) ^ ε) * (k : ℝ) :=
                  mul_le_mul_of_nonneg_right hcard_h (Nat.cast_nonneg k)
              _ = C_nz_div * (N : ℝ) ^ ε := by dsimp only [C_nz_div]; ring
          have hPj_card : (((Pj ×ˢ Pj).filter (fun p => m_xy p ≠ 0)).card : ℝ) ≤ (N : ℝ) ^ (2 ^ j₀) := by
            have h1 : ((Pj ×ˢ Pj).filter (fun p => m_xy p ≠ 0)).card ≤ (Pj ×ˢ Pj).card :=
              Finset.card_filter_le _ _
            have h2 : (Pj ×ˢ Pj).card = S_N.card ^ (2 * m₀) := by
              rw [Finset.card_product]
              have hPj : Pj.card = S_N.card ^ m₀ := by
                dsimp only [Pj]
                rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
              rw [hPj, ← pow_add, ← two_mul]
            have hS : S_N.card = N := by
              dsimp only [S_N]
              rw [Nat.card_Icc]
              omega
            rw [hS, hm₀_eq] at h2
            exact_mod_cast h1.trans_eq h2
          have hsum_0_bound :
              (∑ _p ∈ (Pj ×ˢ Pj).filter (fun p => m_xy p = 0),
                  ∑ h ∈ Ij, ∑ n ∈ Finset.Icc (1 : ℤ) N,
                    if (Q h).eval n = 0 then (1 : ℝ) else 0) ≤
                C_zero * (N : ℝ) ^ ((2 ^ j₀ : ℝ) + ε) := by
            have h1 : ∑ _p ∈ (Pj ×ˢ Pj).filter (fun p => m_xy p = 0),
                  ∑ h ∈ Ij, ∑ n ∈ Finset.Icc (1 : ℤ) N,
                    (if (Q h).eval n = 0 then (1 : ℝ) else 0) =
                (((Pj ×ˢ Pj).filter (fun p => m_xy p = 0)).card : ℝ) *
                  ∑ h ∈ Ij, ∑ n ∈ Finset.Icc (1 : ℤ) N,
                    (if (Q h).eval n = 0 then (1 : ℝ) else 0) := by
              simp
            have hhn_nn : 0 ≤ ∑ h ∈ Ij, ∑ n ∈ Finset.Icc (1 : ℤ) N,
                (if (Q h).eval n = 0 then (1 : ℝ) else 0) :=
              Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
            have hprod := mul_le_mul hdiag_xy hdiag_hn hhn_nn (by positivity)
            have hexp : (N : ℝ) ^ ((2 ^ j₀ : ℝ) - (j₀ : ℝ) + ε) * (N : ℝ) ^ j₀ =
                (N : ℝ) ^ ((2 ^ j₀ : ℝ) + ε) := by
              rw [← Real.rpow_natCast (N : ℝ) j₀, ← Real.rpow_add hNR]
              congr 1
              ring
            calc _ = (((Pj ×ˢ Pj).filter (fun p => m_xy p = 0)).card : ℝ) *
                    ∑ h ∈ Ij, ∑ n ∈ Finset.Icc (1 : ℤ) N,
                      (if (Q h).eval n = 0 then (1 : ℝ) else 0) := h1
              _ ≤ (C₀ * (N : ℝ) ^ ((2 ^ j₀ : ℝ) - (j₀ : ℝ) + ε)) *
                    (((j₀ : ℝ) + (k : ℝ)) * (2 : ℝ) ^ j₀ * (N : ℝ) ^ j₀) := hprod
              _ = C_zero * ((N : ℝ) ^ ((2 ^ j₀ : ℝ) - (j₀ : ℝ) + ε) * (N : ℝ) ^ j₀) := by
                    dsimp only [C_zero]; ring
              _ = C_zero * (N : ℝ) ^ ((2 ^ j₀ : ℝ) + ε) := by rw [hexp]
          have hsum_nz_bound :
              (∑ p ∈ (Pj ×ˢ Pj).filter (fun p => m_xy p ≠ 0),
                  ∑ h ∈ Ij, ∑ n ∈ Finset.Icc (1 : ℤ) N,
                    if (Q h).eval n = m_xy p then (1 : ℝ) else 0) ≤
                C_nz_div * (N : ℝ) ^ ((2 ^ j₀ : ℝ) + ε) := by
            have h1 : ∑ p ∈ (Pj ×ˢ Pj).filter (fun p => m_xy p ≠ 0),
                  ∑ h ∈ Ij, ∑ n ∈ Finset.Icc (1 : ℤ) N,
                    (if (Q h).eval n = m_xy p then (1 : ℝ) else 0) ≤
                ∑ _p ∈ (Pj ×ˢ Pj).filter (fun p => m_xy p ≠ 0), C_nz_div * (N : ℝ) ^ ε :=
              Finset.sum_le_sum hnz_term
            have h2 : ∑ _p ∈ (Pj ×ˢ Pj).filter (fun p => m_xy p ≠ 0), C_nz_div * (N : ℝ) ^ ε =
                (((Pj ×ˢ Pj).filter (fun p => m_xy p ≠ 0)).card : ℝ) * (C_nz_div * (N : ℝ) ^ ε) := by
              simp
            have hexp : (N : ℝ) ^ (2 ^ j₀) * (N : ℝ) ^ ε = (N : ℝ) ^ ((2 ^ j₀ : ℝ) + ε) := by
              rw [← Real.rpow_natCast (N : ℝ) (2 ^ j₀), ← Real.rpow_add hNR]
              simp
            calc _ ≤ (((Pj ×ˢ Pj).filter (fun p => m_xy p ≠ 0)).card : ℝ) *
                    (C_nz_div * (N : ℝ) ^ ε) := h1.trans_eq h2
              _ ≤ (N : ℝ) ^ (2 ^ j₀) * (C_nz_div * (N : ℝ) ^ ε) :=
                  mul_le_mul_of_nonneg_right hPj_card (by positivity)
              _ = C_nz_div * ((N : ℝ) ^ (2 ^ j₀) * (N : ℝ) ^ ε) := by ring
              _ = C_nz_div * (N : ℝ) ^ ((2 ^ j₀ : ℝ) + ε) := by rw [hexp]
          have hF_tot :
              (∫ α in (0 : ℝ)..1, F_sum α).re ≤
                (C_zero + C_nz_div) * (N : ℝ) ^ ((2 ^ j₀ : ℝ) + ε) := by
            rw [hF_eval]
            have hsum := hswap.trans (add_le_add hsum_0_bound hsum_nz_bound)
            linarith only [hsum]
          have hpref_split :
              (2 * (N : ℝ)) ^ (2 ^ j₀ - j₀ - 1) =
                (2 : ℝ) ^ (2 ^ j₀ - j₀ - 1) * (N : ℝ) ^ (2 ^ j₀ - j₀ - 1) := by
            rw [mul_pow]
          have hexp_final :
              (N : ℝ) ^ (2 ^ j₀ - j₀ - 1) * (N : ℝ) ^ ((2 ^ j₀ : ℝ) + ε) =
                (N : ℝ) ^ ((2 ^ (j₀ + 1) : ℝ) - ((j₀ + 1 : ℕ) : ℝ) + ε) := by
            have hge1 : j₀ + 1 ≤ 2 ^ j₀ := hlWaring_vmv_succ_le_two_pow j₀
            rw [← Real.rpow_natCast (N : ℝ) (2 ^ j₀ - j₀ - 1), ← Real.rpow_add hNR]
            congr 1
            have hcast : ((2 ^ j₀ - j₀ - 1 : ℕ) : ℝ) = (2 ^ j₀ : ℝ) - (j₀ : ℝ) - 1 := by
              have hsub1 : 1 ≤ 2 ^ j₀ - j₀ := by omega
              rw [Nat.cast_sub hsub1, Nat.cast_sub (by omega : j₀ ≤ 2 ^ j₀)]
              simp
            rw [hcast]
            push_cast
            rw [pow_succ']
            ring
          calc ∫ α in (0 : ℝ)..1, ‖T α‖ ^ (2 ^ (j₀ + 1))
              ≤ (2 * (N : ℝ)) ^ (2 ^ j₀ - j₀ - 1) * (∫ α in (0 : ℝ)..1, F_sum α).re := hint_mono
            _ ≤ (2 * (N : ℝ)) ^ (2 ^ j₀ - j₀ - 1) *
                  ((C_zero + C_nz_div) * (N : ℝ) ^ ((2 ^ j₀ : ℝ) + ε)) :=
                mul_le_mul_of_nonneg_left hF_tot (by positivity)
            _ = (2 : ℝ) ^ (2 ^ j₀ - j₀ - 1) * (C_zero + C_nz_div) *
                  ((N : ℝ) ^ (2 ^ j₀ - j₀ - 1) * (N : ℝ) ^ ((2 ^ j₀ : ℝ) + ε)) := by
                rw [hpref_split]; ring
            _ = C * (N : ℝ) ^ ((2 ^ (j₀ + 1) : ℝ) - ((j₀ + 1 : ℕ) : ℝ) + ε) := by
                rw [hexp_final]

/-- Hua's lemma: for any degree `k ≥ 1` and `ε > 0`, there exists `C > 0` (independent of `N`)
such that `∫ α in (0 : ℝ)..1, ‖∑ n ∈ Finset.Icc 1 N, exp (2πi α n^k)‖^(2^k) ≤ C * N^(2^k - k + ε)`. -/
theorem hua_lemma (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ,
      ∫ α in (0 : ℝ)..1,
        ‖∑ n ∈ Finset.Icc 1 N, Complex.exp (2 * Real.pi * (α * (n : ℝ) ^ k) * Complex.I)‖ ^
          (2 ^ k) ≤
        C * (N : ℝ) ^ ((2 ^ k : ℝ) - (k : ℝ) + ε) := by
  by_cases hk0 : k = 0
  · subst hk0
    refine ⟨1, zero_lt_one, fun N => ?_⟩
    by_cases hN0 : N = 0
    · subst hN0
      simp only [Nat.cast_zero, Finset.Icc_eq_empty_of_lt (by norm_num : 0 < 1),
        Finset.sum_empty, norm_zero]
      rw [zero_pow (by norm_num)]
      simp only [intervalIntegral.integral_zero, mul_nonneg_iff_of_pos_left zero_lt_one]
      exact Real.rpow_nonneg le_rfl _
    · have hN1 : 1 ≤ N := Nat.one_le_iff_ne_zero.mpr hN0
      have hN1R : (1 : ℝ) ≤ N := by exact_mod_cast hN1
      have hbd : ∀ α : ℝ,
          ‖∑ n ∈ Finset.Icc 1 N, Complex.exp (2 * Real.pi * (α * (n : ℝ) ^ 0) * Complex.I)‖ ^
              (2 ^ 0) ≤ (N : ℝ) := by
        intro α
        simp only [pow_zero, pow_one, mul_one]
        calc ‖∑ _n ∈ Finset.Icc 1 N, Complex.exp (2 * Real.pi * α * Complex.I)‖
            ≤ ∑ _n ∈ Finset.Icc 1 N, ‖Complex.exp (2 * Real.pi * α * Complex.I)‖ :=
                norm_sum_le _ _
          _ = ∑ _n ∈ Finset.Icc 1 N, (1 : ℝ) := by
              refine Finset.sum_congr rfl fun _ _ => ?_
              exact hlWaring_norm_vmvE α
          _ = (N : ℝ) := by simp [Nat.card_Icc]
      calc ∫ α in (0 : ℝ)..1,
              ‖∑ n ∈ Finset.Icc 1 N, Complex.exp (2 * Real.pi * (α * (n : ℝ) ^ 0) * Complex.I)‖ ^
                (2 ^ 0)
          ≤ ∫ _α in (0 : ℝ)..1, (N : ℝ) := by
              refine intervalIntegral.integral_mono_on zero_le_one ?_ intervalIntegrable_const
                fun α _ => hbd α
              refine Continuous.intervalIntegrable ?_ 0 1
              refine (continuous_norm.comp (continuous_finsetSum (Finset.Icc 1 N) fun n _ => ?_)).pow _
              exact Complex.continuous_exp.comp
                (((continuous_const.mul (continuous_ofReal.mul continuous_const)).mul
                  continuous_const))
        _ = (N : ℝ) := by simp
        _ = (N : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ 1 * (N : ℝ) ^ ((2 ^ 0 : ℝ) - (0 : ℕ) + ε) := by
            rw [one_mul]
            exact Real.rpow_le_rpow_of_exponent_le hN1R (by norm_num; linarith [hε])
  · exact hua_lemma_step (Nat.one_le_iff_ne_zero.mpr hk0) (Nat.one_le_iff_ne_zero.mpr hk0)
      le_rfl hε


end AnalyticNumberTheory.ExponentialSums
