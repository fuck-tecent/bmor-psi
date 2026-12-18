import Conjectures.Goldbach.SieveParity2bShiftedPrimeWindow.Dyadic

/-
Adapted under Apache-2.0 from caciniep (CacinieP), CGandGameEngineLearner/goldbach-proofs.
lean/Conjectures/SieveParity/FordDivisorParityGrhClosure.lean
Commit bd297fbee6b2212a0535985d0d03c57621402c22.
Changes include splitting out the required lemmas into a new namespace for the window problem.
-/

open scoped BigOperators Classical

namespace ShiftedPrimeWindow

/- Classify subboxes by their corner products. Use the bilinear estimate
on interior boxes and the boundary count on the boxes that meet the cutoff. -/
open Classical in
set_option maxHeartbeats 4000000 in
lemma large_dyadic_box_bound_gen {k_div H X M N₀ lo_M hi_M lo_N hi_N K_sub : ℕ} {C_β B_int : ℝ}
    (hkd : 1 ≤ k_div) (hH : 4 ≤ H) (hXH : X ≤ H) (hK : 1 ≤ K_sub) (hKM : K_sub ≤ M) (hKN : K_sub ≤ N₀)
    (hMlo : M ≤ lo_M) (hMhi : hi_M ≤ 2 * M)
    (hNlo : N₀ ≤ lo_N) (hNhi : hi_N ≤ 2 * N₀)
    (hBint : 0 ≤ B_int)
    {P_m : ℕ → Prop} {P_u : ℕ → Prop} {b f_u : ℕ → ℝ}
    (hb : ∀ r, |b r| ≤ (Real.log (H : ℝ)) ^ C_β) (hf_u : ∀ u, |f_u u| ≤ (tauK k_div u : ℝ))
    (hint : ∀ M₁ M₂ N₁ N₂ : ℕ,
      M ≤ M₁ → M₁ < M₂ → M₂ ≤ 2 * M →
      N₀ ≤ N₁ → N₁ < N₂ → N₂ ≤ 2 * N₀ →
      M₂ * N₂ < H →
      |∑ m ∈ (Finset.Ioc M₁ M₂).filter P_m,
        ∑ n ∈ Finset.Ioc N₁ N₂,
          if P_u (H - m * n) then (ArithmeticFunction.moebius m : ℝ) * b n * f_u (H - m * n) else 0| ≤
        B_int) :
    let L := Real.log (H : ℝ)
    |∑ m ∈ (Finset.Ioc lo_M hi_M).filter P_m,
      ∑ n ∈ (Finset.Ioc lo_N hi_N).filter (fun n => m * n < X ∧ P_u (H - m * n)),
        (ArithmeticFunction.moebius m : ℝ) * b n * f_u (H - m * n)| ≤
      (K_sub : ℝ) ^ 2 * B_int +
        5 * L ^ C_β * (H : ℝ) * (L + 1) ^ (k_div ^ 4 + 4) / Real.sqrt (K_sub : ℝ) := by
  classical
  intro L
  have hHpos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast (by omega : 0 < H)
  have hL1 : (1 : ℝ) < L := one_lt_log_of_four_le hH
  have hLpos : 0 < L := by linarith
  have hKpos : (0 : ℝ) < (K_sub : ℝ) := by exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one hK
  by_cases hnonempty : lo_M ≤ hi_M ∧ lo_N ≤ hi_N
  · rcases hnonempty with ⟨hlohi_M, hlohi_N⟩
    let step_M := M / K_sub + 1
    let step_N := N₀ / K_sub + 1
    let M₁ := fun i : ℕ => min hi_M (lo_M + i * step_M)
    let M₂ := fun i : ℕ => min hi_M (lo_M + (i + 1) * step_M)
    let N₁ := fun j : ℕ => min hi_N (lo_N + j * step_N)
    let N₂ := fun j : ℕ => min hi_N (lo_N + (j + 1) * step_N)
    let term := fun m n : ℕ =>
      if P_m m ∧ m * n < X ∧ P_u (H - m * n) then
        (ArithmeticFunction.moebius m : ℝ) * b n * f_u (H - m * n)
      else 0
    let boxSum := fun ij : ℕ × ℕ =>
      ∑ m ∈ Finset.Ioc (M₁ ij.1) (M₂ ij.1), ∑ n ∈ Finset.Ioc (N₁ ij.2) (N₂ ij.2), term m n
    have hrewrite :
        ∑ m ∈ (Finset.Ioc lo_M hi_M).filter P_m,
          ∑ n ∈ (Finset.Ioc lo_N hi_N).filter (fun n => m * n < X ∧ P_u (H - m * n)),
            (ArithmeticFunction.moebius m : ℝ) * b n * f_u (H - m * n) =
        ∑ ij ∈ Finset.range K_sub ×ˢ Finset.range K_sub, boxSum ij := by
      have h1 :
          ∑ m ∈ (Finset.Ioc lo_M hi_M).filter P_m,
            ∑ n ∈ (Finset.Ioc lo_N hi_N).filter (fun n => m * n < X ∧ P_u (H - m * n)),
              (ArithmeticFunction.moebius m : ℝ) * b n * f_u (H - m * n) =
          ∑ m ∈ Finset.Ioc lo_M hi_M, ∑ n ∈ Finset.Ioc lo_N hi_N, term m n := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun m _ => ?_
        split_ifs with hPm
        · rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun n _ => by simp [term, hPm]
        · symm; exact Finset.sum_eq_zero fun n _ => by simp [term, hPm]
      rw [h1, subbox_partition_Ioc hK hMlo hlohi_M hMhi, Finset.sum_product]
      refine Finset.sum_congr rfl fun i _ => ?_
      have h2 : ∀ m ∈ Finset.Ioc (M₁ i) (M₂ i),
          ∑ n ∈ Finset.Ioc lo_N hi_N, term m n =
          ∑ j ∈ Finset.range K_sub, ∑ n ∈ Finset.Ioc (N₁ j) (N₂ j), term m n := fun m _ =>
        subbox_partition_Ioc hK hNlo hlohi_N hNhi (term m)
      rw [Finset.sum_congr rfl h2, Finset.sum_comm]
    let isInt : ℕ × ℕ → Prop := fun ij => M₁ ij.1 < M₂ ij.1 ∧ N₁ ij.2 < N₂ ij.2 ∧ M₂ ij.1 * N₂ ij.2 < X
    let isBnd : ℕ × ℕ → Prop := fun ij =>
      M₁ ij.1 < M₂ ij.1 ∧ N₁ ij.2 < N₂ ij.2 ∧ M₁ ij.1 * N₁ ij.2 < X ∧ X ≤ M₂ ij.1 * N₂ ij.2
    let IntBoxes := (Finset.range K_sub ×ˢ Finset.range K_sub).filter isInt
    let BndBoxes := (Finset.range K_sub ×ˢ Finset.range K_sub).filter isBnd
    have hsplit : ∑ ij ∈ Finset.range K_sub ×ˢ Finset.range K_sub, boxSum ij =
        (∑ ij ∈ IntBoxes, boxSum ij) + (∑ ij ∈ BndBoxes, boxSum ij) := by
      have hdisjIB : Disjoint IntBoxes BndBoxes := by
        rw [Finset.disjoint_left]
        intro ij h1 h2
        have hlt := (Finset.mem_filter.mp h1).2.2.2
        have hge := (Finset.mem_filter.mp h2).2.2.2.2
        omega
      rw [← Finset.sum_union hdisjIB]
      symm
      refine Finset.sum_subset (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)) ?_
      intro ij hij hnot
      rw [Finset.mem_union, not_or] at hnot
      by_cases hMne : M₁ ij.1 < M₂ ij.1
      · by_cases hNne : N₁ ij.2 < N₂ ij.2
        · by_cases hltX : M₂ ij.1 * N₂ ij.2 < X
          · exact absurd (Finset.mem_filter.mpr ⟨hij, hMne, hNne, hltX⟩) hnot.1
          · by_cases hloX : M₁ ij.1 * N₁ ij.2 < X
            · exact absurd (Finset.mem_filter.mpr ⟨hij, hMne, hNne, hloX, Nat.le_of_not_lt hltX⟩) hnot.2
            · refine Finset.sum_eq_zero fun m hm => Finset.sum_eq_zero fun n hn => ?_
              have hmgt : M₁ ij.1 < m := (Finset.mem_Ioc.mp hm).1
              have hngt : N₁ ij.2 < n := (Finset.mem_Ioc.mp hn).1
              have hge : X ≤ m * n := le_trans (Nat.le_of_not_lt hloX) (Nat.mul_le_mul hmgt.le hngt.le)
              have hnotlt : ¬ m * n < X := by omega
              simp [term, hnotlt]
        · have hemp : Finset.Ioc (N₁ ij.2) (N₂ ij.2) = ∅ := Finset.Ioc_eq_empty (by omega)
          simp [boxSum, hemp]
      · have hemp : Finset.Ioc (M₁ ij.1) (M₂ ij.1) = ∅ := Finset.Ioc_eq_empty (by omega)
        simp [boxSum, hemp]
    have hint_bd : |∑ ij ∈ IntBoxes, boxSum ij| ≤ (K_sub : ℝ) ^ 2 * B_int := by
      have hcard_le : (IntBoxes.card : ℝ) ≤ (K_sub : ℝ) ^ 2 := by
        have h1 : IntBoxes.card ≤ (Finset.range K_sub ×ˢ Finset.range K_sub).card :=
          Finset.card_le_card (Finset.filter_subset _ _)
        rw [Finset.card_product, Finset.card_range] at h1
        have h2 : (IntBoxes.card : ℝ) ≤ ((K_sub * K_sub : ℕ) : ℝ) := by exact_mod_cast h1
        push_cast at h2; linarith [sq (K_sub : ℝ)]
      calc |∑ ij ∈ IntBoxes, boxSum ij|
          ≤ ∑ ij ∈ IntBoxes, |boxSum ij| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _ij ∈ IntBoxes, B_int := by
            refine Finset.sum_le_sum fun ij hij => ?_
            rcases (Finset.mem_filter.mp hij).2 with ⟨hMne, hNne, hM2N2X⟩
            have hMM1 : M ≤ M₁ ij.1 := le_trans hMlo (le_min hlohi_M (Nat.le_add_right _ _))
            have hM2_le : M₂ ij.1 ≤ 2 * M := le_trans (min_le_left _ _) hMhi
            have hNN1 : N₀ ≤ N₁ ij.2 := le_trans hNlo (le_min hlohi_N (Nat.le_add_right _ _))
            have hN2_le : N₂ ij.2 ≤ 2 * N₀ := le_trans (min_le_left _ _) hNhi
            have hM2N2H : M₂ ij.1 * N₂ ij.2 < H := lt_of_lt_of_le hM2N2X hXH
            have heq : boxSum ij =
                ∑ m ∈ (Finset.Ioc (M₁ ij.1) (M₂ ij.1)).filter P_m, ∑ n ∈ Finset.Ioc (N₁ ij.2) (N₂ ij.2),
                  if P_u (H - m * n) then (ArithmeticFunction.moebius m : ℝ) * b n * f_u (H - m * n) else 0 := by
              simp only [boxSum]
              rw [Finset.sum_filter]
              refine Finset.sum_congr rfl fun m hm => ?_
              have hm_le : m ≤ M₂ ij.1 := (Finset.mem_Ioc.mp hm).2
              split_ifs with hPm
              · refine Finset.sum_congr rfl fun n hn => ?_
                have hn_le : n ≤ N₂ ij.2 := (Finset.mem_Ioc.mp hn).2
                have hmn_lt : m * n < X := lt_of_le_of_lt (Nat.mul_le_mul hm_le hn_le) hM2N2X
                simp [term, hPm, hmn_lt]
              · exact Finset.sum_eq_zero fun n _ => by simp [term, hPm]
            rw [heq]
            exact hint (M₁ ij.1) (M₂ ij.1) (N₁ ij.2) (N₂ ij.2) hMM1 hMne hM2_le hNN1 hNne hN2_le hM2N2H
        _ = (IntBoxes.card : ℝ) * B_int := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (K_sub : ℝ) ^ 2 * B_int := mul_le_mul_of_nonneg_right hcard_le hBint
    have hbnd_bd : |∑ ij ∈ BndBoxes, boxSum ij| ≤
        5 * L ^ C_β * (H : ℝ) * (L + 1) ^ (k_div ^ 4 + 4) / Real.sqrt (K_sub : ℝ) := by
      let rect : ℕ × ℕ → Finset (ℕ × ℕ) := fun ij =>
        Finset.Ioc (M₁ ij.1) (M₂ ij.1) ×ˢ Finset.Ioc (N₁ ij.2) (N₂ ij.2)
      have hdisj_rect : Set.PairwiseDisjoint (BndBoxes : Set (ℕ × ℕ)) rect := by
        intro ij₁ _ ij₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro mn h1 h2
        rcases Finset.mem_product.mp h1 with ⟨hm1, hn1⟩
        rcases Finset.mem_product.mp h2 with ⟨hm2, hn2⟩
        rcases Finset.mem_Ioc.mp hm1 with ⟨hm1lo, hm1hi⟩
        rcases Finset.mem_Ioc.mp hm2 with ⟨hm2lo, hm2hi⟩
        rcases Finset.mem_Ioc.mp hn1 with ⟨hn1lo, hn1hi⟩
        rcases Finset.mem_Ioc.mp hn2 with ⟨hn2lo, hn2hi⟩
        by_cases hfst : ij₁.1 = ij₂.1
        · have hsnd : ij₁.2 ≠ ij₂.2 := fun h => hne (Prod.ext hfst h)
          rcases lt_or_gt_of_ne hsnd with hlt | hgt
          · have hle : lo_N + (ij₁.2 + 1) * step_N ≤ lo_N + ij₂.2 * step_N :=
              Nat.add_le_add_left (Nat.mul_le_mul_right step_N hlt) lo_N
            have : N₂ ij₁.2 ≤ N₁ ij₂.2 := min_le_min_left hi_N hle
            omega
          · have hle : lo_N + (ij₂.2 + 1) * step_N ≤ lo_N + ij₁.2 * step_N :=
              Nat.add_le_add_left (Nat.mul_le_mul_right step_N hgt) lo_N
            have : N₂ ij₂.2 ≤ N₁ ij₁.2 := min_le_min_left hi_N hle
            omega
        · rcases lt_or_gt_of_ne hfst with hlt | hgt
          · have hle : lo_M + (ij₁.1 + 1) * step_M ≤ lo_M + ij₂.1 * step_M :=
              Nat.add_le_add_left (Nat.mul_le_mul_right step_M hlt) lo_M
            have : M₂ ij₁.1 ≤ M₁ ij₂.1 := min_le_min_left hi_M hle
            omega
          · have hle : lo_M + (ij₂.1 + 1) * step_M ≤ lo_M + ij₁.1 * step_M :=
              Nat.add_le_add_left (Nat.mul_le_mul_right step_M hgt) lo_M
            have : M₂ ij₂.1 ≤ M₁ ij₁.1 := min_le_min_left hi_M hle
            omega
      let BndPairs := (BndBoxes.biUnion rect).filter (fun mn => mn.1 * mn.2 < X)
      have htri_bnd : |∑ ij ∈ BndBoxes, boxSum ij| ≤
          L ^ C_β * ∑ mn ∈ BndPairs, (tauK k_div (H - mn.1 * mn.2) : ℝ) := by
        calc |∑ ij ∈ BndBoxes, boxSum ij|
            ≤ ∑ ij ∈ BndBoxes, ∑ mn ∈ rect ij, |term mn.1 mn.2| := by
              refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun ij _ => ?_)
              simp only [boxSum, rect, Finset.sum_product]
              exact (Finset.abs_sum_le_sum_abs _ _).trans
                (Finset.sum_le_sum fun _ _ => Finset.abs_sum_le_sum_abs _ _)
          _ = ∑ mn ∈ BndBoxes.biUnion rect, |term mn.1 mn.2| := (Finset.sum_biUnion hdisj_rect).symm
          _ = ∑ mn ∈ BndPairs, |term mn.1 mn.2| := by
              symm
              refine Finset.sum_subset (Finset.filter_subset _ _) fun mn _ hnot => ?_
              have hnotlt : ¬ mn.1 * mn.2 < X := fun hlt =>
                hnot (Finset.mem_filter.mpr ⟨by assumption, hlt⟩)
              simp [term, hnotlt]
          _ ≤ ∑ mn ∈ BndPairs, L ^ C_β * (tauK k_div (H - mn.1 * mn.2) : ℝ) := by
              refine Finset.sum_le_sum fun mn _ => ?_
              simp only [term]
              split_ifs
              · rw [abs_mul, abs_mul]
                have h12 : |(ArithmeticFunction.moebius mn.1 : ℝ)| * |b mn.2| ≤ 1 * L ^ C_β :=
                  mul_le_mul (abs_moebius_real_le_one mn.1) (hb mn.2) (abs_nonneg _) zero_le_one
                calc |(ArithmeticFunction.moebius mn.1 : ℝ)| * |b mn.2| *
                      |f_u (H - mn.1 * mn.2)|
                    ≤ (1 * L ^ C_β) * (tauK k_div (H - mn.1 * mn.2) : ℝ) :=
                      mul_le_mul h12 (hf_u _) (abs_nonneg _) (by positivity)
                  _ = L ^ C_β * (tauK k_div (H - mn.1 * mn.2) : ℝ) := by ring
              · simp; positivity
          _ = L ^ C_β * ∑ mn ∈ BndPairs, (tauK k_div (H - mn.1 * mn.2) : ℝ) := (Finset.mul_sum _ _ _).symm
      have hBndBoxes_card : BndBoxes.card ≤ 5 * K_sub := by
        have hfib : BndBoxes.card = ∑ i ∈ Finset.range K_sub,
            ((Finset.range K_sub).filter (fun j => isBnd (i, j))).card := by
          have h1 : BndBoxes.card = ∑ ij ∈ BndBoxes, (1 : ℕ) := by simp
          rw [h1]
          simp only [BndBoxes, Finset.sum_filter, Finset.sum_product]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
        rw [hfib]
        calc ∑ i ∈ Finset.range K_sub, ((Finset.range K_sub).filter (fun j => isBnd (i, j))).card
            ≤ ∑ _i ∈ Finset.range K_sub, 5 := by
              refine Finset.sum_le_sum fun i _ => ?_
              by_cases hMne : M₁ i < M₂ i
              · have hMM1 : M ≤ M₁ i := le_trans hMlo (le_min hlohi_M (Nat.le_add_right _ _))
                have hMdiff : M₂ i - M₁ i ≤ M / K_sub + 1 := by
                  have h1 : M₁ i = lo_M + i * step_M := by
                    have hlt : M₁ i < hi_M := lt_of_lt_of_le hMne (min_le_left _ _)
                    exact min_eq_right (by
                      by_contra h
                      have : M₁ i = hi_M := min_eq_left (le_of_not_ge h)
                      omega)
                  have h2 : M₂ i ≤ lo_M + (i + 1) * step_M := min_le_right _ _
                  have : lo_M + (i + 1) * step_M - (lo_M + i * step_M) = step_M := by
                    have : (i + 1) * step_M = i * step_M + step_M := by ring
                    omega
                  omega
                have hsub : (Finset.range K_sub).filter (fun j => isBnd (i, j)) ⊆
                    (Finset.range K_sub).filter (fun j => N₁ j < N₂ j ∧ M₁ i * N₁ j < X ∧ X ≤ M₂ i * N₂ j) := by
                  intro j hj
                  rcases Finset.mem_filter.mp hj with ⟨hjr, _, hNne, hlo, hhi⟩
                  exact Finset.mem_filter.mpr ⟨hjr, hNne, hlo, hhi⟩
                exact le_trans (Finset.card_le_card hsub)
                  (boundary_box_count_le hK hKM hMM1 hMne.le hMdiff hNhi)
              · have hemp : (Finset.range K_sub).filter (fun j => isBnd (i, j)) = ∅ := by
                  ext j; simp [isBnd, hMne]
                rw [hemp, Finset.card_empty]; omega
          _ = 5 * K_sub := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul, mul_comm]
      have hBndPairs_card : (BndPairs.card : ℝ) ≤ 20 * (H : ℝ) / (K_sub : ℝ) := by
        have h1 : BndPairs.card ≤ ∑ ij ∈ BndBoxes, (rect ij).card := by
          calc BndPairs.card ≤ (BndBoxes.biUnion rect).card := Finset.card_le_card (Finset.filter_subset _ _)
            _ = ∑ ij ∈ BndBoxes, (rect ij).card := Finset.card_biUnion hdisj_rect
        have hper_rect : ∀ ij ∈ BndBoxes, ((rect ij).card : ℝ) ≤ 4 * (H : ℝ) / (K_sub : ℝ) ^ 2 := by
          intro ij hij
          rcases (Finset.mem_filter.mp hij).2 with ⟨hMne, hNne, hloX, _⟩
          have hMM1 : M ≤ M₁ ij.1 := le_trans hMlo (le_min hlohi_M (Nat.le_add_right _ _))
          have hNN1 : N₀ ≤ N₁ ij.2 := le_trans hNlo (le_min hlohi_N (Nat.le_add_right _ _))
          have hMdiff : M₂ ij.1 - M₁ ij.1 ≤ M / K_sub + 1 := by
            have h1 : M₁ ij.1 = lo_M + ij.1 * step_M := by
              have hlt : M₁ ij.1 < hi_M := lt_of_lt_of_le hMne (min_le_left _ _)
              exact min_eq_right (by by_contra h; have : M₁ ij.1 = hi_M := min_eq_left (le_of_not_ge h); omega)
            have h2 : M₂ ij.1 ≤ lo_M + (ij.1 + 1) * step_M := min_le_right _ _
            have : lo_M + (ij.1 + 1) * step_M - (lo_M + ij.1 * step_M) = step_M := by
              have : (ij.1 + 1) * step_M = ij.1 * step_M + step_M := by ring
              omega
            omega
          have hNdiff : N₂ ij.2 - N₁ ij.2 ≤ N₀ / K_sub + 1 := by
            have h1 : N₁ ij.2 = lo_N + ij.2 * step_N := by
              have hlt : N₁ ij.2 < hi_N := lt_of_lt_of_le hNne (min_le_left _ _)
              exact min_eq_right (by by_contra h; have : N₁ ij.2 = hi_N := min_eq_left (le_of_not_ge h); omega)
            have h2 : N₂ ij.2 ≤ lo_N + (ij.2 + 1) * step_N := min_le_right _ _
            have : lo_N + (ij.2 + 1) * step_N - (lo_N + ij.2 * step_N) = step_N := by
              have : (ij.2 + 1) * step_N = ij.2 * step_N + step_N := by ring
              omega
            omega
          have hcard_M : ((Finset.Ioc (M₁ ij.1) (M₂ ij.1)).card : ℝ) ≤ 2 * (M : ℝ) / (K_sub : ℝ) := by
            rw [Nat.card_Ioc]
            have h1 : ((M₂ ij.1 - M₁ ij.1 : ℕ) : ℝ) ≤ ((M / K_sub + 1 : ℕ) : ℝ) := by exact_mod_cast hMdiff
            have h2 : ((M / K_sub : ℕ) : ℝ) ≤ (M : ℝ) / (K_sub : ℝ) := Nat.cast_div_le
            have h3 : (1 : ℝ) ≤ (M : ℝ) / (K_sub : ℝ) := by rw [one_le_div hKpos]; exact_mod_cast hKM
            push_cast at h1; linarith [show 2 * (M : ℝ) / (K_sub : ℝ) = (M : ℝ) / (K_sub : ℝ) + (M : ℝ) / (K_sub : ℝ) by ring]
          have hcard_N : ((Finset.Ioc (N₁ ij.2) (N₂ ij.2)).card : ℝ) ≤ 2 * (N₀ : ℝ) / (K_sub : ℝ) := by
            rw [Nat.card_Ioc]
            have h1 : ((N₂ ij.2 - N₁ ij.2 : ℕ) : ℝ) ≤ ((N₀ / K_sub + 1 : ℕ) : ℝ) := by exact_mod_cast hNdiff
            have h2 : ((N₀ / K_sub : ℕ) : ℝ) ≤ (N₀ : ℝ) / (K_sub : ℝ) := Nat.cast_div_le
            have h3 : (1 : ℝ) ≤ (N₀ : ℝ) / (K_sub : ℝ) := by rw [one_le_div hKpos]; exact_mod_cast hKN
            push_cast at h1; linarith [show 2 * (N₀ : ℝ) / (K_sub : ℝ) = (N₀ : ℝ) / (K_sub : ℝ) + (N₀ : ℝ) / (K_sub : ℝ) by ring]
          have hMN_le_H : (M : ℝ) * (N₀ : ℝ) ≤ (H : ℝ) := by
            exact_mod_cast le_trans (Nat.mul_le_mul hMM1 hNN1) (le_trans hloX.le hXH)
          rw [Finset.card_product, Nat.cast_mul]
          calc ((Finset.Ioc (M₁ ij.1) (M₂ ij.1)).card : ℝ) * ((Finset.Ioc (N₁ ij.2) (N₂ ij.2)).card : ℝ)
              ≤ (2 * (M : ℝ) / (K_sub : ℝ)) * (2 * (N₀ : ℝ) / (K_sub : ℝ)) :=
                mul_le_mul hcard_M hcard_N (by positivity) (by positivity)
            _ = 4 * ((M : ℝ) * (N₀ : ℝ)) / (K_sub : ℝ) ^ 2 := by ring
            _ ≤ 4 * (H : ℝ) / (K_sub : ℝ) ^ 2 := div_le_div_of_nonneg_right (by linarith) (by positivity)
        have h1R : (BndPairs.card : ℝ) ≤ ∑ ij ∈ BndBoxes, ((rect ij).card : ℝ) := by exact_mod_cast h1
        have hBndR : (BndBoxes.card : ℝ) ≤ 5 * (K_sub : ℝ) := by exact_mod_cast hBndBoxes_card
        calc (BndPairs.card : ℝ)
            ≤ ∑ ij ∈ BndBoxes, ((rect ij).card : ℝ) := h1R
          _ ≤ ∑ _ij ∈ BndBoxes, (4 * (H : ℝ) / (K_sub : ℝ) ^ 2) := Finset.sum_le_sum hper_rect
          _ = (BndBoxes.card : ℝ) * (4 * (H : ℝ) / (K_sub : ℝ) ^ 2) := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (5 * (K_sub : ℝ)) * (4 * (H : ℝ) / (K_sub : ℝ) ^ 2) :=
              mul_le_mul_of_nonneg_right hBndR (by positivity)
          _ = 20 * (H : ℝ) / (K_sub : ℝ) := by
              have hKne : (K_sub : ℝ) ≠ 0 := hKpos.ne'
              field_simp [hKne]; ring
      have hBnd_ok : ∀ mn ∈ BndPairs, 1 ≤ mn.1 ∧ 1 ≤ mn.2 ∧ mn.1 * mn.2 < H := by
        intro mn hmn
        rcases Finset.mem_filter.mp hmn with ⟨hmem, hltX⟩
        rcases Finset.mem_biUnion.mp hmem with ⟨ij, _, hrect⟩
        rcases Finset.mem_product.mp hrect with ⟨hm, hn⟩
        have hm1 : 1 ≤ mn.1 := by have := (Finset.mem_Ioc.mp hm).1; omega
        have hn1 : 1 ≤ mn.2 := by have := (Finset.mem_Ioc.mp hn).1; omega
        exact ⟨hm1, hn1, lt_of_lt_of_le hltX hXH⟩
      have hsum := sum_pairs_tauK_le_sqrt_card hkd hH BndPairs hBnd_ok
      have hsqrt_bd : Real.sqrt (BndPairs.card : ℝ) * Real.sqrt (H : ℝ) ≤
          5 * (H : ℝ) / Real.sqrt (K_sub : ℝ) := by
        have h1 : Real.sqrt (BndPairs.card : ℝ) ≤ Real.sqrt (20 * (H : ℝ) / (K_sub : ℝ)) :=
          Real.sqrt_le_sqrt hBndPairs_card
        have h2 : Real.sqrt (20 * (H : ℝ) / (K_sub : ℝ)) * Real.sqrt (H : ℝ) =
            Real.sqrt 20 * (H : ℝ) / Real.sqrt (K_sub : ℝ) := by
          rw [Real.sqrt_div (by positivity), Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 20), div_mul_eq_mul_div]
          have hHsq : Real.sqrt (H : ℝ) * Real.sqrt (H : ℝ) = (H : ℝ) := Real.mul_self_sqrt hHpos.le
          calc Real.sqrt 20 * Real.sqrt (H : ℝ) * Real.sqrt (H : ℝ) / Real.sqrt (K_sub : ℝ)
              = Real.sqrt 20 * (Real.sqrt (H : ℝ) * Real.sqrt (H : ℝ)) / Real.sqrt (K_sub : ℝ) := by ring
            _ = Real.sqrt 20 * (H : ℝ) / Real.sqrt (K_sub : ℝ) := by rw [hHsq]
        have hsqrt20 : Real.sqrt 20 ≤ 5 := by
          have : (Real.sqrt 20) ^ 2 ≤ (5 : ℝ) ^ 2 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
          exact le_of_sq_le_sq this (by norm_num)
        calc Real.sqrt (BndPairs.card : ℝ) * Real.sqrt (H : ℝ)
            ≤ Real.sqrt (20 * (H : ℝ) / (K_sub : ℝ)) * Real.sqrt (H : ℝ) :=
              mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg _)
          _ = Real.sqrt 20 * (H : ℝ) / Real.sqrt (K_sub : ℝ) := h2
          _ ≤ 5 * (H : ℝ) / Real.sqrt (K_sub : ℝ) := by gcongr
      calc |∑ ij ∈ BndBoxes, boxSum ij|
          ≤ L ^ C_β * ∑ mn ∈ BndPairs, (tauK k_div (H - mn.1 * mn.2) : ℝ) := htri_bnd
        _ ≤ L ^ C_β * (Real.sqrt (BndPairs.card : ℝ) * Real.sqrt (H : ℝ) * (L + 1) ^ (k_div ^ 4 + 4)) :=
            mul_le_mul_of_nonneg_left hsum (by positivity)
        _ ≤ L ^ C_β * ((5 * (H : ℝ) / Real.sqrt (K_sub : ℝ)) * (L + 1) ^ (k_div ^ 4 + 4)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsqrt_bd (by positivity)) (by positivity)
        _ = 5 * L ^ C_β * (H : ℝ) * (L + 1) ^ (k_div ^ 4 + 4) / Real.sqrt (K_sub : ℝ) := by ring
    rw [hrewrite, hsplit]
    exact le_trans (abs_add_le _ _) (add_le_add hint_bd hbnd_bd)
  · have hzero :
        ∑ m ∈ (Finset.Ioc lo_M hi_M).filter P_m,
          ∑ n ∈ (Finset.Ioc lo_N hi_N).filter (fun n => m * n < X ∧ P_u (H - m * n)),
            (ArithmeticFunction.moebius m : ℝ) * b n * f_u (H - m * n) = 0 := by
      rcases not_and_or.mp hnonempty with hMempty | hNempty
      · have : Finset.Ioc lo_M hi_M = ∅ := Finset.Ioc_eq_empty (by omega)
        simp [this]
      · have : Finset.Ioc lo_N hi_N = ∅ := Finset.Ioc_eq_empty (by omega)
        simp [this]
    rw [hzero, abs_zero]
    positivity

set_option maxHeartbeats 4000000 in
lemma typeII_threshold_bounds_gk {k_div H : ℕ} {ε C_β A : ℝ}
    (hH : 4 ≤ H) (hε0 : 0 < ε) (hε1 : ε < 1) (hCβ : 0 < C_β) (hA : 0 < A)
    (hL10000 : (10000 : ℝ) ≤ Real.log (H : ℝ))
    (hLe1 : (Real.log (H : ℝ)) ^ (2 * (A + 2 * (2 * (A + C_β + ((4 * k_div ^ 4 + 10 : ℕ) : ℝ) + 10)) +
      C_β + ((4 * k_div ^ 4 + 10 : ℕ) : ℝ) + 15) + 2) ≤ Real.exp ((Real.log (H : ℝ)) ^ (ε / 8)))
    (hL100 : (Real.log (H : ℝ)) ^ (2 * (A + C_β + ((4 * k_div ^ 4 + 10 : ℕ) : ℝ) + 10) + 1) ≤
      Real.exp ((Real.log (H : ℝ)) ^ ((1 : ℝ) / 2))) :
    let L := Real.log (H : ℝ)
    let E_k : ℕ := 4 * k_div ^ 4 + 10
    let P_K : ℝ := 2 * (A + C_β + (E_k : ℝ) + 10)
    let P_sq : ℝ := A + 2 * P_K + C_β + (E_k : ℝ) + 15
    let W := ⌊(H : ℝ) ^ ((1 : ℝ) / 100)⌋₊
    let K_sub := Nat.ceil (L ^ P_K)
    (1 ≤ W) ∧ (W ^ 2 < H) ∧ (2 * (H : ℝ) ^ ((1 : ℝ) / 100) ≤ (W : ℝ) ^ 2) ∧
    (1 ≤ K_sub) ∧ (L ^ P_K ≤ (K_sub : ℝ)) ∧ ((K_sub : ℝ) ≤ 2 * L ^ P_K) ∧
    ((K_sub : ℝ) ≤ (H : ℝ) ^ ((1 : ℝ) / 100)) ∧
    (16 * (K_sub : ℝ) ≤ Real.exp (L ^ (ε / 8))) ∧
    ((2 : ℝ) ≤ Real.exp (L ^ (ε / 8))) ∧
    (L ^ P_sq ≤ Real.sqrt (⌊Real.exp (L ^ (ε / 8))⌋₊ : ℝ)) ∧
    (Real.exp (2 * L ^ (1 / 2 - ε / 8)) < (2 : ℝ) ^ (Nat.ceil (4 * L) + 1)) := by
  intro L E_k P_K P_sq W K_sub
  have hLpos : 0 < L := by linarith
  have hL1 : 1 ≤ L := by linarith
  have hHpos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast (by omega : 0 < H)
  have hH_rpow100 : (H : ℝ) ^ ((1 : ℝ) / 100) = Real.exp (L / 100) := by
    rw [Real.rpow_def_of_pos hHpos]; congr 1; simp only [L]; ring
  have hH100_ge20 : (20 : ℝ) ≤ (H : ℝ) ^ ((1 : ℝ) / 100) := by
    rw [hH_rpow100]
    have h5 : (5 : ℝ) ≤ L / 100 := by linarith
    have hexp5 : (20 : ℝ) ≤ Real.exp 5 := by
      have := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 5) 4
      norm_num [Finset.sum_range_succ, Nat.factorial] at this
      linarith
    exact le_trans hexp5 (Real.exp_le_exp.mpr h5)
  have hW_ge1 : 1 ≤ W := by
    have h19 : 19 ≤ W := by
      by_contra h
      have hle : W ≤ 18 := by omega
      have hleR : (W : ℝ) ≤ 18 := by exact_mod_cast hle
      have hlt : (H : ℝ) ^ ((1 : ℝ) / 100) < (W : ℝ) + 1 := Nat.lt_floor_add_one _
      linarith
    omega
  have hW_le : (W : ℝ) ≤ (H : ℝ) ^ ((1 : ℝ) / 100) := Nat.floor_le (by positivity)
  have hW_ge_half : (H : ℝ) ^ ((1 : ℝ) / 100) / 2 ≤ (W : ℝ) := by
    have hlt : (H : ℝ) ^ ((1 : ℝ) / 100) < (W : ℝ) + 1 := Nat.lt_floor_add_one _
    linarith
  have hW2_ge : 2 * (H : ℝ) ^ ((1 : ℝ) / 100) ≤ (W : ℝ) ^ 2 := by
    have h1 : ((H : ℝ) ^ ((1 : ℝ) / 100) / 2) ^ 2 ≤ (W : ℝ) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hW_ge_half 2
    have h2 : 2 * (H : ℝ) ^ ((1 : ℝ) / 100) ≤ ((H : ℝ) ^ ((1 : ℝ) / 100) / 2) ^ 2 := by
      have hsub : ((H : ℝ) ^ ((1 : ℝ) / 100) / 2) ^ 2 - 2 * (H : ℝ) ^ ((1 : ℝ) / 100) =
          (H : ℝ) ^ ((1 : ℝ) / 100) * ((H : ℝ) ^ ((1 : ℝ) / 100) - 8) / 4 := by ring
      have hnn : 0 ≤ (H : ℝ) ^ ((1 : ℝ) / 100) * ((H : ℝ) ^ ((1 : ℝ) / 100) - 8) / 4 :=
        div_nonneg (mul_nonneg (by linarith) (by linarith)) (by norm_num)
      linarith
    exact le_trans h2 h1
  have hW2_lt_H : W ^ 2 < H := by
    have h1 : ((W ^ 2 : ℕ) : ℝ) ≤ (H : ℝ) ^ ((1 : ℝ) / 50) := by
      push_cast
      calc (W : ℝ) ^ 2 ≤ ((H : ℝ) ^ ((1 : ℝ) / 100)) ^ 2 := pow_le_pow_left₀ (by positivity) hW_le 2
        _ = (H : ℝ) ^ ((1 : ℝ) / 50) := by
          rw [← Real.rpow_natCast ((H : ℝ) ^ ((1 : ℝ) / 100)), ← Real.rpow_mul hHpos.le]
          congr 1; norm_num
    have h2 : (H : ℝ) ^ ((1 : ℝ) / 50) < (H : ℝ) := by
      have h1H : (1 : ℝ) < (H : ℝ) := by exact_mod_cast (by omega : 1 < H)
      conv_rhs => rw [← Real.rpow_one (H : ℝ)]
      exact Real.rpow_lt_rpow_of_exponent_lt h1H (by norm_num)
    exact_mod_cast lt_of_le_of_lt h1 h2
  have hPK_pos : 0 < P_K := by simp only [P_K]; positivity
  have hK_ge_rpow : L ^ P_K ≤ (K_sub : ℝ) := Nat.le_ceil _
  have hK1 : 1 ≤ K_sub := by
    have : (1 : ℝ) ≤ L ^ P_K := Real.one_le_rpow hL1 hPK_pos.le
    exact_mod_cast le_trans this hK_ge_rpow
  have hK_le_2rpow : (K_sub : ℝ) ≤ 2 * L ^ P_K := by
    have hlt := Nat.ceil_lt_add_one (Real.rpow_pos_of_pos hLpos P_K).le
    have h1 : (1 : ℝ) ≤ L ^ P_K := Real.one_le_rpow hL1 hPK_pos.le
    linarith
  have hL_PK1 : L ^ (P_K + 1) = L ^ P_K * L := by rw [Real.rpow_add hLpos, Real.rpow_one]
  have hK_le_H100 : (K_sub : ℝ) ≤ (H : ℝ) ^ ((1 : ℝ) / 100) := by
    rw [hH_rpow100]
    have h2 : L ^ ((1 : ℝ) / 2) ≤ L / 100 := by
      have hsq : (L ^ ((1 : ℝ) / 2)) ^ 2 = L := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hLpos.le]; norm_num
      have h100_le : (100 : ℝ) ≤ L ^ ((1 : ℝ) / 2) := by
        have hsq2 : (100 : ℝ) ^ 2 ≤ (L ^ ((1 : ℝ) / 2)) ^ 2 := by rw [hsq]; norm_num; linarith
        exact le_of_sq_le_sq hsq2 (Real.rpow_pos_of_pos hLpos _).le
      have hmul : 100 * L ^ ((1 : ℝ) / 2) ≤ L ^ ((1 : ℝ) / 2) * L ^ ((1 : ℝ) / 2) :=
        mul_le_mul_of_nonneg_right h100_le (Real.rpow_pos_of_pos hLpos _).le
      have hsq' : L ^ ((1 : ℝ) / 2) * L ^ ((1 : ℝ) / 2) = L := by rw [← sq, hsq]
      linarith
    have h3 : 2 * L ^ P_K ≤ L ^ (P_K + 1) := by
      rw [hL_PK1]
      have : 2 * L ^ P_K ≤ L * L ^ P_K :=
        mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_pos_of_pos hLpos P_K).le
      linarith
    exact le_trans hK_le_2rpow (le_trans h3 (le_trans hL100 (Real.exp_le_exp.mpr h2)))
  have h16K_le_exp : 16 * (K_sub : ℝ) ≤ Real.exp (L ^ (ε / 8)) := by
    have hEk0 : (0 : ℝ) ≤ (E_k : ℝ) := Nat.cast_nonneg _
    have hexp_le : P_K + 1 ≤ 2 * P_sq + 2 := by simp only [P_sq, P_K]; linarith
    have h1 : L ^ (P_K + 1) ≤ Real.exp (L ^ (ε / 8)) :=
      le_trans (Real.rpow_le_rpow_of_exponent_le hL1 hexp_le) hLe1
    have h2 : 32 * L ^ P_K ≤ L ^ (P_K + 1) := by
      rw [hL_PK1]
      have : 32 * L ^ P_K ≤ L * L ^ P_K :=
        mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_pos_of_pos hLpos P_K).le
      linarith
    linarith [hK_le_2rpow]
  have hexp_ge2 : (2 : ℝ) ≤ Real.exp (L ^ (ε / 8)) := by
    have : (1 : ℝ) ≤ (K_sub : ℝ) := by exact_mod_cast hK1
    linarith [h16K_le_exp]
  have hsqrt_floor_ge : L ^ P_sq ≤ Real.sqrt (⌊Real.exp (L ^ (ε / 8))⌋₊ : ℝ) := by
    have hfl : Real.exp (L ^ (ε / 8)) / 2 ≤ (⌊Real.exp (L ^ (ε / 8))⌋₊ : ℝ) := by
      have hlt : Real.exp (L ^ (ε / 8)) < (⌊Real.exp (L ^ (ε / 8))⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
      linarith [hexp_ge2]
    have hsq_le : (L ^ P_sq) ^ 2 ≤ (⌊Real.exp (L ^ (ε / 8))⌋₊ : ℝ) := by
      have hpow2 : (L ^ P_sq) ^ 2 = L ^ (2 * P_sq) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hLpos.le]; congr 1; ring
      have hL2 : (2 : ℝ) ≤ L ^ (2 : ℝ) := by rw [Real.rpow_two]; nlinarith [hL10000]
      have hstep : 2 * L ^ (2 * P_sq) ≤ L ^ (2 * P_sq + 2) := by
        have hsplit : L ^ (2 * P_sq + 2) = L ^ (2 * P_sq) * L ^ (2 : ℝ) := by
          rw [← Real.rpow_add hLpos]
        rw [hsplit]
        have := mul_le_mul_of_nonneg_left hL2 (Real.rpow_pos_of_pos hLpos (2 * P_sq)).le
        linarith
      rw [hpow2]; linarith
    have := Real.sqrt_le_sqrt hsq_le
    rwa [Real.sqrt_sq (Real.rpow_pos_of_pos hLpos _).le] at this
  have hexp_lt : Real.exp (2 * L ^ (1 / 2 - ε / 8)) < (2 : ℝ) ^ (Nat.ceil (4 * L) + 1) := by
    have h1 : L ^ (1 / 2 - ε / 8) ≤ L := by
      calc L ^ (1 / 2 - ε / 8) ≤ L ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
        _ = L := Real.rpow_one L
    have hlog2 : (0.69 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hceil : 4 * L ≤ ((Nat.ceil (4 * L) + 1 : ℕ) : ℝ) := by
      push_cast; linarith [Nat.le_ceil (4 * L)]
    have h2 : 2 * L ^ (1 / 2 - ε / 8) < ((Nat.ceil (4 * L) + 1 : ℕ) : ℝ) * Real.log 2 := by
      have hmul : (4 * L) * (0.69 : ℝ) < ((Nat.ceil (4 * L) + 1 : ℕ) : ℝ) * Real.log 2 :=
        mul_lt_mul' hceil hlog2 (by norm_num) (by linarith)
      linarith
    calc Real.exp (2 * L ^ (1 / 2 - ε / 8))
        < Real.exp (((Nat.ceil (4 * L) + 1 : ℕ) : ℝ) * Real.log 2) := Real.exp_lt_exp.mpr h2
      _ = (2 : ℝ) ^ (Nat.ceil (4 * L) + 1) := by rw [← Real.log_pow, Real.exp_log (by positivity)]
  exact ⟨hW_ge1, hW2_lt_H, hW2_ge, hK1, hK_ge_rpow, hK_le_2rpow, hK_le_H100,
    h16K_le_exp, hexp_ge2, hsqrt_floor_ge, hexp_lt⟩

set_option maxHeartbeats 4000000 in
lemma typeII_large_algebra_gk {k_div H K : ℕ} {ε C_β A C_Y S_card K_val Y_card : ℝ}
    (hkd : 1 ≤ k_div) (hH : 4 ≤ H) (_hCY : 0 ≤ C_Y)
    (hS0 : 0 ≤ S_card) (hK0 : 0 < K_val) (hY0 : 0 ≤ Y_card)
    (hLbase : max 10000 (180 * (2 : ℝ) ^ (2 * (4 * k_div ^ 4 + 10) + 2) * ((2 * k_div : ℕ) : ℝ) ^ 2) ≤
      Real.log (H : ℝ))
    (hS_le : S_card ≤ 3 * Real.log (H : ℝ))
    (hK_ge : (Real.log (H : ℝ)) ^ (2 * (A + C_β + ((4 * k_div ^ 4 + 10 : ℕ) : ℝ) + 10)) ≤ K_val)
    (hK_le : K_val ≤ 2 * (Real.log (H : ℝ)) ^ (2 * (A + C_β + ((4 * k_div ^ 4 + 10 : ℕ) : ℝ) + 10)))
    (hY_le : Y_card ≤ 5 * Real.log (H : ℝ))
    (hsqrt_ge : (Real.log (H : ℝ)) ^ (A + 2 * (2 * (A + C_β + ((4 * k_div ^ 4 + 10 : ℕ) : ℝ) + 10)) +
      C_β + ((4 * k_div ^ 4 + 10 : ℕ) : ℝ) + 15) ≤
      Real.sqrt (⌊Real.exp ((Real.log (H : ℝ)) ^ (ε / 8))⌋₊ : ℝ)) :
    let L := Real.log (H : ℝ)
    let E_k : ℕ := 4 * k_div ^ 4 + 10
    let P_K : ℝ := 2 * (A + C_β + (E_k : ℝ) + 10)
    let A_Q : ℝ := 2 * (A + 2 * P_K + (E_k : ℝ) + 10)
    let F_K : ℝ := (k_div : ℝ) ^ K
    let B_int := Y_card *
      (F_K * Real.sqrt C_Y * (H : ℝ) * (L + 1) ^ (k_div ^ 2) / L ^ (A_Q / 2) +
       L ^ C_β * F_K * ((2 * k_div : ℕ) : ℝ) ^ 2 * (H : ℝ) * (L + 1) ^ ((2 * k_div) ^ 2 + 2) /
         Real.sqrt (⌊Real.exp (L ^ (ε / 8))⌋₊ : ℝ))
    S_card ^ 2 * (K_val ^ 2 * B_int +
        5 * L ^ C_β * (H : ℝ) * (L + 1) ^ (k_div ^ 4 + 4) / Real.sqrt K_val) ≤
      (F_K * (Real.sqrt C_Y + 1) + 1) * (H : ℝ) / L ^ A := by
  intro L E_k P_K A_Q F_K B_int
  have hL10000 : (10000 : ℝ) ≤ L := le_trans (le_max_left _ _) hLbase
  have hLconst : 180 * (2 : ℝ) ^ (2 * E_k + 2) * ((2 * k_div : ℕ) : ℝ) ^ 2 ≤ L :=
    le_trans (le_max_right _ _) hLbase
  have hLpos : 0 < L := by linarith
  have hL1 : 1 ≤ L := by linarith
  have hHpos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast (by omega : 0 < H)
  have hsqrt_pos : 0 < Real.sqrt (⌊Real.exp (L ^ (ε / 8))⌋₊ : ℝ) :=
    lt_of_lt_of_le (Real.rpow_pos_of_pos hLpos _) hsqrt_ge
  have hsqrtK_ge : L ^ (A + C_β + (E_k : ℝ) + 10) ≤ Real.sqrt K_val := by
    have h1 : (L ^ (A + C_β + (E_k : ℝ) + 10)) ^ 2 = L ^ P_K := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hLpos.le]; congr 1; simp only [P_K]; ring
    have h2 := Real.sqrt_le_sqrt (h1.symm ▸ hK_ge)
    rwa [Real.sqrt_sq (Real.rpow_pos_of_pos hLpos _).le] at h2
  have hk2_le_k4 : k_div ^ 2 ≤ k_div ^ 4 := by
    have h1 : k_div ^ 2 ≤ k_div ^ 2 * k_div ^ 2 := Nat.le_mul_of_pos_right _ (by positivity)
    calc k_div ^ 2 ≤ k_div ^ 2 * k_div ^ 2 := h1
      _ = k_div ^ 4 := by ring
  have hEk1 : k_div ^ 2 ≤ E_k := by simp only [E_k]; omega
  have hEk2 : (2 * k_div) ^ 2 + 2 ≤ E_k := by
    have : (2 * k_div) ^ 2 = 4 * k_div ^ 2 := by ring
    simp only [E_k]; omega
  have hEk3 : k_div ^ 4 + 4 ≤ E_k := by simp only [E_k]; omega
  have hLp1_Ek : (L + 1) ^ E_k ≤ (2 : ℝ) ^ E_k * L ^ (E_k : ℝ) := by
    rw [Real.rpow_natCast]
    have h1 : L + 1 ≤ 2 * L := by linarith
    calc (L + 1) ^ E_k ≤ (2 * L) ^ E_k := pow_le_pow_left₀ (by linarith) h1 E_k
      _ = (2 : ℝ) ^ E_k * L ^ E_k := mul_pow 2 L E_k
  have h2Ek_le : (2 : ℝ) ^ E_k ≤ (2 : ℝ) ^ (2 * E_k + 2) :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  have h2kd_ge1 : (1 : ℝ) ≤ ((2 * k_div : ℕ) : ℝ) ^ 2 := by
    have : (1 : ℝ) ≤ ((2 * k_div : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * k_div)
    nlinarith
  have h180_le_L : 180 * (2 : ℝ) ^ E_k * ((2 * k_div : ℕ) : ℝ) ^ 2 ≤ L := by
    have h1 : 180 * (2 : ℝ) ^ E_k * ((2 * k_div : ℕ) : ℝ) ^ 2 ≤
        180 * (2 : ℝ) ^ (2 * E_k + 2) * ((2 * k_div : ℕ) : ℝ) ^ 2 := by gcongr
    exact le_trans h1 hLconst
  have hS2 : S_card ^ 2 ≤ 9 * L ^ (2 : ℝ) := by
    rw [Real.rpow_two]
    have := pow_le_pow_left₀ hS0 hS_le 2
    linarith
  have hK2 : K_val ^ 2 ≤ 4 * L ^ (2 * P_K) := by
    calc K_val ^ 2 ≤ (2 * L ^ P_K) ^ 2 := pow_le_pow_left₀ hK0.le hK_le 2
      _ = 4 * (L ^ P_K) ^ 2 := by ring
      _ = 4 * L ^ (2 * P_K) := by
        rw [← Real.rpow_natCast (L ^ P_K), ← Real.rpow_mul hLpos.le]; congr 2; ring
  have hpart_bnd : S_card ^ 2 * (5 * L ^ C_β * (H : ℝ) * (L + 1) ^ (k_div ^ 4 + 4) / Real.sqrt K_val) ≤
      (H : ℝ) / L ^ A := by
    have hLp : (L + 1) ^ (k_div ^ 4 + 4) ≤ (2 : ℝ) ^ E_k * L ^ (E_k : ℝ) :=
      le_trans (pow_le_pow_right₀ (by linarith) hEk3) hLp1_Ek
    have h1 : S_card ^ 2 * (5 * L ^ C_β * (H : ℝ) * (L + 1) ^ (k_div ^ 4 + 4) / Real.sqrt K_val) ≤
        (9 * L ^ (2 : ℝ)) * (5 * L ^ C_β * (H : ℝ) * ((2 : ℝ) ^ E_k * L ^ (E_k : ℝ)) /
          L ^ (A + C_β + (E_k : ℝ) + 10)) := by
      refine mul_le_mul hS2 ?_ (by positivity) (by positivity)
      exact div_le_div₀ (by positivity) (by gcongr) (Real.rpow_pos_of_pos hLpos _) hsqrtK_ge
    have h45_le_L : 45 * (2 : ℝ) ^ E_k ≤ L := by
      have : 45 * (2 : ℝ) ^ E_k ≤ 180 * (2 : ℝ) ^ E_k * ((2 * k_div : ℕ) : ℝ) ^ 2 := by
        have h1 : 45 * (2 : ℝ) ^ E_k ≤ 180 * (2 : ℝ) ^ E_k := by nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) E_k]
        calc 45 * (2 : ℝ) ^ E_k ≤ (180 * (2 : ℝ) ^ E_k) * 1 := by linarith
          _ ≤ (180 * (2 : ℝ) ^ E_k) * ((2 * k_div : ℕ) : ℝ) ^ 2 :=
            mul_le_mul_of_nonneg_left h2kd_ge1 (by positivity)
      exact le_trans this h180_le_L
    have hpow : (45 * (2 : ℝ) ^ E_k) * L ^ (C_β + (E_k : ℝ) + 2) / L ^ (A + C_β + (E_k : ℝ) + 10) ≤
        1 / L ^ A := by
      rw [div_le_div_iff₀ (Real.rpow_pos_of_pos hLpos _) (Real.rpow_pos_of_pos hLpos _), one_mul]
      calc (45 * (2 : ℝ) ^ E_k) * L ^ (C_β + (E_k : ℝ) + 2) * L ^ A
          ≤ L * L ^ (C_β + (E_k : ℝ) + 2) * L ^ A := by gcongr
        _ = L ^ (A + C_β + (E_k : ℝ) + 3) := by
            have : L * L ^ (C_β + (E_k : ℝ) + 2) * L ^ A =
                L ^ (1 : ℝ) * L ^ (C_β + (E_k : ℝ) + 2) * L ^ A := by rw [Real.rpow_one]
            rw [this, ← Real.rpow_add hLpos, ← Real.rpow_add hLpos]; congr 1; ring
        _ ≤ L ^ (A + C_β + (E_k : ℝ) + 10) := Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
    have h2 : (9 * L ^ (2 : ℝ)) * (5 * L ^ C_β * (H : ℝ) * ((2 : ℝ) ^ E_k * L ^ (E_k : ℝ)) /
          L ^ (A + C_β + (E_k : ℝ) + 10)) =
        (H : ℝ) * ((45 * (2 : ℝ) ^ E_k) * L ^ (C_β + (E_k : ℝ) + 2) / L ^ (A + C_β + (E_k : ℝ) + 10)) := by
      have hm : L ^ (2 : ℝ) * L ^ C_β * L ^ (E_k : ℝ) = L ^ (C_β + (E_k : ℝ) + 2) := by
        rw [← Real.rpow_add hLpos, ← Real.rpow_add hLpos]; congr 1; ring
      rw [← hm]; ring
    calc S_card ^ 2 * (5 * L ^ C_β * (H : ℝ) * (L + 1) ^ (k_div ^ 4 + 4) / Real.sqrt K_val)
        ≤ (H : ℝ) * ((45 * (2 : ℝ) ^ E_k) * L ^ (C_β + (E_k : ℝ) + 2) / L ^ (A + C_β + (E_k : ℝ) + 10)) :=
          h1.trans_eq h2
      _ ≤ (H : ℝ) * (1 / L ^ A) := mul_le_mul_of_nonneg_left hpow hHpos.le
      _ = (H : ℝ) / L ^ A := by ring
  have hpart_int : S_card ^ 2 * (K_val ^ 2 * B_int) ≤ F_K * (Real.sqrt C_Y + 1) * (H : ℝ) / L ^ A := by
    have hcoeff : S_card ^ 2 * K_val ^ 2 * Y_card ≤ 180 * L ^ (2 * P_K + 3) := by
      have h1 : S_card ^ 2 * K_val ^ 2 ≤ (9 * L ^ (2 : ℝ)) * (4 * L ^ (2 * P_K)) :=
        mul_le_mul hS2 hK2 (by positivity) (by positivity)
      have h2 : S_card ^ 2 * K_val ^ 2 * Y_card ≤ ((9 * L ^ (2 : ℝ)) * (4 * L ^ (2 * P_K))) * (5 * L) :=
        mul_le_mul h1 hY_le hY0 (by positivity)
      have h3 : ((9 * L ^ (2 : ℝ)) * (4 * L ^ (2 * P_K))) * (5 * L) = 180 * L ^ (2 * P_K + 3) := by
        have : L ^ (2 : ℝ) * L ^ (2 * P_K) * L ^ (1 : ℝ) = L ^ (2 * P_K + 3) := by
          rw [← Real.rpow_add hLpos, ← Real.rpow_add hLpos]; congr 1; ring
        rw [← this, Real.rpow_one]; ring
      exact h2.trans_eq h3
    have hterm1 : 180 * L ^ (2 * P_K + 3) *
          (F_K * Real.sqrt C_Y * (H : ℝ) * (L + 1) ^ (k_div ^ 2) / L ^ (A_Q / 2)) ≤
        F_K * Real.sqrt C_Y * (H : ℝ) / L ^ A := by
      have hLp : (L + 1) ^ (k_div ^ 2) ≤ (2 : ℝ) ^ E_k * L ^ (E_k : ℝ) :=
        le_trans (pow_le_pow_right₀ (by linarith) hEk1) hLp1_Ek
      have h180_2Ek : 180 * (2 : ℝ) ^ E_k ≤ L := by
        have : 180 * (2 : ℝ) ^ E_k ≤ 180 * (2 : ℝ) ^ E_k * ((2 * k_div : ℕ) : ℝ) ^ 2 := by
          calc 180 * (2 : ℝ) ^ E_k = (180 * (2 : ℝ) ^ E_k) * 1 := (mul_one _).symm
            _ ≤ (180 * (2 : ℝ) ^ E_k) * ((2 * k_div : ℕ) : ℝ) ^ 2 :=
              mul_le_mul_of_nonneg_left h2kd_ge1 (by positivity)
        exact le_trans this h180_le_L
      have hpow : 180 * L ^ (2 * P_K + 3) * (L + 1) ^ (k_div ^ 2) / L ^ (A_Q / 2) ≤ 1 / L ^ A := by
        rw [div_le_div_iff₀ (Real.rpow_pos_of_pos hLpos _) (Real.rpow_pos_of_pos hLpos _), one_mul]
        calc 180 * L ^ (2 * P_K + 3) * (L + 1) ^ (k_div ^ 2) * L ^ A
            ≤ 180 * L ^ (2 * P_K + 3) * ((2 : ℝ) ^ E_k * L ^ (E_k : ℝ)) * L ^ A := by gcongr
          _ = (180 * (2 : ℝ) ^ E_k) * (L ^ (2 * P_K + 3) * L ^ (E_k : ℝ) * L ^ A) := by ring
          _ ≤ L * (L ^ (2 * P_K + 3) * L ^ (E_k : ℝ) * L ^ A) := by gcongr
          _ = L ^ (A + 2 * P_K + (E_k : ℝ) + 4) := by
              have : L * (L ^ (2 * P_K + 3) * L ^ (E_k : ℝ) * L ^ A) =
                  L ^ (1 : ℝ) * L ^ (2 * P_K + 3) * L ^ (E_k : ℝ) * L ^ A := by rw [Real.rpow_one]; ring
              rw [this, ← Real.rpow_add hLpos, ← Real.rpow_add hLpos, ← Real.rpow_add hLpos]
              congr 1; ring
          _ ≤ L ^ (A_Q / 2) := Real.rpow_le_rpow_of_exponent_le hL1 (by simp only [A_Q]; linarith)
      calc 180 * L ^ (2 * P_K + 3) *
              (F_K * Real.sqrt C_Y * (H : ℝ) * (L + 1) ^ (k_div ^ 2) / L ^ (A_Q / 2))
          = (F_K * Real.sqrt C_Y * (H : ℝ)) *
              (180 * L ^ (2 * P_K + 3) * (L + 1) ^ (k_div ^ 2) / L ^ (A_Q / 2)) := by ring
        _ ≤ (F_K * Real.sqrt C_Y * (H : ℝ)) * (1 / L ^ A) := mul_le_mul_of_nonneg_left hpow (by positivity)
        _ = F_K * Real.sqrt C_Y * (H : ℝ) / L ^ A := by ring
    have hterm2 : 180 * L ^ (2 * P_K + 3) *
          (L ^ C_β * F_K * ((2 * k_div : ℕ) : ℝ) ^ 2 * (H : ℝ) * (L + 1) ^ ((2 * k_div) ^ 2 + 2) /
            Real.sqrt (⌊Real.exp (L ^ (ε / 8))⌋₊ : ℝ)) ≤
        F_K * (H : ℝ) / L ^ A := by
      have hLp : (L + 1) ^ ((2 * k_div) ^ 2 + 2) ≤ (2 : ℝ) ^ E_k * L ^ (E_k : ℝ) :=
        le_trans (pow_le_pow_right₀ (by linarith) hEk2) hLp1_Ek
      have hpow : 180 * L ^ (2 * P_K + 3) * L ^ C_β * ((2 * k_div : ℕ) : ℝ) ^ 2 *
            (L + 1) ^ ((2 * k_div) ^ 2 + 2) / Real.sqrt (⌊Real.exp (L ^ (ε / 8))⌋₊ : ℝ) ≤ 1 / L ^ A := by
        rw [div_le_div_iff₀ hsqrt_pos (Real.rpow_pos_of_pos hLpos _), one_mul]
        calc 180 * L ^ (2 * P_K + 3) * L ^ C_β * ((2 * k_div : ℕ) : ℝ) ^ 2 *
              (L + 1) ^ ((2 * k_div) ^ 2 + 2) * L ^ A
            ≤ 180 * L ^ (2 * P_K + 3) * L ^ C_β * ((2 * k_div : ℕ) : ℝ) ^ 2 *
              ((2 : ℝ) ^ E_k * L ^ (E_k : ℝ)) * L ^ A := by gcongr
          _ = (180 * (2 : ℝ) ^ E_k * ((2 * k_div : ℕ) : ℝ) ^ 2) *
              (L ^ (2 * P_K + 3) * L ^ C_β * L ^ (E_k : ℝ) * L ^ A) := by ring
          _ ≤ L * (L ^ (2 * P_K + 3) * L ^ C_β * L ^ (E_k : ℝ) * L ^ A) := by gcongr
          _ = L ^ (A + 2 * P_K + C_β + (E_k : ℝ) + 4) := by
              have : L * (L ^ (2 * P_K + 3) * L ^ C_β * L ^ (E_k : ℝ) * L ^ A) =
                  L ^ (1 : ℝ) * L ^ (2 * P_K + 3) * L ^ C_β * L ^ (E_k : ℝ) * L ^ A := by rw [Real.rpow_one]; ring
              rw [this, ← Real.rpow_add hLpos, ← Real.rpow_add hLpos, ← Real.rpow_add hLpos, ← Real.rpow_add hLpos]
              congr 1; ring
          _ ≤ L ^ (A + 2 * P_K + C_β + (E_k : ℝ) + 15) :=
              Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
          _ ≤ Real.sqrt (⌊Real.exp (L ^ (ε / 8))⌋₊ : ℝ) := hsqrt_ge
      calc 180 * L ^ (2 * P_K + 3) *
              (L ^ C_β * F_K * ((2 * k_div : ℕ) : ℝ) ^ 2 * (H : ℝ) * (L + 1) ^ ((2 * k_div) ^ 2 + 2) /
                Real.sqrt (⌊Real.exp (L ^ (ε / 8))⌋₊ : ℝ))
          = (F_K * (H : ℝ)) *
              (180 * L ^ (2 * P_K + 3) * L ^ C_β * ((2 * k_div : ℕ) : ℝ) ^ 2 *
                (L + 1) ^ ((2 * k_div) ^ 2 + 2) / Real.sqrt (⌊Real.exp (L ^ (ε / 8))⌋₊ : ℝ)) := by ring
        _ ≤ (F_K * (H : ℝ)) * (1 / L ^ A) := mul_le_mul_of_nonneg_left hpow (by positivity)
        _ = F_K * (H : ℝ) / L ^ A := by ring
    calc S_card ^ 2 * (K_val ^ 2 * B_int)
        = (S_card ^ 2 * K_val ^ 2 * Y_card) *
            (F_K * Real.sqrt C_Y * (H : ℝ) * (L + 1) ^ (k_div ^ 2) / L ^ (A_Q / 2) +
             L ^ C_β * F_K * ((2 * k_div : ℕ) : ℝ) ^ 2 * (H : ℝ) * (L + 1) ^ ((2 * k_div) ^ 2 + 2) /
               Real.sqrt (⌊Real.exp (L ^ (ε / 8))⌋₊ : ℝ)) := by simp only [B_int]; ring
      _ ≤ (180 * L ^ (2 * P_K + 3)) *
            (F_K * Real.sqrt C_Y * (H : ℝ) * (L + 1) ^ (k_div ^ 2) / L ^ (A_Q / 2) +
             L ^ C_β * F_K * ((2 * k_div : ℕ) : ℝ) ^ 2 * (H : ℝ) * (L + 1) ^ ((2 * k_div) ^ 2 + 2) /
               Real.sqrt (⌊Real.exp (L ^ (ε / 8))⌋₊ : ℝ)) :=
          mul_le_mul_of_nonneg_right hcoeff (by positivity)
      _ = 180 * L ^ (2 * P_K + 3) *
            (F_K * Real.sqrt C_Y * (H : ℝ) * (L + 1) ^ (k_div ^ 2) / L ^ (A_Q / 2)) +
          180 * L ^ (2 * P_K + 3) *
            (L ^ C_β * F_K * ((2 * k_div : ℕ) : ℝ) ^ 2 * (H : ℝ) * (L + 1) ^ ((2 * k_div) ^ 2 + 2) /
              Real.sqrt (⌊Real.exp (L ^ (ε / 8))⌋₊ : ℝ)) := by ring
      _ ≤ F_K * Real.sqrt C_Y * (H : ℝ) / L ^ A + F_K * (H : ℝ) / L ^ A := add_le_add hterm1 hterm2
      _ = F_K * (Real.sqrt C_Y + 1) * (H : ℝ) / L ^ A := by ring
  have hdistrib : S_card ^ 2 * (K_val ^ 2 * B_int +
        5 * L ^ C_β * (H : ℝ) * (L + 1) ^ (k_div ^ 4 + 4) / Real.sqrt K_val) =
      S_card ^ 2 * (K_val ^ 2 * B_int) +
      S_card ^ 2 * (5 * L ^ C_β * (H : ℝ) * (L + 1) ^ (k_div ^ 4 + 4) / Real.sqrt K_val) := by ring
  have hsum_tot : F_K * (Real.sqrt C_Y + 1) * (H : ℝ) / L ^ A + (H : ℝ) / L ^ A =
      (F_K * (Real.sqrt C_Y + 1) + 1) * (H : ℝ) / L ^ A := by ring
  linarith [hdistrib, hpart_int, hpart_bnd, hsum_tot]

open Classical in
set_option maxHeartbeats 4000000 in
lemma typeII_steps12_err_gen {k_div H X W : ℕ} {ε C_β A : ℝ}
    (hkd : 1 ≤ k_div) (hH : 4 ≤ H) (hXH : X ≤ H) (hCβ : 0 < C_β) (hA : 0 < A)
    (hLbase : max 10000 (180 * (2 : ℝ) ^ (2 * (4 * k_div ^ 4 + 10) + 2) * ((2 * k_div : ℕ) : ℝ) ^ 2) ≤
      Real.log (H : ℝ))
    (hLz : (Real.log (H : ℝ)) ^ (2 * A + 2 * C_β + 2 * ((4 * k_div ^ 4 + 10 : ℕ) : ℝ) + 3) ≤
      Real.exp ((Real.log (H : ℝ)) ^ ((3 : ℝ) / 4)))
    (hexp_ge2 : (2 : ℝ) ≤ Real.exp ((Real.log (H : ℝ)) ^ (ε / 8)))
    (hsqrt_floor_ge : (Real.log (H : ℝ)) ^ (A + 2 * (2 * (A + C_β + ((4 * k_div ^ 4 + 10 : ℕ) : ℝ) + 10)) +
      C_β + ((4 * k_div ^ 4 + 10 : ℕ) : ℝ) + 15) ≤
      Real.sqrt (⌊Real.exp ((Real.log (H : ℝ)) ^ (ε / 8))⌋₊ : ℝ))
    (J : Finset ℕ) {b f_u : ℕ → ℝ} (hb : ∀ r, |b r| ≤ (Real.log (H : ℝ)) ^ C_β) (hf_u : ∀ u, |f_u u| ≤ (tauK k_div u : ℝ)) :
    let L := Real.log (H : ℝ)
    let z := Real.exp (L ^ ((3 : ℝ) / 4))
    let noActiveSq : ℕ → Prop := fun u =>
      ∀ p : ℕ, p.Prime → Real.exp (L ^ (ε / 8)) < (p : ℝ) → ¬ p ^ 2 ∣ u
    let P_m : ℕ → Prop := fun m => (m = 1 ∨ z < (m.minFac : ℝ)) ∧ Nat.Coprime m H
    let P_u : ℕ → Prop := fun u => patBlock ε H J u ∧ noActiveSq u
    let S_orig : ℝ :=
      ∑ m ∈ (Finset.Ioo (W ^ 2) H).filter (fun m => m = 1 ∨ z < (m.minFac : ℝ)),
        ∑ r ∈ (Finset.Ioo (W ^ 2) H).filter (fun r => m * r < X ∧ patBlock ε H J (H - m * r)),
          (ArithmeticFunction.moebius m : ℝ) * b r * f_u (H - m * r)
    let S_cop : ℝ :=
      ∑ m ∈ (Finset.Ioo (W ^ 2) H).filter P_m,
        ∑ r ∈ (Finset.Ioo (W ^ 2) H).filter (fun r => m * r < X ∧ patBlock ε H J (H - m * r)),
          (ArithmeticFunction.moebius m : ℝ) * b r * f_u (H - m * r)
    let S_clean : ℝ :=
      ∑ m ∈ (Finset.Ioo (W ^ 2) H).filter P_m,
        ∑ r ∈ (Finset.Ioo (W ^ 2) H).filter (fun r => m * r < X ∧ P_u (H - m * r)),
          (ArithmeticFunction.moebius m : ℝ) * b r * f_u (H - m * r)
    |S_orig - S_cop| ≤ (H : ℝ) / L ^ A ∧ |S_cop - S_clean| ≤ (H : ℝ) / L ^ A := by
  classical
  intro L z noActiveSq P_m P_u S_orig S_cop S_clean
  let E_k : ℕ := 4 * k_div ^ 4 + 10
  let P_K : ℝ := 2 * (A + C_β + (E_k : ℝ) + 10)
  let P_sq : ℝ := A + 2 * P_K + C_β + (E_k : ℝ) + 15
  have hL10000 : (10000 : ℝ) ≤ L := le_trans (le_max_left _ _) hLbase
  have hLconst : 180 * (2 : ℝ) ^ (2 * E_k + 2) * ((2 * k_div : ℕ) : ℝ) ^ 2 ≤ L :=
    le_trans (le_max_right _ _) hLbase
  have hLpos : 0 < L := by linarith
  have hL1 : 1 ≤ L := by linarith
  have hHpos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast (by omega : 0 < H)
  have hsqrt_pos : 0 < Real.sqrt (⌊Real.exp (L ^ (ε / 8))⌋₊ : ℝ) :=
    lt_of_lt_of_le (Real.rpow_pos_of_pos hLpos _) hsqrt_floor_ge
  have hLp1_Ek : (L + 1) ^ E_k ≤ (2 : ℝ) ^ E_k * L ^ (E_k : ℝ) := by
    rw [Real.rpow_natCast]
    calc (L + 1) ^ E_k ≤ (2 * L) ^ E_k := pow_le_pow_left₀ (by linarith) (by linarith) E_k
      _ = (2 : ℝ) ^ E_k * L ^ E_k := mul_pow 2 L E_k
  have hk2_le_k4 : k_div ^ 2 ≤ k_div ^ 4 := by
    have h1 : k_div ^ 2 ≤ k_div ^ 2 * k_div ^ 2 := Nat.le_mul_of_pos_right _ (by positivity)
    calc k_div ^ 2 ≤ k_div ^ 2 * k_div ^ 2 := h1
      _ = k_div ^ 4 := by ring
  have h2kd_ge1 : (1 : ℝ) ≤ ((2 * k_div : ℕ) : ℝ) ^ 2 := by
    have : (1 : ℝ) ≤ ((2 * k_div : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * k_div)
    nlinarith
  have h2Ek_le : (2 : ℝ) ^ E_k ≤ (2 : ℝ) ^ (2 * E_k + 2) :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  constructor
  · have hdiff_eq : S_orig - S_cop =
        ∑ m ∈ (Finset.Ioo (W ^ 2) H).filter (fun m => (m = 1 ∨ z < (m.minFac : ℝ)) ∧ ¬ Nat.Coprime m H),
          ∑ r ∈ (Finset.Ioo (W ^ 2) H).filter (fun r => m * r < X ∧ patBlock ε H J (H - m * r)),
            (ArithmeticFunction.moebius m : ℝ) * b r * f_u (H - m * r) := by
      have hsplit : S_orig = S_cop +
          ∑ m ∈ (Finset.Ioo (W ^ 2) H).filter (fun m => (m = 1 ∨ z < (m.minFac : ℝ)) ∧ ¬ Nat.Coprime m H),
            ∑ r ∈ (Finset.Ioo (W ^ 2) H).filter (fun r => m * r < X ∧ patBlock ε H J (H - m * r)),
              (ArithmeticFunction.moebius m : ℝ) * b r * f_u (H - m * r) := by
        simp only [S_orig, S_cop, P_m]
        rw [← Finset.sum_filter_add_sum_filter_not
          ((Finset.Ioo (W ^ 2) H).filter (fun m => m = 1 ∨ z < (m.minFac : ℝ))) (fun m => Nat.Coprime m H)]
        congr 1 <;> refine Finset.sum_congr ?_ fun _ _ => rfl <;> (ext m; simp [and_assoc])
      linarith
    rw [hdiff_eq]
    have htail := coprime_H_rough_strip_tail_gen (k_div := k_div) (U := W ^ 2) hkd hH hXH b hb (patBlock ε H J) f_u hf_u
    have hzpos : 0 < z := Real.exp_pos _
    have hsq_le : (2 * L ^ C_β * L * (L + 1) ^ (k_div ^ 4 + 4) * L ^ A) ^ 2 ≤ z := by
      have hLp : (L + 1) ^ (k_div ^ 4 + 4) ≤ (2 : ℝ) ^ E_k * L ^ (E_k : ℝ) :=
        le_trans (pow_le_pow_right₀ (by linarith) (by simp only [E_k]; omega)) hLp1_Ek
      have h2const : (2 : ℝ) ^ (2 * E_k + 2) ≤ L := by
        have h1 : (2 : ℝ) ^ (2 * E_k + 2) ≤ 180 * (2 : ℝ) ^ (2 * E_k + 2) * ((2 * k_div : ℕ) : ℝ) ^ 2 := by
          have : (2 : ℝ) ^ (2 * E_k + 2) ≤ 180 * (2 : ℝ) ^ (2 * E_k + 2) := by
            nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (2 * E_k + 2)]
          calc (2 : ℝ) ^ (2 * E_k + 2) ≤ (180 * (2 : ℝ) ^ (2 * E_k + 2)) * 1 := by linarith
            _ ≤ (180 * (2 : ℝ) ^ (2 * E_k + 2)) * ((2 * k_div : ℕ) : ℝ) ^ 2 :=
              mul_le_mul_of_nonneg_left h2kd_ge1 (by positivity)
        exact le_trans h1 hLconst
      have hbase : 2 * L ^ C_β * L * (L + 1) ^ (k_div ^ 4 + 4) * L ^ A ≤
          (2 : ℝ) ^ (E_k + 1) * L ^ (A + C_β + (E_k : ℝ) + 1) := by
        have hm : L ^ C_β * L * L ^ (E_k : ℝ) * L ^ A = L ^ (A + C_β + (E_k : ℝ) + 1) := by
          have : L ^ C_β * L * L ^ (E_k : ℝ) * L ^ A =
              L ^ C_β * L ^ (1 : ℝ) * L ^ (E_k : ℝ) * L ^ A := by rw [Real.rpow_one]
          rw [this, ← Real.rpow_add hLpos, ← Real.rpow_add hLpos, ← Real.rpow_add hLpos]; congr 1; ring
        calc 2 * L ^ C_β * L * (L + 1) ^ (k_div ^ 4 + 4) * L ^ A
            ≤ 2 * L ^ C_β * L * ((2 : ℝ) ^ E_k * L ^ (E_k : ℝ)) * L ^ A := by gcongr
          _ = (2 * (2 : ℝ) ^ E_k) * (L ^ C_β * L * L ^ (E_k : ℝ) * L ^ A) := by ring
          _ = (2 : ℝ) ^ (E_k + 1) * L ^ (A + C_β + (E_k : ℝ) + 1) := by rw [hm, ← pow_succ']
      calc (2 * L ^ C_β * L * (L + 1) ^ (k_div ^ 4 + 4) * L ^ A) ^ 2
          ≤ ((2 : ℝ) ^ (E_k + 1) * L ^ (A + C_β + (E_k : ℝ) + 1)) ^ 2 :=
            pow_le_pow_left₀ (by positivity) hbase 2
        _ = (2 : ℝ) ^ (2 * E_k + 2) * L ^ (2 * A + 2 * C_β + 2 * (E_k : ℝ) + 2) := by
            rw [mul_pow, ← pow_mul, show (E_k + 1) * 2 = 2 * E_k + 2 by ring,
              ← Real.rpow_natCast (L ^ _), ← Real.rpow_mul hLpos.le]
            congr 2; ring
        _ ≤ L * L ^ (2 * A + 2 * C_β + 2 * (E_k : ℝ) + 2) := by gcongr
        _ = L ^ (2 * A + 2 * C_β + 2 * (E_k : ℝ) + 3) := by
            have : L * L ^ (2 * A + 2 * C_β + 2 * (E_k : ℝ) + 2) =
                L ^ (1 : ℝ) * L ^ (2 * A + 2 * C_β + 2 * (E_k : ℝ) + 2) := by rw [Real.rpow_one]
            rw [this, ← Real.rpow_add hLpos]; congr 1; ring
        _ ≤ z := hLz
    have hdiv : 2 * L ^ C_β * (H : ℝ) * L * (L + 1) ^ (k_div ^ 4 + 4) / Real.sqrt z ≤ (H : ℝ) / L ^ A := by
      rw [div_le_div_iff₀ (Real.sqrt_pos.mpr hzpos) (Real.rpow_pos_of_pos hLpos A)]
      have hrt : 2 * L ^ C_β * L * (L + 1) ^ (k_div ^ 4 + 4) * L ^ A ≤ Real.sqrt z := by
        have := Real.sqrt_le_sqrt hsq_le
        rwa [Real.sqrt_sq (by positivity)] at this
      calc 2 * L ^ C_β * (H : ℝ) * L * (L + 1) ^ (k_div ^ 4 + 4) * L ^ A
          = (H : ℝ) * (2 * L ^ C_β * L * (L + 1) ^ (k_div ^ 4 + 4) * L ^ A) := by ring
        _ ≤ (H : ℝ) * Real.sqrt z := mul_le_mul_of_nonneg_left hrt hHpos.le
    exact le_trans htail hdiv
  · have hcomb := typeII_step2_active_sq_err_gen (k_div := k_div) (W := W) hkd hH hXH hexp_ge2
      (P_m := P_m) (P_pat := patBlock ε H J) hb hf_u
    have hkill : L ^ C_β * (k_div : ℝ) ^ 2 * (H : ℝ) * (L + 1) ^ (k_div ^ 2 + 2) /
          Real.sqrt (⌊Real.exp (L ^ (ε / 8))⌋₊ : ℝ) ≤ (H : ℝ) / L ^ A := by
      rw [div_le_div_iff₀ hsqrt_pos (Real.rpow_pos_of_pos hLpos A)]
      have hLp : (L + 1) ^ (k_div ^ 2 + 2) ≤ (2 : ℝ) ^ E_k * L ^ (E_k : ℝ) :=
        le_trans (pow_le_pow_right₀ (by linarith) (by simp only [E_k]; omega)) hLp1_Ek
      have hconst : (k_div : ℝ) ^ 2 * (2 : ℝ) ^ E_k ≤ L := by
        have hk2 : (k_div : ℝ) ^ 2 ≤ ((2 * k_div : ℕ) : ℝ) ^ 2 := by
          have : (k_div : ℝ) ≤ ((2 * k_div : ℕ) : ℝ) := by exact_mod_cast (by omega : k_div ≤ 2 * k_div)
          exact pow_le_pow_left₀ (Nat.cast_nonneg _) this 2
        have h1 : (k_div : ℝ) ^ 2 * (2 : ℝ) ^ E_k ≤
            180 * (2 : ℝ) ^ (2 * E_k + 2) * ((2 * k_div : ℕ) : ℝ) ^ 2 := by
          calc (k_div : ℝ) ^ 2 * (2 : ℝ) ^ E_k
              ≤ ((2 * k_div : ℕ) : ℝ) ^ 2 * (2 : ℝ) ^ (2 * E_k + 2) :=
                mul_le_mul hk2 h2Ek_le (by positivity) (by positivity)
            _ = 1 * ((2 : ℝ) ^ (2 * E_k + 2) * ((2 * k_div : ℕ) : ℝ) ^ 2) := by ring
            _ ≤ 180 * ((2 : ℝ) ^ (2 * E_k + 2) * ((2 * k_div : ℕ) : ℝ) ^ 2) :=
              mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
            _ = 180 * (2 : ℝ) ^ (2 * E_k + 2) * ((2 * k_div : ℕ) : ℝ) ^ 2 := by ring
        exact le_trans h1 hLconst
      have hpoly : L ^ C_β * (k_div : ℝ) ^ 2 * (L + 1) ^ (k_div ^ 2 + 2) * L ^ A ≤ L ^ P_sq := by
        calc L ^ C_β * (k_div : ℝ) ^ 2 * (L + 1) ^ (k_div ^ 2 + 2) * L ^ A
            ≤ L ^ C_β * (k_div : ℝ) ^ 2 * ((2 : ℝ) ^ E_k * L ^ (E_k : ℝ)) * L ^ A := by gcongr
          _ = ((k_div : ℝ) ^ 2 * (2 : ℝ) ^ E_k) * (L ^ C_β * L ^ (E_k : ℝ) * L ^ A) := by ring
          _ ≤ L * (L ^ C_β * L ^ (E_k : ℝ) * L ^ A) := by gcongr
          _ = L ^ (A + C_β + (E_k : ℝ) + 1) := by
              have : L * (L ^ C_β * L ^ (E_k : ℝ) * L ^ A) =
                  L ^ (1 : ℝ) * L ^ C_β * L ^ (E_k : ℝ) * L ^ A := by rw [Real.rpow_one]; ring
              rw [this, ← Real.rpow_add hLpos, ← Real.rpow_add hLpos, ← Real.rpow_add hLpos]; congr 1; ring
          _ ≤ L ^ P_sq := Real.rpow_le_rpow_of_exponent_le hL1 (by simp only [P_sq, P_K]; linarith)
      calc L ^ C_β * (k_div : ℝ) ^ 2 * (H : ℝ) * (L + 1) ^ (k_div ^ 2 + 2) * L ^ A
          = (H : ℝ) * (L ^ C_β * (k_div : ℝ) ^ 2 * (L + 1) ^ (k_div ^ 2 + 2) * L ^ A) := by ring
        _ ≤ (H : ℝ) * L ^ P_sq := mul_le_mul_of_nonneg_left hpoly hHpos.le
        _ ≤ (H : ℝ) * Real.sqrt (⌊Real.exp (L ^ (ε / 8))⌋₊ : ℝ) :=
            mul_le_mul_of_nonneg_left hsqrt_floor_ge hHpos.le
    have hcomb' : |S_cop - S_clean| ≤
        L ^ C_β * (k_div : ℝ) ^ 2 * (H : ℝ) * (L + 1) ^ (k_div ^ 2 + 2) /
          Real.sqrt (⌊Real.exp (L ^ (ε / 8))⌋₊ : ℝ) := by
      refine le_trans (le_of_eq ?_) hcomb
      congr 1
      dsimp only [S_cop, S_clean, P_u, noActiveSq]
      congr 1
      · refine Finset.sum_congr (by ext m; simp only [Finset.mem_filter]) fun m _ =>
          Finset.sum_congr (by ext r; simp only [Finset.mem_filter]) fun _ _ => rfl
      · refine Finset.sum_congr (by ext m; simp only [Finset.mem_filter]) fun m _ =>
          Finset.sum_congr (by ext r; simp only [Finset.mem_filter]; exact Iff.rfl) fun _ _ => rfl
    exact le_trans hcomb' hkill

/- Combine the cost of the dyadic partition, the omitted prime squares
and the small boxes. The input estimates are uniform in the divisor-bounded weight. -/
open Classical in
set_option maxHeartbeats 4000000 in
lemma typeII_dyadic_combine_gen {k_div H X K : ℕ} {ε C_β A C_Y : ℝ}
    (hkd : 1 ≤ k_div) (hH : 4 ≤ H) (hXH : X ≤ H) (hε0 : 0 < ε) (hε1 : ε < 1) (hK : 1 ≤ K)
    (hCβ : 0 < C_β) (hA : 0 < A) (hCY : 0 ≤ C_Y)
    (hLbase : max 10000 (180 * (2 : ℝ) ^ (2 * (4 * k_div ^ 4 + 10) + 2) * ((2 * k_div : ℕ) : ℝ) ^ 2) ≤
      Real.log (H : ℝ))
    (hLz : (Real.log (H : ℝ)) ^ (2 * A + 2 * C_β + 2 * ((4 * k_div ^ 4 + 10 : ℕ) : ℝ) + 3) ≤
      Real.exp ((Real.log (H : ℝ)) ^ ((3 : ℝ) / 4)))
    (hLe1 : (Real.log (H : ℝ)) ^ (2 * (A + 2 * (2 * (A + C_β + ((4 * k_div ^ 4 + 10 : ℕ) : ℝ) + 10)) +
      C_β + ((4 * k_div ^ 4 + 10 : ℕ) : ℝ) + 15) + 2) ≤ Real.exp ((Real.log (H : ℝ)) ^ (ε / 8)))
    (hL100 : (Real.log (H : ℝ)) ^ (2 * (A + C_β + ((4 * k_div ^ 4 + 10 : ℕ) : ℝ) + 10) + 1) ≤
      Real.exp ((Real.log (H : ℝ)) ^ ((1 : ℝ) / 2)))
    {η : ℝ → ℝ}
    (hη_supp : ∀ u, u ≤ 1 ∨ 4 ≤ u → η u = 0)
    (hη_range : ∀ u, 0 ≤ η u ∧ η u ≤ 1)
    (hη_part : ∀ x : ℝ, 2 ≤ x → ∀ N : ℕ, x < (2 : ℝ) ^ (N + 1) →
      ∑ j ∈ Finset.range (N + 1), η (x / (2 : ℝ) ^ j) = 1)
    {J Jp : Finset ℕ}
    (hJp : Jp ∈ (Finset.range ⌊(1 / 2 - ε / 4) * Real.log (Real.log (H : ℝ)) / Real.log 2⌋₊).powersetCard K)
    {b f_u f_q : ℕ → ℝ} (hb : ∀ r, |b r| ≤ (Real.log (H : ℝ)) ^ C_β)
    (hf_u : ∀ u, |f_u u| ≤ (tauK k_div u : ℝ))
    (hf_q_abs : ∀ q, |f_q q| ≤ (k_div : ℝ) ^ K * (tauK k_div q : ℝ)) :
    let L := Real.log (H : ℝ)
    let E_k : ℕ := 4 * k_div ^ 4 + 10
    let P_K : ℝ := 2 * (A + C_β + (E_k : ℝ) + 10)
    let A_Q : ℝ := 2 * (A + 2 * P_K + (E_k : ℝ) + 10)
    let z := Real.exp (L ^ ((3 : ℝ) / 4))
    let W := ⌊(H : ℝ) ^ ((1 : ℝ) / 100)⌋₊
    let inInt := fun j p : ℕ =>
      p.Prime ∧ ¬ p ∣ H ∧
        Real.exp ((2 : ℝ) ^ j * L ^ (ε / 8)) < (p : ℝ) ∧
        (p : ℝ) ≤ Real.exp (2 * ((2 : ℝ) ^ j * L ^ (ε / 8)))
    let isActiveProd := fun a : ℕ => ∃ f : ℕ → ℕ, (∀ j ∈ Jp, inInt j (f j)) ∧ a = ∏ j ∈ Jp, f j
    let noActiveSq := fun u : ℕ => ∀ p : ℕ, p.Prime → Real.exp (L ^ (ε / 8)) < (p : ℝ) → ¬ p ^ 2 ∣ u
    (∀ u, 1 ≤ u → patBlock ε H J u → noActiveSq u →
      f_u u = ∑ a ∈ u.divisors.filter isActiveProd, f_q (u / a)) →
    (∀ u, 1 ≤ u → ¬ patBlock ε H J u → noActiveSq u →
      ∀ a ∈ u.divisors.filter isActiveProd, f_q (u / a) = 0) →
    (∀ M N₀ M₁ M₂ N₁ N₂ Y : ℕ,
      (H : ℝ) ^ ((1 : ℝ) / 100) ≤ (M : ℝ) → (H : ℝ) ^ ((1 : ℝ) / 100) ≤ (N₀ : ℝ) →
      M ≤ M₁ → M₁ ≤ M₂ → M₂ ≤ 2 * M →
      N₀ ≤ N₁ → N₁ ≤ N₂ → N₂ ≤ 2 * N₀ →
      M₂ * N₂ < H →
      1 ≤ Y → Real.exp (L ^ (ε / 8)) / 4 ≤ (Y : ℝ) →
      (Y : ℝ) ≤ Real.exp (2 * L ^ (1 / 2 - ε / 8)) →
      (H : ℝ) ≤ (Y : ℝ) * (M : ℝ) * (N₀ : ℝ) →
      ∑ q ∈ Finset.Icc 1 H,
        ‖∑ a ∈ (Finset.Icc Y (4 * Y)).filter isActiveProd,
          ∑ m ∈ (Finset.Ioc M₁ M₂).filter (fun m => (m = 1 ∨ z < (m.minFac : ℝ)) ∧ Nat.Coprime m H),
            ∑ n ∈ (Finset.Ioc N₁ N₂).filter (fun n => H - m * n = a * q),
              ((η ((a : ℝ) / (Y : ℝ)) * (ArithmeticFunction.moebius m : ℝ)) : ℂ) * (b n : ℂ)‖ ^ 2 ≤
        C_Y * ((M : ℝ) * (N₀ : ℝ)) * (Y : ℝ) / L ^ A_Q) →
    |∑ m ∈ (Finset.Ioo (W ^ 2) H).filter (fun m => m = 1 ∨ z < (m.minFac : ℝ)),
      ∑ r ∈ (Finset.Ioo (W ^ 2) H).filter (fun r => m * r < X ∧ patBlock ε H J (H - m * r)),
        (ArithmeticFunction.moebius m : ℝ) * b r * f_u (H - m * r)| ≤
      ((k_div : ℝ) ^ K * (Real.sqrt C_Y + 1) + 4) * (H : ℝ) / L ^ A := by
  intro L E_k P_K A_Q z W inInt isActiveProd noActiveSq hramare_pos hramare_neg hSY_all
  have hL10000 : (10000 : ℝ) ≤ L := le_trans (le_max_left _ _) hLbase
  have hLconst : 180 * (2 : ℝ) ^ (2 * E_k + 2) * ((2 * k_div : ℕ) : ℝ) ^ 2 ≤ L :=
    le_trans (le_max_right _ _) hLbase
  have hLpos : 0 < L := by linarith
  have hL1 : 1 ≤ L := by linarith
  have hHpos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast (by omega : 0 < H)
  let K_sub : ℕ := Nat.ceil (L ^ P_K)
  obtain ⟨hW_ge1, hW2_lt_H, hW2_ge, hK1, hK_ge_rpow, hK_le_2rpow, hK_le_H100,
    h16K_le_exp, hexp_ge2, hsqrt_floor_ge, hexp_lt⟩ :=
    typeII_threshold_bounds_gk (k_div := k_div) hH hε0 hε1 hCβ hA hL10000 hLe1 hL100
  have hKpos : (0 : ℝ) < (K_sub : ℝ) := by exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one hK1
  have hsqrt_pos : 0 < Real.sqrt (⌊Real.exp (L ^ (ε / 8))⌋₊ : ℝ) :=
    lt_of_lt_of_le (Real.rpow_pos_of_pos hLpos _) hsqrt_floor_ge
  have hLp1_Ek : (L + 1) ^ E_k ≤ (2 : ℝ) ^ E_k * L ^ (E_k : ℝ) := by
    rw [Real.rpow_natCast]
    calc (L + 1) ^ E_k ≤ (2 * L) ^ E_k := pow_le_pow_left₀ (by linarith) (by linarith) E_k
      _ = (2 : ℝ) ^ E_k * L ^ E_k := mul_pow 2 L E_k
  have h2kd_ge1 : (1 : ℝ) ≤ ((2 * k_div : ℕ) : ℝ) ^ 2 := by
    have : (1 : ℝ) ≤ ((2 * k_div : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * k_div)
    nlinarith
  have h2Ek_le : (2 : ℝ) ^ E_k ≤ (2 : ℝ) ^ (2 * E_k + 2) :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  let P_m : ℕ → Prop := fun m => (m = 1 ∨ z < (m.minFac : ℝ)) ∧ Nat.Coprime m H
  let P_u : ℕ → Prop := fun u => patBlock ε H J u ∧ noActiveSq u
  let S_orig : ℝ :=
    ∑ m ∈ (Finset.Ioo (W ^ 2) H).filter (fun m => m = 1 ∨ z < (m.minFac : ℝ)),
      ∑ r ∈ (Finset.Ioo (W ^ 2) H).filter (fun r => m * r < X ∧ patBlock ε H J (H - m * r)),
        (ArithmeticFunction.moebius m : ℝ) * b r * f_u (H - m * r)
  let S_cop : ℝ :=
    ∑ m ∈ (Finset.Ioo (W ^ 2) H).filter P_m,
      ∑ r ∈ (Finset.Ioo (W ^ 2) H).filter (fun r => m * r < X ∧ patBlock ε H J (H - m * r)),
        (ArithmeticFunction.moebius m : ℝ) * b r * f_u (H - m * r)
  let S_clean : ℝ :=
    ∑ m ∈ (Finset.Ioo (W ^ 2) H).filter P_m,
      ∑ r ∈ (Finset.Ioo (W ^ 2) H).filter (fun r => m * r < X ∧ P_u (H - m * r)),
        (ArithmeticFunction.moebius m : ℝ) * b r * f_u (H - m * r)
  obtain ⟨hstep1, hstep2⟩ := typeII_steps12_err_gen (k_div := k_div) (W := W)
    hkd hH hXH hCβ hA hLbase hLz hexp_ge2 hsqrt_floor_ge J hb hf_u
  -- Step 3: Dyadic partition + K_sub decomposition
  let S_dyad := Finset.Icc (Nat.log 2 (W ^ 2)) (Nat.log 2 H)
  have hSdyad_card : (S_dyad.card : ℝ) ≤ 3 * L := by
    have h1 : S_dyad.card ≤ Nat.log 2 H + 1 := by rw [Nat.card_Icc]; omega
    have h2 : (Nat.log 2 H : ℝ) * Real.log 2 ≤ L := by
      have hp : ((2 ^ Nat.log 2 H : ℕ) : ℝ) ≤ (H : ℝ) := by exact_mod_cast Nat.pow_log_le_self 2 (by omega)
      have hlog := Real.log_le_log (by positivity) hp
      rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow] at hlog
      exact hlog
    have hlog2 : (0.69 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hlog_le : (Nat.log 2 H : ℝ) ≤ 2 * L := by
      have hmul : (Nat.log 2 H : ℝ) * (0.69 : ℝ) ≤ (Nat.log 2 H : ℝ) * Real.log 2 :=
        mul_le_mul_of_nonneg_left hlog2.le (Nat.cast_nonneg _)
      linarith
    have h1R : (S_dyad.card : ℝ) ≤ (Nat.log 2 H : ℝ) + 1 := by exact_mod_cast h1
    linarith
  have hSclean_dyad :
      S_clean = ∑ s ∈ S_dyad, ∑ t ∈ S_dyad,
        ∑ m ∈ (Finset.Ioc (max (2 ^ s) (W ^ 2)) (min (2 * 2 ^ s) (H - 1))).filter P_m,
          ∑ r ∈ (Finset.Ioc (max (2 ^ t) (W ^ 2)) (min (2 * 2 ^ t) (H - 1))).filter
              (fun r => m * r < X ∧ P_u (H - m * r)),
            (ArithmeticFunction.moebius m : ℝ) * b r * f_u (H - m * r) := by
    let F := fun m r : ℕ =>
      if P_m m ∧ m * r < X ∧ P_u (H - m * r) then
        (ArithmeticFunction.moebius m : ℝ) * b r * f_u (H - m * r)
      else 0
    have hL_eq : S_clean = ∑ m ∈ Finset.Ioo (W ^ 2) H, ∑ r ∈ Finset.Ioo (W ^ 2) H, F m r := by
      simp only [S_clean]
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun m _ => ?_
      split_ifs with hPm
      · rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun r _ => ?_
        have hPm' : P_m m := hPm
        simp only [F, hPm', true_and]
      · symm
        refine Finset.sum_eq_zero fun r _ => ?_
        have hPm' : ¬ P_m m := hPm
        simp only [F, hPm', false_and, ↓reduceIte]
    rw [hL_eq, dyadic_partition_Ioo hW_ge1 hW2_lt_H]
    refine Finset.sum_congr rfl fun s _ => ?_
    have hinner : ∀ m ∈ Finset.Ioc (max (2 ^ s) (W ^ 2)) (min (2 * 2 ^ s) (H - 1)),
        ∑ r ∈ Finset.Ioo (W ^ 2) H, F m r =
        ∑ t ∈ S_dyad, ∑ r ∈ Finset.Ioc (max (2 ^ t) (W ^ 2)) (min (2 * 2 ^ t) (H - 1)), F m r :=
      fun m _ => dyadic_partition_Ioo hW_ge1 hW2_lt_H (F m)
    rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun m _ => ?_
    split_ifs with hPm
    · rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun r _ => ?_
      have hPm' : P_m m := hPm
      simp only [F, hPm', true_and]
    · refine Finset.sum_eq_zero fun r _ => ?_
      have hPm' : ¬ P_m m := hPm
      simp only [F, hPm', false_and, ↓reduceIte]
  let Y_set := (Finset.range (Nat.ceil (4 * L) + 1)).filter (fun t =>
    Real.exp (L ^ (ε / 8)) / 4 ≤ ((2 ^ t : ℕ) : ℝ) ∧
      ((2 ^ t : ℕ) : ℝ) ≤ Real.exp (2 * L ^ (1 / 2 - ε / 8)))
  have hYset_card : (Y_set.card : ℝ) ≤ 5 * L := by
    have h1 : Y_set.card ≤ Nat.ceil (4 * L) + 1 :=
      le_trans (Finset.card_filter_le _ _) (by rw [Finset.card_range])
    have h2 : (Y_set.card : ℝ) ≤ (Nat.ceil (4 * L) : ℝ) + 1 := by exact_mod_cast h1
    have h3 := Nat.ceil_lt_add_one (by linarith : (0 : ℝ) ≤ 4 * L)
    linarith
  let B_int : ℝ :=
    (Y_set.card : ℝ) *
      ((k_div : ℝ) ^ K * Real.sqrt C_Y * (H : ℝ) * (L + 1) ^ (k_div ^ 2) / L ^ (A_Q / 2) +
       L ^ C_β * (k_div : ℝ) ^ K * ((2 * k_div : ℕ) : ℝ) ^ 2 * (H : ℝ) *
         (L + 1) ^ ((2 * k_div) ^ 2 + 2) / Real.sqrt (⌊Real.exp (L ^ (ε / 8))⌋₊ : ℝ))
  have hBint_nonneg : 0 ≤ B_int := by
    refine mul_nonneg (Nat.cast_nonneg _) (add_nonneg ?_ ?_)
    · exact div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _)
        (Real.sqrt_nonneg _)) hHpos.le) (pow_nonneg (by linarith) _)) (Real.rpow_pos_of_pos hLpos _).le
    · exact div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
        (Real.rpow_pos_of_pos hLpos _).le (pow_nonneg (Nat.cast_nonneg _) _))
        (sq_nonneg _)) hHpos.le) (pow_nonneg (by linarith) _)) hsqrt_pos.le
  have hSclean_split :
      |S_clean| ≤
        (∑ s ∈ S_dyad, ∑ t ∈ S_dyad,
          if 4 * 2 ^ s * 2 ^ t * K_sub ≤ H then
            |∑ m ∈ (Finset.Ioc (max (2 ^ s) (W ^ 2)) (min (2 * 2 ^ s) (H - 1))).filter P_m,
              ∑ r ∈ (Finset.Ioc (max (2 ^ t) (W ^ 2)) (min (2 * 2 ^ t) (H - 1))).filter
                  (fun r => m * r < X ∧ P_u (H - m * r)),
                (ArithmeticFunction.moebius m : ℝ) * b r * f_u (H - m * r)|
          else 0) +
        (∑ s ∈ S_dyad, ∑ t ∈ S_dyad,
          if H < 4 * 2 ^ s * 2 ^ t * K_sub then
            |∑ m ∈ (Finset.Ioc (max (2 ^ s) (W ^ 2)) (min (2 * 2 ^ s) (H - 1))).filter P_m,
              ∑ r ∈ (Finset.Ioc (max (2 ^ t) (W ^ 2)) (min (2 * 2 ^ t) (H - 1))).filter
                  (fun r => m * r < X ∧ P_u (H - m * r)),
                (ArithmeticFunction.moebius m : ℝ) * b r * f_u (H - m * r)|
          else 0) := by
    rw [hSclean_dyad]
    calc |∑ s ∈ S_dyad, ∑ t ∈ S_dyad, _|
        ≤ ∑ s ∈ S_dyad, ∑ t ∈ S_dyad,
            |∑ m ∈ (Finset.Ioc (max (2 ^ s) (W ^ 2)) (min (2 * 2 ^ s) (H - 1))).filter P_m,
              ∑ r ∈ (Finset.Ioc (max (2 ^ t) (W ^ 2)) (min (2 * 2 ^ t) (H - 1))).filter
                  (fun r => m * r < X ∧ P_u (H - m * r)),
                (ArithmeticFunction.moebius m : ℝ) * b r * f_u (H - m * r)| :=
          le_trans (Finset.abs_sum_le_sum_abs _ _)
            (Finset.sum_le_sum fun _ _ => Finset.abs_sum_le_sum_abs _ _)
      _ = _ := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun t _ => ?_
          by_cases hle : 4 * 2 ^ s * 2 ^ t * K_sub ≤ H
          · have hnot : ¬ H < 4 * 2 ^ s * 2 ^ t * K_sub := by omega
            simp only [hle, hnot, ↓reduceIte, add_zero]
          · have hgt : H < 4 * 2 ^ s * 2 ^ t * K_sub := by omega
            simp only [hle, hgt, ↓reduceIte, zero_add]
  have hsmall_bound :
      (∑ s ∈ S_dyad, ∑ t ∈ S_dyad,
        if 4 * 2 ^ s * 2 ^ t * K_sub ≤ H then
          |∑ m ∈ (Finset.Ioc (max (2 ^ s) (W ^ 2)) (min (2 * 2 ^ s) (H - 1))).filter P_m,
            ∑ r ∈ (Finset.Ioc (max (2 ^ t) (W ^ 2)) (min (2 * 2 ^ t) (H - 1))).filter
                (fun r => m * r < X ∧ P_u (H - m * r)),
              (ArithmeticFunction.moebius m : ℝ) * b r * f_u (H - m * r)|
        else 0) ≤ (H : ℝ) / L ^ A := by
    have hsb := small_dyadic_boxes_bound_gen (k_div := k_div) (W := W) (K_sub := K_sub) hkd hH hXH
      hW_ge1 hW2_lt_H hK1 (P_m := P_m) (P_mn := fun m r => P_u (H - m * r)) hb hf_u
    refine le_trans (le_of_eq ?_) (le_trans hsb ?_)
    · refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => ?_
      by_cases h : 4 * 2 ^ s * 2 ^ t * K_sub ≤ H
      · simp only [h, ↓reduceIte]
        congr 1
        refine Finset.sum_congr (by ext m; simp only [Finset.mem_filter]) fun m _ =>
          Finset.sum_congr (by ext r; simp only [Finset.mem_filter]) fun _ _ => rfl
      · simp only [h, ↓reduceIte]
    have hsqrtK_ge : L ^ (A + C_β + (E_k : ℝ) + 10) ≤ Real.sqrt (K_sub : ℝ) := by
      have h1 : (L ^ (A + C_β + (E_k : ℝ) + 10)) ^ 2 = L ^ P_K := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hLpos.le]; congr 1; simp only [P_K]; ring
      have h2 := Real.sqrt_le_sqrt (le_trans (le_of_eq h1) hK_ge_rpow)
      rwa [Real.sqrt_sq (Real.rpow_pos_of_pos hLpos _).le] at h2
    have h2Ek_L : (2 : ℝ) ^ E_k ≤ L := by
      have h1 : (2 : ℝ) ^ E_k ≤ 180 * (2 : ℝ) ^ (2 * E_k + 2) * ((2 * k_div : ℕ) : ℝ) ^ 2 := by
        calc (2 : ℝ) ^ E_k ≤ (2 : ℝ) ^ (2 * E_k + 2) := h2Ek_le
          _ = 1 * (2 : ℝ) ^ (2 * E_k + 2) * 1 := by ring
          _ ≤ 180 * (2 : ℝ) ^ (2 * E_k + 2) * ((2 * k_div : ℕ) : ℝ) ^ 2 := by
            refine mul_le_mul (mul_le_mul_of_nonneg_right (by norm_num) (by positivity)) h2kd_ge1 zero_le_one (by positivity)
      exact le_trans h1 hLconst
    rw [div_le_div_iff₀ (Real.sqrt_pos.mpr hKpos) (Real.rpow_pos_of_pos hLpos A)]
    have hLp : (L + 1) ^ (k_div ^ 4 + 6) ≤ (2 : ℝ) ^ E_k * L ^ (E_k : ℝ) :=
      le_trans (pow_le_pow_right₀ (by linarith) (by simp only [E_k]; omega)) hLp1_Ek
    have h1 : L ^ C_β * (L + 1) ^ (k_div ^ 4 + 6) * L ^ A ≤ Real.sqrt (K_sub : ℝ) := by
      calc L ^ C_β * (L + 1) ^ (k_div ^ 4 + 6) * L ^ A
          ≤ L ^ C_β * ((2 : ℝ) ^ E_k * L ^ (E_k : ℝ)) * L ^ A := by gcongr
        _ = (2 : ℝ) ^ E_k * (L ^ C_β * L ^ (E_k : ℝ) * L ^ A) := by ring
        _ ≤ L * (L ^ C_β * L ^ (E_k : ℝ) * L ^ A) := by gcongr
        _ = L ^ (A + C_β + (E_k : ℝ) + 1) := by
            have : L * (L ^ C_β * L ^ (E_k : ℝ) * L ^ A) =
                L ^ (1 : ℝ) * L ^ C_β * L ^ (E_k : ℝ) * L ^ A := by rw [Real.rpow_one]; ring
            rw [this, ← Real.rpow_add hLpos, ← Real.rpow_add hLpos, ← Real.rpow_add hLpos]; congr 1; ring
        _ ≤ L ^ (A + C_β + (E_k : ℝ) + 10) := Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
        _ ≤ Real.sqrt (K_sub : ℝ) := hsqrtK_ge
    calc L ^ C_β * (H : ℝ) * (L + 1) ^ (k_div ^ 4 + 6) * L ^ A
        = (H : ℝ) * (L ^ C_β * (L + 1) ^ (k_div ^ 4 + 6) * L ^ A) := by ring
      _ ≤ (H : ℝ) * Real.sqrt (K_sub : ℝ) := mul_le_mul_of_nonneg_left h1 hHpos.le
  have hpow_ge_H100 : ∀ s ∈ S_dyad, (H : ℝ) ^ ((1 : ℝ) / 100) ≤ ((2 ^ s : ℕ) : ℝ) := by
    intro s hs
    have hs_ge : Nat.log 2 (W ^ 2) ≤ s := (Finset.mem_Icc.mp hs).1
    have hlt : W ^ 2 < 2 ^ (s + 1) := by
      have := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (W ^ 2)
      exact lt_of_lt_of_le this (Nat.pow_le_pow_right (by decide) (Nat.succ_le_succ hs_ge))
    have h2 : ((W ^ 2 : ℕ) : ℝ) ≤ ((2 * 2 ^ s : ℕ) : ℝ) := by
      rw [← pow_succ']; exact_mod_cast hlt.le
    push_cast at h2
    rw [Nat.cast_pow, Nat.cast_ofNat]
    linarith [hW2_ge]
  have hlarge_per : ∀ s ∈ S_dyad, ∀ t ∈ S_dyad,
      (if H < 4 * 2 ^ s * 2 ^ t * K_sub then
        |∑ m ∈ (Finset.Ioc (max (2 ^ s) (W ^ 2)) (min (2 * 2 ^ s) (H - 1))).filter P_m,
          ∑ r ∈ (Finset.Ioc (max (2 ^ t) (W ^ 2)) (min (2 * 2 ^ t) (H - 1))).filter
              (fun r => m * r < X ∧ P_u (H - m * r)),
            (ArithmeticFunction.moebius m : ℝ) * b r * f_u (H - m * r)|
      else 0) ≤ (K_sub : ℝ) ^ 2 * B_int +
        5 * L ^ C_β * (H : ℝ) * (L + 1) ^ (k_div ^ 4 + 4) / Real.sqrt (K_sub : ℝ) := by
    intro s hs t ht
    split_ifs with hlarge
    · have hM_H100 : (H : ℝ) ^ ((1 : ℝ) / 100) ≤ ((2 ^ s : ℕ) : ℝ) := hpow_ge_H100 s hs
      have hN_H100 : (H : ℝ) ^ ((1 : ℝ) / 100) ≤ ((2 ^ t : ℕ) : ℝ) := hpow_ge_H100 t ht
      have hKM : K_sub ≤ 2 ^ s := by exact_mod_cast le_trans hK_le_H100 hM_H100
      have hKN : K_sub ≤ 2 ^ t := by exact_mod_cast le_trans hK_le_H100 hN_H100
      have hinner_box := large_dyadic_box_bound_gen (k_div := k_div) (H := H) (X := X) (M := 2 ^ s) (N₀ := 2 ^ t)
        (lo_M := max (2 ^ s) (W ^ 2)) (hi_M := min (2 * 2 ^ s) (H - 1))
        (lo_N := max (2 ^ t) (W ^ 2)) (hi_N := min (2 * 2 ^ t) (H - 1))
        (K_sub := K_sub) (C_β := C_β) (B_int := B_int) (P_m := P_m) (P_u := P_u)
        hkd hH hXH hK1 hKM hKN (le_max_left _ _) (min_le_left _ _) (le_max_left _ _) (min_le_left _ _)
        hBint_nonneg hb hf_u (fun M₁ M₂ N₁ N₂ hMM1 hM12 hM2 hNN1 hN12 hN2 hM2N2 => by
          have hMN_le : 2 ^ s * 2 ^ t ≤ M₂ * N₂ :=
            Nat.mul_le_mul (le_trans hMM1 hM12.le) (le_trans hNN1 hN12.le)
          have hSY_box : ∀ tY ∈ Y_set,
              let Y := 2 ^ tY
              let A_Y := (Finset.Icc Y (4 * Y)).filter isActiveProd
              ∑ q ∈ Finset.Icc 1 H,
                ‖∑ a ∈ A_Y,
                  ∑ m ∈ (Finset.Ioc M₁ M₂).filter (fun m => (m = 1 ∨ z < (m.minFac : ℝ)) ∧ Nat.Coprime m H),
                    ∑ n ∈ (Finset.Ioc N₁ N₂).filter (fun n => H - m * n = a * q),
                      ((η ((a : ℝ) / (Y : ℝ)) * (ArithmeticFunction.moebius m : ℝ)) : ℂ) * (b n : ℂ)‖ ^ 2 ≤
                C_Y * (((2 ^ s : ℕ) : ℝ) * ((2 ^ t : ℕ) : ℝ)) * (Y : ℝ) / L ^ A_Q := by
            intro tY htY
            rcases (Finset.mem_filter.mp htY).2 with ⟨hY_lo, hY_hi⟩
            have hY1 : 1 ≤ 2 ^ tY := Nat.one_le_pow tY 2 (by decide)
            have hH_le_YMN : (H : ℝ) ≤ ((2 ^ tY : ℕ) : ℝ) * ((2 ^ s : ℕ) : ℝ) * ((2 ^ t : ℕ) : ℝ) := by
              have h4K : 4 * (K_sub : ℝ) ≤ ((2 ^ tY : ℕ) : ℝ) := by linarith [h16K_le_exp, hY_lo]
              have hhl : (H : ℝ) ≤ 4 * ((2 ^ s : ℕ) : ℝ) * ((2 ^ t : ℕ) : ℝ) * (K_sub : ℝ) := by
                exact_mod_cast hlarge.le
              calc (H : ℝ) ≤ 4 * (K_sub : ℝ) * (((2 ^ s : ℕ) : ℝ) * ((2 ^ t : ℕ) : ℝ)) := by linarith
                _ ≤ ((2 ^ tY : ℕ) : ℝ) * (((2 ^ s : ℕ) : ℝ) * ((2 ^ t : ℕ) : ℝ)) :=
                    mul_le_mul_of_nonneg_right h4K (by positivity)
                _ = ((2 ^ tY : ℕ) : ℝ) * ((2 ^ s : ℕ) : ℝ) * ((2 ^ t : ℕ) : ℝ) := by ring
            exact hSY_all (2 ^ s) (2 ^ t) M₁ M₂ N₁ N₂ (2 ^ tY)
              hM_H100 hN_H100 hMM1 hM12.le hM2 hNN1 hN12.le hN2 hM2N2 hY1 hY_lo hY_hi hH_le_YMN
          have hram := ramare_box_bound_gen (k_div := k_div) (M := 2 ^ s) (N₀ := 2 ^ t) (M₁ := M₁) (M₂ := M₂)
            (N₁ := N₁) (N₂ := N₂) (A_Q := A_Q) (C_Y := C_Y)
            hkd hH hε0 hε1 hK hCY hMN_le hM2N2 hJp
            hη_supp hη_range hη_part hb hf_q_abs hexp_ge2 hexp_lt hramare_pos hramare_neg hSY_box
          refine le_trans (le_of_eq ?_) hram
          congr 1
          refine Finset.sum_congr (by ext m; simp only [Finset.mem_filter, P_m]; exact Iff.rfl) fun m _ =>
            Finset.sum_congr rfl fun n _ => ite_congr (propext Iff.rfl) (fun _ => rfl) (fun _ => rfl))
      refine le_trans (le_of_eq ?_) hinner_box
      congr 1
      refine Finset.sum_congr (by ext m; simp only [Finset.mem_filter]) fun m _ =>
        Finset.sum_congr (by ext r; simp only [Finset.mem_filter]) fun _ _ => rfl
    · exact add_nonneg (mul_nonneg (sq_nonneg _) hBint_nonneg) (by positivity)
  have hlarge_bound :
      (∑ s ∈ S_dyad, ∑ t ∈ S_dyad,
        if H < 4 * 2 ^ s * 2 ^ t * K_sub then
          |∑ m ∈ (Finset.Ioc (max (2 ^ s) (W ^ 2)) (min (2 * 2 ^ s) (H - 1))).filter P_m,
            ∑ r ∈ (Finset.Ioc (max (2 ^ t) (W ^ 2)) (min (2 * 2 ^ t) (H - 1))).filter
                (fun r => m * r < X ∧ P_u (H - m * r)),
              (ArithmeticFunction.moebius m : ℝ) * b r * f_u (H - m * r)|
        else 0) ≤ ((k_div : ℝ) ^ K * (Real.sqrt C_Y + 1) + 1) * (H : ℝ) / L ^ A := by
    have hsum1 :
        ∑ s ∈ S_dyad, ∑ t ∈ S_dyad,
          (if H < 4 * 2 ^ s * 2 ^ t * K_sub then
            |∑ m ∈ (Finset.Ioc (max (2 ^ s) (W ^ 2)) (min (2 * 2 ^ s) (H - 1))).filter P_m,
              ∑ r ∈ (Finset.Ioc (max (2 ^ t) (W ^ 2)) (min (2 * 2 ^ t) (H - 1))).filter
                  (fun r => m * r < X ∧ P_u (H - m * r)),
                (ArithmeticFunction.moebius m : ℝ) * b r * f_u (H - m * r)|
          else 0) ≤
        (S_dyad.card : ℝ) ^ 2 * ((K_sub : ℝ) ^ 2 * B_int +
          5 * L ^ C_β * (H : ℝ) * (L + 1) ^ (k_div ^ 4 + 4) / Real.sqrt (K_sub : ℝ)) := by
      calc ∑ s ∈ S_dyad, ∑ t ∈ S_dyad, _
          ≤ ∑ _s ∈ S_dyad, ∑ _t ∈ S_dyad, ((K_sub : ℝ) ^ 2 * B_int +
              5 * L ^ C_β * (H : ℝ) * (L + 1) ^ (k_div ^ 4 + 4) / Real.sqrt (K_sub : ℝ)) :=
            Finset.sum_le_sum fun s hs => Finset.sum_le_sum fun t ht => hlarge_per s hs t ht
        _ = (S_dyad.card : ℝ) ^ 2 * ((K_sub : ℝ) ^ 2 * B_int +
              5 * L ^ C_β * (H : ℝ) * (L + 1) ^ (k_div ^ 4 + 4) / Real.sqrt (K_sub : ℝ)) := by
            rw [Finset.sum_const, nsmul_eq_mul, Finset.sum_const, nsmul_eq_mul]; ring
    have halg := typeII_large_algebra_gk (k_div := k_div) (K := K) (ε := ε) (C_β := C_β) (A := A) (C_Y := C_Y)
      hkd hH hCY (Nat.cast_nonneg S_dyad.card) hKpos (Nat.cast_nonneg Y_set.card)
      hLbase hSdyad_card hK_ge_rpow hK_le_2rpow hYset_card hsqrt_floor_ge
    exact le_trans hsum1 halg
  have hSorig_le : |S_orig| ≤ |S_orig - S_cop| + |S_cop - S_clean| + |S_clean| := by
    have h1 := abs_add_le (S_orig - S_cop) S_cop
    rw [sub_add_cancel] at h1
    have h2 := abs_add_le (S_cop - S_clean) S_clean
    rw [sub_add_cancel] at h2
    linarith
  have htot :
      (H : ℝ) / L ^ A + (H : ℝ) / L ^ A +
        ((H : ℝ) / L ^ A + ((k_div : ℝ) ^ K * (Real.sqrt C_Y + 1) + 1) * (H : ℝ) / L ^ A) =
      ((k_div : ℝ) ^ K * (Real.sqrt C_Y + 1) + 4) * (H : ℝ) / L ^ A := by ring
  linarith [hSorig_le, hstep1, hstep2, hSclean_split, hsmall_bound, hlarge_bound, htot]

end ShiftedPrimeWindow
