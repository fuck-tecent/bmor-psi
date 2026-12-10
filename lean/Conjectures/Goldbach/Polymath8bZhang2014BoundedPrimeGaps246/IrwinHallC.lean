import Conjectures.Goldbach.Polymath8bZhang2014BoundedPrimeGaps246.IrwinHallB

namespace Polymath246
noncomputable section
open Finset BigOperators


private lemma blk4_VoffB_eval_bulk {Q : ℕ} (b : Fin 48 → ℕ)
    (hb : ∀ j : Fin 48, b j < N_bin * Q)
    (hnN : (∑ j : Fin 48, b j) / Q < N_bin)
    (hrQ : (∑ j : Fin 48, b j) % Q + 50 ≤ Q) (c1 c2 : ℕ) :
    blk4_VoffB Q b c1 c2 =
      (if (c1 / Q, c2 / Q) ∈ optIIPairs ((∑ j : Fin 48, b j) / Q) then
        blk4_acoef2 Q ((∑ j : Fin 48, b j) / Q) ((∑ j : Fin 48, b j) % Q) (c1 / Q) (c1 % Q) *
          blk4_acoef2 Q ((∑ j : Fin 48, b j) / Q) ((∑ j : Fin 48, b j) % Q) (c2 / Q) (c2 % Q)
       else 0) * ∏ j : Fin 48, (g2Fn (b j / Q) : ℝ) := by
  unfold blk4_VoffB
  simp only [hb, hnN, hrQ, and_self, implies_true, ↓reduceIte]

private lemma blk4_sum_c_VoffB {Q : ℕ} (hQ : 100 ≤ Q) (b : Fin 48 → ℕ)
    (hb : ∀ j : Fin 48, b j < N_bin * Q) :
    (∑ c2 ∈ Finset.range ((N_bin + m0_bin) * Q), ∑ c1 ∈ Finset.range ((N_bin + m0_bin) * Q),
      blk4_VoffB Q b c1 c2) =
      if (∑ j : Fin 48, b j) / Q < N_bin then
        blk4_woff Q ((∑ j : Fin 48, b j) / Q) ((∑ j : Fin 48, b j) % Q) *
          ∏ j : Fin 48, (g2Fn (b j / Q) : ℝ)
      else 0 := by
  by_cases hnN : (∑ j : Fin 48, b j) / Q < N_bin
  · by_cases hrQ : (∑ j : Fin 48, b j) % Q + 50 ≤ Q
    · rw [Finset.sum_comm]
      rw [Finset.sum_congr rfl (fun c1 (_ : c1 ∈ Finset.range ((N_bin + m0_bin) * Q)) =>
        Finset.sum_congr rfl (fun c2 (_ : c2 ∈ Finset.range ((N_bin + m0_bin) * Q)) =>
          blk4_VoffB_eval_bulk b hb hnN hrQ c1 c2))]
      simp only [← Finset.sum_mul]
      rw [blk4_double_c_sum (by omega : 1 ≤ Q)]
      simp only [hnN, ↓reduceIte]
      unfold blk4_woff
      simp only [hrQ, ↓reduceIte]
      congr 1
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [blk4_sum_acoef2 hQ hrQ, blk4_sum_acoef2 hQ hrQ]
    · have hzero : ∀ c2 ∈ Finset.range ((N_bin + m0_bin) * Q),
          (∑ c1 ∈ Finset.range ((N_bin + m0_bin) * Q), blk4_VoffB Q b c1 c2) = 0 := by
        intro c2 _
        refine Finset.sum_eq_zero fun c1 _ => ?_
        unfold blk4_VoffB
        simp only [hrQ, and_false, ↓reduceIte]
      rw [Finset.sum_congr rfl hzero, Finset.sum_const_zero]
      simp only [hnN, ↓reduceIte]
      unfold blk4_woff
      simp only [hrQ, ↓reduceIte, zero_mul]
  · have hzero : ∀ c2 ∈ Finset.range ((N_bin + m0_bin) * Q),
        (∑ c1 ∈ Finset.range ((N_bin + m0_bin) * Q), blk4_VoffB Q b c1 c2) = 0 := by
      intro c2 _
      refine Finset.sum_eq_zero fun c1 _ => ?_
      unfold blk4_VoffB
      simp only [hnN, false_and, and_false, ↓reduceIte]
    rw [Finset.sum_congr rfl hzero, Finset.sum_const_zero]
    simp only [hnN, ↓reduceIte]

private lemma blk4_sum_Voff_eq {Q : ℕ} (hQ : 100 ≤ Q) (m1 : Fin 50) (z : Fin 49) :
    (∑ q ∈ Fintype.piFinset (fun _ : Fin 50 => Finset.range ((N_bin + m0_bin) * Q)),
      blk4_VoffB Q (Fin.removeNth z (Fin.removeNth m1 q)) (q m1) (Fin.removeNth m1 q z)) =
    ∑ n ∈ Finset.range N_bin, ∑ mu ∈ Finset.range 48,
      (if mu ≤ n then (dConv 48 (n - mu) : ℝ) *
        ∑ r0 ∈ Finset.range Q, blk4_woff Q n r0 * (irwinHallCount 48 Q (mu * Q + r0) : ℝ)
       else 0) := by
  have hQ0 : 1 ≤ Q := by omega
  rw [blk4_sum_pi_split m1 (fun q =>
    blk4_VoffB Q (Fin.removeNth z (Fin.removeNth m1 q)) (q m1) (Fin.removeNth m1 q z))]
  simp only [Fin.removeNth_insertNth, Fin.insertNth_apply_same]
  rw [Finset.sum_product_right]
  dsimp only
  rw [blk4_sum_pi_split z (fun q' =>
    ∑ c1 ∈ Finset.range ((N_bin + m0_bin) * Q), blk4_VoffB Q (Fin.removeNth z q') c1 (q' z))]
  simp only [Fin.removeNth_insertNth, Fin.insertNth_apply_same]
  rw [Finset.sum_product_right]
  dsimp only
  have hsub : Fintype.piFinset (fun _ : Fin 48 => Finset.range (N_bin * Q)) ⊆
      Fintype.piFinset (fun _ : Fin 48 => Finset.range ((N_bin + m0_bin) * Q)) := by
    intro b hb
    refine Fintype.mem_piFinset.mpr fun j => mem_range.mpr ?_
    have h1 : b j < N_bin * Q := mem_range.mp (Fintype.mem_piFinset.mp hb j)
    have h2 : N_bin * Q ≤ (N_bin + m0_bin) * Q := Nat.mul_le_mul_right Q (by omega)
    omega
  have hzero : ∀ b ∈ Fintype.piFinset (fun _ : Fin 48 => Finset.range ((N_bin + m0_bin) * Q)),
      b ∉ Fintype.piFinset (fun _ : Fin 48 => Finset.range (N_bin * Q)) →
      (∑ c2 ∈ Finset.range ((N_bin + m0_bin) * Q),
        ∑ c1 ∈ Finset.range ((N_bin + m0_bin) * Q), blk4_VoffB Q b c1 c2) = 0 := by
    intro b _ hbnot
    have hex : ∃ j : Fin 48, ¬ (b j < N_bin * Q) := by
      by_contra hall
      push Not at hall
      exact hbnot (Fintype.mem_piFinset.mpr fun j => mem_range.mpr (hall j))
    obtain ⟨j0, hj0⟩ := hex
    have hnot : ¬ (∀ j : Fin 48, b j < N_bin * Q) := fun hall => hj0 (hall j0)
    refine Finset.sum_eq_zero fun c2 _ => Finset.sum_eq_zero fun c1 _ => ?_
    unfold blk4_VoffB
    simp only [hnot, false_and, ↓reduceIte]
  rw [← Finset.sum_subset hsub hzero]
  rw [Finset.sum_congr rfl (fun b hb => blk4_sum_c_VoffB hQ b
    (fun j => mem_range.mp (Fintype.mem_piFinset.mp hb j)))]
  have hcongr : ∀ b ∈ Fintype.piFinset (fun _ : Fin 48 => Finset.range (N_bin * Q)),
      (if (∑ j : Fin 48, b j) / Q < N_bin then
        blk4_woff Q ((∑ j : Fin 48, b j) / Q) ((∑ j : Fin 48, b j) % Q) *
          ∏ j : Fin 48, (g2Fn (b j / Q) : ℝ) else 0) =
      (if (∑ j : Fin 48, b j / Q) + (∑ j : Fin 48, b j % Q) / Q < N_bin then
        blk4_woff Q ((∑ j : Fin 48, b j / Q) + (∑ j : Fin 48, b j % Q) / Q)
          ((∑ j : Fin 48, b j % Q) % Q) *
          ∏ j : Fin 48, (g2Fn (b j / Q) : ℝ) else 0) := by
    intro b _
    obtain ⟨h1, h2⟩ := blk4_div_mod_sum 48 Q hQ0 b
    rw [h1, h2]
  rw [Finset.sum_congr rfl hcongr]
  rw [blk4_sum_QBox_bij 48 Q hQ0 (fun p =>
    if (∑ j : Fin 48, p.1 j) + (∑ j : Fin 48, p.2 j) / Q < N_bin then
      blk4_woff Q ((∑ j : Fin 48, p.1 j) + (∑ j : Fin 48, p.2 j) / Q)
        ((∑ j : Fin 48, p.2 j) % Q) * ∏ j : Fin 48, (g2Fn (p.1 j) : ℝ)
    else 0)]
  exact blk4_sum_ABox_RBox_general 48 Q (by omega) hQ0 (fun n r0 => blk4_woff Q n r0)

/-! ### Matching bin values against GStep products -/

private lemma blk4_removeNth_apply {k : ℕ} (m : Fin (k + 1)) (f : Fin (k + 1) → ℕ) (j : Fin k) :
    Fin.removeNth m f j = f (m.succAbove j) := rfl

private lemma blk4_hStep_nonneg (s : ℝ) : 0 ≤ hStep s := by
  unfold hStep
  split_ifs
  · exact Nat.cast_nonneg _
  · exact le_rfl

private lemma blk4_gStep_nonneg (t : ℝ) : 0 ≤ gStep t := by
  unfold gStep
  split_ifs
  · exact Nat.cast_nonneg _
  · exact le_rfl

private lemma blk4_GStep_nonneg (m : Fin 50) (t : Fin 50 → ℝ) : 0 ≤ GStep m t := by
  unfold GStep
  exact mul_nonneg (blk4_hStep_nonneg _) (Finset.prod_nonneg fun _ _ => blk4_gStep_nonneg _)

private lemma blk4_erase_eq_image (m : Fin 50) :
    (Finset.univ : Finset (Fin 50)).erase m = Finset.univ.image m.succAbove := by
  ext i
  simp only [mem_erase, mem_univ, and_true, mem_image, true_and]
  exact ⟨fun hne => Fin.exists_succAbove_eq hne, fun ⟨j, hj⟩ => hj ▸ m.succAbove_ne j⟩

private lemma blk4_sum_erase_eq {α : Type*} [AddCommMonoid α] (m : Fin 50) (f : Fin 50 → α) :
    (∑ l ∈ (Finset.univ : Finset (Fin 50)).erase m, f l) = ∑ j : Fin 49, f (m.succAbove j) := by
  rw [blk4_erase_eq_image m,
    Finset.sum_image (fun _ _ _ _ h => Fin.succAbove_right_injective h)]

private lemma blk4_prod_erase_eq {α : Type*} [CommMonoid α] (m : Fin 50) (f : Fin 50 → α) :
    (∏ l ∈ (Finset.univ : Finset (Fin 50)).erase m, f l) = ∏ j : Fin 49, f (m.succAbove j) := by
  rw [blk4_erase_eq_image m,
    Finset.prod_image (fun _ _ _ _ h => Fin.succAbove_right_injective h)]

private lemma blk4_GStep_eq_Fin49 (R : ℕ) (m : Fin 50) (u : Fin 50 → ℕ) :
    GStep m (tOf R u) =
      hStep (∑ j : Fin 49, Real.log (u (m.succAbove j) : ℝ) / Real.log (R : ℝ)) *
        ∏ j : Fin 49, gStep (Real.log (u (m.succAbove j) : ℝ) / Real.log (R : ℝ)) := by
  unfold GStep tOf
  rw [blk4_sum_erase_eq m (fun l => Real.log (u l : ℝ) / Real.log (R : ℝ)),
    blk4_prod_erase_eq m (fun l => gStep (Real.log (u l : ℝ) / Real.log (R : ℝ)))]

private lemma blk4_erase2_eq_image (m1 : Fin 50) (z : Fin 49) :
    ((Finset.univ : Finset (Fin 50)).erase m1).erase (m1.succAbove z) =
      Finset.univ.image (fun j : Fin 48 => m1.succAbove (z.succAbove j)) := by
  ext i
  simp only [mem_erase, mem_univ, and_true, mem_image, true_and]
  constructor
  · rintro ⟨hi2, hi1⟩
    obtain ⟨y, rfl⟩ := Fin.exists_succAbove_eq hi1
    have hyz : y ≠ z := fun h => hi2 (by rw [h])
    obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hyz
    exact ⟨j, rfl⟩
  · rintro ⟨j, rfl⟩
    refine ⟨fun hcon => (z.succAbove_ne j) (Fin.succAbove_right_injective hcon), m1.succAbove_ne _⟩

private lemma blk4_GStep_pair_eq (R : ℕ) (m1 : Fin 50) (z : Fin 49) (u : Fin 50 → ℕ) :
    GStep m1 (tOf R u) * GStep (m1.succAbove z) (tOf R u) =
      (hStep (∑ l ∈ (Finset.univ : Finset (Fin 50)).erase m1,
          Real.log (u l : ℝ) / Real.log (R : ℝ)) *
        gStep (Real.log (u (m1.succAbove z) : ℝ) / Real.log (R : ℝ))) *
      ((hStep (∑ l ∈ (Finset.univ : Finset (Fin 50)).erase (m1.succAbove z),
          Real.log (u l : ℝ) / Real.log (R : ℝ)) *
        gStep (Real.log (u m1 : ℝ) / Real.log (R : ℝ))) *
      (∏ j : Fin 48, gStep (Real.log (u (m1.succAbove (z.succAbove j)) : ℝ) /
        Real.log (R : ℝ))) ^ 2) := by
  unfold GStep tOf
  have hm2_ne : m1.succAbove z ≠ m1 := m1.succAbove_ne z
  have hprod1 : (∏ l ∈ (Finset.univ : Finset (Fin 50)).erase m1,
        gStep (Real.log (u l : ℝ) / Real.log (R : ℝ))) =
      gStep (Real.log (u (m1.succAbove z) : ℝ) / Real.log (R : ℝ)) *
        ∏ l ∈ ((Finset.univ : Finset (Fin 50)).erase m1).erase (m1.succAbove z),
          gStep (Real.log (u l : ℝ) / Real.log (R : ℝ)) :=
    (Finset.mul_prod_erase _ _ (mem_erase.mpr ⟨hm2_ne, mem_univ _⟩)).symm
  have hprod2 : (∏ l ∈ (Finset.univ : Finset (Fin 50)).erase (m1.succAbove z),
        gStep (Real.log (u l : ℝ) / Real.log (R : ℝ))) =
      gStep (Real.log (u m1 : ℝ) / Real.log (R : ℝ)) *
        ∏ l ∈ ((Finset.univ : Finset (Fin 50)).erase m1).erase (m1.succAbove z),
          gStep (Real.log (u l : ℝ) / Real.log (R : ℝ)) := by
    rw [Finset.erase_right_comm]
    exact (Finset.mul_prod_erase _ _ (mem_erase.mpr ⟨Ne.symm hm2_ne, mem_univ _⟩)).symm
  have hprodE : (∏ l ∈ ((Finset.univ : Finset (Fin 50)).erase m1).erase (m1.succAbove z),
        gStep (Real.log (u l : ℝ) / Real.log (R : ℝ))) =
      ∏ j : Fin 48, gStep (Real.log (u (m1.succAbove (z.succAbove j)) : ℝ) /
        Real.log (R : ℝ)) := by
    rw [blk4_erase2_eq_image m1 z,
      Finset.prod_image (fun a _ b _ hab =>
        Fin.succAbove_right_injective (Fin.succAbove_right_injective hab))]
  rw [hprod1, hprod2, hprodE]
  ring

private lemma blk4_hStep_special {Q R : ℕ} (hQ : 100 ≤ Q) (hR : 2 ≤ R)
    {s : Finset (Fin 50)} (hcard : s.card = 49) (hne : s.Nonempty)
    (uu : Fin 50 → ℕ) (qq : Fin 50 → ℕ)
    (hu1 : ∀ l ∈ s, 1 ≤ uu l) (hq : ∀ l ∈ s, qbin Q R (uu l) = qq l)
    {n r i w S c : ℕ}
    (hS : n * Q + r = S) (hc : i * Q + w = c) (hsum : (∑ l ∈ s, qq l) = c + S)
    (hrQ : r + 50 ≤ Q) (hw : w < Q) (hni : n + 1 + i < N_bin)
    (hstrip : w + 50 + r < Q ∨ Q ≤ r + w) :
    hStep (∑ l ∈ s, Real.log (uu l : ℝ) / Real.log (R : ℝ)) =
      (hPolyNat (if r + w < Q then n + i else n + 1 + i) : ℝ) := by
  have e1 : (n + i) * Q = n * Q + i * Q := by ring
  have e2 : (n + i + 1) * Q = n * Q + i * Q + Q := by ring
  have e3 : (n + 1 + i) * Q = n * Q + i * Q + Q := by ring
  have e4 : (n + 1 + i + 1) * Q = n * Q + i * Q + Q + Q := by ring
  by_cases hrw : r + w < Q
  · simp only [hrw, ↓reduceIte]
    exact blk4_hStep_of_sum_qbin s hne (by omega) hR (by omega) uu hu1 qq hq
      (by rw [hsum]; omega) (by rw [hsum, hcard]; omega)
  · simp only [hrw, ↓reduceIte]
    exact blk4_hStep_of_sum_qbin s hne (by omega) hR (by omega) uu hu1 qq hq
      (by rw [hsum]; omega) (by rw [hsum, hcard]; omega)

private lemma blk4_Vdiag_le_GStep {Q R M W : ℕ} (hQ : 100 ≤ Q) (hR : 2 ≤ R) (m : Fin 50)
    (q : Fin 50 → ℕ) (u : Fin 50 → ℕ)
    (hu : u ∈ TZPS.SqfTupleBox 50 M W) (hqu : ∀ l : Fin 50, qbin Q R (u l) = q l) :
    blk4_VdiagB Q (Fin.removeNth m q) (q m) ≤ GStep m (tOf R u) * GStep m (tOf R u) := by
  have hQ1 : 1 ≤ Q := by omega
  have hu_box := TZPS.mem_SqfTupleBox_iff.mp hu
  unfold blk4_VdiagB
  split_ifs with hcond
  · obtain ⟨hbulk, hnN, hrQ, -⟩ := hcond
    rw [blk4_GStep_eq_Fin49 R m u]
    have hh : hStep (∑ j : Fin 49, Real.log (u (m.succAbove j) : ℝ) / Real.log (R : ℝ)) =
        (hPolyNat ((∑ j : Fin 49, Fin.removeNth m q j) / Q) : ℝ) := by
      refine blk4_hStep_of_sum_qbin (n := (∑ j : Fin 49, Fin.removeNth m q j) / Q)
        Finset.univ Finset.univ_nonempty hQ1 hR hnN
        (fun j => u (m.succAbove j)) (fun j _ => (hu_box (m.succAbove j)).1)
        (fun j => Fin.removeNth m q j) (fun j _ => hqu (m.succAbove j)) ?_ ?_
      · exact Nat.div_mul_le_self _ _
      · have hcard : (Finset.univ : Finset (Fin 49)).card = 49 := by simp
        have hdm := Nat.div_add_mod' (∑ j : Fin 49, Fin.removeNth m q j) Q
        have hre : ((∑ j : Fin 49, Fin.removeNth m q j) / Q + 1) * Q =
            (∑ j : Fin 49, Fin.removeNth m q j) / Q * Q + Q := by ring
        rw [hcard]
        omega
    have hg : ∀ j : Fin 49,
        gStep (Real.log (u (m.succAbove j) : ℝ) / Real.log (R : ℝ)) =
          (gInt.getD (Fin.removeNth m q j / Q) 0 : ℝ) := fun j =>
      blk4_gStep_of_qbin hQ1 hR (hu_box (m.succAbove j)).1 (hqu (m.succAbove j)) (hbulk j)
    rw [hh, Finset.prod_congr rfl (fun j _ => hg j)]
    have hg2 : ∀ j : Fin 49, ((g2Fn (Fin.removeNth m q j / Q) : ℕ) : ℝ) =
        (gInt.getD (Fin.removeNth m q j / Q) 0 : ℝ) * (gInt.getD (Fin.removeNth m q j / Q) 0 : ℝ) := by
      intro j
      unfold g2Fn
      push_cast
      ring
    rw [Finset.prod_congr rfl (fun j _ => hg2 j), Finset.prod_mul_distrib]
    exact le_of_eq (by ring)
  · exact mul_self_nonneg _

private lemma blk4_optII_bound {n i : ℕ} (hn : n < N_bin) (h : i < N_bin - n - 1) :
    n + 1 + i < N_bin := by
  omega

private lemma blk4_succ_le_of_add_lt {a b c : ℕ} (h : a + 1 + b < c) : b + 1 ≤ c := by
  omega

private lemma blk4_lt_mul_of_div_succ_le {a Q NB : ℕ} (hQ : 0 < Q) (h : a / Q + 1 ≤ NB) :
    a < NB * Q := by
  have h0 : a < a / Q * Q + Q := Nat.lt_div_mul_add hQ
  have h1 : (a / Q + 1) * Q ≤ NB * Q := Nat.mul_le_mul_right Q h
  have h2 : (a / Q + 1) * Q = a / Q * Q + Q := by ring
  omega

private lemma blk4_Voff_le_GStep {Q R M W : ℕ} (hQ : 100 ≤ Q) (hR : 2 ≤ R)
    (m1 : Fin 50) (z : Fin 49) (q : Fin 50 → ℕ) (u : Fin 50 → ℕ)
    (hu : u ∈ TZPS.SqfTupleBox 50 M W) (hqu : ∀ l : Fin 50, qbin Q R (u l) = q l) :
    blk4_VoffB Q (Fin.removeNth z (Fin.removeNth m1 q)) (q m1) (Fin.removeNth m1 q z) ≤
      GStep m1 (tOf R u) * GStep (m1.succAbove z) (tOf R u) := by
  have hQ1 : 1 ≤ Q := by omega
  have hu_box := TZPS.mem_SqfTupleBox_iff.mp hu
  have hGnn : 0 ≤ GStep m1 (tOf R u) * GStep (m1.succAbove z) (tOf R u) :=
    mul_nonneg (blk4_GStep_nonneg _ _) (blk4_GStep_nonneg _ _)
  have hcard1 : ((Finset.univ : Finset (Fin 50)).erase m1).card = 49 := by
    rw [Finset.card_erase_of_mem (mem_univ m1)]; simp
  have hcard2 : ((Finset.univ : Finset (Fin 50)).erase (m1.succAbove z)).card = 49 := by
    rw [Finset.card_erase_of_mem (mem_univ _)]; simp
  have hne1 : ((Finset.univ : Finset (Fin 50)).erase m1).Nonempty :=
    Finset.card_pos.mp (by rw [hcard1]; omega)
  have hne2 : ((Finset.univ : Finset (Fin 50)).erase (m1.succAbove z)).Nonempty :=
    Finset.card_pos.mp (by rw [hcard2]; omega)
  have hA : (∑ l ∈ (Finset.univ : Finset (Fin 50)).erase m1, q l) =
      Fin.removeNth m1 q z + ∑ j : Fin 48, Fin.removeNth z (Fin.removeNth m1 q) j := by
    rw [blk4_sum_erase_eq m1 q]
    exact Fin.sum_univ_succAbove (fun j => q (m1.succAbove j)) z
  have htot : (∑ l : Fin 50, q l) =
      q m1 + (Fin.removeNth m1 q z + ∑ j : Fin 48, Fin.removeNth z (Fin.removeNth m1 q) j) := by
    rw [Fin.sum_univ_succAbove q m1]
    exact congrArg (fun x => q m1 + x) (Fin.sum_univ_succAbove (fun j => q (m1.succAbove j)) z)
  have hB0 : Fin.removeNth m1 q z +
      (∑ l ∈ (Finset.univ : Finset (Fin 50)).erase (m1.succAbove z), q l) = ∑ l : Fin 50, q l :=
    Finset.add_sum_erase Finset.univ q (mem_univ _)
  have hB : (∑ l ∈ (Finset.univ : Finset (Fin 50)).erase (m1.succAbove z), q l) =
      q m1 + ∑ j : Fin 48, Fin.removeNth z (Fin.removeNth m1 q) j := by omega
  unfold blk4_VoffB
  split_ifs with hcond hpair
  · obtain ⟨hbulk, hnN, hrQ⟩ := hcond
    have hpair' := blk4_mem_optIIPairs.mp hpair
    dsimp only at hpair'
    have hi1N : (∑ j : Fin 48, Fin.removeNth z (Fin.removeNth m1 q) j) / Q + 1 + q m1 / Q < N_bin :=
      blk4_optII_bound hnN hpair'.1
    have hi2N : (∑ j : Fin 48, Fin.removeNth z (Fin.removeNth m1 q) j) / Q + 1 +
        Fin.removeNth m1 q z / Q < N_bin := blk4_optII_bound hnN hpair'.2.1
    have hmodS : (∑ j : Fin 48, Fin.removeNth z (Fin.removeNth m1 q) j) % Q < Q :=
      Nat.mod_lt _ (by omega)
    have hmod1 : q m1 % Q < Q := Nat.mod_lt _ (by omega)
    have hmod2 : Fin.removeNth m1 q z % Q < Q := Nat.mod_lt _ (by omega)
    have hdm1 := Nat.div_add_mod' (q m1) Q
    have hdm2 := Nat.div_add_mod' (Fin.removeNth m1 q z) Q
    have hdmS := Nat.div_add_mod' (∑ j : Fin 48, Fin.removeNth z (Fin.removeNth m1 q) j) Q
    have hc1lt : q m1 < N_bin * Q :=
      blk4_lt_mul_of_div_succ_le (by omega) (blk4_succ_le_of_add_lt hi1N)
    have hc2lt : Fin.removeNth m1 q z < N_bin * Q :=
      blk4_lt_mul_of_div_succ_le (by omega) (blk4_succ_le_of_add_lt hi2N)
    by_cases hs1 : q m1 % Q + 50 + (∑ j : Fin 48, Fin.removeNth z (Fin.removeNth m1 q) j) % Q < Q ∨
        Q ≤ (∑ j : Fin 48, Fin.removeNth z (Fin.removeNth m1 q) j) % Q + q m1 % Q
    · by_cases hs2 : Fin.removeNth m1 q z % Q + 50 +
          (∑ j : Fin 48, Fin.removeNth z (Fin.removeNth m1 q) j) % Q < Q ∨
          Q ≤ (∑ j : Fin 48, Fin.removeNth z (Fin.removeNth m1 q) j) % Q +
            Fin.removeNth m1 q z % Q
      · rw [blk4_GStep_pair_eq R m1 z u]
        have ha1 : blk4_acoef2 Q ((∑ j : Fin 48, Fin.removeNth z (Fin.removeNth m1 q) j) / Q)
            ((∑ j : Fin 48, Fin.removeNth z (Fin.removeNth m1 q) j) % Q) (q m1 / Q) (q m1 % Q) =
            (hPolyNat (if (∑ j : Fin 48, Fin.removeNth z (Fin.removeNth m1 q) j) % Q + q m1 % Q < Q
              then (∑ j : Fin 48, Fin.removeNth z (Fin.removeNth m1 q) j) / Q + q m1 / Q
              else (∑ j : Fin 48, Fin.removeNth z (Fin.removeNth m1 q) j) / Q + 1 + q m1 / Q) : ℝ) *
              (gInt.getD (q m1 / Q) 0 : ℝ) := by
          unfold blk4_acoef2; simp only [hs1, ↓reduceIte]
        have ha2 : blk4_acoef2 Q ((∑ j : Fin 48, Fin.removeNth z (Fin.removeNth m1 q) j) / Q)
            ((∑ j : Fin 48, Fin.removeNth z (Fin.removeNth m1 q) j) % Q)
            (Fin.removeNth m1 q z / Q) (Fin.removeNth m1 q z % Q) =
            (hPolyNat (if (∑ j : Fin 48, Fin.removeNth z (Fin.removeNth m1 q) j) % Q +
                Fin.removeNth m1 q z % Q < Q
              then (∑ j : Fin 48, Fin.removeNth z (Fin.removeNth m1 q) j) / Q +
                Fin.removeNth m1 q z / Q
              else (∑ j : Fin 48, Fin.removeNth z (Fin.removeNth m1 q) j) / Q + 1 +
                Fin.removeNth m1 q z / Q) : ℝ) *
              (gInt.getD (Fin.removeNth m1 q z / Q) 0 : ℝ) := by
          unfold blk4_acoef2; simp only [hs2, ↓reduceIte]
        have hh1 := blk4_hStep_special (s := (Finset.univ : Finset (Fin 50)).erase m1) hQ hR
          hcard1 hne1 u q (fun l _ => (hu_box l).1) (fun l _ => hqu l)
          hdmS hdm2 hA hrQ hmod2 hi2N hs2
        have hh2 := blk4_hStep_special (s := (Finset.univ : Finset (Fin 50)).erase (m1.succAbove z))
          hQ hR hcard2 hne2 u q (fun l _ => (hu_box l).1) (fun l _ => hqu l)
          hdmS hdm1 hB hrQ hmod1 hi1N hs1
        have hg1 : gStep (Real.log (u m1 : ℝ) / Real.log (R : ℝ)) =
            (gInt.getD (q m1 / Q) 0 : ℝ) :=
          blk4_gStep_of_qbin hQ1 hR (hu_box m1).1 (hqu m1) hc1lt
        have hg2 : gStep (Real.log (u (m1.succAbove z) : ℝ) / Real.log (R : ℝ)) =
            (gInt.getD (Fin.removeNth m1 q z / Q) 0 : ℝ) :=
          blk4_gStep_of_qbin hQ1 hR (hu_box _).1 (hqu _) hc2lt
        have hgE : ∀ j : Fin 48,
            gStep (Real.log (u (m1.succAbove (z.succAbove j)) : ℝ) / Real.log (R : ℝ)) =
              (gInt.getD (Fin.removeNth z (Fin.removeNth m1 q) j / Q) 0 : ℝ) := fun j =>
          blk4_gStep_of_qbin hQ1 hR (hu_box _).1 (hqu _) (hbulk j)
        rw [ha1, ha2, hh1, hh2, hg1, hg2, Finset.prod_congr rfl (fun j _ => hgE j)]
        have hg2Fn : ∀ j : Fin 48,
            ((g2Fn (Fin.removeNth z (Fin.removeNth m1 q) j / Q) : ℕ) : ℝ) =
              (gInt.getD (Fin.removeNth z (Fin.removeNth m1 q) j / Q) 0 : ℝ) *
                (gInt.getD (Fin.removeNth z (Fin.removeNth m1 q) j / Q) 0 : ℝ) := by
          intro j; unfold g2Fn; push_cast; ring
        rw [Finset.prod_congr rfl (fun j _ => hg2Fn j), Finset.prod_mul_distrib]
        exact le_of_eq (by ring)
      · have hz : blk4_acoef2 Q ((∑ j : Fin 48, Fin.removeNth z (Fin.removeNth m1 q) j) / Q)
            ((∑ j : Fin 48, Fin.removeNth z (Fin.removeNth m1 q) j) % Q)
            (Fin.removeNth m1 q z / Q) (Fin.removeNth m1 q z % Q) = 0 := by
          unfold blk4_acoef2; simp only [hs2, ↓reduceIte]
        rw [hz, mul_zero, zero_mul]
        exact hGnn
    · have hz : blk4_acoef2 Q ((∑ j : Fin 48, Fin.removeNth z (Fin.removeNth m1 q) j) / Q)
          ((∑ j : Fin 48, Fin.removeNth z (Fin.removeNth m1 q) j) % Q) (q m1 / Q) (q m1 % Q) = 0 := by
        unfold blk4_acoef2; simp only [hs1, ↓reduceIte]
      rw [hz, zero_mul, zero_mul]
      exact hGnn
  · rw [zero_mul]; exact hGnn
  · exact hGnn

/-! ### Faulhaber-type moment bounds for the Q-grid weights -/

private lemma blk4_sum_pow_IH_nonneg (k Q mu p : ℕ) :
    0 ≤ ∑ r ∈ Finset.range Q, ((r : ℝ)) ^ p * (irwinHallCount k Q (mu * Q + r) : ℝ) :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (pow_nonneg (Nat.cast_nonneg _) p) (Nat.cast_nonneg _)

private lemma blk4_sum_pow_IH_le (k Q mu p : ℕ) (hk : 1 ≤ k) (hQ : 1 ≤ Q) :
    (∑ r ∈ Finset.range Q, ((r : ℝ)) ^ p * (irwinHallCount k Q (mu * Q + r) : ℝ)) ≤
      (Q : ℝ) ^ (k + p) := by
  have hQR : (0 : ℝ) ≤ (Q : ℝ) := Nat.cast_nonneg _
  have hpt : ∀ r ∈ Finset.range Q, ((r : ℝ)) ^ p * (irwinHallCount k Q (mu * Q + r) : ℝ) ≤
      (Q : ℝ) ^ p * (irwinHallCount k Q (mu * Q + r) : ℝ) := by
    intro r hr
    have hrQ : (r : ℝ) ≤ (Q : ℝ) := by exact_mod_cast (mem_range.mp hr).le
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hrQ p) (Nat.cast_nonneg _)
  refine (Finset.sum_le_sum hpt).trans ?_
  rw [← Finset.mul_sum]
  have h2 := mul_le_mul_of_nonneg_left (blk4_sum_irwinHallCount_le_pow k Q mu hk hQ)
    (pow_nonneg hQR p)
  have h3 : (Q : ℝ) ^ p * (Q : ℝ) ^ k = (Q : ℝ) ^ (k + p) := by rw [← pow_add, Nat.add_comm]
  linarith only [h2, h3]

private lemma blk4_Nsub_le (n : ℕ) : ((N_bin + m0_bin - n : ℕ) : ℝ) ≤ 1300 := by
  have h1 : N_bin + m0_bin - n ≤ 1300 := by
    have h2 : N_bin + m0_bin = 1300 := by unfold N_bin m0_bin; norm_num
    omega
  exact_mod_cast h1

private lemma blk4_wdiag_moment {Q n mu : ℕ} (hQ : 100 ≤ Q)
    {C0 C1 : ℝ} (hC0 : 0 ≤ C0) (hC1 : 0 ≤ C1)
    (hm0 : |(1 / ((Q : ℝ) ^ 49)) *
      (∑ r ∈ Finset.range Q, (irwinHallCount 49 Q (mu * Q + r) : ℝ)) - muBSpline 49 0 mu| ≤
        C0 / (Q : ℝ))
    (hm1 : |(1 / ((Q : ℝ) ^ 50)) *
      (∑ r ∈ Finset.range Q, ((r : ℝ)) * (irwinHallCount 49 Q (mu * Q + r) : ℝ)) -
        muBSpline 49 1 mu| ≤ C1 / (Q : ℝ)) :
    ((hPolyNat n : ℝ)) ^ 2 *
        (((N_bin + m0_bin - n : ℕ) : ℝ) * muBSpline 49 0 mu - muBSpline 49 1 mu) -
      ((hPolyNat n : ℝ)) ^ 2 * (1300 * (C0 + C1) + 70000) / (Q : ℝ) ≤
    (1 / ((Q : ℝ) ^ 50)) *
      ∑ r ∈ Finset.range Q, blk4_wdiag Q n r * (irwinHallCount 49 Q (mu * Q + r) : ℝ) := by
  have hQ1 : 1 ≤ Q := by omega
  have hQR : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast (show 0 < Q by omega)
  have hQ100 : (100 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ
  set B : ℝ := ((N_bin + m0_bin - n : ℕ) : ℝ) with hBdef
  have hB_nn : 0 ≤ B := Nat.cast_nonneg _
  have hB_le : B ≤ 1300 := blk4_Nsub_le n
  set H : ℝ := ((hPolyNat n : ℝ)) ^ 2 with hHdef
  have hH_nn : 0 ≤ H := sq_nonneg _
  set S0 : ℝ := ∑ r ∈ Finset.range Q, (irwinHallCount 49 Q (mu * Q + r) : ℝ) with hS0def
  set S1 : ℝ := ∑ r ∈ Finset.range Q, ((r : ℝ)) * (irwinHallCount 49 Q (mu * Q + r) : ℝ) with hS1def
  have hS0_nn : 0 ≤ S0 := by
    rw [hS0def]
    exact Finset.sum_nonneg fun r _ => Nat.cast_nonneg _
  have hS0_le : S0 ≤ (Q : ℝ) ^ 49 := by
    have h := blk4_sum_pow_IH_le 49 Q mu 0 (by omega) hQ1
    simpa only [pow_zero, one_mul, Nat.add_zero] using h
  have hS1_le : S1 ≤ (Q : ℝ) ^ 50 := by
    have h := blk4_sum_pow_IH_le 49 Q mu 1 (by omega) hQ1
    simpa only [pow_one] using h
  -- split off the boundary strip
  have hset : (Finset.range Q).filter (fun r => r + 49 ≤ Q) =
      Finset.range Q \ Finset.Ico (Q - 48) Q := by
    ext r; simp only [mem_filter, mem_range, mem_sdiff, mem_Ico]; omega
  have hIcosub : Finset.Ico (Q - 48) Q ⊆ Finset.range Q := by
    intro r hr; exact mem_range.mpr (mem_Ico.mp hr).2
  have hwrite : ∀ r : ℕ, blk4_wdiag Q n r * (irwinHallCount 49 Q (mu * Q + r) : ℝ) =
      if r + 49 ≤ Q then H * (B * (Q : ℝ) - (r : ℝ) - 49) *
        (irwinHallCount 49 Q (mu * Q + r) : ℝ) else 0 := by
    intro r
    unfold blk4_wdiag
    split_ifs with h
    · rw [hHdef, hBdef]
    · rw [zero_mul]
  rw [Finset.sum_congr rfl (fun r _ => hwrite r), ← Finset.sum_filter, hset,
    Finset.sum_sdiff_eq_sub hIcosub]
  -- main part
  have hmainexp : (∑ r ∈ Finset.range Q, H * (B * (Q : ℝ) - (r : ℝ) - 49) *
      (irwinHallCount 49 Q (mu * Q + r) : ℝ)) = H * ((B * (Q : ℝ) - 49) * S0 - S1) := by
    rw [hS0def, hS1def, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun r _ => by ring
  -- tail part
  have htail : |(∑ r ∈ Finset.Ico (Q - 48) Q, H * (B * (Q : ℝ) - (r : ℝ) - 49) *
      (irwinHallCount 49 Q (mu * Q + r) : ℝ))| ≤ H * (1350 * (Q : ℝ)) * (48 * (Q : ℝ) ^ 48) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hpt : ∀ r ∈ Finset.Ico (Q - 48) Q,
        |H * (B * (Q : ℝ) - (r : ℝ) - 49) * (irwinHallCount 49 Q (mu * Q + r) : ℝ)| ≤
          H * (1350 * (Q : ℝ)) * (irwinHallCount 49 Q (mu * Q + r) : ℝ) := by
      intro r hr
      have hrQ : (r : ℝ) ≤ (Q : ℝ) := by exact_mod_cast (mem_Ico.mp hr).2.le
      have hr_nn : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg _
      have hBQ : B * (Q : ℝ) ≤ 1300 * (Q : ℝ) := mul_le_mul_of_nonneg_right hB_le hQR.le
      have habs : |B * (Q : ℝ) - (r : ℝ) - 49| ≤ 1350 * (Q : ℝ) := by
        rw [abs_le]
        constructor <;> nlinarith only [hBQ, hrQ, hr_nn, hQ100, hB_nn, hQR]
      have hIHnn : (0 : ℝ) ≤ (irwinHallCount 49 Q (mu * Q + r) : ℝ) := Nat.cast_nonneg _
      have hrw : |H * (B * (Q : ℝ) - (r : ℝ) - 49) * (irwinHallCount 49 Q (mu * Q + r) : ℝ)| =
          H * |B * (Q : ℝ) - (r : ℝ) - 49| * (irwinHallCount 49 Q (mu * Q + r) : ℝ) := by
        rw [abs_mul, abs_mul, abs_of_nonneg hH_nn, abs_of_nonneg hIHnn]
      rw [hrw]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left habs hH_nn) hIHnn
    refine (Finset.sum_le_sum hpt).trans ?_
    rw [← Finset.mul_sum]
    have hsum := blk4_sum_irwinHallCount_tail_le 49 Q 48 mu (by omega) hQ1 (by omega)
    have hcast : ((48 : ℕ) : ℝ) * (Q : ℝ) ^ (49 - 1) = 48 * (Q : ℝ) ^ 48 := by norm_num
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    linarith only [hsum, hcast]
  -- combine
  have hT0_lo : muBSpline 49 0 mu - C0 / (Q : ℝ) ≤ (1 / ((Q : ℝ) ^ 49)) * S0 := by
    have h := (abs_le.mp hm0).1
    linarith only [h]
  have hT1_hi : (1 / ((Q : ℝ) ^ 50)) * S1 ≤ muBSpline 49 1 mu + C1 / (Q : ℝ) := by
    have h := (abs_le.mp hm1).2
    linarith only [h]
  have hQpow : (Q : ℝ) ^ 50 = (Q : ℝ) ^ 49 * (Q : ℝ) := by ring
  have hQ49 : (0 : ℝ) < (Q : ℝ) ^ 49 := by positivity
  have hQ50 : (0 : ℝ) < (Q : ℝ) ^ 50 := by positivity
  have hkey : H * (B * muBSpline 49 0 mu - muBSpline 49 1 mu) -
      H * (1300 * (C0 + C1) + 70000) / (Q : ℝ) ≤
      (1 / ((Q : ℝ) ^ 50)) * (H * ((B * (Q : ℝ) - 49) * S0 - S1)) -
      (1 / ((Q : ℝ) ^ 50)) * (H * (1350 * (Q : ℝ)) * (48 * (Q : ℝ) ^ 48)) := by
    have e1 : (1 / ((Q : ℝ) ^ 50)) * (H * ((B * (Q : ℝ) - 49) * S0 - S1)) =
        H * (B * ((1 / ((Q : ℝ) ^ 49)) * S0) - (1 / ((Q : ℝ) ^ 50)) * S1 -
          (49 / (Q : ℝ)) * ((1 / ((Q : ℝ) ^ 49)) * S0)) := by
      field_simp
      ring
    have e2 : (1 / ((Q : ℝ) ^ 50)) * (H * (1350 * (Q : ℝ)) * (48 * (Q : ℝ) ^ 48)) =
        H * 64800 / (Q : ℝ) := by
      field_simp
      ring
    rw [e1, e2]
    have hT0_nn : 0 ≤ (1 / ((Q : ℝ) ^ 49)) * S0 := by positivity
    have hT0_le1 : (1 / ((Q : ℝ) ^ 49)) * S0 ≤ 1 := by
      rw [div_mul_eq_mul_div, one_mul, div_le_one hQ49]
      exact hS0_le
    have hterm1 : B * (muBSpline 49 0 mu - C0 / (Q : ℝ)) ≤ B * ((1 / ((Q : ℝ) ^ 49)) * S0) :=
      mul_le_mul_of_nonneg_left hT0_lo hB_nn
    have hBC0 : B * (C0 / (Q : ℝ)) ≤ 1300 * (C0 / (Q : ℝ)) :=
      mul_le_mul_of_nonneg_right hB_le (by positivity)
    have hlast : (49 / (Q : ℝ)) * ((1 / ((Q : ℝ) ^ 49)) * S0) ≤ 49 / (Q : ℝ) := by
      have h := mul_le_mul_of_nonneg_left hT0_le1 (by positivity : (0:ℝ) ≤ 49 / (Q : ℝ))
      linarith only [h]
    have hHmul : ∀ x y : ℝ, x ≤ y → H * x ≤ H * y := fun x y h => mul_le_mul_of_nonneg_left h hH_nn
    have hineq : (B * muBSpline 49 0 mu - muBSpline 49 1 mu) -
        (1300 * (C0 + C1) + 70000) / (Q : ℝ) ≤
        (B * ((1 / ((Q : ℝ) ^ 49)) * S0) - (1 / ((Q : ℝ) ^ 50)) * S1 -
          (49 / (Q : ℝ)) * ((1 / ((Q : ℝ) ^ 49)) * S0)) - 64800 / (Q : ℝ) := by
      have hsplit : (1300 * (C0 + C1) + 70000) / (Q : ℝ) =
          1300 * (C0 / (Q : ℝ)) + 1300 * (C1 / (Q : ℝ)) + 70000 / (Q : ℝ) := by
        field_simp
      have h49 : (49 : ℝ) / (Q : ℝ) + 64800 / (Q : ℝ) ≤ 70000 / (Q : ℝ) := by
        have hre : (49 : ℝ) / (Q : ℝ) + 64800 / (Q : ℝ) = 64849 / (Q : ℝ) := by ring
        rw [hre]
        exact div_le_div_of_nonneg_right (by norm_num) hQR.le
      have hC1Q : C1 / (Q : ℝ) ≤ 1300 * (C1 / (Q : ℝ)) := by
        have : 0 ≤ C1 / (Q : ℝ) := by positivity
        linarith only [this]
      linarith only [hterm1, hBC0, hT1_hi, hlast, hsplit, h49, hC1Q]
    have hmul := hHmul _ _ hineq
    have hre1 : H * ((B * muBSpline 49 0 mu - muBSpline 49 1 mu) -
        (1300 * (C0 + C1) + 70000) / (Q : ℝ)) =
        H * (B * muBSpline 49 0 mu - muBSpline 49 1 mu) -
          H * (1300 * (C0 + C1) + 70000) / (Q : ℝ) := by ring
    have hre2 : H * ((B * ((1 / ((Q : ℝ) ^ 49)) * S0) - (1 / ((Q : ℝ) ^ 50)) * S1 -
        (49 / (Q : ℝ)) * ((1 / ((Q : ℝ) ^ 49)) * S0)) - 64800 / (Q : ℝ)) =
        H * (B * ((1 / ((Q : ℝ) ^ 49)) * S0) - (1 / ((Q : ℝ) ^ 50)) * S1 -
          (49 / (Q : ℝ)) * ((1 / ((Q : ℝ) ^ 49)) * S0)) - H * 64800 / (Q : ℝ) := by ring
    linarith only [hmul, hre1, hre2]
  rw [hmainexp, mul_sub]
  have htail' := (abs_le.mp htail).2
  have hmul2 := mul_le_mul_of_nonneg_left htail' (by positivity : (0:ℝ) ≤ 1 / ((Q : ℝ) ^ 50))
  linarith only [hkey, hmul2]

private lemma blk4_rowSaa_nonneg (n : ℕ) : 0 ≤ rowSaa n := by
  unfold rowSaa
  exact Finset.sum_nonneg fun p _ => mul_nonneg (by positivity) (by positivity)

private lemma blk4_rowSab_nonneg (n : ℕ) : 0 ≤ rowSab n := by
  unfold rowSab
  exact Finset.sum_nonneg fun p _ => mul_nonneg (by positivity) (by positivity)

private lemma blk4_rowSbb_nonneg (n : ℕ) : 0 ≤ rowSbb n := by
  unfold rowSbb
  exact Finset.sum_nonneg fun p _ => mul_nonneg (by positivity) (by positivity)

private lemma blk4_cast_sub50 {Q r : ℕ} (hr : r + 50 ≤ Q) :
    ((Q - 50 - r : ℕ) : ℝ) = (Q : ℝ) - 50 - (r : ℝ) := by
  have h : (Q - 50 - r) + (50 + r) = Q := by omega
  have hR : ((Q - 50 - r : ℕ) : ℝ) + (50 + (r : ℝ)) = (Q : ℝ) := by exact_mod_cast h
  linarith only [hR]

private lemma blk4_woff_expand {Q n r : ℕ} (hr : r + 50 ≤ Q) :
    blk4_woff Q n r = ((Q : ℝ) - 50 - (r : ℝ)) ^ 2 * rowSaa n +
      2 * (((Q : ℝ) - 50 - (r : ℝ)) * (r : ℝ)) * rowSab n + ((r : ℝ)) ^ 2 * rowSbb n := by
  unfold blk4_woff
  simp only [hr, ↓reduceIte]
  rw [blk4_sum_optIIPairs_mul n (blk4_aRow n) (blk4_bRow n) (((Q - 50 - r : ℕ) : ℝ)) ((r : ℝ))]
  have haa : (∑ p ∈ optIIPairs n, blk4_aRow n p.1 * blk4_aRow n p.2) = rowSaa n := rfl
  have hab : (∑ p ∈ optIIPairs n, blk4_aRow n p.1 * blk4_bRow n p.2) = rowSab n := rfl
  have hbb : (∑ p ∈ optIIPairs n, blk4_bRow n p.1 * blk4_bRow n p.2) = rowSbb n := rfl
  rw [haa, hab, hbb, blk4_cast_sub50 hr]

private lemma blk4_woff_moment {Q n mu : ℕ} (hQ : 100 ≤ Q)
    {C0 C1 C2 : ℝ} (hC0 : 0 ≤ C0) (hC1 : 0 ≤ C1) (hC2 : 0 ≤ C2)
    (hm0 : |(1 / ((Q : ℝ) ^ 48)) *
      (∑ r ∈ Finset.range Q, (irwinHallCount 48 Q (mu * Q + r) : ℝ)) - muBSpline 48 0 mu| ≤
        C0 / (Q : ℝ))
    (hm1 : |(1 / ((Q : ℝ) ^ 49)) *
      (∑ r ∈ Finset.range Q, ((r : ℝ)) * (irwinHallCount 48 Q (mu * Q + r) : ℝ)) -
        muBSpline 48 1 mu| ≤ C1 / (Q : ℝ))
    (hm2 : |(1 / ((Q : ℝ) ^ 50)) *
      (∑ r ∈ Finset.range Q, ((r : ℝ)) ^ 2 * (irwinHallCount 48 Q (mu * Q + r) : ℝ)) -
        muBSpline 48 2 mu| ≤ C2 / (Q : ℝ)) :
    (rowSaa n * (muBSpline 48 0 mu - 2 * muBSpline 48 1 mu + muBSpline 48 2 mu) +
      rowSab n * (2 * muBSpline 48 1 mu - 2 * muBSpline 48 2 mu) +
      rowSbb n * muBSpline 48 2 mu) -
      (rowSaa n + rowSab n + rowSbb n) * (4 * (C0 + C1 + C2) + 12000) / (Q : ℝ) ≤
    (1 / ((Q : ℝ) ^ 50)) *
      ∑ r ∈ Finset.range Q, blk4_woff Q n r * (irwinHallCount 48 Q (mu * Q + r) : ℝ) := by
  have hQ1 : 1 ≤ Q := by omega
  have hQR : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast (show 0 < Q by omega)
  have hQ100 : (100 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ
  have hQne : (Q : ℝ) ≠ 0 := ne_of_gt hQR
  set Saa : ℝ := rowSaa n with hSaadef
  set Sab : ℝ := rowSab n with hSabdef
  set Sbb : ℝ := rowSbb n with hSbbdef
  have hSaa_nn : 0 ≤ Saa := blk4_rowSaa_nonneg n
  have hSab_nn : 0 ≤ Sab := blk4_rowSab_nonneg n
  have hSbb_nn : 0 ≤ Sbb := blk4_rowSbb_nonneg n
  set S0 : ℝ := ∑ r ∈ Finset.range Q, (irwinHallCount 48 Q (mu * Q + r) : ℝ) with hS0def
  set S1 : ℝ := ∑ r ∈ Finset.range Q, ((r : ℝ)) * (irwinHallCount 48 Q (mu * Q + r) : ℝ) with hS1def
  set S2 : ℝ := ∑ r ∈ Finset.range Q,
    ((r : ℝ)) ^ 2 * (irwinHallCount 48 Q (mu * Q + r) : ℝ) with hS2def
  have hS0_nn : 0 ≤ S0 := by
    rw [hS0def]; exact Finset.sum_nonneg fun r _ => Nat.cast_nonneg _
  have hS1_nn : 0 ≤ S1 := by
    rw [hS1def]
    exact Finset.sum_nonneg fun r _ => mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hS2_nn : 0 ≤ S2 := by
    rw [hS2def]
    exact Finset.sum_nonneg fun r _ => mul_nonneg (by positivity) (Nat.cast_nonneg _)
  have hS0_le : S0 ≤ (Q : ℝ) ^ 48 := by
    have h := blk4_sum_pow_IH_le 48 Q mu 0 (by omega) hQ1
    rw [hS0def]
    simpa only [pow_zero, one_mul, Nat.add_zero] using h
  have hS1_le : S1 ≤ (Q : ℝ) ^ 49 := by
    have h := blk4_sum_pow_IH_le 48 Q mu 1 (by omega) hQ1
    rw [hS1def]
    simpa only [pow_one] using h
  have hS2_le : S2 ≤ (Q : ℝ) ^ 50 := by
    have h := blk4_sum_pow_IH_le 48 Q mu 2 (by omega) hQ1
    rw [hS2def]
    exact h
  -- split off boundary strip
  have hset : (Finset.range Q).filter (fun r => r + 50 ≤ Q) =
      Finset.range Q \ Finset.Ico (Q - 49) Q := by
    ext r; simp only [mem_filter, mem_range, mem_sdiff, mem_Ico]; omega
  have hIcosub : Finset.Ico (Q - 49) Q ⊆ Finset.range Q := by
    intro r hr; exact mem_range.mpr (mem_Ico.mp hr).2
  have hwrite : ∀ r : ℕ, blk4_woff Q n r * (irwinHallCount 48 Q (mu * Q + r) : ℝ) =
      if r + 50 ≤ Q then
        (((Q : ℝ) - 50 - (r : ℝ)) ^ 2 * Saa + 2 * (((Q : ℝ) - 50 - (r : ℝ)) * (r : ℝ)) * Sab +
          ((r : ℝ)) ^ 2 * Sbb) * (irwinHallCount 48 Q (mu * Q + r) : ℝ) else 0 := by
    intro r
    split_ifs with h
    · rw [blk4_woff_expand h, hSaadef, hSabdef, hSbbdef]
    · unfold blk4_woff
      simp only [h, ↓reduceIte, zero_mul]
  rw [Finset.sum_congr rfl (fun r _ => hwrite r), ← Finset.sum_filter, hset,
    Finset.sum_sdiff_eq_sub hIcosub]
  -- expand the main part
  have hmainexp : (∑ r ∈ Finset.range Q,
      (((Q : ℝ) - 50 - (r : ℝ)) ^ 2 * Saa + 2 * (((Q : ℝ) - 50 - (r : ℝ)) * (r : ℝ)) * Sab +
        ((r : ℝ)) ^ 2 * Sbb) * (irwinHallCount 48 Q (mu * Q + r) : ℝ)) =
      ((Q : ℝ) - 50) ^ 2 * Saa * S0 + 2 * ((Q : ℝ) - 50) * (Sab - Saa) * S1 +
        (Saa - 2 * Sab + Sbb) * S2 := by
    rw [hS0def, hS1def, hS2def, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun r _ => by ring
  -- tail bound
  have htail_le : (∑ r ∈ Finset.Ico (Q - 49) Q,
      (((Q : ℝ) - 50 - (r : ℝ)) ^ 2 * Saa + 2 * (((Q : ℝ) - 50 - (r : ℝ)) * (r : ℝ)) * Sab +
        ((r : ℝ)) ^ 2 * Sbb) * (irwinHallCount 48 Q (mu * Q + r) : ℝ)) ≤
      ((Q : ℝ) ^ 2 * (Saa + 2 * Sab + Sbb)) * (49 * (Q : ℝ) ^ 47) := by
    have hpt : ∀ r ∈ Finset.Ico (Q - 49) Q,
        (((Q : ℝ) - 50 - (r : ℝ)) ^ 2 * Saa + 2 * (((Q : ℝ) - 50 - (r : ℝ)) * (r : ℝ)) * Sab +
          ((r : ℝ)) ^ 2 * Sbb) * (irwinHallCount 48 Q (mu * Q + r) : ℝ) ≤
        ((Q : ℝ) ^ 2 * (Saa + 2 * Sab + Sbb)) * (irwinHallCount 48 Q (mu * Q + r) : ℝ) := by
      intro r hr
      have hrQ : (r : ℝ) ≤ (Q : ℝ) := by exact_mod_cast (mem_Ico.mp hr).2.le
      have hr_nn : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg _
      have h1 : ((Q : ℝ) - 50 - (r : ℝ)) ^ 2 ≤ (Q : ℝ) ^ 2 := by
        nlinarith only [hrQ, hr_nn, hQ100]
      have h2 : ((Q : ℝ) - 50 - (r : ℝ)) * (r : ℝ) ≤ (Q : ℝ) ^ 2 := by
        nlinarith only [hrQ, hr_nn, hQ100]
      have h3 : ((r : ℝ)) ^ 2 ≤ (Q : ℝ) ^ 2 := by nlinarith only [hrQ, hr_nn]
      have hsum : ((Q : ℝ) - 50 - (r : ℝ)) ^ 2 * Saa +
          2 * (((Q : ℝ) - 50 - (r : ℝ)) * (r : ℝ)) * Sab + ((r : ℝ)) ^ 2 * Sbb ≤
          (Q : ℝ) ^ 2 * (Saa + 2 * Sab + Sbb) := by
        have b1 := mul_le_mul_of_nonneg_right h1 hSaa_nn
        have b2 := mul_le_mul_of_nonneg_right h2 hSab_nn
        have b3 := mul_le_mul_of_nonneg_right h3 hSbb_nn
        nlinarith only [b1, b2, b3]
      exact mul_le_mul_of_nonneg_right hsum (Nat.cast_nonneg _)
    refine (Finset.sum_le_sum hpt).trans ?_
    rw [← Finset.mul_sum]
    have hsum := blk4_sum_irwinHallCount_tail_le 48 Q 49 mu (by omega) hQ1 (by omega)
    have hcast : ((49 : ℕ) : ℝ) * (Q : ℝ) ^ (48 - 1) = 49 * (Q : ℝ) ^ 47 := by norm_num
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    linarith only [hsum, hcast]
  -- moment bounds
  set d : ℝ := 50 / (Q : ℝ) with hddef
  have hd_nn : 0 ≤ d := by rw [hddef]; positivity
  have hT0_le1 : (1 / ((Q : ℝ) ^ 48)) * S0 ≤ 1 := by
    rw [div_mul_eq_mul_div, one_mul, div_le_one (by positivity)]; exact hS0_le
  have hT1_le1 : (1 / ((Q : ℝ) ^ 49)) * S1 ≤ 1 := by
    rw [div_mul_eq_mul_div, one_mul, div_le_one (by positivity)]; exact hS1_le
  have h0lo := (abs_le.mp hm0).1
  have h1lo := (abs_le.mp hm1).1
  have h1hi := (abs_le.mp hm1).2
  have h2lo := (abs_le.mp hm2).1
  have h2hi := (abs_le.mp hm2).2
  have hdq : 2 * d = 100 / (Q : ℝ) := by rw [hddef]; ring
  have hC0Q : (0 : ℝ) ≤ C0 / (Q : ℝ) := by positivity
  have hC1Q : (0 : ℝ) ≤ C1 / (Q : ℝ) := by positivity
  have hC2Q : (0 : ℝ) ≤ C2 / (Q : ℝ) := by positivity
  have hKsplit : (4 * (C0 + C1 + C2) + 11000) / (Q : ℝ) =
      4 * (C0 / (Q : ℝ)) + 4 * (C1 / (Q : ℝ)) + 4 * (C2 / (Q : ℝ)) + 11000 / (Q : ℝ) := by
    field_simp
  have h100 : (100 : ℝ) / (Q : ℝ) ≤ 11000 / (Q : ℝ) :=
    div_le_div_of_nonneg_right (by norm_num) hQR.le
  have hX : (muBSpline 48 0 mu - 2 * muBSpline 48 1 mu + muBSpline 48 2 mu) -
      (4 * (C0 + C1 + C2) + 11000) / (Q : ℝ) ≤
      (1 - d) ^ 2 * ((1 / ((Q : ℝ) ^ 48)) * S0) - 2 * (1 - d) * ((1 / ((Q : ℝ) ^ 49)) * S1) +
        (1 / ((Q : ℝ) ^ 50)) * S2 := by
    have e : (1 - d) ^ 2 * ((1 / ((Q : ℝ) ^ 48)) * S0) -
        2 * (1 - d) * ((1 / ((Q : ℝ) ^ 49)) * S1) + (1 / ((Q : ℝ) ^ 50)) * S2 =
        ((1 / ((Q : ℝ) ^ 48)) * S0 - 2 * ((1 / ((Q : ℝ) ^ 49)) * S1) + (1 / ((Q : ℝ) ^ 50)) * S2) +
          (d ^ 2 * ((1 / ((Q : ℝ) ^ 48)) * S0) - 2 * d * ((1 / ((Q : ℝ) ^ 48)) * S0)) +
          2 * d * ((1 / ((Q : ℝ) ^ 49)) * S1) := by ring
    rw [e]
    have p1 : 0 ≤ d ^ 2 * ((1 / ((Q : ℝ) ^ 48)) * S0) := by positivity
    have p2 : 2 * d * ((1 / ((Q : ℝ) ^ 48)) * S0) ≤ 2 * d := by
      have h := mul_le_mul_of_nonneg_left hT0_le1 (by positivity : (0 : ℝ) ≤ 2 * d)
      linarith only [h]
    have p3 : 0 ≤ 2 * d * ((1 / ((Q : ℝ) ^ 49)) * S1) := by positivity
    linarith only [h0lo, h1hi, h2lo, p1, p2, p3, hdq, hKsplit, h100, hC0Q, hC1Q, hC2Q]
  have hY : (2 * muBSpline 48 1 mu - 2 * muBSpline 48 2 mu) -
      (4 * (C0 + C1 + C2) + 11000) / (Q : ℝ) ≤
      2 * (1 - d) * ((1 / ((Q : ℝ) ^ 49)) * S1) - 2 * ((1 / ((Q : ℝ) ^ 50)) * S2) := by
    have e : 2 * (1 - d) * ((1 / ((Q : ℝ) ^ 49)) * S1) - 2 * ((1 / ((Q : ℝ) ^ 50)) * S2) =
        (2 * ((1 / ((Q : ℝ) ^ 49)) * S1) - 2 * ((1 / ((Q : ℝ) ^ 50)) * S2)) -
          2 * d * ((1 / ((Q : ℝ) ^ 49)) * S1) := by ring
    rw [e]
    have p2 : 2 * d * ((1 / ((Q : ℝ) ^ 49)) * S1) ≤ 2 * d := by
      have h := mul_le_mul_of_nonneg_left hT1_le1 (by positivity : (0 : ℝ) ≤ 2 * d)
      linarith only [h]
    linarith only [h1lo, h2hi, p2, hdq, hKsplit, h100, hC0Q, hC1Q, hC2Q]
  have hZ : muBSpline 48 2 mu - (4 * (C0 + C1 + C2) + 11000) / (Q : ℝ) ≤
      (1 / ((Q : ℝ) ^ 50)) * S2 := by
    have hzz : (0 : ℝ) ≤ 11000 / (Q : ℝ) := by positivity
    linarith only [h2lo, hKsplit, hC0Q, hC1Q, hC2Q, hzz]
  have hconv : (1 / ((Q : ℝ) ^ 50)) * (((Q : ℝ) - 50) ^ 2 * Saa * S0 +
      2 * ((Q : ℝ) - 50) * (Sab - Saa) * S1 + (Saa - 2 * Sab + Sbb) * S2) =
      Saa * ((1 - d) ^ 2 * ((1 / ((Q : ℝ) ^ 48)) * S0) -
          2 * (1 - d) * ((1 / ((Q : ℝ) ^ 49)) * S1) + (1 / ((Q : ℝ) ^ 50)) * S2) +
        Sab * (2 * (1 - d) * ((1 / ((Q : ℝ) ^ 49)) * S1) - 2 * ((1 / ((Q : ℝ) ^ 50)) * S2)) +
        Sbb * ((1 / ((Q : ℝ) ^ 50)) * S2) := by
    rw [hddef]
    field_simp
    ring
  have htail_conv : (1 / ((Q : ℝ) ^ 50)) * (((Q : ℝ) ^ 2 * (Saa + 2 * Sab + Sbb)) *
      (49 * (Q : ℝ) ^ 47)) = 49 * (Saa + 2 * Sab + Sbb) / (Q : ℝ) := by
    field_simp
  rw [hmainexp, mul_sub (1 / ((Q : ℝ) ^ 50)), hconv]
  have hmulX := mul_le_mul_of_nonneg_left hX hSaa_nn
  have hmulY := mul_le_mul_of_nonneg_left hY hSab_nn
  have hmulZ := mul_le_mul_of_nonneg_left hZ hSbb_nn
  have hmtail := mul_le_mul_of_nonneg_left htail_le (by positivity : (0 : ℝ) ≤ 1 / ((Q : ℝ) ^ 50))
  rw [htail_conv] at hmtail
  have hre1 : Saa * ((muBSpline 48 0 mu - 2 * muBSpline 48 1 mu + muBSpline 48 2 mu) -
      (4 * (C0 + C1 + C2) + 11000) / (Q : ℝ)) =
      Saa * (muBSpline 48 0 mu - 2 * muBSpline 48 1 mu + muBSpline 48 2 mu) -
        Saa * ((4 * (C0 + C1 + C2) + 11000) / (Q : ℝ)) := by ring
  have hre2 : Sab * ((2 * muBSpline 48 1 mu - 2 * muBSpline 48 2 mu) -
      (4 * (C0 + C1 + C2) + 11000) / (Q : ℝ)) =
      Sab * (2 * muBSpline 48 1 mu - 2 * muBSpline 48 2 mu) -
        Sab * ((4 * (C0 + C1 + C2) + 11000) / (Q : ℝ)) := by ring
  have hre3 : Sbb * (muBSpline 48 2 mu - (4 * (C0 + C1 + C2) + 11000) / (Q : ℝ)) =
      Sbb * muBSpline 48 2 mu - Sbb * ((4 * (C0 + C1 + C2) + 11000) / (Q : ℝ)) := by ring
  have hcover : Saa * ((4 * (C0 + C1 + C2) + 11000) / (Q : ℝ)) +
      Sab * ((4 * (C0 + C1 + C2) + 11000) / (Q : ℝ)) +
      Sbb * ((4 * (C0 + C1 + C2) + 11000) / (Q : ℝ)) +
      49 * (Saa + 2 * Sab + Sbb) / (Q : ℝ) ≤
      (Saa + Sab + Sbb) * (4 * (C0 + C1 + C2) + 12000) / (Q : ℝ) := by
    have hnum : Saa * (4 * (C0 + C1 + C2) + 11000) + Sab * (4 * (C0 + C1 + C2) + 11000) +
        Sbb * (4 * (C0 + C1 + C2) + 11000) + 49 * (Saa + 2 * Sab + Sbb) ≤
        (Saa + Sab + Sbb) * (4 * (C0 + C1 + C2) + 12000) := by
      have hexp : (Saa + Sab + Sbb) * (4 * (C0 + C1 + C2) + 12000) =
          Saa * (4 * (C0 + C1 + C2) + 11000) + Sab * (4 * (C0 + C1 + C2) + 11000) +
          Sbb * (4 * (C0 + C1 + C2) + 11000) + 1000 * (Saa + Sab + Sbb) := by ring
      rw [hexp]
      linarith only [hSaa_nn, hSab_nn, hSbb_nn]
    have heq1 : Saa * ((4 * (C0 + C1 + C2) + 11000) / (Q : ℝ)) +
        Sab * ((4 * (C0 + C1 + C2) + 11000) / (Q : ℝ)) +
        Sbb * ((4 * (C0 + C1 + C2) + 11000) / (Q : ℝ)) +
        49 * (Saa + 2 * Sab + Sbb) / (Q : ℝ) =
        (Saa * (4 * (C0 + C1 + C2) + 11000) + Sab * (4 * (C0 + C1 + C2) + 11000) +
          Sbb * (4 * (C0 + C1 + C2) + 11000) + 49 * (Saa + 2 * Sab + Sbb)) * (1 / (Q : ℝ)) := by
      ring
    have heq2 : (Saa + Sab + Sbb) * (4 * (C0 + C1 + C2) + 12000) / (Q : ℝ) =
        ((Saa + Sab + Sbb) * (4 * (C0 + C1 + C2) + 12000)) * (1 / (Q : ℝ)) := by ring
    rw [heq1, heq2]
    exact mul_le_mul_of_nonneg_right hnum (by positivity)
  linarith only [hmulX, hmulY, hmulZ, hmtail, hre1, hre2, hre3, hcover]

/-! ### Discarding tuples whose coordinate product is not squarefree -/

private lemma blk4_sqfHarmonic_eq {W M : ℕ} :
    TZPS.sqfHarmonic W M = ∑ a ∈ TZPS.CoordSqf M W, (1 : ℝ) / (a.totient : ℝ) := rfl

private lemma blk4_sqfHarmonic_nonneg {W M : ℕ} : 0 ≤ TZPS.sqfHarmonic W M := by
  rw [blk4_sqfHarmonic_eq]
  exact Finset.sum_nonneg fun a _ => by positivity

private lemma blk4_sum_CoordSqf_dvd_prime_le {W M p : ℕ} (hp : p.Prime) :
    (∑ d ∈ (TZPS.CoordSqf M W).filter (fun d => p ∣ d), (1 : ℝ) / (d.totient : ℝ)) ≤
      (1 / ((p : ℝ) - 1)) * TZPS.sqfHarmonic W M := by
  have hp_pos : (0 : ℝ) < (p : ℝ) - 1 := by
    have h2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
    linarith only [h2]
  have hpt : ∀ d ∈ (TZPS.CoordSqf M W).filter (fun d => p ∣ d),
      (1 : ℝ) / (d.totient : ℝ) = (1 / ((p : ℝ) - 1)) * ((1 : ℝ) / ((d / p).totient : ℝ)) := by
    intro d hd
    have hd' := TZPS.mem_CoordSqf_iff.mp (mem_filter.mp hd).1
    have hpd := (mem_filter.mp hd).2
    have hcop := TZPS.coprime_div_of_squarefree hd'.2.2.1 hpd
    have htot : (d.totient : ℝ) = ((p : ℝ) - 1) * ((d / p).totient : ℝ) := by
      have h1 : d.totient = p.totient * (d / p).totient := by
        conv_lhs => rw [← Nat.mul_div_cancel' hpd]
        exact Nat.totient_mul hcop
      rw [h1, Nat.totient_prime hp, Nat.cast_mul, Nat.cast_sub hp.one_le, Nat.cast_one]
    rw [htot]
    field_simp
  rw [Finset.sum_congr rfl hpt, ← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hinj : Set.InjOn (fun d : ℕ => d / p)
      (((TZPS.CoordSqf M W).filter (fun d => p ∣ d)) : Set ℕ) := by
    intro d1 hd1 d2 hd2 heq
    dsimp only at heq
    rw [← Nat.mul_div_cancel' (mem_filter.mp (Finset.mem_coe.mp hd1)).2,
      ← Nat.mul_div_cancel' (mem_filter.mp (Finset.mem_coe.mp hd2)).2, heq]
  have hsub : ((TZPS.CoordSqf M W).filter (fun d => p ∣ d)).image (fun d => d / p) ⊆
      TZPS.CoordSqf M W := by
    intro a ha
    obtain ⟨d, hd, rfl⟩ := mem_image.mp ha
    have hd' := TZPS.mem_CoordSqf_iff.mp (mem_filter.mp hd).1
    have hpd := (mem_filter.mp hd).2
    have hdvd : d / p ∣ d := ⟨p, by rw [mul_comm, Nat.mul_div_cancel' hpd]⟩
    exact TZPS.mem_CoordSqf_iff.mpr ⟨Nat.div_pos (Nat.le_of_dvd hd'.1 hpd) hp.pos,
      (Nat.div_le_self _ _).trans hd'.2.1, TZPS.squarefree_of_dvd hd'.2.2.1 hdvd,
      hd'.2.2.2.coprime_dvd_left hdvd⟩
  have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub
    (f := fun a : ℕ => (1 : ℝ) / (a.totient : ℝ)) (fun _ _ _ => by positivity)
  rw [Finset.sum_image hinj] at hle
  rw [blk4_sqfHarmonic_eq]
  exact hle

private lemma blk4_bad_exists_prime {M D : ℕ}
    {u : Fin 50 → ℕ} (hu : u ∈ TZPS.SqfTupleBox 50 M (TZPS.primorial D))
    (hns : ¬ Squarefree (∏ l : Fin 50, u l)) :
    ∃ pr ∈ (Finset.Ioc D M).filter Nat.Prime,
      ∃ i j : Fin 50, i ≠ j ∧ pr ∣ u i ∧ pr ∣ u j := by
  have hu_box := TZPS.mem_SqfTupleBox_iff.mp hu
  have hex : ∃ i j : Fin 50, i ≠ j ∧ ¬ Nat.Coprime (u i) (u j) := by
    by_contra hall
    push Not at hall
    exact hns (TZPS.squarefree_prod_of_pairwise_coprime (fun i => (hu_box i).2.2.1)
      (fun i j hij => hall i j hij))
  obtain ⟨i, j, hij, hncop⟩ := hex
  have hg_ne1 : Nat.gcd (u i) (u j) ≠ 1 := hncop
  have hpr_prime : (Nat.gcd (u i) (u j)).minFac.Prime := Nat.minFac_prime hg_ne1
  have hprg : (Nat.gcd (u i) (u j)).minFac ∣ Nat.gcd (u i) (u j) := Nat.minFac_dvd _
  have hpri : (Nat.gcd (u i) (u j)).minFac ∣ u i := hprg.trans (Nat.gcd_dvd_left _ _)
  have hprj : (Nat.gcd (u i) (u j)).minFac ∣ u j := hprg.trans (Nat.gcd_dvd_right _ _)
  have hprM : (Nat.gcd (u i) (u j)).minFac ≤ M :=
    le_trans (Nat.le_of_dvd (hu_box i).1 hpri) (hu_box i).2.1
  have hprD : D < (Nat.gcd (u i) (u j)).minFac :=
    TZPS.coprime_primorial_iff.mp (hu_box i).2.2.2 _ hpr_prime hpri
  exact ⟨(Nat.gcd (u i) (u j)).minFac, mem_filter.mpr ⟨mem_Ioc.mpr ⟨hprD, hprM⟩, hpr_prime⟩,
    i, j, hij, hpri, hprj⟩

private lemma blk4_pair_prime_sum {M W pr : ℕ} (hpr : pr.Prime) (i j : Fin 50) (hij : i ≠ j)
    (MF : ℝ) (hMF : 0 ≤ MF) :
    (∑ u ∈ TZPS.SqfTupleBox 50 M W,
      (if pr ∣ u i ∧ pr ∣ u j then MF / (∏ l : Fin 50, ((u l).totient : ℝ)) else 0)) ≤
      MF * ((1 / ((pr : ℝ) - 1)) ^ 2 * (TZPS.sqfHarmonic W M) ^ 50) := by
  have hpr_pos : (0 : ℝ) < (pr : ℝ) - 1 := by
    have h2 : (2 : ℝ) ≤ (pr : ℝ) := by exact_mod_cast hpr.two_le
    linarith only [h2]
  have hterm : ∀ u : Fin 50 → ℕ,
      (if pr ∣ u i ∧ pr ∣ u j then MF / (∏ l : Fin 50, ((u l).totient : ℝ)) else 0) =
      MF * ∏ l : Fin 50,
        ((if l ∈ ({i, j} : Finset (Fin 50)) then (if pr ∣ u l then (1 : ℝ) else 0) else 1) /
          ((u l).totient : ℝ)) := by
    intro u
    rw [Finset.prod_div_distrib, Finset.prod_ite_mem, Finset.univ_inter,
      Finset.prod_pair hij]
    by_cases h1 : pr ∣ u i
    · by_cases h2 : pr ∣ u j
      · simp [h1, h2, div_eq_mul_inv]
      · simp [h1, h2]
    · simp [h1]
  rw [Finset.sum_congr rfl (fun u _ => hterm u), ← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ hMF
  have hpi : TZPS.SqfTupleBox 50 M W = Fintype.piFinset (fun _ : Fin 50 => TZPS.CoordSqf M W) := rfl
  rw [hpi, ← Finset.prod_univ_sum
    (t := fun _ : Fin 50 => TZPS.CoordSqf M W)
    (f := fun (l : Fin 50) (d : ℕ) =>
      (if l ∈ ({i, j} : Finset (Fin 50)) then (if pr ∣ d then (1 : ℝ) else 0) else 1) /
        (d.totient : ℝ))]
  have hbound : ∀ l : Fin 50, (∑ d ∈ TZPS.CoordSqf M W,
      ((if l ∈ ({i, j} : Finset (Fin 50)) then (if pr ∣ d then (1 : ℝ) else 0) else 1) /
        (d.totient : ℝ))) ≤
      (if l ∈ ({i, j} : Finset (Fin 50)) then (1 / ((pr : ℝ) - 1)) else 1) *
        TZPS.sqfHarmonic W M := by
    intro l
    by_cases hl : l ∈ ({i, j} : Finset (Fin 50))
    · simp only [hl, ↓reduceIte]
      have heq : (∑ d ∈ TZPS.CoordSqf M W,
          ((if pr ∣ d then (1 : ℝ) else 0) / (d.totient : ℝ))) =
          ∑ d ∈ (TZPS.CoordSqf M W).filter (fun d => pr ∣ d), (1 : ℝ) / (d.totient : ℝ) := by
        rw [Finset.sum_filter]
        exact Finset.sum_congr rfl fun d _ => by split_ifs <;> simp only [zero_div]
      rw [heq]
      exact blk4_sum_CoordSqf_dvd_prime_le hpr
    · simp only [hl, ↓reduceIte, one_mul]
      rw [blk4_sqfHarmonic_eq]
  have hnn : ∀ l : Fin 50, (0 : ℝ) ≤ ∑ d ∈ TZPS.CoordSqf M W,
      ((if l ∈ ({i, j} : Finset (Fin 50)) then (if pr ∣ d then (1 : ℝ) else 0) else 1) /
        (d.totient : ℝ)) := by
    intro l
    refine Finset.sum_nonneg fun d _ => ?_
    have : (0 : ℝ) ≤ (if l ∈ ({i, j} : Finset (Fin 50)) then
        (if pr ∣ d then (1 : ℝ) else 0) else 1) := by split_ifs <;> norm_num
    positivity
  refine (TZPS.prod_le_prod_nonneg (fun l _ => hnn l) (fun l _ => hbound l)).trans_eq ?_
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_pair hij]
  ring

private lemma blk4_bad_sum_le {M D : ℕ} (hD : 10 ≤ D) (MF : ℝ) (hMF : 0 ≤ MF) :
    (∑ u ∈ TZPS.SqfTupleBox 50 M (TZPS.primorial D),
      (if Squarefree (∏ l : Fin 50, u l) then 0
       else MF / (∏ l : Fin 50, ((u l).totient : ℝ)))) ≤
      MF * 2500 * (2 / (D : ℝ)) * (TZPS.sqfHarmonic (TZPS.primorial D) M) ^ 50 := by
  have hDR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (show 0 < D by omega)
  have hsqfH_nn : (0 : ℝ) ≤ TZPS.sqfHarmonic (TZPS.primorial D) M := blk4_sqfHarmonic_nonneg
  have hnn2 : ∀ (pr : ℕ) (i j : Fin 50) (u : Fin 50 → ℕ), (0 : ℝ) ≤
      (if i ≠ j ∧ pr ∣ u i ∧ pr ∣ u j then MF / (∏ l : Fin 50, ((u l).totient : ℝ)) else 0) := by
    intro pr i j u
    split_ifs
    · positivity
    · exact le_rfl
  have hpt : ∀ u ∈ TZPS.SqfTupleBox 50 M (TZPS.primorial D),
      (if Squarefree (∏ l : Fin 50, u l) then 0
       else MF / (∏ l : Fin 50, ((u l).totient : ℝ))) ≤
      ∑ pr ∈ (Finset.Ioc D M).filter Nat.Prime, ∑ i : Fin 50, ∑ j : Fin 50,
        (if i ≠ j ∧ pr ∣ u i ∧ pr ∣ u j then
          MF / (∏ l : Fin 50, ((u l).totient : ℝ)) else 0) := by
    intro u hu
    split_ifs with hsq
    · exact Finset.sum_nonneg fun pr _ => Finset.sum_nonneg fun i _ =>
        Finset.sum_nonneg fun j _ => hnn2 pr i j u
    · obtain ⟨pr, hprmem, i, j, hij, hdvd1, hdvd2⟩ := blk4_bad_exists_prime hu hsq
      have hc : i ≠ j ∧ pr ∣ u i ∧ pr ∣ u j := ⟨hij, hdvd1, hdvd2⟩
      have hterm_eq : (if i ≠ j ∧ pr ∣ u i ∧ pr ∣ u j then
          MF / (∏ l : Fin 50, ((u l).totient : ℝ)) else 0) =
          MF / (∏ l : Fin 50, ((u l).totient : ℝ)) :=
        ite_eq_left_of_eq_true _ _ (eq_true hc)
      have step1 : MF / (∏ l : Fin 50, ((u l).totient : ℝ)) ≤
          ∑ j' : Fin 50, (if i ≠ j' ∧ pr ∣ u i ∧ pr ∣ u j' then
            MF / (∏ l : Fin 50, ((u l).totient : ℝ)) else 0) :=
        le_trans (le_of_eq hterm_eq.symm)
          (Finset.single_le_sum (fun j' _ => hnn2 pr i j' u) (mem_univ j))
      have step2 : (∑ j' : Fin 50, (if i ≠ j' ∧ pr ∣ u i ∧ pr ∣ u j' then
            MF / (∏ l : Fin 50, ((u l).totient : ℝ)) else 0)) ≤
          ∑ i' : Fin 50, ∑ j' : Fin 50, (if i' ≠ j' ∧ pr ∣ u i' ∧ pr ∣ u j' then
            MF / (∏ l : Fin 50, ((u l).totient : ℝ)) else 0) :=
        Finset.single_le_sum
          (f := fun i' : Fin 50 => ∑ j' : Fin 50, (if i' ≠ j' ∧ pr ∣ u i' ∧ pr ∣ u j' then
            MF / (∏ l : Fin 50, ((u l).totient : ℝ)) else 0))
          (fun i' _ => Finset.sum_nonneg fun j' _ => hnn2 pr i' j' u) (mem_univ i)
      have step3 : (∑ i' : Fin 50, ∑ j' : Fin 50, (if i' ≠ j' ∧ pr ∣ u i' ∧ pr ∣ u j' then
            MF / (∏ l : Fin 50, ((u l).totient : ℝ)) else 0)) ≤
          ∑ pr' ∈ (Finset.Ioc D M).filter Nat.Prime, ∑ i' : Fin 50, ∑ j' : Fin 50,
            (if i' ≠ j' ∧ pr' ∣ u i' ∧ pr' ∣ u j' then
              MF / (∏ l : Fin 50, ((u l).totient : ℝ)) else 0) :=
        Finset.single_le_sum
          (f := fun pr' : ℕ => ∑ i' : Fin 50, ∑ j' : Fin 50,
            (if i' ≠ j' ∧ pr' ∣ u i' ∧ pr' ∣ u j' then
              MF / (∏ l : Fin 50, ((u l).totient : ℝ)) else 0))
          (fun pr' _ => Finset.sum_nonneg fun i' _ =>
            Finset.sum_nonneg fun j' _ => hnn2 pr' i' j' u) hprmem
      exact le_trans step1 (le_trans step2 step3)
  refine (Finset.sum_le_sum hpt).trans ?_
  rw [Finset.sum_comm]
  have hstep : ∀ pr ∈ (Finset.Ioc D M).filter Nat.Prime,
      (∑ u ∈ TZPS.SqfTupleBox 50 M (TZPS.primorial D), ∑ i : Fin 50, ∑ j : Fin 50,
        (if i ≠ j ∧ pr ∣ u i ∧ pr ∣ u j then
          MF / (∏ l : Fin 50, ((u l).totient : ℝ)) else 0)) ≤
      2500 * (MF * ((1 / ((pr : ℝ) - 1)) ^ 2 *
        (TZPS.sqfHarmonic (TZPS.primorial D) M) ^ 50)) := by
    intro pr hpr
    have hpr_prime : pr.Prime := (mem_filter.mp hpr).2
    have hbnd_nn : (0 : ℝ) ≤ MF * ((1 / ((pr : ℝ) - 1)) ^ 2 *
        (TZPS.sqfHarmonic (TZPS.primorial D) M) ^ 50) := by
      have h1 : (0 : ℝ) ≤ (1 / ((pr : ℝ) - 1)) ^ 2 := by positivity
      exact mul_nonneg hMF (mul_nonneg h1 (pow_nonneg hsqfH_nn 50))
    rw [Finset.sum_comm]
    have hinner : ∀ i : Fin 50,
        (∑ u ∈ TZPS.SqfTupleBox 50 M (TZPS.primorial D), ∑ j : Fin 50,
          (if i ≠ j ∧ pr ∣ u i ∧ pr ∣ u j then
            MF / (∏ l : Fin 50, ((u l).totient : ℝ)) else 0)) ≤
        50 * (MF * ((1 / ((pr : ℝ) - 1)) ^ 2 *
          (TZPS.sqfHarmonic (TZPS.primorial D) M) ^ 50)) := by
      intro i
      rw [Finset.sum_comm]
      have h2 : ∀ j : Fin 50,
          (∑ u ∈ TZPS.SqfTupleBox 50 M (TZPS.primorial D),
            (if i ≠ j ∧ pr ∣ u i ∧ pr ∣ u j then
              MF / (∏ l : Fin 50, ((u l).totient : ℝ)) else 0)) ≤
          MF * ((1 / ((pr : ℝ) - 1)) ^ 2 *
            (TZPS.sqfHarmonic (TZPS.primorial D) M) ^ 50) := by
        intro j
        by_cases hne : i = j
        · have hzero : ∀ u : Fin 50 → ℕ,
              (if i ≠ j ∧ pr ∣ u i ∧ pr ∣ u j then
                MF / (∏ l : Fin 50, ((u l).totient : ℝ)) else 0) = 0 := by
            intro u
            simp only [hne, ne_eq, not_true_eq_false, false_and, ↓reduceIte]
          rw [Finset.sum_congr rfl (fun u _ => hzero u), Finset.sum_const_zero]
          exact hbnd_nn
        · have hcongr : ∀ u : Fin 50 → ℕ,
              (if i ≠ j ∧ pr ∣ u i ∧ pr ∣ u j then
                MF / (∏ l : Fin 50, ((u l).totient : ℝ)) else 0) =
              (if pr ∣ u i ∧ pr ∣ u j then
                MF / (∏ l : Fin 50, ((u l).totient : ℝ)) else 0) := by
            intro u
            simp only [hne, ne_eq, not_false_eq_true, true_and]
          rw [Finset.sum_congr rfl (fun u _ => hcongr u)]
          exact blk4_pair_prime_sum hpr_prime i j hne MF hMF
      refine (Finset.sum_le_sum (fun j _ => h2 j)).trans ?_
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      norm_num
    refine (Finset.sum_le_sum (fun i _ => hinner i)).trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hre : (50 : ℝ) * (50 * (MF * ((1 / ((pr : ℝ) - 1)) ^ 2 *
        (TZPS.sqfHarmonic (TZPS.primorial D) M) ^ 50))) =
        2500 * (MF * ((1 / ((pr : ℝ) - 1)) ^ 2 *
          (TZPS.sqfHarmonic (TZPS.primorial D) M) ^ 50)) := by ring
    exact le_of_eq hre
  refine (Finset.sum_le_sum hstep).trans ?_
  have hre : ∀ pr : ℕ, 2500 * (MF * ((1 / ((pr : ℝ) - 1)) ^ 2 *
      (TZPS.sqfHarmonic (TZPS.primorial D) M) ^ 50)) =
      (2500 * MF * (TZPS.sqfHarmonic (TZPS.primorial D) M) ^ 50) *
        ((1 : ℝ) / ((pr : ℝ) - 1) ^ 2) := by
    intro pr
    rw [div_pow, one_pow]
    ring
  rw [Finset.sum_congr rfl (fun pr _ => hre pr), ← Finset.mul_sum]
  have htail := TZPS.sum_inv_prime_sub_one_sq_le D M (by omega)
  have hco_nn : (0 : ℝ) ≤ 2500 * MF * (TZPS.sqfHarmonic (TZPS.primorial D) M) ^ 50 :=
    mul_nonneg (by linarith only [hMF]) (pow_nonneg hsqfH_nn 50)
  have hfin := mul_le_mul_of_nonneg_left htail hco_nn
  refine hfin.trans_eq ?_
  ring

/-! ### Assembling the Option II lower bound -/

private lemma blk4_Nsub_succ {n : ℕ} (hn : n < N_bin) :
    ((N_bin + m0_bin - n - 1 : ℕ) : ℝ) + 1 = ((N_bin + m0_bin - n : ℕ) : ℝ) := by
  have hm : m0_bin = 100 := rfl
  have h : (N_bin + m0_bin - n - 1) + 1 = N_bin + m0_bin - n := by omega
  exact_mod_cast h

private lemma blk4_optII_sum_bound {n i j : ℕ} (hn : n < N_bin)
    (h : i + j ≤ (N_bin - n - 1) + m0_bin - 2) : i + j + n + 3 ≤ N_bin + m0_bin := by
  have hm : m0_bin = 100 := rfl
  omega

private lemma blk4_diagTerm_eq {n : ℕ} (hn : n < N_bin) :
    ((hPolyNat n : ℝ)) ^ 2 *
      (((N_bin + m0_bin - n - 1 : ℕ) : ℝ) * W49Exact0 n + W49Exact1mw n) =
      ∑ mu ∈ Finset.range 49, (if mu ≤ n then (dConv 49 (n - mu) : ℝ) *
        (((hPolyNat n : ℝ)) ^ 2 * (((N_bin + m0_bin - n : ℕ) : ℝ) * muBSpline 49 0 mu -
          muBSpline 49 1 mu)) else 0) := by
  rw [← blk4_Nsub_succ hn]
  unfold W49Exact0 W49Exact1mw
  rw [mul_add, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun mu _ => by split_ifs <;> ring

private lemma blk4_offTerm_eq (n : ℕ) :
    rowSaa n * W48ExactB0 n + rowSab n * W48ExactB1 n + rowSbb n * W48ExactB2 n =
      ∑ mu ∈ Finset.range 48, (if mu ≤ n then (dConv 48 (n - mu) : ℝ) *
        (rowSaa n * (muBSpline 48 0 mu - 2 * muBSpline 48 1 mu + muBSpline 48 2 mu) +
          rowSab n * (2 * muBSpline 48 1 mu - 2 * muBSpline 48 2 mu) +
          rowSbb n * muBSpline 48 2 mu) else 0) := by
  unfold W48ExactB0 W48ExactB1 W48ExactB2
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun mu _ => by split_ifs <;> ring

private lemma blk4_VdiagB_zero_or_box {Q : ℕ} (b : Fin 49 → ℕ) (c : ℕ) :
    blk4_VdiagB Q b c = 0 ∨ (∑ j : Fin 49, b j) + c + 50 ≤ (N_bin + m0_bin) * Q := by
  unfold blk4_VdiagB
  by_cases h : (∀ j : Fin 49, b j < N_bin * Q) ∧ (∑ j : Fin 49, b j) / Q < N_bin ∧
      (∑ j : Fin 49, b j) % Q + 49 ≤ Q ∧
      (∑ j : Fin 49, b j) + c + 50 ≤ (N_bin + m0_bin) * Q
  · exact Or.inr h.2.2.2
  · exact Or.inl (by simp only [h, ↓reduceIte])

private lemma blk4_VoffB_box_bound {Q : ℕ} (hQ : 100 ≤ Q) (b : Fin 48 → ℕ) (c1 c2 : ℕ)
    (hnN : (∑ j : Fin 48, b j) / Q < N_bin)
    (hrQ : (∑ j : Fin 48, b j) % Q + 50 ≤ Q)
    (hpair : (c1 / Q, c2 / Q) ∈ optIIPairs ((∑ j : Fin 48, b j) / Q)) :
    (∑ j : Fin 48, b j) + c1 + c2 + 50 ≤ (N_bin + m0_bin) * Q := by
  have hdmS := Nat.div_add_mod' (∑ j : Fin 48, b j) Q
  have hdm1 := Nat.div_add_mod' c1 Q
  have hdm2 := Nat.div_add_mod' c2 Q
  have hm1 : c1 % Q < Q := Nat.mod_lt _ (by omega)
  have hm2 : c2 % Q < Q := Nat.mod_lt _ (by omega)
  have hp := blk4_mem_optIIPairs.mp hpair
  dsimp only at hp
  have hsum3 : c1 / Q + c2 / Q + (∑ j : Fin 48, b j) / Q + 3 ≤ N_bin + m0_bin :=
    blk4_optII_sum_bound hnN hp.2.2
  have hmul : (c1 / Q + c2 / Q + (∑ j : Fin 48, b j) / Q + 3) * Q ≤ (N_bin + m0_bin) * Q :=
    Nat.mul_le_mul_right Q hsum3
  have hexp : (c1 / Q + c2 / Q + (∑ j : Fin 48, b j) / Q + 3) * Q =
      c1 / Q * Q + c2 / Q * Q + (∑ j : Fin 48, b j) / Q * Q + Q + Q + Q := by ring
  omega

private lemma blk4_VoffB_zero_or_box {Q : ℕ} (hQ : 100 ≤ Q) (b : Fin 48 → ℕ) (c1 c2 : ℕ) :
    blk4_VoffB Q b c1 c2 = 0 ∨
      (∑ j : Fin 48, b j) + c1 + c2 + 50 ≤ (N_bin + m0_bin) * Q := by
  unfold blk4_VoffB
  by_cases hcond : (∀ j : Fin 48, b j < N_bin * Q) ∧ (∑ j : Fin 48, b j) / Q < N_bin ∧
      (∑ j : Fin 48, b j) % Q + 50 ≤ Q
  · by_cases hpair : (c1 / Q, c2 / Q) ∈ optIIPairs ((∑ j : Fin 48, b j) / Q)
    · exact Or.inr (blk4_VoffB_box_bound hQ b c1 c2 hcond.2.1 hcond.2.2 hpair)
    · exact Or.inl (by simp only [hpair, ↓reduceIte, zero_mul, ite_self])
  · exact Or.inl (by simp only [hcond, ↓reduceIte])

private noncomputable def blk4_Fdiag (Q R : ℕ) (m : Fin 50) (b : Fin 50 → ℕ) : ℝ :=
  if (∑ l : Fin 50, qbin Q R (b l)) + 50 ≤ (N_bin + m0_bin) * Q then
    GStep m (tOf R b) * GStep m (tOf R b) / (∏ l : Fin 50, ((b l).totient : ℝ))
  else 0

private noncomputable def blk4_Foff (Q R : ℕ) (m1 : Fin 50) (z : Fin 49) (b : Fin 50 → ℕ) : ℝ :=
  if (∑ l : Fin 50, qbin Q R (b l)) + 50 ≤ (N_bin + m0_bin) * Q then
    GStep m1 (tOf R b) * GStep (m1.succAbove z) (tOf R b) /
      (∏ l : Fin 50, ((b l).totient : ℝ))
  else 0

private lemma blk4_Fdiag_nonneg (Q R : ℕ) (m : Fin 50) (b : Fin 50 → ℕ) :
    0 ≤ blk4_Fdiag Q R m b := by
  unfold blk4_Fdiag
  split_ifs
  · exact div_nonneg (mul_self_nonneg _) (Finset.prod_nonneg fun l _ => Nat.cast_nonneg _)
  · exact le_rfl

private lemma blk4_Foff_nonneg (Q R : ℕ) (m1 : Fin 50) (z : Fin 49) (b : Fin 50 → ℕ) :
    0 ≤ blk4_Foff Q R m1 z b := by
  unfold blk4_Foff
  split_ifs
  · exact div_nonneg (mul_nonneg (blk4_GStep_nonneg _ _) (blk4_GStep_nonneg _ _))
      (Finset.prod_nonneg fun l _ => Nat.cast_nonneg _)
  · exact le_rfl

private lemma blk4_Fdiag_lower {Q R M W : ℕ} (hQ : 100 ≤ Q) (hR : 2 ≤ R) (m : Fin 50)
    (wlo : ℝ) (hwlo_nn : 0 ≤ wlo)
    (hwlo : ∀ qv : ℕ, qv < (N_bin + m0_bin) * Q → wlo ≤ blk4_binWeight Q R M W qv) :
    (∑ q ∈ Fintype.piFinset (fun _ : Fin 50 => Finset.range ((N_bin + m0_bin) * Q)),
      blk4_VdiagB Q (Fin.removeNth m q) (q m)) * wlo ^ 50 ≤
    ∑ b ∈ TZPS.SqfTupleBox 50 M W, blk4_Fdiag Q R m b := by
  refine blk4_box_sum_lower (Q := Q) (R := R) (blk4_Fdiag Q R m) (blk4_Fdiag_nonneg Q R m) _
    (fun q => blk4_VdiagB Q (Fin.removeNth m q) (q m))
    (fun q _ => blk4_VdiagB_nonneg Q _ _) ?_ wlo hwlo_nn ?_
  · intro q hq b hb
    have hb' := mem_filter.mp hb
    have hqb := hb'.2
    rcases blk4_VdiagB_zero_or_box (Q := Q) (Fin.removeNth m q) (q m) with hz | hbox
    · rw [hz, zero_div]; exact blk4_Fdiag_nonneg Q R m b
    · have hsumq : (∑ l : Fin 50, qbin Q R (b l)) = ∑ l : Fin 50, q l :=
        Finset.sum_congr rfl fun l _ => hqb l
      have hsplit : (∑ l : Fin 50, q l) = q m + ∑ j : Fin 49, Fin.removeNth m q j :=
        Fin.sum_univ_succAbove q m
      have hboxb : (∑ l : Fin 50, qbin Q R (b l)) + 50 ≤ (N_bin + m0_bin) * Q := by
        rw [hsumq, hsplit]; omega
      unfold blk4_Fdiag
      simp only [hboxb, ↓reduceIte]
      exact div_le_div_of_nonneg_right (blk4_Vdiag_le_GStep hQ hR m q b hb'.1 hqb)
        (Finset.prod_nonneg fun l _ => Nat.cast_nonneg _)
  · intro q hq l
    exact hwlo (q l) (mem_range.mp (Fintype.mem_piFinset.mp hq l))

private lemma blk4_Foff_lower {Q R M W : ℕ} (hQ : 100 ≤ Q) (hR : 2 ≤ R)
    (m1 : Fin 50) (z : Fin 49)
    (wlo : ℝ) (hwlo_nn : 0 ≤ wlo)
    (hwlo : ∀ qv : ℕ, qv < (N_bin + m0_bin) * Q → wlo ≤ blk4_binWeight Q R M W qv) :
    (∑ q ∈ Fintype.piFinset (fun _ : Fin 50 => Finset.range ((N_bin + m0_bin) * Q)),
      blk4_VoffB Q (Fin.removeNth z (Fin.removeNth m1 q)) (q m1) (Fin.removeNth m1 q z)) *
      wlo ^ 50 ≤
    ∑ b ∈ TZPS.SqfTupleBox 50 M W, blk4_Foff Q R m1 z b := by
  refine blk4_box_sum_lower (Q := Q) (R := R) (blk4_Foff Q R m1 z) (blk4_Foff_nonneg Q R m1 z) _
    (fun q => blk4_VoffB Q (Fin.removeNth z (Fin.removeNth m1 q)) (q m1) (Fin.removeNth m1 q z))
    (fun q _ => blk4_VoffB_nonneg Q _ _ _) ?_ wlo hwlo_nn ?_
  · intro q hq b hb
    have hb' := mem_filter.mp hb
    have hqb := hb'.2
    rcases blk4_VoffB_zero_or_box hQ (Fin.removeNth z (Fin.removeNth m1 q)) (q m1)
        (Fin.removeNth m1 q z) with hz | hbox
    · rw [hz, zero_div]; exact blk4_Foff_nonneg Q R m1 z b
    · have hsumq : (∑ l : Fin 50, qbin Q R (b l)) = ∑ l : Fin 50, q l :=
        Finset.sum_congr rfl fun l _ => hqb l
      have hsplit : (∑ l : Fin 50, q l) =
          q m1 + (Fin.removeNth m1 q z + ∑ j : Fin 48, Fin.removeNth z (Fin.removeNth m1 q) j) := by
        rw [Fin.sum_univ_succAbove q m1]
        exact congrArg (fun x => q m1 + x)
          (Fin.sum_univ_succAbove (fun j => q (m1.succAbove j)) z)
      have hboxb : (∑ l : Fin 50, qbin Q R (b l)) + 50 ≤ (N_bin + m0_bin) * Q := by
        rw [hsumq, hsplit]; omega
      unfold blk4_Foff
      simp only [hboxb, ↓reduceIte]
      exact div_le_div_of_nonneg_right (blk4_Voff_le_GStep hQ hR m1 z q b hb'.1 hqb)
        (Finset.prod_nonneg fun l _ => Nat.cast_nonneg _)
  · intro q hq l
    exact hwlo (q l) (mem_range.mp (Fintype.mem_piFinset.mp hq l))

private lemma blk4_Dsqf_eq_full {R W : ℕ} :
    TZPS.D_sqf 50 (Rplus R) W (yWeight R W) =
      ∑ u ∈ TZPS.SqfTupleBox 50 (Rplus R) W,
        (yWeight R W u) ^ 2 / (∏ l : Fin 50, ((u l).totient : ℝ)) := by
  unfold TZPS.D_sqf
  refine Finset.sum_subset (Finset.filter_subset _ _) ?_
  intro u hu hnot
  have hns : ¬ Squarefree (∏ i : Fin 50, u i) := fun hsq => hnot (mem_filter.mpr ⟨hu, hsq⟩)
  have hnotT : u ∉ Tplus R W := by
    intro hT
    exact hns (mem_filter.mp hT).2.1
  unfold yWeight
  simp only [hnotT, ↓reduceIte, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, zero_div]

private lemma blk4_pointwise_lower {Q R W : ℕ} (hQ : 100 ≤ Q) (hR : 2 ≤ R) {M_F : ℝ}
    (hF_bd : ∀ t : Fin 50 → ℝ, 0 ≤ FStep t ∧ FStep t ≤ M_F)
    (u : Fin 50 → ℕ) (hu : u ∈ TZPS.SqfTupleBox 50 (Rplus R) W) :
    (∑ m : Fin 50, blk4_Fdiag Q R m u) + (∑ m1 : Fin 50, ∑ z : Fin 49, blk4_Foff Q R m1 z u) -
      (if Squarefree (∏ l : Fin 50, u l) then 0
       else M_F ^ 2 / (∏ l : Fin 50, ((u l).totient : ℝ))) ≤
    (yWeight R W u) ^ 2 / (∏ l : Fin 50, ((u l).totient : ℝ)) := by
  have hQ1 : 1 ≤ Q := by omega
  have hu_box := TZPS.mem_SqfTupleBox_iff.mp hu
  have hprod_nn : (0 : ℝ) ≤ ∏ l : Fin 50, ((u l).totient : ℝ) :=
    Finset.prod_nonneg fun l _ => Nat.cast_nonneg _
  have hRHS_nn : 0 ≤ (yWeight R W u) ^ 2 / (∏ l : Fin 50, ((u l).totient : ℝ)) :=
    div_nonneg (sq_nonneg _) hprod_nn
  have hbadnn : (0 : ℝ) ≤ (if Squarefree (∏ l : Fin 50, u l) then 0
      else M_F ^ 2 / (∏ l : Fin 50, ((u l).totient : ℝ))) := by
    split_ifs
    · exact le_rfl
    · exact div_nonneg (sq_nonneg _) hprod_nn
  by_cases hbox : (∑ l : Fin 50, qbin Q R (u l)) + 50 ≤ (N_bin + m0_bin) * Q
  · have hcard : (Finset.univ : Finset (Fin 50)).card = 50 := by simp
    have hsum_lt : (∑ i : Fin 50, tOf R u i) < ((N_bin + m0_bin : ℕ) : ℝ) * delta_bin :=
      blk4_sum_log_lt_of_sum_qbin_le (Finset.univ : Finset (Fin 50)) Finset.univ_nonempty
        (M := N_bin + m0_bin) hQ1 hR u (fun l _ => (hu_box l).1)
        (fun l => qbin Q R (u l)) (fun l _ => rfl) (by rw [hcard]; exact hbox)
    have hFStep : FStep (tOf R u) = ∑ m : Fin 50, GStep m (tOf R u) := by
      unfold FStep
      simp only [hsum_lt, ↓reduceIte]
    have hsq : (∑ m : Fin 50, GStep m (tOf R u)) * (∑ m : Fin 50, GStep m (tOf R u)) =
        (∑ m : Fin 50, GStep m (tOf R u) * GStep m (tOf R u)) +
        ∑ m1 : Fin 50, ∑ z : Fin 49,
          GStep m1 (tOf R u) * GStep (m1.succAbove z) (tOf R u) := by
      rw [Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun m1 _ => ?_
      rw [Finset.mul_sum,
        Fin.sum_univ_succAbove (fun m2 => GStep m1 (tOf R u) * GStep m2 (tOf R u)) m1]
    have hexp : (∑ m : Fin 50, blk4_Fdiag Q R m u) +
        (∑ m1 : Fin 50, ∑ z : Fin 49, blk4_Foff Q R m1 z u) =
        (FStep (tOf R u)) ^ 2 / (∏ l : Fin 50, ((u l).totient : ℝ)) := by
      have he1 : ∀ m : Fin 50, blk4_Fdiag Q R m u =
          GStep m (tOf R u) * GStep m (tOf R u) / (∏ l : Fin 50, ((u l).totient : ℝ)) := by
        intro m; unfold blk4_Fdiag; simp only [hbox, ↓reduceIte]
      have he2 : ∀ (m1 : Fin 50) (z : Fin 49), blk4_Foff Q R m1 z u =
          GStep m1 (tOf R u) * GStep (m1.succAbove z) (tOf R u) /
            (∏ l : Fin 50, ((u l).totient : ℝ)) := by
        intro m1 z; unfold blk4_Foff; simp only [hbox, ↓reduceIte]
      have hinner : ∀ m1 : Fin 50,
          (∑ z : Fin 49, GStep m1 (tOf R u) * GStep (m1.succAbove z) (tOf R u) /
            (∏ l : Fin 50, ((u l).totient : ℝ))) =
          (∑ z : Fin 49, GStep m1 (tOf R u) * GStep (m1.succAbove z) (tOf R u)) /
            (∏ l : Fin 50, ((u l).totient : ℝ)) := fun m1 => (Finset.sum_div _ _ _).symm
      rw [Finset.sum_congr rfl (fun m _ => he1 m),
        Finset.sum_congr rfl (fun m1 (_ : m1 ∈ (Finset.univ : Finset (Fin 50))) =>
          Finset.sum_congr rfl (fun z _ => he2 m1 z)),
        Finset.sum_congr rfl (fun m1 (_ : m1 ∈ (Finset.univ : Finset (Fin 50))) => hinner m1)]
      rw [← Finset.sum_div, ← Finset.sum_div, ← add_div, hFStep, sq, hsq]
    rw [hexp]
    by_cases hsqf : Squarefree (∏ l : Fin 50, u l)
    · simp only [hsqf, ↓reduceIte, sub_zero]
      have hprod_le : (∏ i : Fin 50, u i) ≤ Rplus R :=
        blk4_prod_le_Rplus_of_sum_tOf_lt hR (fun i => (hu_box i).1) hsum_lt
      have huT : u ∈ Tplus R W := by
        unfold Tplus TZPS.TupleBox
        exact mem_filter.mpr ⟨hu, hsqf, hprod_le⟩
      unfold yWeight
      simp only [huT, ↓reduceIte]
      exact le_rfl
    · simp only [hsqf, ↓reduceIte]
      have hFle : (FStep (tOf R u)) ^ 2 ≤ M_F ^ 2 :=
        pow_le_pow_left₀ (hF_bd (tOf R u)).1 (hF_bd (tOf R u)).2 2
      have hdiv : (FStep (tOf R u)) ^ 2 / (∏ l : Fin 50, ((u l).totient : ℝ)) ≤
          M_F ^ 2 / (∏ l : Fin 50, ((u l).totient : ℝ)) :=
        div_le_div_of_nonneg_right hFle hprod_nn
      linarith only [hdiv, hRHS_nn]
  · have he1 : ∀ m : Fin 50, blk4_Fdiag Q R m u = 0 := by
      intro m; unfold blk4_Fdiag; simp only [hbox, ↓reduceIte]
    have he2 : ∀ (m1 : Fin 50) (z : Fin 49), blk4_Foff Q R m1 z u = 0 := by
      intro m1 z; unfold blk4_Foff; simp only [hbox, ↓reduceIte]
    rw [Finset.sum_congr rfl (fun m _ => he1 m),
      Finset.sum_congr rfl (fun m1 (_ : m1 ∈ (Finset.univ : Finset (Fin 50))) =>
        Finset.sum_congr rfl (fun z _ => he2 m1 z))]
    simp only [Finset.sum_const_zero, add_zero]
    linarith only [hbadnn, hRHS_nn]

private lemma blk4_diag_disc_lower {Q : ℕ} (hQ : 100 ≤ Q) (CdA CdB : ℕ → ℝ)
    (hCdA : ∀ mu : ℕ, 0 ≤ CdA mu) (hCdB : ∀ mu : ℕ, 0 ≤ CdB mu)
    (hmA : ∀ mu : ℕ, |(1 / ((Q : ℝ) ^ 49)) *
      (∑ r ∈ Finset.range Q, (irwinHallCount 49 Q (mu * Q + r) : ℝ)) - muBSpline 49 0 mu| ≤
        CdA mu / (Q : ℝ))
    (hmB : ∀ mu : ℕ, |(1 / ((Q : ℝ) ^ 50)) *
      (∑ r ∈ Finset.range Q, ((r : ℝ)) * (irwinHallCount 49 Q (mu * Q + r) : ℝ)) -
        muBSpline 49 1 mu| ≤ CdB mu / (Q : ℝ)) :
    (∑ n ∈ Finset.range N_bin, ((hPolyNat n : ℝ)) ^ 2 *
        (((N_bin + m0_bin - n - 1 : ℕ) : ℝ) * W49Exact0 n + W49Exact1mw n)) -
      (∑ n ∈ Finset.range N_bin, ∑ mu ∈ Finset.range 49,
        (if mu ≤ n then (dConv 49 (n - mu) : ℝ) *
          (((hPolyNat n : ℝ)) ^ 2 * (1300 * (CdA mu + CdB mu) + 70000)) else 0)) / (Q : ℝ) ≤
    (1 / ((Q : ℝ) ^ 50)) * (∑ n ∈ Finset.range N_bin, ∑ mu ∈ Finset.range 49,
      (if mu ≤ n then (dConv 49 (n - mu) : ℝ) *
        ∑ r0 ∈ Finset.range Q, blk4_wdiag Q n r0 * (irwinHallCount 49 Q (mu * Q + r0) : ℝ)
       else 0)) := by
  rw [Finset.mul_sum, Finset.sum_div, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun n hn => ?_
  have hnN : n < N_bin := mem_range.mp hn
  rw [blk4_diagTerm_eq hnN, Finset.mul_sum, Finset.sum_div, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun mu _ => ?_
  split_ifs with hmu
  · have hmom := blk4_wdiag_moment (Q := Q) (n := n) (mu := mu) hQ (hCdA mu) (hCdB mu) (hmA mu) (hmB mu)
    have hd := mul_le_mul_of_nonneg_left hmom (Nat.cast_nonneg (dConv 49 (n - mu)))
    have hre1 : (dConv 49 (n - mu) : ℝ) * (((hPolyNat n : ℝ)) ^ 2 *
        (((N_bin + m0_bin - n : ℕ) : ℝ) * muBSpline 49 0 mu - muBSpline 49 1 mu) -
        ((hPolyNat n : ℝ)) ^ 2 * (1300 * (CdA mu + CdB mu) + 70000) / (Q : ℝ)) =
        (dConv 49 (n - mu) : ℝ) * (((hPolyNat n : ℝ)) ^ 2 *
          (((N_bin + m0_bin - n : ℕ) : ℝ) * muBSpline 49 0 mu - muBSpline 49 1 mu)) -
        (dConv 49 (n - mu) : ℝ) * (((hPolyNat n : ℝ)) ^ 2 *
          (1300 * (CdA mu + CdB mu) + 70000)) / (Q : ℝ) := by ring
    have hre2 : (dConv 49 (n - mu) : ℝ) * ((1 / ((Q : ℝ) ^ 50)) *
        ∑ r0 ∈ Finset.range Q, blk4_wdiag Q n r0 *
          (irwinHallCount 49 Q (mu * Q + r0) : ℝ)) =
        (1 / ((Q : ℝ) ^ 50)) * ((dConv 49 (n - mu) : ℝ) *
          ∑ r0 ∈ Finset.range Q, blk4_wdiag Q n r0 *
            (irwinHallCount 49 Q (mu * Q + r0) : ℝ)) := by ring
    linarith only [hd, hre1, hre2]
  · simp only [zero_div, sub_zero, mul_zero, le_refl]

private lemma blk4_off_disc_lower {Q : ℕ} (hQ : 100 ≤ Q) (CoA CoB CoC : ℕ → ℝ)
    (hCoA : ∀ mu : ℕ, 0 ≤ CoA mu) (hCoB : ∀ mu : ℕ, 0 ≤ CoB mu) (hCoC : ∀ mu : ℕ, 0 ≤ CoC mu)
    (hm0 : ∀ mu : ℕ, |(1 / ((Q : ℝ) ^ 48)) *
      (∑ r ∈ Finset.range Q, (irwinHallCount 48 Q (mu * Q + r) : ℝ)) - muBSpline 48 0 mu| ≤
        CoA mu / (Q : ℝ))
    (hm1 : ∀ mu : ℕ, |(1 / ((Q : ℝ) ^ 49)) *
      (∑ r ∈ Finset.range Q, ((r : ℝ)) * (irwinHallCount 48 Q (mu * Q + r) : ℝ)) -
        muBSpline 48 1 mu| ≤ CoB mu / (Q : ℝ))
    (hm2 : ∀ mu : ℕ, |(1 / ((Q : ℝ) ^ 50)) *
      (∑ r ∈ Finset.range Q, ((r : ℝ)) ^ 2 * (irwinHallCount 48 Q (mu * Q + r) : ℝ)) -
        muBSpline 48 2 mu| ≤ CoC mu / (Q : ℝ)) :
    (∑ n ∈ Finset.range N_bin,
        (rowSaa n * W48ExactB0 n + rowSab n * W48ExactB1 n + rowSbb n * W48ExactB2 n)) -
      (∑ n ∈ Finset.range N_bin, ∑ mu ∈ Finset.range 48,
        (if mu ≤ n then (dConv 48 (n - mu) : ℝ) *
          ((rowSaa n + rowSab n + rowSbb n) *
            (4 * (CoA mu + CoB mu + CoC mu) + 12000)) else 0)) / (Q : ℝ) ≤
    (1 / ((Q : ℝ) ^ 50)) * (∑ n ∈ Finset.range N_bin, ∑ mu ∈ Finset.range 48,
      (if mu ≤ n then (dConv 48 (n - mu) : ℝ) *
        ∑ r0 ∈ Finset.range Q, blk4_woff Q n r0 * (irwinHallCount 48 Q (mu * Q + r0) : ℝ)
       else 0)) := by
  rw [Finset.mul_sum, Finset.sum_div, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun n hn => ?_
  rw [blk4_offTerm_eq n, Finset.mul_sum, Finset.sum_div, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun mu _ => ?_
  split_ifs with hmu
  · have hmom := blk4_woff_moment (n := n) hQ (hCoA mu) (hCoB mu) (hCoC mu)
      (hm0 mu) (hm1 mu) (hm2 mu)
    have hd := mul_le_mul_of_nonneg_left hmom (Nat.cast_nonneg (dConv 48 (n - mu)))
    have hre1 : (dConv 48 (n - mu) : ℝ) *
        ((rowSaa n * (muBSpline 48 0 mu - 2 * muBSpline 48 1 mu + muBSpline 48 2 mu) +
          rowSab n * (2 * muBSpline 48 1 mu - 2 * muBSpline 48 2 mu) +
          rowSbb n * muBSpline 48 2 mu) -
          (rowSaa n + rowSab n + rowSbb n) *
            (4 * (CoA mu + CoB mu + CoC mu) + 12000) / (Q : ℝ)) =
        (dConv 48 (n - mu) : ℝ) *
          (rowSaa n * (muBSpline 48 0 mu - 2 * muBSpline 48 1 mu + muBSpline 48 2 mu) +
            rowSab n * (2 * muBSpline 48 1 mu - 2 * muBSpline 48 2 mu) +
            rowSbb n * muBSpline 48 2 mu) -
          (dConv 48 (n - mu) : ℝ) * ((rowSaa n + rowSab n + rowSbb n) *
            (4 * (CoA mu + CoB mu + CoC mu) + 12000)) / (Q : ℝ) := by ring
    have hre2 : (dConv 48 (n - mu) : ℝ) * ((1 / ((Q : ℝ) ^ 50)) *
        ∑ r0 ∈ Finset.range Q, blk4_woff Q n r0 *
          (irwinHallCount 48 Q (mu * Q + r0) : ℝ)) =
        (1 / ((Q : ℝ) ^ 50)) * ((dConv 48 (n - mu) : ℝ) *
          ∑ r0 ∈ Finset.range Q, blk4_woff Q n r0 *
            (irwinHallCount 48 Q (mu * Q + r0) : ℝ)) := by ring
    linarith only [hd, hre1, hre2]
  · simp only [zero_div, sub_zero, mul_zero, le_refl]

/-- Symbolic Q-grid Option II lower bound on D_sqf(yWeight) in terms of DiagExact + OffExact. -/
theorem Dsqf_yWeight_lower_bound :
    ∃ (C_Q C_D : ℝ), 0 < C_Q ∧ 0 < C_D ∧
      ∀ (Q : ℕ), 100 ≤ Q →
        ∀ (η0 : ℝ), 0 < η0 → η0 ≤ 1 / 10 →
          ∀ (D : ℕ), 10 ≤ D →
            ∃ R0 : ℕ, 2 ≤ R0 ∧
              ∀ (R : ℕ), R0 ≤ R →
                (((1 - η0) ^ 50) * (DiagExact + OffExact) - C_Q / (Q : ℝ) - C_D / (D : ℝ)) *
                  ((((TZPS.primorial D).totient : ℝ) / (TZPS.primorial D : ℝ)) * Real.log (R : ℝ)) ^ 50 ≤
                TZPS.D_sqf 50 (Rplus R) (TZPS.primorial D) (yWeight R (TZPS.primorial D)) := by
  obtain ⟨M_F, hMF, hF_bd, hG_bd⟩ := FStep_nonneg_and_le
  have hexA : ∀ mu : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ Q : ℕ, 1 ≤ Q →
      |(1 / ((Q : ℝ) ^ 49)) * (∑ r ∈ Finset.range Q, (irwinHallCount 49 Q (mu * Q + r) : ℝ)) -
        muBSpline 49 0 mu| ≤ C / (Q : ℝ) := by
    intro mu
    obtain ⟨C, hC, hbd⟩ := irwinHall_moment_limit 49 0 mu (by omega)
    refine ⟨C, hC, fun Q hQ => ?_⟩
    simpa only [add_zero, pow_zero, one_mul] using hbd Q hQ
  choose CdA hCdA_pos hCdA using hexA
  have hexB : ∀ mu : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ Q : ℕ, 1 ≤ Q →
      |(1 / ((Q : ℝ) ^ 50)) *
        (∑ r ∈ Finset.range Q, ((r : ℝ)) * (irwinHallCount 49 Q (mu * Q + r) : ℝ)) -
          muBSpline 49 1 mu| ≤ C / (Q : ℝ) := by
    intro mu
    obtain ⟨C, hC, hbd⟩ := irwinHall_moment_limit 49 1 mu (by omega)
    refine ⟨C, hC, fun Q hQ => ?_⟩
    have h := hbd Q hQ
    simp only [pow_one] at h
    exact h
  choose CdB hCdB_pos hCdB using hexB
  have hex0 : ∀ mu : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ Q : ℕ, 1 ≤ Q →
      |(1 / ((Q : ℝ) ^ 48)) * (∑ r ∈ Finset.range Q, (irwinHallCount 48 Q (mu * Q + r) : ℝ)) -
        muBSpline 48 0 mu| ≤ C / (Q : ℝ) := by
    intro mu
    obtain ⟨C, hC, hbd⟩ := irwinHall_moment_limit 48 0 mu (by omega)
    refine ⟨C, hC, fun Q hQ => ?_⟩
    simpa only [add_zero, pow_zero, one_mul] using hbd Q hQ
  choose CoA hCoA_pos hCoA using hex0
  have hex1 : ∀ mu : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ Q : ℕ, 1 ≤ Q →
      |(1 / ((Q : ℝ) ^ 49)) *
        (∑ r ∈ Finset.range Q, ((r : ℝ)) * (irwinHallCount 48 Q (mu * Q + r) : ℝ)) -
          muBSpline 48 1 mu| ≤ C / (Q : ℝ) := by
    intro mu
    obtain ⟨C, hC, hbd⟩ := irwinHall_moment_limit 48 1 mu (by omega)
    refine ⟨C, hC, fun Q hQ => ?_⟩
    have h := hbd Q hQ
    simp only [pow_one] at h
    exact h
  choose CoB hCoB_pos hCoB using hex1
  have hex2 : ∀ mu : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ Q : ℕ, 1 ≤ Q →
      |(1 / ((Q : ℝ) ^ 50)) *
        (∑ r ∈ Finset.range Q, ((r : ℝ)) ^ 2 * (irwinHallCount 48 Q (mu * Q + r) : ℝ)) -
          muBSpline 48 2 mu| ≤ C / (Q : ℝ) := by
    intro mu
    obtain ⟨C, hC, hbd⟩ := irwinHall_moment_limit 48 2 mu (by omega)
    exact ⟨C, hC, fun Q hQ => hbd Q hQ⟩
  choose CoC hCoC_pos hCoC using hex2
  set ErrD : ℝ := freezeReal (∑ n ∈ Finset.range N_bin, ∑ mu ∈ Finset.range 49,
    (if mu ≤ n then (dConv 49 (n - mu) : ℝ) *
      (((hPolyNat n : ℝ)) ^ 2 * (1300 * (CdA mu + CdB mu) + 70000)) else 0)) with hErrDdef
  set ErrO : ℝ := freezeReal (∑ n ∈ Finset.range N_bin, ∑ mu ∈ Finset.range 48,
    (if mu ≤ n then (dConv 48 (n - mu) : ℝ) *
      ((rowSaa n + rowSab n + rowSbb n) *
        (4 * (CoA mu + CoB mu + CoC mu) + 12000)) else 0)) with hErrOdef
  have hErrD_eq : ErrD = ∑ n ∈ Finset.range N_bin, ∑ mu ∈ Finset.range 49,
      (if mu ≤ n then (dConv 49 (n - mu) : ℝ) *
        (((hPolyNat n : ℝ)) ^ 2 * (1300 * (CdA mu + CdB mu) + 70000)) else 0) := freezeReal_eq _
  have hErrO_eq : ErrO = ∑ n ∈ Finset.range N_bin, ∑ mu ∈ Finset.range 48,
      (if mu ≤ n then (dConv 48 (n - mu) : ℝ) *
        ((rowSaa n + rowSab n + rowSbb n) *
          (4 * (CoA mu + CoB mu + CoC mu) + 12000)) else 0) := freezeReal_eq _
  have hErrD_nn : 0 ≤ ErrD := by
    rw [hErrD_eq]
    refine Finset.sum_nonneg fun n _ => Finset.sum_nonneg fun mu _ => ?_
    split_ifs
    · refine mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (sq_nonneg _) ?_)
      have := (hCdA_pos mu).le
      have := (hCdB_pos mu).le
      linarith
    · exact le_rfl
  have hErrO_nn : 0 ≤ ErrO := by
    rw [hErrO_eq]
    refine Finset.sum_nonneg fun n _ => Finset.sum_nonneg fun mu _ => ?_
    split_ifs
    · refine mul_nonneg (Nat.cast_nonneg _) (mul_nonneg ?_ ?_)
      · have h1 := blk4_rowSaa_nonneg n
        have h2 := blk4_rowSab_nonneg n
        have h3 := blk4_rowSbb_nonneg n
        linarith
      · have := (hCoA_pos mu).le
        have := (hCoB_pos mu).le
        have := (hCoC_pos mu).le
        linarith
    · exact le_rfl
  set C_Q : ℝ := freezeReal ((delta_bin ^ 50) * (50 * ErrD + 2450 * ErrO) + 1) with hCQdef
  set C_D : ℝ := freezeReal (M_F ^ 2 * 5000 * 2 ^ 50 + 1) with hCDdef
  have hCQ_eq : C_Q = (delta_bin ^ 50) * (50 * ErrD + 2450 * ErrO) + 1 := freezeReal_eq _
  have hCD_eq : C_D = M_F ^ 2 * 5000 * 2 ^ 50 + 1 := freezeReal_eq _
  have hdb_pos : (0 : ℝ) < delta_bin := blk4_delta_bin_pos
  have hCQ_ge1 : 1 ≤ C_Q := by
    rw [hCQ_eq]
    have h1 : 0 ≤ (delta_bin ^ 50) * (50 * ErrD + 2450 * ErrO) := by
      refine mul_nonneg (pow_nonneg hdb_pos.le 50) ?_
      linarith only [hErrD_nn, hErrO_nn]
    linarith only [h1]
  have hCD_ge1 : 1 ≤ C_D := by
    rw [hCD_eq]
    have h1 : 0 ≤ M_F ^ 2 * 5000 * 2 ^ 50 := by positivity
    linarith only [h1]
  refine ⟨C_Q, C_D, by linarith only [hCQ_ge1], by linarith only [hCD_ge1],
    fun Q hQ η0 hη0_pos hη0_le D hD => ?_⟩
  have hQ1 : 1 ≤ Q := by omega
  have hQR : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast (show 0 < Q by omega)
  have hDR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (show 0 < D by omega)
  have hW1 : 1 ≤ TZPS.primorial D := TZPS.primorial_pos D
  obtain ⟨R0, hR0_2, hR0⟩ := blk4_exists_R0_binWeight hW1 hQ hη0_pos
  refine ⟨R0, hR0_2, fun R hR => ?_⟩
  have hR2 : 2 ≤ R := hR0_2.trans hR
  have hlogR_pos : 0 < Real.log (R : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < R by omega))
  have hcW_pos : (0 : ℝ) < ((TZPS.primorial D).totient : ℝ) / (TZPS.primorial D : ℝ) :=
    div_pos (by exact_mod_cast Nat.totient_pos.mpr hW1) (by exact_mod_cast hW1)
  obtain ⟨L, hLdef⟩ : ∃ L : ℝ, L = (((TZPS.primorial D).totient : ℝ) /
      (TZPS.primorial D : ℝ)) * Real.log (R : ℝ) := ⟨_, rfl⟩
  rw [← hLdef]
  have hL_pos : 0 < L := by rw [hLdef]; exact mul_pos hcW_pos hlogR_pos
  have hL50_nn : (0 : ℝ) ≤ L ^ 50 := pow_nonneg hL_pos.le 50
  obtain ⟨wlo, hwlodef⟩ : ∃ w : ℝ, w = (1 - η0) * (delta_bin / (Q : ℝ)) * L := ⟨_, rfl⟩
  have heta_lt : η0 < 1 := by linarith only [hη0_le]
  have hwlo_nn : 0 ≤ wlo := by
    rw [hwlodef]
    have h1 : (0 : ℝ) < 1 - η0 := by linarith only [heta_lt]
    positivity
  have hwlo_bd : ∀ qv : ℕ, qv < (N_bin + m0_bin) * Q →
      wlo ≤ blk4_binWeight Q R (Rplus R) (TZPS.primorial D) qv := by
    intro qv hqv
    have h := (hR0 R hR).2.1 qv hqv
    have hre : (1 - η0) * ((((TZPS.primorial D).totient : ℝ) / (TZPS.primorial D : ℝ)) *
        (delta_bin / (Q : ℝ)) * Real.log (R : ℝ)) = wlo := by rw [hwlodef, hLdef]; ring
    linarith only [h, hre]
  have hwlo50 : wlo ^ 50 = ((1 - η0) ^ 50 * delta_bin ^ 50 * L ^ 50) * (1 / ((Q : ℝ) ^ 50)) := by
    rw [hwlodef, mul_pow, mul_pow, div_pow]
    ring
  have hDE : DiagExact = 50 * delta_bin ^ 50 *
      (∑ n ∈ Finset.range N_bin, ((hPolyNat n : ℝ)) ^ 2 *
        (((N_bin + m0_bin - n - 1 : ℕ) : ℝ) * W49Exact0 n + W49Exact1mw n)) := by
    rw [DiagExact, freezeReal_eq]
  have hOE : OffExact = 50 * 49 * delta_bin ^ 50 *
      (∑ n ∈ Finset.range N_bin,
        (rowSaa n * W48ExactB0 n + rowSab n * W48ExactB1 n + rowSbb n * W48ExactB2 n)) := by
    rw [OffExact, freezeReal_eq]
  have hDdisc_lo : (∑ n ∈ Finset.range N_bin, ((hPolyNat n : ℝ)) ^ 2 *
        (((N_bin + m0_bin - n - 1 : ℕ) : ℝ) * W49Exact0 n + W49Exact1mw n)) -
      ErrD / (Q : ℝ) ≤
      (1 / ((Q : ℝ) ^ 50)) * (∑ n ∈ Finset.range N_bin, ∑ mu ∈ Finset.range 49,
        (if mu ≤ n then (dConv 49 (n - mu) : ℝ) *
          ∑ r0 ∈ Finset.range Q, blk4_wdiag Q n r0 *
            (irwinHallCount 49 Q (mu * Q + r0) : ℝ) else 0)) := by
    rw [hErrD_eq]
    exact blk4_diag_disc_lower hQ CdA CdB (fun mu => (hCdA_pos mu).le) (fun mu => (hCdB_pos mu).le)
      (fun mu => hCdA mu Q hQ1) (fun mu => hCdB mu Q hQ1)
  have hOdisc_lo : (∑ n ∈ Finset.range N_bin,
        (rowSaa n * W48ExactB0 n + rowSab n * W48ExactB1 n + rowSbb n * W48ExactB2 n)) -
      ErrO / (Q : ℝ) ≤
      (1 / ((Q : ℝ) ^ 50)) * (∑ n ∈ Finset.range N_bin, ∑ mu ∈ Finset.range 48,
        (if mu ≤ n then (dConv 48 (n - mu) : ℝ) *
          ∑ r0 ∈ Finset.range Q, blk4_woff Q n r0 *
            (irwinHallCount 48 Q (mu * Q + r0) : ℝ) else 0)) := by
    rw [hErrO_eq]
    exact blk4_off_disc_lower hQ CoA CoB CoC (fun mu => (hCoA_pos mu).le)
      (fun mu => (hCoB_pos mu).le) (fun mu => (hCoC_pos mu).le)
      (fun mu => hCoA mu Q hQ1) (fun mu => hCoB mu Q hQ1) (fun mu => hCoC mu Q hQ1)
  have hsumle := Finset.sum_le_sum (fun u (hu : u ∈ TZPS.SqfTupleBox 50 (Rplus R)
    (TZPS.primorial D)) => blk4_pointwise_lower (Q := Q) hQ hR2 hF_bd u hu)
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← blk4_Dsqf_eq_full] at hsumle
  have hswapD : (∑ u ∈ TZPS.SqfTupleBox 50 (Rplus R) (TZPS.primorial D),
      ∑ m : Fin 50, blk4_Fdiag Q R m u) =
      ∑ m : Fin 50, ∑ u ∈ TZPS.SqfTupleBox 50 (Rplus R) (TZPS.primorial D),
        blk4_Fdiag Q R m u := Finset.sum_comm
  have hswapO : (∑ u ∈ TZPS.SqfTupleBox 50 (Rplus R) (TZPS.primorial D),
      ∑ m1 : Fin 50, ∑ z : Fin 49, blk4_Foff Q R m1 z u) =
      ∑ m1 : Fin 50, ∑ z : Fin 49,
        ∑ u ∈ TZPS.SqfTupleBox 50 (Rplus R) (TZPS.primorial D),
          blk4_Foff Q R m1 z u := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun m1 _ => Finset.sum_comm
  rw [hswapD, hswapO] at hsumle
  have hdiagm : ∀ m : Fin 50,
      (∑ n ∈ Finset.range N_bin, ∑ mu ∈ Finset.range 49,
        (if mu ≤ n then (dConv 49 (n - mu) : ℝ) *
          ∑ r0 ∈ Finset.range Q, blk4_wdiag Q n r0 *
            (irwinHallCount 49 Q (mu * Q + r0) : ℝ) else 0)) * wlo ^ 50 ≤
      ∑ u ∈ TZPS.SqfTupleBox 50 (Rplus R) (TZPS.primorial D), blk4_Fdiag Q R m u := by
    intro m
    have h := blk4_Fdiag_lower (M := Rplus R) (W := TZPS.primorial D) hQ hR2 m wlo hwlo_nn hwlo_bd
    rwa [blk4_sum_Vdiag_eq hQ m] at h
  have hoffmz : ∀ (m1 : Fin 50) (z : Fin 49),
      (∑ n ∈ Finset.range N_bin, ∑ mu ∈ Finset.range 48,
        (if mu ≤ n then (dConv 48 (n - mu) : ℝ) *
          ∑ r0 ∈ Finset.range Q, blk4_woff Q n r0 *
            (irwinHallCount 48 Q (mu * Q + r0) : ℝ) else 0)) * wlo ^ 50 ≤
      ∑ u ∈ TZPS.SqfTupleBox 50 (Rplus R) (TZPS.primorial D), blk4_Foff Q R m1 z u := by
    intro m1 z
    have h := blk4_Foff_lower (M := Rplus R) (W := TZPS.primorial D) hQ hR2 m1 z wlo hwlo_nn hwlo_bd
    rwa [blk4_sum_Voff_eq hQ m1 z] at h
  have hDiagTot := Finset.sum_le_sum
    (fun m (_ : m ∈ (Finset.univ : Finset (Fin 50))) => hdiagm m)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat] at hDiagTot
  have hOffInner : ∀ m1 : Fin 50,
      (49 : ℝ) * ((∑ n ∈ Finset.range N_bin, ∑ mu ∈ Finset.range 48,
        (if mu ≤ n then (dConv 48 (n - mu) : ℝ) *
          ∑ r0 ∈ Finset.range Q, blk4_woff Q n r0 *
            (irwinHallCount 48 Q (mu * Q + r0) : ℝ) else 0)) * wlo ^ 50) ≤
      ∑ z : Fin 49, ∑ u ∈ TZPS.SqfTupleBox 50 (Rplus R) (TZPS.primorial D),
        blk4_Foff Q R m1 z u := by
    intro m1
    have h := Finset.sum_le_sum (fun z (_ : z ∈ (Finset.univ : Finset (Fin 49))) => hoffmz m1 z)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat] at h
    exact h
  have hOffTot := Finset.sum_le_sum
    (fun m1 (_ : m1 ∈ (Finset.univ : Finset (Fin 50))) => hOffInner m1)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat] at hOffTot
  have hBad : (∑ u ∈ TZPS.SqfTupleBox 50 (Rplus R) (TZPS.primorial D),
      (if Squarefree (∏ l : Fin 50, u l) then 0
       else M_F ^ 2 / (∏ l : Fin 50, ((u l).totient : ℝ)))) ≤ (C_D / (D : ℝ)) * L ^ 50 := by
    have h1 := blk4_bad_sum_le (M := Rplus R) hD (M_F ^ 2) (sq_nonneg _)
    have h2 : TZPS.sqfHarmonic (TZPS.primorial D) (Rplus R) ≤ 2 * L := by
      have h := (hR0 R hR).2.2
      rw [hLdef]
      exact h
    have h3 : (TZPS.sqfHarmonic (TZPS.primorial D) (Rplus R)) ^ 50 ≤ (2 * L) ^ 50 :=
      pow_le_pow_left₀ blk4_sqfHarmonic_nonneg h2 50
    have h4 : M_F ^ 2 * 2500 * (2 / (D : ℝ)) *
        (TZPS.sqfHarmonic (TZPS.primorial D) (Rplus R)) ^ 50 ≤
        M_F ^ 2 * 2500 * (2 / (D : ℝ)) * (2 * L) ^ 50 := by
      refine mul_le_mul_of_nonneg_left h3 ?_
      have : (0 : ℝ) ≤ 2 / (D : ℝ) := by positivity
      have h5 : (0 : ℝ) ≤ M_F ^ 2 * 2500 := by positivity
      exact mul_nonneg h5 this
    have h5 : M_F ^ 2 * 2500 * (2 / (D : ℝ)) * (2 * L) ^ 50 ≤ (C_D / (D : ℝ)) * L ^ 50 := by
      rw [mul_pow, hCD_eq]
      have hre1 : M_F ^ 2 * 2500 * (2 / (D : ℝ)) * ((2 : ℝ) ^ 50 * L ^ 50) =
          (M_F ^ 2 * 5000 * 2 ^ 50) * (1 / (D : ℝ)) * L ^ 50 := by ring
      have hre2 : ((M_F ^ 2 * 5000 * 2 ^ 50 + 1) / (D : ℝ)) * L ^ 50 =
          (M_F ^ 2 * 5000 * 2 ^ 50) * (1 / (D : ℝ)) * L ^ 50 + (1 / (D : ℝ)) * L ^ 50 := by ring
      have hpos : (0 : ℝ) ≤ (1 / (D : ℝ)) * L ^ 50 := by positivity
      linarith only [hre1, hre2, hpos]
    linarith only [h1, h4, h5]
  obtain ⟨G, hGdef⟩ : ∃ G : ℝ, G = (1 - η0) ^ 50 * L ^ 50 := ⟨_, rfl⟩
  obtain ⟨P, hPdef⟩ : ∃ P : ℝ, P = G * delta_bin ^ 50 := ⟨_, rfl⟩
  have hPnn : 0 ≤ P := by
    rw [hPdef, hGdef]
    exact mul_nonneg (mul_nonneg (pow_nonneg (by linarith only [heta_lt]) 50) hL50_nn)
      (pow_nonneg hdb_pos.le 50)
  have hG_le : G ≤ L ^ 50 := by
    rw [hGdef]
    have h1 : (1 - η0) ^ 50 ≤ 1 :=
      pow_le_one₀ (by linarith only [heta_lt]) (by linarith only [hη0_pos])
    nlinarith only [h1, hL50_nn]
  have hconv : ∀ Z : ℝ, Z * wlo ^ 50 = P * ((1 / ((Q : ℝ) ^ 50)) * Z) := by
    intro Z
    rw [hwlo50, hPdef, hGdef]
    ring
  have hA3 := mul_le_mul_of_nonneg_left hDdisc_lo hPnn
  have hA4 := mul_le_mul_of_nonneg_left hOdisc_lo hPnn
  have hc3 := hconv (∑ n ∈ Finset.range N_bin, ∑ mu ∈ Finset.range 49,
    (if mu ≤ n then (dConv 49 (n - mu) : ℝ) *
      ∑ r0 ∈ Finset.range Q, blk4_wdiag Q n r0 *
        (irwinHallCount 49 Q (mu * Q + r0) : ℝ) else 0))
  have hc4 := hconv (∑ n ∈ Finset.range N_bin, ∑ mu ∈ Finset.range 48,
    (if mu ≤ n then (dConv 48 (n - mu) : ℝ) *
      ∑ r0 ∈ Finset.range Q, blk4_woff Q n r0 *
        (irwinHallCount 48 Q (mu * Q + r0) : ℝ) else 0))
  have hA5 : 50 * (P * (∑ n ∈ Finset.range N_bin, ((hPolyNat n : ℝ)) ^ 2 *
        (((N_bin + m0_bin - n - 1 : ℕ) : ℝ) * W49Exact0 n + W49Exact1mw n))) +
      2450 * (P * (∑ n ∈ Finset.range N_bin,
        (rowSaa n * W48ExactB0 n + rowSab n * W48ExactB1 n + rowSbb n * W48ExactB2 n))) =
      G * (DiagExact + OffExact) := by
    rw [hDE, hOE, hPdef]
    ring
  have hA6 : 50 * (P * (ErrD / (Q : ℝ))) + 2450 * (P * (ErrO / (Q : ℝ))) =
      G * ((C_Q - 1) / (Q : ℝ)) := by
    rw [hPdef, hCQ_eq]
    ring
  have hA7 : G * ((C_Q - 1) / (Q : ℝ)) ≤ (C_Q / (Q : ℝ)) * L ^ 50 := by
    have hq1 : (0 : ℝ) ≤ (C_Q - 1) / (Q : ℝ) :=
      div_nonneg (by linarith only [hCQ_ge1]) hQR.le
    have h1 : G * ((C_Q - 1) / (Q : ℝ)) ≤ L ^ 50 * ((C_Q - 1) / (Q : ℝ)) :=
      mul_le_mul_of_nonneg_right hG_le hq1
    have h2 : (C_Q - 1) / (Q : ℝ) ≤ C_Q / (Q : ℝ) :=
      div_le_div_of_nonneg_right (by linarith only [hCQ_ge1]) hQR.le
    have h3 : L ^ 50 * ((C_Q - 1) / (Q : ℝ)) ≤ L ^ 50 * (C_Q / (Q : ℝ)) :=
      mul_le_mul_of_nonneg_left h2 hL50_nn
    have h4 : L ^ 50 * (C_Q / (Q : ℝ)) = (C_Q / (Q : ℝ)) * L ^ 50 := by ring
    linarith only [h1, h3, h4]
  have hgoal_re : (((1 - η0) ^ 50) * (DiagExact + OffExact) - C_Q / (Q : ℝ) - C_D / (D : ℝ)) *
      L ^ 50 = G * (DiagExact + OffExact) - (C_Q / (Q : ℝ)) * L ^ 50 -
        (C_D / (D : ℝ)) * L ^ 50 := by
    rw [hGdef]
    ring
  rw [hgoal_re]
  linarith only [hsumle, hDiagTot, hOffTot, hBad, hA3, hA4, hc3, hc4, hA5, hA6, hA7]

end
end Polymath246
