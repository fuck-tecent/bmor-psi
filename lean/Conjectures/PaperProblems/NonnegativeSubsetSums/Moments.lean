import Conjectures.PaperProblems.NonnegativeSubsetSums.Foundations

namespace MMSProof

open Finset BigOperators

/- ### Section 2: Normalization of weights and basic moment identities -/

/-- The parameter `λ(N, k) = k(N - k) / (N(N - 1))`. -/
noncomputable def lam (N k : ℕ) : ℝ :=
  ((k : ℝ) * ((N : ℝ) - (k : ℝ))) / ((N : ℝ) * ((N : ℝ) - 1))

/-- Average of a real-valued function over `kSets N k`. -/
noncomputable def avgK (N k : ℕ) (f : Finset (Fin N) → ℝ) : ℝ :=
  (∑ S ∈ kSets N k, f S) / (N.choose k : ℝ)

/-- Normalized weight vector of length `N` for `k`-subset sums (Section 3 of Fan-Chen). -/
structure NormWeights (N k : ℕ) where
  x : Fin N → ℝ
  hk : 1 ≤ k
  hkN : k < N
  hsum : ∑ i, x i = 0
  hmax : ∀ i, x i ≤ x ⟨0, by omega⟩
  hnonzero : ∀ S ∈ kSets N k, ssum x S ≠ 0
  hnorm : avgK N k (fun S => max (ssum x S) 0) = lam N k

lemma lam_pos {N k : ℕ} (hk : 1 ≤ k) (hkN : k < N) : 0 < lam N k := by
  unfold lam
  have h1 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have h2 : (0 : ℝ) < (N : ℝ) - (k : ℝ) := by
    have : (k : ℝ) < (N : ℝ) := by exact_mod_cast hkN
    linarith
  have h3 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have h4 : (0 : ℝ) < (N : ℝ) - 1 := by
    have : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 1 < N)
    linarith
  positivity

/-- Number of `k`-sets containing a fixed element `j`. -/
lemma card_kSets_mem {N k : ℕ} (hk : 1 ≤ k) (_hkN : k ≤ N) (j : Fin N) :
    ((kSets N k).filter (fun S => j ∈ S)).card = (N - 1).choose (k - 1) := by
  have hbij : ((kSets N k).filter (fun S => j ∈ S)).card =
      (((univ : Finset (Fin N)).erase j).powersetCard (k - 1)).card := by
    refine Finset.card_bij (fun S _ => S.erase j) ?_ ?_ ?_
    · intro S hS
      simp only [kSets, Finset.mem_filter, Finset.mem_powersetCard] at hS ⊢
      refine ⟨fun a ha => Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp ha).1, Finset.mem_univ a⟩, ?_⟩
      rw [Finset.card_erase_of_mem hS.2, hS.1.2]
    · intro S₁ hS₁ S₂ hS₂ h
      have h1 := (Finset.mem_filter.mp hS₁).2
      have h2 := (Finset.mem_filter.mp hS₂).2
      rw [← Finset.insert_erase h1, ← Finset.insert_erase h2, h]
    · intro R hR
      simp only [Finset.mem_powersetCard] at hR
      have hjR : j ∉ R := fun h => (Finset.mem_erase.mp (hR.1 h)).1 rfl
      refine ⟨insert j R, ?_, Finset.erase_insert hjR⟩
      simp only [kSets, Finset.mem_filter, Finset.mem_powersetCard]
      refine ⟨⟨Finset.subset_univ _, ?_⟩, Finset.mem_insert_self j R⟩
      rw [Finset.card_insert_of_notMem hjR, hR.2]
      omega
  rw [hbij, Finset.card_powersetCard, Finset.card_erase_of_mem (Finset.mem_univ j),
    Finset.card_univ, Fintype.card_fin]

/-- Number of `k`-sets containing two distinct fixed elements `i ≠ j`. -/
lemma card_kSets_mem_pair {N k : ℕ} (hk : 2 ≤ k) (_hkN : k ≤ N) {i j : Fin N} (hne : i ≠ j) :
    ((kSets N k).filter (fun S => i ∈ S ∧ j ∈ S)).card = (N - 2).choose (k - 2) := by
  have hbij : ((kSets N k).filter (fun S => i ∈ S ∧ j ∈ S)).card =
      ((((univ : Finset (Fin N)).erase i).erase j).powersetCard (k - 2)).card := by
    refine Finset.card_bij (fun S _ => (S.erase i).erase j) ?_ ?_ ?_
    · intro S hS
      simp only [kSets, Finset.mem_filter, Finset.mem_powersetCard] at hS ⊢
      refine ⟨?_, ?_⟩
      · intro a ha
        simp only [Finset.mem_erase, Finset.mem_univ, and_true] at ha ⊢
        exact ⟨ha.1, ha.2.1⟩
      · have hj' : j ∈ S.erase i := Finset.mem_erase.mpr ⟨hne.symm, hS.2.2⟩
        rw [Finset.card_erase_of_mem hj', Finset.card_erase_of_mem hS.2.1, hS.1.2]
        omega
    · intro S₁ hS₁ S₂ hS₂ h
      have h1 := (Finset.mem_filter.mp hS₁).2
      have h2 := (Finset.mem_filter.mp hS₂).2
      have hj1 : j ∈ S₁.erase i := Finset.mem_erase.mpr ⟨hne.symm, h1.2⟩
      have hj2 : j ∈ S₂.erase i := Finset.mem_erase.mpr ⟨hne.symm, h2.2⟩
      have heq1 : S₁.erase i = S₂.erase i := by
        rw [← Finset.insert_erase hj1, ← Finset.insert_erase hj2, h]
      rw [← Finset.insert_erase h1.1, ← Finset.insert_erase h2.1, heq1]
    · intro R hR
      simp only [Finset.mem_powersetCard] at hR
      have hjR : j ∉ R := fun h => (Finset.mem_erase.mp (hR.1 h)).1 rfl
      have hiR : i ∉ R := fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp (hR.1 h)).2).1 rfl
      refine ⟨insert i (insert j R), ?_, ?_⟩
      · simp only [kSets, Finset.mem_filter, Finset.mem_powersetCard]
        have hi_ins : i ∉ insert j R := by simp [hne, hiR]
        refine ⟨⟨Finset.subset_univ _, ?_⟩, Finset.mem_insert_self _ _,
          Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)⟩
        rw [Finset.card_insert_of_notMem hi_ins, Finset.card_insert_of_notMem hjR, hR.2]
        omega
      · have hi_ins : i ∉ insert j R := by simp [hne, hiR]
        rw [Finset.erase_insert hi_ins, Finset.erase_insert hjR]
  rw [hbij, Finset.card_powersetCard]
  have hj_in : j ∈ (univ : Finset (Fin N)).erase i := Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ j⟩
  rw [Finset.card_erase_of_mem hj_in, Finset.card_erase_of_mem (Finset.mem_univ i),
    Finset.card_univ, Fintype.card_fin]
  rfl

/-- Expectation of `F = ssum x S` is `(k / N) * ∑ i, x i`. -/
lemma avgK_ssum {N k : ℕ} (hk : 1 ≤ k) (hkN : k ≤ N) (x : Fin N → ℝ) :
    avgK N k (ssum x) = ((k : ℝ) / (N : ℝ)) * ∑ i, x i := by
  have hsum : ∑ S ∈ kSets N k, ssum x S = ((N - 1).choose (k - 1) : ℝ) * ∑ i, x i := by
    simp only [ssum]
    calc ∑ S ∈ kSets N k, ∑ i ∈ S, x i
        = ∑ S ∈ kSets N k, ∑ i : Fin N, if i ∈ S then x i else 0 := by
            refine Finset.sum_congr rfl (fun S _ => ?_)
            rw [Finset.sum_ite_mem, Finset.univ_inter]
      _ = ∑ i : Fin N, ∑ S ∈ kSets N k, if i ∈ S then x i else 0 := Finset.sum_comm
      _ = ∑ i : Fin N, (((kSets N k).filter (fun S => i ∈ S)).card : ℝ) * x i := by
            refine Finset.sum_congr rfl (fun i _ => ?_)
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      _ = ∑ i : Fin N, ((N - 1).choose (k - 1) : ℝ) * x i := by
            refine Finset.sum_congr rfl (fun i _ => by rw [card_kSets_mem hk hkN i])
      _ = ((N - 1).choose (k - 1) : ℝ) * ∑ i, x i := by rw [← Finset.mul_sum]
  unfold avgK
  rw [hsum]
  have hN_ne : (N : ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  have hC_ne : (N.choose k : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hkN).ne'
  have hid : (N : ℝ) * ((N - 1).choose (k - 1) : ℝ) = (k : ℝ) * (N.choose k : ℝ) := by
    have hnat : N * (N - 1).choose (k - 1) = k * N.choose k := by
      have := Nat.add_one_mul_choose_eq (N - 1) (k - 1)
      have h1 : N - 1 + 1 = N := by omega
      have h2 : k - 1 + 1 = k := by omega
      rw [h1, h2] at this; linarith
    exact_mod_cast hnat
  field_simp [hN_ne, hC_ne]
  linear_combination (∑ i, x i) * hid

/-- For centered weights (`∑ x = 0`), `E[F * 1_{j ∈ S}] = lam N k * x j`. -/
lemma avgK_ssum_indicator {N k : ℕ} (hk : 1 ≤ k) (hkN : k < N)
    {x : Fin N → ℝ} (hx : ∑ i, x i = 0) (j : Fin N) :
    avgK N k (fun S => if j ∈ S then ssum x S else 0) = lam N k * x j := by
  have hC_ne : (N.choose k : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos (by omega : k ≤ N)).ne'
  have hN_ne : (N : ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  have hNm1_ne : ((N : ℝ) - 1) ≠ 0 := by
    have : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 1 < N)
    linarith
  by_cases hk1 : k = 1
  · subst hk1
    have h1 : ∑ S ∈ kSets N 1, (if j ∈ S then ssum x S else 0) = x j := by
      rw [Finset.sum_eq_single ({j} : Finset (Fin N))]
      · simp [ssum]
      · intro S hS hne
        simp only [kSets, Finset.mem_powersetCard] at hS
        have hjS : j ∉ S := by
          intro hj
          obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hS.2
          have : j = a := Finset.mem_singleton.mp hj
          exact hne (by subst this; rfl)
        simp [hjS]
      · intro habs
        exact absurd (by simp [kSets, Finset.mem_powersetCard]) habs
    unfold avgK lam
    rw [h1, Nat.choose_one_right]
    field_simp [hN_ne, hNm1_ne]
    simp
  · have hk2 : 2 ≤ k := by omega
    have hsum_j : ∑ i ∈ (univ : Finset (Fin N)).erase j, x i = -x j := by
      have := Finset.add_sum_erase (univ : Finset (Fin N)) x (Finset.mem_univ j)
      linarith
    have hsum : ∑ S ∈ kSets N k, (if j ∈ S then ssum x S else 0) =
        (((N - 1).choose (k - 1) : ℝ) - ((N - 2).choose (k - 2) : ℝ)) * x j := by
      calc ∑ S ∈ kSets N k, (if j ∈ S then ssum x S else 0)
          = ∑ S ∈ (kSets N k).filter (fun S => j ∈ S), ∑ i ∈ S, x i := by
              rw [← Finset.sum_filter]; rfl
        _ = ∑ S ∈ (kSets N k).filter (fun S => j ∈ S),
              (x j + ∑ i ∈ (univ : Finset (Fin N)).erase j, if i ∈ S then x i else 0) := by
              refine Finset.sum_congr rfl (fun S hS => ?_)
              have hjS : j ∈ S := (Finset.mem_filter.mp hS).2
              rw [← Finset.add_sum_erase S x hjS]
              congr 1
              rw [Finset.sum_ite_mem]
              congr 1
              ext a
              simp only [Finset.mem_inter, Finset.mem_erase, Finset.mem_univ, and_true]
        _ = (((kSets N k).filter (fun S => j ∈ S)).card : ℝ) * x j +
            ∑ i ∈ (univ : Finset (Fin N)).erase j,
              ∑ S ∈ (kSets N k).filter (fun S => j ∈ S), if i ∈ S then x i else 0 := by
              rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.sum_comm]
        _ = ((N - 1).choose (k - 1) : ℝ) * x j +
            ∑ i ∈ (univ : Finset (Fin N)).erase j, ((N - 2).choose (k - 2) : ℝ) * x i := by
              rw [card_kSets_mem hk (by omega) j]
              congr 1
              refine Finset.sum_congr rfl (fun i hi => ?_)
              have hne : i ≠ j := (Finset.mem_erase.mp hi).1
              rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
              congr 1
              have hfilt : ((kSets N k).filter (fun S => j ∈ S)).filter (fun S => i ∈ S) =
                  (kSets N k).filter (fun S => i ∈ S ∧ j ∈ S) := by
                ext S; simp only [Finset.mem_filter]; tauto
              rw [hfilt, card_kSets_mem_pair hk2 (by omega) hne]
        _ = ((N - 1).choose (k - 1) : ℝ) * x j + ((N - 2).choose (k - 2) : ℝ) * (-x j) := by
              rw [← Finset.mul_sum, hsum_j]
        _ = (((N - 1).choose (k - 1) : ℝ) - ((N - 2).choose (k - 2) : ℝ)) * x j := by ring
    unfold avgK lam
    rw [hsum]
    have hid1 : (N : ℝ) * ((N - 1).choose (k - 1) : ℝ) = (k : ℝ) * (N.choose k : ℝ) := by
      have hnat : N * (N - 1).choose (k - 1) = k * N.choose k := by
        have := Nat.add_one_mul_choose_eq (N - 1) (k - 1)
        have h1 : N - 1 + 1 = N := by omega
        have h2 : k - 1 + 1 = k := by omega
        rw [h1, h2] at this; linarith
      exact_mod_cast hnat
    have hid2 : ((N : ℝ) - 1) * ((N - 2).choose (k - 2) : ℝ) =
        ((k : ℝ) - 1) * ((N - 1).choose (k - 1) : ℝ) := by
      have hnat : (N - 1) * (N - 2).choose (k - 2) = (k - 1) * (N - 1).choose (k - 1) := by
        have := Nat.add_one_mul_choose_eq (N - 2) (k - 2)
        have h1 : N - 2 + 1 = N - 1 := by omega
        have h2 : k - 2 + 1 = k - 1 := by omega
        rw [h1, h2] at this; linarith
      have hcast : ((N - 1 : ℕ) : ℝ) * ((N - 2).choose (k - 2) : ℝ) =
          ((k - 1 : ℕ) : ℝ) * ((N - 1).choose (k - 1) : ℝ) := by exact_mod_cast hnat
      rw [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_sub (by omega : 1 ≤ k)] at hcast
      simpa using hcast
    field_simp [hC_ne, hN_ne, hNm1_ne]
    linear_combination x j * ((N : ℝ) - (k : ℝ)) * hid1 - x j * (N : ℝ) * hid2

/-- Second moment identity (3.1): `E[F^2] = lam N k * ∑ i, x_i^2` when `∑ x = 0`. -/
lemma avgK_ssum_sq {N k : ℕ} (hk : 1 ≤ k) (hkN : k < N)
    {x : Fin N → ℝ} (hx : ∑ i, x i = 0) :
    avgK N k (fun S => (ssum x S) ^ 2) = lam N k * ∑ i, (x i) ^ 2 := by
  have h1 : avgK N k (fun S => (ssum x S) ^ 2) =
      ∑ j : Fin N, x j * avgK N k (fun S => if j ∈ S then ssum x S else 0) := by
    unfold avgK
    simp_rw [← mul_div_assoc]
    rw [← Finset.sum_div]
    congr 1
    calc ∑ S ∈ kSets N k, (ssum x S) ^ 2
        = ∑ S ∈ kSets N k, ∑ j : Fin N, x j * (if j ∈ S then ssum x S else 0) := by
            refine Finset.sum_congr rfl (fun S _ => ?_)
            have hmul : (ssum x S) ^ 2 = (∑ j ∈ S, x j) * ssum x S := by rw [sq]; rfl
            rw [hmul, Finset.sum_mul]
            calc ∑ j ∈ S, x j * ssum x S
                = ∑ j ∈ (univ : Finset (Fin N)) ∩ S, x j * ssum x S := by rw [Finset.univ_inter]
              _ = ∑ j : Fin N, if j ∈ S then x j * ssum x S else 0 := (Finset.sum_ite_mem _ _ _).symm
              _ = ∑ j : Fin N, x j * (if j ∈ S then ssum x S else 0) :=
                    Finset.sum_congr rfl (fun j _ => by split_ifs <;> ring)
      _ = ∑ j : Fin N, ∑ S ∈ kSets N k, x j * (if j ∈ S then ssum x S else 0) := Finset.sum_comm
      _ = ∑ j : Fin N, x j * ∑ S ∈ kSets N k, (if j ∈ S then ssum x S else 0) := by
            refine Finset.sum_congr rfl (fun j _ => (Finset.mul_sum ..).symm)
  rw [h1]
  calc ∑ j : Fin N, x j * avgK N k (fun S => if j ∈ S then ssum x S else 0)
      = ∑ j : Fin N, x j * (lam N k * x j) := by
          refine Finset.sum_congr rfl (fun j _ => by rw [avgK_ssum_indicator hk hkN hx j])
    _ = lam N k * ∑ j : Fin N, (x j) ^ 2 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun j _ => by ring)

/-- Basic properties of normalized weights. -/
lemma NormWeights.avgK_neg_eq {N k : ℕ} (W : NormWeights N k) :
    avgK N k (fun S => max (-ssum W.x S) 0) = lam N k := by
  have h0 : avgK N k (ssum W.x) = 0 := by
    rw [avgK_ssum W.hk (le_of_lt W.hkN) W.x, W.hsum, mul_zero]
  have hdiff : avgK N k (fun S => max (ssum W.x S) 0) -
      avgK N k (fun S => max (-ssum W.x S) 0) = avgK N k (ssum W.x) := by
    unfold avgK
    rw [← sub_div, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl (fun S _ => ?_)
    rcases le_or_gt 0 (ssum W.x S) with h | h
    · simp [max_eq_left h, max_eq_right (by linarith : -ssum W.x S ≤ 0)]
    · simp [max_eq_right (le_of_lt h), max_eq_left (by linarith : 0 ≤ -ssum W.x S)]
  linarith [W.hnorm]

lemma NormWeights.abs_le_one {N k : ℕ} (W : NormWeights N k) (j : Fin N) :
    |W.x j| ≤ 1 := by
  have hlam : 0 < lam N k := lam_pos W.hk W.hkN
  have hC_pos : (0 : ℝ) < (N.choose k : ℝ) := by exact_mod_cast Nat.choose_pos (le_of_lt W.hkN)
  have hind := avgK_ssum_indicator W.hk W.hkN W.hsum j
  have hub : lam N k * W.x j ≤ lam N k := by
    rw [← hind, ← W.hnorm]
    unfold avgK
    refine div_le_div_of_nonneg_right ?_ (le_of_lt hC_pos)
    refine Finset.sum_le_sum (fun S _ => ?_)
    split_ifs
    · exact le_max_left _ _
    · exact le_max_right _ _
  have hlb : -lam N k ≤ lam N k * W.x j := by
    rw [← hind, ← W.avgK_neg_eq]
    unfold avgK
    rw [← neg_div, ← Finset.sum_neg_distrib]
    refine div_le_div_of_nonneg_right ?_ (le_of_lt hC_pos)
    refine Finset.sum_le_sum (fun S _ => ?_)
    split_ifs
    · have := le_max_left (-ssum W.x S) 0; linarith
    · have := le_max_right (-ssum W.x S) 0; linarith
  rw [abs_le]
  constructor <;> nlinarith

lemma NormWeights.x0_pos {N k : ℕ} (W : NormWeights N k) :
    0 < W.x ⟨0, lt_of_lt_of_le (Nat.pos_of_ne_zero (by have := W.hk; omega)) (le_of_lt W.hkN)⟩ := by
  by_contra hle
  push Not at hle
  have hall : ∀ i : Fin N, W.x i ≤ 0 := fun i => (W.hmax i).trans hle
  have hzero : ∀ i : Fin N, W.x i = 0 := by
    intro i
    by_contra hne
    have hlt : W.x i < 0 := lt_of_le_of_ne (hall i) hne
    have hsum_neg : ∑ j : Fin N, W.x j < 0 := by
      have := Finset.sum_lt_sum (fun j _ => hall j) ⟨i, Finset.mem_univ i, hlt⟩
      simpa using this
    linarith [W.hsum]
  have hS0 : ∃ S ∈ kSets N k, True := by
    obtain ⟨S, hS⟩ := Finset.exists_subset_card_eq (show k ≤ (univ : Finset (Fin N)).card by
      simp [le_of_lt W.hkN])
    exact ⟨S, Finset.mem_powersetCard.mpr hS, trivial⟩
  obtain ⟨S, hS, _⟩ := hS0
  have hss0 : ssum W.x S = 0 := Finset.sum_eq_zero (fun i _ => hzero i)
  exact W.hnonzero S hS hss0

/-- Normalization lemma (Section 3 of Fan-Chen): given any `x : Fin N → ℝ` with `∑ x ≥ 0`
and `x 0` maximal, there exist normalized weights `W : NormWeights N k` whose negative star
sets include all original negative star sets and whose positive non-star sets are contained
in the original nonnegative non-star sets. -/
lemma exists_normWeights {N k : ℕ} (hk : 1 ≤ k) (hkN : k < N)
    (x : Fin N → ℝ) (hx : 0 ≤ ∑ i, x i) (hmax : ∀ i, x i ≤ x ⟨0, by omega⟩) :
    ∃ W : NormWeights N k,
      (∀ S ∈ kSets N k, ⟨0, by omega⟩ ∈ S → ssum x S < 0 → ssum W.x S < 0) ∧
      (∀ S ∈ kSets N k, ⟨0, by omega⟩ ∉ S → 0 < ssum W.x S → 0 ≤ ssum x S) ∧
      (∀ S ∈ kSets N k, 0 < ssum W.x S → 0 ≤ ssum x S) := by
  classical
  let i0 : Fin N := ⟨0, by omega⟩
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  let xbar : ℝ := (∑ i, x i) / (N : ℝ)
  have hxbar_nonneg : 0 ≤ xbar := div_nonneg hx (le_of_lt hN_pos)
  let x' : Fin N → ℝ := fun i => x i - xbar
  have hx'_sum : ∑ i, x' i = 0 := by
    simp only [x', Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, xbar]
    field_simp [hN_pos.ne']
    ring
  have hx'_le : ∀ S ∈ kSets N k, ssum x' S ≤ ssum x S := by
    intro S hS
    simp only [ssum, x', Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    have hcard : S.card = k := (Finset.mem_powersetCard.mp hS).2
    rw [hcard]
    have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    nlinarith
  have hx'_max : ∀ i, x' i ≤ x' i0 := fun i => sub_le_sub_right (hmax i) xbar
  let nz := (kSets N k).filter (fun S => ssum x' S ≠ 0)
  obtain ⟨δ, hδ_pos, hδ_lt⟩ : ∃ δ : ℝ, 0 < δ ∧ ∀ S ∈ nz, (N : ℝ) * δ < |ssum x' S| := by
    by_cases hne : nz.Nonempty
    · obtain ⟨S0, hS0, hmin⟩ := Finset.exists_min_image nz (fun S => |ssum x' S|) hne
      have hpos0 : 0 < |ssum x' S0| := abs_pos.mpr (Finset.mem_filter.mp hS0).2
      refine ⟨|ssum x' S0| / (2 * (N : ℝ)), by positivity, fun S hS => ?_⟩
      have hle : |ssum x' S0| ≤ |ssum x' S| := hmin S hS
      have : (N : ℝ) * (|ssum x' S0| / (2 * (N : ℝ))) = |ssum x' S0| / 2 := by
        field_simp [hN_pos.ne']
      linarith
    · refine ⟨1, zero_lt_one, fun S hS => absurd ⟨S, hS⟩ hne⟩
  let y : Fin N → ℝ := fun i => if i = i0 then x' i0 + ((N : ℝ) - 1) * δ else x' i - δ
  have hy_sum : ∑ i, y i = 0 := by
    have h1 : ∑ i : Fin N, y i = y i0 + ∑ i ∈ (univ : Finset (Fin N)).erase i0, y i :=
      (Finset.add_sum_erase univ y (Finset.mem_univ i0)).symm
    have h2 : ∑ i ∈ (univ : Finset (Fin N)).erase i0, y i =
        (∑ i ∈ (univ : Finset (Fin N)).erase i0, x' i) - ((N : ℝ) - 1) * δ := by
      calc ∑ i ∈ (univ : Finset (Fin N)).erase i0, y i
          = ∑ i ∈ (univ : Finset (Fin N)).erase i0, (x' i - δ) := by
              refine Finset.sum_congr rfl (fun i hi => by simp [y, (Finset.mem_erase.mp hi).1])
        _ = (∑ i ∈ (univ : Finset (Fin N)).erase i0, x' i) -
            (((univ : Finset (Fin N)).erase i0).card : ℝ) * δ := by
              rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
        _ = (∑ i ∈ (univ : Finset (Fin N)).erase i0, x' i) - ((N : ℝ) - 1) * δ := by
              rw [Finset.card_erase_of_mem (Finset.mem_univ i0), Finset.card_univ, Fintype.card_fin,
                Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
    have h3 : x' i0 + ∑ i ∈ (univ : Finset (Fin N)).erase i0, x' i = 0 := by
      rw [Finset.add_sum_erase univ x' (Finset.mem_univ i0)]; exact hx'_sum
    rw [h1, h2]
    simp only [y, ↓reduceIte]
    linarith
  have hy_max : ∀ i, y i ≤ y i0 := by
    intro i
    by_cases hi : i = i0
    · subst hi; exact le_rfl
    · simp only [y, hi, ↓reduceIte]
      have := hx'_max i
      have hN1 : (0 : ℝ) ≤ (N : ℝ) - 1 := by
        have : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
        linarith
      nlinarith
  have hy_ssum_in : ∀ S ∈ kSets N k, i0 ∈ S → ssum y S = ssum x' S + ((N : ℝ) - (k : ℝ)) * δ := by
    intro S hS hi0
    have hcard : S.card = k := (Finset.mem_powersetCard.mp hS).2
    simp only [ssum]
    rw [← Finset.add_sum_erase S y hi0, ← Finset.add_sum_erase S x' hi0]
    have hrest : ∑ i ∈ S.erase i0, y i = (∑ i ∈ S.erase i0, x' i) - ((k : ℝ) - 1) * δ := by
      calc ∑ i ∈ S.erase i0, y i
          = ∑ i ∈ S.erase i0, (x' i - δ) := by
              refine Finset.sum_congr rfl (fun i hi => by simp [y, (Finset.mem_erase.mp hi).1])
        _ = (∑ i ∈ S.erase i0, x' i) - ((S.erase i0).card : ℝ) * δ := by
              rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
        _ = (∑ i ∈ S.erase i0, x' i) - ((k : ℝ) - 1) * δ := by
              rw [Finset.card_erase_of_mem hi0, hcard, Nat.cast_sub hk, Nat.cast_one]
    rw [hrest]
    simp only [y, ↓reduceIte]
    ring
  have hy_ssum_out : ∀ S ∈ kSets N k, i0 ∉ S → ssum y S = ssum x' S - (k : ℝ) * δ := by
    intro S hS hi0
    have hcard : S.card = k := (Finset.mem_powersetCard.mp hS).2
    simp only [ssum]
    calc ∑ i ∈ S, y i = ∑ i ∈ S, (x' i - δ) := by
            refine Finset.sum_congr rfl (fun i hi => by
              have hne : i ≠ i0 := fun h => hi0 (h ▸ hi)
              simp [y, hne])
      _ = (∑ i ∈ S, x' i) - (S.card : ℝ) * δ := by
            rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
      _ = (∑ i ∈ S, x' i) - (k : ℝ) * δ := by rw [hcard]
  have hy_nonzero : ∀ S ∈ kSets N k, ssum y S ≠ 0 := by
    intro S hS
    have hNk_pos : (0 : ℝ) < (N : ℝ) - (k : ℝ) :=
      sub_pos.mpr (by exact_mod_cast hkN)
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    by_cases hi0 : i0 ∈ S
    · rw [hy_ssum_in S hS hi0]
      by_cases hz : ssum x' S = 0
      · rw [hz, zero_add]; positivity
      · have hlt := hδ_lt S (Finset.mem_filter.mpr ⟨hS, hz⟩)
        rcases lt_or_gt_of_ne hz with hneg | hpos
        · rw [abs_of_neg hneg] at hlt
          have : ((N : ℝ) - (k : ℝ)) * δ < (N : ℝ) * δ := by nlinarith
          linarith
        · linarith [mul_pos hNk_pos hδ_pos]
    · rw [hy_ssum_out S hS hi0]
      by_cases hz : ssum x' S = 0
      · rw [hz, zero_sub]; linarith [mul_pos hk_pos hδ_pos]
      · have hlt := hδ_lt S (Finset.mem_filter.mpr ⟨hS, hz⟩)
        rcases lt_or_gt_of_ne hz with hneg | hpos
        · linarith [mul_pos hk_pos hδ_pos]
        · rw [abs_of_pos hpos] at hlt
          have : (k : ℝ) * δ < (N : ℝ) * δ := by nlinarith
          linarith
  let M : ℝ := avgK N k (fun S => max (ssum y S) 0)
  have hM_pos : 0 < M := by
    have h0 : avgK N k (ssum y) = 0 := by
      rw [avgK_ssum hk (by omega) y, hy_sum, mul_zero]
    have hne : (kSets N k).Nonempty := by
      obtain ⟨S, hS⟩ := Finset.exists_subset_card_eq (show k ≤ (univ : Finset (Fin N)).card by
        simp; omega)
      exact ⟨S, Finset.mem_powersetCard.mpr hS⟩
    obtain ⟨Spos, hSpos, hgt⟩ : ∃ S ∈ kSets N k, 0 < ssum y S := by
      by_contra hall
      push Not at hall
      have hneg : ∀ S ∈ kSets N k, ssum y S < 0 := fun S hS =>
        lt_of_le_of_ne (hall S hS) (hy_nonzero S hS)
      have hsum_neg : ∑ S ∈ kSets N k, ssum y S < 0 := Finset.sum_neg hneg hne
      have hC_pos : (0 : ℝ) < (N.choose k : ℝ) := by exact_mod_cast Nat.choose_pos (by omega : k ≤ N)
      have : avgK N k (ssum y) < 0 := div_neg_of_neg_of_pos hsum_neg hC_pos
      linarith
    have hsum_pos : 0 < ∑ S ∈ kSets N k, max (ssum y S) 0 := by
      calc (0 : ℝ) < max (ssum y Spos) 0 := lt_of_lt_of_le hgt (le_max_left _ _)
        _ ≤ ∑ S ∈ kSets N k, max (ssum y S) 0 :=
            Finset.single_le_sum (fun _ _ => le_max_right _ _) hSpos
    have hC_pos : (0 : ℝ) < (N.choose k : ℝ) := by exact_mod_cast Nat.choose_pos (by omega : k ≤ N)
    exact div_pos hsum_pos hC_pos
  let α : ℝ := lam N k / M
  have hα_pos : 0 < α := div_pos (lam_pos hk hkN) hM_pos
  let z : Fin N → ℝ := fun i => α * y i
  have hz_ssum : ∀ S, ssum z S = α * ssum y S := fun S => by
    simp only [ssum, z, ← Finset.mul_sum]
  refine ⟨⟨z, hk, hkN, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · simp only [z, ← Finset.mul_sum, hy_sum, mul_zero]
  · intro i; exact mul_le_mul_of_nonneg_left (hy_max i) (le_of_lt hα_pos)
  · intro S hS; rw [hz_ssum]; exact mul_ne_zero hα_pos.ne' (hy_nonzero S hS)
  · unfold avgK
    have hsc : ∑ S ∈ kSets N k, max (ssum z S) 0 = α * ∑ S ∈ kSets N k, max (ssum y S) 0 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun S _ => ?_)
      rw [hz_ssum, mul_max_of_nonneg _ _ (le_of_lt hα_pos), mul_zero]
    rw [hsc, mul_div_assoc]
    change α * M = lam N k
    dsimp only [α]
    exact div_mul_cancel₀ _ hM_pos.ne'
  · intro S hS hi0 hneg
    rw [hz_ssum]
    refine mul_neg_of_pos_of_neg hα_pos ?_
    rw [hy_ssum_in S hS hi0]
    have hx'neg : ssum x' S < 0 := lt_of_le_of_lt (hx'_le S hS) hneg
    have hlt := hδ_lt S (Finset.mem_filter.mpr ⟨hS, hx'neg.ne⟩)
    rw [abs_of_neg hx'neg] at hlt
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    nlinarith
  · intro S hS hi0 hpos
    rw [hz_ssum] at hpos
    have hypos : 0 < ssum y S := (mul_pos_iff_of_pos_left hα_pos).mp hpos
    rw [hy_ssum_out S hS hi0] at hypos
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    have hx'pos : 0 < ssum x' S := by nlinarith
    linarith [hx'_le S hS]
  · intro S hS hpos
    rw [hz_ssum] at hpos
    have hypos : 0 < ssum y S := (mul_pos_iff_of_pos_left hα_pos).mp hpos
    by_cases hi0 : i0 ∈ S
    · rw [hy_ssum_in S hS hi0] at hypos
      have hx'nn : 0 ≤ ssum x' S := by
        by_contra hneg
        push Not at hneg
        have hlt := hδ_lt S (Finset.mem_filter.mpr ⟨hS, hneg.ne⟩)
        rw [abs_of_neg hneg] at hlt
        have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
        nlinarith
      linarith [hx'_le S hS]
    · rw [hy_ssum_out S hS hi0] at hypos
      have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
      nlinarith [hx'_le S hS]

end MMSProof
