import Mathlib

-- SPDX-License-Identifier: Apache-2.0
-- Proof source from Goldbach-Proofs, credited to @lapluma86, verified commit 9a27a7c92.
-- Repository revision: 7000415504280c6fe46b4a8e6153e8fc313155f2; original file lean/Conjectures/Goldbach/Roth1955RationalApproximationAlgebraicIrrationals/SiegelLemma.lean
-- Original SHA256: 4aabf14eee5ad64b4b490b4926ff0f105d0f88d6dcadf2de66f897d18758fbd7.
-- Adaptation: change module and namespace names only; see the repository LICENSE.


namespace Conjectures.Goldbach.Siegel1929MordellEquationFinitelyManySolutions.Roth1955

open scoped BigOperators

/-- Siegel's lemma in the half-rank regime 2 * M <= N:
a homogeneous integer linear system A x = 0 with M equations, N unknowns,
and entries bounded by B >= 1 has a nonzero integer solution with sup-norm <= N * B. -/
theorem siegel_lemma_half {M N : ℕ} (hM : 0 < M) (hMN : 2 * M ≤ N)
    (A : Fin M → Fin N → ℤ) {B : ℕ} (hB : 0 < B)
    (hA : ∀ i j, (A i j).natAbs ≤ B) :
    ∃ x : Fin N → ℤ, (∃ j, x j ≠ 0) ∧
      (∀ i, ∑ j : Fin N, A i j * x j = 0) ∧
      (∀ j, (x j).natAbs ≤ N * B) := by
  have hN : 0 < N := by omega
  let H : ℕ := N * B
  have hH_pos : 0 < H := Nat.mul_pos hN hB
  let P : Fin M → ℤ := fun i => ∑ j : Fin N, if 0 < A i j then A i j else 0
  let Q : Fin M → ℤ := fun i => ∑ j : Fin N, if A i j < 0 then -A i j else 0
  have hPQ : ∀ i, P i + Q i ≤ (H : ℤ) := by
    intro i
    dsimp only [P, Q]
    rw [← Finset.sum_add_distrib]
    have hpt : ∀ j : Fin N, (if 0 < A i j then A i j else 0) + (if A i j < 0 then -A i j else 0) ≤ (B : ℤ) := by
      intro j
      have hab : (A i j).natAbs ≤ B := hA i j
      have habz : |(A i j)| ≤ (B : ℤ) := by
        rw [← Int.natCast_natAbs]
        exact_mod_cast hab
      by_cases hp : 0 < A i j
      · have hnp : ¬ A i j < 0 := by omega
        simp only [hp, hnp, ite_true, ite_false, add_zero]
        exact (le_abs_self _).trans habz
      · by_cases hn : A i j < 0
        · simp only [hp, hn, ite_false, ite_true, zero_add]
          exact (neg_le_abs _).trans habz
        · simp only [hp, hn, ite_false, add_zero]
          exact Int.natCast_nonneg B
    calc ∑ j : Fin N, ((if 0 < A i j then A i j else 0) + (if A i j < 0 then -A i j else 0))
        ≤ ∑ _j : Fin N, (B : ℤ) := Finset.sum_le_sum fun j _ => hpt j
      _ = (N : ℤ) * (B : ℤ) := by simp
      _ = (H : ℤ) := by simp [H]
  have hbounds : ∀ (u : Fin N → Fin (H + 1)) (i : Fin M),
      0 ≤ (∑ j : Fin N, A i j * (u j : ℤ)) + Q i * (H : ℤ) ∧
      (∑ j : Fin N, A i j * (u j : ℤ)) + Q i * (H : ℤ) ≤ (H : ℤ) * (H : ℤ) := by
    intro u i
    have hlow : -Q i * (H : ℤ) ≤ ∑ j : Fin N, A i j * (u j : ℤ) := by
      dsimp only [Q]
      rw [neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
      refine Finset.sum_le_sum fun j _ => ?_
      have huj0 : (0 : ℤ) ≤ (u j : ℤ) := Int.natCast_nonneg _
      have hujH : (u j : ℤ) ≤ (H : ℤ) := by exact_mod_cast Nat.le_of_lt_succ (u j).isLt
      by_cases hn : A i j < 0
      · simp only [hn, ite_true, neg_mul, neg_neg]
        nlinarith
      · simp only [hn, ite_false, zero_mul, neg_zero]
        have hnn : 0 ≤ A i j := by omega
        exact mul_nonneg hnn huj0
    have hhigh : ∑ j : Fin N, A i j * (u j : ℤ) ≤ P i * (H : ℤ) := by
      dsimp only [P]
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun j _ => ?_
      have huj0 : (0 : ℤ) ≤ (u j : ℤ) := Int.natCast_nonneg _
      have hujH : (u j : ℤ) ≤ (H : ℤ) := by exact_mod_cast Nat.le_of_lt_succ (u j).isLt
      by_cases hp : 0 < A i j
      · simp only [hp, ite_true]
        nlinarith
      · simp only [hp, ite_false, zero_mul]
        have hnp : A i j ≤ 0 := by omega
        exact mul_nonpos_of_nonpos_of_nonneg hnp huj0
    have hPQ_i := hPQ i
    have hH_nn : (0 : ℤ) ≤ (H : ℤ) := Int.natCast_nonneg H
    constructor
    · linarith
    · calc (∑ j : Fin N, A i j * (u j : ℤ)) + Q i * (H : ℤ)
          ≤ P i * (H : ℤ) + Q i * (H : ℤ) := by linarith
        _ = (P i + Q i) * (H : ℤ) := by ring
        _ ≤ (H : ℤ) * (H : ℤ) := mul_le_mul_of_nonneg_right hPQ_i hH_nn
  let f : (Fin N → Fin (H + 1)) → (Fin M → Fin (H * H + 1)) := fun u i =>
    ⟨((∑ j : Fin N, A i j * (u j : ℤ)) + Q i * (H : ℤ)).toNat, by
      have hb := hbounds u i
      have hle : ((∑ j : Fin N, A i j * (u j : ℤ)) + Q i * (H : ℤ)).toNat ≤ H * H := by
        have hcast : ((((∑ j : Fin N, A i j * (u j : ℤ)) + Q i * (H : ℤ)).toNat : ℤ)) ≤
            ((H * H : ℕ) : ℤ) := by
          rw [Int.toNat_of_nonneg hb.1]
          push_cast
          exact hb.2
        exact_mod_cast hcast
      omega⟩
  have hcard : Fintype.card (Fin M → Fin (H * H + 1)) < Fintype.card (Fin N → Fin (H + 1)) := by
    simp only [Fintype.card_fun, Fintype.card_fin]
    have hbase : H * H + 1 < (H + 1) ^ 2 := by nlinarith
    have hpow1 : (H * H + 1) ^ M < ((H + 1) ^ 2) ^ M := Nat.pow_lt_pow_left hbase (Nat.ne_of_gt hM)
    have hpow2 : ((H + 1) ^ 2) ^ M = (H + 1) ^ (2 * M) := by rw [← pow_mul]
    have hpow3 : (H + 1) ^ (2 * M) ≤ (H + 1) ^ N := Nat.pow_le_pow_right (by omega) hMN
    exact lt_of_lt_of_le (hpow2 ▸ hpow1) hpow3
  obtain ⟨u, v, huv_ne, hf_eq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
  refine ⟨fun j => (u j : ℤ) - (v j : ℤ), ?_, ?_, ?_⟩
  · by_contra hall
    push_neg at hall
    apply huv_ne
    funext j
    have hj : (u j : ℤ) - (v j : ℤ) = 0 := hall j
    have hval : (u j).val = (v j).val := by omega
    exact Fin.ext hval
  · intro i
    have hfi : (f u i).val = (f v i).val := congrArg (fun g => (g i).val) hf_eq
    dsimp only [f] at hfi
    have hbu := (hbounds u i).1
    have hbv := (hbounds v i).1
    have hzeq : (∑ j : Fin N, A i j * (u j : ℤ)) + Q i * (H : ℤ) =
        (∑ j : Fin N, A i j * (v j : ℤ)) + Q i * (H : ℤ) := by
      have h1 : (((∑ j : Fin N, A i j * (u j : ℤ)) + Q i * (H : ℤ)).toNat : ℤ) =
          (((∑ j : Fin N, A i j * (v j : ℤ)) + Q i * (H : ℤ)).toNat : ℤ) := by exact_mod_cast hfi
      rwa [Int.toNat_of_nonneg hbu, Int.toNat_of_nonneg hbv] at h1
    have hsum_eq : ∑ j : Fin N, A i j * (u j : ℤ) = ∑ j : Fin N, A i j * (v j : ℤ) := by linarith
    calc ∑ j : Fin N, A i j * ((u j : ℤ) - (v j : ℤ))
        = ∑ j : Fin N, (A i j * (u j : ℤ) - A i j * (v j : ℤ)) := by
            refine Finset.sum_congr rfl fun j _ => by ring
      _ = (∑ j : Fin N, A i j * (u j : ℤ)) - ∑ j : Fin N, A i j * (v j : ℤ) := Finset.sum_sub_distrib _ _
      _ = 0 := sub_eq_zero.mpr hsum_eq
  · intro j
    have hu : (u j).val ≤ H := Nat.le_of_lt_succ (u j).isLt
    have hv : (v j).val ≤ H := Nat.le_of_lt_succ (v j).isLt
    change ((u j : ℤ) - (v j : ℤ)).natAbs ≤ H
    omega

/-- The coordinate box Π j, {0, ..., d j}. -/
def degBox {m : ℕ} (d : Fin m → ℕ) : Finset (Fin m → ℕ) :=
  Fintype.piFinset fun j => Finset.range (d j + 1)

lemma mem_degBox {m : ℕ} {d : Fin m → ℕ} {i : Fin m → ℕ} :
    i ∈ degBox d ↔ ∀ j, i j ≤ d j := by
  simp only [degBox, Fintype.mem_piFinset, Finset.mem_range, Nat.lt_succ_iff]

lemma card_degBox {m : ℕ} (d : Fin m → ℕ) :
    (degBox d).card = ∏ j : Fin m, (d j + 1) := by
  simp [degBox]

lemma sum_range_nat_cast_real (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), (k : ℝ) = (n : ℝ) * ((n : ℝ) + 1) / 2 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

lemma sum_degBox_prod {m : ℕ} {R : Type*} [CommSemiring R] (d : Fin m → ℕ) (h : Fin m → ℕ → R) :
    ∑ i ∈ degBox d, ∏ j : Fin m, h j (i j) =
      ∏ j : Fin m, ∑ k ∈ Finset.range (d j + 1), h j k := by
  have hfin := Fintype.prod_sum (fun (j : Fin m) (k : Fin (d j + 1)) => h j k.val)
  have hrhs : (∏ j : Fin m, ∑ k ∈ Finset.range (d j + 1), h j k) =
      ∏ j : Fin m, ∑ k : Fin (d j + 1), h j k.val :=
    Finset.prod_congr rfl fun j _ => (Fin.sum_univ_eq_sum_range (h j) (d j + 1)).symm
  rw [hrhs, hfin]
  refine Finset.sum_bij (fun i hi => fun j => ⟨i j, Nat.lt_succ_of_le (mem_degBox.mp hi j)⟩)
    (fun _ _ => Finset.mem_univ _)
    (fun i₁ _ i₂ _ heq => funext fun j => congrArg Fin.val (congrFun heq j))
    (fun g _ => ⟨fun j => (g j).val, mem_degBox.mpr fun j => Nat.le_of_lt_succ (g j).isLt, rfl⟩)
    (fun _ _ => rfl)

/-- Chebyshev / second-moment upper bound on the number of box points
with normalized coordinate sum < (1/2 - δ) * m. -/
theorem card_low_index_box_le {m : ℕ} (hm : 0 < m) (d : Fin m → ℕ) (hd : ∀ j, 0 < d j)
    {δ : ℝ} (hδ : 0 < δ) :
    (((degBox d).filter fun i =>
      (∑ j : Fin m, (i j : ℝ) / (d j : ℝ)) < (1 / 2 - δ) * (m : ℝ)).card : ℝ) ≤
      ((degBox d).card : ℝ) / (4 * δ ^ 2 * (m : ℝ)) := by
  let g : Fin m → ℕ → ℝ := fun j k => (k : ℝ) / (d j : ℝ) - 1 / 2
  have hg_sum : ∀ j : Fin m, ∑ k ∈ Finset.range (d j + 1), g j k = 0 := by
    intro j
    have hdj : (d j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (hd j))
    dsimp only [g]
    rw [Finset.sum_sub_distrib, ← Finset.sum_div, sum_range_nat_cast_real]
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
    field_simp [hdj]
    ring
  have hg_sq : ∀ (j : Fin m) (k : ℕ), k ∈ Finset.range (d j + 1) → (g j k) ^ 2 ≤ 1 / 4 := by
    intro j k hk
    have hkle : (k : ℝ) ≤ (d j : ℝ) := by exact_mod_cast Nat.le_of_lt_succ (Finset.mem_range.mp hk)
    have hdj : (0 : ℝ) < (d j : ℝ) := by exact_mod_cast hd j
    have h0 : 0 ≤ (k : ℝ) / (d j : ℝ) := by positivity
    have h1 : (k : ℝ) / (d j : ℝ) ≤ 1 := (div_le_one hdj).mpr hkle
    dsimp only [g]
    nlinarith
  have hcross : ∀ j₁ j₂ : Fin m, j₁ ≠ j₂ →
      ∑ i ∈ degBox d, g j₁ (i j₁) * g j₂ (i j₂) = 0 := by
    intro j₁ j₂ hne
    let h : Fin m → ℕ → ℝ := fun j k =>
      if j = j₁ then g j₁ k else if j = j₂ then g j₂ k else 1
    have hprod : ∀ i : Fin m → ℕ, ∏ j : Fin m, h j (i j) = g j₁ (i j₁) * g j₂ (i j₂) := by
      intro i
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j₁)]
      have hj₂_mem : j₂ ∈ Finset.univ.erase j₁ := Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ j₂⟩
      rw [← Finset.mul_prod_erase (Finset.univ.erase j₁) _ hj₂_mem]
      have h1 : h j₁ (i j₁) = g j₁ (i j₁) := by simp [h]
      have h2 : h j₂ (i j₂) = g j₂ (i j₂) := by simp [h, hne.symm]
      have hrest : ∏ j ∈ (Finset.univ.erase j₁).erase j₂, h j (i j) = 1 := by
        refine Finset.prod_eq_one fun j hj => ?_
        have hj2 : j ≠ j₂ := (Finset.mem_erase.mp hj).1
        have hj1 : j ≠ j₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
        simp [h, hj1, hj2]
      rw [h1, h2, hrest, mul_one]
    have hsum_eq : ∑ i ∈ degBox d, g j₁ (i j₁) * g j₂ (i j₂) =
        ∑ i ∈ degBox d, ∏ j : Fin m, h j (i j) :=
      Finset.sum_congr rfl fun i _ => (hprod i).symm
    rw [hsum_eq, sum_degBox_prod]
    refine Finset.prod_eq_zero (Finset.mem_univ j₁) ?_
    simp [h, hg_sum j₁]
  have hdiag : ∀ j₁ : Fin m,
      ∑ i ∈ degBox d, (g j₁ (i j₁)) ^ 2 ≤ (1 / 4 : ℝ) * ((degBox d).card : ℝ) := by
    intro j₁
    let h : Fin m → ℕ → ℝ := fun j k => if j = j₁ then (g j₁ k) ^ 2 else 1
    have hprod : ∀ i : Fin m → ℕ, ∏ j : Fin m, h j (i j) = (g j₁ (i j₁)) ^ 2 := by
      intro i
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j₁)]
      have h1 : h j₁ (i j₁) = (g j₁ (i j₁)) ^ 2 := by simp [h]
      have hrest : ∏ j ∈ Finset.univ.erase j₁, h j (i j) = 1 := by
        refine Finset.prod_eq_one fun j hj => ?_
        have hj1 : j ≠ j₁ := (Finset.mem_erase.mp hj).1
        simp [h, hj1]
      rw [h1, hrest, mul_one]
    have hsum_eq : ∑ i ∈ degBox d, (g j₁ (i j₁)) ^ 2 =
        ∑ i ∈ degBox d, ∏ j : Fin m, h j (i j) :=
      Finset.sum_congr rfl fun i _ => (hprod i).symm
    rw [hsum_eq, sum_degBox_prod, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j₁)]
    have h1 : ∑ k ∈ Finset.range (d j₁ + 1), h j₁ k ≤ (1 / 4 : ℝ) * ((d j₁ + 1 : ℕ) : ℝ) := by
      simp only [h, ite_true]
      calc ∑ k ∈ Finset.range (d j₁ + 1), (g j₁ k) ^ 2
          ≤ ∑ _k ∈ Finset.range (d j₁ + 1), (1 / 4 : ℝ) :=
            Finset.sum_le_sum fun k hk => hg_sq j₁ k hk
        _ = (1 / 4 : ℝ) * ((d j₁ + 1 : ℕ) : ℝ) := by
            simp [mul_comm]
    have hrest : ∏ j ∈ Finset.univ.erase j₁, ∑ k ∈ Finset.range (d j + 1), h j k =
        ∏ j ∈ Finset.univ.erase j₁, ((d j + 1 : ℕ) : ℝ) := by
      refine Finset.prod_congr rfl fun j hj => ?_
      have hj1 : j ≠ j₁ := (Finset.mem_erase.mp hj).1
      simp [h, hj1]
    have hrest_nn : 0 ≤ ∏ j ∈ Finset.univ.erase j₁, ((d j + 1 : ℕ) : ℝ) :=
      Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _
    rw [hrest, card_degBox, Nat.cast_prod, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j₁)]
    calc (∑ k ∈ Finset.range (d j₁ + 1), h j₁ k) * ∏ j ∈ Finset.univ.erase j₁, ((d j + 1 : ℕ) : ℝ)
        ≤ ((1 / 4 : ℝ) * ((d j₁ + 1 : ℕ) : ℝ)) * ∏ j ∈ Finset.univ.erase j₁, ((d j + 1 : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_right h1 hrest_nn
      _ = (1 / 4 : ℝ) * (((d j₁ + 1 : ℕ) : ℝ) * ∏ j ∈ Finset.univ.erase j₁, ((d j + 1 : ℕ) : ℝ)) := by ring
  have hvar : ∑ i ∈ degBox d, (∑ j : Fin m, g j (i j)) ^ 2 ≤
      ((m : ℝ) / 4) * ((degBox d).card : ℝ) := by
    have hexp : ∑ i ∈ degBox d, (∑ j : Fin m, g j (i j)) ^ 2 =
        ∑ j₁ : Fin m, ∑ j₂ : Fin m, ∑ i ∈ degBox d, g j₁ (i j₁) * g j₂ (i j₂) := by
      calc ∑ i ∈ degBox d, (∑ j : Fin m, g j (i j)) ^ 2
          = ∑ i ∈ degBox d, ∑ j₁ : Fin m, ∑ j₂ : Fin m, g j₁ (i j₁) * g j₂ (i j₂) := by
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [sq, Finset.sum_mul]
              refine Finset.sum_congr rfl fun j₁ _ => Finset.mul_sum _ _ _
        _ = ∑ j₁ : Fin m, ∑ i ∈ degBox d, ∑ j₂ : Fin m, g j₁ (i j₁) * g j₂ (i j₂) := Finset.sum_comm
        _ = ∑ j₁ : Fin m, ∑ j₂ : Fin m, ∑ i ∈ degBox d, g j₁ (i j₁) * g j₂ (i j₂) :=
              Finset.sum_congr rfl fun j₁ _ => Finset.sum_comm
    rw [hexp]
    have hcol : ∀ j₁ : Fin m, ∑ j₂ : Fin m, ∑ i ∈ degBox d, g j₁ (i j₁) * g j₂ (i j₂) =
        ∑ i ∈ degBox d, (g j₁ (i j₁)) ^ 2 := by
      intro j₁
      rw [Finset.sum_eq_single j₁]
      · refine Finset.sum_congr rfl fun i _ => by rw [sq]
      · intro j₂ _ hj₂; exact hcross j₁ j₂ hj₂.symm
      · intro h; exact absurd (Finset.mem_univ j₁) h
    simp_rw [hcol]
    calc ∑ j₁ : Fin m, ∑ i ∈ degBox d, (g j₁ (i j₁)) ^ 2
        ≤ ∑ _j₁ : Fin m, ((1 / 4 : ℝ) * ((degBox d).card : ℝ)) :=
          Finset.sum_le_sum fun j₁ _ => hdiag j₁
      _ = ((m : ℝ) / 4) * ((degBox d).card : ℝ) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
  let S := (degBox d).filter fun i =>
    (∑ j : Fin m, (i j : ℝ) / (d j : ℝ)) < (1 / 2 - δ) * (m : ℝ)
  have hS_lb : (S.card : ℝ) * (δ * (m : ℝ)) ^ 2 ≤ ∑ i ∈ degBox d, (∑ j : Fin m, g j (i j)) ^ 2 := by
    have hpt : ∀ i ∈ S, (δ * (m : ℝ)) ^ 2 ≤ (∑ j : Fin m, g j (i j)) ^ 2 := by
      intro i hi
      have hlt : (∑ j : Fin m, (i j : ℝ) / (d j : ℝ)) < (1 / 2 - δ) * (m : ℝ) :=
        (Finset.mem_filter.mp hi).2
      have hsum_g : ∑ j : Fin m, g j (i j) =
          (∑ j : Fin m, (i j : ℝ) / (d j : ℝ)) - (m : ℝ) / 2 := by
        dsimp only [g]
        rw [Finset.sum_sub_distrib]
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring
      have hneg : ∑ j : Fin m, g j (i j) < -(δ * (m : ℝ)) := by linarith
      have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
      have hdm : 0 < δ * (m : ℝ) := by positivity
      nlinarith
    calc (S.card : ℝ) * (δ * (m : ℝ)) ^ 2
        = ∑ _i ∈ S, (δ * (m : ℝ)) ^ 2 := by simp
      _ ≤ ∑ i ∈ S, (∑ j : Fin m, g j (i j)) ^ 2 := Finset.sum_le_sum hpt
      _ ≤ ∑ i ∈ degBox d, (∑ j : Fin m, g j (i j)) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => sq_nonneg _
  have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hden_pos : 0 < 4 * δ ^ 2 * (m : ℝ) := by positivity
  rw [le_div_iff₀ hden_pos]
  have hcomb : (S.card : ℝ) * (δ * (m : ℝ)) ^ 2 ≤ ((m : ℝ) / 4) * ((degBox d).card : ℝ) :=
    hS_lb.trans hvar
  nlinarith

end Conjectures.Goldbach.Siegel1929MordellEquationFinitelyManySolutions.Roth1955
