import Mathlib

open Finset
open scoped BigOperators

theorem Conjectures.Cuts.Refute24e358fc30a5d5f53aae331f : ¬ (by
  classical
  exact
    let gamma : ℕ → ℝ := fun k => if 7 ≤ k then ((k : ℝ) - 6) / (2 * (k : ℝ) + 4) else 0
    let phi : ℕ → ℕ → ℝ := fun n m => (Nat.rec (motive := fun _ => ℕ → ℝ) (fun _ => (1 : ℝ)) (fun t phi s => if s ≤ t then phi s else 1 - ∑ i ∈ Finset.Icc 1 (t + 1), (Nat.choose (t + 1) i : ℝ) * (gamma (n - (t + 1) + i)) ^ i * phi (t + 1 - i)) (n - m)) m
    ∀ n : ℕ, 7 ≤ n → ∀ m : ℕ, m ≤ n →
      phi n m = ∑ v ∈ Fintype.piFinset (fun _ : Fin (n - m) => Finset.range (n + 1)),
        if (∑ i : Fin (n - m), v i) ≤ n - m ∧ (∀ K ∈ Finset.Icc (m + 1) n, ∑ i ∈ Finset.univ.filter (fun i : Fin (n - m) => (i : ℕ) < K - m), v i < K - m) then
          ((Nat.factorial (n - m) : ℝ) / ((∏ i : Fin (n - m), (Nat.factorial (v i) : ℝ)) * (Nat.factorial (n - m - ∑ i : Fin (n - m), v i) : ℝ))) *
          (∏ i : Fin (n - m), (gamma (m + 1 + (i : ℕ)) - gamma (m + (i : ℕ))) ^ (v i)) * (1 - gamma n) ^ (n - m - ∑ i : Fin (n - m), v i)
        else 0) := by
  intro h
  let gamma : ℕ → ℝ := fun k => if 7 ≤ k then ((k : ℝ) - 6) / (2 * (k : ℝ) + 4) else 0
  let step : ℕ → (ℕ → ℝ) → ℕ → ℝ := fun t phi s =>
    if s ≤ t then phi s else
      1 - ∑ i ∈ Finset.Icc 1 (t + 1), (Nat.choose (t + 1) i : ℝ) * (gamma (7 - (t + 1) + i)) ^ i * phi (t + 1 - i)
  have hrec0 : ∀ k : ℕ, (Nat.rec (motive := fun _ => ℕ → ℝ) (fun _ => (1 : ℝ)) step k) 0 = 1 := by
    intro k
    induction k with
    | zero => rfl
    | succ t ih =>
      show (if 0 ≤ t then (Nat.rec (motive := fun _ => ℕ → ℝ) (fun _ => (1 : ℝ)) step t) 0 else _) = 1
      simp only [Nat.zero_le, ↓reduceIte]
      exact ih
  have h70 := h 7 (by norm_num) 0 (by norm_num)
  have hlhs : (Nat.rec (motive := fun _ => ℕ → ℝ) (fun _ => (1 : ℝ)) step (7 - 0)) 0 = 1 := hrec0 7
  change (Nat.rec (motive := fun _ => ℕ → ℝ) (fun _ => (1 : ℝ)) step (7 - 0)) 0 = _ at h70
  rw [hlhs] at h70
  let emb : ℕ → (Fin (7 - 0) → ℕ) := fun j i => if (i : ℕ) = 6 then j else 0
  rw [← Finset.sum_subset (s₁ := (Finset.range 7).image emb)] at h70
  · rw [Finset.sum_image] at h70
    · have hterm_emb : ∀ j ∈ Finset.range 7,
          (if (∑ i : Fin (7 - 0), emb j i) ≤ 7 - 0 ∧
              (∀ K ∈ Finset.Icc (0 + 1) 7,
                ∑ i ∈ Finset.univ.filter (fun i : Fin (7 - 0) => (i : ℕ) < K - 0), emb j i < K - 0) then
            ((Nat.factorial (7 - 0) : ℝ) / ((∏ i : Fin (7 - 0), (Nat.factorial (emb j i) : ℝ)) *
              (Nat.factorial (7 - 0 - ∑ i : Fin (7 - 0), emb j i) : ℝ))) *
            (∏ i : Fin (7 - 0), (gamma (0 + 1 + (i : ℕ)) - gamma (0 + (i : ℕ))) ^ (emb j i)) *
            (1 - gamma 7) ^ (7 - 0 - ∑ i : Fin (7 - 0), emb j i)
          else 0) =
          ((Nat.factorial 7 : ℝ) / ((Nat.factorial j : ℝ) * (Nat.factorial (7 - j) : ℝ))) *
          (1 / 18 : ℝ) ^ j * (17 / 18 : ℝ) ^ (7 - j) := by
        intro j hj
        have hj7 : j < 7 := Finset.mem_range.mp hj
        have hsum_emb : (∑ i : Fin 7, emb j i) = j := by
          rw [Finset.sum_eq_single ⟨6, by omega⟩]
          · simp [emb]
          · intro i _ hine
            have : (i : ℕ) ≠ 6 := fun hc => hine (Fin.ext hc)
            simp [emb, this]
          · intro hm; exact absurd (Finset.mem_univ _) hm
        have hcond : (∑ i : Fin 7, emb j i) ≤ 7 ∧
            (∀ K ∈ Finset.Icc 1 7, ∑ i ∈ Finset.univ.filter (fun i : Fin 7 => (i : ℕ) < K), emb j i < K) := by
          refine ⟨by omega, ?_⟩
          intro K hK
          simp only [Finset.mem_Icc] at hK
          by_cases hK7 : K = 7
          · subst hK7
            have hfilt : Finset.univ.filter (fun i : Fin 7 => (i : ℕ) < 7) = Finset.univ := by
              ext i; simp [i.isLt]
            rw [hfilt, hsum_emb]
            exact hj7
          · have hzero : (∑ i ∈ Finset.univ.filter (fun i : Fin 7 => (i : ℕ) < K), emb j i) = 0 := by
              apply Finset.sum_eq_zero
              intro i hi
              have hlt : (i : ℕ) < K := (Finset.mem_filter.mp hi).2
              have : (i : ℕ) ≠ 6 := by omega
              simp [emb, this]
            omega
        simp only [Nat.sub_zero, zero_add]
        split_ifs with hc
        · rw [hsum_emb]
          have hprod_fact : (∏ i : Fin 7, (Nat.factorial (emb j i) : ℝ)) = (Nat.factorial j : ℝ) := by
            rw [Finset.prod_eq_single ⟨6, by omega⟩]
            · simp [emb]
            · intro i _ hine
              have : (i : ℕ) ≠ 6 := fun hc => hine (Fin.ext hc)
              simp [emb, this]
            · intro hm; exact absurd (Finset.mem_univ _) hm
          have hprod_gam : (∏ i : Fin 7, (gamma (1 + (i : ℕ)) - gamma (i : ℕ)) ^ (emb j i)) =
              (1 / 18 : ℝ) ^ j := by
            rw [Finset.prod_eq_single ⟨6, by omega⟩]
            · simp only [emb, ↓reduceIte]
              have hg7 : gamma 7 = 1 / 18 := by unfold gamma; norm_num
              have hg6 : gamma 6 = 0 := by unfold gamma; norm_num
              rw [show (1 + (6 : ℕ)) = 7 by norm_num, hg7, hg6, sub_zero]
            · intro i _ hine
              have : (i : ℕ) ≠ 6 := fun hc => hine (Fin.ext hc)
              simp [emb, this]
            · intro hm; exact absurd (Finset.mem_univ _) hm
          have hg7 : 1 - gamma 7 = (17 / 18 : ℝ) := by unfold gamma; norm_num
          rw [hprod_fact, hprod_gam, hg7]
        · exact absurd hcond hc
      have h70' : (1 : ℝ) = ∑ j ∈ Finset.range 7,
          ((Nat.factorial 7 : ℝ) / ((Nat.factorial j : ℝ) * (Nat.factorial (7 - j) : ℝ))) *
          (1 / 18 : ℝ) ^ j * (17 / 18 : ℝ) ^ (7 - j) := by
        refine h70.trans (Finset.sum_congr rfl fun j hj => ?_)
        simpa only [gamma] using hterm_emb j hj
      norm_num [Finset.sum_range_succ, Nat.factorial] at h70'
    · intro j1 _ j2 _ heq
      have := congrFun heq ⟨6, by omega⟩
      simpa [emb] using this
  · intro v hv
    rcases Finset.mem_image.mp hv with ⟨j, hj, rfl⟩
    rw [Fintype.mem_piFinset]
    intro i
    simp only [emb, Finset.mem_range] at hj ⊢
    split_ifs <;> omega
  · intro v _ hvout
    by_contra hne
    split_ifs at hne with hcond
    · have hprod_ne : (∏ i : Fin 7, (gamma (1 + (i : ℕ)) - gamma (i : ℕ)) ^ (v i)) ≠ 0 := by
        intro hz
        apply hne
        simp only [Nat.sub_zero, zero_add] at hz ⊢
        change _ * (∏ i : Fin 7, (gamma (1 + (i : ℕ)) - gamma (i : ℕ)) ^ (v i)) * _ = 0
        rw [hz, mul_zero, zero_mul]
      have hlt6 : ∀ i : Fin 7, (i : ℕ) < 6 → v i = 0 := by
        intro i hi
        by_contra hvi
        apply hprod_ne
        refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
        have hg1 : gamma (1 + (i : ℕ)) = 0 := by unfold gamma; simp [show ¬ (7 ≤ 1 + (i : ℕ)) by omega]
        have hg0 : gamma (i : ℕ) = 0 := by unfold gamma; simp [show ¬ (7 ≤ (i : ℕ)) by omega]
        rw [hg1, hg0, sub_zero, zero_pow hvi]
      have hv6_lt : v ⟨6, by omega⟩ < 7 := by
        have hK := hcond.2 7 (by decide)
        simp only [Nat.sub_zero] at hK
        have hfilt : Finset.univ.filter (fun i : Fin 7 => (i : ℕ) < 7) = Finset.univ := by
          ext i; simp [i.isLt]
        rw [hfilt] at hK
        have hsum_eq : (∑ i : Fin 7, v i) = v ⟨6, by omega⟩ := by
          rw [Finset.sum_eq_single ⟨6, by omega⟩]
          · intro i _ hine
            have : (i : ℕ) < 6 := by
              have hlt := i.isLt
              have hne' : (i : ℕ) ≠ 6 := fun hc => hine (Fin.ext hc)
              omega
            exact hlt6 i this
          · intro hmem; exact absurd (Finset.mem_univ _) hmem
        omega
      apply hvout
      refine Finset.mem_image.mpr ⟨v ⟨6, by omega⟩, Finset.mem_range.mpr hv6_lt, ?_⟩
      ext i
      dsimp [emb]
      split_ifs with hi6
      · congr 1
        exact Fin.ext hi6.symm
      · have : (i : ℕ) < 6 := by have := i.isLt; omega
        exact (hlt6 i this).symm
    · exact hne rfl
