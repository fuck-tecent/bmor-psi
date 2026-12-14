import Mathlib

namespace Conjectures.Goldbach.Shao2014Density5over8VinogradovAndSharpness.LocalLemmas

open Finset BigOperators
open scoped Pointwise

/-!
# Local 5/8 Lemmas (Shao 2014, Section 2 and Proposition 3.1)

Proves:
- `lemma_2_1` (symmetric decreasing sequence inequality for even n = 2*m >= 6)
- `lemma_2_2` (asymmetric decreasing sequence inequality for even n = 2*m >= 10)
- `lemma_2_3` (set triple sumset modulo 15)
- `prop_3_1` (functional local theorem for squarefree m coprime to 30)
-/

/-- Helper: for any x y z : Fin m -> R, summing pairwise products over i + j + k = 0 mod m. -/
private lemma sum_mod_triple {m : ℕ} (hm : 0 < m) (x y z : Fin m → ℝ) :
    ∑ i : Fin m, ∑ j : Fin m,
      (x i * y j + y j * z ⟨(2 * m - i.1 - j.1) % m, Nat.mod_lt _ hm⟩ +
        z ⟨(2 * m - i.1 - j.1) % m, Nat.mod_lt _ hm⟩ * x i) =
    (∑ i : Fin m, x i) * (∑ j : Fin m, y j) +
    (∑ j : Fin m, y j) * (∑ k : Fin m, z k) +
    (∑ k : Fin m, z k) * (∑ i : Fin m, x i) := by
  have hbij : ∀ a : Fin m, Function.Bijective
      (fun b : Fin m => (⟨(2 * m - a.1 - b.1) % m, Nat.mod_lt _ hm⟩ : Fin m)) := by
    intro a
    refine (Fintype.bijective_iff_injective_and_card _).2 ⟨?_, rfl⟩
    intro b₁ b₂ h
    have hval : (2 * m - a.1 - b₁.1) % m = (2 * m - a.1 - b₂.1) % m := congrArg Fin.val h
    have ha : a.1 < m := a.2
    have hb₁ : b₁.1 < m := b₁.2
    have hb₂ : b₂.1 < m := b₂.2
    have h1 : (2 * m - a.1 - b₁.1) + b₁.1 = 2 * m - a.1 := by omega
    have h2 : (2 * m - a.1 - b₂.1) + b₂.1 = 2 * m - a.1 := by omega
    have heq : ((2 * m - a.1 - b₁.1) % m + b₁.1) % m = ((2 * m - a.1 - b₂.1) % m + b₂.1) % m := by
      rw [Nat.mod_add_mod, Nat.mod_add_mod, h1, h2]
    rw [hval] at heq
    have hsub : b₁.1 = b₂.1 := by
      set c := (2 * m - a.1 - b₂.1) % m
      have hc : c < m := Nat.mod_lt _ hm
      by_cases hcb₁ : c + b₁.1 < m <;> by_cases hcb₂ : c + b₂.1 < m
      · rw [Nat.mod_eq_of_lt hcb₁, Nat.mod_eq_of_lt hcb₂] at heq; omega
      · have hlt2 : c + b₂.1 - m < m := by omega
        rw [Nat.mod_eq_of_lt hcb₁, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt hlt2] at heq
        omega
      · have hlt1 : c + b₁.1 - m < m := by omega
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hcb₂] at heq
        omega
      · have hlt1 : c + b₁.1 - m < m := by omega
        have hlt2 : c + b₂.1 - m < m := by omega
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt hlt1,
            Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt hlt2] at heq
        omega
    exact Fin.ext hsub
  have h1 : ∑ i : Fin m, ∑ j : Fin m, x i * y j =
      (∑ i : Fin m, x i) * (∑ j : Fin m, y j) := by
    rw [Finset.sum_mul]; congr 1; ext i; rw [Finset.mul_sum]
  have h2 : ∑ i : Fin m, ∑ j : Fin m,
      y j * z ⟨(2 * m - i.1 - j.1) % m, Nat.mod_lt _ hm⟩ =
      (∑ j : Fin m, y j) * (∑ k : Fin m, z k) := by
    rw [Finset.sum_comm, Finset.sum_mul]
    congr 1; ext j; rw [Finset.mul_sum]
    refine Fintype.sum_bijective
      (fun i : Fin m => (⟨(2 * m - j.1 - i.1) % m, Nat.mod_lt _ hm⟩ : Fin m))
      (hbij j) _ _ ?_
    intro i; congr 2; ext; simp only [Nat.sub_sub, Nat.add_comm i.1 j.1]
  have h3 : ∑ i : Fin m, ∑ j : Fin m,
      z ⟨(2 * m - i.1 - j.1) % m, Nat.mod_lt _ hm⟩ * x i =
      (∑ k : Fin m, z k) * (∑ i : Fin m, x i) := by
    calc ∑ i : Fin m, ∑ j : Fin m, z ⟨(2 * m - i.1 - j.1) % m, Nat.mod_lt _ hm⟩ * x i
        = ∑ i : Fin m, (∑ j : Fin m, z ⟨(2 * m - i.1 - j.1) % m, Nat.mod_lt _ hm⟩) * x i := by
          congr 1; ext i; rw [Finset.sum_mul]
      _ = ∑ i : Fin m, (∑ k : Fin m, z k) * x i := by
          congr 1; ext i; congr 1
          exact Fintype.sum_bijective _ (hbij i) _ _ (fun _ => rfl)
      _ = (∑ k : Fin m, z k) * (∑ i : Fin m, x i) := by rw [← Finset.mul_sum]
  simp_rw [Finset.sum_add_distrib]
  rw [h1, h2, h3]

/-- Shao Lemma 2.1: symmetric decreasing sequence inequality for even n = 2*m >= 6. -/
lemma lemma_2_1 {m : ℕ} (hm : 3 ≤ m) (a : Fin (2 * m) → ℝ)
    (h0 : ∀ i, 0 ≤ a i) (h1 : ∀ i, a i ≤ 1)
    (hanti : Antitone a)
    (htriple : ∀ i j k : Fin (2 * m), 2 * m ≤ i.1 + j.1 + k.1 →
      a i * a j + a j * a k + a k * a i ≤ (5 / 8 : ℝ) * (a i + a j + a k)) :
    (∑ i : Fin (2 * m), a i) ≤ (5 / 8 : ℝ) * (2 * m : ℝ) := by
  have hm0 : 0 < m := by omega
  let x : Fin (2 * m) → ℝ := fun i => (16 / 5 : ℝ) * a i - 1
  have hx_lo : ∀ i, (-1 : ℝ) ≤ x i := fun i => by dsimp [x]; linarith [h0 i]
  have hx_hi : ∀ i, x i ≤ (11 / 5 : ℝ) := fun i => by dsimp [x]; linarith [h1 i]
  have hx_anti : Antitone x := fun i j hij => by dsimp [x]; linarith [hanti hij]
  have hx_triple : ∀ i j k : Fin (2 * m), 2 * m ≤ i.1 + j.1 + k.1 →
      x i * x j + x j * x k + x k * x i ≤ 3 := by
    intro i j k hijk
    have h := htriple i j k hijk
    dsimp [x]
    nlinarith only [h]
  suffices hsum : (∑ i : Fin (2 * m), x i) ≤ (2 * m : ℝ) by
    have hcalc : (∑ i : Fin (2 * m), x i) = (16 / 5 : ℝ) * (∑ i : Fin (2 * m), a i) - (2 * m : ℝ) := by
      simp [x, Finset.sum_sub_distrib, ← Finset.mul_sum]
    linarith
  by_contra hgt
  push Not at hgt
  let x0 : Fin m → ℝ := fun i => x ⟨i.1, by omega⟩
  let x1 : Fin m → ℝ := fun i => x ⟨m + i.1, by omega⟩
  set S0 : ℝ := ∑ i : Fin m, x0 i
  set S1 : ℝ := ∑ i : Fin m, x1 i
  have hS01 : S0 + S1 = ∑ i : Fin (2 * m), x i := by
    have heq : (∑ i : Fin (2 * m), x i) = ∑ i : Fin (m + m), x ⟨i.1, by omega⟩ :=
      Fintype.sum_equiv (finCongr (by omega)) _ _ (fun _ => rfl)
    rw [heq, Fin.sum_univ_add]; rfl
  have hS_gt : (2 * m : ℝ) < S0 + S1 := by linarith
  have hS0_le : S0 ≤ (11 / 5 : ℝ) * (m : ℝ) := by
    calc S0 = ∑ i : Fin m, x0 i := rfl
      _ ≤ ∑ _i : Fin m, (11 / 5 : ℝ) := Finset.sum_le_sum (fun i _ => hx_hi _)
      _ = (11 / 5 : ℝ) * (m : ℝ) := by simp [mul_comm]
  have hS1_ge : -(1 / 5 : ℝ) * (m : ℝ) ≤ S1 := by linarith
  let idx0 : Fin (2 * m) := ⟨0, by omega⟩
  let idxm : Fin (2 * m) := ⟨m, by omega⟩
  have hsumM : S0 * S0 + S0 * S1 + S1 * S0 =
      ∑ i : Fin m, ∑ j : Fin m,
        (x0 i * x0 j + x0 j * x1 ⟨(2 * m - i.1 - j.1) % m, Nat.mod_lt _ hm0⟩ +
          x1 ⟨(2 * m - i.1 - j.1) % m, Nat.mod_lt _ hm0⟩ * x0 i) :=
    (sum_mod_triple hm0 x0 x0 x1).symm
  have hterm : ∀ i j : Fin m, (i.1 ≠ 0 ∨ j.1 ≠ 0) →
      x0 i * x0 j + x0 j * x1 ⟨(2 * m - i.1 - j.1) % m, Nat.mod_lt _ hm0⟩ +
        x1 ⟨(2 * m - i.1 - j.1) % m, Nat.mod_lt _ hm0⟩ * x0 i ≤ 3 := by
    intro i j hij
    have hmod_lt : (2 * m - i.1 - j.1) % m < m := Nat.mod_lt _ hm0
    apply hx_triple ⟨i.1, by omega⟩ ⟨j.1, by omega⟩ ⟨m + (2 * m - i.1 - j.1) % m, by omega⟩
    dsimp only
    have hi := i.2; have hj := j.2
    by_cases hlt : i.1 + j.1 < m
    · have hmod : (2 * m - i.1 - j.1) % m = m - (i.1 + j.1) := by
        have h1 : 2 * m - i.1 - j.1 = m + (m - (i.1 + j.1)) := by omega
        rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
      omega
    · have hge0 : 0 ≤ (2 * m - i.1 - j.1) % m := Nat.zero_le _
      omega
  have hM_le : S0 * S0 + 2 * S0 * S1 ≤
      3 * ((m : ℝ) ^ 2 - 1) + (x idx0 * x idx0 + 2 * x idx0 * x idxm) := by
    have hsplit_zero :
        (∑ i : Fin m, ∑ j : Fin m,
          (x0 i * x0 j + x0 j * x1 ⟨(2 * m - i.1 - j.1) % m, Nat.mod_lt _ hm0⟩ +
            x1 ⟨(2 * m - i.1 - j.1) % m, Nat.mod_lt _ hm0⟩ * x0 i)) ≤
        (∑ i : Fin m, ∑ j : Fin m,
          if (i.1 = 0 ∧ j.1 = 0) then (x idx0 * x idx0 + 2 * x idx0 * x idxm) else (3 : ℝ)) := by
      refine Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => ?_))
      by_cases h00 : i.1 = 0 ∧ j.1 = 0
      · have hi0 : i = ⟨0, hm0⟩ := Fin.ext h00.1
        have hj0 : j = ⟨0, hm0⟩ := Fin.ext h00.2
        subst hi0; subst hj0
        simp only [and_self, ↓reduceIte]
        have hx0i : x0 ⟨0, hm0⟩ = x idx0 := rfl
        have hx1k : x1 ⟨(2 * m - 0 - 0) % m, Nat.mod_lt _ hm0⟩ = x idxm := by
          show x ⟨m + (2 * m - 0 - 0) % m, _⟩ = x ⟨m, _⟩
          congr 1; exact Fin.ext (by simp)
        rw [hx0i, hx1k]; linarith
      · simp only [h00, ↓reduceIte]
        apply hterm i j; tauto
    have hsum_ite :
        (∑ i : Fin m, ∑ j : Fin m,
          if (i.1 = 0 ∧ j.1 = 0) then (x idx0 * x idx0 + 2 * x idx0 * x idxm) else (3 : ℝ)) =
        3 * ((m : ℝ) ^ 2 - 1) + (x idx0 * x idx0 + 2 * x idx0 * x idxm) := by
      have h00_mem : ((⟨0, hm0⟩ : Fin m), (⟨0, hm0⟩ : Fin m)) ∈ (Finset.univ : Finset (Fin m × Fin m)) :=
        Finset.mem_univ _
      rw [← Fintype.sum_prod_type']
      have hite : ∀ p : Fin m × Fin m,
          (if p.1.1 = 0 ∧ p.2.1 = 0 then (x idx0 * x idx0 + 2 * x idx0 * x idxm) else (3 : ℝ)) =
          (3 : ℝ) + if p = (⟨0, hm0⟩, ⟨0, hm0⟩) then (x idx0 * x idx0 + 2 * x idx0 * x idxm - 3) else 0 := by
        intro p
        by_cases hp : p = (⟨0, hm0⟩, ⟨0, hm0⟩)
        · subst hp; simp
        · have hne : ¬ (p.1.1 = 0 ∧ p.2.1 = 0) := by
            intro ⟨h1, h2⟩; apply hp; exact Prod.ext (Fin.ext h1) (Fin.ext h2)
          simp only [hne, hp, ↓reduceIte]; ring
      simp_rw [hite, Finset.sum_add_distrib, Finset.sum_ite_eq']
      simp only [h00_mem, ↓reduceIte, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
        Fintype.card_fin, nsmul_eq_mul]
      push_cast; ring
    linarith
  have hxm_triple : x idxm * x idxm + 2 * x idx0 * x idxm ≤ 3 := by
    have := hx_triple idxm idxm idx0 (by dsimp [idxm, idx0]; omega)
    linarith
  have h4 : S0 * S0 + 2 * S0 * S1 ≤ 3 * (m : ℝ) ^ 2 + (x idx0 ^ 2 - x idxm ^ 2) := by
    nlinarith only [hM_le, hxm_triple]
  have hm_real : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hx0_hi : x idx0 ≤ 11 / 5 := hx_hi idx0
  have hx0_lo : -1 ≤ x idx0 := hx_lo idx0
  have hxm_lo : -1 ≤ x idxm := hx_lo idxm
  have hxm_hi : x idxm ≤ 11 / 5 := hx_hi idxm
  by_cases hS1 : S1 ≤ 0
  · have hS1_sq : S1 ^ 2 ≤ ((1 / 5 : ℝ) * (m : ℝ)) ^ 2 := by nlinarith only [hS1, hS1_ge, hm_real]
    have hx0_sq : x idx0 ^ 2 ≤ (11 / 5 : ℝ) ^ 2 := by nlinarith only [hx0_lo, hx0_hi]
    have h4m2 : (2 * (m : ℝ)) ^ 2 < (S0 + S1) ^ 2 := by nlinarith only [hS_gt, hm_real]
    nlinarith only [h4, hS1_sq, hx0_sq, h4m2, hm_real, sq_nonneg (x idxm)]
  · push Not at hS1
    have hS1_le : S1 ≤ (m : ℝ) * x idxm := by
      calc S1 = ∑ i : Fin m, x1 i := rfl
        _ ≤ ∑ _i : Fin m, x idxm := Finset.sum_le_sum (fun i _ => hx_anti (by show m ≤ m + i.1; omega))
        _ = (m : ℝ) * x idxm := by simp
    have hxm_nonneg : 0 ≤ x idxm := by nlinarith only [hS1, hS1_le, hm_real]
    have hxm_sq_le1 : x idxm ^ 2 ≤ 1 := by
      have := hx_triple idxm idxm idxm (by dsimp [idxm]; omega)
      nlinarith only [this]
    have h4m2 : 4 * (m : ℝ) ^ 2 < (S0 + S1) ^ 2 := by nlinarith only [hS_gt, hm_real]
    have hS1_sq : S1 ^ 2 ≤ (m : ℝ) ^ 2 * x idxm ^ 2 := by nlinarith only [hS1, hS1_le, hxm_nonneg]
    have h5 : 1 + ((m : ℝ) ^ 2 - 1) * (1 - x idxm ^ 2) < x idx0 ^ 2 := by
      nlinarith only [h4, h4m2, hS1_sq]
    have hx0_ge : x idxm ≤ x idx0 := hx_anti (by show 0 ≤ m; omega)
    have hx0_pos : 0 < x idx0 := by nlinarith only [h5, hxm_sq_le1, hm_real, hx0_ge, hxm_nonneg]
    have hprod : x idx0 * x idxm ≤ 1 + (1 - x idxm ^ 2) / 2 := by nlinarith only [hxm_triple]
    have hprod_sq : x idx0 ^ 2 * x idxm ^ 2 ≤ (1 + (1 - x idxm ^ 2) / 2) ^ 2 := by
      have h0 : 0 ≤ x idx0 * x idxm := mul_nonneg (le_of_lt hx0_pos) hxm_nonneg
      nlinarith only [hprod, h0]
    have hxm_small : (4 * (m : ℝ) ^ 2 - 3) * x idxm ^ 2 < 9 := by
      by_cases hxm0 : x idxm = 0
      · rw [hxm0]; norm_num
      · by_cases hxm1 : x idxm ^ 2 = 1
        · have hxm_eq1 : x idxm = 1 := by nlinarith only [hxm1, hxm_nonneg]
          rw [hxm_eq1] at h5 hprod
          nlinarith only [h5, hprod, hx0_pos]
        · have hxm2_pos : 0 < x idxm ^ 2 := sq_pos_of_ne_zero hxm0
          have h1m_pos : 0 < 1 - x idxm ^ 2 := by
            have : x idxm ^ 2 < 1 := lt_of_le_of_ne hxm_sq_le1 hxm1
            linarith
          have hcomb : (1 + ((m : ℝ) ^ 2 - 1) * (1 - x idxm ^ 2)) * x idxm ^ 2 <
              (1 + (1 - x idxm ^ 2) / 2) ^ 2 := by
            have hmul : (1 + ((m : ℝ) ^ 2 - 1) * (1 - x idxm ^ 2)) * x idxm ^ 2 <
                x idx0 ^ 2 * x idxm ^ 2 := mul_lt_mul_of_pos_right h5 hxm2_pos
            linarith only [hmul, hprod_sq]
          have hident : (1 + (1 - x idxm ^ 2) / 2) ^ 2 -
              (1 + ((m : ℝ) ^ 2 - 1) * (1 - x idxm ^ 2)) * x idxm ^ 2 =
              (1 - x idxm ^ 2) * (9 - (4 * (m : ℝ) ^ 2 - 3) * x idxm ^ 2) / 4 := by ring
          have hpos' : 0 < (1 - x idxm ^ 2) * (9 - (4 * (m : ℝ) ^ 2 - 3) * x idxm ^ 2) := by
            linarith only [hcomb, hident]
          nlinarith only [hpos', h1m_pos]
    have hden_pos : 0 < 4 * (m : ℝ) ^ 2 - 3 := by nlinarith only [hm_real]
    have hnum : (4 * (m : ℝ) ^ 2 - 3) * ((11 / 5 : ℝ) ^ 2 - 1) <
        ((m : ℝ) ^ 2 - 1) * (4 * (m : ℝ) ^ 2 - 12) := by
      have hm2 : (9 : ℝ) ≤ (m : ℝ) ^ 2 := by nlinarith only [hm_real]
      nlinarith only [hm2]
    have hmul : 4 * (m : ℝ) ^ 2 - 12 < (4 * (m : ℝ) ^ 2 - 3) * (1 - x idxm ^ 2) := by
      linarith only [hxm_small]
    have h5m : ((m : ℝ) ^ 2 - 1) * ((4 * (m : ℝ) ^ 2 - 3) * (1 - x idxm ^ 2)) <
        (4 * (m : ℝ) ^ 2 - 3) * (x idx0 ^ 2 - 1) := by
      have h5' : ((m : ℝ) ^ 2 - 1) * (1 - x idxm ^ 2) < x idx0 ^ 2 - 1 := by linarith only [h5]
      have hmul' := mul_lt_mul_of_pos_left h5' hden_pos
      linarith only [hmul']
    have hm2_gt1 : 0 < (m : ℝ) ^ 2 - 1 := by nlinarith only [hm_real]
    have hcontra : (11 / 5 : ℝ) ^ 2 < x idx0 ^ 2 := by
      nlinarith only [hnum, hmul, h5m, hden_pos, hm2_gt1]
    nlinarith only [hcontra, hx0_hi, hx0_pos]

set_option maxHeartbeats 800000 in
/-- Shao Lemma 2.2: asymmetric decreasing sequence inequality for even n = 2*m >= 10. -/
lemma lemma_2_2 {m : ℕ} (hm : 5 ≤ m) (a b c : Fin (2 * m) → ℝ)
    (ha0 : ∀ i, 0 ≤ a i) (ha1 : ∀ i, a i ≤ 1) (ha_anti : Antitone a)
    (hb0 : ∀ i, 0 ≤ b i) (hb1 : ∀ i, b i ≤ 1) (hb_anti : Antitone b)
    (hc0 : ∀ i, 0 ≤ c i) (hc1 : ∀ i, c i ≤ 1) (hc_anti : Antitone c)
    (htriple : ∀ i j k : Fin (2 * m), 2 * m ≤ i.1 + j.1 + k.1 →
      a i * b j + b j * c k + c k * a i ≤ (5 / 8 : ℝ) * (a i + b j + c k)) :
    let A := (∑ i : Fin (2 * m), a i) / (2 * m : ℝ)
    let B := (∑ i : Fin (2 * m), b i) / (2 * m : ℝ)
    let C := (∑ i : Fin (2 * m), c i) / (2 * m : ℝ)
    A * B + B * C + C * A ≤ (5 / 8 : ℝ) * (A + B + C) := by
  intro A B C
  have hm0 : 0 < m := by omega
  have hm_real : (5 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  let x : Fin (2 * m) → ℝ := fun i => (16 / 5 : ℝ) * a i - 1
  let y : Fin (2 * m) → ℝ := fun i => (16 / 5 : ℝ) * b i - 1
  let z : Fin (2 * m) → ℝ := fun i => (16 / 5 : ℝ) * c i - 1
  have hx_lo : ∀ i, (-1 : ℝ) ≤ x i := fun i => by dsimp [x]; linarith [ha0 i]
  have hx_hi : ∀ i, x i ≤ (11 / 5 : ℝ) := fun i => by dsimp [x]; linarith [ha1 i]
  have hx_anti : Antitone x := fun i j hij => by dsimp [x]; linarith [ha_anti hij]
  have hy_lo : ∀ i, (-1 : ℝ) ≤ y i := fun i => by dsimp [y]; linarith [hb0 i]
  have hy_hi : ∀ i, y i ≤ (11 / 5 : ℝ) := fun i => by dsimp [y]; linarith [hb1 i]
  have hy_anti : Antitone y := fun i j hij => by dsimp [y]; linarith [hb_anti hij]
  have hz_lo : ∀ i, (-1 : ℝ) ≤ z i := fun i => by dsimp [z]; linarith [hc0 i]
  have hz_hi : ∀ i, z i ≤ (11 / 5 : ℝ) := fun i => by dsimp [z]; linarith [hc1 i]
  have hz_anti : Antitone z := fun i j hij => by dsimp [z]; linarith [hc_anti hij]
  have hxyz : ∀ i j k : Fin (2 * m), 2 * m ≤ i.1 + j.1 + k.1 →
      x i * y j + y j * z k + z k * x i ≤ 3 := by
    intro i j k hijk
    have h := htriple i j k hijk
    dsimp [x, y, z]
    nlinarith only [h]
  set X : ℝ := (∑ i : Fin (2 * m), x i) / (2 * m : ℝ) with hX_def
  set Y : ℝ := (∑ i : Fin (2 * m), y i) / (2 * m : ℝ) with hY_def
  set Z : ℝ := (∑ i : Fin (2 * m), z i) / (2 * m : ℝ) with hZ_def
  have h2m_ne : (2 * (m : ℝ)) ≠ 0 := by positivity
  have hX : X = (16 / 5 : ℝ) * A - 1 := by
    rw [hX_def]; dsimp [A, x]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    push_cast; field_simp
  have hY : Y = (16 / 5 : ℝ) * B - 1 := by
    rw [hY_def]; dsimp [B, y]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    push_cast; field_simp
  have hZ : Z = (16 / 5 : ℝ) * C - 1 := by
    rw [hZ_def]; dsimp [C, z]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    push_cast; field_simp
  suffices hXYZ : X * Y + Y * Z + Z * X ≤ 3 by
    rw [hX, hY, hZ] at hXYZ
    nlinarith only [hXYZ]
  let x0 : Fin m → ℝ := fun i => x ⟨i.1, by omega⟩
  let x1 : Fin m → ℝ := fun i => x ⟨m + i.1, by omega⟩
  let y0 : Fin m → ℝ := fun i => y ⟨i.1, by omega⟩
  let y1 : Fin m → ℝ := fun i => y ⟨m + i.1, by omega⟩
  let z0 : Fin m → ℝ := fun i => z ⟨i.1, by omega⟩
  let z1 : Fin m → ℝ := fun i => z ⟨m + i.1, by omega⟩
  set X0 : ℝ := ∑ i : Fin m, x0 i
  set X1 : ℝ := ∑ i : Fin m, x1 i
  set Y0 : ℝ := ∑ i : Fin m, y0 i
  set Y1 : ℝ := ∑ i : Fin m, y1 i
  set Z0 : ℝ := ∑ i : Fin m, z0 i
  set Z1 : ℝ := ∑ i : Fin m, z1 i
  have hsplit : ∀ f : Fin (2 * m) → ℝ,
      (∑ i : Fin (2 * m), f i) =
      (∑ i : Fin m, f ⟨i.1, by omega⟩) + (∑ i : Fin m, f ⟨m + i.1, by omega⟩) := by
    intro f
    have heq : (∑ i : Fin (2 * m), f i) = ∑ i : Fin (m + m), f ⟨i.1, by omega⟩ :=
      Fintype.sum_equiv (finCongr (by omega)) _ _ (fun _ => rfl)
    rw [heq, Fin.sum_univ_add]; rfl
  have hX01 : X0 + X1 = (2 * m : ℝ) * X := by
    rw [hX_def, mul_div_cancel₀ _ h2m_ne, hsplit x]
  have hY01 : Y0 + Y1 = (2 * m : ℝ) * Y := by
    rw [hY_def, mul_div_cancel₀ _ h2m_ne, hsplit y]
  have hZ01 : Z0 + Z1 = (2 * m : ℝ) * Z := by
    rw [hZ_def, mul_div_cancel₀ _ h2m_ne, hsplit z]
  let idx0 : Fin (2 * m) := ⟨0, by omega⟩
  let idxm : Fin (2 * m) := ⟨m, by omega⟩
  have hM_bound : ∀ (p q r : Fin m → ℝ) (offP offQ offR : ℕ)
      (hoffP : offP = 0 ∨ offP = m) (hoffQ : offQ = 0 ∨ offQ = m) (hoffR : offR = 0 ∨ offR = m)
      (hsum_off : m ≤ offP + offQ + offR)
      (hp : ∀ i : Fin m, p i = x ⟨offP + i.1, by omega⟩)
      (hq : ∀ j : Fin m, q j = y ⟨offQ + j.1, by omega⟩)
      (hr : ∀ k : Fin m, r k = z ⟨offR + k.1, by omega⟩),
      (∑ i : Fin m, p i) * (∑ j : Fin m, q j) +
      (∑ j : Fin m, q j) * (∑ k : Fin m, r k) +
      (∑ k : Fin m, r k) * (∑ i : Fin m, p i) ≤
      3 * ((m : ℝ) ^ 2 - 1) +
      (p ⟨0, hm0⟩ * q ⟨0, hm0⟩ + q ⟨0, hm0⟩ * r ⟨0, hm0⟩ + r ⟨0, hm0⟩ * p ⟨0, hm0⟩) := by
    intro p q r offP offQ offR hoffP hoffQ hoffR hsum_off hp hq hr
    rw [← sum_mod_triple hm0 p q r]
    have hle : (∑ i : Fin m, ∑ j : Fin m,
        (p i * q j + q j * r ⟨(2 * m - i.1 - j.1) % m, Nat.mod_lt _ hm0⟩ +
          r ⟨(2 * m - i.1 - j.1) % m, Nat.mod_lt _ hm0⟩ * p i)) ≤
        (∑ i : Fin m, ∑ j : Fin m,
          if (i.1 = 0 ∧ j.1 = 0) then
            (p ⟨0, hm0⟩ * q ⟨0, hm0⟩ + q ⟨0, hm0⟩ * r ⟨0, hm0⟩ + r ⟨0, hm0⟩ * p ⟨0, hm0⟩)
          else (3 : ℝ)) := by
      refine Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => ?_))
      by_cases h00 : i.1 = 0 ∧ j.1 = 0
      · have hi0 : i = ⟨0, hm0⟩ := Fin.ext h00.1
        have hj0 : j = ⟨0, hm0⟩ := Fin.ext h00.2
        subst hi0; subst hj0
        simp only [and_self, ↓reduceIte]
        have hmod0 : (⟨(2 * m - 0 - 0) % m, Nat.mod_lt _ hm0⟩ : Fin m) = ⟨0, hm0⟩ := by
          ext; simp
        rw [hmod0]
      · simp only [h00, ↓reduceIte, hp, hq, hr]
        apply hxyz
        dsimp only
        have hi := i.2; have hj := j.2
        by_cases hlt : i.1 + j.1 < m
        · have hmod : (2 * m - i.1 - j.1) % m = m - (i.1 + j.1) := by
            have h1 : 2 * m - i.1 - j.1 = m + (m - (i.1 + j.1)) := by omega
            rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
          omega
        · have hge0 : 0 ≤ (2 * m - i.1 - j.1) % m := Nat.zero_le _
          omega
    have h00_mem : ((⟨0, hm0⟩ : Fin m), (⟨0, hm0⟩ : Fin m)) ∈ (Finset.univ : Finset (Fin m × Fin m)) :=
      Finset.mem_univ _
    have hsum_ite :
        (∑ i : Fin m, ∑ j : Fin m,
          if (i.1 = 0 ∧ j.1 = 0) then
            (p ⟨0, hm0⟩ * q ⟨0, hm0⟩ + q ⟨0, hm0⟩ * r ⟨0, hm0⟩ + r ⟨0, hm0⟩ * p ⟨0, hm0⟩)
          else (3 : ℝ)) =
        3 * ((m : ℝ) ^ 2 - 1) +
        (p ⟨0, hm0⟩ * q ⟨0, hm0⟩ + q ⟨0, hm0⟩ * r ⟨0, hm0⟩ + r ⟨0, hm0⟩ * p ⟨0, hm0⟩) := by
      rw [← Fintype.sum_prod_type']
      set c0 := p ⟨0, hm0⟩ * q ⟨0, hm0⟩ + q ⟨0, hm0⟩ * r ⟨0, hm0⟩ + r ⟨0, hm0⟩ * p ⟨0, hm0⟩
      have hite : ∀ u : Fin m × Fin m,
          (if u.1.1 = 0 ∧ u.2.1 = 0 then c0 else (3 : ℝ)) =
          (3 : ℝ) + if u = (⟨0, hm0⟩, ⟨0, hm0⟩) then (c0 - 3) else 0 := by
        intro u
        by_cases hu : u = (⟨0, hm0⟩, ⟨0, hm0⟩)
        · subst hu; simp
        · have hne : ¬ (u.1.1 = 0 ∧ u.2.1 = 0) := by
            intro ⟨h1, h2⟩; apply hu; exact Prod.ext (Fin.ext h1) (Fin.ext h2)
          simp only [hne, hu, ↓reduceIte]; ring
      simp_rw [hite, Finset.sum_add_distrib, Finset.sum_ite_eq']
      simp only [h00_mem, ↓reduceIte, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
        Fintype.card_fin, nsmul_eq_mul]
      push_cast; ring
    linarith only [hle, hsum_ite]
  have hI1 := hM_bound x0 y0 z1 0 0 m (Or.inl rfl) (Or.inl rfl) (Or.inr rfl) (by omega)
    (fun i => by show x ⟨i.1, _⟩ = x ⟨0 + i.1, _⟩; congr 1; ext; simp)
    (fun j => by show y ⟨j.1, _⟩ = y ⟨0 + j.1, _⟩; congr 1; ext; simp)
    (fun _ => rfl)
  have hI2 := hM_bound x0 y1 z0 0 m 0 (Or.inl rfl) (Or.inr rfl) (Or.inl rfl) (by omega)
    (fun i => by show x ⟨i.1, _⟩ = x ⟨0 + i.1, _⟩; congr 1; ext; simp)
    (fun _ => rfl)
    (fun k => by show z ⟨k.1, _⟩ = z ⟨0 + k.1, _⟩; congr 1; ext; simp)
  have hI3 := hM_bound x1 y0 z0 m 0 0 (Or.inr rfl) (Or.inl rfl) (Or.inl rfl) (by omega)
    (fun _ => rfl)
    (fun j => by show y ⟨j.1, _⟩ = y ⟨0 + j.1, _⟩; congr 1; ext; simp)
    (fun k => by show z ⟨k.1, _⟩ = z ⟨0 + k.1, _⟩; congr 1; ext; simp)
  have hI4 := hM_bound x1 y1 z1 m m m (Or.inr rfl) (Or.inr rfl) (Or.inr rfl) (by omega)
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
  set a0 := x idx0
  set am := x idxm
  set b0 := y idx0
  set bm := y idxm
  set c0 := z idx0
  set cm := z idxm
  have hx00 : x0 ⟨0, hm0⟩ = a0 := rfl
  have hx10 : x1 ⟨0, hm0⟩ = am := by show x ⟨m + 0, _⟩ = x ⟨m, _⟩; congr 1
  have hy00 : y0 ⟨0, hm0⟩ = b0 := rfl
  have hy10 : y1 ⟨0, hm0⟩ = bm := by show y ⟨m + 0, _⟩ = y ⟨m, _⟩; congr 1
  have hz00 : z0 ⟨0, hm0⟩ = c0 := rfl
  have hz10 : z1 ⟨0, hm0⟩ = cm := by show z ⟨m + 0, _⟩ = z ⟨m, _⟩; congr 1
  rw [hx00, hy00, hz10] at hI1
  rw [hx00, hy10, hz00] at hI2
  rw [hx10, hy00, hz00] at hI3
  rw [hx10, hy10, hz10] at hI4
  set U : ℝ := (a0 + am) * (b0 + bm) + (b0 + bm) * (c0 + cm) + (c0 + cm) * (a0 + am)
  set V : ℝ := X1 * Y1 + Y1 * Z1 + Z1 * X1
  set W : ℝ := am * bm + bm * cm + cm * am
  suffices h7 : U + V - W ≤ 3 * (m : ℝ) ^ 2 + 9 by
    have h4m2 : (2 * (m : ℝ)) ^ 2 * (X * Y + Y * Z + Z * X) =
        (X0 + X1) * (Y0 + Y1) + (Y0 + Y1) * (Z0 + Z1) + (Z0 + Z1) * (X0 + X1) := by
      rw [hX01, hY01, hZ01]; ring
    have hring : (X0 + X1) * (Y0 + Y1) + (Y0 + Y1) * (Z0 + Z1) + (Z0 + Z1) * (X0 + X1) -
        ((X0 * Y0 + Y0 * Z1 + Z1 * X0) + (X0 * Y1 + Y1 * Z0 + Z0 * X0) +
         (X1 * Y0 + Y0 * Z0 + Z0 * X1) + V) = 0 := by dsimp [V]; ring
    have hUring : (a0 * b0 + b0 * cm + cm * a0) + (a0 * bm + bm * c0 + c0 * a0) +
        (am * b0 + b0 * c0 + c0 * am) = U - W := by dsimp [U, W]; ring
    have hle : (2 * (m : ℝ)) ^ 2 * (X * Y + Y * Z + Z * X) ≤ 12 * (m : ℝ) ^ 2 := by
      linarith only [h4m2, hring, hUring, hI1, hI2, hI3, h7]
    have hm2_pos : (0 : ℝ) < (2 * (m : ℝ)) ^ 2 := by positivity
    nlinarith only [hle, hm2_pos]
  have h8 : V - W ≤ 3 * ((m : ℝ) ^ 2 - 1) := by linarith only [hI4]
  have ha0_lo : -1 ≤ a0 := hx_lo idx0
  have ha0_hi : a0 ≤ 11 / 5 := hx_hi idx0
  have ham_lo : -1 ≤ am := hx_lo idxm
  have ham_hi : am ≤ 11 / 5 := hx_hi idxm
  have hb0_lo : -1 ≤ b0 := hy_lo idx0
  have hb0_hi : b0 ≤ 11 / 5 := hy_hi idx0
  have hbm_lo : -1 ≤ bm := hy_lo idxm
  have hbm_hi : bm ≤ 11 / 5 := hy_hi idxm
  have hc0_lo : -1 ≤ c0 := hz_lo idx0
  have hc0_hi : c0 ≤ 11 / 5 := hz_hi idx0
  have hcm_lo : -1 ≤ cm := hz_lo idxm
  have hcm_hi : cm ≤ 11 / 5 := hz_hi idxm
  have ham_le_a0 : am ≤ a0 := hx_anti (by show 0 ≤ m; omega)
  have hbm_le_b0 : bm ≤ b0 := hy_anti (by show 0 ≤ m; omega)
  have hcm_le_c0 : cm ≤ c0 := hz_anti (by show 0 ≤ m; omega)
  set r : ℝ := a0 + am
  set s : ℝ := b0 + bm
  set t : ℝ := c0 + cm
  have hr_lo : -2 ≤ r := by linarith only [ha0_lo, ham_lo]
  have hs_lo : -2 ≤ s := by linarith only [hb0_lo, hbm_lo]
  have ht_lo : -2 ≤ t := by linarith only [hc0_lo, hcm_lo]
  have hr_hi : r ≤ 22 / 5 := by linarith only [ha0_hi, ham_hi]
  have hs_hi : s ≤ 22 / 5 := by linarith only [hb0_hi, hbm_hi]
  have ht_hi : t ≤ 22 / 5 := by linarith only [hc0_hi, hcm_hi]
  have hU_rst : U = r * s + s * t + t * r := rfl
  by_cases hrs : r + s < 0
  · have hU12 : U ≤ 12 := by
      have h1 : (r + s) * t ≤ (r + s) * (-2) := by nlinarith only [hrs, ht_lo]
      have h2 : (r - 2) * (s - 2) ≤ 16 := by nlinarith only [hr_lo, hs_lo, hrs]
      linarith only [hU_rst, h1, h2]
    linarith only [h8, hU12]
  by_cases hst : s + t < 0
  · have hU12 : U ≤ 12 := by
      have h1 : (s + t) * r ≤ (s + t) * (-2) := by nlinarith only [hst, hr_lo]
      have h2 : (s - 2) * (t - 2) ≤ 16 := by nlinarith only [hs_lo, ht_lo, hst]
      linarith only [hU_rst, h1, h2]
    linarith only [h8, hU12]
  by_cases htr : t + r < 0
  · have hU12 : U ≤ 12 := by
      have h1 : (t + r) * s ≤ (t + r) * (-2) := by nlinarith only [htr, hs_lo]
      have h2 : (t - 2) * (r - 2) ≤ 16 := by nlinarith only [ht_lo, hr_lo, htr]
      linarith only [hU_rst, h1, h2]
    linarith only [h8, hU12]
  push Not at hrs hst htr
  have hX1_hi : X1 ≤ (m : ℝ) * am := by
    calc X1 = ∑ i : Fin m, x1 i := rfl
      _ ≤ ∑ _i : Fin m, am := Finset.sum_le_sum (fun i _ => hx_anti (by show m ≤ m + i.1; omega))
      _ = (m : ℝ) * am := by simp
  have hY1_hi : Y1 ≤ (m : ℝ) * bm := by
    calc Y1 = ∑ i : Fin m, y1 i := rfl
      _ ≤ ∑ _i : Fin m, bm := Finset.sum_le_sum (fun i _ => hy_anti (by show m ≤ m + i.1; omega))
      _ = (m : ℝ) * bm := by simp
  have hZ1_hi : Z1 ≤ (m : ℝ) * cm := by
    calc Z1 = ∑ i : Fin m, z1 i := rfl
      _ ≤ ∑ _i : Fin m, cm := Finset.sum_le_sum (fun i _ => hz_anti (by show m ≤ m + i.1; omega))
      _ = (m : ℝ) * cm := by simp
  have hX1_lo : am - ((m : ℝ) - 1) ≤ X1 := by
    have hsplit0 : X1 = am + ∑ i ∈ Finset.univ.erase (⟨0, hm0⟩ : Fin m), x1 i := by
      rw [← hx10]; exact (Finset.add_sum_erase _ _ (Finset.mem_univ _)).symm
    have hrest : -((m : ℝ) - 1) ≤ ∑ i ∈ Finset.univ.erase (⟨0, hm0⟩ : Fin m), x1 i := by
      calc -((m : ℝ) - 1) = ∑ _i ∈ Finset.univ.erase (⟨0, hm0⟩ : Fin m), (-1 : ℝ) := by
            rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
                Fintype.card_fin, nsmul_eq_mul]
            have : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
              rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
            rw [this]; ring
        _ ≤ ∑ i ∈ Finset.univ.erase (⟨0, hm0⟩ : Fin m), x1 i :=
            Finset.sum_le_sum (fun i _ => hx_lo _)
    linarith only [hsplit0, hrest]
  have hY1_lo : bm - ((m : ℝ) - 1) ≤ Y1 := by
    have hsplit0 : Y1 = bm + ∑ i ∈ Finset.univ.erase (⟨0, hm0⟩ : Fin m), y1 i := by
      rw [← hy10]; exact (Finset.add_sum_erase _ _ (Finset.mem_univ _)).symm
    have hrest : -((m : ℝ) - 1) ≤ ∑ i ∈ Finset.univ.erase (⟨0, hm0⟩ : Fin m), y1 i := by
      calc -((m : ℝ) - 1) = ∑ _i ∈ Finset.univ.erase (⟨0, hm0⟩ : Fin m), (-1 : ℝ) := by
            rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
                Fintype.card_fin, nsmul_eq_mul]
            have : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
              rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
            rw [this]; ring
        _ ≤ ∑ i ∈ Finset.univ.erase (⟨0, hm0⟩ : Fin m), y1 i :=
            Finset.sum_le_sum (fun i _ => hy_lo _)
    linarith only [hsplit0, hrest]
  have hZ1_lo : cm - ((m : ℝ) - 1) ≤ Z1 := by
    have hsplit0 : Z1 = cm + ∑ i ∈ Finset.univ.erase (⟨0, hm0⟩ : Fin m), z1 i := by
      rw [← hz10]; exact (Finset.add_sum_erase _ _ (Finset.mem_univ _)).symm
    have hrest : -((m : ℝ) - 1) ≤ ∑ i ∈ Finset.univ.erase (⟨0, hm0⟩ : Fin m), z1 i := by
      calc -((m : ℝ) - 1) = ∑ _i ∈ Finset.univ.erase (⟨0, hm0⟩ : Fin m), (-1 : ℝ) := by
            rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
                Fintype.card_fin, nsmul_eq_mul]
            have : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
              rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
            rw [this]; ring
        _ ≤ ∑ i ∈ Finset.univ.erase (⟨0, hm0⟩ : Fin m), z1 i :=
            Finset.sum_le_sum (fun i _ => hz_lo _)
    linarith only [hsplit0, hrest]
  have hX1_ge_negm : -(m : ℝ) ≤ X1 := by linarith only [hX1_lo, ham_lo]
  have hY1_ge_negm : -(m : ℝ) ≤ Y1 := by linarith only [hY1_lo, hbm_lo]
  have hZ1_ge_negm : -(m : ℝ) ≤ Z1 := by linarith only [hZ1_lo, hcm_lo]
  have hUW_triv : U - W ≤ 9 * (11 / 5 : ℝ) ^ 2 := by
    have h1 : a0 * b0 ≤ (11 / 5) ^ 2 := by nlinarith only [ha0_lo, ha0_hi, hb0_lo, hb0_hi]
    have h2 : a0 * bm ≤ (11 / 5) ^ 2 := by nlinarith only [ha0_lo, ha0_hi, hbm_lo, hbm_hi]
    have h3 : am * b0 ≤ (11 / 5) ^ 2 := by nlinarith only [ham_lo, ham_hi, hb0_lo, hb0_hi]
    have h4 : b0 * c0 ≤ (11 / 5) ^ 2 := by nlinarith only [hb0_lo, hb0_hi, hc0_lo, hc0_hi]
    have h5 : b0 * cm ≤ (11 / 5) ^ 2 := by nlinarith only [hb0_lo, hb0_hi, hcm_lo, hcm_hi]
    have h6 : bm * c0 ≤ (11 / 5) ^ 2 := by nlinarith only [hbm_lo, hbm_hi, hc0_lo, hc0_hi]
    have h7' : c0 * a0 ≤ (11 / 5) ^ 2 := by nlinarith only [hc0_lo, hc0_hi, ha0_lo, ha0_hi]
    have h8' : c0 * am ≤ (11 / 5) ^ 2 := by nlinarith only [hc0_lo, hc0_hi, ham_lo, ham_hi]
    have h9 : cm * a0 ≤ (11 / 5) ^ 2 := by nlinarith only [hcm_lo, hcm_hi, ha0_lo, ha0_hi]
    have hdiff : U - W = a0 * b0 + a0 * bm + am * b0 + b0 * c0 + b0 * cm + bm * c0 +
        c0 * a0 + c0 * am + cm * a0 := by dsimp [U, W]; ring
    linarith only [h1, h2, h3, h4, h5, h6, h7', h8', h9, hdiff]
  by_cases hcase1 : X1 < 0 ∧ Y1 < 0 ∧ Z1 < 0
  · rcases hcase1 with ⟨hX1n, hY1n, hZ1n⟩
    have hV_le : V ≤ 3 * ((m : ℝ) - 1) ^ 2 - 2 * ((m : ℝ) - 1) * (am + bm + cm) + W := by
      have h1 : X1 * Y1 ≤ (am - ((m : ℝ) - 1)) * (bm - ((m : ℝ) - 1)) := by
        nlinarith only [hX1n, hY1n, hX1_lo, hY1_lo]
      have h2 : Y1 * Z1 ≤ (bm - ((m : ℝ) - 1)) * (cm - ((m : ℝ) - 1)) := by
        nlinarith only [hY1n, hZ1n, hY1_lo, hZ1_lo]
      have h3 : Z1 * X1 ≤ (cm - ((m : ℝ) - 1)) * (am - ((m : ℝ) - 1)) := by
        nlinarith only [hZ1n, hX1n, hZ1_lo, hX1_lo]
      have hring : (am - ((m : ℝ) - 1)) * (bm - ((m : ℝ) - 1)) +
          (bm - ((m : ℝ) - 1)) * (cm - ((m : ℝ) - 1)) +
          (cm - ((m : ℝ) - 1)) * (am - ((m : ℝ) - 1)) =
          3 * ((m : ℝ) - 1) ^ 2 - 2 * ((m : ℝ) - 1) * (am + bm + cm) + W := by dsimp [W]; ring
      dsimp [V]; linarith only [h1, h2, h3, hring]
    have hU_le : U ≤ (11 / 5 + am) * (11 / 5 + bm) + (11 / 5 + bm) * (11 / 5 + cm) +
        (11 / 5 + cm) * (11 / 5 + am) := by
      have hr' : r ≤ 11 / 5 + am := by linarith only [ha0_hi]
      have hs' : s ≤ 11 / 5 + bm := by linarith only [hb0_hi]
      have ht' : t ≤ 11 / 5 + cm := by linarith only [hc0_hi]
      have hstep1 : r * s + s * t + t * r ≤ (11 / 5 + am) * s + s * t + t * (11 / 5 + am) := by
        nlinarith only [hr', hst]
      have hstep2 : (11 / 5 + am) * s + s * t + t * (11 / 5 + am) ≤
          (11 / 5 + am) * (11 / 5 + bm) + (11 / 5 + bm) * t + t * (11 / 5 + am) := by
        have hpos : 0 ≤ (11 / 5 + am) + t := by linarith only [hr', htr]
        nlinarith only [hs', hpos]
      have hstep3 : (11 / 5 + am) * (11 / 5 + bm) + (11 / 5 + bm) * t + t * (11 / 5 + am) ≤
          (11 / 5 + am) * (11 / 5 + bm) + (11 / 5 + bm) * (11 / 5 + cm) +
          (11 / 5 + cm) * (11 / 5 + am) := by
        have hpos : 0 ≤ (11 / 5 + am) + (11 / 5 + bm) := by linarith only [hr', hs', hrs]
        nlinarith only [ht', hpos]
      linarith only [hU_rst, hstep1, hstep2, hstep3]
    have hpa : am - (m : ℝ) + 16 / 5 ≤ (m : ℝ) - 11 / 5 := by linarith only [ham_hi, hm_real]
    have hpb : bm - (m : ℝ) + 16 / 5 ≤ (m : ℝ) - 11 / 5 := by linarith only [hbm_hi, hm_real]
    have hpc : cm - (m : ℝ) + 16 / 5 ≤ (m : ℝ) - 11 / 5 := by linarith only [hcm_hi, hm_real]
    have hpa' : -((m : ℝ) - 11 / 5) ≤ am - (m : ℝ) + 16 / 5 := by linarith only [ham_lo]
    have hpb' : -((m : ℝ) - 11 / 5) ≤ bm - (m : ℝ) + 16 / 5 := by linarith only [hbm_lo]
    have hpc' : -((m : ℝ) - 11 / 5) ≤ cm - (m : ℝ) + 16 / 5 := by linarith only [hcm_lo]
    have hpa_sq : (am - (m : ℝ) + 16 / 5) ^ 2 ≤ ((m : ℝ) - 11 / 5) ^ 2 := by nlinarith only [hpa, hpa']
    have hpb_sq : (bm - (m : ℝ) + 16 / 5) ^ 2 ≤ ((m : ℝ) - 11 / 5) ^ 2 := by nlinarith only [hpb, hpb']
    have hpc_sq : (cm - (m : ℝ) + 16 / 5) ^ 2 ≤ ((m : ℝ) - 11 / 5) ^ 2 := by nlinarith only [hpc, hpc']
    have hab : (am - (m : ℝ) + 16 / 5) * (bm - (m : ℝ) + 16 / 5) ≤ (-(m : ℝ) + 11 / 5) ^ 2 := by
      nlinarith only [hpa_sq, hpb_sq, sq_nonneg ((am - (m : ℝ) + 16 / 5) - (bm - (m : ℝ) + 16 / 5))]
    have hbc : (bm - (m : ℝ) + 16 / 5) * (cm - (m : ℝ) + 16 / 5) ≤ (-(m : ℝ) + 11 / 5) ^ 2 := by
      nlinarith only [hpb_sq, hpc_sq, sq_nonneg ((bm - (m : ℝ) + 16 / 5) - (cm - (m : ℝ) + 16 / 5))]
    have hca : (cm - (m : ℝ) + 16 / 5) * (am - (m : ℝ) + 16 / 5) ≤ (-(m : ℝ) + 11 / 5) ^ 2 := by
      nlinarith only [hpc_sq, hpa_sq, sq_nonneg ((cm - (m : ℝ) + 16 / 5) - (am - (m : ℝ) + 16 / 5))]
    have hident :
        ((11 / 5 + am) * (11 / 5 + bm) + (11 / 5 + bm) * (11 / 5 + cm) +
          (11 / 5 + cm) * (11 / 5 + am)) +
        (3 * ((m : ℝ) - 1) ^ 2 - 2 * ((m : ℝ) - 1) * (am + bm + cm)) =
        3 * ((m : ℝ) - 1) ^ 2 - 3 * ((m : ℝ) - 16 / 5) ^ 2 + 3 * (11 / 5 : ℝ) ^ 2 +
        (am - (m : ℝ) + 16 / 5) * (bm - (m : ℝ) + 16 / 5) +
        (bm - (m : ℝ) + 16 / 5) * (cm - (m : ℝ) + 16 / 5) +
        (cm - (m : ℝ) + 16 / 5) * (am - (m : ℝ) + 16 / 5) := by ring
    linarith only [hU_le, hV_le, hab, hbc, hca, hident]
  by_cases hsum_neg : X1 + Y1 < 0 ∨ Y1 + Z1 < 0 ∨ Z1 + X1 < 0
  · have hV_m2 : V ≤ (m : ℝ) ^ 2 := by
      rcases hsum_neg with hXY | hYZ | hZX
      · by_cases hZ1n : Z1 < 0
        · by_cases hX1n : X1 < 0
          · have hY1p : 0 ≤ Y1 := not_lt.1 (fun h => hcase1 ⟨hX1n, h, hZ1n⟩)
            have h1 : X1 * Y1 ≤ 0 := by nlinarith only [hX1n, hY1p]
            have h2 : (X1 + Y1) * Z1 ≤ (m : ℝ) ^ 2 := by nlinarith only [hXY, hZ1n, hX1_ge_negm, hY1p, hZ1_ge_negm]
            have : V = (X1 + Y1) * Z1 + X1 * Y1 := by dsimp [V]; ring
            linarith only [this, h1, h2]
          · have hX1p : 0 ≤ X1 := by linarith only [hX1n]
            have hY1n : Y1 < 0 := by linarith only [hXY, hX1p]
            have h1 : X1 * Y1 ≤ 0 := by nlinarith only [hX1p, hY1n]
            have h2 : (X1 + Y1) * Z1 ≤ (m : ℝ) ^ 2 := by nlinarith only [hXY, hZ1n, hY1_ge_negm, hX1p, hZ1_ge_negm]
            have : V = (X1 + Y1) * Z1 + X1 * Y1 := by dsimp [V]; ring
            linarith only [this, h1, h2]
        · have hZ1p : 0 ≤ Z1 := by linarith only [hZ1n]
          have h1 : (X1 + Y1) * Z1 ≤ 0 := by nlinarith only [hXY, hZ1p]
          have h2 : X1 * Y1 ≤ (m : ℝ) ^ 2 := by
            by_cases hX1n : X1 < 0
            · by_cases hY1n : Y1 < 0
              · nlinarith only [hX1n, hY1n, hX1_ge_negm, hY1_ge_negm]
              · nlinarith only [hX1n, hY1n]
            · nlinarith only [hX1n, hXY]
          have : V = (X1 + Y1) * Z1 + X1 * Y1 := by dsimp [V]; ring
          linarith only [this, h1, h2]
      · by_cases hX1n : X1 < 0
        · by_cases hY1n : Y1 < 0
          · have hZ1p : 0 ≤ Z1 := not_lt.1 (fun h => hcase1 ⟨hX1n, hY1n, h⟩)
            have h1 : Y1 * Z1 ≤ 0 := by nlinarith only [hY1n, hZ1p]
            have h2 : (Y1 + Z1) * X1 ≤ (m : ℝ) ^ 2 := by nlinarith only [hYZ, hX1n, hY1_ge_negm, hZ1p, hX1_ge_negm]
            have : V = (Y1 + Z1) * X1 + Y1 * Z1 := by dsimp [V]; ring
            linarith only [this, h1, h2]
          · have hY1p : 0 ≤ Y1 := by linarith only [hY1n]
            have hZ1n : Z1 < 0 := by linarith only [hYZ, hY1p]
            have h1 : Y1 * Z1 ≤ 0 := by nlinarith only [hY1p, hZ1n]
            have h2 : (Y1 + Z1) * X1 ≤ (m : ℝ) ^ 2 := by nlinarith only [hYZ, hX1n, hZ1_ge_negm, hY1p, hX1_ge_negm]
            have : V = (Y1 + Z1) * X1 + Y1 * Z1 := by dsimp [V]; ring
            linarith only [this, h1, h2]
        · have hX1p : 0 ≤ X1 := by linarith only [hX1n]
          have h1 : (Y1 + Z1) * X1 ≤ 0 := by nlinarith only [hYZ, hX1p]
          have h2 : Y1 * Z1 ≤ (m : ℝ) ^ 2 := by
            by_cases hY1n : Y1 < 0
            · by_cases hZ1n : Z1 < 0
              · nlinarith only [hY1n, hZ1n, hY1_ge_negm, hZ1_ge_negm]
              · nlinarith only [hY1n, hZ1n]
            · nlinarith only [hY1n, hYZ]
          have : V = (Y1 + Z1) * X1 + Y1 * Z1 := by dsimp [V]; ring
          linarith only [this, h1, h2]
      · by_cases hY1n : Y1 < 0
        · by_cases hZ1n : Z1 < 0
          · have hX1p : 0 ≤ X1 := not_lt.1 (fun h => hcase1 ⟨h, hY1n, hZ1n⟩)
            have h1 : Z1 * X1 ≤ 0 := by nlinarith only [hZ1n, hX1p]
            have h2 : (Z1 + X1) * Y1 ≤ (m : ℝ) ^ 2 := by nlinarith only [hZX, hY1n, hZ1_ge_negm, hX1p, hY1_ge_negm]
            have : V = (Z1 + X1) * Y1 + Z1 * X1 := by dsimp [V]; ring
            linarith only [this, h1, h2]
          · have hZ1p : 0 ≤ Z1 := by linarith only [hZ1n]
            have hX1n : X1 < 0 := by linarith only [hZX, hZ1p]
            have h1 : Z1 * X1 ≤ 0 := by nlinarith only [hZ1p, hX1n]
            have h2 : (Z1 + X1) * Y1 ≤ (m : ℝ) ^ 2 := by nlinarith only [hZX, hY1n, hX1_ge_negm, hZ1p, hY1_ge_negm]
            have : V = (Z1 + X1) * Y1 + Z1 * X1 := by dsimp [V]; ring
            linarith only [this, h1, h2]
        · have hY1p : 0 ≤ Y1 := by linarith only [hY1n]
          have h1 : (Z1 + X1) * Y1 ≤ 0 := by nlinarith only [hZX, hY1p]
          have h2 : Z1 * X1 ≤ (m : ℝ) ^ 2 := by
            by_cases hZ1n : Z1 < 0
            · by_cases hX1n : X1 < 0
              · nlinarith only [hZ1n, hX1n, hZ1_ge_negm, hX1_ge_negm]
              · nlinarith only [hZ1n, hX1n]
            · nlinarith only [hZ1n, hZX]
          have : V = (Z1 + X1) * Y1 + Z1 * X1 := by dsimp [V]; ring
          linarith only [this, h1, h2]
    nlinarith only [hV_m2, hUW_triv, hm_real]
  push Not at hsum_neg
  rcases hsum_neg with ⟨hXY1, hYZ1, hZX1⟩
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have habm : 0 ≤ am + bm := by nlinarith only [hXY1, hX1_hi, hY1_hi, hm_pos]
  have hbcm : 0 ≤ bm + cm := by nlinarith only [hYZ1, hY1_hi, hZ1_hi, hm_pos]
  have hcam : 0 ≤ cm + am := by nlinarith only [hZX1, hZ1_hi, hX1_hi, hm_pos]
  have h9 : V ≤ (m : ℝ) ^ 2 * W := by
    have hstep1 : X1 * Y1 + Y1 * Z1 + Z1 * X1 ≤
        ((m : ℝ) * am) * Y1 + Y1 * Z1 + Z1 * ((m : ℝ) * am) := by
      nlinarith only [hX1_hi, hYZ1]
    have hstep2 : ((m : ℝ) * am) * Y1 + Y1 * Z1 + Z1 * ((m : ℝ) * am) ≤
        ((m : ℝ) * am) * ((m : ℝ) * bm) + ((m : ℝ) * bm) * Z1 + Z1 * ((m : ℝ) * am) := by
      have hpos : 0 ≤ (m : ℝ) * am + Z1 := by linarith only [hX1_hi, hZX1]
      nlinarith only [hY1_hi, hpos]
    have hstep3 : ((m : ℝ) * am) * ((m : ℝ) * bm) + ((m : ℝ) * bm) * Z1 + Z1 * ((m : ℝ) * am) ≤
        ((m : ℝ) * am) * ((m : ℝ) * bm) + ((m : ℝ) * bm) * ((m : ℝ) * cm) +
        ((m : ℝ) * cm) * ((m : ℝ) * am) := by
      have hpos : 0 ≤ (m : ℝ) * am + (m : ℝ) * bm := by nlinarith only [habm, hm_pos]
      nlinarith only [hZ1_hi, hpos]
    have hring : ((m : ℝ) * am) * ((m : ℝ) * bm) + ((m : ℝ) * bm) * ((m : ℝ) * cm) +
        ((m : ℝ) * cm) * ((m : ℝ) * am) = (m : ℝ) ^ 2 * W := by dsimp [W]; ring
    dsimp [V]; linarith only [hstep1, hstep2, hstep3, hring]
  have h3a : a0 * bm + bm * cm + cm * a0 ≤ 3 := hxyz idx0 idxm idxm (by dsimp [idx0, idxm]; omega)
  have h3b : am * b0 + b0 * cm + cm * am ≤ 3 := hxyz idxm idx0 idxm (by dsimp [idx0, idxm]; omega)
  have h3c : am * bm + bm * c0 + c0 * am ≤ 3 := hxyz idxm idxm idx0 (by dsimp [idx0, idxm]; omega)
  have hW_le3 : W ≤ 3 := hxyz idxm idxm idxm (by dsimp [idxm]; omega)
  have h10 : W + a0 * bm + a0 * cm + b0 * am + b0 * cm + c0 * am + c0 * bm ≤ 9 := by
    dsimp [W]; linarith only [h3a, h3b, h3c]
  have h11 : U ≤ 9 + (a0 * b0 + b0 * c0 + c0 * a0) := by
    have hring : U - (a0 * b0 + b0 * c0 + c0 * a0) =
        W + a0 * bm + a0 * cm + b0 * am + b0 * cm + c0 * am + c0 * bm := by dsimp [U, W]; ring
    linarith only [h10, hring]
  by_cases h55 : (11 / 20 : ℝ) ≤ am + bm ∧ (11 / 20 : ℝ) ≤ bm + cm ∧ (11 / 20 : ℝ) ≤ cm + am
  · rcases h55 with ⟨h55ab, h55bc, h55ca⟩
    have hc1 : (a0 + b0 - 8 * (am + bm)) * (c0 - cm) ≤ 0 := by
      have hneg : a0 + b0 - 8 * (am + bm) ≤ 0 := by linarith only [ha0_hi, hb0_hi, h55ab]
      have hpos : 0 ≤ c0 - cm := by linarith only [hcm_le_c0]
      nlinarith only [hneg, hpos]
    have hc2 : (b0 + c0 - 8 * (bm + cm)) * (a0 - am) ≤ 0 := by
      have hneg : b0 + c0 - 8 * (bm + cm) ≤ 0 := by linarith only [hb0_hi, hc0_hi, h55bc]
      have hpos : 0 ≤ a0 - am := by linarith only [ham_le_a0]
      nlinarith only [hneg, hpos]
    have hc3 : (c0 + a0 - 8 * (cm + am)) * (b0 - bm) ≤ 0 := by
      have hneg : c0 + a0 - 8 * (cm + am) ≤ 0 := by linarith only [hc0_hi, ha0_hi, h55ca]
      have hpos : 0 ≤ b0 - bm := by linarith only [hbm_le_b0]
      nlinarith only [hneg, hpos]
    have h12 : 2 * (a0 * b0 + b0 * c0 + c0 * a0) + 25 * W ≤ 81 := by
      have hring : (a0 + b0 - 8 * (am + bm)) * (c0 - cm) +
          (b0 + c0 - 8 * (bm + cm)) * (a0 - am) +
          (c0 + a0 - 8 * (cm + am)) * (b0 - bm) =
          2 * (a0 * b0 + b0 * c0 + c0 * a0) + 16 * W -
          9 * (a0 * bm + a0 * cm + b0 * am + b0 * cm + c0 * am + c0 * bm) := by dsimp [W]; ring
      linarith only [hc1, hc2, hc3, hring, h10]
    have hm2_ge : (25 : ℝ) ≤ (m : ℝ) ^ 2 := by nlinarith only [hm_real]
    nlinarith only [h9, h11, h12, hW_le3, hm2_ge]
  · have hW_small : W < 13 / 10 := by
      by_cases hab' : am + bm < 11 / 20
      · have hprod : am * bm ≤ ((am + bm) / 2) ^ 2 := by nlinarith only [sq_nonneg (am - bm)]
        have hsq : ((am + bm) / 2) ^ 2 < (11 / 40 : ℝ) ^ 2 := by nlinarith only [hab', habm]
        have hcm_prod : cm * (am + bm) ≤ (11 / 5) * (11 / 20) := by nlinarith only [hcm_hi, hab', habm]
        have : W = cm * (am + bm) + am * bm := by dsimp [W]; ring
        linarith only [this, hprod, hsq, hcm_prod]
      by_cases hbc' : bm + cm < 11 / 20
      · have hprod : bm * cm ≤ ((bm + cm) / 2) ^ 2 := by nlinarith only [sq_nonneg (bm - cm)]
        have hsq : ((bm + cm) / 2) ^ 2 < (11 / 40 : ℝ) ^ 2 := by nlinarith only [hbc', hbcm]
        have ham_prod : am * (bm + cm) ≤ (11 / 5) * (11 / 20) := by nlinarith only [ham_hi, hbc', hbcm]
        have : W = am * (bm + cm) + bm * cm := by dsimp [W]; ring
        linarith only [this, hprod, hsq, ham_prod]
      have hca' : cm + am < 11 / 20 := by
        push Not at hab' hbc'; contrapose! h55; exact ⟨hab', hbc', h55⟩
      have hprod : cm * am ≤ ((cm + am) / 2) ^ 2 := by nlinarith only [sq_nonneg (cm - am)]
      have hsq : ((cm + am) / 2) ^ 2 < (11 / 40 : ℝ) ^ 2 := by nlinarith only [hca', hcam]
      have hbm_prod : bm * (cm + am) ≤ (11 / 5) * (11 / 20) := by nlinarith only [hbm_hi, hca', hcam]
      have : W = bm * (cm + am) + cm * am := by dsimp [W]; ring
      linarith only [this, hprod, hsq, hbm_prod]
    have h00_le : a0 * b0 + b0 * c0 + c0 * a0 ≤ 3 * (11 / 5 : ℝ) ^ 2 := by
      have h1 : a0 * b0 ≤ (11 / 5) ^ 2 := by nlinarith only [ha0_lo, ha0_hi, hb0_lo, hb0_hi]
      have h2 : b0 * c0 ≤ (11 / 5) ^ 2 := by nlinarith only [hb0_lo, hb0_hi, hc0_lo, hc0_hi]
      have h3 : c0 * a0 ≤ (11 / 5) ^ 2 := by nlinarith only [hc0_lo, hc0_hi, ha0_lo, ha0_hi]
      linarith only [h1, h2, h3]
    have hm2_ge : (25 : ℝ) ≤ (m : ℝ) ^ 2 := by nlinarith only [hm_real]
    nlinarith only [h9, h11, hW_small, h00_le, hm2_ge]

/-- Units finset in ZMod m. -/
def unitsFinset (m : ℕ) [NeZero m] : Finset (ZMod m) :=
  Finset.univ.filter (fun x : ZMod m => IsUnit x)

lemma card_unitsFinset (m : ℕ) [NeZero m] : (unitsFinset m).card = Nat.totient m := by
  classical
  rw [← Fintype.card_coe]
  refine (Fintype.card_congr ?_).trans (ZMod.card_units_eq_totient m)
  exact
    { toFun := fun x => (Finset.mem_filter.1 x.2).2.unit
      invFun := fun u => ⟨(u : ZMod m), Finset.mem_filter.2 ⟨Finset.mem_univ _, u.isUnit⟩⟩
      left_inv := fun x => by ext; simp
      right_inv := fun u => by ext; simp }

/-- Three-set Cauchy-Davenport in ZMod p. -/
lemma cauchy_davenport_three {p : ℕ} (hp : p.Prime) {A B C : Finset (ZMod p)}
    (hA : A.Nonempty) (hB : B.Nonempty) (hC : C.Nonempty)
    (hcard : p + 2 ≤ A.card + B.card + C.card) :
    ∀ r : ZMod p, ∃ a ∈ A, ∃ b ∈ B, ∃ c ∈ C, a + b + c = r := by
  classical
  haveI : NeZero p := ⟨hp.ne_zero⟩
  have hAB : min p (A.card + B.card - 1) ≤ (A + B).card := ZMod.cauchy_davenport hp hA hB
  have hABC : min p ((A + B).card + C.card - 1) ≤ ((A + B) + C).card :=
    ZMod.cauchy_davenport hp (hA.add hB) hC
  have hge : p ≤ ((A + B) + C).card := by
    have h1 : 1 ≤ A.card := Finset.card_pos.2 hA
    have h2 : 1 ≤ B.card := Finset.card_pos.2 hB
    have h3 : 1 ≤ C.card := Finset.card_pos.2 hC
    omega
  have hall : (A + B) + C = Finset.univ :=
    Finset.eq_univ_of_card ((A + B) + C) (by
      have hle : ((A + B) + C).card ≤ Fintype.card (ZMod p) := Finset.card_le_univ _
      rw [ZMod.card] at hle ⊢; omega)
  intro r
  have hr : r ∈ (A + B) + C := by rw [hall]; exact Finset.mem_univ r
  rcases Finset.mem_add.1 hr with ⟨ab, hab, c, hc, rfl⟩
  rcases Finset.mem_add.1 hab with ⟨a, ha, b, hb, rfl⟩
  exact ⟨a, ha, b, hb, c, hc, rfl⟩

/-- Finite integer check for Lemma 2.3 fiber sizes mod 3 and mod 5. -/
private lemma fiber_3_5_exists :
    ∀ (a1 a2 b1 b2 c1 c2 : Fin 5) (r3 : Fin 3),
      (a1.1 + a2.1) * (b1.1 + b2.1) + (b1.1 + b2.1) * (c1.1 + c2.1) +
        (c1.1 + c2.1) * (a1.1 + a2.1) >
        5 * ((a1.1 + a2.1) + (b1.1 + b2.1) + (c1.1 + c2.1)) →
      ∃ i j k : Fin 2,
        ((i.1 + 1) + (j.1 + 1) + (k.1 + 1)) % 3 = r3.1 ∧
        0 < (if i.1 = 0 then a1.1 else a2.1) ∧
        0 < (if j.1 = 0 then b1.1 else b2.1) ∧
        0 < (if k.1 = 0 then c1.1 else c2.1) ∧
        7 ≤ (if i.1 = 0 then a1.1 else a2.1) +
            (if j.1 = 0 then b1.1 else b2.1) +
            (if k.1 = 0 then c1.1 else c2.1) := by
  decide

/-- Shao Lemma 2.3: if A, B, C subset U_15 satisfy |A||B|+|B||C|+|C||A| > 5(|A|+|B|+|C|),
    then A + B + C = ZMod 15. -/
lemma lemma_2_3 {A B C : Finset (ZMod 15)}
    (hA : A ⊆ unitsFinset 15) (hB : B ⊆ unitsFinset 15) (hC : C ⊆ unitsFinset 15)
    (hcard : A.card * B.card + B.card * C.card + C.card * A.card >
      5 * (A.card + B.card + C.card)) :
    ∀ r : ZMod 15, ∃ a ∈ A, ∃ b ∈ B, ∃ c ∈ C, a + b + c = r := by
  classical
  let π3 : ZMod 15 →+* ZMod 3 := ZMod.castHom (by norm_num : 3 ∣ 15) (ZMod 3)
  let π5 : ZMod 15 →+* ZMod 5 := ZMod.castHom (by norm_num : 5 ∣ 15) (ZMod 5)
  let fib (S : Finset (ZMod 15)) (t : ZMod 3) : Finset (ZMod 5) :=
    (S.filter (fun x => π3 x = t)).image π5
  have hfib_card : ∀ (S : Finset (ZMod 15)), S ⊆ unitsFinset 15 →
      (fib S 1).card + (fib S 2).card = S.card ∧ (fib S 1).card ≤ 4 ∧ (fib S 2).card ≤ 4 := by
    intro S hS
    have hinj : ∀ t : ZMod 3, Set.InjOn π5 (S.filter (fun x => π3 x = t) : Set (ZMod 15)) := by
      intro t x hx y hy h5
      simp only [Finset.mem_coe, Finset.mem_filter] at hx hy
      have h3 : π3 x = π3 y := hx.2.trans hy.2.symm
      have hcrt : ZMod.chineseRemainder (by decide : Nat.Coprime 3 5) x =
          ZMod.chineseRemainder (by decide : Nat.Coprime 3 5) y := Prod.ext h3 h5
      exact (ZMod.chineseRemainder (by decide : Nat.Coprime 3 5)).injective hcrt
    have hc1 : (fib S 1).card = (S.filter (fun x => π3 x = 1)).card :=
      Finset.card_image_of_injOn (hinj 1)
    have hc2 : (fib S 2).card = (S.filter (fun x => π3 x = 2)).card :=
      Finset.card_image_of_injOn (hinj 2)
    have hno0 : ∀ x ∈ S, π3 x ≠ 0 := by
      intro x hx h0
      have hu : IsUnit x := (Finset.mem_filter.1 (hS hx)).2
      have hu3 : IsUnit (π3 x) := hu.map π3
      rw [h0] at hu3
      exact not_isUnit_zero hu3
    have hpart : (S.filter (fun x => π3 x = 1)).card + (S.filter (fun x => π3 x = 2)).card = S.card := by
      rw [← Finset.card_union_of_disjoint]
      · congr 1; ext x; simp only [Finset.mem_union, Finset.mem_filter]
        constructor
        · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
        · intro hx
          have hne := hno0 x hx
          have hcases : π3 x = 0 ∨ π3 x = 1 ∨ π3 x = 2 := by
            generalize π3 x = u
            fin_cases u
            · exact Or.inl rfl
            · exact Or.inr (Or.inl rfl)
            · exact Or.inr (Or.inr rfl)
          rcases hcases with h0 | h1 | h2
          · exact absurd h0 hne
          · exact Or.inl ⟨hx, h1⟩
          · exact Or.inr ⟨hx, h2⟩
      · rw [Finset.disjoint_left]
        intro x hx1 hx2
        simp only [Finset.mem_filter] at hx1 hx2
        have : (1 : ZMod 3) = 2 := hx1.2.symm.trans hx2.2
        exact absurd this (by decide)
    have hle4 : ∀ t : ZMod 3, (fib S t).card ≤ 4 := by
      intro t
      have hsub : fib S t ⊆ Finset.univ.erase (0 : ZMod 5) := by
        intro y hy
        rcases Finset.mem_image.1 hy with ⟨x, hx, rfl⟩
        have hxS : x ∈ S := (Finset.mem_filter.1 hx).1
        have hu : IsUnit x := (Finset.mem_filter.1 (hS hxS)).2
        have hu5 : IsUnit (π5 x) := hu.map π5
        refine Finset.mem_erase.2 ⟨?_, Finset.mem_univ _⟩
        intro h0
        rcases hu5 with ⟨u, hu5⟩
        have h10 : (1 : ZMod 5) = 0 := by rw [← u.mul_inv, hu5, h0, zero_mul]
        exact absurd h10 (by decide)
      have hle := Finset.card_le_card hsub
      have hcard4 : (Finset.univ.erase (0 : ZMod 5)).card = 4 := by decide
      omega
    exact ⟨by rw [hc1, hc2, hpart], hle4 1, hle4 2⟩
  rcases hfib_card A hA with ⟨hAsum, hA1le, hA2le⟩
  rcases hfib_card B hB with ⟨hBsum, hB1le, hB2le⟩
  rcases hfib_card C hC with ⟨hCsum, hC1le, hC2le⟩
  intro r
  have hcard' :
      ((fib A 1).card + (fib A 2).card) * ((fib B 1).card + (fib B 2).card) +
      ((fib B 1).card + (fib B 2).card) * ((fib C 1).card + (fib C 2).card) +
      ((fib C 1).card + (fib C 2).card) * ((fib A 1).card + (fib A 2).card) >
      5 * (((fib A 1).card + (fib A 2).card) + ((fib B 1).card + (fib B 2).card) +
        ((fib C 1).card + (fib C 2).card)) := by
    rw [hAsum, hBsum, hCsum]; exact hcard
  rcases fiber_3_5_exists
    ⟨(fib A 1).card, by omega⟩ ⟨(fib A 2).card, by omega⟩
    ⟨(fib B 1).card, by omega⟩ ⟨(fib B 2).card, by omega⟩
    ⟨(fib C 1).card, by omega⟩ ⟨(fib C 2).card, by omega⟩
    ⟨(π3 r).val, ZMod.val_lt _⟩ hcard' with ⟨i, j, k, hmod3, hAi, hBj, hCk, h7⟩
  let ti : ZMod 3 := if i.1 = 0 then 1 else 2
  let tj : ZMod 3 := if j.1 = 0 then 1 else 2
  let tk : ZMod 3 := if k.1 = 0 then 1 else 2
  have hAi' : (fib A ti).Nonempty := Finset.card_pos.1 (by dsimp [ti]; split_ifs at hAi ⊢ <;> omega)
  have hBj' : (fib B tj).Nonempty := Finset.card_pos.1 (by dsimp [tj]; split_ifs at hBj ⊢ <;> omega)
  have hCk' : (fib C tk).Nonempty := Finset.card_pos.1 (by dsimp [tk]; split_ifs at hCk ⊢ <;> omega)
  have h7' : 5 + 2 ≤ (fib A ti).card + (fib B tj).card + (fib C tk).card := by
    dsimp [ti, tj, tk]; split_ifs at h7 ⊢ <;> omega
  rcases cauchy_davenport_three (by decide : Nat.Prime 5) hAi' hBj' hCk' h7' (π5 r) with
    ⟨u, hu, v, hv, w, hw, huvw⟩
  rcases Finset.mem_image.1 hu with ⟨a, ha, rfl⟩
  rcases Finset.mem_image.1 hv with ⟨b, hb, rfl⟩
  rcases Finset.mem_image.1 hw with ⟨c, hc, rfl⟩
  simp only [Finset.mem_filter] at ha hb hc
  refine ⟨a, ha.1, b, hb.1, c, hc.1, ?_⟩
  apply (ZMod.chineseRemainder (by decide : Nat.Coprime 3 5)).injective
  apply Prod.ext
  · change π3 (a + b + c) = π3 r
    rw [map_add, map_add, ha.2, hb.2, hc.2]
    have hti : (ti.val : ℕ) = i.1 + 1 := by fin_cases i <;> decide
    have htj : (tj.val : ℕ) = j.1 + 1 := by fin_cases j <;> decide
    have htk : (tk.val : ℕ) = k.1 + 1 := by fin_cases k <;> decide
    apply ZMod.val_injective
    rw [ZMod.val_add, ZMod.val_add, Nat.mod_add_mod, hti, htj, htk]
    exact hmod3
  · change π5 (a + b + c) = π5 r
    rw [map_add, map_add, huvw]

/-- Monotonicity of h(x,y,z) = xy + yz + zx - (5/8)(x + y + z). -/
lemma h58_mono {x y z x' y' z' : ℝ}
    (hx : x ≤ x') (hy : y ≤ y') (hz : z ≤ z')
    (hx0 : 0 ≤ x) (_hx1 : x ≤ 1) (hy0 : 0 ≤ y) (_hy1 : y ≤ 1) (hz0 : 0 ≤ z) (_hz1 : z ≤ 1)
    (hpos : (5 / 8 : ℝ) * (x + y + z) < x * y + y * z + z * x) :
    (5 / 8 : ℝ) * (x' + y' + z') < x' * y' + y' * z' + z' * x' := by
  have hxy : (5 / 8 : ℝ) ≤ x + y := by
    by_contra h; push Not at h
    have : x * y ≤ (1 / 4 : ℝ) * (x + y) ^ 2 := by nlinarith only [sq_nonneg (x - y)]
    nlinarith only [this, h, hx0, hy0, hz0, _hz1, hpos]
  have hyz : (5 / 8 : ℝ) ≤ y + z := by
    by_contra h; push Not at h
    have : y * z ≤ (1 / 4 : ℝ) * (y + z) ^ 2 := by nlinarith only [sq_nonneg (y - z)]
    nlinarith only [this, h, hx0, _hx1, hy0, hz0, hpos]
  have hzx : (5 / 8 : ℝ) ≤ z + x := by
    by_contra h; push Not at h
    have : z * x ≤ (1 / 4 : ℝ) * (z + x) ^ 2 := by nlinarith only [sq_nonneg (z - x)]
    nlinarith only [this, h, hx0, hy0, _hy1, hz0, hpos]
  have h1 : x * y + y * z + z * x - (5 / 8 : ℝ) * (x + y + z) ≤
      x' * y + y * z + z * x' - (5 / 8 : ℝ) * (x' + y + z) := by nlinarith only [hx, hyz]
  have h2 : x' * y + y * z + z * x' - (5 / 8 : ℝ) * (x' + y + z) ≤
      x' * y' + y' * z + z * x' - (5 / 8 : ℝ) * (x' + y' + z) := by nlinarith only [hy, hzx, hx]
  have h3 : x' * y' + y' * z + z * x' - (5 / 8 : ℝ) * (x' + y' + z) ≤
      x' * y' + y' * z' + z' * x' - (5 / 8 : ℝ) * (x' + y' + z') := by nlinarith only [hz, hxy, hx, hy]
  linarith only [hpos, h1, h2, h3]

/-- Sorting a function on a finite set S into an antitone Fin S.card -> R using Tuple.sort. -/
lemma exists_antitone_equiv {α : Type*} [DecidableEq α] (S : Finset α) (f : α → ℝ) :
    ∃ e : Fin S.card ≃ S, Antitone (fun i : Fin S.card => f (e i).1) := by
  classical
  let e0 : Fin S.card ≃ S := S.equivFin.symm
  let g : Fin S.card → ℝ := fun i => -f (e0 i).1
  let σ : Equiv.Perm (Fin S.card) := Tuple.sort g
  refine ⟨σ.trans e0, ?_⟩
  intro i j hij
  have hmono : g (σ i) ≤ g (σ j) := Tuple.monotone_sort g hij
  dsimp only [g] at hmono
  dsimp only [Equiv.trans_apply]
  linarith

/-- Prime base step (p >= 7) for Proposition 3.1. -/
private lemma prop_3_1_prime {p : ℕ} [NeZero p] (hp : p.Prime) (hp7 : 7 ≤ p)
    (f : ZMod p → ℝ) (hf0 : ∀ x ∈ unitsFinset p, 0 ≤ f x) (hf1 : ∀ x ∈ unitsFinset p, f x ≤ 1)
    (havg : (5 / 8 : ℝ) * (Nat.totient p : ℝ) < ∑ x ∈ unitsFinset p, f x) :
    ∀ r : ZMod p, ∃ a ∈ unitsFinset p, ∃ b ∈ unitsFinset p, ∃ c ∈ unitsFinset p,
      a + b + c = r ∧
      (5 / 8 : ℝ) * (f a + f b + f c) < f a * f b + f b * f c + f c * f a := by
  classical
  have hcard : (unitsFinset p).card = p - 1 := by
    rw [card_unitsFinset p, Nat.totient_prime hp]
  have heven : Even (p - 1) := by
    rcases hp.odd_of_ne_two (by omega) with ⟨k, rfl⟩
    exact ⟨k, by omega⟩
  rcases heven with ⟨m, hm_eq⟩
  have hm3 : 3 ≤ m := by omega
  have hcard2m : (unitsFinset p).card = 2 * m := by omega
  rcases exists_antitone_equiv (unitsFinset p) f with ⟨e, hanti⟩
  let a : Fin (2 * m) → ℝ := fun i => f (e ⟨i.1, by omega⟩).1
  have ha0 : ∀ i, 0 ≤ a i := fun i => hf0 _ (e ⟨i.1, by omega⟩).2
  have ha1 : ∀ i, a i ≤ 1 := fun i => hf1 _ (e ⟨i.1, by omega⟩).2
  have ha_anti : Antitone a := fun i j hij => hanti hij
  have hsum_a : ∑ i : Fin (2 * m), a i = ∑ x ∈ unitsFinset p, f x := by
    have h1 : ∑ i : Fin (2 * m), a i = ∑ i : Fin (unitsFinset p).card, f (e i).1 :=
      Fintype.sum_equiv (finCongr hcard2m.symm) _ _ (fun _ => rfl)
    have h2 : ∑ i : Fin (unitsFinset p).card, f (e i).1 = ∑ x : unitsFinset p, f x.1 :=
      Fintype.sum_equiv e _ _ (fun _ => rfl)
    rw [h1, h2, Finset.sum_coe_sort]
  have hgt : (5 / 8 : ℝ) * (2 * m : ℝ) < ∑ i : Fin (2 * m), a i := by
    rw [hsum_a]
    have htot : (Nat.totient p : ℝ) = (2 * m : ℝ) := by
      rw [Nat.totient_prime hp]; exact_mod_cast (by omega : p - 1 = 2 * m)
    rw [← htot]; exact havg
  have hex : ∃ i j k : Fin (2 * m), 2 * m ≤ i.1 + j.1 + k.1 ∧
      (5 / 8 : ℝ) * (a i + a j + a k) < a i * a j + a j * a k + a k * a i := by
    by_contra hall
    push Not at hall
    have hle := lemma_2_1 hm3 a ha0 ha1 ha_anti hall
    linarith
  rcases hex with ⟨i, j, k, hijk, hpos⟩
  have hcard_ge : ∀ idx : Fin (2 * m),
      idx.1 + 1 ≤ ((unitsFinset p).filter (fun x => a idx ≤ f x)).card := by
    intro idx
    let dom := Finset.univ.filter (fun t : Fin (2 * m) => t.1 ≤ idx.1)
    let img := dom.image (fun t : Fin (2 * m) => (e ⟨t.1, by omega⟩).1)
    have hsub : img ⊆ (unitsFinset p).filter (fun x => a idx ≤ f x) := by
      intro x hx
      rcases Finset.mem_image.1 hx with ⟨t, ht, rfl⟩
      simp only [dom, Finset.mem_filter, Finset.mem_univ, true_and] at ht
      exact Finset.mem_filter.2 ⟨(e ⟨t.1, by omega⟩).2, ha_anti ht⟩
    have hcard_img : img.card = idx.1 + 1 := by
      rw [Finset.card_image_of_injective]
      · have hbi : dom.card = (Finset.range (idx.1 + 1)).card := by
          refine Finset.card_bij (fun t _ => t.1) ?_ ?_ ?_
          · intro t ht; simp only [dom, Finset.mem_filter, Finset.mem_univ, true_and] at ht
            exact Finset.mem_range.2 (by omega)
          · intro t1 _ t2 _ h; exact Fin.ext h
          · intro n hn
            have hlt := Finset.mem_range.1 hn
            exact ⟨⟨n, by omega⟩, by simp only [dom, Finset.mem_filter, Finset.mem_univ, true_and]; omega, rfl⟩
        rw [hbi, Finset.card_range]
      · intro t1 t2 h
        have hfin : (⟨t1.1, by omega⟩ : Fin (unitsFinset p).card) = ⟨t2.1, by omega⟩ :=
          e.injective (Subtype.ext h)
        exact Fin.ext (congrArg (Fin.val (n := (unitsFinset p).card)) hfin)
    linarith [Finset.card_le_card hsub]
  let I := (unitsFinset p).filter (fun x => a i ≤ f x)
  let J := (unitsFinset p).filter (fun x => a j ≤ f x)
  let K := (unitsFinset p).filter (fun x => a k ≤ f x)
  have hI_card : i.1 + 1 ≤ I.card := hcard_ge i
  have hJ_card : j.1 + 1 ≤ J.card := hcard_ge j
  have hK_card : k.1 + 1 ≤ K.card := hcard_ge k
  intro r
  rcases cauchy_davenport_three hp
    (Finset.card_pos.1 (by omega)) (Finset.card_pos.1 (by omega)) (Finset.card_pos.1 (by omega))
    (by omega : p + 2 ≤ I.card + J.card + K.card) r with ⟨u, hu, v, hv, w, hw, huvw⟩
  simp only [I, J, K, Finset.mem_filter] at hu hv hw
  exact ⟨u, hu.1, v, hv.1, w, hw.1, huvw,
    h58_mono hu.2 hv.2 hw.2 (ha0 i) (ha1 i) (ha0 j) (ha1 j) (ha0 k) (ha1 k) hpos⟩

/-- Inductive prime step (p >= 11) for Proposition 3.1. -/
private lemma prop_3_1_step_prime {p : ℕ} [NeZero p] (hp : p.Prime) (hp11 : 11 ≤ p)
    (g1 g2 g3 : ZMod p → ℝ)
    (hg1_0 : ∀ x ∈ unitsFinset p, 0 ≤ g1 x) (hg1_1 : ∀ x ∈ unitsFinset p, g1 x ≤ 1)
    (hg2_0 : ∀ x ∈ unitsFinset p, 0 ≤ g2 x) (hg2_1 : ∀ x ∈ unitsFinset p, g2 x ≤ 1)
    (hg3_0 : ∀ x ∈ unitsFinset p, 0 ≤ g3 x) (hg3_1 : ∀ x ∈ unitsFinset p, g3 x ≤ 1)
    (havg : let A := (∑ x ∈ unitsFinset p, g1 x) / (Nat.totient p : ℝ)
            let B := (∑ x ∈ unitsFinset p, g2 x) / (Nat.totient p : ℝ)
            let C := (∑ x ∈ unitsFinset p, g3 x) / (Nat.totient p : ℝ)
            (5 / 8 : ℝ) * (A + B + C) < A * B + B * C + C * A) :
    ∀ r : ZMod p, ∃ u ∈ unitsFinset p, ∃ v ∈ unitsFinset p, ∃ w ∈ unitsFinset p,
      u + v + w = r ∧
      (5 / 8 : ℝ) * (g1 u + g2 v + g3 w) < g1 u * g2 v + g2 v * g3 w + g3 w * g1 u := by
  classical
  have hcard : (unitsFinset p).card = p - 1 := by
    rw [card_unitsFinset p, Nat.totient_prime hp]
  have heven : Even (p - 1) := by
    rcases hp.odd_of_ne_two (by omega) with ⟨k, rfl⟩
    exact ⟨k, by omega⟩
  rcases heven with ⟨m, hm_eq⟩
  have hm5 : 5 ≤ m := by omega
  have hcard2m : (unitsFinset p).card = 2 * m := by omega
  rcases exists_antitone_equiv (unitsFinset p) g1 with ⟨e1, hanti1⟩
  rcases exists_antitone_equiv (unitsFinset p) g2 with ⟨e2, hanti2⟩
  rcases exists_antitone_equiv (unitsFinset p) g3 with ⟨e3, hanti3⟩
  let a : Fin (2 * m) → ℝ := fun i => g1 (e1 ⟨i.1, by omega⟩).1
  let b : Fin (2 * m) → ℝ := fun i => g2 (e2 ⟨i.1, by omega⟩).1
  let c : Fin (2 * m) → ℝ := fun i => g3 (e3 ⟨i.1, by omega⟩).1
  have hsum_eq : ∀ (g : ZMod p → ℝ) (e : Fin (unitsFinset p).card ≃ unitsFinset p),
      (∑ i : Fin (2 * m), g (e ⟨i.1, by omega⟩).1) = ∑ x ∈ unitsFinset p, g x := by
    intro g e
    have h1 : (∑ i : Fin (2 * m), g (e ⟨i.1, by omega⟩).1) =
        ∑ i : Fin (unitsFinset p).card, g (e i).1 :=
      Fintype.sum_equiv (finCongr hcard2m.symm) _ _ (fun _ => rfl)
    have h2 : ∑ i : Fin (unitsFinset p).card, g (e i).1 = ∑ x : unitsFinset p, g x.1 :=
      Fintype.sum_equiv e _ _ (fun _ => rfl)
    rw [h1, h2, Finset.sum_coe_sort]
  have htot : (Nat.totient p : ℝ) = 2 * (m : ℝ) := by
    rw [Nat.totient_prime hp]
    have : p - 1 = 2 * m := by omega
    rw [this]; push_cast; ring
  have hex : ∃ i j k : Fin (2 * m), 2 * m ≤ i.1 + j.1 + k.1 ∧
      (5 / 8 : ℝ) * (a i + b j + c k) < a i * b j + b j * c k + c k * a i := by
    by_contra hall
    push Not at hall
    have hle := lemma_2_2 hm5 a b c
      (fun i => hg1_0 _ (e1 ⟨i.1, by omega⟩).2) (fun i => hg1_1 _ (e1 ⟨i.1, by omega⟩).2)
      (fun i j hij => hanti1 hij)
      (fun i => hg2_0 _ (e2 ⟨i.1, by omega⟩).2) (fun i => hg2_1 _ (e2 ⟨i.1, by omega⟩).2)
      (fun i j hij => hanti2 hij)
      (fun i => hg3_0 _ (e3 ⟨i.1, by omega⟩).2) (fun i => hg3_1 _ (e3 ⟨i.1, by omega⟩).2)
      (fun i j hij => hanti3 hij) hall
    dsimp only at hle havg
    rw [hsum_eq g1 e1, hsum_eq g2 e2, hsum_eq g3 e3] at hle
    rw [htot] at havg
    linarith
  rcases hex with ⟨i, j, k, hijk, hpos⟩
  have hcard_ge : ∀ (g : ZMod p → ℝ) (e : Fin (unitsFinset p).card ≃ unitsFinset p)
      (hanti : Antitone (fun t : Fin (unitsFinset p).card => g (e t).1)) (idx : Fin (2 * m)),
      idx.1 + 1 ≤ ((unitsFinset p).filter (fun x => g (e ⟨idx.1, by omega⟩).1 ≤ g x)).card := by
    intro g e hanti idx
    let dom := Finset.univ.filter (fun t : Fin (2 * m) => t.1 ≤ idx.1)
    let img := dom.image (fun t : Fin (2 * m) => (e ⟨t.1, by omega⟩).1)
    have hsub : img ⊆ (unitsFinset p).filter (fun x => g (e ⟨idx.1, by omega⟩).1 ≤ g x) := by
      intro x hx
      rcases Finset.mem_image.1 hx with ⟨t, ht, rfl⟩
      simp only [dom, Finset.mem_filter, Finset.mem_univ, true_and] at ht
      exact Finset.mem_filter.2 ⟨(e ⟨t.1, by omega⟩).2, hanti ht⟩
    have hcard_img : img.card = idx.1 + 1 := by
      rw [Finset.card_image_of_injective]
      · have hbi : dom.card = (Finset.range (idx.1 + 1)).card := by
          refine Finset.card_bij (fun t _ => t.1) ?_ ?_ ?_
          · intro t ht; simp only [dom, Finset.mem_filter, Finset.mem_univ, true_and] at ht
            exact Finset.mem_range.2 (by omega)
          · intro t1 _ t2 _ h; exact Fin.ext h
          · intro n hn
            have hlt := Finset.mem_range.1 hn
            exact ⟨⟨n, by omega⟩, by simp only [dom, Finset.mem_filter, Finset.mem_univ, true_and]; omega, rfl⟩
        rw [hbi, Finset.card_range]
      · intro t1 t2 h
        have hfin : (⟨t1.1, by omega⟩ : Fin (unitsFinset p).card) = ⟨t2.1, by omega⟩ :=
          e.injective (Subtype.ext h)
        exact Fin.ext (congrArg (Fin.val (n := (unitsFinset p).card)) hfin)
    linarith [Finset.card_le_card hsub]
  let I := (unitsFinset p).filter (fun x => a i ≤ g1 x)
  let J := (unitsFinset p).filter (fun x => b j ≤ g2 x)
  let K := (unitsFinset p).filter (fun x => c k ≤ g3 x)
  have hI_card : i.1 + 1 ≤ I.card := hcard_ge g1 e1 hanti1 i
  have hJ_card : j.1 + 1 ≤ J.card := hcard_ge g2 e2 hanti2 j
  have hK_card : k.1 + 1 ≤ K.card := hcard_ge g3 e3 hanti3 k
  intro r
  rcases cauchy_davenport_three hp
    (Finset.card_pos.1 (by omega)) (Finset.card_pos.1 (by omega)) (Finset.card_pos.1 (by omega))
    (by omega : p + 2 ≤ I.card + J.card + K.card) r with ⟨u, hu, v, hv, w, hw, huvw⟩
  simp only [I, J, K, Finset.mem_filter] at hu hv hw
  exact ⟨u, hu.1, v, hv.1, w, hw.1, huvw,
    h58_mono hu.2 hv.2 hw.2
      (hg1_0 _ (e1 ⟨i.1, by omega⟩).2) (hg1_1 _ (e1 ⟨i.1, by omega⟩).2)
      (hg2_0 _ (e2 ⟨j.1, by omega⟩).2) (hg2_1 _ (e2 ⟨j.1, by omega⟩).2)
      (hg3_0 _ (e3 ⟨k.1, by omega⟩).2) (hg3_1 _ (e3 ⟨k.1, by omega⟩).2) hpos⟩

/-- Shao Proposition 3.1: squarefree m coprime to 30. -/
theorem prop_3_1 : ∀ (m : ℕ) [NeZero m], Squarefree m → Nat.Coprime m 30 →
    ∀ (f : ZMod m → ℝ),
      (∀ x ∈ unitsFinset m, 0 ≤ f x) → (∀ x ∈ unitsFinset m, f x ≤ 1) →
      (5 / 8 : ℝ) * (Nat.totient m : ℝ) < ∑ x ∈ unitsFinset m, f x →
      ∀ r : ZMod m, ∃ a ∈ unitsFinset m, ∃ b ∈ unitsFinset m, ∃ c ∈ unitsFinset m,
        a + b + c = r ∧
        (5 / 8 : ℝ) * (f a + f b + f c) < f a * f b + f b * f c + f c * f a := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro hne hsq hcop30 f hf0 hf1 havg r
    by_cases hm1 : m = 1
    · subst hm1
      have h0u : (0 : ZMod 1) ∈ unitsFinset 1 :=
        Finset.mem_filter.2 ⟨Finset.mem_univ _, isUnit_of_subsingleton 0⟩
      have hsum1 : ∑ x ∈ unitsFinset 1, f x = f 0 := by
        have : unitsFinset 1 = {0} := by
          ext x
          simp only [Finset.mem_singleton, unitsFinset, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun _ => Subsingleton.elim x 0, fun _ => isUnit_of_subsingleton x⟩
        rw [this, Finset.sum_singleton]
      rw [hsum1, Nat.totient_one, Nat.cast_one, mul_one] at havg
      refine ⟨0, h0u, 0, h0u, 0, h0u, Subsingleton.elim _ _, ?_⟩
      nlinarith only [havg]
    · have hm_gt1 : 1 < m := by have := NeZero.pos m; omega
      have hpf_ne : m.primeFactors.Nonempty := Nat.nonempty_primeFactors.2 hm_gt1
      set p := m.primeFactors.max' hpf_ne
      have hp_mem : p ∈ m.primeFactors := Finset.max'_mem _ hpf_ne
      have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
      have hp_dvd : p ∣ m := Nat.dvd_of_mem_primeFactors hp_mem
      have hp_cop30 : Nat.Coprime p 30 := hcop30.coprime_dvd_left hp_dvd
      have hp7 : 7 ≤ p := by
        have h2 : ¬ (2 ∣ p) := fun h => by
          have := Nat.dvd_gcd h (by norm_num : 2 ∣ 30); rw [hp_cop30.gcd_eq_one] at this; omega
        have h3 : ¬ (3 ∣ p) := fun h => by
          have := Nat.dvd_gcd h (by norm_num : 3 ∣ 30); rw [hp_cop30.gcd_eq_one] at this; omega
        have h5 : ¬ (5 ∣ p) := fun h => by
          have := Nat.dvd_gcd h (by norm_num : 5 ∣ 30); rw [hp_cop30.gcd_eq_one] at this; omega
        have hge2 := hp.two_le
        have hne4 : p ≠ 4 := fun h => by rw [h] at hp; norm_num at hp
        have hne6 : p ≠ 6 := fun h => by rw [h] at hp; norm_num at hp
        omega
      set m' := m / p
      have hm_eq : m = m' * p := (Nat.div_mul_cancel hp_dvd).symm
      by_cases hm'1 : m' = 1
      · have hmp : m = p := by rw [hm_eq, hm'1, one_mul]
        have hp_ne : NeZero p := ⟨hp.ne_zero⟩
        have hpm : m.Prime := hmp ▸ hp
        have hm7 : 7 ≤ m := hmp ▸ hp7
        exact prop_3_1_prime hpm hm7 f hf0 hf1 havg r
      · have hm'_pos : 0 < m' := Nat.div_pos (Nat.le_of_dvd (NeZero.pos m) hp_dvd) hp.pos
        have hm'_gt1 : 1 < m' := by omega
        have hm'_lt : m' < m := Nat.div_lt_self (NeZero.pos m) hp.one_lt
        have : NeZero m' := ⟨by omega⟩
        have : NeZero p := ⟨hp.ne_zero⟩
        have hsq' : Squarefree m' := hsq.squarefree_of_dvd ⟨p, hm_eq⟩
        have hcop30' : Nat.Coprime m' 30 := hcop30.coprime_dvd_left ⟨p, hm_eq⟩
        have hcop_mp : Nat.Coprime m' p := by
          rw [Nat.coprime_comm, hp.coprime_iff_not_dvd]
          intro hpdvd
          have hp2 : p * p ∣ m := by rw [hm_eq]; exact mul_dvd_mul_right hpdvd p
          exact hp.not_isUnit (hsq p hp2)
        have hp11 : 11 ≤ p := by
          rcases Nat.nonempty_primeFactors.2 hm'_gt1 with ⟨q, hq_mem⟩
          have hq : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
          have hq_dvd' : q ∣ m' := Nat.dvd_of_mem_primeFactors hq_mem
          have hq_dvd : q ∣ m := dvd_trans hq_dvd' ⟨p, hm_eq⟩
          have hq_le : q ≤ p := Finset.le_max' _ q (Nat.mem_primeFactors.2 ⟨hq, hq_dvd, NeZero.ne m⟩)
          have hq_ne_p : q ≠ p := fun h => by
            rw [h] at hq_dvd'
            exact hp.not_isUnit (hsq p (by rw [hm_eq]; exact mul_dvd_mul_right hq_dvd' p))
          have hq_cop30 : Nat.Coprime q 30 := hcop30.coprime_dvd_left hq_dvd
          have hq7 : 7 ≤ q := by
            have h2 : ¬ (2 ∣ q) := fun h => by
              have := Nat.dvd_gcd h (by norm_num : 2 ∣ 30); rw [hq_cop30.gcd_eq_one] at this; omega
            have h3 : ¬ (3 ∣ q) := fun h => by
              have := Nat.dvd_gcd h (by norm_num : 3 ∣ 30); rw [hq_cop30.gcd_eq_one] at this; omega
            have h5 : ¬ (5 ∣ q) := fun h => by
              have := Nat.dvd_gcd h (by norm_num : 5 ∣ 30); rw [hq_cop30.gcd_eq_one] at this; omega
            have hge2 := hq.two_le
            have hne4 : q ≠ 4 := fun h => by rw [h] at hq; norm_num at hq
            have hne6 : q ≠ 6 := fun h => by rw [h] at hq; norm_num at hq
            omega
          have hne8 : p ≠ 8 := fun h => by rw [h] at hp; norm_num at hp
          have hne9 : p ≠ 9 := fun h => by rw [h] at hp; norm_num at hp
          have hne10 : p ≠ 10 := fun h => by rw [h] at hp; norm_num at hp
          omega
        let e : ZMod m ≃+* ZMod m' × ZMod p :=
          (ZMod.ringEquivCongr hm_eq).trans (ZMod.chineseRemainder hcop_mp)
        have he_unit : ∀ x : ZMod m, IsUnit x ↔ IsUnit (e x).1 ∧ IsUnit (e x).2 := by
          intro x
          rw [← Prod.isUnit_iff]
          exact ⟨fun h => h.map e, fun h => by simpa [e.symm_apply_apply] using h.map e.symm⟩
        let f' : ZMod m' → ℝ := fun x =>
          (∑ y ∈ unitsFinset p, f (e.symm (x, y))) / (Nat.totient p : ℝ)
        have htot_p_pos : (0 : ℝ) < (Nat.totient p : ℝ) := by
          exact_mod_cast Nat.totient_pos.2 hp.pos
        have hf'0 : ∀ x ∈ unitsFinset m', 0 ≤ f' x := by
          intro x hx
          apply div_nonneg
          · refine Finset.sum_nonneg (fun y hy => hf0 _ ?_)
            simp only [unitsFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy ⊢
            rw [he_unit, e.apply_symm_apply]; exact ⟨hx, hy⟩
          · linarith
        have hf'1 : ∀ x ∈ unitsFinset m', f' x ≤ 1 := by
          intro x hx
          rw [div_le_one htot_p_pos]
          calc ∑ y ∈ unitsFinset p, f (e.symm (x, y))
              ≤ ∑ _y ∈ unitsFinset p, (1 : ℝ) := by
                refine Finset.sum_le_sum (fun y hy => hf1 _ ?_)
                simp only [unitsFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy ⊢
                rw [he_unit, e.apply_symm_apply]; exact ⟨hx, hy⟩
            _ = (Nat.totient p : ℝ) := by simp [card_unitsFinset]
        have hsum_f' : ∑ x ∈ unitsFinset m', f' x =
            (∑ z ∈ unitsFinset m, f z) / (Nat.totient p : ℝ) := by
          dsimp [f']
          rw [← Finset.sum_div]
          congr 1
          rw [← Finset.sum_product']
          refine Finset.sum_bij (fun (xy : ZMod m' × ZMod p) _ => e.symm xy) ?_ ?_ ?_ ?_
          · intro xy hxy
            simp only [Finset.mem_product, unitsFinset, Finset.mem_filter, Finset.mem_univ,
              true_and] at hxy ⊢
            rw [he_unit, e.apply_symm_apply]; exact hxy
          · intro xy1 _ xy2 _ h; exact e.symm.injective h
          · intro z hz
            refine ⟨e z, ?_, e.symm_apply_apply z⟩
            simp only [unitsFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hz
            rw [Finset.mem_product]
            exact ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, (he_unit z).1 hz |>.1⟩,
                   Finset.mem_filter.2 ⟨Finset.mem_univ _, (he_unit z).1 hz |>.2⟩⟩
          · intro _ _; rfl
        have havg' : (5 / 8 : ℝ) * (Nat.totient m' : ℝ) < ∑ x ∈ unitsFinset m', f' x := by
          rw [hsum_f', lt_div_iff₀ htot_p_pos]
          have htot_mul : (Nat.totient m : ℝ) = (Nat.totient m' : ℝ) * (Nat.totient p : ℝ) := by
            rw [hm_eq, Nat.totient_mul hcop_mp, Nat.cast_mul]
          linarith only [havg, htot_mul]
        rcases ih m' hm'_lt hsq' hcop30' f' hf'0 hf'1 havg' (e r).1 with
          ⟨a, ha, b, hb, c, hc, habc, h58'⟩
        rcases prop_3_1_step_prime hp hp11
          (fun y => f (e.symm (a, y))) (fun y => f (e.symm (b, y))) (fun y => f (e.symm (c, y)))
          (fun y hy => hf0 _ (by
            simp only [unitsFinset, Finset.mem_filter, Finset.mem_univ, true_and] at ha hy ⊢
            rw [he_unit, e.apply_symm_apply]; exact ⟨ha, hy⟩))
          (fun y hy => hf1 _ (by
            simp only [unitsFinset, Finset.mem_filter, Finset.mem_univ, true_and] at ha hy ⊢
            rw [he_unit, e.apply_symm_apply]; exact ⟨ha, hy⟩))
          (fun y hy => hf0 _ (by
            simp only [unitsFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hb hy ⊢
            rw [he_unit, e.apply_symm_apply]; exact ⟨hb, hy⟩))
          (fun y hy => hf1 _ (by
            simp only [unitsFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hb hy ⊢
            rw [he_unit, e.apply_symm_apply]; exact ⟨hb, hy⟩))
          (fun y hy => hf0 _ (by
            simp only [unitsFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hc hy ⊢
            rw [he_unit, e.apply_symm_apply]; exact ⟨hc, hy⟩))
          (fun y hy => hf1 _ (by
            simp only [unitsFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hc hy ⊢
            rw [he_unit, e.apply_symm_apply]; exact ⟨hc, hy⟩))
          h58' (e r).2 with ⟨u, hu, v, hv, w, hw, huvw, h58_final⟩
        refine ⟨e.symm (a, u), ?_, e.symm (b, v), ?_, e.symm (c, w), ?_, ?_, h58_final⟩
        · simp only [unitsFinset, Finset.mem_filter, Finset.mem_univ, true_and] at ha hu ⊢
          rw [he_unit, e.apply_symm_apply]; exact ⟨ha, hu⟩
        · simp only [unitsFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hb hv ⊢
          rw [he_unit, e.apply_symm_apply]; exact ⟨hb, hv⟩
        · simp only [unitsFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hc hw ⊢
          rw [he_unit, e.apply_symm_apply]; exact ⟨hc, hw⟩
        · apply e.injective
          rw [map_add, map_add, e.apply_symm_apply, e.apply_symm_apply, e.apply_symm_apply]
          exact Prod.ext habc huvw

end Conjectures.Goldbach.Shao2014Density5over8VinogradovAndSharpness.LocalLemmas
