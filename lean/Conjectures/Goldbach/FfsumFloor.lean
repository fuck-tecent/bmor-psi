import Mathlib
open Polynomial Finset Real
namespace Conjectures.Goldbach.FfsumFloor_aux
abbrev F := Polynomial (ZMod 3)

lemma growth (d : ℕ) : 2*d+1 ≤ 3^d := by
  induction d with
  | zero => decide
  | succ d ih => rw [pow_succ]; omega

lemma count (s : Finset F) (d : ℕ) (hd : 0 < d)
    (hs : ∀ p ∈ s, p.Monic ∧ Irreducible p ∧ p.natDegree = d) :
    s.card * d ≤ 3^d := by
  have h : (∏ p ∈ s, p) ∣ (X^(3^d) - X : F) := by
    apply Finset.prod_dvd_of_coprime
    · intro p hp q hq hn
      obtain ⟨pm, pi, pd⟩ := hs p hp
      obtain ⟨qm, _, qd⟩ := hs q hq
      exact pi.coprime_iff_not_dvd.mpr fun h => hn
        (eq_of_monic_of_dvd_of_natDegree_le pm qm h (by omega)).symm
    · intro p hp
      obtain ⟨_, pi, pd⟩ := hs p hp
      simpa [Nat.card_eq_fintype_card, ZMod.card] using
        (pi.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X (n := d)).mp (pd ▸ dvd_rfl)
  have g := growth d
  have e : (X^(3^d) - X : F).natDegree = 3^d := by
    rw [natDegree_sub_eq_left_of_natDegree_lt, natDegree_X_pow]
    rw [natDegree_X_pow, natDegree_X]; omega
  have u := natDegree_le_of_dvd h (by intro z; rw [z, natDegree_zero] at e; omega)
  rw [e, natDegree_prod s (fun p => p) (fun p hp => (hs p hp).1.ne_zero)] at u
  rw [sum_congr rfl (g := fun _ => d) (fun p hp => (hs p hp).2.2), sum_const,
    smul_eq_mul] at u
  exact u

noncomputable def cost (d : ℕ) : ℝ := 2 / ((3:ℝ)^d - 2)

lemma layer (k i : ℕ) (hk : k * (i+1) ≤ 3^(i+1)) :
    (k:ℝ) * cost (i+1) ≤ if i = 0 then 6 else 2 * (i:ℝ)⁻¹ := by
  have a : (k:ℝ) * (i+1:ℝ) ≤ 3^(i+1) := by exact_mod_cast hk
  have b : 2*((i:ℝ)+1)+1 ≤ (3:ℝ)^(i+1) := by exact_mod_cast growth (i+1)
  unfold cost
  split
  · subst i; norm_num at a ⊢; have u : (k:ℝ) ≤ 3 := by exact_mod_cast a
    linarith
  · have t : 0 < (i:ℝ) := by positivity
    have u : 0 < (3:ℝ)^(i+1)-2 := by linarith
    rw [← div_eq_mul_inv, ← mul_div_assoc, div_le_div_iff₀ u t]
    have h : 2 ≤ (k:ℝ) ∨ (k:ℝ) ≤ 1 := by exact_mod_cast (show 2 ≤ k ∨ k ≤ 1 by omega)
    rcases h with h | h
    · linarith
    · nlinarith [mul_le_mul_of_nonneg_right h t.le]

lemma total (s : Finset F) (n : ℕ)
    (hs : ∀ p ∈ s, p.Monic ∧ Irreducible p ∧ p.natDegree ≤ n) :
    ∑ p ∈ s, cost p.natDegree ≤ 8 + 2 * log n := by
  have hm : ∀ p ∈ s, p.natDegree - 1 ∈ range (n+1) := by
    intro p hp
    have := (hs p hp).2.2
    rw [mem_range]; omega
  rw [← sum_fiberwise_of_maps_to (g := fun p : F => p.natDegree - 1) hm]
  refine le_trans (b := ∑ i ∈ range (n+1), if i = 0 then (6:ℝ) else 2 * (i:ℝ)⁻¹) ?_ ?_
  · apply sum_le_sum
    intro i hi
    let t := s.filter fun p => p.natDegree - 1 = i
    have ht : ∀ p ∈ t, p.Monic ∧ Irreducible p ∧ p.natDegree = i+1 := by
      intro p hp
      obtain ⟨hp, he⟩ := mem_filter.mp hp
      obtain ⟨a,b,_⟩ := hs p hp
      have := b.natDegree_pos
      exact ⟨a,b,by omega⟩
    change ∑ p ∈ t, cost p.natDegree ≤ _
    rw [sum_congr rfl (g := fun _ => cost (i+1)) (fun p hp => congrArg cost (ht p hp).2.2),
      sum_const, nsmul_eq_mul]
    exact layer _ _ (count t _ (by omega) ht)
  · rw [sum_range_succ']
    have h := harmonic_le_one_add_log n
    simp [harmonic] at h ⊢
    rw [← mul_sum]
    linarith

lemma lower (s : Finset F) (n : ℕ) (hn : 3 ≤ n)
    (hs : ∀ p ∈ s, p.Monic ∧ Irreducible p ∧ p.natDegree ≤ n)
    (f : F → ℝ) (hf : ∀ p ∈ s, 1 - 2 / (3:ℝ)^p.natDegree ≤ f p) :
    exp (-8) ≤ (n:ℝ)^2 * ∏ p ∈ s, f p := by
  have aux (p : F) (hp : p ∈ s) : 0 < f p ∧ -log (f p) ≤ cost p.natDegree := by
    have hd := (hs p hp).2.1.natDegree_pos
    have h : 2 < (3:ℝ)^p.natDegree := by
      exact_mod_cast (show 2 < 3^p.natDegree from by have := growth p.natDegree; omega)
    have ht : 0 < 1 - 2 / (3:ℝ)^p.natDegree :=
      sub_pos.mpr ((div_lt_one (by positivity)).mpr h)
    refine ⟨ht.trans_le (hf p hp), ?_⟩
    have e : 1 - (1 - 2 / (3:ℝ)^p.natDegree)⁻¹ = -cost p.natDegree := by
      unfold cost
      have hu := sub_pos.mpr h
      field_simp
      ring
    linarith [(one_sub_inv_le_log_of_pos ht).trans (log_le_log ht (hf p hp))]
  have pos := prod_pos (s := s) (f := f) fun p hp => (aux p hp).1
  rw [← log_le_log_iff (by positivity) (by positivity), log_exp,
    log_mul (by positivity) pos.ne', log_pow, log_prod (fun p hp => (aux p hp).1.ne')]
  have u := (sum_le_sum fun p hp => (aux p hp).2).trans (total s n hs)
  rw [sum_neg_distrib] at u
  norm_num
  linarith
end Conjectures.Goldbach.FfsumFloor_aux

open Conjectures.Goldbach.FfsumFloor_aux


theorem Conjectures.Goldbach.FfsumFloor : (by
  classical
  exact
    let M := fun (j : ℕ) (P : Polynomial (ZMod 3)) => P.Monic ∧ P.natDegree = j
    let D := fun (j : ℕ) => {P | ∃ i ≤ j / 2, M i P ∧ Irreducible P}
    let W := fun (n : ℕ) (H : Polynomial (ZMod 3)) =>
      ∏ P ∈ (((Finset.univ : Finset (Fin (n+1) → ZMod 3)).image (fun a => ∑ i : Fin (n+1), Polynomial.monomial i.val (a i))).filter (fun P => P ∈ D n)), (1 - (if P ∣ H ∨ P ∉ D (n-1) then 1 else 2 : ℝ) / 3^P.natDegree)
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 3 ≤ n → ∀ H, M n H →
    c ≤ (n:ℝ)^2 * W n H) := by
  classical
  refine ⟨exp (-8), exp_pos _, ?_⟩
  intro n hn H _
  apply lower _ n hn
  · intro p hp
    obtain ⟨i, hi, ⟨hm, he⟩, hir⟩ := (mem_filter.mp hp).2
    exact ⟨hm, hir, by omega⟩
  · intro p hp
    apply sub_le_sub_left
    apply div_le_div_of_nonneg_right _ (by positivity)
    split <;> norm_num
