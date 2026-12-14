import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic

namespace Conjectures.Goldbach.PortFiniteTwinPrimeEulerProductHalfAux

open scoped BigOperators

private lemma prod_even_sq_ge (M : ℕ) (hM : 1 ≤ M) :
    ((2 * (M : ℝ) + 1) / (4 * (M : ℝ))) ≤
      ∏ k ∈ Finset.Icc 1 M, (1 - 1 / ((2 * (k : ℝ)) ^ 2)) := by
  induction M with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero =>
      simp
      norm_num
    | succ r =>
      have hm1 : 1 ≤ r + 1 := Nat.succ_le_succ (Nat.zero_le r)
      have hih := ih hm1
      have hIcc : Finset.Icc 1 (r + 1 + 1) = insert (r + 1 + 1) (Finset.Icc 1 (r + 1)) := by
        ext x
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      have hnotmem : r + 1 + 1 ∉ Finset.Icc 1 (r + 1) := by simp
      rw [hIcc, Finset.prod_insert hnotmem]
      have hfac_nn : 0 ≤ 1 - 1 / ((2 * ((r + 1 + 1 : ℕ) : ℝ)) ^ 2) := by
        have hge2 : (2 : ℝ) ≤ 2 * ((r + 1 + 1 : ℕ) : ℝ) := by
          have : (1 : ℝ) ≤ ((r + 1 + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ r + 1 + 1)
          linarith
        have hsq : (1 : ℝ) ≤ (2 * ((r + 1 + 1 : ℕ) : ℝ)) ^ 2 := by nlinarith
        have hle1 : 1 / ((2 * ((r + 1 + 1 : ℕ) : ℝ)) ^ 2) ≤ 1 := by
          rw [div_le_one (by linarith)]
          exact hsq
        linarith
      have hstep :
          ((2 * ((r + 1 + 1 : ℕ) : ℝ) + 1) / (4 * ((r + 1 + 1 : ℕ) : ℝ))) ≤
            (1 - 1 / ((2 * ((r + 1 + 1 : ℕ) : ℝ)) ^ 2)) *
              ((2 * ((r + 1 : ℕ) : ℝ) + 1) / (4 * ((r + 1 : ℕ) : ℝ))) := by
        set x : ℝ := ((r + 1 : ℕ) : ℝ)
        have hx : 0 < x := by positivity
        have hx1 : ((r + 1 + 1 : ℕ) : ℝ) = x + 1 := by simp [x]
        rw [hx1]
        have hden1 : 4 * (x + 1) ≠ 0 := by linarith
        have hden2 : (2 * (x + 1)) ^ 2 ≠ 0 := by positivity
        have hden3 : 4 * x ≠ 0 := by linarith
        rw [← sub_nonneg]
        have hdiff :
            (1 - 1 / (2 * (x + 1)) ^ 2) * ((2 * x + 1) / (4 * x)) -
              (2 * (x + 1) + 1) / (4 * (x + 1)) =
            (2 * x + 3) / (16 * x * (x + 1) ^ 2) := by
          field_simp [hden1, hden2, hden3]
          ring
        rw [hdiff]
        positivity
      exact le_trans hstep (mul_le_mul_of_nonneg_left hih hfac_nn)

private lemma main_bound (s : Finset {p : ℕ // p.Prime ∧ 2 < p}) :
    (1 / 2 : ℝ) ≤ ∏ p ∈ s, (1 - 1 / ((p.val : ℝ) - 1) ^ 2) := by
  classical
  let f : {p : ℕ // p.Prime ∧ 2 < p} → ℕ := fun p => (p.val - 1) / 2
  have hf_eq : ∀ p : {p : ℕ // p.Prime ∧ 2 < p}, 2 * f p = p.val - 1 := by
    intro p
    have hp_odd : Odd p.val := p.property.1.odd_of_ne_two (by have := p.property.2; omega)
    rcases hp_odd with ⟨m, hm⟩
    dsimp only [f]
    omega
  have hf_pos : ∀ p : {p : ℕ // p.Prime ∧ 2 < p}, 1 ≤ f p := by
    intro p
    have := hf_eq p
    have := p.property.2
    omega
  have hf_inj : Set.InjOn f (s : Set {p : ℕ // p.Prime ∧ 2 < p}) := by
    intro a _ b _ hab
    apply Subtype.ext
    have ha := hf_eq a
    have hb := hf_eq b
    have ha2 := a.property.2
    have hb2 := b.property.2
    omega
  let M : ℕ := max 1 (s.sup f)
  have hM1 : 1 ≤ M := le_max_left _ _
  have himg_sub : s.image f ⊆ Finset.Icc 1 M := by
    intro k hk
    rcases Finset.mem_image.mp hk with ⟨p, hp, rfl⟩
    rw [Finset.mem_Icc]
    exact ⟨hf_pos p, le_trans (Finset.le_sup hp) (le_max_right _ _)⟩
  have hprod_eq :
      ∏ p ∈ s, (1 - 1 / ((p.val : ℝ) - 1) ^ 2) =
        ∏ k ∈ s.image f, (1 - 1 / ((2 * (k : ℝ)) ^ 2)) := by
    rw [Finset.prod_image hf_inj]
    refine Finset.prod_congr rfl fun p _ => ?_
    have hcast : (p.val : ℝ) - 1 = 2 * (f p : ℝ) := by
      have h1 : p.val = 2 * f p + 1 := by
        have := hf_eq p
        have := p.property.2
        omega
      have h1r : (p.val : ℝ) = 2 * (f p : ℝ) + 1 := by exact_mod_cast h1
      linarith
    rw [hcast]
  rw [hprod_eq]
  have hfac_mem : ∀ k ∈ Finset.Icc 1 M,
      0 ≤ 1 - 1 / ((2 * (k : ℝ)) ^ 2) ∧ 1 - 1 / ((2 * (k : ℝ)) ^ 2) ≤ 1 := by
    intro k hk
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk).1
    have hsq : (4 : ℝ) ≤ (2 * (k : ℝ)) ^ 2 := by nlinarith
    have hinv_pos : 0 ≤ 1 / ((2 * (k : ℝ)) ^ 2) := by positivity
    have hinv_le : 1 / ((2 * (k : ℝ)) ^ 2) ≤ 1 := by
      rw [div_le_one (by linarith)]
      linarith
    exact ⟨by linarith, by linarith⟩
  have hsub_le :
      ∏ k ∈ Finset.Icc 1 M, (1 - 1 / ((2 * (k : ℝ)) ^ 2)) ≤
        ∏ k ∈ s.image f, (1 - 1 / ((2 * (k : ℝ)) ^ 2)) := by
    have hcompl :
        (∏ k ∈ Finset.Icc 1 M \ s.image f, (1 - 1 / ((2 * (k : ℝ)) ^ 2))) *
          (∏ k ∈ s.image f, (1 - 1 / ((2 * (k : ℝ)) ^ 2))) =
        ∏ k ∈ Finset.Icc 1 M, (1 - 1 / ((2 * (k : ℝ)) ^ 2)) :=
      Finset.prod_sdiff himg_sub
    rw [← hcompl]
    have h1 : ∏ k ∈ Finset.Icc 1 M \ s.image f, (1 - 1 / ((2 * (k : ℝ)) ^ 2)) ≤ 1 := by
      have hle_one : ∀ (T : Finset ℕ) (g : ℕ → ℝ),
          (∀ k ∈ T, 0 ≤ g k) → (∀ k ∈ T, g k ≤ 1) → ∏ k ∈ T, g k ≤ 1 := by
        intro T g hg0 hg1
        induction T using Finset.induction with
        | empty => simp
        | @insert a t ha ih =>
          rw [Finset.prod_insert ha]
          calc
            g a * ∏ k ∈ t, g k ≤ 1 * 1 :=
              mul_le_mul (hg1 a (Finset.mem_insert_self a t))
                (ih (fun k hk => hg0 k (Finset.mem_insert_of_mem hk))
                    (fun k hk => hg1 k (Finset.mem_insert_of_mem hk)))
                (Finset.prod_nonneg fun k hk => hg0 k (Finset.mem_insert_of_mem hk))
                zero_le_one
            _ = 1 := one_mul 1
      exact hle_one _ _ (fun k hk => (hfac_mem k (Finset.sdiff_subset hk)).1)
        (fun k hk => (hfac_mem k (Finset.sdiff_subset hk)).2)
    have h2 : 0 ≤ ∏ k ∈ s.image f, (1 - 1 / ((2 * (k : ℝ)) ^ 2)) :=
      Finset.prod_nonneg fun k hk => (hfac_mem k (himg_sub hk)).1
    calc
      (∏ k ∈ Finset.Icc 1 M \ s.image f, (1 - 1 / ((2 * (k : ℝ)) ^ 2))) *
          (∏ k ∈ s.image f, (1 - 1 / ((2 * (k : ℝ)) ^ 2)))
          ≤ 1 * (∏ k ∈ s.image f, (1 - 1 / ((2 * (k : ℝ)) ^ 2))) :=
        mul_le_mul_of_nonneg_right h1 h2
      _ = ∏ k ∈ s.image f, (1 - 1 / ((2 * (k : ℝ)) ^ 2)) := one_mul _
  have hhalf : (1 / 2 : ℝ) ≤ (2 * (M : ℝ) + 1) / (4 * (M : ℝ)) := by
    have hMp : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
    rw [le_div_iff₀ (by linarith)]
    linarith
  exact le_trans hhalf (le_trans (prod_even_sq_ge M hM1) hsub_le)

end Conjectures.Goldbach.PortFiniteTwinPrimeEulerProductHalfAux

theorem Conjectures.Goldbach.PortFiniteTwinPrimeEulerProductHalf : (by
  classical
  exact
    ∀ s : Finset {p : ℕ // p.Prime ∧ 2 < p},
      (1 / 2 : ℝ) ≤ ∏ p ∈ s, (1 - 1 / ((p.val : ℝ) - 1) ^ 2)) := by
  intro s
  exact Conjectures.Goldbach.PortFiniteTwinPrimeEulerProductHalfAux.main_bound s
