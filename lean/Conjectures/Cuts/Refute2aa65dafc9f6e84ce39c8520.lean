import Conjectures.Cuts.Refute2aa65dafc9f6e84ce39c8520.PrimeGap186.IntegralCore
import Conjectures.Cuts.Refute2aa65dafc9f6e84ce39c8520.PrimeGap186.FactorialCore
import Conjectures.Cuts.Refute2aa65dafc9f6e84ce39c8520.PrimeGap186.CapCore
import Conjectures.Cuts.Refute2aa65dafc9f6e84ce39c8520.PrimeGap186.CapLoad

import Mathlib
import Main
import Conjectures.Goldbach.ZetaZeroCountExplicit

namespace TriangleRefutationZ07a
open Real

theorem zeros (rh : RiemannHypothesis) (T : ℝ) :
    ∃ t : ℝ, T ≤ t ∧ riemannZeta ((1 / 2 : ℂ) + Complex.I * (t : ℂ)) = 0 := by
  let T₀ := max T 3
  obtain ⟨A,hA,_⟩ := Conjectures.Goldbach.ZetaZeroCountExplicit T₀ (le_max_right _ _)
  let v : ℝ := ((∑ ρ ∈ A, analyticOrderNatAt riemannZeta ρ : ℕ) : ℝ)
  have hv : 0 ≤ v := by unfold v; positivity
  let u := v + 100
  have hu : 100 ≤ u := by unfold u; linarith
  have hx : u+1 ≤ exp u := add_one_le_exp u
  obtain ⟨B,hB,herr⟩ := Conjectures.Goldbach.ZetaZeroCountExplicit (exp u) (by linarith)
  have hlarge : v < ((∑ ρ ∈ B, analyticOrderNatAt riemannZeta ρ : ℕ) : ℝ) := by
    have hpe : 2*π*exp 1 ≤ 24 := by
      have he : exp 1 ≤ 3 := by linarith [exp_one_lt_d9]
      nlinarith [mul_nonneg (sub_nonneg.mpr pi_lt_four.le) (exp_pos 1).le]
    have hπe : 0 < 2*π*exp 1 := by positivity
    have hlog : 16 ≤ log (exp u / (2*π*exp 1)) := by
      rw [log_div (exp_pos _).ne' hπe.ne', log_exp]
      linarith [log_le_sub_one_of_pos hπe]
    have hq : exp u / 8 ≤ exp u / (2*π) :=
      div_le_div_of_nonneg_left (exp_pos u).le (by positivity) (by linarith [pi_lt_four])
    have hcount := mul_le_mul hq hlog (by norm_num : (0:ℝ) ≤ 16)
      (by positivity : (0:ℝ) ≤ exp u / (2*π))
    rw [log_exp] at herr
    have vdef : u = v + 100 := rfl
    linarith [(abs_le.mp herr).1]
  by_contra! h
  have sub : B ⊆ A := by
    intro ρ hρ
    obtain ⟨hp,hlt,hi,_,hz⟩ := (hB ρ).mp hρ
    refine (hA ρ).mpr ⟨hp,hlt,hi,?_,hz⟩
    have he := rh ρ hz (by
      rintro ⟨n, hn⟩
      rw [hn] at hi
      simp at hi) (by rintro rfl; simp at hi)
    have hc : (1 / 2 : ℂ) + Complex.I * (ρ.im : ℂ) = ρ := by
      simpa only [he, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat, mul_comm]
        using Complex.re_add_im ρ
    have hsm : ρ.im < T := by
      by_contra! hle
      exact h ρ.im hle (hc.symm ▸ hz)
    exact hsm.le.trans (le_max_left _ _)
  apply (not_le_of_gt hlarge)
  exact Nat.cast_le.mpr (Finset.sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => Nat.zero_le _))

end TriangleRefutationZ07a

namespace TriangleRefutationZ07a

theorem avoid_high {t : ℝ} (ht : 256 ≤ t) :
    ∀ m : ℕ, 2 ≤ m →
      ¬ (Real.rpow (2*t) (1 / (m : ℝ)) / 4 ≤ t + Real.sqrt t ∧
        t ≤ 2 * Real.rpow (2*t) (1 / (m : ℝ))) := by
  intro m hm h
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hpow : Real.rpow (2*t) (1 / (m : ℝ)) ≤ Real.sqrt (2*t) := by
    rw [Real.rpow_eq_pow, Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith)
      (one_div_le_one_div_of_le (by norm_num) hm')
  have hsmall : Real.sqrt (2*t) < t/2 :=
    (Real.sqrt_lt' (by linarith)).mpr (by nlinarith)
  linarith [h.2]

theorem z07a (rh : RiemannHypothesis)
    (zeros : ∀ T : ℝ, ∃ t : ℝ, T ≤ t ∧
      riemannZeta ((1 / 2 : ℂ) + Complex.I * (t : ℂ)) = 0) :
    ¬ (RiemannHypothesis →
  ∀ (c0 : ℝ), 0 < c0 →
  ∃ (C1 L0 : ℝ), 0 < C1 ∧ 2 ≤ L0 ∧
    ∀ (x t l : ℝ) (n : ℕ) (γ : Fin n → ℝ) (φ : ℝ → ℝ),
      Real.exp L0 ≤ x →
      Real.sqrt x ≤ t →
      t + l < x →
      c0 * Real.sqrt t ≤ l →
      l ≤ 2 * c0 * Real.sqrt t →
      (∀ m : ℕ, 2 ≤ m →
        ¬ (Real.rpow x (1 / (m : ℝ)) / 4 ≤ t + l ∧ t ≤ 2 * Real.rpow x (1 / (m : ℝ)))) →
      (∀ j : Fin n, t ≤ γ j ∧ γ j ≤ t + l ∧
        riemannZeta ((1 / 2 : ℂ) + Complex.I * (γ j : ℂ)) = 0) →
      (∀ u : ℝ, 0 ≤ φ u ∧ φ u ≤ 1) →
      (∀ u v : ℝ, |φ u - φ v| ≤ min (1 : ℝ) (8 * |u - v| / l)) →
      let w : ℝ → ℝ := fun d => 4 / (4 + d ^ 2)
      (∑ j : Fin n, ∑ k : Fin n,
        φ (γ j) * φ (γ k) * w (γ j - γ k) *
          (Complex.exp (Complex.I * ((γ j - γ k : ℝ) : ℂ) * (Real.log x : ℂ))).re)
        ≤ C1 * (n : ℝ)) := by
  intro h
  obtain ⟨C, L, hC, _, bound⟩ := h rh 1 (by norm_num)
  obtain ⟨t, ht, hz⟩ := zeros (max 256 (Real.exp L))
  obtain ⟨ht0, ht1⟩ := max_le_iff.mp ht
  obtain ⟨n, hn⟩ := exists_nat_gt C
  have npos := hC.trans hn
  have hs : Real.sqrt t < t :=
    (Real.sqrt_lt' (by linarith)).mpr (by nlinarith)
  have h := bound (2*t) t (Real.sqrt t) n (fun _ => t) (fun _ => 1)
    (by linarith) (Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩)
    (by linarith) (by simp) (by linarith [Real.sqrt_nonneg t]) (avoid_high ht0)
    (fun _ => ⟨le_rfl, le_add_of_nonneg_right (Real.sqrt_nonneg _), hz⟩)
    (fun _ => ⟨zero_le_one, le_rfl⟩) (fun u v => by
      rw [sub_self, abs_zero]
      exact le_min zero_le_one (by positivity))
  have hnn : (n : ℝ) * n ≤ C * n := by simpa using h
  exact (not_lt_of_ge hnn) (mul_lt_mul_of_pos_right hn npos)

end TriangleRefutationZ07a

theorem Conjectures.Cuts.Refute2aa65dafc9f6e84ce39c8520 : ¬ (RiemannHypothesis →
  ∀ (c0 : ℝ), 0 < c0 →
  ∃ (C1 L0 : ℝ), 0 < C1 ∧ 2 ≤ L0 ∧
    ∀ (x t l : ℝ) (n : ℕ) (γ : Fin n → ℝ) (φ : ℝ → ℝ),
      Real.exp L0 ≤ x →
      Real.sqrt x ≤ t →
      t + l < x →
      c0 * Real.sqrt t ≤ l →
      l ≤ 2 * c0 * Real.sqrt t →
      (∀ m : ℕ, 2 ≤ m →
        ¬ (Real.rpow x (1 / (m : ℝ)) / 4 ≤ t + l ∧ t ≤ 2 * Real.rpow x (1 / (m : ℝ)))) →
      (∀ j : Fin n, t ≤ γ j ∧ γ j ≤ t + l ∧
        riemannZeta ((1 / 2 : ℂ) + Complex.I * (γ j : ℂ)) = 0) →
      (∀ u : ℝ, 0 ≤ φ u ∧ φ u ≤ 1) →
      (∀ u v : ℝ, |φ u - φ v| ≤ min (1 : ℝ) (8 * |u - v| / l)) →
      let w : ℝ → ℝ := fun d => 4 / (4 + d ^ 2)
      (∑ j : Fin n, ∑ k : Fin n,
        φ (γ j) * φ (γ k) * w (γ j - γ k) *
          (Complex.exp (Complex.I * ((γ j - γ k : ℝ) : ℂ) * (Real.log x : ℂ))).re)
        ≤ C1 * (n : ℝ)) := by
  exact TriangleRefutationZ07a.z07a riemannHypothesis (TriangleRefutationZ07a.zeros riemannHypothesis)
