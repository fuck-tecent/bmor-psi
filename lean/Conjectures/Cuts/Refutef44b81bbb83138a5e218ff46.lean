import Mathlib
import Main
import Conjectures.Goldbach.ZetaZeroCountExplicit

namespace TriangleRefutationZ07b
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

end TriangleRefutationZ07b

namespace TriangleRefutationZ07b

theorem avoid_low {t : ℝ} (ht : 256 ≤ t) :
    ∀ m : ℕ, 2 ≤ m →
      ¬ (Real.rpow (25*t^2) (1 / (m : ℝ)) / 4 ≤ t + Real.sqrt t ∧
        t ≤ 2 * Real.rpow (25*t^2) (1 / (m : ℝ))) := by
  intro m hm h
  rcases eq_or_lt_of_le hm with he|hgt
  · subst m
    have hs : Real.sqrt t < t/4 :=
      (Real.sqrt_lt' (by linarith)).mpr (by nlinarith)
    have he : Real.rpow (25*t^2) (1 / ((2:ℕ):ℝ)) = 5*t := by
      rw [Real.rpow_eq_pow, Nat.cast_ofNat, ← Real.sqrt_eq_rpow,
        show 25 * t^2 = (5*t)^2 by ring, Real.sqrt_sq (by linarith)]
    linarith [h.1]
  have hm' : (3 : ℝ) ≤ m := by exact_mod_cast hgt
  have hpow : Real.rpow (25*t^2) (1 / (m : ℝ)) ≤ (25*t^2) ^ (1/3 : ℝ) := by
    rw [Real.rpow_eq_pow]
    exact Real.rpow_le_rpow_of_exponent_le (by nlinarith)
      (one_div_le_one_div_of_le (by norm_num) hm')
  have hsmall : (25*t^2) ^ (1/3 : ℝ) < t/2 := by
    apply lt_of_pow_lt_pow_left₀ 3 (by linarith)
    rw [← Real.rpow_mul_natCast (by positivity), show (1/3:ℝ) * ((3:ℕ):ℝ) = 1 by norm_num,
      Real.rpow_one]
    have ht' : 0 < t := by linarith
    nlinarith only [mul_pos (show 0 < t - 200 by linarith) (pow_pos ht' 2)]
  linarith [h.2]

theorem z07b (rh : RiemannHypothesis)
    (zeros : ∀ T : ℝ, ∃ t : ℝ, T ≤ t ∧
      riemannZeta ((1 / 2 : ℂ) + Complex.I * (t : ℂ)) = 0) :
    ¬ (RiemannHypothesis →
  ∀ (c0 : ℝ), 0 < c0 →
  ∃ (C1 L0 : ℝ), 0 < C1 ∧ 2 ≤ L0 ∧
    ∀ (x t l : ℝ) (n : ℕ) (γ : Fin n → ℝ) (φ : ℝ → ℝ),
      Real.exp L0 ≤ x →
      14 ≤ t →
      t < Real.sqrt x →
      t + l < x →
      c0 * Real.sqrt t ≤ l →
      l ≤ 2 * c0 * Real.sqrt t →
      (∀ m : ℕ, 2 ≤ m →
        ¬ (Real.rpow x (1 / (m : ℝ)) / 4 ≤ t + l ∧ t ≤ 2 * Real.rpow x (1 / (m : ℝ)))) →
      (∀ j : Fin n, t ≤ γ j ∧ γ j ≤ t + l ∧
        riemannZeta ((1 / 2 : ℂ) + Complex.I * (γ j : ℂ)) = 0) →
      (∀ s0 : ℝ, ((Finset.univ.filter (fun j : Fin n => s0 ≤ γ j ∧ γ j < s0 + 1)).card : ℝ) ≤ 10 * Real.log (|s0| + 3)) →
      (∀ u : ℝ, 0 ≤ φ u ∧ φ u ≤ 1) →
      (∀ u v : ℝ, |φ u - φ v| ≤ min (1 : ℝ) (8 * |u - v| / l)) →
      let w : ℝ → ℝ := fun d => 4 / (4 + d ^ 2)
      (∑ j : Fin n, ∑ k : Fin n,
        φ (γ j) * φ (γ k) * w (γ j - γ k) *
          (Complex.exp (Complex.I * ((γ j - γ k : ℝ) : ℂ) * (Real.log x : ℂ))).re)
        ≤ C1 * (n : ℝ)) := by
  intro h
  obtain ⟨C, L, hC, _, bound⟩ := h rh 1 (by norm_num)
  obtain ⟨n, hn⟩ := exists_nat_gt C
  have npos := hC.trans hn
  obtain ⟨t, ht, hz⟩ := zeros (max (max 256 (Real.exp L)) (Real.exp n))
  obtain ⟨ht2, htn⟩ := max_le_iff.mp ht
  obtain ⟨ht0, ht1⟩ := max_le_iff.mp ht2
  have hd : ∀ u : ℝ,
      ((Finset.univ.filter (fun _j : Fin n => u ≤ t ∧ t < u + 1)).card : ℝ) ≤
          10 * Real.log (|u| + 3) := by
    intro u
    by_cases hu : u ≤ t ∧ t < u + 1
    · have hlog : (n : ℝ) ≤ Real.log (|u| + 3) := by
        rw [← Real.log_exp (n : ℝ)]
        exact Real.log_le_log (Real.exp_pos _) (by linarith [le_abs_self u, hu.2])
      simp [hu]
      linarith
    · simp only [hu, Finset.filter_false, Finset.card_empty, Nat.cast_zero]
      exact mul_nonneg (by norm_num) (Real.log_nonneg (by linarith [abs_nonneg u]))
  have hs : Real.sqrt t < t :=
    (Real.sqrt_lt' (by linarith)).mpr (by nlinarith)
  have h := bound (25*t^2) t (Real.sqrt t) n (fun _ => t) (fun _ => 1)
    (by nlinarith) (by linarith)
    ((Real.lt_sqrt (by linarith)).mpr (by nlinarith))
    (by nlinarith) (by simp) (by linarith [Real.sqrt_nonneg t]) (avoid_low ht0)
    (fun _ => ⟨le_rfl, le_add_of_nonneg_right (Real.sqrt_nonneg _), hz⟩)
    hd (fun _ => ⟨zero_le_one, le_rfl⟩) (fun u v => by
      rw [sub_self, abs_zero]
      exact le_min zero_le_one (by positivity))
  have hnn : (n : ℝ) * n ≤ C * n := by simpa using h
  exact (not_lt_of_ge hnn) (mul_lt_mul_of_pos_right hn npos)

end TriangleRefutationZ07b

theorem Conjectures.Cuts.Refutef44b81bbb83138a5e218ff46 : ¬ (RiemannHypothesis →
  ∀ (c0 : ℝ), 0 < c0 →
  ∃ (C1 L0 : ℝ), 0 < C1 ∧ 2 ≤ L0 ∧
    ∀ (x t l : ℝ) (n : ℕ) (γ : Fin n → ℝ) (φ : ℝ → ℝ),
      Real.exp L0 ≤ x →
      14 ≤ t →
      t < Real.sqrt x →
      t + l < x →
      c0 * Real.sqrt t ≤ l →
      l ≤ 2 * c0 * Real.sqrt t →
      (∀ m : ℕ, 2 ≤ m →
        ¬ (Real.rpow x (1 / (m : ℝ)) / 4 ≤ t + l ∧ t ≤ 2 * Real.rpow x (1 / (m : ℝ)))) →
      (∀ j : Fin n, t ≤ γ j ∧ γ j ≤ t + l ∧
        riemannZeta ((1 / 2 : ℂ) + Complex.I * (γ j : ℂ)) = 0) →
      (∀ s0 : ℝ, ((Finset.univ.filter (fun j : Fin n => s0 ≤ γ j ∧ γ j < s0 + 1)).card : ℝ) ≤ 10 * Real.log (|s0| + 3)) →
      (∀ u : ℝ, 0 ≤ φ u ∧ φ u ≤ 1) →
      (∀ u v : ℝ, |φ u - φ v| ≤ min (1 : ℝ) (8 * |u - v| / l)) →
      let w : ℝ → ℝ := fun d => 4 / (4 + d ^ 2)
      (∑ j : Fin n, ∑ k : Fin n,
        φ (γ j) * φ (γ k) * w (γ j - γ k) *
          (Complex.exp (Complex.I * ((γ j - γ k : ℝ) : ℂ) * (Real.log x : ℂ))).re)
        ≤ C1 * (n : ℝ)) := by
  exact TriangleRefutationZ07b.z07b riemannHypothesis (TriangleRefutationZ07b.zeros riemannHypothesis)
