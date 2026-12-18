import Conjectures.Cuts.Refutebad33df25a1d5dd0e282cee3.PrimeGap186Filter.FilterLinkCore
import Mathlib
import Main
import Conjectures.Goldbach.ZetaZeroCountExplicit

namespace TriangleRefutationD05c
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

end TriangleRefutationD05c

namespace TriangleRefutationD05c
open Real

theorem scale (t : ℝ) : ∃ (x : ℝ) (m : ℕ), 16 ≤ x ∧ t ≤ (2:ℝ)^m ∧
    m < ⌊Real.logb 2 x⌋₊ + 1 ∧ Real.exp (Real.rpow (Real.log x) (2/3:ℝ)) ≤ (2:ℝ)^m ∧
      (2:ℝ)^m < x := by
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (max t (exp 16)) (by norm_num : (1:ℝ) < 2)
  let y := (2:ℝ)^m
  have h0 : 0 < y := by unfold y; positivity
  have hy : exp 16 < y := lt_of_le_of_lt (le_max_right _ _) hm
  have hy1 : 16 ≤ y := by linarith [add_one_le_exp 16]
  have hl : 16 ≤ log y := by simpa using log_le_log (exp_pos _) hy.le
  refine ⟨y^2,m,by nlinarith,(le_max_left _ _).trans hm.le,?_,?_,by nlinarith⟩
  · have h := logb_le_logb_of_le (by norm_num : (1:ℝ) < 2) h0 (by nlinarith : y ≤ y^2)
    have he : logb 2 y = m := by
      unfold y
      rw [logb_pow]
      simp [logb,div_self (ne_of_gt (log_pos (by norm_num : (1:ℝ) < 2)))]
    rw [he] at h
    exact Nat.lt_succ_of_le (Nat.le_floor h)
  · have ht : 0 ≤ log y := by linarith
    have hle : (log (y^2)) ^ (2/3:ℝ) ≤ log y := by
      rw [log_pow, Nat.cast_ofNat]
      apply le_of_pow_le_pow_left₀ (by decide : (3:ℕ) ≠ 0) ht
      rw [← Real.rpow_mul_natCast (by positivity), show (2/3:ℝ) * ((3:ℕ):ℝ) = ((2:ℕ):ℝ) by norm_num,
        Real.rpow_natCast]
      nlinarith [mul_nonneg (sq_nonneg (log y)) (by linarith : 0 ≤ log y - 4)]
    exact (exp_le_exp.mpr hle).trans_eq (exp_log h0)

end TriangleRefutationD05c

namespace TriangleRefutationD05c

open MeasureTheory

theorem power_lower {D n : ℝ} (hD : 0 < D) :
    n*n / (4*D) ≤ ∫ y in D..(D*2), n*n / y^2 := by
  have hle : D ≤ D*2 := by linarith
  have hi : IntervalIntegrable (fun y => n*n / y^2) volume D (D*2) := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hle]
    exact continuousOn_const.div (continuousOn_id.pow 2)
      (fun y hy => pow_ne_zero 2 (hD.trans_le hy.1).ne')
  have hb := intervalIntegral.integral_mono_on hle
    (intervalIntegrable_const (c := n*n / (D*2)^2)) hi (fun y hy =>
      div_le_div_of_nonneg_left (mul_self_nonneg n)
        (pow_pos (hD.trans_le hy.1) 2)
        (pow_le_pow_left₀ (hD.le.trans hy.1) hy.2 2))
  rw [intervalIntegral.integral_const, smul_eq_mul] at hb
  refine le_trans (le_of_eq ?_) hb
  field_simp
  ring

theorem power_sum_lower (S : Finset ℕ) {m : ℕ} (hm : m ∈ S)
    (n t : ℝ) (ht : t ≤ (2:ℝ)^m) :
    n*n / (4*(2:ℝ)^m) ≤
    ∑ i ∈ S, ∫ y in ((2:ℝ)^i)..((2:ℝ)^(i+1)), (if t ≤ y then n*n else 0) / y^2 := by
  let H (i : ℕ) := ∫ y in ((2:ℝ)^i)..((2:ℝ)^(i+1)), (if t ≤ y then n*n else 0) / y^2
  have hH (i : ℕ) : 0 ≤ H i := by
    refine intervalIntegral.integral_nonneg ?_ (fun y _ => ?_)
    · rw [pow_succ]
      linarith [show 0 ≤ (2:ℝ)^i by positivity]
    · split_ifs <;> exact div_nonneg (by first | exact mul_self_nonneg n | rfl) (sq_nonneg y)
  refine le_trans ?_ (Finset.single_le_sum (f := H) (fun i _ => hH i) hm)
  unfold H
  rw [pow_succ]
  refine (power_lower (n := n) (by positivity : 0 < (2:ℝ)^m)).trans_eq ?_
  apply intervalIntegral.integral_congr
  rw [Set.uIcc_of_le (by linarith [show 0 ≤ (2:ℝ)^m by positivity] :
    (2:ℝ)^m ≤ 2^m*2)]
  intro y hy
  simp only [ite_eq_left (ht.trans hy.1)]

theorem d05c (rh : RiemannHypothesis)
    (zeros : ∀ T : ℝ, ∃ t : ℝ, T ≤ t ∧
      riemannZeta ((1 / 2 : ℂ) + Complex.I * (t : ℂ)) = 0)
    (hscale : ∀ t : ℝ, ∃ (x : ℝ) (m : ℕ), 16 ≤ x ∧ t ≤ (2:ℝ)^m ∧
      m < ⌊Real.logb 2 x⌋₊ + 1 ∧ Real.exp (Real.rpow (Real.log x) (2/3:ℝ)) ≤ (2:ℝ)^m ∧
      (2:ℝ)^m < x) :
    ¬ (RiemannHypothesis →
  ∃ C : ℝ, 0 < C ∧
    ∀ (x : ℝ) (n : ℕ) (γ : Fin n → ℝ),
      16 ≤ x →
      (∀ j : Fin n, 0 < γ j ∧ γ j ≤ 2 * x ∧
        riemannZeta ((1 / 2 : ℂ) + Complex.I * (γ j : ℂ)) = 0) →
      let w : ℝ → ℝ := fun d => 4 / (4 + d ^ 2)
      let F : ℝ → ℝ := fun T =>
        ∑ j : Fin n, ∑ k : Fin n,
          if γ j ≤ T ∧ γ k ≤ T then
            w (γ j - γ k) *
              (Complex.exp (Complex.I * ((γ j - γ k : ℝ) : ℂ) * (Real.log x : ℂ))).re
          else 0
      let L : ℕ := ⌊Real.logb 2 x⌋₊
      (∑ m ∈ (Finset.range (L + 1)).filter
          (fun m : ℕ => Real.exp (Real.rpow (Real.log x) (2 / 3 : ℝ)) ≤ (2 : ℝ) ^ m ∧
                        (2 : ℝ) ^ m < x),
        ∫ t in ((2 : ℝ) ^ m)..((2 : ℝ) ^ (m + 1)), F t / t ^ 2) ≤ C * (Real.log x) ^ 2) := by
  intro h
  obtain ⟨C, hC, bound⟩ := h rh
  obtain ⟨t, ht, hz⟩ := zeros 1
  obtain ⟨x, m, hx, htm, hm, hmi, hmx⟩ := hscale t
  let S := (Finset.range (⌊Real.logb 2 x⌋₊ + 1)).filter
    (fun i => Real.exp (Real.rpow (Real.log x) (2/3:ℝ)) ≤ (2:ℝ)^i ∧ (2:ℝ)^i < x)
  have hin : m ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hm, hmi, hmx⟩
  let B := C * (Real.log x)^2 * (4 * (2:ℝ)^m)
  have hB : 0 ≤ B := by unfold B; positivity
  obtain ⟨n, hn⟩ := exists_nat_gt (B + 1)
  have hb := bound x n (fun _ => t) hx
    (fun _ => ⟨by linarith, by linarith, hz⟩)
  have hb' : (∑ i ∈ S, ∫ y in ((2:ℝ)^i)..((2:ℝ)^(i+1)),
      (if t ≤ y then (n:ℝ)*n else 0) / y^2) ≤ C * (Real.log x)^2 := by
    simpa [S, mul_ite] using hb
  have hn' := (div_le_iff₀ (by positivity : 0 < 4 * (2:ℝ)^m)).mp
    ((power_sum_lower S hin n t htm).trans hb')
  change (n:ℝ)*n ≤ B at hn'
  nlinarith

end TriangleRefutationD05c

theorem Conjectures.Cuts.Refutebad33df25a1d5dd0e282cee3 : ¬ (RiemannHypothesis →
  ∃ C : ℝ, 0 < C ∧
    ∀ (x : ℝ) (n : ℕ) (γ : Fin n → ℝ),
      16 ≤ x →
      (∀ j : Fin n, 0 < γ j ∧ γ j ≤ 2 * x ∧
        riemannZeta ((1 / 2 : ℂ) + Complex.I * (γ j : ℂ)) = 0) →
      let w : ℝ → ℝ := fun d => 4 / (4 + d ^ 2)
      let F : ℝ → ℝ := fun T =>
        ∑ j : Fin n, ∑ k : Fin n,
          if γ j ≤ T ∧ γ k ≤ T then
            w (γ j - γ k) *
              (Complex.exp (Complex.I * ((γ j - γ k : ℝ) : ℂ) * (Real.log x : ℂ))).re
          else 0
      let L : ℕ := ⌊Real.logb 2 x⌋₊
      (∑ m ∈ (Finset.range (L + 1)).filter
          (fun m : ℕ => Real.exp (Real.rpow (Real.log x) (2 / 3 : ℝ)) ≤ (2 : ℝ) ^ m ∧
                        (2 : ℝ) ^ m < x),
        ∫ t in ((2 : ℝ) ^ m)..((2 : ℝ) ^ (m + 1)), F t / t ^ 2) ≤ C * (Real.log x) ^ 2) := by
  exact TriangleRefutationD05c.d05c riemannHypothesis (TriangleRefutationD05c.zeros riemannHypothesis) TriangleRefutationD05c.scale
