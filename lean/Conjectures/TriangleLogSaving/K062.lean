import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.Norm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

private lemma rpow_neg_three_halves_eq {x : ℝ} (hx : 0 < x) :
    Real.rpow x (-(3 / 2 : ℝ)) = 1 / (x * Real.sqrt x) := by
  change x ^ (-(3 / 2 : ℝ)) = 1 / (x * Real.sqrt x)
  rw [Real.rpow_neg (le_of_lt hx), one_div]
  congr 1
  have h32 : (3 / 2 : ℝ) = 1 + 1 / 2 := by norm_num
  rw [h32, Real.rpow_add hx, Real.rpow_one, Real.sqrt_eq_rpow]

private lemma inv_mul_sqrt_le_telescope {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    (b - a) * (1 / (b * Real.sqrt b)) ≤ 2 * (1 / Real.sqrt a - 1 / Real.sqrt b) := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  have hsa : 0 < Real.sqrt a := Real.sqrt_pos.2 ha
  have hsb : 0 < Real.sqrt b := Real.sqrt_pos.2 hb
  have hsab : Real.sqrt a ≤ Real.sqrt b := Real.sqrt_le_sqrt hab
  have hsqa : Real.sqrt a * Real.sqrt a = a := Real.mul_self_sqrt (le_of_lt ha)
  have hsqb : Real.sqrt b * Real.sqrt b = b := Real.mul_self_sqrt (le_of_lt hb)
  have hsub : 1 / Real.sqrt a - 1 / Real.sqrt b =
      (Real.sqrt b - Real.sqrt a) / (Real.sqrt a * Real.sqrt b) := by
    field_simp [ne_of_gt hsa, ne_of_gt hsb]
  rw [hsub]
  have hmul : (b - a) * (1 / (b * Real.sqrt b)) = (b - a) / (b * Real.sqrt b) := by ring
  rw [hmul]
  have hmul2 : 2 * ((Real.sqrt b - Real.sqrt a) / (Real.sqrt a * Real.sqrt b)) =
      (2 * (Real.sqrt b - Real.sqrt a)) / (Real.sqrt a * Real.sqrt b) := by ring
  rw [hmul2, div_le_div_iff₀ (mul_pos hb hsb) (mul_pos hsa hsb)]
  have hdiff : b - a = (Real.sqrt b - Real.sqrt a) * (Real.sqrt b + Real.sqrt a) := by
    nlinarith [hsqa, hsqb]
  rw [hdiff]
  have h1 : (Real.sqrt b + Real.sqrt a) * Real.sqrt a ≤ 2 * b := by
    nlinarith [hsqb, hsab, hsa, hsb]
  have h2 : 0 ≤ (Real.sqrt b - Real.sqrt a) * Real.sqrt b :=
    mul_nonneg (sub_nonneg.2 hsab) (le_of_lt hsb)
  nlinarith

private lemma sum_shift_telescope (f : ℕ → ℝ) :
    ∀ n : ℕ, (∑ i ∈ Finset.range n, (f i - f (i + 1))) = f 0 - f n
  | 0 => by simp only [Finset.range_zero, Finset.sum_empty, sub_self]
  | n + 1 => by
    rw [Finset.sum_range_succ, sum_shift_telescope f n]
    ring

private lemma sum_gamma_rpow_le (L : ℝ) (hL : 2 ≤ L) (M : ℕ) :
    (∑ i : Fin M,
      Real.rpow (10 + 2 * Real.pi * (i.1 : ℝ) / L) (-(3 / 2 : ℝ))) ≤ L / 4 := by
  have hLpos : 0 < L := by linarith
  have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hpipos : 0 < Real.pi := by linarith
  let g : ℕ → ℝ := fun i => 10 + 2 * Real.pi * (i : ℝ) / L
  have hg_pos : ∀ i : ℕ, 0 < g i := by
    intro i
    dsimp only [g]
    have hi : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg i
    have hdiv : 0 ≤ 2 * Real.pi * (i : ℝ) / L := div_nonneg (by positivity) (le_of_lt hLpos)
    linarith
  have hfin : (∑ i : Fin M, Real.rpow (g i.1) (-(3 / 2 : ℝ))) =
      ∑ i ∈ Finset.range M, 1 / (g i * Real.sqrt (g i)) := by
    rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => Real.rpow (g i) (-(3 / 2 : ℝ))) M]
    refine Finset.sum_congr rfl fun i _ => rpow_neg_three_halves_eq (hg_pos i)
  rw [show (∑ i : Fin M, Real.rpow (10 + 2 * Real.pi * (i.1 : ℝ) / L) (-(3 / 2 : ℝ))) =
      ∑ i : Fin M, Real.rpow (g i.1) (-(3 / 2 : ℝ)) from rfl, hfin]
  cases M with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty]
    linarith
  | succ n =>
    rw [Finset.sum_range_succ']
    let f : ℕ → ℝ := fun i => 1 / Real.sqrt (g i)
    have hstep : ∀ i : ℕ,
        1 / (g (i + 1) * Real.sqrt (g (i + 1))) ≤ (L / Real.pi) * (f i - f (i + 1)) := by
      intro i
      have hdiff : g (i + 1) - g i = 2 * Real.pi / L := by
        dsimp only [g]
        push_cast
        ring
      have hle : g i ≤ g (i + 1) := by
        have hpos : 0 < 2 * Real.pi / L := div_pos (by linarith) hLpos
        linarith
      have htel := inv_mul_sqrt_le_telescope (hg_pos i) hle
      rw [hdiff] at htel
      have hpos_coeff : 0 < L / (2 * Real.pi) := div_pos hLpos (by linarith)
      have hmul := mul_le_mul_of_nonneg_left htel (le_of_lt hpos_coeff)
      have hlhs : (L / (2 * Real.pi)) * ((2 * Real.pi / L) * (1 / (g (i + 1) * Real.sqrt (g (i + 1))))) =
          1 / (g (i + 1) * Real.sqrt (g (i + 1))) := by
        field_simp [ne_of_gt hLpos, ne_of_gt hpipos]
      have hrhs : (L / (2 * Real.pi)) * (2 * (1 / Real.sqrt (g i) - 1 / Real.sqrt (g (i + 1)))) =
          (L / Real.pi) * (f i - f (i + 1)) := by
        dsimp only [f]
        field_simp [ne_of_gt hLpos, ne_of_gt hpipos]
      linarith
    have htail :
        (∑ i ∈ Finset.range n, 1 / (g (i + 1) * Real.sqrt (g (i + 1)))) ≤
          (L / Real.pi) * (f 0 - f n) := by
      calc
        (∑ i ∈ Finset.range n, 1 / (g (i + 1) * Real.sqrt (g (i + 1))))
            ≤ ∑ i ∈ Finset.range n, (L / Real.pi) * (f i - f (i + 1)) :=
              Finset.sum_le_sum fun i _ => hstep i
        _ = (L / Real.pi) * ∑ i ∈ Finset.range n, (f i - f (i + 1)) := (Finset.mul_sum _ _ _).symm
        _ = (L / Real.pi) * (f 0 - f n) := by rw [sum_shift_telescope]
    have hsqrt10_ge3 : (3 : ℝ) ≤ Real.sqrt 10 := by
      rw [Real.le_sqrt (by norm_num) (by norm_num)]
      norm_num
    have hsqrt10_pos : 0 < Real.sqrt 10 := by linarith
    have hg0 : g 0 = 10 := by
      dsimp only [g]
      simp only [Nat.cast_zero, mul_zero, zero_div, add_zero]
    have hf0 : f 0 ≤ 1 / 3 := by
      dsimp only [f]
      rw [hg0, one_div_le_one_div hsqrt10_pos (by norm_num)]
      exact hsqrt10_ge3
    have hfn_nn : 0 ≤ f n := by
      dsimp only [f]
      exact div_nonneg zero_le_one (Real.sqrt_nonneg _)
    have hterm0 : 1 / (g 0 * Real.sqrt (g 0)) ≤ 1 / 30 := by
      rw [hg0, one_div_le_one_div (by positivity) (by norm_num)]
      linarith
    have hLpi : L / Real.pi ≤ L / 3 := by
      rw [div_le_div_iff₀ hpipos (by norm_num)]
      nlinarith
    have htail2 : (L / Real.pi) * (f 0 - f n) ≤ L / 9 := by
      have h1 : f 0 - f n ≤ 1 / 3 := by linarith
      have h2 : (L / Real.pi) * (f 0 - f n) ≤ (L / Real.pi) * (1 / 3) :=
        mul_le_mul_of_nonneg_left h1 (div_nonneg (le_of_lt hLpos) (le_of_lt hpipos))
      nlinarith
    linarith

theorem Conjectures.TriangleLogSaving.K062 : (∀ (M : ℕ) (L CH : ℝ) (K H : Fin M → Fin M → ℂ) (ρ : Fin M → ℝ),
  2 ≤ L → 0 ≤ CH →
  let γ : Fin M → ℝ := fun i => 10 + 2 * Real.pi * (i.1 : ℝ) / L
  (∀ i : Fin M, 0 ≤ ρ i ∧ ρ i ≤ 1) →
  (∀ i : Fin M, (∑ j : Fin M, ‖K i j‖ ^ 2) ≤ ρ i) →
  (∀ i j : Fin M, ‖H i j‖ ≤ CH * Real.rpow (γ i + γ j) (-(3 / 2 : ℝ))) →
  ‖(∑ i : Fin M, H i i * ((ρ i : ℝ) : ℂ))
    - (∑ i : Fin M, ∑ j : Fin M, H i j * ((‖K i j‖ ^ 2 : ℝ) : ℂ))‖
    ≤ CH * L) := by
  intro M L CH K H ρ hL hCH
  dsimp only
  intro hρ hK hH
  set γ : Fin M → ℝ := fun i => 10 + 2 * Real.pi * (i.1 : ℝ) / L
  have hLpos : 0 < L := by linarith
  have hγ_pos : ∀ i : Fin M, 0 < γ i := by
    intro i
    dsimp only [γ]
    have hdiv : 0 ≤ 2 * Real.pi * (i.1 : ℝ) / L :=
      div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (le_of_lt Real.pi_pos)) (Nat.cast_nonneg i.1))
        (le_of_lt hLpos)
    linarith
  have hH_le_i : ∀ i j : Fin M, ‖H i j‖ ≤ CH * Real.rpow (γ i) (-(3 / 2 : ℝ)) := by
    intro i j
    refine le_trans (hH i j) ?_
    refine mul_le_mul_of_nonneg_left ?_ hCH
    exact Real.rpow_le_rpow_of_nonpos (hγ_pos i) (by linarith [hγ_pos j]) (by norm_num)
  have hterm1 : ‖∑ i : Fin M, H i i * ((ρ i : ℝ) : ℂ)‖ ≤
      CH * ∑ i : Fin M, Real.rpow (γ i) (-(3 / 2 : ℝ)) := by
    calc
      ‖∑ i : Fin M, H i i * ((ρ i : ℝ) : ℂ)‖
          ≤ ∑ i : Fin M, ‖H i i * ((ρ i : ℝ) : ℂ)‖ := norm_sum_le _ _
      _ ≤ ∑ i : Fin M, CH * Real.rpow (γ i) (-(3 / 2 : ℝ)) := by
            refine Finset.sum_le_sum fun i _ => ?_
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hρ i).1]
            have h1 : ‖H i i‖ * ρ i ≤ ‖H i i‖ * 1 :=
              mul_le_mul_of_nonneg_left (hρ i).2 (norm_nonneg _)
            linarith [hH_le_i i i]
      _ = CH * ∑ i : Fin M, Real.rpow (γ i) (-(3 / 2 : ℝ)) := (Finset.mul_sum _ _ _).symm
  have hterm2 : ‖∑ i : Fin M, ∑ j : Fin M, H i j * ((‖K i j‖ ^ 2 : ℝ) : ℂ)‖ ≤
      CH * ∑ i : Fin M, Real.rpow (γ i) (-(3 / 2 : ℝ)) := by
    calc
      ‖∑ i : Fin M, ∑ j : Fin M, H i j * ((‖K i j‖ ^ 2 : ℝ) : ℂ)‖
          ≤ ∑ i : Fin M, ‖∑ j : Fin M, H i j * ((‖K i j‖ ^ 2 : ℝ) : ℂ)‖ := norm_sum_le _ _
      _ ≤ ∑ i : Fin M, ∑ j : Fin M, ‖H i j * ((‖K i j‖ ^ 2 : ℝ) : ℂ)‖ :=
            Finset.sum_le_sum fun i _ => norm_sum_le _ _
      _ ≤ ∑ i : Fin M, CH * Real.rpow (γ i) (-(3 / 2 : ℝ)) := by
            refine Finset.sum_le_sum fun i _ => ?_
            have hinner :
                (∑ j : Fin M, ‖H i j * ((‖K i j‖ ^ 2 : ℝ) : ℂ)‖) ≤
                  (CH * Real.rpow (γ i) (-(3 / 2 : ℝ))) * ∑ j : Fin M, ‖K i j‖ ^ 2 := by
              rw [Finset.mul_sum]
              refine Finset.sum_le_sum fun j _ => ?_
              rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
              exact mul_le_mul_of_nonneg_right (hH_le_i i j) (sq_nonneg _)
            have hcoeff_nn : 0 ≤ CH * Real.rpow (γ i) (-(3 / 2 : ℝ)) :=
              mul_nonneg hCH (Real.rpow_nonneg (le_of_lt (hγ_pos i)) _)
            have hle_rho : (CH * Real.rpow (γ i) (-(3 / 2 : ℝ))) * (∑ j : Fin M, ‖K i j‖ ^ 2) ≤
                (CH * Real.rpow (γ i) (-(3 / 2 : ℝ))) * 1 :=
              mul_le_mul_of_nonneg_left (le_trans (hK i) (hρ i).2) hcoeff_nn
            linarith
      _ = CH * ∑ i : Fin M, Real.rpow (γ i) (-(3 / 2 : ℝ)) := (Finset.mul_sum _ _ _).symm
  have hsum_le : (∑ i : Fin M, Real.rpow (γ i) (-(3 / 2 : ℝ))) ≤ L / 4 :=
    sum_gamma_rpow_le L hL M
  have hnorm_sub :
      ‖(∑ i : Fin M, H i i * ((ρ i : ℝ) : ℂ))
        - (∑ i : Fin M, ∑ j : Fin M, H i j * ((‖K i j‖ ^ 2 : ℝ) : ℂ))‖
      ≤ ‖∑ i : Fin M, H i i * ((ρ i : ℝ) : ℂ)‖ +
        ‖∑ i : Fin M, ∑ j : Fin M, H i j * ((‖K i j‖ ^ 2 : ℝ) : ℂ)‖ :=
    norm_sub_le _ _
  nlinarith
