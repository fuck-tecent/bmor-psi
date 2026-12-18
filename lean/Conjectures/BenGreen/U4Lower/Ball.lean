import Mathlib
import Conjectures.BenGreen.U4Lower.GaussBall
import Conjectures.BenGreen.U4Lower.BallCubes

open Finset Real MeasureTheory

namespace Conjectures.BenGreen.U4Lower

open Classical

noncomputable section

/-! ### Part 5: Asymptotic helper lemmas & main exported theorem `exists_good_graph` -/

/-- Tail decay bounds as `p → ∞` for the 1D Gaussian truncation `T = ⌊p/(4d)⌋`, `t = C_lam / p`. -/
private lemma gaussian_tail_eps (d : ℕ) (hd : 3 ≤ d) (C_lam : ℝ) (hClam_pos : 0 < C_lam)
    (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∀ᶠ p : ℕ in Filter.atTop,
      let t := C_lam / (p : ℝ)
      let T := p / (4 * d)
      1 ≤ T ∧
      1 / Real.sqrt (Real.pi / t) ≤ ε ∧
      Real.exp (-t * (T : ℝ) ^ 2) / (t * (T : ℝ) * Real.sqrt (Real.pi / t)) ≤ ε ∧
      (T : ℝ) * Real.exp (-t * (T : ℝ) ^ 2) / Real.sqrt (Real.pi / t) ≤ ε := by
  have hT1 : ∀ᶠ p : ℕ in Filter.atTop, 8 * d ≤ p := Filter.eventually_ge_atTop _
  have hsqrt_big : ∀ᶠ p : ℕ in Filter.atTop,
      1 / Real.sqrt (Real.pi / (C_lam / (p : ℝ))) ≤ ε := by
    have ht : Filter.Tendsto (fun p : ℕ => 1 / Real.sqrt (Real.pi / (C_lam / (p : ℝ))))
        Filter.atTop (nhds 0) := by
      refine tendsto_const_nhds.div_atTop ?_
      refine Real.tendsto_sqrt_atTop.comp ?_
      have : (fun p : ℕ => Real.pi / (C_lam / (p : ℝ))) =
          (fun p : ℕ => (Real.pi / C_lam) * (p : ℝ)) := by
        ext p; field_simp
      rw [this]
      exact Filter.Tendsto.const_mul_atTop (by positivity) tendsto_natCast_atTop_atTop
    exact (ht.eventually (Iio_mem_nhds hε)).mono fun _ h => h.le
  have hexp_small : ∀ᶠ p : ℕ in Filter.atTop,
      (p : ℝ) * Real.exp (-(C_lam / (64 * (d : ℝ) ^ 2)) * (p : ℝ)) ≤
        ε * min (C_lam / (8 * (d : ℝ))) 1 := by
    let c0 : ℝ := C_lam / (64 * (d : ℝ) ^ 2)
    have hc0 : 0 < c0 := by positivity
    have hrhs : 0 < ε * min (C_lam / (8 * (d : ℝ))) 1 := by
      have : 0 < min (C_lam / (8 * (d : ℝ))) 1 := lt_min (by positivity) one_pos
      positivity
    have ht : Filter.Tendsto (fun p : ℕ => 4 / (c0 ^ 2 * (p : ℝ))) Filter.atTop (nhds 0) := by
      refine tendsto_const_nhds.div_atTop ?_
      exact Filter.Tendsto.const_mul_atTop (by positivity) tendsto_natCast_atTop_atTop
    filter_upwards [ht.eventually (Iio_mem_nhds hrhs), Filter.eventually_ge_atTop 1] with p hp hp1
    have h1 := sq_mul_exp_neg_le_four (c0 * (p : ℝ)) (by positivity)
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp1
    have h2 : (p : ℝ) * Real.exp (-c0 * (p : ℝ)) ≤ 4 / (c0 ^ 2 * (p : ℝ)) := by
      rw [le_div_iff₀ (by positivity)]
      have : (p : ℝ) * Real.exp (-c0 * (p : ℝ)) * (c0 ^ 2 * (p : ℝ)) =
          (c0 * (p : ℝ)) ^ 2 * Real.exp (-(c0 * (p : ℝ))) := by ring
      linarith
    exact le_trans h2 hp.le
  filter_upwards [hT1, hsqrt_big, hexp_small] with p hp8 hsq hexp
  have hp_pos : (0 : ℝ) < (p : ℝ) := by
    have : 0 < p := by omega
    exact_mod_cast this
  set t := C_lam / (p : ℝ)
  set T := p / (4 * d)
  have ht_pos : 0 < t := by positivity
  have hT_ge : 1 ≤ T := by
    have : 4 * d ≤ p := by omega
    exact Nat.div_pos this (by omega)
  have hT_real_lo : (p : ℝ) / (8 * (d : ℝ)) ≤ (T : ℝ) := by
    have hdiv : p ≤ 4 * d * T + 4 * d := by
      have := Nat.div_add_mod p (4 * d)
      have := Nat.mod_lt p (by omega : 0 < 4 * d)
      dsimp only [T]
      omega
    have h1 : (p : ℝ) ≤ 4 * (d : ℝ) * (T : ℝ) + 4 * (d : ℝ) := by exact_mod_cast hdiv
    have h2 : 4 * (d : ℝ) ≤ (p : ℝ) / 2 := by
      have : (8 * d : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp8
      linarith
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hT_real_hi : (T : ℝ) ≤ (p : ℝ) := by
    exact_mod_cast Nat.div_le_self p (4 * d)
  have htT_lo : C_lam / (8 * (d : ℝ)) ≤ t * (T : ℝ) := by
    have h1 : t * ((p : ℝ) / (8 * (d : ℝ))) = C_lam / (8 * (d : ℝ)) := by
      simp only [t]; field_simp [hp_pos.ne']
    rw [← h1]
    exact mul_le_mul_of_nonneg_left hT_real_lo ht_pos.le
  have htT2_lo : (C_lam / (64 * (d : ℝ) ^ 2)) * (p : ℝ) ≤ t * (T : ℝ) ^ 2 := by
    have hsqT : ((p : ℝ) / (8 * (d : ℝ))) ^ 2 ≤ (T : ℝ) ^ 2 := by
      have hnn : 0 ≤ (p : ℝ) / (8 * (d : ℝ)) := by positivity
      nlinarith [hT_real_lo, hnn]
    have h1 : t * ((p : ℝ) / (8 * (d : ℝ))) ^ 2 = (C_lam / (64 * (d : ℝ) ^ 2)) * (p : ℝ) := by
      simp only [t]; field_simp [hp_pos.ne']; ring
    rw [← h1]
    exact mul_le_mul_of_nonneg_left hsqT ht_pos.le
  have hexp_le : Real.exp (-t * (T : ℝ) ^ 2) ≤
      Real.exp (-(C_lam / (64 * (d : ℝ) ^ 2)) * (p : ℝ)) :=
    Real.exp_le_exp.mpr (by linarith)
  have hsqrt_pos : 0 < Real.sqrt (Real.pi / t) := Real.sqrt_pos.mpr (by positivity)
  have hsqrt_ge1 : (1 : ℝ) ≤ Real.sqrt (Real.pi / t) := by
    have : 1 / Real.sqrt (Real.pi / t) ≤ 1 := le_trans hsq hε1
    rwa [div_le_one hsqrt_pos] at this
  refine ⟨hT_ge, hsq, ?_, ?_⟩
  · have h1 : Real.exp (-t * (T : ℝ) ^ 2) / (t * (T : ℝ) * Real.sqrt (Real.pi / t)) ≤
        Real.exp (-(C_lam / (64 * (d : ℝ) ^ 2)) * (p : ℝ)) / (C_lam / (8 * (d : ℝ))) := by
      have hden : C_lam / (8 * (d : ℝ)) ≤ t * (T : ℝ) * Real.sqrt (Real.pi / t) := by
        have hcpos : 0 ≤ C_lam / (8 * (d : ℝ)) := by positivity
        nlinarith [htT_lo, hsqrt_ge1, hcpos]
      exact div_le_div₀ (Real.exp_pos _).le hexp_le (by positivity) hden
    have h2 : Real.exp (-(C_lam / (64 * (d : ℝ) ^ 2)) * (p : ℝ)) ≤
        (p : ℝ) * Real.exp (-(C_lam / (64 * (d : ℝ) ^ 2)) * (p : ℝ)) := by
      have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (by omega : 1 ≤ p)
      nlinarith [Real.exp_pos (-(C_lam / (64 * (d : ℝ) ^ 2)) * (p : ℝ))]
    have h3 : (p : ℝ) * Real.exp (-(C_lam / (64 * (d : ℝ) ^ 2)) * (p : ℝ)) ≤
        ε * (C_lam / (8 * (d : ℝ))) :=
      le_trans hexp (mul_le_mul_of_nonneg_left (min_le_left _ _) hε.le)
    exact le_trans h1 ((div_le_iff₀ (by positivity)).mpr (le_trans h2 h3))
  · have h1 : (T : ℝ) * Real.exp (-t * (T : ℝ) ^ 2) / Real.sqrt (Real.pi / t) ≤
        (p : ℝ) * Real.exp (-(C_lam / (64 * (d : ℝ) ^ 2)) * (p : ℝ)) := by
      rw [div_le_iff₀ hsqrt_pos]
      have h2 : (T : ℝ) * Real.exp (-t * (T : ℝ) ^ 2) ≤
          (p : ℝ) * Real.exp (-(C_lam / (64 * (d : ℝ) ^ 2)) * (p : ℝ)) :=
        mul_le_mul hT_real_hi hexp_le (Real.exp_pos _).le hp_pos.le
      have hnn : 0 ≤ (p : ℝ) * Real.exp (-(C_lam / (64 * (d : ℝ) ^ 2)) * (p : ℝ)) := by positivity
      nlinarith [h2, hsqrt_ge1, hnn]
    exact le_trans h1 (le_trans hexp (by nlinarith [min_le_right (C_lam / (8 * (d : ℝ))) 1]))

/-- Asymptotic bounds as `p → ∞` on the tilted 1D Gaussian moments `Z, S2, S4`. -/
private lemma gaussian_sum_asymptotics (d : ℕ) (hd : 3 ≤ d) (η : ℝ) (hη_pos : 0 < η) (hη_lt : η < 1 / 10) :
    let ρ : ℝ := 1 - η
    let C_lam : ℝ := ((d : ℝ) + 1) * Real.pi * Real.exp 1 / ((1 - 2 * η) * ρ)
    ∀ᶠ p : ℕ in Filter.atTop,
      12 * d < p ∧ 9 ≤ p ∧
      Real.exp (1 / 2) / Real.sqrt (p : ℝ) + Real.sqrt ρ ≤ Real.sqrt ((1 + ρ) / 2) ∧
      2 * Real.sqrt (2 * (d : ℝ) ^ 2 * (Real.pi * Real.exp 1) / ((p : ℝ) * ρ)) +
        2 * (d : ℝ) ^ 2 * (Real.pi * Real.exp 1) / ((p : ℝ) * ρ) ≤ η / 2 ∧
      (let t := C_lam / (p : ℝ)
       let T := p / (4 * d)
       let I_T := Finset.Ioo (-(T : ℤ)) (T : ℤ)
       let Z := ∑ a ∈ I_T, Real.exp (-t * (a : ℝ) ^ 2)
       let S2 := ∑ a ∈ I_T, (a : ℝ) ^ 2 * Real.exp (-t * (a : ℝ) ^ 2)
       let S4 := ∑ a ∈ I_T, (a : ℝ) ^ 4 * Real.exp (-t * (a : ℝ) ^ 2)
       1 ≤ T ∧
       (1 - η) * Real.sqrt (Real.pi / t) ≤ Z ∧
       (1 - 2.5 * η) / (2 * (1 - 2 * η) * t) ≤ S2 / Z ∧
       S2 / Z ≤ (1 - 1.5 * η) / (2 * (1 - 2 * η) * t) ∧
       S4 / Z ≤ 40 / t ^ 2) := by
  intro ρ C_lam
  have hρ0 : 0 < ρ := by simp only [ρ]; linarith
  have hρ1 : ρ < 1 := by simp only [ρ]; linarith
  have h12η : 0 < 1 - 2 * η := by linarith
  have hClam_pos : 0 < C_lam := by positivity
  have h1 : ∀ᶠ p : ℕ in Filter.atTop, 12 * d < p := Filter.eventually_gt_atTop _
  have h2 : ∀ᶠ p : ℕ in Filter.atTop, 9 ≤ p := Filter.eventually_ge_atTop _
  have h3 : ∀ᶠ p : ℕ in Filter.atTop,
      Real.exp (1 / 2) / Real.sqrt (p : ℝ) + Real.sqrt ρ ≤ Real.sqrt ((1 + ρ) / 2) := by
    have hlt : Real.sqrt ρ < Real.sqrt ((1 + ρ) / 2) :=
      Real.sqrt_lt_sqrt hρ0.le (by linarith)
    have htend : Filter.Tendsto (fun p : ℕ => Real.exp (1 / 2) / Real.sqrt (p : ℝ) + Real.sqrt ρ)
        Filter.atTop (nhds (0 + Real.sqrt ρ)) := by
      refine Filter.Tendsto.add ?_ tendsto_const_nhds
      refine tendsto_const_nhds.div_atTop ?_
      exact Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
    rw [zero_add] at htend
    exact (htend.eventually (Iio_mem_nhds hlt)).mono fun _ h => h.le
  have h4 : ∀ᶠ p : ℕ in Filter.atTop,
      2 * Real.sqrt (2 * (d : ℝ) ^ 2 * (Real.pi * Real.exp 1) / ((p : ℝ) * ρ)) +
        2 * (d : ℝ) ^ 2 * (Real.pi * Real.exp 1) / ((p : ℝ) * ρ) ≤ η / 2 := by
    have htend0 : Filter.Tendsto
        (fun p : ℕ => 2 * (d : ℝ) ^ 2 * (Real.pi * Real.exp 1) / ((p : ℝ) * ρ))
        Filter.atTop (nhds 0) := by
      refine tendsto_const_nhds.div_atTop ?_
      exact Filter.Tendsto.atTop_mul_const hρ0 tendsto_natCast_atTop_atTop
    have htend : Filter.Tendsto (fun p : ℕ =>
        2 * Real.sqrt (2 * (d : ℝ) ^ 2 * (Real.pi * Real.exp 1) / ((p : ℝ) * ρ)) +
          2 * (d : ℝ) ^ 2 * (Real.pi * Real.exp 1) / ((p : ℝ) * ρ))
        Filter.atTop (nhds (2 * Real.sqrt 0 + 0)) :=
      ((Real.continuous_sqrt.continuousAt.tendsto.comp htend0).const_mul 2).add htend0
    simp only [Real.sqrt_zero, mul_zero, add_zero] at htend
    exact (htend.eventually (Iio_mem_nhds (by linarith : (0 : ℝ) < η / 2))).mono fun _ h => h.le
  have h5 : ∀ᶠ p : ℕ in Filter.atTop,
      let t := C_lam / (p : ℝ)
      let T := p / (4 * d)
      let I_T := Finset.Ioo (-(T : ℤ)) (T : ℤ)
      let Z := ∑ a ∈ I_T, Real.exp (-t * (a : ℝ) ^ 2)
      let S2 := ∑ a ∈ I_T, (a : ℝ) ^ 2 * Real.exp (-t * (a : ℝ) ^ 2)
      let S4 := ∑ a ∈ I_T, (a : ℝ) ^ 4 * Real.exp (-t * (a : ℝ) ^ 2)
      1 ≤ T ∧
      (1 - η) * Real.sqrt (Real.pi / t) ≤ Z ∧
      (1 - 2.5 * η) / (2 * (1 - 2 * η) * t) ≤ S2 / Z ∧
      S2 / Z ≤ (1 - 1.5 * η) / (2 * (1 - 2 * η) * t) ∧
      S4 / Z ≤ 40 / t ^ 2 := by
    let ε : ℝ := η / 100
    have hε_pos : 0 < ε := by positivity
    have hε_le1 : ε ≤ 1 := by simp only [ε]; linarith
    filter_upwards [gaussian_tail_eps d hd C_lam hClam_pos ε hε_pos hε_le1,
      Filter.eventually_ge_atTop 1] with p hp hp1
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp1
    set t := C_lam / (p : ℝ)
    set T := p / (4 * d)
    set I_T := Finset.Ioo (-(T : ℤ)) (T : ℤ)
    set Z := ∑ a ∈ I_T, Real.exp (-t * (a : ℝ) ^ 2)
    set S2 := ∑ a ∈ I_T, (a : ℝ) ^ 2 * Real.exp (-t * (a : ℝ) ^ 2)
    set S4 := ∑ a ∈ I_T, (a : ℝ) ^ 4 * Real.exp (-t * (a : ℝ) ^ 2)
    have ht_pos : 0 < t := by positivity
    obtain ⟨hT1, hinv_sq, hexp_a, hexp_b⟩ := hp
    set Q := Real.sqrt (Real.pi / t)
    have hQ_pos : 0 < Q := Real.sqrt_pos.mpr (by positivity)
    have h1_le_εQ : 1 ≤ ε * Q := (div_le_iff₀ hQ_pos).mp hinv_sq
    have hexp_a' : Real.exp (-t * (T : ℝ) ^ 2) / (t * (T : ℝ)) ≤ ε * Q := by
      have := (div_le_iff₀ (by positivity : 0 < t * (T : ℝ) * Q)).mp hexp_a
      rw [div_le_iff₀ (by positivity : 0 < t * (T : ℝ))]
      linarith
    have hexp_b' : (T : ℝ) * Real.exp (-t * (T : ℝ) ^ 2) ≤ ε * Q :=
      (div_le_iff₀ hQ_pos).mp hexp_b
    have hZ_lo : (1 - 2 * ε) * Q ≤ Z := by
      have := sum_Ioo_exp_neg_mul_sq_ge t ht_pos T hT1
      linarith
    have hZ_hi : Z ≤ (1 + ε) * Q := by
      have := sum_Ioo_exp_neg_mul_sq_le t ht_pos T
      linarith
    have hZ_pos : 0 < Z := by
      have : 0 < 1 - 2 * ε := by simp only [ε]; linarith
      exact lt_of_lt_of_le (mul_pos this hQ_pos) hZ_lo
    have hint0_hi : 2 * ∫ x in (0 : ℝ)..(T : ℝ), Real.exp (-t * x ^ 2) ≤ Q := by
      rw [intervalIntegral.integral_of_le (Nat.cast_nonneg T)]
      have h1 : ∫ x in Set.Ioc (0 : ℝ) (T : ℝ), Real.exp (-t * x ^ 2) ≤
          ∫ x in Set.Ioi (0 : ℝ), Real.exp (-t * x ^ 2) :=
        setIntegral_mono_set (integrableOn_Ioi_exp_neg_mul_sq_iff.mpr ht_pos)
          (ae_of_all _ fun _ => (Real.exp_pos _).le)
          (Filter.Eventually.of_forall fun _ hx => hx.1)
      rw [integral_gaussian_Ioi t] at h1
      linarith
    have hint0_lo : (1 - ε) * Q ≤ 2 * ∫ x in (0 : ℝ)..(T : ℝ), Real.exp (-t * x ^ 2) := by
      have h1 := integral_exp_neg_mul_sq_ge t ht_pos T hT1
      have h2 : 2 * (Real.exp (-t * (T : ℝ) ^ 2) / (2 * t * (T : ℝ))) =
          Real.exp (-t * (T : ℝ) ^ 2) / (t * (T : ℝ)) := by ring
      linarith
    have hint2_eq : 2 * ∫ x in (0 : ℝ)..(T : ℝ), x ^ 2 * Real.exp (-t * x ^ 2) =
        (2 * ∫ x in (0 : ℝ)..(T : ℝ), Real.exp (-t * x ^ 2)) / (2 * t) -
          ((T : ℝ) * Real.exp (-t * (T : ℝ) ^ 2)) / t := by
      rw [integral_sq_exp_neg_mul_sq t ht_pos T]; ring
    have hS2_approx := sum_Ioo_sq_exp_neg_mul_sq_approx t ht_pos T hT1
    rw [abs_le] at hS2_approx
    have hS2_lo : (1 - 20 * ε) * (Q / (2 * t)) ≤ S2 := by
      have h1 : (1 - ε) * Q / (2 * t) - (ε * Q) / t - 8 * (ε * Q) / t ≤ S2 := by
        have ha : (1 - ε) * Q / (2 * t) ≤
            (2 * ∫ x in (0 : ℝ)..(T : ℝ), Real.exp (-t * x ^ 2)) / (2 * t) :=
          div_le_div_of_nonneg_right hint0_lo (by positivity)
        have hb : (T : ℝ) * Real.exp (-t * (T : ℝ) ^ 2) / t ≤ (ε * Q) / t :=
          div_le_div_of_nonneg_right hexp_b' ht_pos.le
        have hc : 8 / t ≤ 8 * (ε * Q) / t :=
          div_le_div_of_nonneg_right (by linarith) ht_pos.le
        linarith [hS2_approx.1, hint2_eq]
      have h2 : (1 - ε) * Q / (2 * t) - (ε * Q) / t - 8 * (ε * Q) / t =
          (1 - 19 * ε) * (Q / (2 * t)) := by ring
      have : 0 ≤ ε * (Q / (2 * t)) := by positivity
      linarith
    have hS2_hi : S2 ≤ (1 + 20 * ε) * (Q / (2 * t)) := by
      have h1 : S2 ≤ Q / (2 * t) + 8 * (ε * Q) / t := by
        have ha : (2 * ∫ x in (0 : ℝ)..(T : ℝ), Real.exp (-t * x ^ 2)) / (2 * t) ≤ Q / (2 * t) :=
          div_le_div_of_nonneg_right hint0_hi (by positivity)
        have hb : 0 ≤ (T : ℝ) * Real.exp (-t * (T : ℝ) ^ 2) / t := by positivity
        have hc : 8 / t ≤ 8 * (ε * Q) / t :=
          div_le_div_of_nonneg_right (by linarith) ht_pos.le
        linarith [hS2_approx.2, hint2_eq]
      have h2 : Q / (2 * t) + 8 * (ε * Q) / t = (1 + 16 * ε) * (Q / (2 * t)) := by ring
      have : 0 ≤ ε * (Q / (2 * t)) := by positivity
      linarith
    have hden_pos : 0 < 2 * (1 - 2 * η) * t := by positivity
    have hratio_lo : (1 - 2.5 * η) / (2 * (1 - 2 * η) * t) ≤ S2 / Z := by
      rw [div_le_div_iff₀ hden_pos hZ_pos]
      have h1 : (1 - 2.5 * η) * Z ≤ (1 - 2.5 * η) * ((1 + ε) * Q) :=
        mul_le_mul_of_nonneg_left hZ_hi (by linarith)
      have h2 : (1 - 20 * ε) * (Q / (2 * t)) * (2 * (1 - 2 * η) * t) =
          (1 - 20 * ε) * (1 - 2 * η) * Q := by
        field_simp [ht_pos.ne']
      have h3 : (1 - 2.5 * η) * (1 + ε) ≤ (1 - 20 * ε) * (1 - 2 * η) := by
        have hsq : 0 ≤ η ^ 2 := sq_nonneg η
        have hε_eq : ε = η / 100 := rfl
        rw [hε_eq]
        have hdiff : (1 - 20 * (η / 100)) * (1 - 2 * η) - (1 - 2.5 * η) * (1 + η / 100) =
            (0.29 + 0.425 * η) * η := by ring
        have hpos : 0 ≤ (0.29 + 0.425 * η) * η := mul_nonneg (by linarith) hη_pos.le
        linarith
      have h4 : (1 - 2.5 * η) * ((1 + ε) * Q) ≤ (1 - 20 * ε) * (1 - 2 * η) * Q := by
        simpa only [mul_assoc] using mul_le_mul_of_nonneg_right h3 hQ_pos.le
      have h5 : (1 - 20 * ε) * (Q / (2 * t)) * (2 * (1 - 2 * η) * t) ≤
          S2 * (2 * (1 - 2 * η) * t) :=
        mul_le_mul_of_nonneg_right hS2_lo hden_pos.le
      linarith
    have hratio_hi : S2 / Z ≤ (1 - 1.5 * η) / (2 * (1 - 2 * η) * t) := by
      rw [div_le_div_iff₀ hZ_pos hden_pos]
      have h1 : (1 - 1.5 * η) * ((1 - 2 * ε) * Q) ≤ (1 - 1.5 * η) * Z :=
        mul_le_mul_of_nonneg_left hZ_lo (by linarith)
      have h2 : (1 + 20 * ε) * (Q / (2 * t)) * (2 * (1 - 2 * η) * t) =
          (1 + 20 * ε) * (1 - 2 * η) * Q := by
        field_simp [ht_pos.ne']
      have h3 : (1 + 20 * ε) * (1 - 2 * η) ≤ (1 - 1.5 * η) * (1 - 2 * ε) := by
        have hε_eq : ε = η / 100 := rfl
        rw [hε_eq]
        have hdiff : (1 - 1.5 * η) * (1 - 2 * (η / 100)) - (1 + 20 * (η / 100)) * (1 - 2 * η) =
            (0.28 + 0.43 * η) * η := by ring
        have hpos : 0 ≤ (0.28 + 0.43 * η) * η := mul_nonneg (by linarith) hη_pos.le
        linarith
      have h4 : (1 + 20 * ε) * (1 - 2 * η) * Q ≤ (1 - 1.5 * η) * ((1 - 2 * ε) * Q) := by
        simpa only [mul_assoc] using mul_le_mul_of_nonneg_right h3 hQ_pos.le
      have h5 : S2 * (2 * (1 - 2 * η) * t) ≤
          (1 + 20 * ε) * (Q / (2 * t)) * (2 * (1 - 2 * η) * t) :=
        mul_le_mul_of_nonneg_right hS2_hi hden_pos.le
      linarith
    have hS4_le : S4 / Z ≤ 40 / t ^ 2 := by
      have h1 := sum_Ioo_pow4_exp_neg_mul_sq_le t ht_pos T
      have hsq2 : Real.sqrt (Real.pi / (t / 2)) = Real.sqrt 2 * Q := by
        simp only [Q]
        rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
        congr 1; ring
      rw [hsq2] at h1
      have hsqrt2 : Real.sqrt 2 < 1.5 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
      have h1_le_Q : 1 + Real.sqrt 2 * Q ≤ 2 * Q := by
        have hQ1 : 1 ≤ Q := by
          have : ε * Q ≤ 1 * Q := mul_le_mul_of_nonneg_right hε_le1 hQ_pos.le
          linarith
        have hsqQ : Real.sqrt 2 * Q ≤ 1.5 * Q := mul_le_mul_of_nonneg_right hsqrt2.le hQ_pos.le
        have hhalf : 1 ≤ 0.5 * Q ∨ 0.5 * Q < 1 := le_or_gt 1 (0.5 * Q)
        have hQ2 : 2 ≤ Q := by
          have hε_half : ε ≤ 1 / 2 := by simp only [ε]; linarith
          have : ε * Q ≤ (1 / 2) * Q := mul_le_mul_of_nonneg_right hε_half hQ_pos.le
          linarith
        linarith
      have hS4_hi : S4 ≤ (32 / t ^ 2) * Q := by
        calc S4 ≤ (16 / t ^ 2) * (1 + Real.sqrt 2 * Q) := h1
          _ ≤ (16 / t ^ 2) * (2 * Q) := mul_le_mul_of_nonneg_left h1_le_Q (by positivity)
          _ = (32 / t ^ 2) * Q := by ring
      have hZ_half : (0.9 : ℝ) * Q ≤ Z := by
        have h09 : (0.9 : ℝ) ≤ 1 - 2 * ε := by simp only [ε]; linarith
        exact le_trans (mul_le_mul_of_nonneg_right h09 hQ_pos.le) hZ_lo
      rw [div_le_div_iff₀ hZ_pos (sq_pos_of_pos ht_pos)]
      have h32 : (32 / t ^ 2) * Q * t ^ 2 = 32 * Q := by field_simp [ht_pos.ne']
      have h40 : 32 * Q ≤ 40 * ((0.9 : ℝ) * Q) := by linarith
      have hS4t : S4 * t ^ 2 ≤ 32 * Q := by
        have := mul_le_mul_of_nonneg_right hS4_hi (sq_nonneg t)
        linarith
      linarith [mul_le_mul_of_nonneg_left hZ_half (by norm_num : (0 : ℝ) ≤ 40)]
    refine ⟨hT1, ?_, hratio_lo, hratio_hi, hS4_le⟩
    have hη2 : 1 - η ≤ 1 - 2 * ε := by simp only [ε]; linarith
    exact le_trans (mul_le_mul_of_nonneg_right hη2 hQ_pos.le) hZ_lo
  filter_upwards [h1, h2, h3, h4, h5] with p hp1 hp2 hp3 hp4 hp5
  exact ⟨hp1, hp2, hp3, hp4, hp5⟩

/-- Dimension threshold `n₀` for fixed prime `p` ensuring concentration, near-orthogonality,
and low collision probability in `exists_good_graph`. -/
private lemma good_graph_n0_asymptotics (d p : ℕ) (hp2 : 2 ≤ p)
    (η ρ q q_eff t : ℝ) (hη_pos : 0 < η) (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hq0 : 0 < q) (hq_lt_eff : q < q_eff) (_ht_pos : 0 < t) :
    let ρ₁ : ℝ := (1 + ρ) / 2
    ∀ᶠ n : ℕ in Filter.atTop,
      1 ≤ n ∧
      (1 / (p : ℝ) ^ n) + (2 : ℝ) ^ d * ρ₁ ^ n ≤ 1 / 2 ∧
      8 * (q / q_eff) ^ n ≤ 1 ∧
      ((2 * n * (d + 1) : ℕ) : ℝ) * (40 / t ^ 2) ≤
        (1 / 2) * (0.5 * η * ((n : ℝ) * (p : ℝ) * ρ / (Real.pi * Real.exp 1))) ^ 2 ∧
      ((d * (d + 1) : ℕ) : ℝ) * ((1 - η) * ((n : ℝ) * (p : ℝ) * ρ / (Real.pi * Real.exp 1))) ^ 2 ≤
        (2 * n : ℝ) * ((η / (4 * ((d + 1 : ℕ) : ℝ) ^ 2)) *
          ((n : ℝ) * (p : ℝ) * ρ / (Real.pi * Real.exp 1))) ^ 2 := by
  intro ρ₁
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  have hρ₁_pos : 0 < ρ₁ := by simp only [ρ₁]; linarith
  have hρ₁_lt1 : ρ₁ < 1 := by simp only [ρ₁]; linarith
  have hq_eff_pos : 0 < q_eff := lt_trans hq0 hq_lt_eff
  have hq_ratio : q / q_eff < 1 := (div_lt_one hq_eff_pos).mpr hq_lt_eff
  have ha : ∀ᶠ n : ℕ in Filter.atTop, 1 ≤ n := Filter.eventually_ge_atTop 1
  have hb : ∀ᶠ n : ℕ in Filter.atTop, (1 / (p : ℝ) ^ n) + (2 : ℝ) ^ d * ρ₁ ^ n ≤ 1 / 2 := by
    have hp_inv : (p : ℝ)⁻¹ < 1 := by
      have : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 1 < p)
      exact inv_lt_one_of_one_lt₀ this
    have h1 : Filter.Tendsto (fun n : ℕ => ((p : ℝ)⁻¹) ^ n) Filter.atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hp_inv
    have h2 : Filter.Tendsto (fun n : ℕ => (2 : ℝ) ^ d * ρ₁ ^ n) Filter.atTop (nhds 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hρ₁_pos.le hρ₁_lt1).const_mul ((2 : ℝ) ^ d)
    have hsum : Filter.Tendsto (fun n : ℕ => (1 / (p : ℝ) ^ n) + (2 : ℝ) ^ d * ρ₁ ^ n)
        Filter.atTop (nhds 0) := by
      have heq : (fun n : ℕ => (1 / (p : ℝ) ^ n) + (2 : ℝ) ^ d * ρ₁ ^ n) =
          (fun n : ℕ => ((p : ℝ)⁻¹) ^ n + (2 : ℝ) ^ d * ρ₁ ^ n) := by
        ext n; rw [one_div, inv_pow]
      rw [heq]; simpa using h1.add h2
    exact (hsum.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).mono fun _ h => h.le
  have hc : ∀ᶠ n : ℕ in Filter.atTop, 8 * (q / q_eff) ^ n ≤ 1 := by
    have ht : Filter.Tendsto (fun n : ℕ => 8 * (q / q_eff) ^ n) Filter.atTop (nhds 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hq0.le hq_eff_pos.le) hq_ratio).const_mul 8
    exact (ht.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1))).mono fun _ h => h.le
  have hd_var : ∀ᶠ n : ℕ in Filter.atTop,
      ((2 * n * (d + 1) : ℕ) : ℝ) * (40 / t ^ 2) ≤
        (1 / 2) * (0.5 * η * ((n : ℝ) * (p : ℝ) * ρ / (Real.pi * Real.exp 1))) ^ 2 := by
    let A_c : ℝ := 2 * ((d + 1 : ℕ) : ℝ) * (40 / t ^ 2)
    let B_c : ℝ := (1 / 2) * (0.5 * η * ((p : ℝ) * ρ / (Real.pi * Real.exp 1))) ^ 2
    have hBc : 0 < B_c := by positivity
    have hN : ∀ᶠ n : ℕ in Filter.atTop, A_c / B_c ≤ (n : ℝ) :=
      tendsto_natCast_atTop_atTop.eventually (Filter.eventually_ge_atTop (A_c / B_c))
    filter_upwards [hN] with n hn
    have h1 : A_c ≤ B_c * (n : ℝ) := by rwa [div_le_iff₀ hBc, mul_comm] at hn
    have h2 : A_c * (n : ℝ) ≤ B_c * (n : ℝ) ^ 2 := by
      have := mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg n)
      linarith
    have hL : ((2 * n * (d + 1) : ℕ) : ℝ) * (40 / t ^ 2) = A_c * (n : ℝ) := by
      simp only [A_c]; push_cast; ring
    have hR : (1 / 2) * (0.5 * η * ((n : ℝ) * (p : ℝ) * ρ / (Real.pi * Real.exp 1))) ^ 2 =
        B_c * (n : ℝ) ^ 2 := by
      simp only [B_c]; ring
    rw [hL, hR]; exact h2
  have he_orth : ∀ᶠ n : ℕ in Filter.atTop,
      ((d * (d + 1) : ℕ) : ℝ) * ((1 - η) * ((n : ℝ) * (p : ℝ) * ρ / (Real.pi * Real.exp 1))) ^ 2 ≤
        (2 * n : ℝ) * ((η / (4 * ((d + 1 : ℕ) : ℝ) ^ 2)) *
          ((n : ℝ) * (p : ℝ) * ρ / (Real.pi * Real.exp 1))) ^ 2 := by
    let C_lhs : ℝ := ((d * (d + 1) : ℕ) : ℝ) * (1 - η) ^ 2
    let C_rhs : ℝ := 2 * (η / (4 * ((d + 1 : ℕ) : ℝ) ^ 2)) ^ 2
    have hCrhs : 0 < C_rhs := by positivity
    have hN : ∀ᶠ n : ℕ in Filter.atTop, C_lhs / C_rhs ≤ (n : ℝ) :=
      tendsto_natCast_atTop_atTop.eventually (Filter.eventually_ge_atTop (C_lhs / C_rhs))
    filter_upwards [hN] with n hn
    have h1 : C_lhs ≤ C_rhs * (n : ℝ) := by rwa [div_le_iff₀ hCrhs, mul_comm] at hn
    set R2 := (n : ℝ) * (p : ℝ) * ρ / (Real.pi * Real.exp 1)
    have hL : ((d * (d + 1) : ℕ) : ℝ) * ((1 - η) * R2) ^ 2 = C_lhs * R2 ^ 2 := by
      simp only [C_lhs]; ring
    have hR : (2 * n : ℝ) * ((η / (4 * ((d + 1 : ℕ) : ℝ) ^ 2)) * R2) ^ 2 =
        (C_rhs * (n : ℝ)) * R2 ^ 2 := by
      simp only [C_rhs]; ring
    rw [hL, hR]
    exact mul_le_mul_of_nonneg_right h1 (sq_nonneg R2)
  filter_upwards [ha, hb, hc, hd_var, he_orth] with n h1 h2 h3 h4 h5
  exact ⟨h1, h2, h3, h4, h5⟩

/-- Main construction of Module 1: for any `d ≥ 3` and `0 < q < 4^d / (d + 1)^(d + 1)`, for all
sufficiently large primes `p` and sufficiently large dimensions `n`, there exist `A ⊆ (ZMod p)^n`
and `g : (ZMod p)^n → (ZMod p)^n` with at least `q^n * (p^n)^(d+1)` affine `d`-cubes and at most
`(2√p)^(n + m)` graph intersections with any affine subspace of dimension `≤ n + m`. -/
theorem exists_good_graph (d : ℕ) (hd : 3 ≤ d) (q : ℝ) (hq0 : 0 < q)
    (hq : q < (4 : ℝ) ^ d / ((d : ℝ) + 1) ^ (d + 1)) :
    ∃ p₀ : ℕ, ∀ (p : ℕ) [Fact p.Prime], p₀ ≤ p →
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
    ∃ (A : Finset (Fin n → ZMod p)) (g : (Fin n → ZMod p) → (Fin n → ZMod p)),
      q ^ n * ((p : ℝ) ^ n) ^ (d + 1) ≤
        ((Finset.univ.filter fun p_xh : (Fin n → ZMod p) × (Fin d → Fin n → ZMod p) =>
          isAffineCubeOn d A g p_xh.1 p_xh.2).card : ℝ) ∧
      ∀ (m : ℕ), m ≤ n →
        ∀ (v0 : (Fin n → ZMod p) × (Fin n → ZMod p))
          (W : Submodule (ZMod p) ((Fin n → ZMod p) × (Fin n → ZMod p))),
          Module.finrank (ZMod p) W ≤ n + m →
          ((A.filter fun x => (x, g x) - v0 ∈ W).card : ℝ) ≤ (2 * Real.sqrt (p : ℝ)) ^ (n + m) := by
  -- Step 1: Choose `η ∈ (0, 1/10)` and `ρ = 1 - η` so `q_eff > q`.
  have hq_lim : Filter.Tendsto
      (fun x : ℝ => (4 : ℝ) ^ d *
        (Real.exp (-2 * x) * (1 - x) ^ 2 * (1 - 2 * x) * (1 - x) / ((d : ℝ) + 1)) ^ (d + 1))
      (nhds 0) (nhds ((4 : ℝ) ^ d / ((d : ℝ) + 1) ^ (d + 1))) := by
    have h1 : Continuous (fun x : ℝ => (4 : ℝ) ^ d *
        (Real.exp (-2 * x) * (1 - x) ^ 2 * (1 - 2 * x) * (1 - x) / ((d : ℝ) + 1)) ^ (d + 1)) := by
      fun_prop
    have h0 := h1.continuousAt.tendsto (x := (0 : ℝ))
    simpa [div_pow, one_pow, div_eq_mul_inv] using h0
  have hev := (hq_lim.eventually (Ioi_mem_nhds hq)).and
    ((continuous_id.continuousAt.tendsto (x := (0 : ℝ))).eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 10)))
  obtain ⟨η, hη_pos, hη_q, hη_lt⟩ :
      ∃ η : ℝ, 0 < η ∧
        q < (4 : ℝ) ^ d *
          (Real.exp (-2 * η) * (1 - η) ^ 2 * (1 - 2 * η) * (1 - η) / ((d : ℝ) + 1)) ^ (d + 1) ∧
        η < 1 / 10 := by
    rw [Metric.eventually_nhds_iff] at hev
    obtain ⟨ε, hε, hmem⟩ := hev
    refine ⟨min (ε / 2) (1 / 20), by positivity, ?_, by linarith [min_le_right (ε / 2) (1 / 20)]⟩
    have hdist : dist (min (ε / 2) (1 / 20)) 0 < ε := by
      rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)]
      linarith [min_le_left (ε / 2) (1 / 20)]
    exact (hmem hdist).1
  let ρ : ℝ := 1 - η
  have hρ0 : 0 < ρ := by simp only [ρ]; linarith
  have hρ1 : ρ < 1 := by simp only [ρ]; linarith
  let q_eff : ℝ := (4 : ℝ) ^ d *
    (Real.exp (-2 * η) * (1 - η) ^ 2 * (1 - 2 * η) * ρ / ((d : ℝ) + 1)) ^ (d + 1)
  have hq_lt_eff : q < q_eff := hη_q
  let C_lam : ℝ := ((d : ℝ) + 1) * Real.pi * Real.exp 1 / ((1 - 2 * η) * ρ)
  have hClam_pos : 0 < C_lam := by
    have : 0 < 1 - 2 * η := by linarith
    positivity
  have hp_event := gaussian_sum_asymptotics d hd η hη_pos hη_lt
  -- Extract `p₀` from `hp_event`.
  rw [Filter.eventually_atTop] at hp_event
  obtain ⟨p₀, hp₀⟩ := hp_event
  refine ⟨max p₀ 13, fun p hp_prime hp_ge => ?_⟩
  have hp_spec := hp₀ p (le_trans (le_max_left _ _) hp_ge)
  obtain ⟨hp12d, hp9, hp_ball_rad, hp_noise_coeff, hp_gauss⟩ := hp_spec
  set t := C_lam / (p : ℝ)
  set T := p / (4 * d)
  set I_T := Finset.Ioo (-(T : ℤ)) (T : ℤ)
  set Z := ∑ a ∈ I_T, Real.exp (-t * (a : ℝ) ^ 2)
  set S2 := ∑ a ∈ I_T, (a : ℝ) ^ 2 * Real.exp (-t * (a : ℝ) ^ 2)
  set S4 := ∑ a ∈ I_T, (a : ℝ) ^ 4 * Real.exp (-t * (a : ℝ) ^ 2)
  obtain ⟨hT1, hZ_ge, hS2_lo, hS2_hi, hS4_le⟩ := hp_gauss
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_prime.out.pos
  have ht_pos : 0 < t := by positivity
  -- Step 2: Choose `n₀` large enough (depending on `d, η, ρ, q, q_eff, p`) so that for all `n ≥ n₀`:
  -- (a) `n ≥ 1`,
  -- (b) Chebyshev variance bound holds,
  -- (c) Near-orthogonality Markov bound holds,
  -- (d) `(1/4) * q_eff^n ≥ 2 * q^n` (i.e. `q^n ≤ (1/8) q_eff^n`),
  -- (e) Collision probability `p^{-n} + 2^d * ((1+ρ)/2)^n ≤ 1/2`.
  let ρ₁ : ℝ := (1 + ρ) / 2
  have hn_event := good_graph_n0_asymptotics d p hp_prime.out.two_le η ρ q q_eff t hη_pos hρ0 hρ1
    hq0 hq_lt_eff ht_pos
  rw [Filter.eventually_atTop] at hn_event
  obtain ⟨n₀, hn₀⟩ := hn_event
  refine ⟨n₀, fun n hn => ?_⟩
  obtain ⟨hn1, hcoll_small, hq_gap, hvar_ok, horth_ok⟩ := hn₀ n hn
  let R2 : ℝ := (n : ℝ) * (p : ℝ) * ρ / (Real.pi * Real.exp 1)
  have hR2_pos : 0 < R2 := by
    have : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
    positivity
  let B : Finset (Fin (2 * n) → ZMod p) := (intBall p n R2).image (zmodCastVec p (2 * n))
  let M : ℕ := 2 * n * (d + 1)
  have hM1 : 1 ≤ M := Nat.mul_pos (by omega) (by omega)
  -- Step 3: Verify `S_ann` lower bound via `tilted_annulus_card_ge`.
  have hM_eq_t : (M : ℝ) = 2 * (1 - 2 * η) * t * R2 := by
    simp only [M, t, C_lam, R2]
    have h1 : 1 - 2 * η ≠ 0 := by linarith
    field_simp [hp_pos.ne', hρ0.ne', Real.pi_ne_zero, (Real.exp_pos 1).ne', h1]
    push_cast; ring
  have hmu_lo : (1 - 2.5 * η) * R2 / (M : ℝ) ≤ S2 / Z := by
    have h1 : (1 - 2.5 * η) * R2 / (M : ℝ) = (1 - 2.5 * η) / (2 * (1 - 2 * η) * t) := by
      rw [hM_eq_t]; field_simp [hR2_pos.ne', ht_pos.ne', (by linarith : 1 - 2 * η ≠ 0)]
    rw [h1]; exact hS2_lo
  have hmu_hi : S2 / Z ≤ (1 - 1.5 * η) * R2 / (M : ℝ) := by
    have h1 : (1 - 1.5 * η) * R2 / (M : ℝ) = (1 - 1.5 * η) / (2 * (1 - 2 * η) * t) := by
      rw [hM_eq_t]; field_simp [hR2_pos.ne', ht_pos.ne', (by linarith : 1 - 2 * η ≠ 0)]
    rw [h1]; exact hS2_hi
  have hvar_le : (M : ℝ) * (S4 / Z) ≤ (1 / 2) * (0.5 * η * R2) ^ 2 := by
    calc (M : ℝ) * (S4 / Z) ≤ (M : ℝ) * (40 / t ^ 2) :=
          mul_le_mul_of_nonneg_left hS4_le (Nat.cast_nonneg M)
      _ ≤ (1 / 2) * (0.5 * η * R2) ^ 2 := hvar_ok
  have hSann_flat := tilted_annulus_card_ge M T hM1 hT1 t ht_pos R2 η hR2_pos hη_pos
    (by linarith) hmu_lo hmu_hi hvar_le
  -- Transport `S_ann` from `Fin M` to `Fin (d + 1) × Fin (2 * n)` via equivalence.
  let eM : Fin (d + 1) × Fin (2 * n) ≃ Fin M :=
    (finProdFinEquiv).trans (finCongr (by simp only [M]; ring))
  let S_ann := (Fintype.piFinset fun _ : Fin (d + 1) × Fin (2 * n) => I_T).filter fun v =>
    ∑ a : Fin (d + 1), ∑ i : Fin (2 * n), ((v (a, i) : ℝ) ^ 2) ≤ (1 - η) * R2
  have hSann_eq : S_ann.card =
      ((Fintype.piFinset fun _ : Fin M => I_T).filter fun v =>
        ∑ k : Fin M, ((v k : ℝ) ^ 2) ≤ (1 - η) * R2).card := by
    refine Finset.card_nbij (fun v k => v (eM.symm k)) ?_ ?_ ?_
    · intro v hv
      rw [Finset.mem_coe, Finset.mem_filter] at hv ⊢
      refine ⟨Fintype.mem_piFinset.mpr fun k => Fintype.mem_piFinset.mp hv.1 (eM.symm k), ?_⟩
      have hsum : ∑ k : Fin M, ((v (eM.symm k) : ℝ) ^ 2) =
          ∑ a : Fin (d + 1), ∑ i : Fin (2 * n), ((v (a, i) : ℝ) ^ 2) := by
        rw [Equiv.sum_comp eM.symm (fun p => (v p : ℝ) ^ 2), Fintype.sum_prod_type]
      rw [hsum]; exact hv.2
    · intro v1 _ v2 _ heq
      ext p
      have := congrFun heq (eM p)
      simpa using this
    · intro w hw
      rw [Finset.mem_coe, Finset.mem_filter] at hw
      refine ⟨fun p => w (eM p), ?_, by ext k; simp⟩
      rw [Finset.mem_coe, Finset.mem_filter]
      refine ⟨Fintype.mem_piFinset.mpr fun p => Fintype.mem_piFinset.mp hw.1 (eM p), ?_⟩
      have hsum : ∑ a : Fin (d + 1), ∑ i : Fin (2 * n), ((w (eM (a, i)) : ℝ) ^ 2) =
          ∑ k : Fin M, ((w k : ℝ) ^ 2) := by
        rw [← Fintype.sum_prod_type (fun p : Fin (d + 1) × Fin (2 * n) => (w (eM p) : ℝ) ^ 2),
          Equiv.sum_comp eM (fun k => (w k : ℝ) ^ 2)]
      rw [hsum]; exact hw.2
  -- Step 4: Near-orthogonality + parity injection give `|cubes| ≥ 2 * q^n * (p^n)^(d+1)`.
  let δ_ip : ℝ := (η / (4 * ((d + 1 : ℕ) : ℝ) ^ 2)) * R2
  let S_good := S_ann.filter fun v =>
    ∀ a b : Fin (d + 1), a ≠ b →
      |∑ i : Fin (2 * n), (v (a, i) : ℝ) * (v (b, i) : ℝ)| ≤ δ_ip
  have hSgood_ge : (S_ann.card : ℝ) / 2 ≤ (S_good.card : ℝ) :=
    near_orthogonal_card_ge d n T hn1 ((1 - η) * R2) δ_ip (mul_pos (by linarith : (0 : ℝ) < 1 - η) hR2_pos)
      (by positivity) horth_ok
  have hnoise : 2 * Real.sqrt (2 * (n : ℝ) * (d : ℝ) ^ 2) * Real.sqrt R2 +
      2 * (n : ℝ) * (d : ℝ) ^ 2 ≤ (η / 2) * R2 := by
    have h1 : 2 * (n : ℝ) * (d : ℝ) ^ 2 / R2 =
        2 * (d : ℝ) ^ 2 * (Real.pi * Real.exp 1) / ((p : ℝ) * ρ) := by
      simp only [R2]
      have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
      field_simp [hn_ne, hp_pos.ne', hρ0.ne', Real.pi_ne_zero, (Real.exp_pos 1).ne']
    have h2 : 2 * Real.sqrt (2 * (n : ℝ) * (d : ℝ) ^ 2) * Real.sqrt R2 / R2 =
        2 * Real.sqrt (2 * (d : ℝ) ^ 2 * (Real.pi * Real.exp 1) / ((p : ℝ) * ρ)) := by
      rw [← h1]
      have hsqR : Real.sqrt R2 / R2 = 1 / Real.sqrt R2 := by
        have hpos : 0 < Real.sqrt R2 := Real.sqrt_pos.mpr hR2_pos
        rw [div_eq_div_iff hR2_pos.ne' hpos.ne', one_mul, Real.mul_self_sqrt hR2_pos.le]
      rw [mul_div_assoc, hsqR, mul_one_div, mul_div_assoc, ← Real.sqrt_div (by positivity)]
    have hdiv : (2 * Real.sqrt (2 * (n : ℝ) * (d : ℝ) ^ 2) * Real.sqrt R2 +
        2 * (n : ℝ) * (d : ℝ) ^ 2) / R2 ≤ η / 2 := by
      rw [add_div, h2, h1]; exact hp_noise_coeff
    rwa [div_le_iff₀ hR2_pos] at hdiv
  let cubes := Finset.univ.filter fun p_xh : (Fin (2 * n) → ZMod p) × (Fin d → Fin (2 * n) → ZMod p) =>
    isCubeIn d B p_xh.1 p_xh.2
  have hcubes_ge1 : (4 : ℝ) ^ (d * n) * (S_good.card : ℝ) ≤ (cubes.card : ℝ) :=
    card_cubes_in_ball_ge_of_good hd hn1 R2 η hR2_pos hη_pos (by linarith) hp12d hnoise
  -- Compute `(4^{dn} / 4) * exp(t(1-3η)R2) * Z^M ≥ (1/4) * q_eff^n * (p^n)^(d+1) ≥ 2 * q^n * (p^n)^(d+1)`.
  have hexpZ_ge : (q_eff * (p : ℝ) ^ (d + 1)) ^ n ≤
      (4 : ℝ) ^ (d * n) * (Real.exp (t * (1 - 3 * η) * R2) * Z ^ M) := by
    -- `t * (1 - 3 η) * R2 = (M / 2) * (1 - 3η)/(1 - 2η) ≥ M * (1/2 - η)`.
    have htR_ge : (M : ℝ) * (1 / 2 - η) ≤ t * (1 - 3 * η) * R2 := by
      have h1 : t * (1 - 3 * η) * R2 = (M : ℝ) * ((1 - 3 * η) / (2 * (1 - 2 * η))) := by
        have hden : 2 * (1 - 2 * η) ≠ 0 := by linarith
        rw [hM_eq_t, ← mul_div_assoc (2 * (1 - 2 * η) * t * R2)]
        exact (eq_div_iff hden).mpr (by ring)
      rw [h1]
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg M)
      rw [le_div_iff₀ (by linarith : (0 : ℝ) < 2 * (1 - 2 * η))]
      have h4 : 4 * η ^ 2 ≤ η := by
        calc 4 * η ^ 2 = (4 * η) * η := by ring
          _ ≤ 1 * η := mul_le_mul_of_nonneg_right (by linarith) hη_pos.le
          _ = η := one_mul η
      linarith [show (1 / 2 - η) * (2 * (1 - 2 * η)) = 1 - 4 * η + 4 * η ^ 2 by ring]
    have hexp_ge : (Real.exp (1 / 2 - η)) ^ M ≤ Real.exp (t * (1 - 3 * η) * R2) := by
      rw [← Real.exp_nat_mul]
      exact Real.exp_le_exp.mpr htR_ge
    have h1η_nn : 0 ≤ 1 - η := by linarith
    have hZ_pow : ((1 - η) * Real.sqrt (Real.pi / t)) ^ M ≤ Z ^ M :=
      pow_le_pow_left₀ (by positivity) hZ_ge M
    have hbase_sq : (Real.exp (1 / 2 - η) * ((1 - η) * Real.sqrt (Real.pi / t))) ^ 2 =
        Real.exp (-2 * η) * (1 - η) ^ 2 * (1 - 2 * η) * ρ * (p : ℝ) / ((d : ℝ) + 1) := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), ← Real.exp_nat_mul]
      have hexp1 : Real.exp ((2 : ℕ) * (1 / 2 - η)) = Real.exp 1 * Real.exp (-2 * η) := by
        rw [← Real.exp_add]; congr 1; push_cast; ring
      rw [hexp1]
      simp only [t, C_lam]
      have hd1 : (d : ℝ) + 1 ≠ 0 := by positivity
      field_simp [Real.pi_ne_zero, (Real.exp_pos 1).ne', hp_pos.ne', hd1,
        (by linarith : 1 - 2 * η ≠ 0), hρ0.ne']
    have hprod_ge :
        (Real.exp (-2 * η) * (1 - η) ^ 2 * (1 - 2 * η) * ρ * (p : ℝ) / ((d : ℝ) + 1)) ^ ((d + 1) * n) ≤
        Real.exp (t * (1 - 3 * η) * R2) * Z ^ M := by
      have hM2 : M = 2 * ((d + 1) * n) := by simp only [M]; ring
      calc (Real.exp (-2 * η) * (1 - η) ^ 2 * (1 - 2 * η) * ρ * (p : ℝ) / ((d : ℝ) + 1)) ^ ((d + 1) * n)
          = ((Real.exp (1 / 2 - η) * ((1 - η) * Real.sqrt (Real.pi / t))) ^ 2) ^ ((d + 1) * n) := by
            rw [hbase_sq]
        _ = (Real.exp (1 / 2 - η) * ((1 - η) * Real.sqrt (Real.pi / t))) ^ M := by
            rw [← pow_mul, hM2]
        _ = (Real.exp (1 / 2 - η)) ^ M * ((1 - η) * Real.sqrt (Real.pi / t)) ^ M := mul_pow _ _ M
        _ ≤ Real.exp (t * (1 - 3 * η) * R2) * Z ^ M :=
            mul_le_mul hexp_ge hZ_pow (by positivity) (Real.exp_pos _).le
    have hlhs_eq : (q_eff * (p : ℝ) ^ (d + 1)) ^ n =
        (4 : ℝ) ^ (d * n) *
        (Real.exp (-2 * η) * (1 - η) ^ 2 * (1 - 2 * η) * ρ * (p : ℝ) / ((d : ℝ) + 1)) ^ ((d + 1) * n) := by
      simp only [q_eff]
      rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul]
      have h1 : ((Real.exp (-2 * η) * (1 - η) ^ 2 * (1 - 2 * η) * ρ / ((d : ℝ) + 1)) ^ ((d + 1) * n)) *
          (p : ℝ) ^ ((d + 1) * n) =
          (Real.exp (-2 * η) * (1 - η) ^ 2 * (1 - 2 * η) * ρ * (p : ℝ) / ((d : ℝ) + 1)) ^ ((d + 1) * n) := by
        rw [← mul_pow]
        congr 1; ring
      rw [mul_assoc, h1]
    rw [hlhs_eq]
    exact mul_le_mul_of_nonneg_left hprod_ge (by positivity)
  have hcubes_ge : 2 * q ^ n * ((p : ℝ) ^ n) ^ (d + 1) ≤ (cubes.card : ℝ) := by
    have h1 : (1 / 4 : ℝ) * (q_eff * (p : ℝ) ^ (d + 1)) ^ n ≤ (cubes.card : ℝ) := by
      have hSann_ge : (1 / 2 : ℝ) * Real.exp (t * (1 - 3 * η) * R2) * Z ^ M ≤ (S_ann.card : ℝ) := by
        rw [hSann_eq]; exact hSann_flat
      calc (1 / 4 : ℝ) * (q_eff * (p : ℝ) ^ (d + 1)) ^ n
          ≤ (1 / 4 : ℝ) * ((4 : ℝ) ^ (d * n) * (Real.exp (t * (1 - 3 * η) * R2) * Z ^ M)) :=
            mul_le_mul_of_nonneg_left hexpZ_ge (by norm_num)
        _ = (4 : ℝ) ^ (d * n) * (((1 / 2 : ℝ) * Real.exp (t * (1 - 3 * η) * R2) * Z ^ M) / 2) := by
            ring
        _ ≤ (4 : ℝ) ^ (d * n) * ((S_ann.card : ℝ) / 2) :=
            mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hSann_ge (by norm_num)) (by positivity)
        _ ≤ (4 : ℝ) ^ (d * n) * (S_good.card : ℝ) :=
            mul_le_mul_of_nonneg_left hSgood_ge (by positivity)
        _ ≤ (cubes.card : ℝ) := hcubes_ge1
    have hq_le : 8 * q ^ n ≤ q_eff ^ n := by
      have hpos : 0 < q_eff ^ n := pow_pos (lt_trans hq0 hq_lt_eff) n
      have hdiv : 8 * (q ^ n / q_eff ^ n) ≤ 1 := by rwa [← div_pow]
      rw [← mul_div_assoc, div_le_one hpos] at hdiv
      exact hdiv
    have hpow_p : ((p : ℝ) ^ n) ^ (d + 1) = ((p : ℝ) ^ (d + 1)) ^ n := by
      rw [← pow_mul, ← pow_mul, mul_comm]
    rw [mul_pow] at h1
    rw [hpow_p]
    have : 2 * q ^ n * ((p : ℝ) ^ (d + 1)) ^ n ≤ (1 / 4) * (q_eff ^ n * ((p : ℝ) ^ (d + 1)) ^ n) := by
      have hp_nn : 0 ≤ ((p : ℝ) ^ (d + 1)) ^ n := by positivity
      have hq2 : 2 * q ^ n ≤ (1 / 4) * q_eff ^ n := by linarith
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hq2 hp_nn
    linarith
  -- Step 5: Apply collision-free random projection `exists_collision_free_proj`.
  have hB_le : (B.card : ℝ) ≤ ρ₁ ^ n * (p : ℝ) ^ n := card_ball_le hn1 ρ hρ0 hρ1 hp_ball_rad
  have hsmall : (1 : ℝ) / ((p : ℝ) ^ n) + (2 : ℝ) ^ d * (B.card : ℝ) / ((p : ℝ) ^ n) ≤ 1 / 2 := by
    have h1 : (2 : ℝ) ^ d * (B.card : ℝ) / ((p : ℝ) ^ n) ≤ (2 : ℝ) ^ d * ρ₁ ^ n := by
      rw [div_le_iff₀ (by positivity)]
      calc (2 : ℝ) ^ d * (B.card : ℝ)
          ≤ (2 : ℝ) ^ d * (ρ₁ ^ n * (p : ℝ) ^ n) := mul_le_mul_of_nonneg_left hB_le (by positivity)
        _ = (2 : ℝ) ^ d * ρ₁ ^ n * (p : ℝ) ^ n := by ring
    linarith
  have hcubes_ne : cubes.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have h0 : (cubes.card : ℝ) = 0 := by simp [hemp]
    have hpos : 0 < 2 * q ^ n * ((p : ℝ) ^ n) ^ (d + 1) := by positivity
    linarith
  obtain ⟨L, hL_surj, hL_cubes⟩ := exists_collision_free_proj hn1 B cubes hcubes_ne
    (fun c hc => (Finset.mem_filter.mp hc).2) hsmall
  obtain ⟨e, he_fst⟩ := extend_surjective_to_equiv L hL_surj
  -- Define collision-free subset `B' ⊆ B`, projection `A = L '' B'`, and graph function `g`.
  let B' := B.filter fun w => ∀ w' ∈ B, L w' = L w → w' = w
  let A : Finset (Fin n → ZMod p) := B'.image L
  let g : (Fin n → ZMod p) → (Fin n → ZMod p) := fun x =>
    if h : ∃ w ∈ B', L w = x then (e (Classical.choose h)).2 else 0
  have hg_spec : ∀ w ∈ B', g (L w) = (e w).2 := by
    intro w hw
    have hex : ∃ w' ∈ B', L w' = L w := ⟨w, hw, rfl⟩
    simp only [g, hex, ↓reduceDIte]
    have hw' := Classical.choose_spec hex
    have hwB : w ∈ B := (Finset.mem_filter.mp hw).1
    have hw'B : Classical.choose hex ∈ B := (Finset.mem_filter.mp hw'.1).1
    have heq : Classical.choose hex = w := (Finset.mem_filter.mp hw).2 _ hw'B hw'.2
    rw [heq]
  have hgraph_sub : ∀ x ∈ A, ∃ w ∈ B', e w = (x, g x) := by
    intro x hx
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hx
    refine ⟨w, hw, Prod.ext (he_fst w) (hg_spec w hw).symm⟩
  refine ⟨A, g, ?_, ?_⟩
  · -- (1) Inject surviving collision-free cubes in `B` into `isAffineCubeOn d A g`.
    let Cgood := cubes.filter fun c =>
      ∀ ω : Fin d → Bool, ∀ w ∈ B, L w = L (cubePt c.1 c.2 ω) → w = cubePt c.1 c.2 ω
    let Caff := Finset.univ.filter fun p_xh : (Fin n → ZMod p) × (Fin d → Fin n → ZMod p) =>
      isAffineCubeOn d A g p_xh.1 p_xh.2
    let projC : (Fin (2 * n) → ZMod p) × (Fin d → Fin (2 * n) → ZMod p) →
        (Fin n → ZMod p) × (Fin d → Fin n → ZMod p) :=
      fun c => (L c.1, fun j => L (c.2 j))
    have hmaps : ∀ c ∈ Cgood, projC c ∈ Caff := by
      intro c hc
      rw [Finset.mem_filter] at hc
      have hcube : isCubeIn d B c.1 c.2 := (Finset.mem_filter.mp hc.1).2
      have hpt_B' : ∀ ω : Fin d → Bool, cubePt c.1 c.2 ω ∈ B' := fun ω =>
        Finset.mem_filter.mpr ⟨hcube ω, hc.2 ω⟩
      have hL_pt : ∀ ω : Fin d → Bool, cubePt (L c.1) (fun j => L (c.2 j)) ω = L (cubePt c.1 c.2 ω) := by
        intro ω
        simp only [cubePt, map_add, map_sum]
        congr 1
        refine Finset.sum_congr rfl fun j _ => by cases ω j <;> simp
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, fun ω => ?_, (e c.1).2, fun j => (e (c.2 j)).2, fun ω => ?_⟩
      · rw [hL_pt ω]; exact Finset.mem_image.mpr ⟨cubePt c.1 c.2 ω, hpt_B' ω, rfl⟩
      · rw [hL_pt ω, hg_spec _ (hpt_B' ω)]
        simp only [cubePt, map_add, map_sum, Prod.snd_add, Prod.snd_sum]
        congr 1
        refine Finset.sum_congr rfl fun j _ => by cases ω j <;> simp
    have hinj : Set.InjOn projC (Cgood : Set _) := by
      intro c1 hc1 c2 hc2 heq
      rw [Finset.mem_coe, Finset.mem_filter] at hc1 hc2
      have hcube1 : isCubeIn d B c1.1 c1.2 := (Finset.mem_filter.mp hc1.1).2
      have hcube2 : isCubeIn d B c2.1 c2.2 := (Finset.mem_filter.mp hc2.1).2
      have hL1 : L c1.1 = L c2.1 := (Prod.mk.inj heq).1
      have hL2 : ∀ j : Fin d, L (c1.2 j) = L (c2.2 j) := fun j => congrFun (Prod.mk.inj heq).2 j
      have hpt_eq : ∀ ω : Fin d → Bool, cubePt c1.1 c1.2 ω = cubePt c2.1 c2.2 ω := by
        intro ω
        refine (hc2.2 ω (cubePt c1.1 c1.2 ω) (hcube1 ω) ?_)
        simp only [cubePt, map_add, map_sum, hL1]
        congr 1
        refine Finset.sum_congr rfl fun j _ => by cases ω j <;> simp [hL2 j]
      have hx : c1.1 = c2.1 := by
        have := hpt_eq (fun _ => false)
        simpa [cubePt] using this
      have hh : c1.2 = c2.2 := by
        ext j i
        let ω : Fin d → Bool := fun k => decide (k = j)
        have h := hpt_eq ω
        have hsum1 : ∑ k : Fin d, (if ω k then c1.2 k else 0) = c1.2 j := by
          simp [ω]
        have hsum2 : ∑ k : Fin d, (if ω k then c2.2 k else 0) = c2.2 j := by
          simp [ω]
        simp only [cubePt, hsum1, hsum2, hx] at h
        have := add_left_cancel h
        exact congrFun this i
      exact Prod.ext hx hh
    have hcard := Finset.card_le_card_of_injOn projC hmaps hinj
    have hge : q ^ n * ((p : ℝ) ^ n) ^ (d + 1) ≤ (Cgood.card : ℝ) := by linarith
    exact le_trans hge (by exact_mod_cast hcard)
  · -- (2) Subspace intersection bound pulled back via linear equivalence `e`.
    intro m hm v0 W hW
    let W' : Submodule (ZMod p) (Fin (2 * n) → ZMod p) := W.comap e.toLinearMap
    have hW'_dim : Module.finrank (ZMod p) W' ≤ n + m := by
      have heq : Module.finrank (ZMod p) W' = Module.finrank (ZMod p) W := by
        have h1 : W' = W.map e.symm.toLinearMap := by
          ext w
          simp only [W', Submodule.mem_comap, Submodule.mem_map, LinearEquiv.coe_toLinearMap]
          constructor
          · intro hw; exact ⟨e w, hw, e.symm_apply_apply w⟩
          · rintro ⟨y, hy, rfl⟩; simpa using hy
        rw [h1]
        exact LinearEquiv.finrank_map_eq e.symm W
      rw [heq]; exact hW
    let F := A.filter fun x => (x, g x) - v0 ∈ W
    let F_B := B.filter fun w => w - e.symm v0 ∈ W'
    have hcard_le : F.card ≤ F_B.card := by
      -- Map `x ∈ F` to `e.symm (x, g x) ∈ F_B`.
      refine Finset.card_le_card_of_injOn (fun x => e.symm (x, g x)) ?_ ?_
      · intro x hx
        rw [Finset.mem_coe, Finset.mem_filter] at hx
        obtain ⟨w, hwB', hwe⟩ := hgraph_sub x hx.1
        have hw_eq : e.symm (x, g x) = w := by rw [← hwe, e.symm_apply_apply]
        rw [Finset.mem_coe, Finset.mem_filter]
        refine ⟨by dsimp only; rw [hw_eq]; exact (Finset.mem_filter.mp hwB').1, ?_⟩
        change e (e.symm (x, g x) - e.symm v0) ∈ W
        rw [map_sub, e.apply_symm_apply, e.apply_symm_apply]
        exact hx.2
      · intro x1 _ x2 _ heq
        have := congrArg (fun w => (e w).1) heq
        simpa using this
    have hB_inter := card_ball_inter_affine_le hp9 hn1 ρ hρ0 hρ1 m hm (e.symm v0) W' hW'_dim
    have hFB_eq : F_B =
        ((intBall p n (((n * p : ℕ) : ℝ) * ρ / (Real.pi * Real.exp 1))).image (zmodCastVec p (2 * n))).filter
          fun x => x - e.symm v0 ∈ W' := by
      simp only [F_B, B, R2, Nat.cast_mul]
    rw [hFB_eq] at hcard_le
    exact le_trans (by exact_mod_cast hcard_le) hB_inter

end
end Conjectures.BenGreen.U4Lower


