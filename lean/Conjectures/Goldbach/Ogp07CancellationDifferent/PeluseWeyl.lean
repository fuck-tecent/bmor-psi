import Conjectures.Goldbach.Ogp07CancellationDifferent.PeluseBohr

open scoped BigOperators Classical

namespace Conjectures.Goldbach.Ogp07.Peluse

/-!
# Quantitative Weyl's Polynomial Exponential Sum Inequality (`Peluse Lemma 7.1`)

Proves `weyl_poly_inverse` (`Peluse 1909.00309` Lemma 7.1 / `Tao` Lemma 1.1.16)
by induction on polynomial degree using van der Corput differencing, `bohr_large_proportion`,
and arithmetic-progression freezing with upper-triangular coefficient recovery.
-/

private lemma distInt_sum_le {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    distInt (∑ i ∈ s, f i) ≤ ∑ i ∈ s, distInt (f i) := by
  induction s using Finset.induction_on with
  | empty => simp [distInt]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (distInt_add_le _ _).trans (add_le_add le_rfl ih)

private noncomputable def weylSdiff (d N : ℕ) (a : ℕ → ℝ) (h : ℤ) : ℂ :=
  ∑ n ∈ (Finset.Icc (1 : ℤ) N).filter (fun n => 1 ≤ n + h ∧ n + h ≤ N),
    eC (∑ i ∈ Finset.range (d + 2), a i * (n : ℝ) ^ i) *
      star (eC (∑ i ∈ Finset.range (d + 2), a i * ((n + h : ℤ) : ℝ) ^ i))

/-- Part A1: van der Corput + Markov produces `≥ γ^2/16 * (2N+1)` shifts with large difference sum. -/
private lemma weyl_step_partA_good_set (d : ℕ) {N : ℕ} (hN : 1 ≤ N) {γ : ℝ} (hγ : 0 < γ)
    (a : ℕ → ℝ) (hN_ge16 : (16 : ℝ) ≤ (N : ℝ))
    (hsum : γ * (N : ℝ) ≤ ‖∑ n ∈ Finset.Icc (1 : ℤ) N, eC (∑ i ∈ Finset.range (d + 2), a i * (n : ℝ) ^ i)‖) :
    γ ^ 2 / 16 * (2 * (N : ℝ) + 1) ≤
      (((Finset.Icc (-(N : ℤ)) N).filter (fun h => γ ^ 2 / 8 * (N : ℝ) ≤ ‖weylSdiff d N a h‖)).card : ℝ) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  let P : ℤ → ℝ := fun n => ∑ i ∈ Finset.range (d + 2), a i * (n : ℝ) ^ i
  have hvdc := vdc_ineq hN hN (fun n => eC (P n))
  have hS_bound : ∀ h : ℤ, ‖weylSdiff d N a h‖ ≤ (N : ℝ) := by
    intro h
    calc ‖weylSdiff d N a h‖ ≤ ∑ n ∈ (Finset.Icc (1 : ℤ) N).filter (fun n => 1 ≤ n + h ∧ n + h ≤ N),
          ‖eC (P n) * star (eC (P (n + h)))‖ := norm_sum_le _ _
      _ = (((Finset.Icc (1 : ℤ) N).filter (fun n => 1 ≤ n + h ∧ n + h ≤ N)).card : ℝ) := by
          simp [norm_eC]
      _ ≤ ((Finset.Icc (1 : ℤ) N).card : ℝ) := by exact_mod_cast Finset.card_filter_le _ _
      _ = (N : ℝ) := by have : (Finset.Icc (1 : ℤ) N).card = N := by simp [Int.card_Icc]
                        exact_mod_cast this
  have hγ2N2 : γ ^ 2 * (N : ℝ) ^ 2 ≤ 2 * ∑ h ∈ Finset.Icc (-(N : ℤ)) N, ‖weylSdiff d N a h‖ := by
    have hlhs : γ ^ 2 * (N : ℝ) ^ 2 ≤ ‖∑ n ∈ Finset.Icc (1 : ℤ) N, eC (P n)‖ ^ 2 := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) hsum 2
    have hfac : (((N + N : ℕ) : ℝ) * (N : ℝ)⁻¹) = 2 := by
      push_cast; field_simp [ne_of_gt hNpos]; ring
    rw [hfac] at hvdc
    have hre_le :
        (∑ h₁ ∈ Finset.Icc (1 : ℤ) N, ∑ h₂ ∈ Finset.Icc (1 : ℤ) N,
          ((N : ℂ)⁻¹) * weylSdiff d N a (h₁ - h₂)).re ≤
        ∑ h ∈ Finset.Icc (-(N : ℤ)) N, ‖weylSdiff d N a h‖ := by
      calc (∑ h₁ ∈ Finset.Icc (1 : ℤ) N, ∑ h₂ ∈ Finset.Icc (1 : ℤ) N, ((N : ℂ)⁻¹) * weylSdiff d N a (h₁ - h₂)).re
          ≤ ‖∑ h₁ ∈ Finset.Icc (1 : ℤ) N, ∑ h₂ ∈ Finset.Icc (1 : ℤ) N, ((N : ℂ)⁻¹) * weylSdiff d N a (h₁ - h₂)‖ :=
            Complex.re_le_norm _
        _ ≤ ∑ h₁ ∈ Finset.Icc (1 : ℤ) N, ∑ h₂ ∈ Finset.Icc (1 : ℤ) N, (N : ℝ)⁻¹ * ‖weylSdiff d N a (h₁ - h₂)‖ := by
            refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun h₁ _ =>
              (norm_sum_le _ _).trans (Finset.sum_le_sum fun h₂ _ => ?_))
            rw [norm_mul, norm_inv, Complex.norm_natCast]
        _ ≤ ∑ h ∈ Finset.Icc (-(N : ℤ)) N, ‖weylSdiff d N a h‖ := by
            rw [← Finset.sum_product']
            have hmaps : ∀ p ∈ Finset.Icc (1 : ℤ) N ×ˢ Finset.Icc (1 : ℤ) N,
                p.1 - p.2 ∈ Finset.Icc (-(N : ℤ)) N := by
              intro p hp; rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at hp
              rw [Finset.mem_Icc]; omega
            rw [← Finset.sum_fiberwise_of_maps_to (g := fun p : ℤ × ℤ => p.1 - p.2) hmaps]
            refine Finset.sum_le_sum fun h _ => ?_
            have hfib_le : ((Finset.Icc (1 : ℤ) N ×ˢ Finset.Icc (1 : ℤ) N).filter (fun p => p.1 - p.2 = h)).card ≤ N := by
              have hinj : Set.InjOn Prod.fst
                  (((Finset.Icc (1 : ℤ) N ×ˢ Finset.Icc (1 : ℤ) N).filter (fun p => p.1 - p.2 = h)) : Set (ℤ × ℤ)) := by
                intro p₁ hp₁ p₂ hp₂ heq
                simp only [Finset.mem_coe, Finset.mem_filter] at hp₁ hp₂
                ext
                · exact heq
                · have : p₁.1 = p₂.1 := heq; omega
              have himg : ((Finset.Icc (1 : ℤ) N ×ˢ Finset.Icc (1 : ℤ) N).filter (fun p => p.1 - p.2 = h)).image Prod.fst ⊆
                  Finset.Icc (1 : ℤ) N := by
                intro x hx; rcases Finset.mem_image.mp hx with ⟨p, hp, rfl⟩
                exact (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
              rw [← Finset.card_image_of_injOn hinj]
              have hIcard : (Finset.Icc (1 : ℤ) N).card = N := by simp [Int.card_Icc]
              exact (Finset.card_le_card himg).trans_eq hIcard
            calc ∑ p ∈ (Finset.Icc (1 : ℤ) N ×ˢ Finset.Icc (1 : ℤ) N).filter (fun p => p.1 - p.2 = h),
                  (N : ℝ)⁻¹ * ‖weylSdiff d N a (p.1 - p.2)‖
                = (((Finset.Icc (1 : ℤ) N ×ˢ Finset.Icc (1 : ℤ) N).filter (fun p => p.1 - p.2 = h)).card : ℝ) *
                    ((N : ℝ)⁻¹ * ‖weylSdiff d N a h‖) := by
                  rw [Finset.sum_congr rfl fun p hp => by rw [(Finset.mem_filter.mp hp).2],
                    Finset.sum_const, nsmul_eq_mul]
              _ ≤ (N : ℝ) * ((N : ℝ)⁻¹ * ‖weylSdiff d N a h‖) :=
                  mul_le_mul_of_nonneg_right (by exact_mod_cast hfib_le) (by positivity)
              _ = ‖weylSdiff d N a h‖ := by rw [← mul_assoc, mul_inv_cancel₀ (ne_of_gt hNpos), one_mul]
    have hvdc' : ‖∑ y ∈ Finset.Icc (1 : ℤ) N, eC (P y)‖ ^ 2 ≤
        2 * (∑ h₁ ∈ Finset.Icc (1 : ℤ) N, ∑ h₂ ∈ Finset.Icc (1 : ℤ) N, ((N : ℂ)⁻¹) * weylSdiff d N a (h₁ - h₂)).re := hvdc
    exact hlhs.trans (hvdc'.trans (mul_le_mul_of_nonneg_left hre_le (by norm_num)))
  let G : Finset ℤ := (Finset.Icc (-(N : ℤ)) N).filter (fun h => γ ^ 2 / 8 * (N : ℝ) ≤ ‖weylSdiff d N a h‖)
  have hsplit : ∑ h ∈ Finset.Icc (-(N : ℤ)) N, ‖weylSdiff d N a h‖ =
      (∑ h ∈ G, ‖weylSdiff d N a h‖) + (∑ h ∈ (Finset.Icc (-(N : ℤ)) N).filter (fun h => ¬ (γ ^ 2 / 8 * (N : ℝ) ≤ ‖weylSdiff d N a h‖)), ‖weylSdiff d N a h‖) :=
    (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  have h1 : ∑ h ∈ G, ‖weylSdiff d N a h‖ ≤ (G.card : ℝ) * (N : ℝ) := by
    calc ∑ h ∈ G, ‖weylSdiff d N a h‖ ≤ ∑ _h ∈ G, (N : ℝ) := Finset.sum_le_sum fun h _ => hS_bound h
      _ = _ := by simp
  have h2 : ∑ h ∈ (Finset.Icc (-(N : ℤ)) N).filter (fun h => ¬ (γ ^ 2 / 8 * (N : ℝ) ≤ ‖weylSdiff d N a h‖)), ‖weylSdiff d N a h‖ ≤
      (2 * (N : ℝ) + 1) * (γ ^ 2 / 8 * (N : ℝ)) := by
    have hcardI : ((Finset.Icc (-(N : ℤ)) N).card : ℝ) = 2 * (N : ℝ) + 1 := by
      have : (Finset.Icc (-(N : ℤ)) N).card = 2 * N + 1 := by rw [Int.card_Icc]; omega
      rw [this]; push_cast; ring
    calc ∑ h ∈ (Finset.Icc (-(N : ℤ)) N).filter _, ‖weylSdiff d N a h‖
        ≤ ∑ _h ∈ (Finset.Icc (-(N : ℤ)) N).filter _, (γ ^ 2 / 8 * (N : ℝ)) :=
          Finset.sum_le_sum fun h hh => le_of_not_ge (Finset.mem_filter.mp hh).2
      _ ≤ ((Finset.Icc (-(N : ℤ)) N).card : ℝ) * (γ ^ 2 / 8 * (N : ℝ)) := by
          simp only [Finset.sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_filter_le _ _) (by positivity)
      _ = (2 * (N : ℝ) + 1) * (γ ^ 2 / 8 * (N : ℝ)) := by rw [hcardI]
  have hcomb : γ ^ 2 * (N : ℝ) ^ 2 ≤ 2 * ((G.card : ℝ) * (N : ℝ) + (2 * (N : ℝ) + 1) * (γ ^ 2 / 8 * (N : ℝ))) := by
    linarith [hγ2N2, hsplit, h1, h2]
  nlinarith [hNpos, hN_ge16, sq_nonneg γ]

/-- Helper Part A of the Weyl degree-induction step: extracts a small denominator `q_top`
    approximating the leading coefficient `a (d + 1)` to accuracy `C_top * γ^(-B_top) / N^(d+1)`. -/
private lemma weyl_step_partA (d : ℕ) (hd : 1 ≤ d) {Cd Bd : ℝ} (hCd1 : 1 ≤ Cd) (hBd1 : 1 ≤ Bd)
    (hIH : ∀ (N : ℕ), 1 ≤ N → ∀ (γ : ℝ), 0 < γ → γ ≤ 1 → ∀ (a : ℕ → ℝ),
      γ * (N : ℝ) ≤ ‖∑ n ∈ Finset.Icc (1 : ℤ) N, eC (∑ i ∈ Finset.range (d + 1), a i * (n : ℝ) ^ i)‖ →
      ∃ q : ℕ, 1 ≤ q ∧ (q : ℝ) ≤ Cd * γ ^ (-Bd) ∧
        ∀ i ∈ Finset.Icc 1 d, distInt ((q : ℝ) * a i) ≤ Cd * γ ^ (-Bd) / (N : ℝ) ^ i)
    {N : ℕ} (hN : 1 ≤ N) {γ : ℝ} (hγ : 0 < γ) (hγ1 : γ ≤ 1)
    (a : ℕ → ℝ)
    (hsum : γ * (N : ℝ) ≤ ‖∑ n ∈ Finset.Icc (1 : ℤ) N, eC (∑ i ∈ Finset.range (d + 2), a i * (n : ℝ) ^ i)‖)
    (hN_ge16 : (16 : ℝ) ≤ (N : ℝ))
    (hN_bohr1 : 128 * (Cd * (8 : ℝ) ^ (Bd + (d : ℝ))) * (16 * Cd * (8 : ℝ) ^ Bd) *
      γ ^ (-((2 * Bd + 2 * (d : ℝ)) + (2 * Bd + 2))) ≤ (N : ℝ))
    (hN_bohr2 : 256 * (16 * Cd * (8 : ℝ) ^ Bd) ^ 2 * γ ^ (-(2 * (2 * Bd + 2))) ≤ (N : ℝ)) :
    let B₁ : ℝ := 2 * Bd + 2 * (d : ℝ)
    let C₁ : ℝ := Cd * (8 : ℝ) ^ (Bd + (d : ℝ))
    let B_b : ℝ := 2 * Bd + 2
    let C_b : ℝ := 16 * Cd * (8 : ℝ) ^ Bd
    let B_q : ℝ := B_b + 2 * Bd
    let C_q : ℝ := 9 * C_b * Cd * (8 : ℝ) ^ Bd * ((d + 1 : ℕ) : ℝ)
    let B_top : ℝ := B₁ + 2 * B_b
    let C_top : ℝ := 512 * C₁ * C_b ^ 2
    ∃ q_top : ℕ, 1 ≤ q_top ∧ (q_top : ℝ) ≤ C_q * γ ^ (-B_q) ∧
      distInt ((q_top : ℝ) * a (d + 1)) ≤ C_top * γ ^ (-B_top) / (N : ℝ) ^ (d + 1) := by
  intro B₁ C₁ B_b C_b B_q C_q B_top C_top
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hCb_ge : 1 ≤ C_b := by
    dsimp only [C_b]
    have h8 : (1 : ℝ) ≤ (8 : ℝ) ^ Bd := Real.one_le_rpow (by norm_num) (by linarith)
    nlinarith
  let P : ℤ → ℝ := fun n => ∑ i ∈ Finset.range (d + 2), a i * (n : ℝ) ^ i
  let G : Finset ℤ := (Finset.Icc (-(N : ℤ)) N).filter (fun h => γ ^ 2 / 8 * (N : ℝ) ≤ ‖weylSdiff d N a h‖)
  have hG_card : γ ^ 2 / 16 * (2 * (N : ℝ) + 1) ≤ (G.card : ℝ) :=
    weyl_step_partA_good_set d hN hγ a hN_ge16 hsum
  let Q_max : ℕ := ⌊Cd * (γ ^ 2 / 8) ^ (-Bd)⌋₊
  have hQmax_ge : 1 ≤ Q_max := by
    have h1 : (1 : ℝ) ≤ Cd * (γ ^ 2 / 8) ^ (-Bd) := by
      have hγ28 : γ ^ 2 / 8 ≤ 1 := by nlinarith [sq_nonneg γ]
      have hpos : 0 < γ ^ 2 / 8 := by positivity
      have hpow : 1 ≤ (γ ^ 2 / 8) ^ (-Bd) := by
        rw [Real.rpow_neg hpos.le]
        exact (one_le_inv₀ (Real.rpow_pos_of_pos hpos _)).mpr (Real.rpow_le_one hpos.le hγ28 (by linarith))
      nlinarith
    exact Nat.le_floor h1
  have hQmax_le : (Q_max : ℝ) ≤ Cd * (8 : ℝ) ^ Bd * γ ^ (-(2 * Bd)) := by
    refine (Nat.floor_le (by positivity)).trans (le_of_eq ?_)
    rw [Real.div_rpow (sq_nonneg γ) (by norm_num : (0 : ℝ) ≤ 8),
      Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 8), div_inv_eq_mul,
      ← Real.rpow_natCast γ 2, ← Real.rpow_mul hγ.le]
    ring_nf
  have hG_ih : ∀ h ∈ G, ∃ qh ∈ Finset.Icc 1 Q_max,
      distInt ((qh : ℝ) * (((d + 1 : ℕ) : ℝ) * (h : ℝ) * a (d + 1))) ≤ C₁ * γ ^ (-B₁) / (N : ℝ) ^ d := by
    intro h hh
    have hS_lb : γ ^ 2 / 8 * (N : ℝ) ≤ ‖weylSdiff d N a h‖ := (Finset.mem_filter.mp hh).2
    let a₀ : ℤ := max 1 (1 - h)
    let b₀ : ℤ := min (N : ℤ) ((N : ℤ) - h)
    have hI_eq : (Finset.Icc (1 : ℤ) N).filter (fun n => 1 ≤ n + h ∧ n + h ≤ N) = Finset.Icc a₀ b₀ := by
      ext n; simp only [Finset.mem_filter, Finset.mem_Icc, a₀, b₀, max_le_iff, le_min_iff]; omega
    let Nh : ℕ := (b₀ - a₀ + 1).toNat
    have hcard_ab : (Finset.Icc a₀ b₀).card = Nh := by
      dsimp only [Nh]; rw [Int.card_Icc]; congr 1; ring
    have hNh_ge : γ ^ 2 / 8 * (N : ℝ) ≤ (Nh : ℝ) := by
      have hcard_le : ‖weylSdiff d N a h‖ ≤ ((Finset.Icc a₀ b₀).card : ℝ) := by
        rw [← hI_eq]
        calc ‖weylSdiff d N a h‖ ≤ ∑ n ∈ (Finset.Icc (1 : ℤ) N).filter (fun n => 1 ≤ n + h ∧ n + h ≤ N),
              ‖eC (P n) * star (eC (P (n + h)))‖ := norm_sum_le _ _
          _ = _ := by simp [norm_eC]
      rw [hcard_ab] at hcard_le
      exact hS_lb.trans hcard_le
    have hNh1 : 1 ≤ Nh := by
      have hpos : (0 : ℝ) < (Nh : ℝ) := lt_of_lt_of_le (by positivity) hNh_ge
      exact_mod_cast Nat.succ_le_of_lt (by exact_mod_cast hpos : 0 < Nh)
    obtain ⟨b, hbm, hb_eq⟩ := poly_diff_deg_m d a ((a₀ - 1 : ℤ) : ℝ) (h : ℝ)
    have hsum_u : γ ^ 2 / 8 * (Nh : ℝ) ≤
        ‖∑ u ∈ Finset.Icc (1 : ℤ) Nh, eC (∑ j ∈ Finset.range (d + 1), b j * (u : ℝ) ^ j)‖ := by
      have hNh_le_N : (Nh : ℝ) ≤ (N : ℝ) := by
        have hsub : Finset.Icc a₀ b₀ ⊆ Finset.Icc (1 : ℤ) N := by
          rw [← hI_eq]; exact Finset.filter_subset _ _
        have hNcard : (Finset.Icc (1 : ℤ) N).card = N := by simp [Int.card_Icc]
        exact_mod_cast (hcard_ab ▸ (Finset.card_le_card hsub).trans_eq hNcard)
      have hstar_eq : star (weylSdiff d N a h) =
          ∑ u ∈ Finset.Icc (1 : ℤ) Nh, eC (∑ j ∈ Finset.range (d + 1), b j * (u : ℝ) ^ j) := by
        dsimp only [weylSdiff]
        rw [hI_eq, Complex.star_def, map_sum (starRingEnd ℂ)]
        refine Finset.sum_bij (fun n _ => n - (a₀ - 1)) ?_ ?_ ?_ ?_
        · intro n hn; rw [Finset.mem_Icc] at hn ⊢; dsimp only [Nh]; omega
        · intro n₁ _ n₂ _ heq; omega
        · intro u hu; rw [Finset.mem_Icc] at hu
          refine ⟨(a₀ - 1) + u, Finset.mem_Icc.mpr (by dsimp only [Nh] at hu; omega), by ring⟩
        · intro n _
          rw [← Complex.star_def, star_mul', star_star, star_eC, ← eC_add, ← hb_eq ((n - (a₀ - 1) : ℤ) : ℝ)]
          congr 1
          have hx1 : ((a₀ - 1 : ℤ) : ℝ) + ((n - (a₀ - 1) : ℤ) : ℝ) = (n : ℝ) := by push_cast; ring
          have hx2 : ((a₀ - 1 : ℤ) : ℝ) + ((n - (a₀ - 1) : ℤ) : ℝ) + (h : ℝ) = ((n + h : ℤ) : ℝ) := by
            push_cast; ring
          have h1 : ∑ i ∈ Finset.range (d + 2), a i * (((a₀ - 1 : ℤ) : ℝ) + ((n - (a₀ - 1) : ℤ) : ℝ) + (h : ℝ)) ^ i =
              P (n + h) := Finset.sum_congr rfl fun i _ => by rw [hx2]
          have h2 : ∑ i ∈ Finset.range (d + 2), a i * (((a₀ - 1 : ℤ) : ℝ) + ((n - (a₀ - 1) : ℤ) : ℝ)) ^ i =
              P n := Finset.sum_congr rfl fun i _ => by rw [hx1]
          rw [h1, h2]; ring
      rw [← hstar_eq, norm_star]
      exact (mul_le_mul_of_nonneg_left hNh_le_N (by positivity)).trans hS_lb
    have hγ28_pos : 0 < γ ^ 2 / 8 := by positivity
    have hγ28_le1 : γ ^ 2 / 8 ≤ 1 := by nlinarith [sq_nonneg γ]
    obtain ⟨qh, hqh1, hqh_le, hqh_dist⟩ := hIH Nh hNh1 (γ ^ 2 / 8) hγ28_pos hγ28_le1 b hsum_u
    refine ⟨qh, Finset.mem_Icc.mpr ⟨hqh1, Nat.le_floor hqh_le⟩, ?_⟩
    have hd_mem : d ∈ Finset.Icc 1 d := Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩
    have hdist_d := hqh_dist d hd_mem
    rw [hbm] at hdist_d
    refine hdist_d.trans ?_
    have hNh_pow : (γ ^ 2 / 8) ^ d * (N : ℝ) ^ d ≤ (Nh : ℝ) ^ d := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) hNh_ge d
    have hdiv1 : Cd * (γ ^ 2 / 8) ^ (-Bd) / (Nh : ℝ) ^ d ≤
        Cd * (γ ^ 2 / 8) ^ (-Bd) / ((γ ^ 2 / 8) ^ d * (N : ℝ) ^ d) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hNh_pow
    refine hdiv1.trans (le_of_eq ?_)
    dsimp only [C₁, B₁]
    have hpow_combine : (γ ^ 2 / 8) ^ (-Bd) / (γ ^ 2 / 8) ^ d =
        (8 : ℝ) ^ (Bd + (d : ℝ)) * γ ^ (-(2 * Bd + 2 * (d : ℝ))) := by
      rw [← Real.rpow_natCast (γ ^ 2 / 8) d, ← Real.rpow_sub hγ28_pos]
      have hexp : -Bd - (d : ℝ) = -(Bd + (d : ℝ)) := by ring
      rw [hexp, Real.div_rpow (sq_nonneg γ) (by norm_num : (0 : ℝ) ≤ 8),
        Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 8), div_inv_eq_mul,
        ← Real.rpow_natCast γ 2, ← Real.rpow_mul hγ.le, mul_comm]
      congr 1
      congr 1; push_cast; ring
    rw [div_mul_eq_div_div, mul_div_assoc, hpow_combine]
    ring
  choose qh hqh_mem hqh_bound using hG_ih
  let qfn : ℤ → ℕ := fun h => if hh : h ∈ G then qh h hh else 1
  have hqfn_mem : ∀ h ∈ G, qfn h ∈ Finset.Icc 1 Q_max := by
    intro h hh; dsimp only [qfn]; simp only [eq_true hh, ↓reduceDIte]; exact hqh_mem h hh
  have hex_q0 : ∃ q₀ ∈ Finset.Icc 1 Q_max,
      (G.card : ℝ) / (Q_max : ℝ) ≤ ((G.filter (fun h => qfn h = q₀)).card : ℝ) := by
    by_contra hno
    push Not at hno
    have hsum_eq : (G.card : ℝ) = ∑ q₀ ∈ Finset.Icc 1 Q_max, ((G.filter (fun h => qfn h = q₀)).card : ℝ) := by
      have hnat : G.card = ∑ q₀ ∈ Finset.Icc 1 Q_max, (G.filter (fun h => qfn h = q₀)).card :=
        Finset.card_eq_sum_card_fiberwise hqfn_mem
      exact_mod_cast hnat
    have hQne : (Finset.Icc 1 Q_max).Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hQmax_ge⟩⟩
    have hsum_lt : ∑ q₀ ∈ Finset.Icc 1 Q_max, ((G.filter (fun h => qfn h = q₀)).card : ℝ) <
        ∑ _q₀ ∈ Finset.Icc 1 Q_max, (G.card : ℝ) / (Q_max : ℝ) :=
      Finset.sum_lt_sum_of_nonempty hQne fun q₀ hq₀ => hno q₀ hq₀
    have hcardQ : ((Finset.Icc 1 Q_max).card : ℝ) = (Q_max : ℝ) := by simp [Nat.card_Icc]
    have hQpos : (0 : ℝ) < (Q_max : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [Finset.sum_const, nsmul_eq_mul, hcardQ, mul_div_cancel₀ _ (ne_of_gt hQpos), ← hsum_eq] at hsum_lt
    exact lt_irrefl _ hsum_lt
  obtain ⟨q₀, hq0_mem, hq0_card⟩ := hex_q0
  have hq0_1 : 1 ≤ q₀ := (Finset.mem_Icc.mp hq0_mem).1
  have hq0_le : q₀ ≤ Q_max := (Finset.mem_Icc.mp hq0_mem).2
  let β_top : ℝ := (q₀ : ℝ) * ((d + 1 : ℕ) : ℝ) * a (d + 1)
  let ε_b : ℝ := C₁ * γ ^ (-B₁) / (N : ℝ) ^ d
  let γ_b : ℝ := C_b⁻¹ * γ ^ B_b
  have hεb_pos : 0 < ε_b := by positivity
  have hγb_pos : 0 < γ_b := by positivity
  have hγb_le1 : γ_b ≤ 1 := by
    dsimp only [γ_b]
    have h1 : C_b⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hCb_ge
    have h2 : γ ^ B_b ≤ 1 := Real.rpow_le_one hγ.le hγ1 (by dsimp only [B_b]; linarith)
    nlinarith [inv_nonneg.mpr (by linarith : (0 : ℝ) ≤ C_b)]
  have hεγ_b : 128 * ε_b ≤ γ_b := by
    dsimp only [ε_b, γ_b]
    have hNd : (N : ℝ) ≤ (N : ℝ) ^ d := by
      have : (N : ℝ) ^ 1 ≤ (N : ℝ) ^ d :=
        pow_le_pow_right₀ (by exact_mod_cast hN : (1 : ℝ) ≤ (N : ℝ)) hd
      simpa using this
    have hNd_lb : 128 * C₁ * C_b * γ ^ (-(B₁ + B_b)) ≤ (N : ℝ) ^ d := hN_bohr1.trans hNd
    rw [mul_div_assoc', div_le_iff₀ (pow_pos hNpos d)]
    have hcomb : γ ^ (-(B₁ + B_b)) * γ ^ B_b = γ ^ (-B₁) := by
      rw [← Real.rpow_add hγ]; congr 1; ring
    have hmul := mul_le_mul_of_nonneg_right hNd_lb (by positivity : 0 ≤ C_b⁻¹ * γ ^ B_b)
    have hsimp : 128 * C₁ * C_b * γ ^ (-(B₁ + B_b)) * (C_b⁻¹ * γ ^ B_b) = 128 * C₁ * γ ^ (-B₁) := by
      calc 128 * C₁ * C_b * γ ^ (-(B₁ + B_b)) * (C_b⁻¹ * γ ^ B_b)
          = 128 * C₁ * (C_b * C_b⁻¹) * (γ ^ (-(B₁ + B_b)) * γ ^ B_b) := by ring
        _ = 128 * C₁ * 1 * γ ^ (-B₁) := by rw [mul_inv_cancel₀ (by linarith), hcomb]
        _ = 128 * C₁ * γ ^ (-B₁) := by ring
    linarith
  have hNb_lb : 256 / γ_b ^ 2 ≤ (N : ℝ) := by
    have heq : 256 / γ_b ^ 2 = 256 * C_b ^ 2 * γ ^ (-(2 * B_b)) := by
      dsimp only [γ_b]
      rw [mul_pow, inv_pow, ← Real.rpow_natCast (γ ^ B_b) 2, ← Real.rpow_mul hγ.le,
        Real.rpow_neg hγ.le]
      have hne1 : C_b ^ 2 ≠ 0 := by positivity
      have hne2 : γ ^ (2 * B_b) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hγ _)
      have hmul2 : B_b * ((2 : ℕ) : ℝ) = 2 * B_b := by push_cast; ring
      rw [hmul2]
      field_simp [hne1, hne2]
    rw [heq]; exact hN_bohr2
  have hprop_b : γ_b * (2 * (N : ℝ) + 1) ≤
      (((Finset.Icc (-(N : ℤ)) N).filter (fun h : ℤ => distInt ((h : ℝ) * β_top) ≤ ε_b)).card : ℝ) := by
    have hsub : G.filter (fun h => qfn h = q₀) ⊆
        (Finset.Icc (-(N : ℤ)) N).filter (fun h : ℤ => distInt ((h : ℝ) * β_top) ≤ ε_b) := by
      intro h hh
      rw [Finset.mem_filter] at hh
      have hhG : h ∈ G := hh.1
      have hqeq : qh h hhG = q₀ := by
        have := hh.2
        dsimp only [qfn] at this
        simp only [eq_true hhG, ↓reduceDIte] at this
        exact this
      rw [Finset.mem_filter]
      refine ⟨(Finset.mem_filter.mp hhG).1, ?_⟩
      have hbd := hqh_bound h hhG
      rw [hqeq] at hbd
      have harg : (h : ℝ) * β_top = (q₀ : ℝ) * (((d + 1 : ℕ) : ℝ) * (h : ℝ) * a (d + 1)) := by
        dsimp only [β_top]; ring
      rw [harg]; exact hbd
    have hcard_le : ((G.filter (fun h => qfn h = q₀)).card : ℝ) ≤
        (((Finset.Icc (-(N : ℤ)) N).filter (fun h : ℤ => distInt ((h : ℝ) * β_top) ≤ ε_b)).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hsub
    have hQpos : (0 : ℝ) < (Q_max : ℝ) := Nat.cast_pos.mpr (by omega)
    have hQbound : γ_b * (2 * (N : ℝ) + 1) ≤ (G.card : ℝ) / (Q_max : ℝ) := by
      rw [le_div_iff₀ hQpos]
      have hprod_eq : γ_b * (2 * (N : ℝ) + 1) * (Cd * (8 : ℝ) ^ Bd * γ ^ (-(2 * Bd))) =
          γ ^ 2 / 16 * (2 * (N : ℝ) + 1) := by
        dsimp only [γ_b, C_b, B_b]
        have hpow : γ ^ (2 * Bd + 2) * γ ^ (-(2 * Bd)) = γ ^ 2 := by
          rw [← Real.rpow_add hγ]
          have : 2 * Bd + 2 + -(2 * Bd) = ((2 : ℕ) : ℝ) := by push_cast; ring
          rw [this, Real.rpow_natCast]
        have hne : Cd * (8 : ℝ) ^ Bd ≠ 0 := by positivity
        calc (16 * Cd * (8 : ℝ) ^ Bd)⁻¹ * γ ^ (2 * Bd + 2) * (2 * (N : ℝ) + 1) * (Cd * (8 : ℝ) ^ Bd * γ ^ (-(2 * Bd)))
            = (16 : ℝ)⁻¹ * ((Cd * (8 : ℝ) ^ Bd)⁻¹ * (Cd * (8 : ℝ) ^ Bd)) * (γ ^ (2 * Bd + 2) * γ ^ (-(2 * Bd))) * (2 * (N : ℝ) + 1) := by
              rw [mul_assoc 16, mul_inv]; ring
          _ = (16 : ℝ)⁻¹ * γ ^ 2 * (2 * (N : ℝ) + 1) := by
              rw [inv_mul_cancel₀ hne, mul_one, hpow]
          _ = γ ^ 2 / 16 * (2 * (N : ℝ) + 1) := by ring
      calc γ_b * (2 * (N : ℝ) + 1) * (Q_max : ℝ)
          ≤ γ_b * (2 * (N : ℝ) + 1) * (Cd * (8 : ℝ) ^ Bd * γ ^ (-(2 * Bd))) :=
            mul_le_mul_of_nonneg_left hQmax_le (by positivity)
        _ = γ ^ 2 / 16 * (2 * (N : ℝ) + 1) := hprod_eq
        _ ≤ (G.card : ℝ) := hG_card
    exact hQbound.trans (hq0_card.trans hcard_le)
  obtain ⟨q₁, hq1_1, hq1_le, hq1_dist⟩ :=
    bohr_large_proportion hεb_pos hγb_pos hγb_le1 hεγ_b hNb_lb hprop_b
  refine ⟨q₁ * q₀ * (d + 1), Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (Nat.succ_pos d), ?_, ?_⟩
  · have hq1_9 : (q₁ : ℝ) ≤ 9 * C_b * γ ^ (-B_b) := by
      have h1 : 8 / γ_b + 1 ≤ 9 / γ_b := by
        have h1g : (1 : ℝ) ≤ 1 / γ_b := (one_le_div hγb_pos).mpr hγb_le1
        have hadd : 8 / γ_b + 1 / γ_b = 9 / γ_b := by ring
        linarith only [h1g, hadd]
      have h2 : 9 / γ_b = 9 * C_b * γ ^ (-B_b) := by
        dsimp only [γ_b]
        rw [Real.rpow_neg hγ.le]
        have hne1 : C_b ≠ 0 := by linarith
        have hne2 : γ ^ B_b ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hγ _)
        field_simp [hne1, hne2]
      linarith
    have hq0_r : (q₀ : ℝ) ≤ Cd * (8 : ℝ) ^ Bd * γ ^ (-(2 * Bd)) :=
      (by exact_mod_cast hq0_le : (q₀ : ℝ) ≤ (Q_max : ℝ)).trans hQmax_le
    push_cast
    calc (q₁ : ℝ) * (q₀ : ℝ) * ((d : ℝ) + 1)
        ≤ (9 * C_b * γ ^ (-B_b)) * (Cd * (8 : ℝ) ^ Bd * γ ^ (-(2 * Bd))) * ((d + 1 : ℕ) : ℝ) := by
          have h12 : (q₁ : ℝ) * (q₀ : ℝ) ≤ (9 * C_b * γ ^ (-B_b)) * (Cd * (8 : ℝ) ^ Bd * γ ^ (-(2 * Bd))) :=
            mul_le_mul hq1_9 hq0_r (Nat.cast_nonneg q₀) (by positivity)
          have hcast : ((d : ℝ) + 1) = ((d + 1 : ℕ) : ℝ) := by push_cast; ring
          rw [hcast]
          exact mul_le_mul_of_nonneg_right h12 (by positivity)
      _ = C_q * γ ^ (-B_q) := by
          dsimp only [C_q, B_q]
          have hpow : γ ^ (-B_b) * γ ^ (-(2 * Bd)) = γ ^ (-(B_b + 2 * Bd)) := by
            rw [← Real.rpow_add hγ]; congr 1; ring
          calc (9 * C_b * γ ^ (-B_b)) * (Cd * (8 : ℝ) ^ Bd * γ ^ (-(2 * Bd))) * ((d + 1 : ℕ) : ℝ)
              = 9 * C_b * Cd * (8 : ℝ) ^ Bd * ((d + 1 : ℕ) : ℝ) * (γ ^ (-B_b) * γ ^ (-(2 * Bd))) := by ring
            _ = _ := by rw [hpow]
  · have harg : ((q₁ * q₀ * (d + 1) : ℕ) : ℝ) * a (d + 1) = (q₁ : ℝ) * β_top := by
      dsimp only [β_top]; push_cast; ring
    rw [harg]
    refine hq1_dist.trans (le_of_eq ?_)
    dsimp only [ε_b, γ_b, C_top, B_top]
    have hpow : γ ^ (-B₁) / (γ ^ B_b) ^ 2 = γ ^ (-(B₁ + 2 * B_b)) := by
      rw [← Real.rpow_natCast (γ ^ B_b) 2, ← Real.rpow_mul hγ.le, ← Real.rpow_sub hγ]
      congr 1; push_cast; ring
    have hneC : C_b ^ 2 ≠ 0 := by positivity
    have hneG : (γ ^ B_b) ^ 2 ≠ 0 := ne_of_gt (sq_pos_of_pos (Real.rpow_pos_of_pos hγ _))
    have hneNd : (N : ℝ) ^ d ≠ 0 := pow_ne_zero d (ne_of_gt hNpos)
    have hneN : (N : ℝ) ≠ 0 := ne_of_gt hNpos
    rw [mul_pow, inv_pow, pow_succ]
    calc 512 * (C₁ * γ ^ (-B₁) / (N : ℝ) ^ d) / ((C_b ^ 2)⁻¹ * (γ ^ B_b) ^ 2 * (N : ℝ))
        = 512 * C₁ * C_b ^ 2 * (γ ^ (-B₁) / (γ ^ B_b) ^ 2) / ((N : ℝ) ^ d * (N : ℝ)) := by
          field_simp [hneC, hneG, hneNd, hneN]
      _ = 512 * C₁ * C_b ^ 2 * γ ^ (-(B₁ + 2 * B_b)) / ((N : ℝ) ^ d * (N : ℝ)) := by rw [hpow]

/-- Partition `[1, N]` into arithmetic progressions of step `q_top` and length `L` and pigeonhole one. -/
private lemma weyl_step_ap_pigeonhole {d N L q_top : ℕ} (hN : 1 ≤ N) (hL : 1 ≤ L) (hqt : 1 ≤ q_top)
    {γ : ℝ} (hγ : 0 < γ) (hγ1 : γ ≤ 1)
    (hqL_le : (q_top : ℝ) * (L : ℝ) ≤ γ / 128 * (N : ℝ))
    (a : ℕ → ℝ)
    (hsum : γ * (N : ℝ) ≤ ‖∑ n ∈ Finset.Icc (1 : ℤ) N, eC (∑ i ∈ Finset.range (d + 2), a i * (n : ℝ) ^ i)‖) :
    ∃ n₀ : ℤ, |(n₀ : ℝ)| ≤ (N : ℝ) ∧
      3 * γ / 4 * (L : ℝ) ≤
        ‖∑ z ∈ Finset.Icc (1 : ℤ) (L : ℤ),
          eC (∑ i ∈ Finset.range (d + 2), a i * ((n₀ + (q_top : ℤ) * z : ℤ) : ℝ) ^ i)‖ := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hqL_nat_pos : 0 < q_top * L := Nat.mul_pos (by omega) (by omega)
  have hqL_le_N : q_top * L ≤ N := by
    have : ((q_top * L : ℕ) : ℝ) ≤ (N : ℝ) := by push_cast; nlinarith [hqL_le]
    exact_mod_cast this
  let K_ap : ℕ := N / (q_top * L)
  have hKap_pos : 1 ≤ K_ap := Nat.div_pos hqL_le_N hqL_nat_pos
  let P : ℤ → ℝ := fun n => ∑ i ∈ Finset.range (d + 2), a i * (n : ℝ) ^ i
  let M_body : ℕ := K_ap * (q_top * L)
  have hMbody_le : M_body ≤ N := Nat.div_mul_le_self N (q_top * L)
  have htail_lt : N - M_body < q_top * L := by
    have := Nat.mod_lt N hqL_nat_pos
    have hdm := Nat.div_add_mod N (q_top * L)
    rw [mul_comm] at hdm
    dsimp only [M_body, K_ap] at *
    omega
  let n0 : ℕ × ℕ → ℤ := fun p => 1 + (p.1 : ℤ) + (p.2 : ℤ) * (q_top : ℤ) * (L : ℤ) - (q_top : ℤ)
  have hbody_sum :
      ∑ n ∈ Finset.Icc (1 : ℤ) (M_body : ℤ), eC (P n) =
      ∑ p ∈ Finset.range q_top ×ˢ Finset.range K_ap,
        ∑ z ∈ Finset.Icc (1 : ℤ) (L : ℤ), eC (P (n0 p + (q_top : ℤ) * z)) := by
    rw [← Finset.sum_product']
    refine Finset.sum_bij (fun n _ =>
        ((((n - 1).toNat % q_top, (n - 1).toNat / q_top / L)), ((((n - 1).toNat / q_top % L : ℕ) : ℤ) + 1)))
      ?_ ?_ ?_ ?_
    · intro n hn
      rw [Finset.mem_Icc] at hn
      rw [Finset.mem_product, Finset.mem_product, Finset.mem_range, Finset.mem_range, Finset.mem_Icc]
      have hn' : (n - 1).toNat < K_ap * (q_top * L) := by omega
      have hdiv1 : (n - 1).toNat / q_top < K_ap * L := by
        have h1 : (n - 1).toNat < (K_ap * L) * q_top := by linarith
        exact Nat.div_lt_of_lt_mul (by linarith)
      have hdiv2 : (n - 1).toNat / q_top / L < K_ap :=
        Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hdiv1)
      have hmod1 : (n - 1).toNat % q_top < q_top := Nat.mod_lt _ (by omega)
      have hmod2 : (n - 1).toNat / q_top % L < L := Nat.mod_lt _ (by omega)
      refine ⟨⟨hmod1, hdiv2⟩, by omega, by omega⟩
    · intro n₁ hn₁ n₂ hn₂ heq
      rw [Finset.mem_Icc] at hn₁ hn₂
      have h1 : (n₁ - 1).toNat % q_top = (n₂ - 1).toNat % q_top := congrArg (fun x => x.1.1) heq
      have h2 : (n₁ - 1).toNat / q_top / L = (n₂ - 1).toNat / q_top / L := congrArg (fun x => x.1.2) heq
      have h3 : (n₁ - 1).toNat / q_top % L = (n₂ - 1).toNat / q_top % L := by
        have := congrArg Prod.snd heq; dsimp only at this; omega
      have hq : (n₁ - 1).toNat / q_top = (n₂ - 1).toNat / q_top := by
        rw [← Nat.div_add_mod ((n₁ - 1).toNat / q_top) L, ← Nat.div_add_mod ((n₂ - 1).toNat / q_top) L, h2, h3]
      have hnat : (n₁ - 1).toNat = (n₂ - 1).toNat := by
        rw [← Nat.div_add_mod (n₁ - 1).toNat q_top, ← Nat.div_add_mod (n₂ - 1).toNat q_top, hq, h1]
      omega
    · rintro ⟨⟨r₀, m⟩, z⟩ hz
      rw [Finset.mem_product, Finset.mem_product, Finset.mem_range, Finset.mem_range, Finset.mem_Icc] at hz
      dsimp only at hz
      let nval : ℤ := 1 + (r₀ : ℤ) + (q_top : ℤ) * ((m : ℤ) * (L : ℤ) + (z - 1))
      have hnval_mem : nval ∈ Finset.Icc (1 : ℤ) (M_body : ℤ) := by
        rw [Finset.mem_Icc]
        have h1 : (0 : ℤ) ≤ (r₀ : ℤ) := Int.natCast_nonneg r₀
        have h2 : (0 : ℤ) ≤ (m : ℤ) * (L : ℤ) + (z - 1) := by nlinarith
        have h3 : (m : ℤ) * (L : ℤ) + (z - 1) ≤ (K_ap : ℤ) * (L : ℤ) - 1 := by
          have hm1 : (m : ℤ) + 1 ≤ (K_ap : ℤ) := by exact_mod_cast hz.1.2
          nlinarith
        have h4 : (r₀ : ℤ) ≤ (q_top : ℤ) - 1 := by omega
        have h5 : (M_body : ℤ) = (K_ap : ℤ) * ((q_top : ℤ) * (L : ℤ)) := by
          dsimp only [M_body]; push_cast; ring
        constructor <;> nlinarith
      refine ⟨nval, hnval_mem, ?_⟩
      have hn' : (nval - 1).toNat = r₀ + q_top * (m * L + (z - 1).toNat) := by
        have hz0 : ((z - 1).toNat : ℤ) = z - 1 := Int.toNat_of_nonneg (by omega)
        have heq : nval - 1 = ((r₀ + q_top * (m * L + (z - 1).toNat) : ℕ) : ℤ) := by
          dsimp only [nval]; push_cast; rw [hz0]; ring
        rw [heq, Int.toNat_natCast]
      have hmod1 : (nval - 1).toNat % q_top = r₀ := by
        rw [hn', Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hz.1.1]
      have hdiv1 : (nval - 1).toNat / q_top = m * L + (z - 1).toNat := by
        rw [hn', Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hz.1.1, zero_add]
      have hz_lt : (z - 1).toNat < L := by omega
      have hmod2 : (nval - 1).toNat / q_top % L = (z - 1).toNat := by
        rw [hdiv1, mul_comm m L, Nat.mul_add_mod, Nat.mod_eq_of_lt hz_lt]
      have hdiv2 : (nval - 1).toNat / q_top / L = m := by
        rw [hdiv1, mul_comm m L, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hz_lt, add_zero]
      ext
      · exact hmod1
      · exact hdiv2
      · dsimp only; rw [hmod2]; omega
    · intro n hn
      rw [Finset.mem_Icc] at hn
      congr 2
      dsimp only [n0]
      have hd1 := Nat.div_add_mod (n - 1).toNat q_top
      have hd2 := Nat.div_add_mod ((n - 1).toNat / q_top) L
      have h1 : (n - 1) = (((n - 1).toNat : ℕ) : ℤ) := (Int.toNat_of_nonneg (by omega)).symm
      have h2 : (((n - 1).toNat : ℕ) : ℤ) =
          (((n - 1).toNat % q_top : ℕ) : ℤ) + (q_top : ℤ) * ((((n - 1).toNat / q_top / L : ℕ) : ℤ) * (L : ℤ) + (((n - 1).toNat / q_top % L : ℕ) : ℤ)) := by
        have hnat : (n - 1).toNat = (n - 1).toNat % q_top + q_top * ((n - 1).toNat / q_top / L * L + (n - 1).toNat / q_top % L) := by
          nlinarith
        exact_mod_cast hnat
      have hn_eq : n = 1 + ((((n - 1).toNat % q_top : ℕ) : ℤ) + (q_top : ℤ) * ((((n - 1).toNat / q_top / L : ℕ) : ℤ) * (L : ℤ) + (((n - 1).toNat / q_top % L : ℕ) : ℤ))) := by
        calc n = 1 + (n - 1) := by ring
          _ = 1 + (((n - 1).toNat : ℕ) : ℤ) := congrArg (1 + ·) h1
          _ = _ := congrArg (1 + ·) h2
      calc n = 1 + ((((n - 1).toNat % q_top : ℕ) : ℤ) + (q_top : ℤ) * ((((n - 1).toNat / q_top / L : ℕ) : ℤ) * (L : ℤ) + (((n - 1).toNat / q_top % L : ℕ) : ℤ))) := hn_eq
        _ = _ := by ring
  have hbody_lb : 3 * γ / 4 * ((q_top : ℝ) * (K_ap : ℝ) * (L : ℝ)) ≤
      ∑ p ∈ Finset.range q_top ×ˢ Finset.range K_ap,
        ‖∑ z ∈ Finset.Icc (1 : ℤ) (L : ℤ), eC (P (n0 p + (q_top : ℤ) * z))‖ := by
    have hsplitI : Finset.Icc (1 : ℤ) N =
        Finset.Icc (1 : ℤ) (M_body : ℤ) ∪ Finset.Icc ((M_body : ℤ) + 1) N := by
      ext n; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    have hdisj : Disjoint (Finset.Icc (1 : ℤ) (M_body : ℤ)) (Finset.Icc ((M_body : ℤ) + 1) N) := by
      rw [Finset.disjoint_left]; intro n h1 h2; rw [Finset.mem_Icc] at h1 h2; omega
    have htail_norm : ‖∑ n ∈ Finset.Icc ((M_body : ℤ) + 1) N, eC (P n)‖ ≤ γ / 4 * (N : ℝ) := by
      calc ‖∑ n ∈ Finset.Icc ((M_body : ℤ) + 1) N, eC (P n)‖
          ≤ ∑ n ∈ Finset.Icc ((M_body : ℤ) + 1) N, ‖eC (P n)‖ := norm_sum_le _ _
        _ = ((Finset.Icc ((M_body : ℤ) + 1) N).card : ℝ) := by simp [norm_eC]
        _ = ((N - M_body : ℕ) : ℝ) := by
            have : (Finset.Icc ((M_body : ℤ) + 1) N).card = N - M_body := by rw [Int.card_Icc]; omega
            exact_mod_cast this
        _ ≤ (q_top : ℝ) * (L : ℝ) := by
            have : ((N - M_body : ℕ) : ℝ) ≤ ((q_top * L : ℕ) : ℝ) := by exact_mod_cast htail_lt.le
            simpa using this
        _ ≤ γ / 4 * (N : ℝ) := by
            have hγN : 0 ≤ γ * (N : ℝ) := by positivity
            linarith [hqL_le, hγN]
    have htri : ‖∑ n ∈ Finset.Icc (1 : ℤ) N, eC (P n)‖ ≤
        ‖∑ n ∈ Finset.Icc (1 : ℤ) (M_body : ℤ), eC (P n)‖ +
        ‖∑ n ∈ Finset.Icc ((M_body : ℤ) + 1) N, eC (P n)‖ := by
      rw [hsplitI, Finset.sum_union hdisj]; exact norm_add_le _ _
    have hbody_ge : 3 * γ / 4 * (N : ℝ) ≤ ‖∑ n ∈ Finset.Icc (1 : ℤ) (M_body : ℤ), eC (P n)‖ := by
      linarith [hsum, htri, htail_norm]
    have hMleN : (q_top : ℝ) * (K_ap : ℝ) * (L : ℝ) ≤ (N : ℝ) := by
      have : ((M_body : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast hMbody_le
      dsimp only [M_body] at this; push_cast at this; linarith
    have h1 : 3 * γ / 4 * ((q_top : ℝ) * (K_ap : ℝ) * (L : ℝ)) ≤ 3 * γ / 4 * (N : ℝ) :=
      mul_le_mul_of_nonneg_left hMleN (by positivity)
    rw [hbody_sum] at hbody_ge
    exact h1.trans (hbody_ge.trans (norm_sum_le _ _))
  have hex_p : ∃ p ∈ Finset.range q_top ×ˢ Finset.range K_ap,
      3 * γ / 4 * (L : ℝ) ≤ ‖∑ z ∈ Finset.Icc (1 : ℤ) (L : ℤ), eC (P (n0 p + (q_top : ℤ) * z))‖ := by
    by_contra hno
    push Not at hno
    have hne : (Finset.range q_top ×ˢ Finset.range K_ap).Nonempty :=
      ⟨(0, 0), Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩⟩
    have hlt := Finset.sum_lt_sum_of_nonempty hne hno
    rw [Finset.sum_const, Finset.card_product, Finset.card_range, Finset.card_range, nsmul_eq_mul] at hlt
    push_cast at hlt
    linarith
  obtain ⟨p_star, hp_mem, hp_lb⟩ := hex_p
  refine ⟨n0 p_star, ?_, hp_lb⟩
  rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hp_mem
  have hlo : -(N : ℤ) ≤ n0 p_star := by
    dsimp only [n0]
    have hqt : (q_top : ℤ) ≤ (N : ℤ) := by
      have : q_top ≤ q_top * L := Nat.le_mul_of_pos_right q_top (by omega)
      exact_mod_cast this.trans hqL_le_N
    nlinarith
  have hhi : n0 p_star ≤ (N : ℤ) := by
    dsimp only [n0]
    have hm1 : (p_star.2 : ℤ) + 1 ≤ (K_ap : ℤ) := by exact_mod_cast hp_mem.2
    have hr1 : (p_star.1 : ℤ) + 1 ≤ (q_top : ℤ) := by exact_mod_cast hp_mem.1
    have hM : (K_ap : ℤ) * (q_top : ℤ) * (L : ℤ) ≤ (N : ℤ) := by
      have : ((M_body : ℕ) : ℤ) ≤ (N : ℤ) := by exact_mod_cast hMbody_le
      dsimp only [M_body] at this; push_cast at this; linarith
    nlinarith
  rw [abs_le]
  exact ⟨by exact_mod_cast hlo, by exact_mod_cast hhi⟩

private noncomputable def weylShiftC (d q_top : ℕ) (n₀ : ℤ) (a : ℕ → ℝ) (j : ℕ) : ℝ :=
  (q_top : ℝ) ^ j * ∑ i ∈ Finset.Icc j (d + 1), a i * (Nat.choose i j : ℝ) * (n₀ : ℝ) ^ (i - j)

/-- Helper Part B1: freezes `a (d + 1)` on an AP of step `q_top` and length `L` and invokes `hIH`. -/
private lemma weyl_step_partB_drop (d : ℕ) {Cd Bd C_q B_q C_top B_top : ℝ}
    (hCq_ge : 1 ≤ C_q) (hBq_nn : 0 ≤ B_q) (hCtop_ge : 1 ≤ C_top) (hBtop_nn : 0 ≤ B_top)
    (hIH : ∀ (N : ℕ), 1 ≤ N → ∀ (γ : ℝ), 0 < γ → γ ≤ 1 → ∀ (a : ℕ → ℝ),
      γ * (N : ℝ) ≤ ‖∑ n ∈ Finset.Icc (1 : ℤ) N, eC (∑ i ∈ Finset.range (d + 1), a i * (n : ℝ) ^ i)‖ →
      ∃ q : ℕ, 1 ≤ q ∧ (q : ℝ) ≤ Cd * γ ^ (-Bd) ∧
        ∀ i ∈ Finset.Icc 1 d, distInt ((q : ℝ) * a i) ≤ Cd * γ ^ (-Bd) / (N : ℝ) ^ i)
    {N : ℕ} (hN : 1 ≤ N) {γ : ℝ} (hγ : 0 < γ) (hγ1 : γ ≤ 1)
    (a : ℕ → ℝ)
    (hsum : γ * (N : ℝ) ≤ ‖∑ n ∈ Finset.Icc (1 : ℤ) N, eC (∑ i ∈ Finset.range (d + 2), a i * (n : ℝ) ^ i)‖)
    {q_top : ℕ} (hqtop_1 : 1 ≤ q_top) (hqtop_le : (q_top : ℝ) ≤ C_q * γ ^ (-B_q))
    (hqtop_dist : distInt ((q_top : ℝ) * a (d + 1)) ≤ C_top * γ ^ (-B_top) / (N : ℝ) ^ (d + 1))
    (hN_ap : 16 * (128 * ((d + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (d + 1) * (C_top + 1) * (C_q + 1)) * C_q *
      γ ^ (-((B_top + B_q + 1) + B_q + 2)) ≤ (N : ℝ)) :
    let C_L : ℝ := 128 * ((d + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (d + 1) * (C_top + 1) * (C_q + 1)
    let B_L : ℝ := B_top + B_q + 1
    ∃ (n₀ : ℤ) (L q₂ : ℕ), |(n₀ : ℝ)| ≤ (N : ℝ) ∧ 1 ≤ L ∧ (N : ℝ) / (2 * C_L * γ ^ (-B_L)) ≤ (L : ℝ) ∧
      1 ≤ q₂ ∧ (q₂ : ℝ) ≤ Cd * (4 : ℝ) ^ Bd * γ ^ (-Bd) ∧
      ∀ j ∈ Finset.Icc 1 d, distInt ((q₂ : ℝ) * weylShiftC d q_top n₀ a j) ≤ Cd * (γ / 4) ^ (-Bd) / (L : ℝ) ^ j := by
  intro C_L B_L
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hγ_ge1 : ∀ {E : ℝ}, 0 ≤ E → 1 ≤ γ ^ (-E) := by
    intro E hE
    rw [Real.rpow_neg hγ.le]
    exact (one_le_inv₀ (Real.rpow_pos_of_pos hγ _)).mpr (Real.rpow_le_one hγ.le hγ1 hE)
  have hCL_ge : 1 ≤ C_L := by
    dsimp only [C_L]
    have hd1 : (1 : ℝ) ≤ ((d + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ d + 1)
    have h2p : (1 : ℝ) ≤ (2 : ℝ) ^ (d + 1) := one_le_pow₀ (by norm_num)
    have ha1 : (1 : ℝ) ≤ 128 * ((d + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (d + 1) := by nlinarith
    have ha2 : (1 : ℝ) ≤ (C_top + 1) * (C_q + 1) := by nlinarith
    nlinarith
  let r_top : ℤ := round ((q_top : ℝ) * a (d + 1))
  let δ_top : ℝ := (q_top : ℝ) * a (d + 1) - (r_top : ℝ)
  have hδtop_abs : |δ_top| ≤ C_top * γ ^ (-B_top) / (N : ℝ) ^ (d + 1) := by
    simpa [δ_top, r_top, distInt] using hqtop_dist
  let L : ℕ := ⌊(N : ℝ) / (C_L * γ ^ (-B_L))⌋₊
  have hN_div_ge16 : 16 * C_q * γ ^ (-(B_q + 2)) ≤ (N : ℝ) / (C_L * γ ^ (-B_L)) := by
    rw [le_div_iff₀ (by positivity)]
    have hpow : γ ^ (-(B_q + 2)) * γ ^ (-B_L) = γ ^ (-(B_L + B_q + 2)) := by
      rw [← Real.rpow_add hγ]; congr 1; ring
    have h2 : 16 * C_q * γ ^ (-(B_q + 2)) * (C_L * γ ^ (-B_L)) = 16 * C_L * C_q * γ ^ (-(B_L + B_q + 2)) := by
      rw [← hpow]; ring
    linarith
  have hL_ge2 : (2 : ℝ) ≤ (N : ℝ) / (C_L * γ ^ (-B_L)) := by
    have h1 : (16 : ℝ) ≤ 16 * C_q * γ ^ (-(B_q + 2)) := by
      have hg := hγ_ge1 (by linarith : 0 ≤ B_q + 2)
      nlinarith
    linarith
  have hL1 : 1 ≤ L := Nat.le_floor (by linarith)
  have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
  have hL_le : (L : ℝ) ≤ (N : ℝ) / (C_L * γ ^ (-B_L)) := Nat.floor_le (by positivity)
  have hL_ge : (N : ℝ) / (2 * C_L * γ ^ (-B_L)) ≤ (L : ℝ) := by
    have hfl := Nat.lt_floor_add_one ((N : ℝ) / (C_L * γ ^ (-B_L)))
    have : (N : ℝ) / (2 * C_L * γ ^ (-B_L)) = ((N : ℝ) / (C_L * γ ^ (-B_L))) / 2 := by ring
    linarith
  have hqL_le : (q_top : ℝ) * (L : ℝ) ≤ γ / 128 * (N : ℝ) := by
    have h1 : (q_top : ℝ) * (L : ℝ) ≤ (C_q * γ ^ (-B_q)) * ((N : ℝ) / (C_L * γ ^ (-B_L))) :=
      mul_le_mul hqtop_le hL_le hL_pos.le (by positivity)
    have hpow : γ ^ (-B_q) / γ ^ (-B_L) = γ ^ (B_top + 1) := by
      rw [← Real.rpow_sub hγ]; congr 1; dsimp only [B_L]; ring
    have hγtop : γ ^ (B_top + 1) ≤ γ := by
      have := Real.rpow_le_rpow_of_exponent_ge hγ hγ1 (by linarith : (1 : ℝ) ≤ B_top + 1)
      simpa using this
    have hCqCL : C_q / C_L ≤ 1 / 128 := by
      rw [div_le_div_iff₀ (by linarith only [hCL_ge]) (by norm_num)]
      dsimp only [C_L]
      have hd1 : (1 : ℝ) ≤ ((d + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ d + 1)
      have h2p : (1 : ℝ) ≤ (2 : ℝ) ^ (d + 1) := one_le_pow₀ (by norm_num)
      have h12 : (1 : ℝ) ≤ ((d + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (d + 1) := one_le_mul_of_one_le_of_one_le hd1 h2p
      have ha : (1 : ℝ) ≤ ((d + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (d + 1) * (C_top + 1) :=
        one_le_mul_of_one_le_of_one_le h12 (by linarith only [hCtop_ge])
      nlinarith only [ha, hCq_ge]
    calc (q_top : ℝ) * (L : ℝ)
        ≤ (C_q * γ ^ (-B_q)) * ((N : ℝ) / (C_L * γ ^ (-B_L))) := h1
      _ = (C_q / C_L) * (γ ^ (-B_q) / γ ^ (-B_L)) * (N : ℝ) := by ring
      _ = (C_q / C_L) * γ ^ (B_top + 1) * (N : ℝ) := by rw [hpow]
      _ ≤ (1 / 128) * γ * (N : ℝ) :=
          mul_le_mul_of_nonneg_right (mul_le_mul hCqCL hγtop (Real.rpow_nonneg hγ.le _) (by norm_num)) hNpos.le
      _ = γ / 128 * (N : ℝ) := by ring
  obtain ⟨n₀, hn0_abs, hp_lb⟩ := weyl_step_ap_pigeonhole hN hL1 hqtop_1 hγ hγ1 hqL_le a hsum
  let P : ℤ → ℝ := fun n => ∑ i ∈ Finset.range (d + 2), a i * (n : ℝ) ^ i
  let c : ℕ → ℝ := weylShiftC d q_top n₀ a
  have hpert : ∀ z ∈ Finset.Icc (1 : ℤ) (L : ℤ),
      ‖eC (P (n₀ + (q_top : ℤ) * z)) - eC (∑ j ∈ Finset.range (d + 1), c j * (z : ℝ) ^ j)‖ ≤ γ / 16 := by
    intro z hz
    rw [Finset.mem_Icc] at hz
    have hz_pos : (0 : ℝ) ≤ (z : ℝ) := by exact_mod_cast (by omega : (0 : ℤ) ≤ z)
    have hz_leL : (z : ℝ) ≤ (L : ℝ) := by exact_mod_cast hz.2
    have hP_exp : P (n₀ + (q_top : ℤ) * z) =
        (∑ j ∈ Finset.range (d + 1), c j * (z : ℝ) ^ j) +
        ((r_top * ((q_top : ℤ) ^ d) * z ^ (d + 1) : ℤ) : ℝ) +
        δ_top * (q_top : ℝ) ^ d * (z : ℝ) ^ (d + 1) := by
      dsimp only [P, c, weylShiftC]
      have hcast : ((n₀ + (q_top : ℤ) * z : ℤ) : ℝ) = (n₀ : ℝ) + (q_top : ℝ) * (z : ℝ) := by push_cast; ring
      simp_rw [hcast]
      rw [poly_shift_scale_expand (d + 1) a (n₀ : ℝ) (q_top : ℝ) (z : ℝ), Finset.sum_range_succ]
      have htop_c : (q_top : ℝ) ^ (d + 1) *
          (∑ i ∈ Finset.Icc (d + 1) (d + 1), a i * (Nat.choose i (d + 1) : ℝ) * (n₀ : ℝ) ^ (i - (d + 1))) *
          (z : ℝ) ^ (d + 1) =
          ((r_top * ((q_top : ℤ) ^ d) * z ^ (d + 1) : ℤ) : ℝ) +
          δ_top * (q_top : ℝ) ^ d * (z : ℝ) ^ (d + 1) := by
        simp only [Finset.Icc_self, Finset.sum_singleton, Nat.choose_self, Nat.cast_one,
          Nat.sub_self, pow_zero, mul_one]
        dsimp only [δ_top]
        push_cast
        rw [pow_succ (q_top : ℝ) d]
        ring
      rw [htop_c]; ring
    have heC_eq : eC (P (n₀ + (q_top : ℤ) * z)) =
        eC (∑ j ∈ Finset.range (d + 1), c j * (z : ℝ) ^ j) * eC (δ_top * (q_top : ℝ) ^ d * (z : ℝ) ^ (d + 1)) := by
      rw [hP_exp, eC_add, eC_add, eC_int, mul_one]
    rw [heC_eq]
    have hfact : eC (∑ j ∈ Finset.range (d + 1), c j * (z : ℝ) ^ j) * eC (δ_top * (q_top : ℝ) ^ d * (z : ℝ) ^ (d + 1)) -
        eC (∑ j ∈ Finset.range (d + 1), c j * (z : ℝ) ^ j) =
        eC (∑ j ∈ Finset.range (d + 1), c j * (z : ℝ) ^ j) * (eC (δ_top * (q_top : ℝ) ^ d * (z : ℝ) ^ (d + 1)) - 1) := by
      ring
    rw [hfact, norm_mul, norm_eC, one_mul]
    refine (norm_eC_sub_one_le _).trans ?_
    have hdist_le : distInt (δ_top * (q_top : ℝ) ^ d * (z : ℝ) ^ (d + 1)) ≤
        |δ_top| * (q_top : ℝ) ^ d * (L : ℝ) ^ (d + 1) := by
      refine (distInt_le_abs_sub _ 0).trans ?_
      simp only [Int.cast_zero, sub_zero, abs_mul, abs_pow, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) q_top),
        abs_of_nonneg hz_pos]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hz_pos hz_leL (d + 1))
        (mul_nonneg (abs_nonneg _) (pow_nonneg (Nat.cast_nonneg q_top) d))
    have hqL_N : (q_top : ℝ) * (L : ℝ) ≤ (N : ℝ) := by nlinarith only [hqL_le, hγ, hγ1, hNpos]
    have herr : |δ_top| * (q_top : ℝ) ^ d * (L : ℝ) ^ (d + 1) ≤ γ / 128 := by
      have hrew : (q_top : ℝ) ^ d * (L : ℝ) ^ (d + 1) = ((q_top : ℝ) * (L : ℝ)) ^ d * (L : ℝ) := by
        rw [mul_pow, pow_succ]; ring
      rw [mul_assoc, hrew]
      have h1 : ((q_top : ℝ) * (L : ℝ)) ^ d * (L : ℝ) ≤ (N : ℝ) ^ d * ((N : ℝ) / (C_L * γ ^ (-B_L))) :=
        mul_le_mul (pow_le_pow_left₀ (by positivity) hqL_N d) hL_le hL_pos.le (by positivity)
      have h2 : |δ_top| * (((q_top : ℝ) * (L : ℝ)) ^ d * (L : ℝ)) ≤
          (C_top * γ ^ (-B_top) / (N : ℝ) ^ (d + 1)) * ((N : ℝ) ^ d * ((N : ℝ) / (C_L * γ ^ (-B_L)))) :=
        mul_le_mul hδtop_abs h1 (by positivity) (by positivity)
      have h3 : (C_top * γ ^ (-B_top) / (N : ℝ) ^ (d + 1)) * ((N : ℝ) ^ d * ((N : ℝ) / (C_L * γ ^ (-B_L)))) =
          (C_top / C_L) * (γ ^ (-B_top) / γ ^ (-B_L)) := by
        have hNne : (N : ℝ) ≠ 0 := ne_of_gt hNpos
        have hCLne : C_L ≠ 0 := by linarith only [hCL_ge]
        have hGne : γ ^ (-B_L) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hγ _)
        rw [pow_succ (N : ℝ) d]
        field_simp [hNne, hCLne, hGne]
      have hpow : γ ^ (-B_top) / γ ^ (-B_L) = γ ^ (B_q + 1) := by
        rw [← Real.rpow_sub hγ]; congr 1; dsimp only [B_L]; ring
      have hγq : γ ^ (B_q + 1) ≤ γ := by
        have := Real.rpow_le_rpow_of_exponent_ge hγ hγ1 (by linarith only [hBq_nn] : (1 : ℝ) ≤ B_q + 1)
        simpa using this
      have hCtopCL : C_top / C_L ≤ 1 / 128 := by
        rw [div_le_div_iff₀ (by linarith only [hCL_ge]) (by norm_num)]
        dsimp only [C_L]
        have hd1 : (1 : ℝ) ≤ ((d + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ d + 1)
        have h2p : (1 : ℝ) ≤ (2 : ℝ) ^ (d + 1) := one_le_pow₀ (by norm_num)
        have h12 : (1 : ℝ) ≤ ((d + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (d + 1) := one_le_mul_of_one_le_of_one_le hd1 h2p
        have ha : (1 : ℝ) ≤ ((d + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (d + 1) * (C_q + 1) :=
          one_le_mul_of_one_le_of_one_le h12 (by linarith only [hCq_ge])
        nlinarith only [ha, hCtop_ge]
      calc |δ_top| * (((q_top : ℝ) * (L : ℝ)) ^ d * (L : ℝ))
          ≤ (C_top / C_L) * γ ^ (B_q + 1) := by rw [← hpow, ← h3]; exact h2
        _ ≤ (1 / 128) * γ := mul_le_mul hCtopCL hγq (Real.rpow_nonneg hγ.le _) (by norm_num)
        _ = γ / 128 := by ring
    have hpi : Real.pi < 4 := Real.pi_lt_four
    have hdn : 0 ≤ distInt (δ_top * (q_top : ℝ) ^ d * (z : ℝ) ^ (d + 1)) := distInt_nonneg _
    nlinarith only [hpi, hdist_le, herr, hdn]
  have hc_sum : γ / 4 * (L : ℝ) ≤
      ‖∑ z ∈ Finset.Icc (1 : ℤ) (L : ℤ), eC (∑ j ∈ Finset.range (d + 1), c j * (z : ℝ) ^ j)‖ := by
    have hdiff : ‖(∑ z ∈ Finset.Icc (1 : ℤ) (L : ℤ), eC (P (n₀ + (q_top : ℤ) * z))) -
        (∑ z ∈ Finset.Icc (1 : ℤ) (L : ℤ), eC (∑ j ∈ Finset.range (d + 1), c j * (z : ℝ) ^ j))‖ ≤ γ / 16 * (L : ℝ) := by
      rw [← Finset.sum_sub_distrib]
      calc ‖∑ z ∈ Finset.Icc (1 : ℤ) (L : ℤ), _‖
          ≤ ∑ z ∈ Finset.Icc (1 : ℤ) (L : ℤ), ‖eC (P (n₀ + (q_top : ℤ) * z)) - eC (∑ j ∈ Finset.range (d + 1), c j * (z : ℝ) ^ j)‖ :=
            norm_sum_le _ _
        _ ≤ ∑ _z ∈ Finset.Icc (1 : ℤ) (L : ℤ), (γ / 16) := Finset.sum_le_sum hpert
        _ = γ / 16 * (L : ℝ) := by
            have hLcard : (Finset.Icc (1 : ℤ) (L : ℤ)).card = L := by rw [Int.card_Icc]; omega
            simp [hLcard, mul_comm]
    have htri := norm_sub_norm_le
      (∑ z ∈ Finset.Icc (1 : ℤ) (L : ℤ), eC (P (n₀ + (q_top : ℤ) * z)))
      (∑ z ∈ Finset.Icc (1 : ℤ) (L : ℤ), eC (∑ j ∈ Finset.range (d + 1), c j * (z : ℝ) ^ j))
    have hγL : 0 ≤ γ * (L : ℝ) := by positivity
    linarith
  obtain ⟨q₂, hq2_1, hq2_le, hq2_dist⟩ :=
    hIH L hL1 (γ / 4) (by positivity) (by linarith) c hc_sum
  have hq2_simp : (q₂ : ℝ) ≤ Cd * (4 : ℝ) ^ Bd * γ ^ (-Bd) := by
    refine hq2_le.trans (le_of_eq ?_)
    rw [Real.div_rpow hγ.le (by norm_num : (0 : ℝ) ≤ 4),
      Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 4), div_inv_eq_mul]
    ring
  exact ⟨n₀, L, q₂, hn0_abs, hL1, hL_ge, hq2_1, hq2_simp, hq2_dist⟩

/-- Helper Part B of the Weyl degree-induction step: given `q_top` approximating `a (d + 1)`,
    freezes `a (d + 1)` on an AP of step `q_top` and length `L`, invokes `hIH`, and back-substitutes. -/
private lemma weyl_step_partB (d : ℕ) (hd : 1 ≤ d) {Cd Bd C_q B_q C_top B_top : ℝ}
    (hCd1 : 1 ≤ Cd) (_hBd1 : 1 ≤ Bd) (hCq_ge : 1 ≤ C_q) (hBq_nn : 0 ≤ B_q)
    (hCtop_ge : 1 ≤ C_top) (hBtop_nn : 0 ≤ B_top)
    (hIH : ∀ (N : ℕ), 1 ≤ N → ∀ (γ : ℝ), 0 < γ → γ ≤ 1 → ∀ (a : ℕ → ℝ),
      γ * (N : ℝ) ≤ ‖∑ n ∈ Finset.Icc (1 : ℤ) N, eC (∑ i ∈ Finset.range (d + 1), a i * (n : ℝ) ^ i)‖ →
      ∃ q : ℕ, 1 ≤ q ∧ (q : ℝ) ≤ Cd * γ ^ (-Bd) ∧
        ∀ i ∈ Finset.Icc 1 d, distInt ((q : ℝ) * a i) ≤ Cd * γ ^ (-Bd) / (N : ℝ) ^ i)
    {N : ℕ} (hN : 1 ≤ N) {γ : ℝ} (hγ : 0 < γ) (hγ1 : γ ≤ 1)
    (a : ℕ → ℝ)
    (hsum : γ * (N : ℝ) ≤ ‖∑ n ∈ Finset.Icc (1 : ℤ) N, eC (∑ i ∈ Finset.range (d + 2), a i * (n : ℝ) ^ i)‖)
    {q_top : ℕ} (hqtop_1 : 1 ≤ q_top) (hqtop_le : (q_top : ℝ) ≤ C_q * γ ^ (-B_q))
    (hqtop_dist : distInt ((q_top : ℝ) * a (d + 1)) ≤ C_top * γ ^ (-B_top) / (N : ℝ) ^ (d + 1))
    (hN_ap : 16 * (128 * ((d + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (d + 1) * (C_top + 1) * (C_q + 1)) * C_q *
      γ ^ (-((B_top + B_q + 1) + B_q + 2)) ≤ (N : ℝ)) :
    let C_L : ℝ := 128 * ((d + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (d + 1) * (C_top + 1) * (C_q + 1)
    let B_L : ℝ := B_top + B_q + 1
    let B_main : ℝ := ((d + 1 : ℕ) : ℝ) * B_q + Bd + (d : ℝ) * B_L + B_top + 4
    let C_main : ℝ := (((d + 2 : ℕ) : ℝ) * (2 : ℝ) ^ (d + 1)) ^ d * C_q ^ (d + 1) * Cd * (4 : ℝ) ^ Bd * (2 * C_L) ^ d * (C_top + 1)
    ∃ Q : ℕ, 1 ≤ Q ∧ (Q : ℝ) ≤ C_main * γ ^ (-B_main) ∧
      ∀ i ∈ Finset.Icc 1 (d + 1), distInt ((Q : ℝ) * a i) ≤ C_main * γ ^ (-B_main) / (N : ℝ) ^ i := by
  intro C_L B_L B_main C_main
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hγ_pow_mono : ∀ {E₁ E₂ : ℝ}, E₁ ≤ E₂ → γ ^ (-E₁) ≤ γ ^ (-E₂) := by
    intro E₁ E₂ hE
    rw [Real.rpow_neg hγ.le, Real.rpow_neg hγ.le]
    exact inv_anti₀ (Real.rpow_pos_of_pos hγ _) (Real.rpow_le_rpow_of_exponent_ge hγ hγ1 hE)
  have hCL_ge : 1 ≤ C_L := by
    dsimp only [C_L]
    have hd1 : (1 : ℝ) ≤ ((d + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ d + 1)
    have h2p : (1 : ℝ) ≤ (2 : ℝ) ^ (d + 1) := one_le_pow₀ (by norm_num)
    have ha1 : (1 : ℝ) ≤ 128 * ((d + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (d + 1) := by nlinarith
    have ha2 : (1 : ℝ) ≤ (C_top + 1) * (C_q + 1) := by nlinarith
    nlinarith
  have hBL_nn : 0 ≤ B_L := by dsimp only [B_L]; linarith
  obtain ⟨n₀, L, q₂, hn0_abs, hL1, hL_ge, hq2_1, hq2_simp, hq2_dist⟩ :=
    weyl_step_partB_drop d hCq_ge hBq_nn hCtop_ge hBtop_nn hIH hN hγ hγ1 a hsum
      hqtop_1 hqtop_le hqtop_dist hN_ap
  let c : ℕ → ℝ := weylShiftC d q_top n₀ a
  let Q : ℕ := q₂ * q_top ^ (d + 1)
  have hQ1 : 1 ≤ Q := Nat.mul_pos (by omega) (pow_pos (by omega) (d + 1))
  let M_base : ℝ := Cd * (4 : ℝ) ^ Bd * C_q ^ d * (C_top + 1) * (2 * C_L) ^ d *
    γ ^ (-(Bd + (d : ℝ) * B_q + B_top + (d : ℝ) * B_L))
  have hMbase_pos : 0 < M_base := by positivity
  have htop_Q : distInt ((Q : ℝ) * a (d + 1)) ≤ M_base / (N : ℝ) ^ (d + 1) := by
    have hrew : (Q : ℝ) * a (d + 1) = ((q₂ * q_top ^ d : ℕ) : ℝ) * ((q_top : ℝ) * a (d + 1)) := by
      dsimp only [Q]; push_cast; rw [pow_succ]; ring
    rw [hrew]
    refine (distInt_nat_mul_le (q₂ * q_top ^ d) _).trans ?_
    have hmul_le : ((q₂ * q_top ^ d : ℕ) : ℝ) ≤ Cd * (4 : ℝ) ^ Bd * C_q ^ d * γ ^ (-(Bd + (d : ℝ) * B_q)) := by
      push_cast
      have hqt_pow : (q_top : ℝ) ^ d ≤ C_q ^ d * γ ^ (-((d : ℝ) * B_q)) := by
        calc (q_top : ℝ) ^ d ≤ (C_q * γ ^ (-B_q)) ^ d := pow_le_pow_left₀ (Nat.cast_nonneg _) hqtop_le d
          _ = C_q ^ d * γ ^ (-((d : ℝ) * B_q)) := by
              rw [mul_pow, ← Real.rpow_natCast (γ ^ (-B_q)) d, ← Real.rpow_mul hγ.le]
              congr 2; ring
      have hcomb := mul_le_mul hq2_simp hqt_pow (by positivity) (by positivity)
      refine hcomb.trans (le_of_eq ?_)
      have hpow : γ ^ (-Bd) * γ ^ (-((d : ℝ) * B_q)) = γ ^ (-(Bd + (d : ℝ) * B_q)) := by
        rw [← Real.rpow_add hγ]; congr 1; ring
      calc Cd * (4 : ℝ) ^ Bd * γ ^ (-Bd) * (C_q ^ d * γ ^ (-((d : ℝ) * B_q)))
          = Cd * (4 : ℝ) ^ Bd * C_q ^ d * (γ ^ (-Bd) * γ ^ (-((d : ℝ) * B_q))) := by ring
        _ = _ := by rw [hpow]
    have hstep := mul_le_mul hmul_le hqtop_dist (distInt_nonneg _) (by positivity)
    refine hstep.trans ?_
    rw [mul_div_assoc']
    refine div_le_div_of_nonneg_right ?_ (pow_nonneg hNpos.le (d + 1))
    dsimp only [M_base]
    have hpow1 : γ ^ (-(Bd + (d : ℝ) * B_q)) * γ ^ (-B_top) = γ ^ (-(Bd + (d : ℝ) * B_q + B_top)) := by
      rw [← Real.rpow_add hγ]; congr 1; ring
    have hγmono : γ ^ (-(Bd + (d : ℝ) * B_q + B_top)) ≤ γ ^ (-(Bd + (d : ℝ) * B_q + B_top + (d : ℝ) * B_L)) :=
      hγ_pow_mono (by linarith [mul_nonneg (Nat.cast_nonneg d) hBL_nn])
    have h2CL : (1 : ℝ) ≤ (2 * C_L) ^ d := one_le_pow₀ (by linarith)
    calc Cd * (4 : ℝ) ^ Bd * C_q ^ d * γ ^ (-(Bd + (d : ℝ) * B_q)) * (C_top * γ ^ (-B_top))
        = Cd * (4 : ℝ) ^ Bd * C_q ^ d * C_top * 1 * γ ^ (-(Bd + (d : ℝ) * B_q + B_top)) := by
          rw [← hpow1]; ring
      _ ≤ Cd * (4 : ℝ) ^ Bd * C_q ^ d * (C_top + 1) * (2 * C_L) ^ d * γ ^ (-(Bd + (d : ℝ) * B_q + B_top + (d : ℝ) * B_L)) := by
          have hA : Cd * (4 : ℝ) ^ Bd * C_q ^ d * C_top * 1 ≤
              Cd * (4 : ℝ) ^ Bd * C_q ^ d * (C_top + 1) * (2 * C_L) ^ d := by
            have hP : 0 ≤ Cd * (4 : ℝ) ^ Bd * C_q ^ d := by positivity
            have hC1 : C_top * 1 ≤ (C_top + 1) * (2 * C_L) ^ d := by nlinarith
            calc Cd * (4 : ℝ) ^ Bd * C_q ^ d * C_top * 1
                = (Cd * (4 : ℝ) ^ Bd * C_q ^ d) * (C_top * 1) := by ring
              _ ≤ (Cd * (4 : ℝ) ^ Bd * C_q ^ d) * ((C_top + 1) * (2 * C_L) ^ d) :=
                  mul_le_mul_of_nonneg_left hC1 hP
              _ = _ := by ring
          exact mul_le_mul hA hγmono (Real.rpow_nonneg hγ.le _) (by positivity)
  have hc_Q : ∀ j ∈ Finset.Icc 1 d,
      distInt ((q_top : ℝ) ^ (d + 1 - j) * ((q₂ : ℝ) * c j)) ≤ M_base / (N : ℝ) ^ j := by
    intro j hj
    rw [Finset.mem_Icc] at hj
    have hrew : (q_top : ℝ) ^ (d + 1 - j) * ((q₂ : ℝ) * c j) =
        ((q_top ^ (d + 1 - j) : ℕ) : ℝ) * ((q₂ : ℝ) * c j) := by push_cast; rfl
    rw [hrew]
    refine (distInt_nat_mul_le (q_top ^ (d + 1 - j)) _).trans ?_
    have hqt_le : ((q_top ^ (d + 1 - j) : ℕ) : ℝ) ≤ C_q ^ d * γ ^ (-((d : ℝ) * B_q)) := by
      push_cast
      have h1 : (q_top : ℝ) ^ (d + 1 - j) ≤ (q_top : ℝ) ^ d :=
        pow_le_pow_right₀ (by exact_mod_cast hqtop_1 : (1 : ℝ) ≤ (q_top : ℝ)) (by omega)
      have h2 : (q_top : ℝ) ^ d ≤ (C_q * γ ^ (-B_q)) ^ d :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) hqtop_le d
      have h3 : (C_q * γ ^ (-B_q)) ^ d = C_q ^ d * γ ^ (-((d : ℝ) * B_q)) := by
        rw [mul_pow, ← Real.rpow_natCast (γ ^ (-B_q)) d, ← Real.rpow_mul hγ.le]; congr 2; ring
      exact h1.trans (h2.trans h3.le)
    have hcj_le : distInt ((q₂ : ℝ) * c j) ≤ Cd * (4 : ℝ) ^ Bd * γ ^ (-Bd) * (2 * C_L) ^ d * γ ^ (-((d : ℝ) * B_L)) / (N : ℝ) ^ j := by
      have hd0 := hq2_dist j (Finset.mem_Icc.mpr hj)
      have hnum : Cd * (γ / 4) ^ (-Bd) = Cd * (4 : ℝ) ^ Bd * γ ^ (-Bd) := by
        rw [Real.div_rpow hγ.le (by norm_num : (0 : ℝ) ≤ 4),
          Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 4), div_inv_eq_mul]; ring
      rw [hnum] at hd0
      have hLj : ((N : ℝ) / (2 * C_L * γ ^ (-B_L))) ^ j ≤ (L : ℝ) ^ j :=
        pow_le_pow_left₀ (by positivity) hL_ge j
      have h1 : Cd * (4 : ℝ) ^ Bd * γ ^ (-Bd) / (L : ℝ) ^ j ≤
          Cd * (4 : ℝ) ^ Bd * γ ^ (-Bd) / (((N : ℝ) / (2 * C_L * γ ^ (-B_L))) ^ j) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hLj
      have h2 : Cd * (4 : ℝ) ^ Bd * γ ^ (-Bd) / (((N : ℝ) / (2 * C_L * γ ^ (-B_L))) ^ j) =
          Cd * (4 : ℝ) ^ Bd * γ ^ (-Bd) * ((2 * C_L) ^ j * γ ^ (-((j : ℝ) * B_L))) / (N : ℝ) ^ j := by
        rw [div_pow, div_div_eq_mul_div, mul_pow, ← Real.rpow_natCast (γ ^ (-B_L)) j,
          ← Real.rpow_mul hγ.le]
        congr 3; congr 1; ring
      have h3 : (2 * C_L) ^ j * γ ^ (-((j : ℝ) * B_L)) ≤ (2 * C_L) ^ d * γ ^ (-((d : ℝ) * B_L)) :=
        mul_le_mul (pow_le_pow_right₀ (by linarith) hj.2)
          (hγ_pow_mono (mul_le_mul_of_nonneg_right (by exact_mod_cast hj.2) hBL_nn))
          (Real.rpow_nonneg hγ.le _) (by positivity)
      refine hd0.trans (h1.trans ?_)
      rw [h2]
      refine div_le_div_of_nonneg_right ?_ (pow_nonneg hNpos.le j)
      have hmul := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ Cd * (4 : ℝ) ^ Bd * γ ^ (-Bd))
      linarith
    have hstep := mul_le_mul hqt_le hcj_le (distInt_nonneg _) (by positivity)
    refine hstep.trans ?_
    rw [mul_div_assoc']
    refine div_le_div_of_nonneg_right ?_ (pow_nonneg hNpos.le j)
    dsimp only [M_base]
    have hpow : γ ^ (-((d : ℝ) * B_q)) * γ ^ (-Bd) * γ ^ (-((d : ℝ) * B_L)) =
        γ ^ (-(Bd + (d : ℝ) * B_q + (d : ℝ) * B_L)) := by
      rw [← Real.rpow_add hγ, ← Real.rpow_add hγ]; congr 1; ring
    have hγmono : γ ^ (-(Bd + (d : ℝ) * B_q + (d : ℝ) * B_L)) ≤
        γ ^ (-(Bd + (d : ℝ) * B_q + B_top + (d : ℝ) * B_L)) :=
      hγ_pow_mono (by linarith)
    calc C_q ^ d * γ ^ (-((d : ℝ) * B_q)) *
          (Cd * (4 : ℝ) ^ Bd * γ ^ (-Bd) * (2 * C_L) ^ d * γ ^ (-((d : ℝ) * B_L)))
        = Cd * (4 : ℝ) ^ Bd * C_q ^ d * 1 * (2 * C_L) ^ d *
          (γ ^ (-((d : ℝ) * B_q)) * γ ^ (-Bd) * γ ^ (-((d : ℝ) * B_L))) := by ring
      _ = Cd * (4 : ℝ) ^ Bd * C_q ^ d * 1 * (2 * C_L) ^ d *
          γ ^ (-(Bd + (d : ℝ) * B_q + (d : ℝ) * B_L)) := by rw [hpow]
      _ ≤ Cd * (4 : ℝ) ^ Bd * C_q ^ d * (C_top + 1) * (2 * C_L) ^ d *
          γ ^ (-(Bd + (d : ℝ) * B_q + B_top + (d : ℝ) * B_L)) := by
          have hA : Cd * (4 : ℝ) ^ Bd * C_q ^ d * 1 * (2 * C_L) ^ d ≤
              Cd * (4 : ℝ) ^ Bd * C_q ^ d * (C_top + 1) * (2 * C_L) ^ d := by
            have hP : 0 ≤ Cd * (4 : ℝ) ^ Bd * C_q ^ d * (2 * C_L) ^ d := by positivity
            nlinarith only [hP, hCtop_ge]
          exact mul_le_mul hA hγmono (Real.rpow_nonneg hγ.le _) (by positivity)
  let F_tri : ℝ := ((d + 2 : ℕ) : ℝ) * (2 : ℝ) ^ (d + 1)
  have hFtri_ge : 1 ≤ F_tri := by
    dsimp only [F_tri]
    have h1 : (1 : ℝ) ≤ ((d + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ d + 2)
    have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ (d + 1) := one_le_pow₀ (by norm_num)
    exact one_le_mul_of_one_le_of_one_le h1 h2
  have hback : ∀ t : ℕ, t ≤ d →
      distInt ((Q : ℝ) * a (d + 1 - t)) ≤ F_tri ^ t * M_base / (N : ℝ) ^ (d + 1 - t) := by
    intro t
    induction t using Nat.strong_induction_on with
    | ind t ih =>
      intro ht
      cases t with
      | zero =>
        simp only [Nat.sub_zero, pow_zero, one_mul]
        exact htop_Q
      | succ t' =>
        let j : ℕ := d + 1 - (t' + 1)
        have hj1 : 1 ≤ j := by dsimp only [j]; omega
        have hjd : j ≤ d := by dsimp only [j]; omega
        have hlin : (Q : ℝ) * a j =
            (q_top : ℝ) ^ (d + 1 - j) * ((q₂ : ℝ) * c j) -
            ∑ i ∈ Finset.Icc (j + 1) (d + 1),
              (((Nat.choose i j : ℤ) * n₀ ^ (i - j) : ℤ) : ℝ) * ((Q : ℝ) * a i) := by
          have hI_split : Finset.Icc j (d + 1) = insert j (Finset.Icc (j + 1) (d + 1)) := by
            ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          have hj_not : j ∉ Finset.Icc (j + 1) (d + 1) := by simp
          have hqpow : (q_top : ℝ) ^ (d + 1 - j) * (q₂ : ℝ) * (q_top : ℝ) ^ j = (Q : ℝ) := by
            dsimp only [Q]; push_cast
            rw [mul_assoc, mul_left_comm, ← pow_add, Nat.sub_add_cancel (by omega : j ≤ d + 1)]
          dsimp only [c, weylShiftC]
          rw [hI_split, Finset.sum_insert hj_not, Nat.choose_self, Nat.cast_one, Nat.sub_self,
            pow_zero, mul_one, mul_one]
          rw [← mul_assoc, ← mul_assoc, hqpow, mul_add, Finset.mul_sum]
          have hsum_eq : ∑ i ∈ Finset.Icc (j + 1) (d + 1),
              (Q : ℝ) * (a i * (Nat.choose i j : ℝ) * (n₀ : ℝ) ^ (i - j)) =
              ∑ i ∈ Finset.Icc (j + 1) (d + 1),
                (((Nat.choose i j : ℤ) * n₀ ^ (i - j) : ℤ) : ℝ) * ((Q : ℝ) * a i) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            push_cast; ring
          rw [hsum_eq]; ring
        have hdist_sub : distInt ((Q : ℝ) * a j) ≤
            distInt ((q_top : ℝ) ^ (d + 1 - j) * ((q₂ : ℝ) * c j)) +
            distInt (∑ i ∈ Finset.Icc (j + 1) (d + 1),
              (((Nat.choose i j : ℤ) * n₀ ^ (i - j) : ℤ) : ℝ) * ((Q : ℝ) * a i)) := by
          rw [hlin]; exact distInt_sub_le _ _
        have hsum_dist : distInt (∑ i ∈ Finset.Icc (j + 1) (d + 1),
              (((Nat.choose i j : ℤ) * n₀ ^ (i - j) : ℤ) : ℝ) * ((Q : ℝ) * a i)) ≤
            ∑ i ∈ Finset.Icc (j + 1) (d + 1),
              (2 : ℝ) ^ (d + 1) * F_tri ^ t' * M_base / (N : ℝ) ^ j := by
          refine (distInt_sum_le _ _).trans (Finset.sum_le_sum fun i hi => ?_)
          rw [Finset.mem_Icc] at hi
          let coeff_z : ℤ := (Nat.choose i j : ℤ) * n₀ ^ (i - j)
          have h1 := distInt_int_mul_le coeff_z ((Q : ℝ) * a i)
          have hcoeff_abs : |(coeff_z : ℝ)| ≤ (2 : ℝ) ^ (d + 1) * (N : ℝ) ^ (i - j) := by
            dsimp only [coeff_z]; push_cast
            rw [abs_mul, abs_pow, abs_of_nonneg (Nat.cast_nonneg _)]
            have hch : (Nat.choose i j : ℝ) ≤ (2 : ℝ) ^ (d + 1) := by
              have hle1 : Nat.choose i j ≤ 2 ^ i := by
                rw [← Nat.sum_range_choose]
                by_cases hji : j ≤ i
                · exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega))
                · rw [Nat.choose_eq_zero_of_lt (by omega)]; exact Nat.zero_le _
              have hle2 : 2 ^ i ≤ 2 ^ (d + 1) := Nat.pow_le_pow_right (by norm_num) hi.2
              exact_mod_cast hle1.trans hle2
            have hnpow : |(n₀ : ℝ)| ^ (i - j) ≤ (N : ℝ) ^ (i - j) :=
              pow_le_pow_left₀ (abs_nonneg _) hn0_abs (i - j)
            exact mul_le_mul hch hnpow (by positivity) (by positivity)
          have hti : d + 1 - i < t' + 1 := by omega
          have hti_le : d + 1 - i ≤ t' := by omega
          have hi_eq : d + 1 - (d + 1 - i) = i := by omega
          have hih_i := ih (d + 1 - i) hti (by omega)
          rw [hi_eq] at hih_i
          have hFpow : F_tri ^ (d + 1 - i) ≤ F_tri ^ t' := pow_le_pow_right₀ hFtri_ge hti_le
          have h2 : distInt ((Q : ℝ) * a i) ≤ F_tri ^ t' * M_base / (N : ℝ) ^ i :=
            hih_i.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hFpow hMbase_pos.le) (by positivity))
          have h3 := mul_le_mul hcoeff_abs h2 (distInt_nonneg _) (by positivity)
          refine h1.trans (h3.trans (le_of_eq ?_))
          have hpowN : (N : ℝ) ^ i = (N : ℝ) ^ (i - j) * (N : ℝ) ^ j := by
            rw [← pow_add, Nat.sub_add_cancel (by omega : j ≤ i)]
          rw [hpowN]
          have hne1 : (N : ℝ) ^ (i - j) ≠ 0 := pow_ne_zero _ (ne_of_gt hNpos)
          have hne2 : (N : ℝ) ^ j ≠ 0 := pow_ne_zero _ (ne_of_gt hNpos)
          field_simp [hne1, hne2]
        have hcard_I : ((Finset.Icc (j + 1) (d + 1)).card : ℝ) ≤ ((d + 1 : ℕ) : ℝ) := by
          have : (Finset.Icc (j + 1) (d + 1)).card ≤ d + 1 := by rw [Nat.card_Icc]; omega
          exact_mod_cast this
        have hterm1 := hc_Q j (Finset.mem_Icc.mpr ⟨hj1, hjd⟩)
        have hcomb : distInt ((Q : ℝ) * a j) ≤
            (1 + ((d + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (d + 1) * F_tri ^ t') * M_base / (N : ℝ) ^ j := by
          have hsum_const : ∑ _i ∈ Finset.Icc (j + 1) (d + 1), (2 : ℝ) ^ (d + 1) * F_tri ^ t' * M_base / (N : ℝ) ^ j =
              ((Finset.Icc (j + 1) (d + 1)).card : ℝ) * ((2 : ℝ) ^ (d + 1) * F_tri ^ t' * M_base / (N : ℝ) ^ j) := by
            simp [nsmul_eq_mul]
          rw [hsum_const] at hsum_dist
          have hsum_le : ((Finset.Icc (j + 1) (d + 1)).card : ℝ) * ((2 : ℝ) ^ (d + 1) * F_tri ^ t' * M_base / (N : ℝ) ^ j) ≤
              ((d + 1 : ℕ) : ℝ) * ((2 : ℝ) ^ (d + 1) * F_tri ^ t' * M_base / (N : ℝ) ^ j) :=
            mul_le_mul_of_nonneg_right hcard_I (by positivity)
          have hr : M_base / (N : ℝ) ^ j + ((d + 1 : ℕ) : ℝ) * ((2 : ℝ) ^ (d + 1) * F_tri ^ t' * M_base / (N : ℝ) ^ j) =
              (1 + ((d + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (d + 1) * F_tri ^ t') * M_base / (N : ℝ) ^ j := by ring
          linarith
        refine hcomb.trans ?_
        refine div_le_div_of_nonneg_right ?_ (pow_nonneg hNpos.le j)
        refine mul_le_mul_of_nonneg_right ?_ hMbase_pos.le
        have hFt1 : 1 ≤ (2 : ℝ) ^ (d + 1) * F_tri ^ t' :=
          one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (one_le_pow₀ hFtri_ge)
        have heqF : F_tri ^ (t' + 1) = (((d + 1 : ℕ) : ℝ) + 1) * (2 : ℝ) ^ (d + 1) * F_tri ^ t' := by
          rw [pow_succ]; dsimp only [F_tri]; push_cast; ring
        rw [heqF]
        linarith
  refine ⟨Q, hQ1, ?_, fun i hi => ?_⟩
  · dsimp only [Q]
    push_cast
    have hqt_pow : (q_top : ℝ) ^ (d + 1) ≤ C_q ^ (d + 1) * γ ^ (-(((d + 1 : ℕ) : ℝ) * B_q)) := by
      calc (q_top : ℝ) ^ (d + 1) ≤ (C_q * γ ^ (-B_q)) ^ (d + 1) :=
            pow_le_pow_left₀ (Nat.cast_nonneg _) hqtop_le (d + 1)
        _ = C_q ^ (d + 1) * γ ^ (-(((d + 1 : ℕ) : ℝ) * B_q)) := by
            rw [mul_pow, ← Real.rpow_natCast (γ ^ (-B_q)) (d + 1), ← Real.rpow_mul hγ.le]
            congr 2; ring
    have h1 := mul_le_mul hq2_simp hqt_pow (by positivity) (by positivity)
    have hpow : γ ^ (-Bd) * γ ^ (-(((d + 1 : ℕ) : ℝ) * B_q)) = γ ^ (-(((d + 1 : ℕ) : ℝ) * B_q + Bd)) := by
      rw [← Real.rpow_add hγ]; congr 1; ring
    have hγm : γ ^ (-(((d + 1 : ℕ) : ℝ) * B_q + Bd)) ≤ γ ^ (-B_main) :=
      hγ_pow_mono (by
        dsimp only [B_main]
        have hdBL : 0 ≤ (d : ℝ) * B_L := mul_nonneg (Nat.cast_nonneg d) hBL_nn
        linarith only [hdBL, hBtop_nn])
    have hC1 : Cd * (4 : ℝ) ^ Bd * C_q ^ (d + 1) ≤ C_main := by
      dsimp only [C_main]
      have hA : (1 : ℝ) ≤ (((d + 2 : ℕ) : ℝ) * (2 : ℝ) ^ (d + 1)) ^ d := one_le_pow₀ hFtri_ge
      have hB : (1 : ℝ) ≤ (2 * C_L) ^ d * (C_top + 1) :=
        one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith only [hCL_ge])) (by linarith only [hCtop_ge])
      have hP : 0 ≤ C_q ^ (d + 1) * Cd * (4 : ℝ) ^ Bd := by positivity
      have hAB : (1 : ℝ) ≤ (((d + 2 : ℕ) : ℝ) * (2 : ℝ) ^ (d + 1)) ^ d * ((2 * C_L) ^ d * (C_top + 1)) :=
        one_le_mul_of_one_le_of_one_le hA hB
      calc Cd * (4 : ℝ) ^ Bd * C_q ^ (d + 1)
          = (C_q ^ (d + 1) * Cd * (4 : ℝ) ^ Bd) * 1 := by ring
        _ ≤ (C_q ^ (d + 1) * Cd * (4 : ℝ) ^ Bd) *
            ((((d + 2 : ℕ) : ℝ) * (2 : ℝ) ^ (d + 1)) ^ d * ((2 * C_L) ^ d * (C_top + 1))) :=
            mul_le_mul_of_nonneg_left hAB hP
        _ = _ := by ring
    calc (q₂ : ℝ) * (q_top : ℝ) ^ (d + 1)
        ≤ (Cd * (4 : ℝ) ^ Bd * C_q ^ (d + 1)) * γ ^ (-(((d + 1 : ℕ) : ℝ) * B_q + Bd)) := by
          rw [← hpow]; linarith
      _ ≤ C_main * γ ^ (-B_main) :=
          mul_le_mul hC1 hγm (Real.rpow_nonneg hγ.le _) (by positivity)
  · rw [Finset.mem_Icc] at hi
    have hbi := hback (d + 1 - i) (by omega)
    have hieq : d + 1 - (d + 1 - i) = i := by omega
    rw [hieq] at hbi
    refine hbi.trans (div_le_div_of_nonneg_right ?_ (pow_nonneg hNpos.le i))
    have hFp : F_tri ^ (d + 1 - i) ≤ F_tri ^ d := pow_le_pow_right₀ hFtri_ge (by omega)
    dsimp only [M_base, C_main]
    have hCq_p : C_q ^ d ≤ C_q ^ (d + 1) := pow_le_pow_right₀ hCq_ge (by omega)
    have hγm : γ ^ (-(Bd + (d : ℝ) * B_q + B_top + (d : ℝ) * B_L)) ≤ γ ^ (-B_main) := by
      refine hγ_pow_mono ?_
      dsimp only [B_main]
      have hcast : ((d + 1 : ℕ) : ℝ) = (d : ℝ) + 1 := by push_cast; ring
      rw [hcast]; linarith
    have hC_le : F_tri ^ (d + 1 - i) * (Cd * (4 : ℝ) ^ Bd * C_q ^ d * (C_top + 1) * (2 * C_L) ^ d) ≤
        (((d + 2 : ℕ) : ℝ) * (2 : ℝ) ^ (d + 1)) ^ d * C_q ^ (d + 1) * Cd * (4 : ℝ) ^ Bd * (2 * C_L) ^ d * (C_top + 1) := by
      have hP1 : 0 ≤ Cd * (4 : ℝ) ^ Bd * (C_top + 1) * (2 * C_L) ^ d := by positivity
      have hA : F_tri ^ (d + 1 - i) * C_q ^ d ≤ F_tri ^ d * C_q ^ (d + 1) :=
        mul_le_mul hFp hCq_p (by positivity) (by positivity)
      calc F_tri ^ (d + 1 - i) * (Cd * (4 : ℝ) ^ Bd * C_q ^ d * (C_top + 1) * (2 * C_L) ^ d)
          = (F_tri ^ (d + 1 - i) * C_q ^ d) * (Cd * (4 : ℝ) ^ Bd * (C_top + 1) * (2 * C_L) ^ d) := by ring
        _ ≤ (F_tri ^ d * C_q ^ (d + 1)) * (Cd * (4 : ℝ) ^ Bd * (C_top + 1) * (2 * C_L) ^ d) :=
            mul_le_mul_of_nonneg_right hA hP1
        _ = (((d + 2 : ℕ) : ℝ) * (2 : ℝ) ^ (d + 1)) ^ d * C_q ^ (d + 1) * Cd * (4 : ℝ) ^ Bd * (2 * C_L) ^ d * (C_top + 1) := by
            dsimp only [F_tri]; ring
    calc F_tri ^ (d + 1 - i) * (Cd * (4 : ℝ) ^ Bd * C_q ^ d * (C_top + 1) * (2 * C_L) ^ d *
            γ ^ (-(Bd + (d : ℝ) * B_q + B_top + (d : ℝ) * B_L)))
        = (F_tri ^ (d + 1 - i) * (Cd * (4 : ℝ) ^ Bd * C_q ^ d * (C_top + 1) * (2 * C_L) ^ d)) *
            γ ^ (-(Bd + (d : ℝ) * B_q + B_top + (d : ℝ) * B_L)) := by ring
      _ ≤ ((((d + 2 : ℕ) : ℝ) * (2 : ℝ) ^ (d + 1)) ^ d * C_q ^ (d + 1) * Cd * (4 : ℝ) ^ Bd * (2 * C_L) ^ d * (C_top + 1)) *
            γ ^ (-B_main) :=
          mul_le_mul hC_le hγm (Real.rpow_nonneg hγ.le _) (by positivity)

/-- **Peluse Lemma 7.1** (`Tao Lemma 1.1.16`, Quantitative Weyl's Inequality):
    For every degree `m ≥ 1`, there exist explicit constants `C ≥ 1` and `B ≥ 1` such that
    for all `N ≥ 1`, `0 < γ ≤ 1`, and real coefficients `a : ℕ → ℝ`:
    if `γ * N ≤ ‖∑ n ∈ Icc 1 N, eC (∑ i ∈ range (m + 1), a i * n^i)‖`,
    then there exists `q : ℕ` with `1 ≤ q ≤ C * γ ^ (-B)` such that
    for every `i ∈ Icc 1 m`, `distInt (q * a i) ≤ C * γ ^ (-B) / N ^ i`. -/
theorem weyl_poly_inverse (m : ℕ) (hm : 1 ≤ m) :
    ∃ (C B : ℝ), 1 ≤ C ∧ 1 ≤ B ∧
      ∀ (N : ℕ), 1 ≤ N → ∀ (γ : ℝ), 0 < γ → γ ≤ 1 →
      ∀ (a : ℕ → ℝ),
        γ * (N : ℝ) ≤ ‖∑ n ∈ Finset.Icc (1 : ℤ) N, eC (∑ i ∈ Finset.range (m + 1), a i * (n : ℝ) ^ i)‖ →
        ∃ q : ℕ, 1 ≤ q ∧ (q : ℝ) ≤ C * γ ^ (-B) ∧
          ∀ i ∈ Finset.Icc 1 m, distInt ((q : ℝ) * a i) ≤ C * γ ^ (-B) / (N : ℝ) ^ i := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, (Nat.sub_add_cancel hm).symm⟩
  induction k with
  | zero =>
    refine ⟨1, 1, le_rfl, le_rfl, fun N hN γ hγ hγ1 a hsum => ?_⟩
    have hpull : ‖∑ n ∈ Finset.Icc (1 : ℤ) N, eC (∑ i ∈ Finset.range 2, a i * (n : ℝ) ^ i)‖ =
        ‖∑ n ∈ Finset.Icc (1 : ℤ) N, eC (a 1 * (n : ℝ))‖ := by
      have hrew : ∑ n ∈ Finset.Icc (1 : ℤ) N, eC (∑ i ∈ Finset.range 2, a i * (n : ℝ) ^ i) =
          eC (a 0) * ∑ n ∈ Finset.Icc (1 : ℤ) N, eC (a 1 * (n : ℝ)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun n _ => ?_
        rw [Finset.sum_range_succ, Finset.sum_range_one]
        simp only [pow_zero, mul_one, pow_one, eC_add]
      rw [hrew, norm_mul, norm_eC, one_mul]
    rw [hpull] at hsum
    have hγinv : 1 ≤ 1 * γ ^ (-(1 : ℝ)) := by
      rw [one_mul, Real.rpow_neg hγ.le, Real.rpow_one]
      exact (one_le_inv₀ hγ).mpr hγ1
    refine ⟨1, le_rfl, by simpa using hγinv, fun i hi => ?_⟩
    have hi1 : i = 1 := by rw [Finset.mem_Icc] at hi; omega
    subst hi1
    simp only [Nat.cast_one, one_mul, pow_one, Real.rpow_neg hγ.le, Real.rpow_one]
    by_cases hd0 : distInt (a 1) = 0
    · rw [hd0]; positivity
    · have hdpos : 0 < distInt (a 1) := lt_of_le_of_ne (distInt_nonneg _) (Ne.symm hd0)
      have hub := norm_sum_eC_Icc_le_inv_distInt 1 N (by omega) (a 1) hdpos
      have hcomb := hsum.trans hub
      rw [le_div_iff₀ (by positivity)] at hcomb
      have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
      rw [le_div_iff₀ hNpos]
      have hinv_eq : γ⁻¹ = 1 / γ := inv_eq_one_div γ
      rw [hinv_eq, le_div_iff₀ hγ]
      linarith
  | succ k ih =>
    let d : ℕ := k + 1
    obtain ⟨Cd, Bd, hCd1, hBd1, hIH⟩ := ih (Nat.succ_pos k)
    let B₁ : ℝ := 2 * Bd + 2 * (d : ℝ)
    let C₁ : ℝ := Cd * (8 : ℝ) ^ (Bd + (d : ℝ))
    let B_b : ℝ := 2 * Bd + 2
    let C_b : ℝ := 16 * Cd * (8 : ℝ) ^ Bd
    let B_q : ℝ := B_b + 2 * Bd
    let C_q : ℝ := 9 * C_b * Cd * (8 : ℝ) ^ Bd * ((d + 1 : ℕ) : ℝ)
    let B_top : ℝ := B₁ + 2 * B_b
    let C_top : ℝ := 512 * C₁ * C_b ^ 2
    let C_L : ℝ := 128 * ((d + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (d + 1) * (C_top + 1) * (C_q + 1)
    let B_L : ℝ := B_top + B_q + 1
    let C_thr : ℝ := max (256 * C_b ^ 2) (max (128 * C₁ * C_b) (max (16 * C_L * C_q) 16))
    let B_thr : ℝ := max (2 * B_b) (max (B₁ + B_b) (B_L + B_q + 2))
    let B_main : ℝ := ((d + 1 : ℕ) : ℝ) * B_q + Bd + (d : ℝ) * B_L + B_top + 4
    let C_main : ℝ := (((d + 2 : ℕ) : ℝ) * (2 : ℝ) ^ (d + 1)) ^ d * C_q ^ (d + 1) * Cd * (4 : ℝ) ^ Bd * (2 * C_L) ^ d * (C_top + 1)
    let C_fin : ℝ := max (C_thr ^ (d + 1)) C_main
    let B_fin : ℝ := max (((d + 1 : ℕ) : ℝ) * B_thr) B_main
    have hC1_ge : 1 ≤ C₁ := by
      dsimp only [C₁]
      have h8 : (1 : ℝ) ≤ (8 : ℝ) ^ (Bd + (d : ℝ)) := Real.one_le_rpow (by norm_num) (by positivity)
      nlinarith
    have hCb_ge : 1 ≤ C_b := by
      dsimp only [C_b]
      have h8 : (1 : ℝ) ≤ (8 : ℝ) ^ Bd := Real.one_le_rpow (by norm_num) (by linarith)
      nlinarith
    have hCq_ge : 1 ≤ C_q := by
      dsimp only [C_q]
      have h8 : (1 : ℝ) ≤ (8 : ℝ) ^ Bd := Real.one_le_rpow (by norm_num) (by linarith)
      have hd1 : (1 : ℝ) ≤ ((d + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ d + 1)
      have h1 : (1 : ℝ) ≤ 9 * C_b * Cd := by nlinarith
      have h2 : (1 : ℝ) ≤ (8 : ℝ) ^ Bd * ((d + 1 : ℕ) : ℝ) := by nlinarith
      nlinarith
    have hCtop_ge : 1 ≤ C_top := by dsimp only [C_top]; nlinarith [sq_nonneg C_b]
    have hCthr_ge : 16 ≤ C_thr := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
    have hBthr_ge : 1 ≤ B_thr := (show 1 ≤ 2 * B_b by dsimp only [B_b]; linarith).trans (le_max_left _ _)
    have hCfin_ge : 1 ≤ C_fin := le_trans (one_le_pow₀ (by linarith : (1 : ℝ) ≤ C_thr)) (le_max_left _ _)
    have hBfin_ge : 1 ≤ B_fin := by
      have : 1 ≤ ((d + 1 : ℕ) : ℝ) * B_thr := by
        have hd1 : (1 : ℝ) ≤ ((d + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ d + 1)
        nlinarith
      exact this.trans (le_max_left _ _)
    refine ⟨C_fin, B_fin, hCfin_ge, hBfin_ge, fun N hN γ hγ hγ1 a hsum => ?_⟩
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    have hγ_pow_mono : ∀ {E₁ E₂ : ℝ}, E₁ ≤ E₂ → γ ^ (-E₁) ≤ γ ^ (-E₂) := by
      intro E₁ E₂ hE
      rw [Real.rpow_neg hγ.le, Real.rpow_neg hγ.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos hγ _) (Real.rpow_le_rpow_of_exponent_ge hγ hγ1 hE)
    have hγ_ge1 : ∀ {E : ℝ}, 0 ≤ E → 1 ≤ γ ^ (-E) := by
      intro E hE
      rw [Real.rpow_neg hγ.le]
      exact (one_le_inv₀ (Real.rpow_pos_of_pos hγ _)).mpr (Real.rpow_le_one hγ.le hγ1 hE)
    by_cases hNsmall : (N : ℝ) ≤ C_thr * γ ^ (-B_thr)
    · refine ⟨1, le_rfl, ?_, fun i hi => ?_⟩
      · simp only [Nat.cast_one]
        have : (1 : ℝ) ≤ 1 * γ ^ (-B_fin) := by rw [one_mul]; exact hγ_ge1 (by linarith)
        nlinarith [hγ_ge1 (by linarith : (0 : ℝ) ≤ B_fin)]
      · simp only [Nat.cast_one, one_mul]
        rw [Finset.mem_Icc] at hi
        have hNi_le : (N : ℝ) ^ i ≤ C_fin * γ ^ (-B_fin) := by
          have h1 : (N : ℝ) ^ i ≤ (N : ℝ) ^ (d + 1) :=
            pow_le_pow_right₀ (by exact_mod_cast hN : (1 : ℝ) ≤ (N : ℝ)) hi.2
          have h2 : (N : ℝ) ^ (d + 1) ≤ (C_thr * γ ^ (-B_thr)) ^ (d + 1) :=
            pow_le_pow_left₀ hNpos.le hNsmall (d + 1)
          have h3 : (C_thr * γ ^ (-B_thr)) ^ (d + 1) = C_thr ^ (d + 1) * γ ^ (-(((d + 1 : ℕ) : ℝ) * B_thr)) := by
            rw [mul_pow, ← Real.rpow_natCast (γ ^ (-B_thr)) (d + 1), ← Real.rpow_mul hγ.le]
            congr 2; ring
          have h4 : C_thr ^ (d + 1) * γ ^ (-(((d + 1 : ℕ) : ℝ) * B_thr)) ≤ C_fin * γ ^ (-B_fin) :=
            mul_le_mul (le_max_left _ _) (hγ_pow_mono (le_max_left _ _))
              (Real.rpow_nonneg hγ.le _) (by linarith)
          exact h1.trans (h2.trans (h3.le.trans h4))
        refine (distInt_le_half _).trans ?_
        rw [le_div_iff₀ (pow_pos hNpos i)]
        have hNi_pos : (0 : ℝ) < (N : ℝ) ^ i := pow_pos hNpos i
        linarith
    · push Not at hNsmall
      have hN_ge16 : (16 : ℝ) ≤ (N : ℝ) := by
        have : 16 * 1 ≤ C_thr * γ ^ (-B_thr) :=
          mul_le_mul hCthr_ge (hγ_ge1 (by linarith)) zero_le_one (by linarith)
        linarith
      have hN_bohr1 : 128 * C₁ * C_b * γ ^ (-(B₁ + B_b)) ≤ (N : ℝ) := by
        have hC : 128 * C₁ * C_b ≤ C_thr := le_trans (le_max_left _ _) (le_max_right _ _)
        have hB : B₁ + B_b ≤ B_thr := le_trans (le_max_left _ _) (le_max_right _ _)
        have h1 : 128 * C₁ * C_b * γ ^ (-(B₁ + B_b)) ≤ C_thr * γ ^ (-B_thr) :=
          mul_le_mul hC (hγ_pow_mono hB) (Real.rpow_nonneg hγ.le _) (by linarith)
        linarith
      have hN_bohr2 : 256 * C_b ^ 2 * γ ^ (-(2 * B_b)) ≤ (N : ℝ) := by
        have h1 : 256 * C_b ^ 2 * γ ^ (-(2 * B_b)) ≤ C_thr * γ ^ (-B_thr) :=
          mul_le_mul (le_max_left _ _) (hγ_pow_mono (le_max_left _ _)) (Real.rpow_nonneg hγ.le _) (by linarith)
        linarith
      have hN_ap : 16 * C_L * C_q * γ ^ (-(B_L + B_q + 2)) ≤ (N : ℝ) := by
        have hC : 16 * C_L * C_q ≤ C_thr :=
          le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
        have hB : B_L + B_q + 2 ≤ B_thr := le_trans (le_max_right _ _) (le_max_right _ _)
        have h1 : 16 * C_L * C_q * γ ^ (-(B_L + B_q + 2)) ≤ C_thr * γ ^ (-B_thr) :=
          mul_le_mul hC (hγ_pow_mono hB) (Real.rpow_nonneg hγ.le _) (by linarith)
        linarith
      obtain ⟨q_top, hqtop_1, hqtop_le, hqtop_dist⟩ :=
        weyl_step_partA d (Nat.succ_pos k) hCd1 hBd1 hIH hN hγ hγ1 a hsum hN_ge16 hN_bohr1 hN_bohr2
      have hBq_nn : 0 ≤ B_q := by dsimp only [B_q, B_b]; linarith
      have hBtop_nn : 0 ≤ B_top := by dsimp only [B_top, B₁, B_b]; positivity
      obtain ⟨Q, hQ1, hQ_le, hQ_dist⟩ :=
        weyl_step_partB d (Nat.succ_pos k) hCd1 hBd1 hCq_ge hBq_nn hCtop_ge hBtop_nn hIH hN hγ hγ1 a hsum
          hqtop_1 hqtop_le hqtop_dist hN_ap
      have hCB_mono : C_main * γ ^ (-B_main) ≤ C_fin * γ ^ (-B_fin) :=
        mul_le_mul (le_max_right _ _) (hγ_pow_mono (le_max_right _ _)) (Real.rpow_nonneg hγ.le _) (by linarith)
      refine ⟨Q, hQ1, hQ_le.trans hCB_mono, fun i hi => (hQ_dist i hi).trans ?_⟩
      exact div_le_div_of_nonneg_right hCB_mono (pow_nonneg hNpos.le i)

end Conjectures.Goldbach.Ogp07.Peluse
