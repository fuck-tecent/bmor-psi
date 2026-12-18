import Mathlib
import Conjectures.Cuts.Refutea4e3b8f343263e40317313c5.Setup
import Conjectures.Cuts.Refutea4e3b8f343263e40317313c5.Fresnel
import Conjectures.Cuts.Refutea4e3b8f343263e40317313c5.Counterexample
import Conjectures.Cuts.Refutea4e3b8f343263e40317313c5.StationaryPhase
import Conjectures.Cuts.Refutea4e3b8f343263e40317313c5.Estimates
import Conjectures.Cuts.Refutea4e3b8f343263e40317313c5.Refutation
import Conjectures.Cuts.Refutea4e3b8f343263e40317313c5.MainHelpers

namespace Conjectures.Cuts.RefuteSI13V2

lemma sum_inv_sqrt_le (K : ℕ) :
    ∑ k ∈ Finset.Icc 1 K, (1 / Real.sqrt (k : ℝ)) ≤ 2 * Real.sqrt (K : ℝ) := by
  induction K with
  | zero => simp
  | succ n ih =>
    have hsplit : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : n + 1 ∉ Finset.Icc 1 n := by simp
    rw [hsplit, Finset.sum_insert hnot]
    have hstep : 1 / Real.sqrt ((n + 1 : ℕ) : ℝ) ≤
        2 * Real.sqrt ((n + 1 : ℕ) : ℝ) - 2 * Real.sqrt (n : ℝ) := by
      have hs1 : 0 < Real.sqrt ((n + 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr (by positivity)
      have hs0 : 0 ≤ Real.sqrt (n : ℝ) := Real.sqrt_nonneg _
      have hdiff : (Real.sqrt ((n + 1 : ℕ) : ℝ) - Real.sqrt (n : ℝ)) *
          (Real.sqrt ((n + 1 : ℕ) : ℝ) + Real.sqrt (n : ℝ)) = 1 := by
        have hsq1 : Real.sqrt ((n + 1 : ℕ) : ℝ) ^ 2 = ((n + 1 : ℕ) : ℝ) :=
          Real.sq_sqrt (Nat.cast_nonneg _)
        have hsq0 : Real.sqrt (n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt (Nat.cast_nonneg _)
        push_cast at hsq1 ⊢
        nlinarith
      have hle : Real.sqrt ((n + 1 : ℕ) : ℝ) + Real.sqrt (n : ℝ) ≤ 2 * Real.sqrt ((n + 1 : ℕ) : ℝ) := by
        have : Real.sqrt (n : ℝ) ≤ Real.sqrt ((n + 1 : ℕ) : ℝ) :=
          Real.sqrt_le_sqrt (by exact_mod_cast Nat.le_succ n)
        linarith
      rw [div_le_iff₀ hs1]
      nlinarith
    linarith

lemma log_pow_div_sqrt_tendsto (a : ℝ) (ha : 0 < a) (p : ℕ) :
    ∀ η > 0, ∃ X_t : ℝ, 10 ≤ X_t ∧ ∀ X : ℝ, X_t ≤ X →
      (a * Real.log X) ^ p / Real.sqrt X ≤ η := by
  intro η hη
  let q : ℕ := 4 * (p + 1)
  have hq_pos : (0 : ℝ) < (q : ℝ) := by dsimp only [q]; positivity
  let C_q : ℝ := (a * (q : ℝ)) ^ p
  have hCq_pos : 0 < C_q := by positivity
  let X_t : ℝ := max 10 ((C_q / η) ^ 4 + 1)
  refine ⟨X_t, le_max_left _ _, ?_⟩
  intro X hX
  have hX_pos : 0 < X := by linarith [le_max_left 10 ((C_q / η) ^ 4 + 1)]
  have hX_ge1 : 1 ≤ X := by linarith [le_max_left 10 ((C_q / η) ^ 4 + 1)]
  have hlog_le : Real.log X ≤ (q : ℝ) * X ^ ((1 : ℝ) / (q : ℝ)) := by
    have h1 : Real.log (X ^ ((1 : ℝ) / (q : ℝ))) ≤ X ^ ((1 : ℝ) / (q : ℝ)) - 1 :=
      Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hX_pos _)
    rw [Real.log_rpow hX_pos] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 (le_of_lt hq_pos)
    have h3 : (q : ℝ) * (1 / (q : ℝ) * Real.log X) = Real.log X := by field_simp
    linarith
  have hpow_le : (a * Real.log X) ^ p ≤ C_q * X ^ ((1 : ℝ) / 4) := by
    have h1 : a * Real.log X ≤ (a * (q : ℝ)) * X ^ ((1 : ℝ) / (q : ℝ)) := by nlinarith
    have h2 := pow_le_pow_left₀ (by have := Real.log_nonneg hX_ge1; positivity) h1 p
    rw [mul_pow (a * (q : ℝ)), ← Real.rpow_natCast (X ^ ((1 : ℝ) / (q : ℝ))) p, ← Real.rpow_mul (le_of_lt hX_pos)] at h2
    have hexp_le : (1 : ℝ) / (q : ℝ) * (p : ℝ) ≤ 1 / 4 := by
      dsimp only [q]
      rw [one_div_mul_eq_div, div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 4)]
      push_cast; linarith
    have hrpow : X ^ ((1 : ℝ) / (q : ℝ) * (p : ℝ)) ≤ X ^ ((1 : ℝ) / 4) :=
      Real.rpow_le_rpow_of_exponent_le hX_ge1 hexp_le
    exact le_trans h2 (mul_le_mul_of_nonneg_left hrpow (le_of_lt hCq_pos))
  have hX_big : (C_q / η) ^ 4 ≤ X := by
    have := le_trans (le_max_right 10 ((C_q / η) ^ 4 + 1)) hX; linarith
  have hqX : C_q / η ≤ X ^ ((1 : ℝ) / 4) := by
    have h1 := Real.rpow_le_rpow (by positivity) hX_big (by norm_num : (0 : ℝ) ≤ 1 / 4)
    have h2 : ((C_q / η) ^ 4) ^ ((1 : ℝ) / 4) = C_q / η := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
    linarith
  have hsqrt_eq : Real.sqrt X = X ^ ((1 : ℝ) / 4) * X ^ ((1 : ℝ) / 4) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hX_pos]; norm_num
  rw [div_le_iff₀ (Real.sqrt_pos.mpr hX_pos), hsqrt_eq]
  have hCq_le : C_q ≤ η * X ^ ((1 : ℝ) / 4) := by
    have h1 := (div_le_iff₀ hη).mp hqX
    linarith
  have hX14_pos : 0 ≤ X ^ ((1 : ℝ) / 4) := by positivity
  calc (a * Real.log X) ^ p ≤ C_q * X ^ ((1 : ℝ) / 4) := hpow_le
    _ ≤ (η * X ^ ((1 : ℝ) / 4)) * X ^ ((1 : ℝ) / 4) := mul_le_mul_of_nonneg_right hCq_le hX14_pos
    _ = η * (X ^ ((1 : ℝ) / 4) * X ^ ((1 : ℝ) / 4)) := by ring

lemma pigeonhole_pair_not_in {G S : Finset ℕ} (hcard : 2 * S.card < G.card) :
    ∃ m ∈ G, 8 * m ∉ S ∧ 9 * m ∉ S := by
  by_contra hall
  push Not at hall
  have hsub : G ⊆ G.filter (fun m => 8 * m ∈ S) ∪ G.filter (fun m => 9 * m ∈ S) := by
    intro m hm
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
    by_cases h8 : 8 * m ∈ S
    · exact Or.inl ⟨hm, h8⟩
    · exact Or.inr ⟨hm, hall m hm h8⟩
  have h1 : (G.filter (fun m => 8 * m ∈ S)).card ≤ S.card := by
    have hinj : Set.InjOn (fun m : ℕ => 8 * m) (G.filter (fun m => 8 * m ∈ S)) :=
      fun a _ b _ hab => by dsimp only at hab; omega
    rw [← Finset.card_image_of_injOn hinj]
    exact Finset.card_le_card (by intro x hx; rcases Finset.mem_image.mp hx with ⟨m, hm, rfl⟩; exact (Finset.mem_filter.mp hm).2)
  have h2 : (G.filter (fun m => 9 * m ∈ S)).card ≤ S.card := by
    have hinj : Set.InjOn (fun m : ℕ => 9 * m) (G.filter (fun m => 9 * m ∈ S)) :=
      fun a _ b _ hab => by dsimp only at hab; omega
    rw [← Finset.card_image_of_injOn hinj]
    exact Finset.card_le_card (by intro x hx; rcases Finset.mem_image.mp hx with ⟨m, hm, rfl⟩; exact (Finset.mem_filter.mp hm).2)
  have h3 := Finset.card_le_card hsub
  have h4 := Finset.card_union_le (G.filter (fun m => 8 * m ∈ S)) (G.filter (fun m => 9 * m ∈ S))
  omega

-- Clean version with hLy_pos
lemma psi_ctr_left' {X K0 : ℝ} {k : ℕ} (hX : 0 < X) (hLy : 0 < Ly_ctr X K0)
    (hkle : (k : ℝ) ≤ (118 / 100 : ℝ) * X) (hkge : (7 / 8 : ℝ) * X ≤ (k : ℝ)) :
    B_ctr X K0 (2 * Real.pi * (k : ℝ)) + (2 * Real.pi * (k : ℝ)) * Real.log (k : ℝ) -
      2 * Real.pi * (k : ℝ) = Real.pi / 4 := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hy_gt : Real.pi * X < 2 * Real.pi * (k : ℝ) := by nlinarith
  have hchi : chi_ctr X (2 * Real.pi * (k : ℝ)) = 1 := by
    unfold chi_ctr
    apply Real.smoothTransition.one_of_one_le
    rw [one_le_div (by positivity : 0 < Real.pi * X / 2)]; linarith
  have hst : Real.smoothTransition ((2 * Real.pi * (k : ℝ) - y0_ctr X) / Ly_ctr X K0) = 0 := by
    apply Real.smoothTransition.zero_of_nonpos
    unfold y0_ctr
    exact div_nonpos_of_nonpos_of_nonneg (by nlinarith) (le_of_lt hLy)
  unfold B_ctr B0_ctr
  rw [hchi, hst, one_mul, mul_zero, add_zero]
  have hdiv : (2 * Real.pi * (k : ℝ)) / (2 * Real.pi) = (k : ℝ) := by field_simp
  rw [hdiv]; ring

lemma psi_ctr_right' {X K0 : ℝ} {k : ℕ} (hX : 0 < X) (hLy : 0 < Ly_ctr X K0)
    (hkge : (118 / 100 : ℝ) * X + X / (K0 * Real.log X) ≤ (k : ℝ)) (hK0log : 0 < K0 * Real.log X) :
    B_ctr X K0 (2 * Real.pi * (k : ℝ)) + (2 * Real.pi * (k : ℝ)) * Real.log (k : ℝ) -
      2 * Real.pi * (k : ℝ) = Real.pi / 4 + 2 * Real.pi := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hy_gt : Real.pi * X < 2 * Real.pi * (k : ℝ) := by
    have : 0 < X / (K0 * Real.log X) := div_pos hX hK0log
    nlinarith
  have hchi : chi_ctr X (2 * Real.pi * (k : ℝ)) = 1 := by
    unfold chi_ctr
    apply Real.smoothTransition.one_of_one_le
    rw [one_le_div (by positivity : 0 < Real.pi * X / 2)]; linarith
  have hst : Real.smoothTransition ((2 * Real.pi * (k : ℝ) - y0_ctr X) / Ly_ctr X K0) = 1 := by
    apply Real.smoothTransition.one_of_one_le
    rw [one_le_div hLy]
    unfold y0_ctr Ly_ctr
    have h1 : 2 * Real.pi * (X / (K0 * Real.log X)) = 2 * Real.pi * X / (K0 * Real.log X) := by ring
    nlinarith
  unfold B_ctr B0_ctr
  rw [hchi, hst, one_mul, mul_one]
  have hdiv : (2 * Real.pi * (k : ℝ)) / (2 * Real.pi) = (k : ℝ) := by field_simp
  rw [hdiv]; ring

-- Main refutation theorem
lemma region_C_sum_bound_ctr {X K0 : ℝ} {K : ℕ}
    (hX_100 : 100 ≤ X) (hK0_ge : 100 ≤ K0) (hlogX_100 : 100 ≤ Real.log X)
    (hXB1 : (K0 * Real.log X) ^ 2 / Real.sqrt X ≤ 1 / 2880)
    (hs_bounds : ∀ y ∈ Set.Icc (u_ctr X) (u_ctr X + T_ctr X),
      5 / 7 ≤ 2 * Real.pi * deriv (fun y => Real.exp (-deriv (B_ctr X K0) y)) y ∧
      2 * Real.pi * deriv (fun y => Real.exp (-deriv (B_ctr X K0) y)) y ≤ 5 / 3)
    (hY_end : X / 2 ≤ Real.exp (-deriv (B_ctr X K0) (u_ctr X)) ∧
      Real.exp (-deriv (B_ctr X K0) (u_ctr X + T_ctr X)) ≤ 2 * X) :
    let W : ℝ → ℝ := fun y => w0 ((y - u_ctr X) / T_ctr X)
    let A : ℝ := ∫ y : ℝ, W y
    let I : ℕ → ℂ := fun k => ∫ y : ℝ, (W y : ℂ) * e (B_ctr X K0 y + y * Real.log k)
    let ρ : ℕ → ℝ := fun k => ‖I k‖ / (A * Real.sqrt k)
    let β : ℕ → ℝ := fun k => Complex.arg (I k)
    let C_ρ_C : ℝ := 28 * Real.sqrt (6 * Real.pi) / ((5 / 6) * Real.pi * (∫ t : ℝ, w0 t))
    let regC : Finset ℕ := (Finset.Icc 1 K).filter (fun k =>
      (118 / 100 : ℝ) * X < (k : ℝ) ∧ (k : ℝ) < (118 / 100 : ℝ) * X + X / (K0 * Real.log X))
    ∑ k ∈ regC, ρ k * ‖(1 : ℂ) - e (β k)‖ ^ 2 ≤ 8 * C_ρ_C / (K0 * Real.log X) := by
  intro W A I ρ β C_ρ_C regC
  have hpi : 0 < Real.pi := Real.pi_pos
  have hIw : 0 < ∫ t : ℝ, w0 t := integral_w0_pos
  have hX_pos : 0 < X := by linarith
  have hK0log_ge : 100 ≤ K0 * Real.log X := by nlinarith
  have hK0log_pos : 0 < K0 * Real.log X := by linarith
  have hA_eq : A = T_ctr X * ∫ t : ℝ, w0 t := A_ctr_eq X hX_pos
  have hA_pos : 0 < A := by rw [hA_eq]; exact mul_pos (T_ctr_pos hX_pos) hIw
  have hA_lo : (5 / 6) * Real.pi * (∫ t : ℝ, w0 t) * X ≤ A := by
    rw [hA_eq]
    calc (5 / 6) * Real.pi * (∫ t : ℝ, w0 t) * X
        = ((5 / 6) * Real.pi * X) * (∫ t : ℝ, w0 t) := by ring
      _ ≤ T_ctr X * (∫ t : ℝ, w0 t) := mul_le_mul_of_nonneg_right (le_of_lt (T_ctr_bounds hX_pos).1) (le_of_lt hIw)
  have hpt : ∀ k ∈ regC, ρ k * ‖(1 : ℂ) - e (β k)‖ ^ 2 ≤ 4 * C_ρ_C / X := by
    intro k hk
    have hkf := (Finset.mem_filter.mp hk).2
    have hk_ge_X : X ≤ (k : ℝ) := by linarith [hkf.1]
    have hsk_ge : Real.sqrt X ≤ Real.sqrt (k : ℝ) := Real.sqrt_le_sqrt hk_ge_X
    have hIvdc := I_ctr_vdc_bound hX_pos hs_bounds hY_end k
    have hρ_le : ρ k ≤ C_ρ_C / X := by
      dsimp only [ρ]
      have hdenom : (5 / 6) * Real.pi * (∫ t : ℝ, w0 t) * (X * Real.sqrt X) ≤ A * Real.sqrt (k : ℝ) := by
        have := mul_le_mul hA_lo hsk_ge (Real.sqrt_nonneg X) (le_of_lt hA_pos)
        linarith only [this, show (5 / 6) * Real.pi * (∫ t : ℝ, w0 t) * X * Real.sqrt X =
          (5 / 6) * Real.pi * (∫ t : ℝ, w0 t) * (X * Real.sqrt X) by ring]
      calc ‖I k‖ / (A * Real.sqrt (k : ℝ))
          ≤ (28 * Real.sqrt (6 * Real.pi * X)) / ((5 / 6) * Real.pi * (∫ t : ℝ, w0 t) * (X * Real.sqrt X)) :=
            div_le_div₀ (by positivity) hIvdc (by positivity) hdenom
        _ = C_ρ_C / X := by
            dsimp only [C_ρ_C]
            rw [Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 6 * Real.pi)]
            have hsX : Real.sqrt X ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hX_pos)
            have hXne : X ≠ 0 := ne_of_gt hX_pos
            have hpine : Real.pi ≠ 0 := ne_of_gt hpi
            have hIwne : (∫ t : ℝ, w0 t) ≠ 0 := ne_of_gt hIw
            field_simp
    have hdiff2 : ‖(1 : ℂ) - e (β k)‖ ^ 2 ≤ 4 := by
      have h1 : ‖(1 : ℂ) - e (β k)‖ ≤ 2 := by
        calc ‖(1 : ℂ) - e (β k)‖ ≤ ‖(1 : ℂ)‖ + ‖e (β k)‖ := norm_sub_le _ _
          _ = 2 := by rw [norm_one, norm_e]; norm_num
      nlinarith only [h1, norm_nonneg ((1 : ℂ) - e (β k))]
    calc ρ k * ‖(1 : ℂ) - e (β k)‖ ^ 2 ≤ (C_ρ_C / X) * 4 :=
          mul_le_mul hρ_le hdiff2 (sq_nonneg _) (by positivity)
      _ = 4 * C_ρ_C / X := by ring
  have hcard_C : (regC.card : ℝ) ≤ 2 * X / (K0 * Real.log X) := by
    have hsub : regC ⊆ Finset.Icc ⌊(118 / 100 : ℝ) * X⌋₊ ⌈(118 / 100 : ℝ) * X + X / (K0 * Real.log X)⌉₊ := by
      intro k hk
      have hkf := (Finset.mem_filter.mp hk).2
      rw [Finset.mem_Icc]
      constructor
      · exact Nat.floor_le_of_le (le_of_lt hkf.1)
      · exact Nat.le_ceil _ |> fun h => by exact_mod_cast le_trans (le_of_lt hkf.2) h
    have hc1 : (regC.card : ℝ) ≤ ((Finset.Icc ⌊(118 / 100 : ℝ) * X⌋₊
        ⌈(118 / 100 : ℝ) * X + X / (K0 * Real.log X)⌉₊).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hsub
    rw [Nat.card_Icc] at hc1
    have hle : ⌊(118 / 100 : ℝ) * X⌋₊ ≤ ⌈(118 / 100 : ℝ) * X + X / (K0 * Real.log X)⌉₊ + 1 := by
      have h1 : (⌊(118 / 100 : ℝ) * X⌋₊ : ℝ) ≤ (118 / 100 : ℝ) * X := Nat.floor_le (by positivity)
      have h2 : (118 / 100 : ℝ) * X + X / (K0 * Real.log X) ≤
          (⌈(118 / 100 : ℝ) * X + X / (K0 * Real.log X)⌉₊ : ℝ) := Nat.le_ceil _
      have : (⌊(118 / 100 : ℝ) * X⌋₊ : ℝ) ≤ (⌈(118 / 100 : ℝ) * X + X / (K0 * Real.log X)⌉₊ : ℝ) + 1 := by
        linarith only [h1, h2, div_pos hX_pos hK0log_pos]
      exact_mod_cast this
    rw [Nat.cast_sub hle, Nat.cast_add, Nat.cast_one] at hc1
    have hfl : (118 / 100 : ℝ) * X - 1 < (⌊(118 / 100 : ℝ) * X⌋₊ : ℝ) := Nat.sub_one_lt_floor _
    have hcl : (⌈(118 / 100 : ℝ) * X + X / (K0 * Real.log X)⌉₊ : ℝ) <
        (118 / 100 : ℝ) * X + X / (K0 * Real.log X) + 1 := Nat.ceil_lt_add_one (by positivity)
    have hbig : 3 ≤ X / (K0 * Real.log X) := by
      have h2 : K0 * Real.log X ≤ (K0 * Real.log X) ^ 2 := by nlinarith only [hK0log_ge]
      have h3 : K0 * Real.log X ≤ Real.sqrt X / 2880 := by
        have := (div_le_iff₀ (Real.sqrt_pos.mpr hX_pos)).mp hXB1; linarith only [this, h2]
      have h4 : Real.sqrt X ≤ X := by
        have hsq : Real.sqrt X * Real.sqrt X = X := Real.mul_self_sqrt (le_of_lt hX_pos)
        have hge1 : 1 ≤ Real.sqrt X := by
          rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith)
        nlinarith only [hsq, hge1]
      rw [le_div_iff₀ hK0log_pos]; linarith only [h3, h4, hX_100]
    have h2x : X / (K0 * Real.log X) + X / (K0 * Real.log X) = 2 * X / (K0 * Real.log X) := by ring
    linarith only [hc1, hfl, hcl, hbig, h2x]
  calc ∑ k ∈ regC, ρ k * ‖(1 : ℂ) - e (β k)‖ ^ 2
      ≤ ∑ _k ∈ regC, (4 * C_ρ_C / X) := Finset.sum_le_sum hpt
    _ = (regC.card : ℝ) * (4 * C_ρ_C / X) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (2 * X / (K0 * Real.log X)) * (4 * C_ρ_C / X) :=
        mul_le_mul_of_nonneg_right hcard_C (by positivity)
    _ = 8 * C_ρ_C / (K0 * Real.log X) := by field_simp [ne_of_gt hX_pos]; ring

lemma region_B_sum_bound_ctr {X K0 t0 L_big : ℝ} {K : ℕ}
    (hX_100 : 100 ≤ X) (hK0_ge : 100 ≤ K0) (hlogX_ge : L_big ≤ Real.log X)
    (hLbig_ge : max 100 (max ((129 + 20 * Mw1_w0) * 16 / Real.sqrt Real.pi + 10)
      ((56 * Real.exp 4 * Real.sqrt (6 * Real.pi)) + 10)) ≤ L_big)
    (ht0_eq : t0 = 1 / (20 * Real.log (K0 * Real.log X)))
    (hK_eq : K = ⌈4 * X⌉₊)
    (hXB1 : (K0 * Real.log X) ^ 2 / Real.sqrt X ≤ 1 / 2880)
    (hLy_le : Ly_ctr X K0 ≤ 2 * Real.pi * (X / 200))
    (hs_bounds : ∀ y ∈ Set.Icc (u_ctr X) (u_ctr X + T_ctr X),
      5 / 7 ≤ 2 * Real.pi * deriv (fun y => Real.exp (-deriv (B_ctr X K0) y)) y ∧
      2 * Real.pi * deriv (fun y => Real.exp (-deriv (B_ctr X K0) y)) y ≤ 5 / 3)
    (hY_end : X / 2 ≤ Real.exp (-deriv (B_ctr X K0) (u_ctr X)) ∧
      Real.exp (-deriv (B_ctr X K0) (u_ctr X + T_ctr X)) ≤ 2 * X)
    (hY_left : ∀ y ∈ Set.Icc (u_ctr X) (u_ctr X + T_ctr X), y ≤ y0_ctr X →
      Real.exp (-deriv (B_ctr X K0) y) = y / (2 * Real.pi))
    (hY_right : ∀ y ∈ Set.Icc (u_ctr X) (u_ctr X + T_ctr X), y0_ctr X + Ly_ctr X K0 ≤ y →
      Real.exp (-deriv (B_ctr X K0) y) = y / (2 * Real.pi)) :
    let W : ℝ → ℝ := fun y => w0 ((y - u_ctr X) / T_ctr X)
    let A : ℝ := ∫ y : ℝ, W y
    let I : ℕ → ℂ := fun k => ∫ y : ℝ, (W y : ℂ) * e (B_ctr X K0 y + y * Real.log k)
    let ρ : ℕ → ℝ := fun k => ‖I k‖ / (A * Real.sqrt k)
    let β : ℕ → ℝ := fun k => Complex.arg (I k)
    let C_ρ_B : ℝ := 36 / (5 * Real.pi * (∫ t : ℝ, w0 t))
    let regB : Finset ℕ := (Finset.Icc 1 K).filter (fun k =>
      2 * Real.pi * (k : ℝ) ∉ Set.Icc (u_ctr X + t0 * T_ctr X) (u_ctr X + (1 - t0) * T_ctr X))
    ∑ k ∈ regB, ρ k * ‖(1 : ℂ) - e (β k)‖ ^ 2 ≤ 4 * C_ρ_B / (K0 * Real.log X) := by
  intro W A I ρ β C_ρ_B regB
  have hpi : 0 < Real.pi := Real.pi_pos
  have hIw : 0 < ∫ t : ℝ, w0 t := integral_w0_pos
  have hX_pos : 0 < X := by linarith
  have hlogX_100 : 100 ≤ Real.log X := le_trans (le_trans (le_max_left _ _) hLbig_ge) hlogX_ge
  have hK0log_ge : 100 ≤ K0 * Real.log X := by nlinarith
  have hK0log_pos : 0 < K0 * Real.log X := by linarith
  have hA_eq : A = T_ctr X * ∫ t : ℝ, w0 t := A_ctr_eq X hX_pos
  have hA_lo : (5 / 6) * Real.pi * (∫ t : ℝ, w0 t) * X ≤ A := by
    rw [hA_eq]
    calc (5 / 6) * Real.pi * (∫ t : ℝ, w0 t) * X
        = ((5 / 6) * Real.pi * X) * (∫ t : ℝ, w0 t) := by ring
      _ ≤ T_ctr X * (∫ t : ℝ, w0 t) := mul_le_mul_of_nonneg_right (le_of_lt (T_ctr_bounds hX_pos).1) (le_of_lt hIw)
  have hI_B : ∀ k ∈ regB, ‖I k‖ ≤ Real.sqrt X / (K0 * Real.log X) := by
    intro k hk
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1).1
    have hnotA := (Finset.mem_filter.mp hk).2
    rw [ht0_eq] at hnotA
    have hbd := region_B_I_bound hX_100 hK0_ge hk1 (by linarith) hLy_le hs_bounds hY_end hY_left hY_right hnotA
    have ht1 : 28 * Real.exp 4 * Real.sqrt (6 * Real.pi * X) / (K0 * Real.log X) ^ 10 ≤
        (1 / 2) * (Real.sqrt X / (K0 * Real.log X)) := by
      rw [Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 6 * Real.pi)]
      have hpow9 : 56 * Real.exp 4 * Real.sqrt (6 * Real.pi) ≤ (K0 * Real.log X) ^ 9 := by
        have hm1 := le_max_right ((129 + 20 * Mw1_w0) * 16 / Real.sqrt Real.pi + 10)
          ((56 * Real.exp 4 * Real.sqrt (6 * Real.pi)) + 10)
        have hm2 := le_trans hm1 (le_trans (le_max_right _ _) hLbig_ge)
        have h1 : 56 * Real.exp 4 * Real.sqrt (6 * Real.pi) ≤ L_big := by linarith only [hm2]
        have h2 : L_big ≤ K0 * Real.log X := by nlinarith only [hlogX_ge, hK0_ge, hlogX_100]
        have h3 : K0 * Real.log X ≤ (K0 * Real.log X) ^ 9 := by
          have := pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ K0 * Real.log X) (by norm_num : 1 ≤ 9)
          simpa using this
        linarith only [h1, h2, h3]
      have hpow10 : (K0 * Real.log X) ^ 10 = (K0 * Real.log X) ^ 9 * (K0 * Real.log X) := by ring
      rw [hpow10, div_le_iff₀ (by positivity)]
      have h4 : (1 / 2) * (Real.sqrt X / (K0 * Real.log X)) * ((K0 * Real.log X) ^ 9 * (K0 * Real.log X)) =
          (1 / 2) * Real.sqrt X * (K0 * Real.log X) ^ 9 := by field_simp [ne_of_gt hK0log_pos]
      rw [h4]
      nlinarith only [hpow9, Real.sqrt_nonneg X]
    have ht2 : 1440 * Real.log (K0 * Real.log X) ≤ (1 / 2) * (Real.sqrt X / (K0 * Real.log X)) := by
      have hlog_le : Real.log (K0 * Real.log X) ≤ K0 * Real.log X :=
        le_trans (Real.log_le_sub_one_of_pos hK0log_pos) (by linarith)
      have h2 : (K0 * Real.log X) ^ 2 ≤ Real.sqrt X / 2880 := by
        have := (div_le_iff₀ (Real.sqrt_pos.mpr hX_pos)).mp hXB1; linarith only [this]
      rw [show (1 / 2 : ℝ) * (Real.sqrt X / (K0 * Real.log X)) = (Real.sqrt X / 2) / (K0 * Real.log X) by ring,
        le_div_iff₀ hK0log_pos]
      have h3 : 1440 * Real.log (K0 * Real.log X) * (K0 * Real.log X) ≤ 1440 * (K0 * Real.log X) ^ 2 := by
        nlinarith only [hlog_le, hK0log_pos]
      linarith only [h2, h3]
    linarith only [hbd, ht1, ht2]
  have hpt : ∀ k ∈ regB, ρ k * ‖(1 : ℂ) - e (β k)‖ ^ 2 ≤
      (24 / (5 * Real.pi * (∫ t : ℝ, w0 t))) / (Real.sqrt X * (K0 * Real.log X)) * (1 / Real.sqrt (k : ℝ)) := by
    intro k hk
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1).1
    have hsk_pos : 0 < Real.sqrt (k : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hk1)
    have hdiff2 : ‖(1 : ℂ) - e (β k)‖ ^ 2 ≤ 4 := by
      have h1 : ‖(1 : ℂ) - e (β k)‖ ≤ 2 := by
        calc ‖(1 : ℂ) - e (β k)‖ ≤ ‖(1 : ℂ)‖ + ‖e (β k)‖ := norm_sub_le _ _
          _ = 2 := by rw [norm_one, norm_e]; norm_num
      nlinarith only [h1, norm_nonneg ((1 : ℂ) - e (β k))]
    have hρ_le : ρ k ≤ (6 / (5 * Real.pi * (∫ t : ℝ, w0 t))) / (Real.sqrt X * (K0 * Real.log X)) *
        (1 / Real.sqrt (k : ℝ)) := by
      dsimp only [ρ]
      have h1 : ‖I k‖ / (A * Real.sqrt (k : ℝ)) ≤
          (Real.sqrt X / (K0 * Real.log X)) / (((5 / 6) * Real.pi * (∫ t : ℝ, w0 t) * X) * Real.sqrt (k : ℝ)) :=
        div_le_div₀ (by positivity) (hI_B k hk) (by positivity)
          (mul_le_mul_of_nonneg_right hA_lo (le_of_lt hsk_pos))
      have h2 : (Real.sqrt X / (K0 * Real.log X)) / (((5 / 6) * Real.pi * (∫ t : ℝ, w0 t) * X) * Real.sqrt (k : ℝ)) =
          (6 / (5 * Real.pi * (∫ t : ℝ, w0 t))) / (Real.sqrt X * (K0 * Real.log X)) * (1 / Real.sqrt (k : ℝ)) := by
        have hsq : Real.sqrt X * Real.sqrt X = X := Real.mul_self_sqrt (le_of_lt hX_pos)
        have hsX : Real.sqrt X ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hX_pos)
        have hK0ne : K0 * Real.log X ≠ 0 := ne_of_gt hK0log_pos
        have hpine : Real.pi ≠ 0 := ne_of_gt hpi
        have hIwne : (∫ t : ℝ, w0 t) ≠ 0 := ne_of_gt hIw
        have hskne : Real.sqrt (k : ℝ) ≠ 0 := ne_of_gt hsk_pos
        calc (Real.sqrt X / (K0 * Real.log X)) / (((5 / 6) * Real.pi * (∫ t : ℝ, w0 t) * X) * Real.sqrt (k : ℝ))
            = (Real.sqrt X / (K0 * Real.log X)) /
              (((5 / 6) * Real.pi * (∫ t : ℝ, w0 t) * (Real.sqrt X * Real.sqrt X)) * Real.sqrt (k : ℝ)) := by
              rw [hsq]
          _ = (6 / (5 * Real.pi * (∫ t : ℝ, w0 t))) / (Real.sqrt X * (K0 * Real.log X)) * (1 / Real.sqrt (k : ℝ)) := by
              field_simp
      linarith only [h1, h2]
    calc ρ k * ‖(1 : ℂ) - e (β k)‖ ^ 2
        ≤ ((6 / (5 * Real.pi * (∫ t : ℝ, w0 t))) / (Real.sqrt X * (K0 * Real.log X)) * (1 / Real.sqrt (k : ℝ))) * 4 :=
          mul_le_mul hρ_le hdiff2 (sq_nonneg _) (by positivity)
      _ = (24 / (5 * Real.pi * (∫ t : ℝ, w0 t))) / (Real.sqrt X * (K0 * Real.log X)) * (1 / Real.sqrt (k : ℝ)) := by ring
  have hsum1 : ∑ k ∈ regB, ρ k * ‖(1 : ℂ) - e (β k)‖ ^ 2 ≤
      ((24 / (5 * Real.pi * (∫ t : ℝ, w0 t))) / (Real.sqrt X * (K0 * Real.log X))) *
      ∑ k ∈ Finset.Icc 1 K, (1 / Real.sqrt (k : ℝ)) := by
    calc ∑ k ∈ regB, ρ k * ‖(1 : ℂ) - e (β k)‖ ^ 2
        ≤ ∑ k ∈ regB, (((24 / (5 * Real.pi * (∫ t : ℝ, w0 t))) / (Real.sqrt X * (K0 * Real.log X))) *
            (1 / Real.sqrt (k : ℝ))) := Finset.sum_le_sum hpt
      _ = ((24 / (5 * Real.pi * (∫ t : ℝ, w0 t))) / (Real.sqrt X * (K0 * Real.log X))) *
          ∑ k ∈ regB, (1 / Real.sqrt (k : ℝ)) := by rw [← Finset.mul_sum]
      _ ≤ ((24 / (5 * Real.pi * (∫ t : ℝ, w0 t))) / (Real.sqrt X * (K0 * Real.log X))) *
          ∑ k ∈ Finset.Icc 1 K, (1 / Real.sqrt (k : ℝ)) :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => by positivity))
            (by positivity)
  have h2sK : 2 * Real.sqrt (K : ℝ) ≤ 6 * Real.sqrt X := by
    have hK9 : (K : ℝ) ≤ 9 * X := by
      rw [hK_eq]
      have : (⌈4 * X⌉₊ : ℝ) < 4 * X + 1 := Nat.ceil_lt_add_one (by positivity)
      linarith only [this, hX_100]
    have h1 : Real.sqrt (K : ℝ) ≤ Real.sqrt (9 * X) := Real.sqrt_le_sqrt hK9
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 9)] at h1
    have h9 : Real.sqrt 9 = 3 := by norm_num
    rw [h9] at h1
    linarith only [h1]
  have hsum2 : ∑ k ∈ Finset.Icc 1 K, (1 / Real.sqrt (k : ℝ)) ≤ 6 * Real.sqrt X :=
    le_trans (sum_inv_sqrt_le K) h2sK
  calc ∑ k ∈ regB, ρ k * ‖(1 : ℂ) - e (β k)‖ ^ 2
      ≤ ((24 / (5 * Real.pi * (∫ t : ℝ, w0 t))) / (Real.sqrt X * (K0 * Real.log X))) * (6 * Real.sqrt X) :=
        le_trans hsum1 (mul_le_mul_of_nonneg_left hsum2 (by positivity))
    _ = 4 * C_ρ_B / (K0 * Real.log X) := by
        dsimp only [C_ρ_B]
        have hsX : Real.sqrt X ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hX_pos)
        have hK0ne : K0 * Real.log X ≠ 0 := ne_of_gt hK0log_pos
        have hpine : Real.pi ≠ 0 := ne_of_gt hpi
        have hIwne : (∫ t : ℝ, w0 t) ≠ 0 := ne_of_gt hIw
        field_simp; ring

lemma pigeonhole_contradiction_ctr {C h ε X K0 σ : ℝ} {S : Finset ℕ}
    {τ : ℝ → ℝ} {β : ℕ → ℝ}
    (hC_pos : 0 < C) (hh_pos : 0 < h) (hε_pos : 0 < ε)
    (hCh : C * h ≤ 1 / 10) (hCε : C * ε = 1 / 10)
    (hX_100 : 100 ≤ X) (hK0_ge : 100 ≤ K0) (hlogX_100 : 100 ≤ Real.log X)
    (hX_10000K : 10000 * K0 ≤ X)
    (hLy_le : Ly_ctr X K0 ≤ 2 * Real.pi * (X / 200))
    (hY_left : ∀ y ∈ Set.Icc (u_ctr X) (u_ctr X + T_ctr X), y ≤ y0_ctr X →
      Real.exp (-deriv (B_ctr X K0) y) = y / (2 * Real.pi))
    (hY_right : ∀ y ∈ Set.Icc (u_ctr X) (u_ctr X + T_ctr X), y0_ctr X + Ly_ctr X K0 ≤ y →
      Real.exp (-deriv (B_ctr X K0) y) = y / (2 * Real.pi))
    (hτ_left : ∀ x ∈ Set.Icc (Real.exp (-deriv (B_ctr X K0) (u_ctr X)))
        (Real.exp (-deriv (B_ctr X K0) (u_ctr X + T_ctr X))),
      x ≤ (118 / 100 : ℝ) * X → τ x = 2 * Real.pi * x)
    (hτ_right : ∀ x ∈ Set.Icc (Real.exp (-deriv (B_ctr X K0) (u_ctr X)))
        (Real.exp (-deriv (B_ctr X K0) (u_ctr X + T_ctr X))),
      (118 / 100 : ℝ) * X + X / (K0 * Real.log X) ≤ x → τ x = 2 * Real.pi * x)
    (hcore_phase : ∀ k ∈ Finset.Icc ⌈X⌉₊ ⌊(1 + 1 / 4) * X⌋₊,
      ‖e (β k) - e (B_ctr X K0 (τ k) + τ k * Real.log k - Real.pi / 4)‖ ≤ min (ε / 4) (h / 2))
    (hS_small : (S.card : ℝ) ≤ X / 10000)
    (hinc : ∀ j ∈ Finset.Icc ⌈2 / (1 / 4 : ℝ)⌉₊ (⌈2 / (1 / 4 : ℝ)⌉₊ + ⌈Real.log X⌉₊),
      ∀ m : ℕ,
        (j * m ∈ Finset.Icc ⌈X⌉₊ ⌊(1 + 1 / 4) * X⌋₊ ∧ j * m ∉ S ∧ ‖(1 : ℂ) - e (β (j * m))‖ ≤ h) →
        ((j + 1) * m ∈ Finset.Icc ⌈X⌉₊ ⌊(1 + 1 / 4) * X⌋₊ ∧ (j + 1) * m ∉ S ∧
          ‖(1 : ℂ) - e (β ((j + 1) * m))‖ ≤ h) →
        |(B_ctr X K0 (τ (((j + 1) * m : ℕ) : ℝ)) + τ (((j + 1) * m : ℕ) : ℝ) * Real.log (((j + 1) * m : ℕ) : ℝ) -
            2 * Real.pi * (((j + 1) * m : ℕ) : ℝ)) -
         (B_ctr X K0 (τ ((j * m : ℕ) : ℝ)) + τ ((j * m : ℕ) : ℝ) * Real.log ((j * m : ℕ) : ℝ) -
            2 * Real.pi * ((j * m : ℕ) : ℝ)) -
         σ * Real.log (1 + 1 / (j : ℝ))| ≤ C * (h + ε)) :
    False := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hX_pos : 0 < X := by linarith
  have hK0log_ge : 100 ≤ K0 * Real.log X := by nlinarith
  have hK0log_pos : 0 < K0 * Real.log X := by linarith
  let R : Finset ℕ := Finset.Icc ⌈X⌉₊ ⌊(1 + 1 / 4) * X⌋₊
  let Θ : ℕ → ℝ := fun k => B_ctr X K0 (τ k) + τ k * Real.log k
  let ψ : ℕ → ℝ := fun k => Θ k - 2 * Real.pi * (k : ℝ)
  let G1 : Finset ℕ := Finset.Icc ⌈X / 8⌉₊ ⌊(118 / 100 : ℝ) * X / 9⌋₊
  let G2 : Finset ℕ := Finset.Icc ⌈((118 / 100 : ℝ) * X + X / (K0 * Real.log X)) / 9⌉₊ ⌊(5 / 4 : ℝ) * X / 9⌋₊
  have hG1_card : 2 * S.card < G1.card := by
    have h1 : X / 200 ≤ (G1.card : ℝ) := by
      dsimp only [G1]; rw [Nat.card_Icc]
      have ha : (⌈X / 8⌉₊ : ℝ) < X / 8 + 1 := Nat.ceil_lt_add_one (by positivity)
      have hb : (118 / 100 : ℝ) * X / 9 - 1 < (⌊(118 / 100 : ℝ) * X / 9⌋₊ : ℝ) := Nat.sub_one_lt_floor _
      have hle : ⌈X / 8⌉₊ ≤ ⌊(118 / 100 : ℝ) * X / 9⌋₊ + 1 := by
        have : (⌈X / 8⌉₊ : ℝ) ≤ (⌊(118 / 100 : ℝ) * X / 9⌋₊ : ℝ) + 1 := by linarith only [ha, hb, hX_10000K, hK0_ge]
        exact_mod_cast this
      rw [Nat.cast_sub hle, Nat.cast_add, Nat.cast_one]; linarith only [ha, hb, hX_10000K, hK0_ge]
    have h2 : (2 * S.card : ℝ) < (G1.card : ℝ) := by push_cast; linarith only [h1, hS_small, hX_100]
    exact_mod_cast h2
  have hG2_card : 2 * S.card < G2.card := by
    have h1 : X / 200 ≤ (G2.card : ℝ) := by
      dsimp only [G2]; rw [Nat.card_Icc]
      have ha : (⌈((118 / 100 : ℝ) * X + X / (K0 * Real.log X)) / 9⌉₊ : ℝ) <
          ((118 / 100 : ℝ) * X + X / (K0 * Real.log X)) / 9 + 1 := Nat.ceil_lt_add_one (by positivity)
      have hb : (5 / 4 : ℝ) * X / 9 - 1 < (⌊(5 / 4 : ℝ) * X / 9⌋₊ : ℝ) := Nat.sub_one_lt_floor _
      have hXdiv : X / (K0 * Real.log X) ≤ X / 10000 := by
        apply div_le_div_of_nonneg_left (le_of_lt hX_pos) (by norm_num)
        nlinarith only [hK0_ge, hlogX_100]
      have hle : ⌈((118 / 100 : ℝ) * X + X / (K0 * Real.log X)) / 9⌉₊ ≤ ⌊(5 / 4 : ℝ) * X / 9⌋₊ + 1 := by
        have : (⌈((118 / 100 : ℝ) * X + X / (K0 * Real.log X)) / 9⌉₊ : ℝ) ≤
            (⌊(5 / 4 : ℝ) * X / 9⌋₊ : ℝ) + 1 := by linarith only [ha, hb, hXdiv, hX_10000K, hK0_ge]
        exact_mod_cast this
      rw [Nat.cast_sub hle, Nat.cast_add, Nat.cast_one]; linarith only [ha, hb, hXdiv, hX_10000K, hK0_ge]
    have h2 : (2 * S.card : ℝ) < (G2.card : ℝ) := by push_cast; linarith only [h1, hS_small, hX_100]
    exact_mod_cast h2
  rcases pigeonhole_pair_not_in hG1_card with ⟨m1, hm1, hm1_8, hm1_9⟩
  rcases pigeonhole_pair_not_in hG2_card with ⟨m2, hm2, hm2_8, hm2_9⟩
  have hU_eq : ⌈2 / (1 / 4 : ℝ)⌉₊ = 8 := by norm_num
  have h8_mem : 8 ∈ Finset.Icc ⌈2 / (1 / 4 : ℝ)⌉₊ (⌈2 / (1 / 4 : ℝ)⌉₊ + ⌈Real.log X⌉₊) := by
    rw [hU_eq, Finset.mem_Icc]; omega
  have hLy_pos : 0 < Ly_ctr X K0 := by unfold Ly_ctr; positivity
  have hR_to_Y : ∀ k ∈ R, (k : ℝ) ∈ Set.Icc (Real.exp (-deriv (B_ctr X K0) (u_ctr X)))
      (Real.exp (-deriv (B_ctr X K0) (u_ctr X + T_ctr X))) := by
    intro k hk
    rw [Finset.mem_Icc] at hk
    have hk_lo : X ≤ (k : ℝ) := le_trans (Nat.le_ceil X) (by exact_mod_cast hk.1)
    have hk_hi : (k : ℝ) ≤ (5 / 4) * X := by
      have h1 : (k : ℝ) ≤ (⌊(1 + 1 / 4) * X⌋₊ : ℝ) := by exact_mod_cast hk.2
      have h2 : (⌊(1 + 1 / 4) * X⌋₊ : ℝ) ≤ (1 + 1 / 4) * X := Nat.floor_le (by positivity)
      linarith only [h1, h2]
    have hYu := hY_left (u_ctr X) ⟨le_rfl, le_of_lt (by linarith [T_ctr_pos hX_pos])⟩
      (by unfold y0_ctr; nlinarith only [(u_ctr_bounds hX_pos).2, hpi, hX_pos])
    have hYuT := hY_right (u_ctr X + T_ctr X) ⟨le_of_lt (by linarith [T_ctr_pos hX_pos]), le_rfl⟩
      (by unfold y0_ctr; nlinarith only [(u_add_T_ctr_bounds hX_pos).1, hLy_le, hpi, hX_pos])
    rw [hYu, hYuT]
    constructor
    · rw [div_le_iff₀ (by positivity)]; nlinarith only [hk_lo, (u_ctr_bounds hX_pos).2, hpi]
    · rw [le_div_iff₀ (by positivity)]; nlinarith only [hk_hi, (u_add_T_ctr_bounds hX_pos).1, hpi]
  have hm1_8_lo : X ≤ ((8 * m1 : ℕ) : ℝ) := by
    have h1 : X / 8 ≤ (m1 : ℝ) := le_trans (Nat.le_ceil _) (by exact_mod_cast (Finset.mem_Icc.mp hm1).1)
    push_cast; linarith
  have hm1_9_hi : ((9 * m1 : ℕ) : ℝ) ≤ (118 / 100 : ℝ) * X := by
    have h1 : (m1 : ℝ) ≤ (118 / 100 : ℝ) * X / 9 :=
      le_trans (by exact_mod_cast (Finset.mem_Icc.mp hm1).2) (Nat.floor_le (by positivity))
    push_cast; linarith
  have hm1_8_R : 8 * m1 ∈ R := by
    rw [Finset.mem_Icc]; constructor
    · exact Nat.ceil_le.mpr hm1_8_lo
    · exact Nat.le_floor (by push_cast at hm1_9_hi ⊢; linarith)
  have hm1_9_R : 9 * m1 ∈ R := by
    rw [Finset.mem_Icc]; constructor
    · exact Nat.ceil_le.mpr (by push_cast at hm1_8_lo ⊢; linarith)
    · exact Nat.le_floor (by linarith)
  have hm1_8_psi : ψ (8 * m1) = Real.pi / 4 := by
    dsimp only [ψ, Θ]
    have hτ8 := hτ_left ((8 * m1 : ℕ) : ℝ) (hR_to_Y (8 * m1) hm1_8_R) (by push_cast at hm1_9_hi ⊢; linarith)
    rw [hτ8]
    exact psi_ctr_left' hX_pos hLy_pos (by push_cast at hm1_9_hi ⊢; linarith) (by linarith)
  have hm1_9_psi : ψ (9 * m1) = Real.pi / 4 := by
    dsimp only [ψ, Θ]
    have hτ9 := hτ_left ((9 * m1 : ℕ) : ℝ) (hR_to_Y (9 * m1) hm1_9_R) hm1_9_hi
    rw [hτ9]
    exact psi_ctr_left' hX_pos hLy_pos hm1_9_hi (by push_cast at hm1_8_lo ⊢; linarith)
  have hm1_8_ok : ‖(1 : ℂ) - e (β (8 * m1))‖ ≤ h := by
    have h1 := le_trans (hcore_phase (8 * m1) hm1_8_R) (min_le_right _ _)
    have he1 : e (Θ (8 * m1) - Real.pi / 4) = 1 := by
      have heq : Θ (8 * m1) - Real.pi / 4 = 2 * Real.pi * ((8 * m1 : ℕ) : ℝ) := by
        dsimp only [ψ] at hm1_8_psi; linarith
      rw [heq]; exact e_two_pi_mul_nat (8 * m1)
    rw [he1, norm_sub_rev] at h1; linarith
  have hm1_9_ok : ‖(1 : ℂ) - e (β (9 * m1))‖ ≤ h := by
    have h1 := le_trans (hcore_phase (9 * m1) hm1_9_R) (min_le_right _ _)
    have he1 : e (Θ (9 * m1) - Real.pi / 4) = 1 := by
      have heq : Θ (9 * m1) - Real.pi / 4 = 2 * Real.pi * ((9 * m1 : ℕ) : ℝ) := by
        dsimp only [ψ] at hm1_9_psi; linarith
      rw [heq]; exact e_two_pi_mul_nat (9 * m1)
    rw [he1, norm_sub_rev] at h1; linarith
  have hm2_9_lo : (118 / 100 : ℝ) * X + X / (K0 * Real.log X) ≤ ((9 * m2 : ℕ) : ℝ) := by
    have h1 : ((118 / 100 : ℝ) * X + X / (K0 * Real.log X)) / 9 ≤ (m2 : ℝ) :=
      le_trans (Nat.le_ceil _) (by exact_mod_cast (Finset.mem_Icc.mp hm2).1)
    push_cast; linarith
  have hm2_9_hi : ((9 * m2 : ℕ) : ℝ) ≤ (5 / 4 : ℝ) * X := by
    have h1 : (m2 : ℝ) ≤ (5 / 4 : ℝ) * X / 9 :=
      le_trans (by exact_mod_cast (Finset.mem_Icc.mp hm2).2) (Nat.floor_le (by positivity))
    push_cast; linarith
  have hm2_8_lo : X ≤ ((8 * m2 : ℕ) : ℝ) := by
    push_cast at hm2_9_lo ⊢; linarith [div_pos hX_pos hK0log_pos]
  have hm2_8_hi : ((8 * m2 : ℕ) : ℝ) ≤ (118 / 100 : ℝ) * X := by
    push_cast at hm2_9_hi ⊢; linarith
  have hm2_8_R : 8 * m2 ∈ R := by
    rw [Finset.mem_Icc]; exact ⟨Nat.ceil_le.mpr hm2_8_lo, Nat.le_floor (by linarith)⟩
  have hm2_9_R : 9 * m2 ∈ R := by
    rw [Finset.mem_Icc]; exact ⟨Nat.ceil_le.mpr (by linarith [div_pos hX_pos hK0log_pos]), Nat.le_floor (by linarith)⟩
  have hm2_8_psi : ψ (8 * m2) = Real.pi / 4 := by
    dsimp only [ψ, Θ]
    have hτ8 := hτ_left ((8 * m2 : ℕ) : ℝ) (hR_to_Y (8 * m2) hm2_8_R) hm2_8_hi
    rw [hτ8]
    exact psi_ctr_left' hX_pos hLy_pos hm2_8_hi (by linarith)
  have hm2_9_psi : ψ (9 * m2) = Real.pi / 4 + 2 * Real.pi := by
    dsimp only [ψ, Θ]
    have hτ9 := hτ_right ((9 * m2 : ℕ) : ℝ) (hR_to_Y (9 * m2) hm2_9_R) hm2_9_lo
    rw [hτ9]
    exact psi_ctr_right' hX_pos hLy_pos hm2_9_lo hK0log_pos
  have hm2_8_ok : ‖(1 : ℂ) - e (β (8 * m2))‖ ≤ h := by
    have h1 := le_trans (hcore_phase (8 * m2) hm2_8_R) (min_le_right _ _)
    have he1 : e (Θ (8 * m2) - Real.pi / 4) = 1 := by
      have heq : Θ (8 * m2) - Real.pi / 4 = 2 * Real.pi * ((8 * m2 : ℕ) : ℝ) := by
        dsimp only [ψ] at hm2_8_psi; linarith
      rw [heq]; exact e_two_pi_mul_nat (8 * m2)
    rw [he1, norm_sub_rev] at h1; linarith
  have hm2_9_ok : ‖(1 : ℂ) - e (β (9 * m2))‖ ≤ h := by
    have h1 := le_trans (hcore_phase (9 * m2) hm2_9_R) (min_le_right _ _)
    have he1 : e (Θ (9 * m2) - Real.pi / 4) = 1 := by
      have heq : Θ (9 * m2) - Real.pi / 4 = 2 * Real.pi * ((9 * m2 + 1 : ℕ) : ℝ) := by
        dsimp only [ψ] at hm2_9_psi; push_cast at hm2_9_psi ⊢; linarith
      rw [heq]; exact e_two_pi_mul_nat (9 * m2 + 1)
    rw [he1, norm_sub_rev] at h1; linarith
  have h1 := hinc 8 h8_mem m1 ⟨hm1_8_R, hm1_8, hm1_8_ok⟩ ⟨hm1_9_R, hm1_9, hm1_9_ok⟩
  have h2 := hinc 8 h8_mem m2 ⟨hm2_8_R, hm2_8, hm2_8_ok⟩ ⟨hm2_9_R, hm2_9, hm2_9_ok⟩
  have h1' : |-(σ * Real.log (1 + 1 / (8 : ℝ)))| ≤ C * (h + ε) := by
    change |ψ (9 * m1) - ψ (8 * m1) - σ * Real.log (1 + 1 / (8 : ℝ))| ≤ C * (h + ε) at h1
    rw [hm1_9_psi, hm1_8_psi] at h1
    simpa using h1
  have h2' : |2 * Real.pi - σ * Real.log (1 + 1 / (8 : ℝ))| ≤ C * (h + ε) := by
    change |ψ (9 * m2) - ψ (8 * m2) - σ * Real.log (1 + 1 / (8 : ℝ))| ≤ C * (h + ε) at h2
    rw [hm2_9_psi, hm2_8_psi] at h2
    have hsub : Real.pi / 4 + 2 * Real.pi - Real.pi / 4 - σ * Real.log (1 + 1 / (8 : ℝ)) =
        2 * Real.pi - σ * Real.log (1 + 1 / (8 : ℝ)) := by ring
    rwa [hsub] at h2
  rw [abs_neg] at h1'
  have htri : |2 * Real.pi| ≤ |2 * Real.pi - σ * Real.log (1 + 1 / (8 : ℝ))| +
      |σ * Real.log (1 + 1 / (8 : ℝ))| := by
    have := abs_add_le (2 * Real.pi - σ * Real.log (1 + 1 / (8 : ℝ))) (σ * Real.log (1 + 1 / (8 : ℝ)))
    simpa using this
  rw [abs_of_pos (by positivity)] at htri
  have hpi3 : 3 < Real.pi := Real.pi_gt_three
  linarith only [h1', h2', htri, hpi3, hCh, hCε]

theorem refute_SI13V2_main :
    ¬ (let e : ℝ → ℂ := fun x => Complex.exp (Complex.I * (x : ℂ))
      ∀ P : ℝ, 1 < P →
      ∀ (w : ℝ → ℝ) (D : ℕ → ℝ), (∀ order : ℕ, ContDiff ℝ order w) → w (1/2) = 1 →
       (∀ x ∈ Set.Ioo (0:ℝ) 1, 0 < w x) → (∀ x : ℝ, x ∉ Set.Ioo (0:ℝ) 1 → w x = 0) →
       MonotoneOn w (Set.Icc 0 (1/2)) → AntitoneOn w (Set.Icc (1/2) 1) →
       (∀ j, 0 < D j) →
      ∀ δ : ℝ, 0 < δ → δ < 1/2 →
      ∃ C X₀ : ℝ, 0 < C ∧ 10 ≤ X₀ ∧ ∀ (X u T h ε : ℝ) (K : ℕ) (B : ℝ → ℝ),
       X₀ ≤ X → 0 < T → 0 < h → h < 1/10 → 0 ≤ ε → 4*X ≤ (K:ℝ) → (K:ℝ) ≤ X^P →
      let J := Set.Icc u (u+T)
      let W : ℝ → ℝ := fun y => w ((y-u)/T)
      let Y : ℝ → ℝ := fun y => Real.exp (-deriv B y)
      let s : ℝ → ℝ := fun y => 2*Real.pi*deriv Y y
      (∀ order : ℕ, ContDiff ℝ order B) → (∀ y ∈ J, 5/7 ≤ s y ∧ s y ≤ 5/3) →
      (∀ j : ℕ, 2 ≤ j → ∀ y ∈ J, |iteratedDeriv j B y| ≤ D j*X^((1:ℤ)-(j:ℤ))) →
      X/2 ≤ Y u → Y (u+T) ≤ 2*X →
      (∀ y ∈ J, 1/4 ≤ W y ↔ X ≤ Y y ∧ Y y ≤ (1+δ)*X) →
      ∀ τ : ℝ → ℝ, (∀ x ∈ Set.Icc (Y u) (Y (u+T)), τ x ∈ J ∧ Y (τ x) = x) →
      let Θ : ℕ → ℝ := fun k => B (τ k) + τ k*Real.log k
      ∀ a : ℕ → ℂ, (∀ n : ℕ, 1 ≤ n → ‖a n‖ = 1) →
       (∀ m n : ℕ, 1 ≤ m → 1 ≤ n → a (m*n) = a m*a n) →
      let A : ℝ := ∫ u : ℝ, W u
      let I : ℕ → ℂ := fun k => ∫ u : ℝ, (W u:ℂ)*e (B u+u*Real.log k)
      let ρ : ℕ → ℝ := fun k => ‖I k‖/(A*Real.sqrt k)
      let R := Finset.Icc ⌈X⌉₊ ⌊(1+δ)*X⌋₊
      let β : ℕ → ℝ := fun k => Complex.arg (I k)
      let ψ : ℕ → ℝ := fun k => Θ k-2*Real.pi*(k:ℝ)
      let U := ⌈2/δ⌉₊
      let Z := ∑ k ∈ Finset.Icc 1 K, ρ k
      0 < Z → (∀ k ∈ R, 0 < ρ k ∧ |Complex.arg (e (β k-Θ k+Real.pi/4))| ≤ ε) →
      let mis := (∑ k ∈ Finset.Icc 1 K, ρ k*‖a k-e (β k)‖^2)/Z
      let cost := (1/δ+Real.log X)*mis*δ*X/h^2
      let ok : Finset ℕ → ℕ → Prop := fun S k => k ∈ R ∧ k ∉ S ∧ ‖a k-e (β k)‖ ≤ h
      let inc : ℝ → Finset ℕ → ℝ → Prop := fun σ S M =>
        (S.card:ℝ) ≤ M*cost ∧ ∀ j ∈ Finset.Icc U (U+⌈Real.log X⌉₊), ∀ m : ℕ,
         ok S (j*m) → ok S ((j+1)*m) →
         |ψ ((j+1)*m)-ψ (j*m)-σ*Real.log (1+1/(j:ℝ))| ≤ M*(h+ε)
      ∃ (σ : ℝ) (S : Finset ℕ), inc σ S C) := by
  intro hstmt
  rcases hstmt 2 (by norm_num) w0 D0 w0_smooth w0_half
      (fun _ hx => w0_pos_Ioo hx) (fun _ hx => w0_zero_outside hx)
      w0_mono w0_anti D0_pos (1 / 4) (by norm_num) (by norm_num) with
    ⟨C, X0, hC_pos, hX0_ge, hmain⟩
  have hpi : 0 < Real.pi := Real.pi_pos
  have hIw : 0 < ∫ t : ℝ, w0 t := integral_w0_pos
  let h : ℝ := min (1 / 20) (1 / (10 * C))
  let ε : ℝ := 1 / (10 * C)
  have hh_pos : 0 < h := lt_min (by norm_num) (by positivity)
  have hh_lt : h < 1 / 10 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hε_pos : 0 < ε := by positivity
  have hCh : C * h ≤ 1 / 10 := by
    have h1 : h ≤ 1 / (10 * C) := min_le_right _ _
    have h2 := mul_le_mul_of_nonneg_left h1 (le_of_lt hC_pos)
    have h3 : C * (1 / (10 * C)) = 1 / 10 := by field_simp
    linarith
  have hCε : C * ε = 1 / 10 := by dsimp only [ε]; field_simp
  -- Universal constants independent of K0 and X
  let c_Z : ℝ := (1 / 64) * Real.sqrt Real.pi * Real.sqrt (6 * Real.pi / 5) /
    (Real.pi * (∫ t : ℝ, w0 t) * Real.sqrt (5 / 4))
  have hcZ_pos : 0 < c_Z := by positivity
  let C_ρ_A : ℝ := 28 * Real.sqrt (6 * Real.pi) /
    ((5 / 6) * Real.pi * (∫ t : ℝ, w0 t) * Real.sqrt (7 / 8))
  have hCρA_pos : 0 < C_ρ_A := by positivity
  let C_ρ_B : ℝ := 36 / (5 * Real.pi * (∫ t : ℝ, w0 t))
  have hCρB_pos : 0 < C_ρ_B := by positivity
  let C_ρ_C : ℝ := 28 * Real.sqrt (6 * Real.pi) /
    ((5 / 6) * Real.pi * (∫ t : ℝ, w0 t))
  have hCρC_pos : 0 < C_ρ_C := by positivity
  let C_num : ℝ := 5 * C_ρ_A + 4 * C_ρ_B + 8 * C_ρ_C
  have hCnum_pos : 0 < C_num := by positivity
  -- Choose K0 large enough so that C * cost <= X / 10000
  let K0 : ℝ := max 100 (10000 * C * (C_num / (2 * c_Z)) / h ^ 2 + 1)
  have hK0_ge : 100 ≤ K0 := le_max_left _ _
  have hK0_pos : 0 < K0 := by linarith
  -- Choose M_core for core stationary phase (R)
  let δ_core : ℝ := min (1 / 64) (min (ε / 16) (h / 8)) * (Real.sqrt Real.pi / 4)
  have hδcore_pos : 0 < δ_core := by positivity
  let M_core : ℝ := max 1 ((127 + 20 * Mw1_w0) / (δ_core / 2))
  have hMcore_pos : 0 < M_core := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  let r_sc : ℝ := Real.sqrt (56 * Real.pi / 5)
  have hrsc_pos : 0 < r_sc := Real.sqrt_pos.mpr (by positivity)
  let C_sp : ℝ := 2 * (6 / (5 * Real.pi) * Mw1_w0 * r_sc) + (D0 3 / 3) * r_sc ^ 3
  have hCsp_pos : 0 < C_sp := by have := Mw1_w0_pos; have := D0_pos 3; positivity
  -- Gather all lower thresholds on X
  rcases B_ctr_properties K0 hK0_ge with ⟨X_B, hXB_ge, hXB_spec⟩
  -- X threshold for core stationary phase margin and core error
  let X_core1 : ℝ := (M_core * r_sc / (t1 * ((5 / 6) * Real.pi))) ^ 2 + 100
  let X_core2 : ℝ := (C_sp * (M_core ^ 2 + M_core ^ 4) / (δ_core / 2)) ^ 2 + 100
  -- X thresholds for Region A (M_A = (K0 * log X)^55)
  rcases log_pow_div_sqrt_tendsto K0 hK0_pos 56 (1 / (20 * r_sc)) (by positivity) with
    ⟨X_A1, _, hXA1_spec⟩
  rcases log_pow_div_sqrt_tendsto K0 hK0_pos 275 (1 / (2 * C_sp + 1)) (by positivity) with
    ⟨X_A2, _, hXA2_spec⟩
  -- X threshold for Region B: 1440 * (K0 * log X)^2 / sqrt X <= 1 / 2 and 28 * exp 4 * sqrt(6π) / (K0 * log X)^9 <= 1 / 2
  rcases log_pow_div_sqrt_tendsto K0 hK0_pos 2 (1 / 2880) (by norm_num) with
    ⟨X_B1, _, hXB1_spec⟩
  let L_big : ℝ := max 100 (max ((129 + 20 * Mw1_w0) * 16 / Real.sqrt Real.pi + 10)
    ((56 * Real.exp 4 * Real.sqrt (6 * Real.pi)) + 10))
  let X_exp : ℝ := Real.exp L_big
  let X : ℝ := max (max (max X0 X_B) (max X_core1 X_core2))
                   (max (max X_A1 X_A2) (max X_B1 (max X_exp (10000 * K0))))
  have hX_X0 : X0 ≤ X := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _)
  have hX_XB : X_B ≤ X := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_left _ _)
  have hX_c1 : X_core1 ≤ X := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_left _ _)
  have hX_c2 : X_core2 ≤ X := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_left _ _)
  have hX_A1 : X_A1 ≤ X := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_right _ _)
  have hX_A2 : X_A2 ≤ X := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_right _ _)
  have hX_B1 : X_B1 ≤ X := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)
  have hX_exp : X_exp ≤ X := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_trans (le_max_right _ _) (le_max_right _ _))
  have hX_10000K : 10000 * K0 ≤ X := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_trans (le_max_right _ _) (le_max_right _ _))
  have hX_100 : 100 ≤ X := le_trans hXB_ge hX_XB
  have hX_pos : 0 < X := by linarith
  have hlogX_ge : L_big ≤ Real.log X := by
    rw [← Real.log_exp L_big]
    exact Real.log_le_log (Real.exp_pos L_big) hX_exp
  have hlogX_100 : 100 ≤ Real.log X := le_trans (le_max_left _ _) hlogX_ge
  have hK0log_ge : 100 ≤ K0 * Real.log X := by nlinarith
  have hK0log_pos : 0 < K0 * Real.log X := by linarith
  -- Unpack B_ctr_properties
  rcases hXB_spec X hX_XB with
    ⟨hlogX_pos, hLy_le, hs_bounds, hB_deriv, hY_end, hW_iff, hY_left, hY_right,
     ⟨τ, hτ, hτ_left, hτ_right⟩⟩
  let K : ℕ := ⌈4 * X⌉₊
  have hK_lo : 4 * X ≤ (K : ℝ) := Nat.le_ceil _
  have hK_hi : (K : ℝ) ≤ X ^ (2 : ℝ) := by
    have h1 : (K : ℝ) < 4 * X + 1 := Nat.ceil_lt_add_one (by positivity)
    have h2 : X ^ (2 : ℝ) = X ^ (2 : ℕ) := Real.rpow_two X
    rw [h2]; nlinarith
  -- Definitions matching hmain
  let W : ℝ → ℝ := fun y => w0 ((y - u_ctr X) / T_ctr X)
  let A : ℝ := ∫ y : ℝ, W y
  let I : ℕ → ℂ := fun k => ∫ y : ℝ, (W y : ℂ) * e (B_ctr X K0 y + y * Real.log k)
  let ρ : ℕ → ℝ := fun k => ‖I k‖ / (A * Real.sqrt k)
  let R : Finset ℕ := Finset.Icc ⌈X⌉₊ ⌊(1 + 1 / 4) * X⌋₊
  let β : ℕ → ℝ := fun k => Complex.arg (I k)
  let Θ : ℕ → ℝ := fun k => B_ctr X K0 (τ k) + τ k * Real.log k
  let ψ : ℕ → ℝ := fun k => Θ k - 2 * Real.pi * (k : ℝ)
  let Z : ℝ := ∑ k ∈ Finset.Icc 1 K, ρ k
  have hA_eq : A = T_ctr X * ∫ t : ℝ, w0 t := A_ctr_eq X hX_pos
  have hA_pos : 0 < A := by rw [hA_eq]; exact mul_pos (T_ctr_pos hX_pos) hIw
  have hA_lo : (5 / 6) * Real.pi * (∫ t : ℝ, w0 t) * X ≤ A := by
    rw [hA_eq]
    calc (5 / 6) * Real.pi * (∫ t : ℝ, w0 t) * X
        = ((5 / 6) * Real.pi * X) * (∫ t : ℝ, w0 t) := by ring
      _ ≤ T_ctr X * (∫ t : ℝ, w0 t) := mul_le_mul_of_nonneg_right (le_of_lt (T_ctr_bounds hX_pos).1) (le_of_lt hIw)
  have hA_hi : A ≤ Real.pi * (∫ t : ℝ, w0 t) * X := by
    rw [hA_eq]
    calc T_ctr X * (∫ t : ℝ, w0 t)
        ≤ (Real.pi * X) * (∫ t : ℝ, w0 t) := mul_le_mul_of_nonneg_right (le_of_lt (T_ctr_bounds hX_pos).2) (le_of_lt hIw)
      _ = Real.pi * (∫ t : ℝ, w0 t) * X := by ring
  have hB3 : ∀ z ∈ Set.Icc (u_ctr X) (u_ctr X + T_ctr X),
      |iteratedDeriv 3 (B_ctr X K0) z| ≤ D0 3 * X ^ (-(2 : ℤ)) := by
    intro z hz
    have h1 := hB_deriv 3 (by norm_num) z hz
    have hexp : (1 : ℤ) - ((3 : ℕ) : ℤ) = -(2 : ℤ) := by norm_num
    rwa [hexp] at h1
  -- Core stationary phase on R
  have hcore_R : ∀ k ∈ R,
      (8 * c_Z) / X ≤ ρ k ∧
      ‖e (β k) - e (Θ k - Real.pi / 4)‖ ≤ min (ε / 4) (h / 2) :=
    core_R_stationary_phase_ctr hX_100 hε_pos hh_pos rfl rfl hX_c1 hX_c2 hLy_le
      hs_bounds hB3 hY_end hW_iff hY_left hY_right hτ
  -- Z >= c_Z > 0
  have hR_sub : R ⊆ Finset.Icc 1 K := by
    intro k hk
    rw [Finset.mem_Icc] at hk ⊢
    constructor
    · have h1 : (1 : ℝ) ≤ (k : ℝ) := le_trans (by linarith) (le_trans (Nat.le_ceil X) (by exact_mod_cast hk.1))
      exact_mod_cast h1
    · have h1 : (k : ℝ) ≤ (K : ℝ) := by
        have h2 : (k : ℝ) ≤ (1 + 1 / 4) * X := le_trans (by exact_mod_cast hk.2) (Nat.floor_le (by positivity))
        linarith
      exact_mod_cast h1
  have hR_card : X / 8 ≤ (R.card : ℝ) := by
    dsimp only [R]
    rw [Nat.card_Icc]
    have h1 : (⌈X⌉₊ : ℝ) < X + 1 := Nat.ceil_lt_add_one (le_of_lt hX_pos)
    have h2 : (1 + 1 / 4) * X - 1 < (⌊(1 + 1 / 4) * X⌋₊ : ℝ) := Nat.sub_one_lt_floor _
    have hle : ⌈X⌉₊ ≤ ⌊(1 + 1 / 4) * X⌋₊ + 1 := by
      have : (⌈X⌉₊ : ℝ) ≤ (⌊(1 + 1 / 4) * X⌋₊ : ℝ) + 1 := by linarith
      exact_mod_cast this
    rw [Nat.cast_sub hle, Nat.cast_add, Nat.cast_one]
    linarith
  have hZ_ge : c_Z ≤ Z := by
    have h1 : ∑ k ∈ R, ρ k ≤ Z :=
      Finset.sum_le_sum_of_subset_of_nonneg hR_sub (fun k _ _ => div_nonneg (norm_nonneg _) (by positivity))
    have h2 : ∑ k ∈ R, ((8 * c_Z) / X) ≤ ∑ k ∈ R, ρ k :=
      Finset.sum_le_sum fun k hk => (hcore_R k hk).1
    rw [Finset.sum_const, nsmul_eq_mul] at h2
    have h3 : c_Z ≤ (R.card : ℝ) * ((8 * c_Z) / X) := by
      calc c_Z = (X / 8) * ((8 * c_Z) / X) := by field_simp [ne_of_gt hX_pos]
        _ ≤ (R.card : ℝ) * ((8 * c_Z) / X) := mul_le_mul_of_nonneg_right hR_card (by positivity)
    linarith
  have hZ_pos : 0 < Z := lt_of_lt_of_le hcZ_pos hZ_ge
  -- Core condition for hmain
  have hR_ok : ∀ k ∈ R, 0 < ρ k ∧ |Complex.arg (e (β k - Θ k + Real.pi / 4))| ≤ ε := by
    intro k hk
    rcases hcore_R k hk with ⟨hρ_lo, hph⟩
    constructor
    · exact lt_of_lt_of_le (by positivity) hρ_lo
    · have h1 := abs_arg_e_le_two_mul_norm (x := β k - Θ k + Real.pi / 4)
      have h2 : ‖e (β k - Θ k + Real.pi / 4) - 1‖ = ‖e (β k) - e (Θ k - Real.pi / 4)‖ := by
        have hmul : e (Θ k - Real.pi / 4) * (e (β k - Θ k + Real.pi / 4) - 1) =
            e (β k) - e (Θ k - Real.pi / 4) := by
          rw [mul_sub, mul_one, ← e_add]; congr 2; ring
        rw [← hmul, norm_mul, norm_e, one_mul]
      rw [h2] at h1
      have h3 : ‖e (β k) - e (Θ k - Real.pi / 4)‖ ≤ ε / 4 := le_trans hph (min_le_left _ _)
      linarith
  -- Apply hmain to our counterexample!
  have hB_sm : ∀ order : ℕ, ContDiff ℝ order (B_ctr X K0) := fun order => B_ctr_smooth hX_pos order
  have ha_norm : ∀ n : ℕ, 1 ≤ n → ‖(1 : ℂ)‖ = 1 := fun _ _ => norm_one
  have ha_mul : ∀ m n : ℕ, 1 ≤ m → 1 ≤ n → (1 : ℂ) = (1 : ℂ) * (1 : ℂ) := fun _ _ _ _ => (mul_one 1).symm
  rcases hmain X (u_ctr X) (T_ctr X) h ε K (B_ctr X K0)
      hX_X0 (T_ctr_pos hX_pos) hh_pos hh_lt (le_of_lt hε_pos) hK_lo hK_hi
      hB_sm hs_bounds hB_deriv hY_end.1 hY_end.2 hW_iff
      τ hτ (fun _ => (1 : ℂ)) ha_norm ha_mul hZ_pos hR_ok with
    ⟨σ, S, hS_card, hinc⟩
  -- Bound the numerator of mis by splitting Icc 1 K into Regions A, B, C
  let t0 : ℝ := 1 / (20 * Real.log (K0 * Real.log X))
  have hlog_K0log_gt : 1 < Real.log (K0 * Real.log X) := by
    have h1 : Real.exp 1 < K0 * Real.log X := by linarith [Real.exp_one_lt_d9]
    rw [← Real.log_exp 1]; exact Real.log_lt_log (Real.exp_pos 1) h1
  have ht0_pos : 0 < t0 := by dsimp only [t0]; positivity
  have ht0_lt : t0 < 1 / 20 := by
    dsimp only [t0]; rw [div_lt_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 20)]; linarith
  let regC : Finset ℕ := (Finset.Icc 1 K).filter (fun k =>
    (118 / 100 : ℝ) * X < (k : ℝ) ∧ (k : ℝ) < (118 / 100 : ℝ) * X + X / (K0 * Real.log X))
  let regB : Finset ℕ := (Finset.Icc 1 K).filter (fun k =>
    2 * Real.pi * (k : ℝ) ∉ Set.Icc (u_ctr X + t0 * T_ctr X) (u_ctr X + (1 - t0) * T_ctr X))
  let regA : Finset ℕ := ((Finset.Icc 1 K) \ regC) \ regB
  -- Bound on Region C
  have hsum_C : ∑ k ∈ regC, ρ k * ‖(1 : ℂ) - e (β k)‖ ^ 2 ≤ 8 * C_ρ_C / (K0 * Real.log X) :=
    region_C_sum_bound_ctr hX_100 hK0_ge hlogX_100 (hXB1_spec X hX_B1) hs_bounds hY_end
  -- Bound on Region B
  have hsum_B : ∑ k ∈ regB, ρ k * ‖(1 : ℂ) - e (β k)‖ ^ 2 ≤ 4 * C_ρ_B / (K0 * Real.log X) :=
    region_B_sum_bound_ctr hX_100 hK0_ge hlogX_ge le_rfl rfl rfl (hXB1_spec X hX_B1)
      hLy_le hs_bounds hY_end hY_left hY_right
  -- Bound on Region A
  have hsum_A : ∑ k ∈ regA, ρ k * ‖(1 : ℂ) - e (β k)‖ ^ 2 ≤ 5 * C_ρ_A / (K0 * Real.log X) := by
    have hpt : ∀ k ∈ regA, ρ k * ‖(1 : ℂ) - e (β k)‖ ^ 2 ≤ C_ρ_A / (X * (K0 * Real.log X)) := by
      intro k hk
      have hk_in : k ∈ Finset.Icc 1 K := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hk).1).1
      have hk_notC : k ∉ regC := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hk).1).2
      have hk_notB : k ∉ regB := (Finset.mem_sdiff.mp hk).2
      have hy0_margin : u_ctr X + t0 * T_ctr X ≤ 2 * Real.pi * (k : ℝ) ∧
          2 * Real.pi * (k : ℝ) ≤ u_ctr X + (1 - t0) * T_ctr X := by
        by_contra hnot
        exact hk_notB (Finset.mem_filter.mpr ⟨hk_in, hnot⟩)
      have hk_outC : (k : ℝ) ≤ (118 / 100 : ℝ) * X ∨ (118 / 100 : ℝ) * X + X / (K0 * Real.log X) ≤ (k : ℝ) := by
        by_contra hnot
        push Not at hnot
        exact hk_notC (Finset.mem_filter.mpr ⟨hk_in, hnot⟩)
      exact region_A_k_bound_ctr hX_100 hK0_ge hlogX_ge le_rfl rfl
        (hXA1_spec X hX_A1) (hXA2_spec X hX_A2) hs_bounds hB3 hY_end hY_left hY_right hy0_margin hk_outC
    have hcard_A : (regA.card : ℝ) ≤ 5 * X := by
      have h1 : regA ⊆ Finset.Icc 1 K := Finset.Subset.trans (Finset.sdiff_subset) (Finset.sdiff_subset)
      have h2 : (regA.card : ℝ) ≤ ((Finset.Icc 1 K).card : ℝ) := by exact_mod_cast Finset.card_le_card h1
      rw [Nat.card_Icc] at h2
      have h3 : (K : ℝ) < 4 * X + 1 := Nat.ceil_lt_add_one (by positivity)
      have h4 : ((K + 1 - 1 : ℕ) : ℝ) = (K : ℝ) := by simp
      linarith
    calc ∑ k ∈ regA, ρ k * ‖(1 : ℂ) - e (β k)‖ ^ 2
        ≤ ∑ _k ∈ regA, (C_ρ_A / (X * (K0 * Real.log X))) := Finset.sum_le_sum hpt
      _ = (regA.card : ℝ) * (C_ρ_A / (X * (K0 * Real.log X))) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (5 * X) * (C_ρ_A / (X * (K0 * Real.log X))) :=
          mul_le_mul_of_nonneg_right hcard_A (by positivity)
      _ = 5 * C_ρ_A / (K0 * Real.log X) := by field_simp [ne_of_gt hX_pos]
  -- Combine A, B, C to bound mis and cost
  have hsum_tot : ∑ k ∈ Finset.Icc 1 K, ρ k * ‖(1 : ℂ) - e (β k)‖ ^ 2 ≤ C_num / (K0 * Real.log X) := by
    have hcov : Finset.Icc 1 K ⊆ regA ∪ (regB ∪ regC) := by
      intro k hk
      rw [Finset.mem_union, Finset.mem_union]
      by_cases hC : k ∈ regC
      · exact Or.inr (Or.inr hC)
      · by_cases hB : k ∈ regB
        · exact Or.inr (Or.inl hB)
        · exact Or.inl (Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hk, hC⟩, hB⟩)
    have hnn : ∀ k ∈ regA ∪ (regB ∪ regC), 0 ≤ ρ k * ‖(1 : ℂ) - e (β k)‖ ^ 2 :=
      fun k _ => mul_nonneg (div_nonneg (norm_nonneg _) (by positivity)) (sq_nonneg _)
    have h1 := Finset.sum_le_sum_of_subset_of_nonneg hcov (fun k hk _ => hnn k hk)
    have h2 : ∑ k ∈ regA ∪ (regB ∪ regC), ρ k * ‖(1 : ℂ) - e (β k)‖ ^ 2 ≤
        (∑ k ∈ regA, ρ k * ‖(1 : ℂ) - e (β k)‖ ^ 2) +
        (∑ k ∈ regB ∪ regC, ρ k * ‖(1 : ℂ) - e (β k)‖ ^ 2) := by
      have hiu := Finset.sum_union_inter (s₁ := regA) (s₂ := regB ∪ regC)
        (f := fun k => ρ k * ‖(1 : ℂ) - e (β k)‖ ^ 2)
      have hinter : 0 ≤ ∑ k ∈ regA ∩ (regB ∪ regC), ρ k * ‖(1 : ℂ) - e (β k)‖ ^ 2 :=
        Finset.sum_nonneg fun k _ => mul_nonneg (div_nonneg (norm_nonneg _) (by positivity)) (sq_nonneg _)
      linarith only [hiu, hinter]
    have h3 : ∑ k ∈ regB ∪ regC, ρ k * ‖(1 : ℂ) - e (β k)‖ ^ 2 ≤
        (∑ k ∈ regB, ρ k * ‖(1 : ℂ) - e (β k)‖ ^ 2) +
        (∑ k ∈ regC, ρ k * ‖(1 : ℂ) - e (β k)‖ ^ 2) := by
      have hiu := Finset.sum_union_inter (s₁ := regB) (s₂ := regC)
        (f := fun k => ρ k * ‖(1 : ℂ) - e (β k)‖ ^ 2)
      have hinter : 0 ≤ ∑ k ∈ regB ∩ regC, ρ k * ‖(1 : ℂ) - e (β k)‖ ^ 2 :=
        Finset.sum_nonneg fun k _ => mul_nonneg (div_nonneg (norm_nonneg _) (by positivity)) (sq_nonneg _)
      linarith only [hiu, hinter]
    dsimp only [C_num]
    linarith only [h1, h2, h3, hsum_A, hsum_B, hsum_C,
      show (5 * C_ρ_A + 4 * C_ρ_B + 8 * C_ρ_C) / (K0 * Real.log X) =
        5 * C_ρ_A / (K0 * Real.log X) + 4 * C_ρ_B / (K0 * Real.log X) + 8 * C_ρ_C / (K0 * Real.log X) by ring]
  have hS_small : (S.card : ℝ) ≤ X / 10000 := by
    have hmis_le : (∑ k ∈ Finset.Icc 1 K, ρ k * ‖(1 : ℂ) - e (β k)‖ ^ 2) / Z ≤
        (C_num / c_Z) / (K0 * Real.log X) := by
      calc (∑ k ∈ Finset.Icc 1 K, ρ k * ‖(1 : ℂ) - e (β k)‖ ^ 2) / Z
          ≤ (C_num / (K0 * Real.log X)) / c_Z := div_le_div₀ (by positivity) hsum_tot hcZ_pos hZ_ge
        _ = (C_num / c_Z) / (K0 * Real.log X) := by ring
    have hlog4 : 1 / (1 / 4 : ℝ) + Real.log X ≤ 2 * Real.log X := by linarith only [hlogX_100]
    have hcost_le : (1 / (1 / 4 : ℝ) + Real.log X) *
        ((∑ k ∈ Finset.Icc 1 K, ρ k * ‖(1 : ℂ) - e (β k)‖ ^ 2) / Z) * (1 / 4) * X / h ^ 2 ≤
        (C_num / (2 * c_Z)) * X / (K0 * h ^ 2) := by
      have h1 : (1 / (1 / 4 : ℝ) + Real.log X) *
          ((∑ k ∈ Finset.Icc 1 K, ρ k * ‖(1 : ℂ) - e (β k)‖ ^ 2) / Z) ≤
          (2 * Real.log X) * ((C_num / c_Z) / (K0 * Real.log X)) :=
        mul_le_mul hlog4 hmis_le
          (div_nonneg (Finset.sum_nonneg fun k _ => mul_nonneg (div_nonneg (norm_nonneg _) (by positivity)) (sq_nonneg _)) (le_of_lt hZ_pos))
          (by positivity)
      have h2 : (2 * Real.log X) * ((C_num / c_Z) / (K0 * Real.log X)) * (1 / 4) * X / h ^ 2 =
          (C_num / (2 * c_Z)) * X / (K0 * h ^ 2) := by
        have hlogne : Real.log X ≠ 0 := ne_of_gt hlogX_pos
        have hK0ne : K0 ≠ 0 := ne_of_gt hK0_pos
        have hcZne : c_Z ≠ 0 := ne_of_gt hcZ_pos
        have hhne : h ≠ 0 := ne_of_gt hh_pos
        field_simp; ring
      have h3 := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 (by norm_num : (0 : ℝ) ≤ 1 / 4)) (le_of_lt hX_pos))
        (sq_nonneg h)
      linarith only [h2, h3]
    have hCK0 : C * ((C_num / (2 * c_Z)) * X / (K0 * h ^ 2)) ≤ X / 10000 := by
      have hm : 10000 * C * (C_num / (2 * c_Z)) / h ^ 2 + 1 ≤ K0 :=
        le_max_right (100 : ℝ) (10000 * C * (C_num / (2 * c_Z)) / h ^ 2 + 1)
      have h1 : 10000 * C * (C_num / (2 * c_Z)) / h ^ 2 ≤ K0 := by linarith only [hm]
      have h2 : 10000 * C * (C_num / (2 * c_Z)) ≤ K0 * h ^ 2 :=
        (div_le_iff₀ (sq_pos_of_pos hh_pos)).mp h1
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 10000)]
      nlinarith only [h2, hX_pos]
    exact le_trans hS_card (le_trans (mul_le_mul_of_nonneg_left hcost_le (le_of_lt hC_pos)) hCK0)
  exact pigeonhole_contradiction_ctr hC_pos hh_pos hε_pos hCh hCε hX_100 hK0_ge hlogX_100 hX_10000K
    hLy_le hY_left hY_right hτ_left hτ_right (fun k hk => (hcore_R k hk).2) hS_small hinc

end Conjectures.Cuts.RefuteSI13V2
