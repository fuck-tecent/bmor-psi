import Conjectures.Goldbach.PcSphericalMeanSquare.PointwiseMain

namespace SphMS
noncomputable section
open Finset ArithmeticFunction
open KcOmegaVeryShortAsymptotic.Basic KcOmegaVeryShortAsymptotic.MinorArcs
open PCMom PCFourier PCDist
open scoped Classical

namespace PCSphere

theorem log_two_ge_half : (1 / 2 : ℝ) ≤ Real.log 2 := by
  have he1 : Real.exp 1 ≤ (2 : ℝ) ^ (2 : ℕ) := by linarith [Real.exp_one_lt_d9]
  have hlog4 : (1 : ℝ) ≤ Real.log ((2 : ℝ) ^ (2 : ℕ)) :=
    (Real.le_log_iff_exp_le (by norm_num)).mpr he1
  rw [Real.log_pow] at hlog4
  push_cast at hlog4
  linarith

theorem finset_euler_upper (b : ℕ) (N : ℤ) (hN : N ≠ 0) (heven : Even N) (s : Finset ℕ) :
    ∏ p ∈ s, (1 + euler_term b N p) ≤ 2 * S_sing N := by
  let P_odd := N.natAbs.primeFactors.filter (fun p => 2 < p)
  let g_up : ℕ → ℝ := fun p =>
    if p = 2 then 2 else if p ∈ P_odd then (p : ℝ) / ((p : ℝ) - 1) else 1
  have hpt : ∀ p ∈ s, 1 + euler_term b N p ≤ g_up p := by
    intro p _
    dsimp only [g_up]
    by_cases hp2 : p = 2
    · subst p
      unfold euler_term
      split_ifs <;> norm_num <;> contradiction
    · rw [ite_eq_right_iff.mpr fun h => (hp2 h).elim]
      by_cases hpo : p ∈ P_odd
      · rw [ite_eq_left_iff.mpr fun h => (h hpo).elim]
        obtain ⟨hpf, hp_gt2⟩ := mem_filter.mp hpo
        have hp_gt2_r : (2 : ℝ) < (p : ℝ) := by exact_mod_cast hp_gt2
        have h1_le : (1 : ℝ) ≤ (p : ℝ) / ((p : ℝ) - 1) := by
          rw [one_le_div (by linarith)]; linarith
        have hdvd_N : (p : ℤ) ∣ N :=
          Int.natCast_dvd.mpr (Nat.dvd_of_mem_primeFactors hpf)
        unfold euler_term
        by_cases hpb : Nat.Prime p ∧ ¬ p ∣ b
        · rw [ite_eq_left_iff.mpr fun h => (h hpb).elim,
              ite_eq_left_iff.mpr fun h => (h hdvd_N).elim]
          have hne1 : (p : ℝ) - 1 ≠ 0 := by linarith
          apply le_of_eq
          field_simp
          <;> ring
        · rw [ite_eq_right_iff.mpr fun h => (hpb h).elim]
          linarith
      · rw [ite_eq_right_iff.mpr fun h => (hpo h).elim]
        unfold euler_term
        by_cases hpb : Nat.Prime p ∧ ¬ p ∣ b
        · rw [ite_eq_left_iff.mpr fun h => (h hpb).elim]
          have hndvd : ¬ ((p : ℤ) ∣ N) := by
            intro hdvd
            have hnat : p ∣ N.natAbs := Int.natCast_dvd.mp hdvd
            have hp_gt2 : 2 < p := lt_of_le_of_ne hpb.1.two_le (Ne.symm hp2)
            exact hpo (mem_filter.mpr ⟨Nat.mem_primeFactors.mpr
              ⟨hpb.1, hnat, Int.natAbs_ne_zero.mpr hN⟩, hp_gt2⟩)
          rw [ite_eq_right_iff.mpr fun h => (hndvd h).elim]
          have hnn : 0 ≤ (1 : ℝ) / ((p : ℝ) - 1) ^ 2 := by positivity
          rw [zero_sub, neg_div]
          linarith
        · rw [ite_eq_right_iff.mpr fun h => (hpb h).elim]
          norm_num
  have hle1 : ∏ p ∈ s, (1 + euler_term b N p) ≤ ∏ p ∈ s, g_up p :=
    prod_le_prod₀ (fun p _ => (euler_factor_ge b N heven p).1.le) hpt
  have hle2 : ∏ p ∈ s, g_up p ≤ 2 * ∏ p ∈ s.erase 2,
      (if p ∈ P_odd then (p : ℝ) / ((p : ℝ) - 1) else 1) := by
    have her_eq : ∏ p ∈ s.erase 2, g_up p =
        ∏ p ∈ s.erase 2, (if p ∈ P_odd then (p : ℝ) / ((p : ℝ) - 1) else 1) := by
      refine prod_congr rfl fun p hp => ?_
      dsimp only [g_up]
      exact ite_eq_right_iff.mpr fun h2 => ((mem_erase.mp hp).1 h2).elim
    have her_nn : 0 ≤ ∏ p ∈ s.erase 2, (if p ∈ P_odd then (p : ℝ) / ((p : ℝ) - 1) else 1) := by
      refine prod_nonneg fun p _ => ?_
      split_ifs with hpo
      · have hp2 : (2 : ℝ) < (p : ℝ) := by exact_mod_cast (mem_filter.mp hpo).2
        exact div_nonneg (by linarith) (by linarith)
      · norm_num
    by_cases h2s : 2 ∈ s
    · rw [← mul_prod_erase s g_up h2s, her_eq]
      have hg2 : g_up 2 = 2 := by dsimp only [g_up]; simp
      rw [hg2]
    · rw [erase_eq_of_notMem h2s] at her_eq her_nn ⊢
      rw [her_eq]
      linarith
  have hle3 : ∏ p ∈ s.erase 2, (if p ∈ P_odd then (p : ℝ) / ((p : ℝ) - 1) else 1) ≤ S_sing N := by
    rw [← prod_filter]
    unfold S_sing
    rw [ite_eq_right_iff.mpr fun h => (hN h).elim]
    refine prod_le_prod_of_subset_of_one_le₀
      (fun p hp => (mem_filter.mp hp).2) ?_ (fun p hp _ => ?_)
    · intro p hp
      have hp2 : (2 : ℝ) < p := by exact_mod_cast (mem_filter.mp (mem_filter.mp hp).2).2
      exact div_nonneg (by linarith) (by linarith)
    have hp2 : (2 : ℝ) < (p : ℝ) := by exact_mod_cast (mem_filter.mp hp).2
    rw [one_le_div (by linarith)]
    linarith
  exact hle1.trans (hle2.trans (mul_le_mul_of_nonneg_left hle3 (by norm_num)))

theorem sing_of_upper_le {b dstep K h : ℕ} {hpos : 0 < h}
    {σ : Fin h → ℤ} {ℓ r : Fin h → ℕ} {eps : ℤ}
    (hc : PCDist.Cases b dstep K) (hh : 2 ≤ h)
    (hs : ∀ j, σ j = 1 ∨ σ j = -1) (hr : ∀ j, r j ≤ K)
    (hl : ∀ j, PCDist.Caps b dstep K (ℓ j))
    (hN : N_of b dstep σ ℓ r eps ≠ 0) :
    0 ≤ sing_of b dstep hpos σ ℓ r eps ∧
      sing_of b dstep hpos σ ℓ r eps ≤
        2160 * (b : ℝ) ^ 2 * (Real.log ((b ^ h : ℕ) : ℝ)) ^ 2 := by
  have hb : 100 ≤ b := PCDist.base_large hc
  let X := b ^ h
  have hX10 : 10 ≤ X := by
    calc
      10 ≤ 100 ^ 2 := by decide
      _ ≤ b ^ 2 := Nat.pow_le_pow_left hb 2
      _ ≤ b ^ h := Nat.pow_le_pow_right (by omega) hh
  unfold sing_of
  dsimp only
  split_ifs with hadm
  · obtain ⟨_, heven, hρ_pos⟩ := hadm
    rw [sing_tprod_eq]
    let j₀ : Fin h := ⟨0, hpos⟩
    let N := N_of b dstep σ ℓ r eps
    have hI0_def : Icc (Int.toNat (max 0 ((b : ℤ) - 1 + σ j₀ * ((dstep * (ℓ j₀ + r j₀) : ℕ) : ℤ) - (b : ℤ) + 1)))
        (Int.toNat (min ((b : ℤ) - 1) ((b : ℤ) - 1 + σ j₀ * ((dstep * (ℓ j₀ + r j₀) : ℕ) : ℤ)))) =
        I_set b dstep σ ℓ r j₀ := rfl
    rw [hI0_def] at hρ_pos ⊢
    let I₀ := I_set b dstep σ ℓ r j₀
    let ρ : ℝ := ((I₀.filter (fun u => Nat.Coprime u b ∧
      Int.gcd (N + eps * (u : ℤ)) (b : ℤ) = 1)).card : ℝ) / (I₀.card : ℝ)
    change 0 ≤ ρ * ((b : ℝ) / (Nat.totient b : ℝ)) ^ 2 * (∏' p : ℕ, (1 + euler_term b N p)) ∧
      ρ * ((b : ℝ) / (Nat.totient b : ℝ)) ^ 2 * (∏' p : ℕ, (1 + euler_term b N p)) ≤ _
    have hρ_le1 : ρ ≤ 1 :=
      div_le_one_of_le₀ (by exact_mod_cast card_le_card (filter_subset _ I₀)) (Nat.cast_nonneg _)
    have hρ_nn : 0 ≤ ρ := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    have htot_pos : (1 : ℝ) ≤ (Nat.totient b : ℝ) := by
      exact_mod_cast Nat.totient_pos.mpr (by omega)
    have hbtot_le : ((b : ℝ) / (Nat.totient b : ℝ)) ^ 2 ≤ (b : ℝ) ^ 2 := by
      have h1 : (b : ℝ) / (Nat.totient b : ℝ) ≤ (b : ℝ) :=
        div_le_self (Nat.cast_nonneg b) htot_pos
      exact pow_le_pow_left₀ (div_nonneg (Nat.cast_nonneg b) (Nat.cast_nonneg _)) h1 2
    have hprod_nn : 0 ≤ ∏' p : ℕ, (1 + euler_term b N p) :=
      le_trans (by norm_num) (euler_tprod_ge_half b N hN heven)
    have hprod_le : (∏' p : ℕ, (1 + euler_term b N p)) ≤ 2 * S_sing N :=
      le_of_tendsto (euler_multipliable b N hN).hasProd
        (Filter.Eventually.of_forall (finset_euler_upper b N hN heven))
    have hS_le : S_sing N ≤ 120 * (PCFourier.logs X) ^ 2 :=
      S_sing_le_logs_sq hX10 hN (N_of_natAbs_le hc hs hr hl)
    have hlogs_eq : (PCFourier.logs X) ^ 2 = 9 * (Real.log (X : ℝ)) ^ 2 := by
      unfold PCFourier.logs; ring
    refine ⟨mul_nonneg (mul_nonneg hρ_nn (sq_nonneg _)) hprod_nn, ?_⟩
    have hm1 : ρ * ((b : ℝ) / (Nat.totient b : ℝ)) ^ 2 ≤ (b : ℝ) ^ 2 :=
      (mul_le_mul hρ_le1 hbtot_le (sq_nonneg _) zero_le_one).trans_eq (one_mul _)
    calc
      ρ * ((b : ℝ) / (Nat.totient b : ℝ)) ^ 2 * (∏' p : ℕ, (1 + euler_term b N p))
        ≤ (b : ℝ) ^ 2 * (2 * (120 * (PCFourier.logs X) ^ 2)) :=
          mul_le_mul hm1 (hprod_le.trans (mul_le_mul_of_nonneg_left hS_le (by norm_num)))
            hprod_nn (sq_nonneg _)
      _ = 2160 * (b : ℝ) ^ 2 * (Real.log ((b ^ h : ℕ) : ℝ)) ^ 2 := by
          dsimp only [X] at hlogs_eq; rw [hlogs_eq]; ring
  · exact ⟨le_rfl, by positivity⟩

theorem geom_poly_le_exp_sqrt {b h M : ℕ} (hb : 100 ≤ b) (hh : 1000 ≤ h)
    (hh_b : Nat.ceil (Real.log (b : ℝ)) ≤ h) (hM : 1 ≤ M) :
    let L := Real.log ((b ^ h : ℕ) : ℝ)
    let α := Real.log 2 / (2 * (M : ℝ))
    1 ≤ L ∧
    Real.sqrt L ≤ (h : ℝ) ∧
    (1 / 2 : ℝ) ^ (h / M) ≤ 2 * Real.exp (-(2 * α) * (h : ℝ)) ∧
    L ^ 4 * (1 / 2 : ℝ) ^ (h / M) ≤
      (48 * (Real.log (b : ℝ)) ^ 4 / (α ^ 4)) * Real.exp (-α * Real.sqrt L) := by
  intro L α
  have hlog2_pos : 0 < Real.log 2 := lt_of_lt_of_le (by norm_num) log_two_ge_half
  have hα_pos : 0 < α := by dsimp only [α]; positivity
  have hlogb_ge1 : 1 ≤ Real.log (b : ℝ) := by
    have he1 : Real.exp 1 ≤ (b : ℝ) := by
      have h1 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
      have h2 : (100 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
      linarith
    exact (Real.le_log_iff_exp_le (by positivity)).mpr he1
  have hL_eq : L = (h : ℝ) * Real.log (b : ℝ) := by
    dsimp only [L]; rw [Nat.cast_pow, Real.log_pow]
  have hh_ge1 : (1 : ℝ) ≤ (h : ℝ) := by exact_mod_cast (show 1 ≤ h by omega)
  have hL_ge1 : 1 ≤ L := by rw [hL_eq]; nlinarith
  have hlogb_le_h : Real.log (b : ℝ) ≤ (h : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast hh_b)
  have hsqrt_le : Real.sqrt L ≤ (h : ℝ) := by
    have hL_sq : L ≤ (h : ℝ) ^ 2 := by rw [hL_eq]; nlinarith
    calc
      Real.sqrt L ≤ Real.sqrt ((h : ℝ) ^ 2) := Real.sqrt_le_sqrt hL_sq
      _ = (h : ℝ) := Real.sqrt_sq (by linarith)
  have hpow_half : (1 / 2 : ℝ) ^ (h / M) ≤ 2 * Real.exp (-(2 * α) * (h : ℝ)) := by
    have hdiv_lt : h < M * (h / M + 1) := by
      have h1 := Nat.lt_div_mul_add (a := h) (by omega : 0 < M)
      nlinarith
    have hdiv_r : (h : ℝ) / (M : ℝ) - 1 ≤ ((h / M : ℕ) : ℝ) := by
      have hc : (h : ℝ) < (M : ℝ) * (((h / M : ℕ) : ℝ) + 1) := by
        have h2 : (h : ℝ) < ((M * (h / M + 1) : ℕ) : ℝ) := by exact_mod_cast hdiv_lt
        push_cast at h2; exact h2
      rw [div_sub_one (by positivity), div_le_iff₀ (by positivity)]
      linarith
    have hhalf_eq : (1 / 2 : ℝ) ^ (h / M) = Real.exp (-Real.log 2 * ((h / M : ℕ) : ℝ)) := by
      have h1 : (1 / 2 : ℝ) = Real.exp (-Real.log 2) := by
        rw [Real.exp_neg, Real.exp_log (by norm_num), one_div]
      rw [h1, ← Real.exp_nat_mul]
      congr 1; ring
    rw [hhalf_eq]
    have h2_eq : (2 : ℝ) = Real.exp (Real.log 2) := (Real.exp_log (by norm_num)).symm
    have hrhs : 2 * Real.exp (-(2 * α) * (h : ℝ)) =
        Real.exp (-Real.log 2 * ((h : ℝ) / (M : ℝ) - 1)) := by
      conv_lhs => lhs; rw [h2_eq]
      rw [← Real.exp_add]
      congr 1
      dsimp only [α]
      have hM_ne : (M : ℝ) ≠ 0 := by positivity
      field_simp
      ring
    rw [hrhs]
    apply Real.exp_le_exp.mpr
    nlinarith
  have hL4_le : L ^ 4 * (1 / 2 : ℝ) ^ (h / M) ≤
      (48 * (Real.log (b : ℝ)) ^ 4 / (α ^ 4)) * Real.exp (-α * Real.sqrt L) := by
    have hexp4 := Real.pow_div_factorial_le_exp (α * (h : ℝ)) (by positivity) 4
    have hfac4 : (Nat.factorial 4 : ℝ) = 24 := by norm_num [Nat.factorial]
    rw [hfac4, div_le_iff₀ (by norm_num : (0 : ℝ) < 24), mul_pow] at hexp4
    have h4_bound : (h : ℝ) ^ 4 ≤ (24 / (α ^ 4)) * Real.exp (α * (h : ℝ)) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      linarith
    have hL4_eq : L ^ 4 = (Real.log (b : ℝ)) ^ 4 * (h : ℝ) ^ 4 := by
      rw [hL_eq]; ring
    calc
      L ^ 4 * (1 / 2 : ℝ) ^ (h / M)
        ≤ ((Real.log (b : ℝ)) ^ 4 * ((24 / (α ^ 4)) * Real.exp (α * (h : ℝ)))) *
            (2 * Real.exp (-(2 * α) * (h : ℝ))) := by
          rw [hL4_eq]
          exact mul_le_mul
            (mul_le_mul_of_nonneg_left h4_bound (by positivity))
            hpow_half (by positivity) (by positivity)
      _ = (48 * (Real.log (b : ℝ)) ^ 4 / (α ^ 4)) *
            (Real.exp (α * (h : ℝ)) * Real.exp (-(2 * α) * (h : ℝ))) := by ring
      _ = (48 * (Real.log (b : ℝ)) ^ 4 / (α ^ 4)) * Real.exp (-α * (h : ℝ)) := by
          rw [← Real.exp_add]
          congr 2; ring
      _ ≤ (48 * (Real.log (b : ℝ)) ^ 4 / (α ^ 4)) * Real.exp (-α * Real.sqrt L) := by
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
          nlinarith
  exact ⟨hL_ge1, hsqrt_le, hpow_half, hL4_le⟩

def join_hl (h k_low : ℕ) (x_low : Fin k_low → ℕ) (x_hi : Fin (h - k_low) → ℕ) : Fin h → ℕ :=
  fun j => if hj : j.1 < k_low then x_low ⟨j.1, hj⟩ else x_hi ⟨j.1 - k_low, by omega⟩

theorem valD_join_hl (b : ℕ) {h k_low : ℕ} (hle : k_low ≤ h)
    (x_low : Fin k_low → ℕ) (x_hi : Fin (h - k_low) → ℕ) :
    valD b (join_hl h k_low x_low x_hi) =
      valD b x_hi * b ^ k_low + valD b x_low := by
  unfold valD
  rw [← sum_filter_add_sum_filter_not univ (fun j : Fin h => j.1 < k_low)]
  have h1 : ∑ j ∈ univ.filter (fun j : Fin h => j.1 < k_low),
      join_hl h k_low x_low x_hi j * b ^ (j : ℕ) =
      ∑ i : Fin k_low, x_low i * b ^ (i : ℕ) := by
    symm
    refine sum_bij (fun i _ => (⟨i.1, lt_of_lt_of_le i.2 hle⟩ : Fin h)) ?_ ?_ ?_ ?_
    · intro i _
      exact mem_filter.mpr ⟨mem_univ _, i.2⟩
    · intro i₁ _ i₂ _ heq
      exact Fin.ext (congrArg (@Fin.val h) heq)
    · intro j hj
      have hlt := (mem_filter.mp hj).2
      exact ⟨⟨j.1, hlt⟩, mem_univ _, Fin.ext rfl⟩
    · intro i _
      unfold join_hl
      dsimp only
      rw [dite_eq_left_of_eq_true (eq_true i.2)]
  have h2 : ∑ j ∈ univ.filter (fun j : Fin h => ¬ j.1 < k_low),
      join_hl h k_low x_low x_hi j * b ^ (j : ℕ) =
      (∑ k : Fin (h - k_low), x_hi k * b ^ (k : ℕ)) * b ^ k_low := by
    rw [sum_mul]
    symm
    refine sum_bij (fun k _ => (⟨k_low + k.1, by omega⟩ : Fin h)) ?_ ?_ ?_ ?_
    · intro k _
      exact mem_filter.mpr ⟨mem_univ _, by dsimp only; omega⟩
    · intro k₁ _ k₂ _ heq
      have hv : k_low + k₁.1 = k_low + k₂.1 := congrArg Fin.val heq
      exact Fin.ext (by omega)
    · intro j hj
      have hnlt := (mem_filter.mp hj).2
      exact ⟨⟨j.1 - k_low, by omega⟩, mem_univ _, Fin.ext (by dsimp only; omega)⟩
    · intro k _
      unfold join_hl
      dsimp only
      have hnlt : ¬ (k_low + k.1 < k_low) := by omega
      rw [dite_eq_right_of_eq_false (eq_false hnlt)]
      have hk_eq : (⟨k_low + k.1 - k_low, by omega⟩ : Fin (h - k_low)) = k :=
        Fin.ext (Nat.add_sub_cancel_left k_low k.1)
      rw [hk_eq, pow_add]
      ring
  rw [h1, h2, add_comm]

set_option maxHeartbeats 10000000 in
theorem box_split_high_low {b dstep K h : ℕ} {σ : Fin h → ℤ} {ℓ r : Fin h → ℕ} {eps : ℤ} (hh : 1000 ≤ h)
    (hc : PCDist.Cases b dstep K) (hs : ∀ j : Fin h, σ j = 1 ∨ σ j = -1)
    (hr : ∀ j : Fin h, r j ≤ K) (hl : ∀ j : Fin h, PCDist.Caps b dstep K (ℓ j))
    (he : eps = -1 ∨ eps = 1) :
    let k_low := h_low h
    let m_hi := h - k_low
    let k_Z := Nat.ceil ((985 : ℝ) * (h : ℝ) / 1000)
    let d_Z := k_Z - k_low
    let B_low := Fintype.piFinset (fun j : Fin k_low =>
      I_set b dstep σ ℓ r ⟨j.1, lt_of_lt_of_le j.2 (Nat.div_le_of_le_mul (by linarith))⟩)
    let B_hi := Fintype.piFinset (fun k : Fin m_hi =>
      I_set b dstep σ ℓ r ⟨k_low + k.1, by omega⟩)
    let y_hi : (Fin m_hi → ℕ) → (Fin m_hi → ℕ) := fun x_hi k =>
      let idx : Fin h := ⟨k_low + k.1, by omega⟩
      y_dual b (dstep * (ℓ idx + r idx)) eps (σ idx) (x_hi k)
    let y_low : (Fin k_low → ℕ) → (Fin k_low → ℕ) := fun x_low i =>
      let idx : Fin h := ⟨i.1, lt_of_lt_of_le i.2 (Nat.div_le_of_le_mul (by linarith))⟩
      y_dual b (dstep * (ℓ idx + r idx)) eps (σ idx) (x_low i)
    let good_hi : (Fin m_hi → ℕ) → Prop := fun x_hi =>
      b ^ d_Z ≤ valD b x_hi ∧ b ^ d_Z ≤ valD b (y_hi x_hi)
    0 < B_low.card ∧
    0 < B_hi.card ∧
    (∀ g : (Fin h → ℕ) → ℝ,
      (((box_of b dstep σ ℓ r).card : ℝ)⁻¹) * ∑ x ∈ box_of b dstep σ ℓ r, g x =
        ((B_hi.card : ℝ)⁻¹) * ∑ x_hi ∈ B_hi,
          ((B_low.card : ℝ)⁻¹) * ∑ x_low ∈ B_low, g (join_hl h k_low x_low x_hi)) ∧
    (∀ x_hi ∈ B_hi, ∀ x_low ∈ B_low,
      let x := join_hl h k_low x_low x_hi
      x ∈ box_of b dstep σ ℓ r ∧
      valD b x = valD b x_hi * Y_cut b h + valD b x_low ∧
      valD b x_low < Y_cut b h ∧
      (N_of b dstep σ ℓ r eps + eps * (valD b x : ℤ)).natAbs =
        valD b (y_hi x_hi) * Y_cut b h + valD b (y_low x_low) ∧
      valD b (y_low x_low) < Y_cut b h ∧
      valD b x_hi * Y_cut b h < b ^ h ∧
      valD b (y_hi x_hi) * Y_cut b h < b ^ h ∧
      (good_hi x_hi →
        Z_cut b h ≤ valD b x_hi * Y_cut b h ∧
        Z_cut b h ≤ valD b (y_hi x_hi) * Y_cut b h ∧
        Z_cut b h ≤ valD b x ∧ valD b x < b ^ h ∧
        Z_cut b h ≤ (N_of b dstep σ ℓ r eps + eps * (valD b x : ℤ)).natAbs ∧
        (N_of b dstep σ ℓ r eps + eps * (valD b x : ℤ)).natAbs < b ^ h) ∧
      (¬ good_hi x_hi →
        valD b x < Z_cut b h ∨
        (N_of b dstep σ ℓ r eps + eps * (valD b x : ℤ)).natAbs < Z_cut b h)) ∧
    (((B_hi.filter (fun x_hi => ¬ good_hi x_hi)).card : ℝ) ≤
      2 * (B_hi.card : ℝ) * (1 / 2 : ℝ) ^ (h / 100)) := by
  intro k_low m_hi k_Z d_Z B_low B_hi y_hi y_low good_hi
  have hb : 100 ≤ b := PCDist.base_large hc
  obtain ⟨hk_low1, hlt_Z, hle_h, _, hd100⟩ := cut_exponents_spec hh
  have hk_le_h : k_low ≤ h := hlt_Z.le.trans hle_h
  have hI_card2 : ∀ j : Fin h, 2 ≤ (I_set b dstep σ ℓ r j).card := fun j => by
    rw [(I_set_eq (hs j) (m_len_bounds hc (hr j) (hl j)).2.1).2.2]
    exact (m_len_bounds hc (hr j) (hl j)).2.2.1
  have hBlow_pos : 0 < B_low.card := by
    dsimp only [B_low]
    rw [Fintype.card_piFinset]
    exact prod_pos fun i _ => lt_of_lt_of_le (by decide : 0 < 2) (hI_card2 _)
  have hBhi_pos : 0 < B_hi.card := by
    dsimp only [B_hi]
    rw [Fintype.card_piFinset]
    exact prod_pos fun k _ => lt_of_lt_of_le (by decide : 0 < 2) (hI_card2 _)
  have hjoin_mem : ∀ x_hi ∈ B_hi, ∀ x_low ∈ B_low,
      join_hl h k_low x_low x_hi ∈ box_of b dstep σ ℓ r := by
    intro x_hi hx_hi x_low hx_low
    refine Fintype.mem_piFinset.mpr fun j => ?_
    unfold join_hl
    by_cases hj : j.1 < k_low
    · rw [dite_eq_left_of_eq_true (eq_true hj)]
      exact Fintype.mem_piFinset.mp hx_low ⟨j.1, hj⟩
    · rw [dite_eq_right_of_eq_false (eq_false hj)]
      have hk := Fintype.mem_piFinset.mp hx_hi ⟨j.1 - k_low, by omega⟩
      have hidx : (⟨k_low + (j.1 - k_low), by omega⟩ : Fin h) = j :=
        Fin.ext (Nat.add_sub_of_le (Nat.le_of_not_lt hj))
      rwa [hidx] at hk
  have hcard_box : (box_of b dstep σ ℓ r).card = B_low.card * B_hi.card := by
    unfold box_of
    dsimp only [B_low, B_hi]
    rw [Fintype.card_piFinset, Fintype.card_piFinset, Fintype.card_piFinset,
        ← prod_filter_mul_prod_filter_not univ (fun j : Fin h => j.1 < k_low)]
    congr 1
    · symm
      refine prod_bij (fun i _ => (⟨i.1, lt_of_lt_of_le i.2 hk_le_h⟩ : Fin h)) ?_ ?_ ?_ ?_
      · intro i _; exact mem_filter.mpr ⟨mem_univ _, i.2⟩
      · intro i₁ _ i₂ _ heq; exact Fin.ext (congrArg (@Fin.val h) heq)
      · intro j hj; exact ⟨⟨j.1, (mem_filter.mp hj).2⟩, mem_univ _, Fin.ext rfl⟩
      · intro i _; rfl
    · symm
      refine prod_bij (fun k _ => (⟨k_low + k.1, by omega⟩ : Fin h)) ?_ ?_ ?_ ?_
      · intro k _; exact mem_filter.mpr ⟨mem_univ _, by dsimp only; omega⟩
      · intro k₁ _ k₂ _ heq
        have hv : k_low + k₁.1 = k_low + k₂.1 := congrArg Fin.val heq
        exact Fin.ext (by omega)
      · intro j hj
        have hnlt := (mem_filter.mp hj).2
        exact ⟨⟨j.1 - k_low, by omega⟩, mem_univ _, Fin.ext (by dsimp only; omega)⟩
      · intro k _; rfl
  have havg_split : ∀ g : (Fin h → ℕ) → ℝ,
      (((box_of b dstep σ ℓ r).card : ℝ)⁻¹) * ∑ x ∈ box_of b dstep σ ℓ r, g x =
        ((B_hi.card : ℝ)⁻¹) * ∑ x_hi ∈ B_hi,
          ((B_low.card : ℝ)⁻¹) * ∑ x_low ∈ B_low, g (join_hl h k_low x_low x_hi) := by
    intro g
    have hc_r : ((box_of b dstep σ ℓ r).card : ℝ) = (B_hi.card : ℝ) * (B_low.card : ℝ) := by
      rw [hcard_box, Nat.cast_mul, mul_comm]
    rw [hc_r, mul_inv_rev, mul_comm (B_low.card : ℝ)⁻¹, mul_assoc, ← mul_sum]
    refine congrArg ((B_hi.card : ℝ)⁻¹ * ·) ?_
    refine congrArg ((B_low.card : ℝ)⁻¹ * ·) ?_
    rw [← sum_product']
    symm
    refine sum_bij (fun p _ => join_hl h k_low p.2 p.1) ?_ ?_ ?_ ?_
    · rintro ⟨x_hi, x_low⟩ hp
      obtain ⟨h1, h2⟩ := mem_product.mp hp
      exact hjoin_mem x_hi h1 x_low h2
    · rintro ⟨xh₁, xl₁⟩ _ ⟨xh₂, xl₂⟩ _ heq
      have hxl : xl₁ = xl₂ := funext fun i => by
        have h0 := congrFun heq ⟨i.1, lt_of_lt_of_le i.2 hk_le_h⟩
        unfold join_hl at h0
        dsimp only at h0
        simpa only [dif_pos i.2] using h0
      have hxh : xh₁ = xh₂ := funext fun k => by
        have h0 := congrFun heq ⟨k_low + k.1, by omega⟩
        unfold join_hl at h0
        dsimp only at h0
        have hnlt : ¬ (k_low + k.1 < k_low) := by omega
        simp only [dif_neg hnlt] at h0
        have hk_eq : (⟨k_low + k.1 - k_low, by omega⟩ : Fin m_hi) = k :=
          Fin.ext (Nat.add_sub_cancel_left k_low k.1)
        simpa only [hk_eq] using h0
      exact Prod.ext hxh hxl
    · intro x hx
      let xl : Fin k_low → ℕ := fun i => x ⟨i.1, lt_of_lt_of_le i.2 hk_le_h⟩
      let xh : Fin m_hi → ℕ := fun k => x ⟨k_low + k.1, by omega⟩
      have hxl_m : xl ∈ B_low := Fintype.mem_piFinset.mpr fun i =>
        Fintype.mem_piFinset.mp hx ⟨i.1, lt_of_lt_of_le i.2 hk_le_h⟩
      have hxh_m : xh ∈ B_hi := Fintype.mem_piFinset.mpr fun k =>
        Fintype.mem_piFinset.mp hx ⟨k_low + k.1, by omega⟩
      refine ⟨(xh, xl), mem_product.mpr ⟨hxh_m, hxl_m⟩, funext fun j => ?_⟩
      unfold join_hl
      by_cases hj : j.1 < k_low
      · rw [dite_eq_left_of_eq_true (eq_true hj)]
      · rw [dite_eq_right_of_eq_false (eq_false hj)]
        exact congrArg x (Fin.ext (Nat.add_sub_of_le (Nat.le_of_not_lt hj)))
    · rintro ⟨_, _⟩ _; rfl
  have hcell_props : ∀ x_hi ∈ B_hi, ∀ x_low ∈ B_low,
      let x := join_hl h k_low x_low x_hi
      x ∈ box_of b dstep σ ℓ r ∧
      valD b x = valD b x_hi * Y_cut b h + valD b x_low ∧
      valD b x_low < Y_cut b h ∧
      (N_of b dstep σ ℓ r eps + eps * (valD b x : ℤ)).natAbs =
        valD b (y_hi x_hi) * Y_cut b h + valD b (y_low x_low) ∧
      valD b (y_low x_low) < Y_cut b h ∧
      valD b x_hi * Y_cut b h < b ^ h ∧
      valD b (y_hi x_hi) * Y_cut b h < b ^ h ∧
      (good_hi x_hi →
        Z_cut b h ≤ valD b x_hi * Y_cut b h ∧
        Z_cut b h ≤ valD b (y_hi x_hi) * Y_cut b h ∧
        Z_cut b h ≤ valD b x ∧ valD b x < b ^ h ∧
        Z_cut b h ≤ (N_of b dstep σ ℓ r eps + eps * (valD b x : ℤ)).natAbs ∧
        (N_of b dstep σ ℓ r eps + eps * (valD b x : ℤ)).natAbs < b ^ h) ∧
      (¬ good_hi x_hi →
        valD b x < Z_cut b h ∨
        (N_of b dstep σ ℓ r eps + eps * (valD b x : ℤ)).natAbs < Z_cut b h) := by
    intro x_hi hx_hi x_low hx_low x
    have hx_mem : x ∈ box_of b dstep σ ℓ r := hjoin_mem x_hi hx_hi x_low hx_low
    have hvx_eq : valD b x = valD b x_hi * Y_cut b h + valD b x_low :=
      valD_join_hl b hk_le_h x_low x_hi
    have hx_lt_b : ∀ j : Fin h, x j < b := fun j => by
      have hj := Fintype.mem_piFinset.mp hx_mem j
      have hd := (m_len_bounds hc (hr j) (hl j)).2.1
      obtain ⟨_, hhi_eq, _⟩ := I_set_eq (hs j) hd
      have hle_hi := (mem_Icc.mp hj).2
      rw [hhi_eq] at hle_hi
      split_ifs at hle_hi <;> omega
    have hxl_lt : valD b x_low < Y_cut b h := by
      unfold Y_cut
      refine valD_lt b x_low fun i => ?_
      have h0 := hx_lt_b ⟨i.1, lt_of_lt_of_le i.2 hk_le_h⟩
      dsimp only [x] at h0
      unfold join_hl at h0
      dsimp only at h0
      rwa [dite_eq_left_of_eq_true (eq_true i.2)] at h0
    let z : Fin h → ℕ := fun j => x_map b (σ j) (x j)
    have hz_spec : ∀ j : Fin h,
        z j < m_len b dstep (ℓ j) (r j) ∧ x_map b (σ j) (z j) = x j := fun j => by
      have hj := Fintype.mem_piFinset.mp hx_mem j
      have hd := (m_len_bounds hc (hr j) (hl j)).2.1
      obtain ⟨hlo_eq, hhi_eq, _⟩ := I_set_eq (hs j) hd
      have hcc := mem_Icc.mp hj
      rw [hlo_eq, hhi_eq] at hcc
      exact x_map_inv (hs j) hd hcc.1 hcc.2
    have hx_z : (fun j => x_map b (σ j) (z j)) = x := funext fun j => (hz_spec j).2
    let y_full : Fin h → ℕ := fun j =>
      y_map b eps (σ j) (m_len b dstep (ℓ j) (r j) - 1 - z j)
    obtain ⟨hvx_lt, hvy_lt, hvy_z⟩ := valD_y_eq hc hs hr hl he z (fun j => (hz_spec j).1)
    rw [hx_z] at hvx_lt hvy_z
    have hy_natAbs : (N_of b dstep σ ℓ r eps + eps * (valD b x : ℤ)).natAbs = valD b y_full := by
      rw [← hvy_z, Int.natAbs_natCast]
    have hy_join : y_full = join_hl h k_low (y_low x_low) (y_hi x_hi) := by
      funext j
      unfold join_hl
      by_cases hj : j.1 < k_low
      · rw [dite_eq_left_of_eq_true (eq_true hj)]
        dsimp only [y_full, y_low, z, x]
        unfold y_dual m_len join_hl
        rw [dite_eq_left_of_eq_true (eq_true hj)]
      · rw [dite_eq_right_of_eq_false (eq_false hj)]
        dsimp only [y_full, y_hi, z, x]
        unfold y_dual m_len join_hl
        have hidx : (⟨k_low + (j.1 - k_low), by omega⟩ : Fin h) = j :=
          Fin.ext (Nat.add_sub_of_le (Nat.le_of_not_lt hj))
        rw [hidx, dite_eq_right_of_eq_false (eq_false hj)]
    have hvy_eq : valD b y_full = valD b (y_hi x_hi) * Y_cut b h + valD b (y_low x_low) := by
      rw [hy_join]
      exact valD_join_hl b hk_le_h (y_low x_low) (y_hi x_hi)
    have hyl_lt : valD b (y_low x_low) < Y_cut b h := by
      unfold Y_cut
      refine valD_lt b (y_low x_low) fun i => ?_
      let idx : Fin h := ⟨i.1, lt_of_lt_of_le i.2 hk_le_h⟩
      have hd := (m_len_bounds hc (hr idx) (hl idx)).2.1
      have hpair := digit_pair_eq he (hs idx) hd (hz_spec idx).1
      have heq_i : y_low x_low i = y_full idx := by
        have h1 := congrFun hy_join idx
        unfold join_hl at h1
        dsimp only [idx] at h1
        rw [dite_eq_left_of_eq_true (eq_true i.2)] at h1
        exact h1.symm
      rw [heq_i]
      exact hpair.1
    have hX0_lt : valD b x_hi * Y_cut b h < b ^ h :=
      lt_of_le_of_lt (Nat.le_add_right _ _) (hvx_eq ▸ hvx_lt)
    have hY0_lt : valD b (y_hi x_hi) * Y_cut b h < b ^ h :=
      lt_of_le_of_lt (Nat.le_add_right _ _) (hvy_eq ▸ hvy_lt)
    have hZ_eq : Z_cut b h = b ^ d_Z * Y_cut b h := by
      unfold Z_cut Y_cut
      change b ^ k_Z = b ^ (k_Z - k_low) * b ^ k_low
      rw [← pow_add, Nat.sub_add_cancel hlt_Z.le]
    have hY_pos : 0 < Y_cut b h := pow_pos (by omega) _
    refine ⟨hx_mem, hvx_eq, hxl_lt, hy_natAbs.trans hvy_eq, hyl_lt, hX0_lt, hY0_lt, ?_, ?_⟩
    · rintro ⟨hg1, hg2⟩
      have hZX0 : Z_cut b h ≤ valD b x_hi * Y_cut b h := by
        rw [hZ_eq]; exact Nat.mul_le_mul_right _ hg1
      have hZY0 : Z_cut b h ≤ valD b (y_hi x_hi) * Y_cut b h := by
        rw [hZ_eq]; exact Nat.mul_le_mul_right _ hg2
      have hcos_x := (coset_mem_Z_iff hb hh hxl_lt).mpr ⟨hZX0, hX0_lt⟩
      have hcos_y := (coset_mem_Z_iff hb hh hyl_lt).mpr ⟨hZY0, hY0_lt⟩
      rw [← hvx_eq] at hcos_x
      rw [← hvy_eq, ← hy_natAbs] at hcos_y
      exact ⟨hZX0, hZY0, hcos_x.1, hcos_x.2, hcos_y.1, hcos_y.2⟩
    · intro hng
      by_cases hg1 : b ^ d_Z ≤ valD b x_hi
      · have hng2 : valD b (y_hi x_hi) < b ^ d_Z :=
          Nat.lt_of_not_ge fun hg2 => hng ⟨hg1, hg2⟩
        right
        by_contra hge_y
        have hcos_y := (coset_mem_Z_iff hb hh hyl_lt).mp
          ⟨Nat.le_of_not_lt (by rwa [hy_natAbs, hvy_eq] at hge_y), by rwa [← hvy_eq]⟩
        rw [hZ_eq] at hcos_y
        have hle_d : b ^ d_Z ≤ valD b (y_hi x_hi) :=
          Nat.le_of_mul_le_mul_right hcos_y.1 hY_pos
        omega
      · left
        by_contra hge_x
        have hcos_x := (coset_mem_Z_iff hb hh hxl_lt).mp
          ⟨Nat.le_of_not_lt (by rwa [hvx_eq] at hge_x), by rwa [← hvx_eq]⟩
        rw [hZ_eq] at hcos_x
        have hle_d : b ^ d_Z ≤ valD b x_hi :=
          Nat.le_of_mul_le_mul_right hcos_x.1 hY_pos
        exact hg1 hle_d
  have hbad_card : (((B_hi.filter (fun x_hi => ¬ good_hi x_hi)).card : ℝ) ≤
      2 * (B_hi.card : ℝ) * (1 / 2 : ℝ) ^ (h / 100)) := by
    have hdZ_le : d_Z ≤ m_hi := Nat.sub_le_sub_right hle_h k_low
    have hm_sub : m_hi - d_Z = h - k_Z := by dsimp only [m_hi, d_Z]; omega
    let B₁ := B_hi.filter (fun x_hi => valD b x_hi < b ^ d_Z)
    let B₂ := B_hi.filter (fun x_hi => valD b (y_hi x_hi) < b ^ d_Z)
    have hsub_u : B_hi.filter (fun x_hi => ¬ good_hi x_hi) ⊆ B₁ ∪ B₂ := by
      intro x_hi hx
      obtain ⟨hxB, hng⟩ := mem_filter.mp hx
      by_cases h1 : valD b x_hi < b ^ d_Z
      · exact mem_union_left B₂ (mem_filter.mpr ⟨hxB, h1⟩)
      · have h2 : valD b (y_hi x_hi) < b ^ d_Z :=
          Nat.lt_of_not_ge fun hg2 => hng ⟨Nat.le_of_not_lt h1, hg2⟩
        exact mem_union_right B₁ (mem_filter.mpr ⟨hxB, h2⟩)
    have hB1_le : (B₁.card : ℝ) ≤ (B_hi.card : ℝ) * (1 / 2 : ℝ) ^ (m_hi - d_Z) := by
      dsimp only [B₁, B_hi]
      unfold I_set
      exact bad_high_piFinset_le (by omega)
        (fun k => I_lo b dstep σ ℓ r ⟨k_low + k.1, by omega⟩)
        (fun k => I_hi b dstep σ ℓ r ⟨k_low + k.1, by omega⟩)
        hdZ_le (fun k => hI_card2 ⟨k_low + k.1, by omega⟩)
    let lo_y : Fin m_hi → ℕ := fun k =>
      let idx : Fin h := ⟨k_low + k.1, by omega⟩
      if eps * σ idx = 1 then 0 else dstep * (ℓ idx + r idx)
    let hi_y : Fin m_hi → ℕ := fun k =>
      let idx : Fin h := ⟨k_low + k.1, by omega⟩
      if eps * σ idx = 1 then b - 1 - dstep * (ℓ idx + r idx) else b - 1
    let B_hi_y := Fintype.piFinset (fun k : Fin m_hi => Icc (lo_y k) (hi_y k))
    have hy_bij : ∀ k : Fin m_hi,
        let idx : Fin h := ⟨k_low + k.1, by omega⟩
        Set.InjOn (y_dual b (dstep * (ℓ idx + r idx)) eps (σ idx))
          ((I_set b dstep σ ℓ r idx : Finset ℕ) : Set ℕ) ∧
        (I_set b dstep σ ℓ r idx).image (y_dual b (dstep * (ℓ idx + r idx)) eps (σ idx)) =
          Icc (lo_y k) (hi_y k) ∧
        (Icc (lo_y k) (hi_y k)).card = (I_set b dstep σ ℓ r idx).card := fun k => by
      intro idx
      have hd := (m_len_bounds hc (hr idx) (hl idx)).2.1
      obtain ⟨hlo_eq, hhi_eq, hcard_eq⟩ := I_set_eq (hs idx) hd
      obtain ⟨hinj, himg, hcy⟩ := y_dual_bij he (hs idx) hd
      unfold I_set
      rw [hlo_eq, hhi_eq]
      exact ⟨hinj, himg, hcy.trans (hcard_eq.symm.trans (by unfold I_set; rw [hlo_eq, hhi_eq]))⟩
    have hy_hi_inj : Set.InjOn y_hi ((B_hi : Finset (Fin m_hi → ℕ)) : Set (Fin m_hi → ℕ)) := by
      intro x₁ hx₁ x₂ hx₂ heq
      funext k
      exact (hy_bij k).1 (Fintype.mem_piFinset.mp hx₁ k)
        (Fintype.mem_piFinset.mp hx₂ k) (congrFun heq k)
    have hy_hi_maps : ∀ x_hi ∈ B_hi, y_hi x_hi ∈ B_hi_y := by
      intro x_hi hx_hi
      refine Fintype.mem_piFinset.mpr fun k => ?_
      rw [← (hy_bij k).2.1]
      exact mem_image_of_mem _ (Fintype.mem_piFinset.mp hx_hi k)
    have hy_card_eq : B_hi_y.card = B_hi.card := by
      dsimp only [B_hi_y, B_hi]
      rw [Fintype.card_piFinset, Fintype.card_piFinset]
      exact prod_congr rfl fun k _ => (hy_bij k).2.2
    have hB2_sub : B₂.image y_hi ⊆ B_hi_y.filter (fun y => valD b y < b ^ d_Z) := by
      intro y hy
      obtain ⟨x_hi, hx, rfl⟩ := mem_image.mp hy
      obtain ⟨hxB, hlt⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨hy_hi_maps x_hi hxB, hlt⟩
    have hB2_card_le : B₂.card ≤ (B_hi_y.filter (fun y => valD b y < b ^ d_Z)).card := by
      rw [← card_image_of_injOn (hy_hi_inj.mono (filter_subset _ B_hi))]
      exact card_le_card hB2_sub
    have hB2_le : (B₂.card : ℝ) ≤ (B_hi.card : ℝ) * (1 / 2 : ℝ) ^ (m_hi - d_Z) := by
      have h1 : ((B_hi_y.filter (fun y => valD b y < b ^ d_Z)).card : ℝ) ≤
          (B_hi_y.card : ℝ) * (1 / 2 : ℝ) ^ (m_hi - d_Z) :=
        bad_high_piFinset_le (by omega) lo_y hi_y hdZ_le
          (fun k => (hy_bij k).2.2.symm ▸ hI_card2 ⟨k_low + k.1, by omega⟩)
      rw [hy_card_eq] at h1
      exact (by exact_mod_cast hB2_card_le : (B₂.card : ℝ) ≤ _).trans h1
    have hpow_mono : (1 / 2 : ℝ) ^ (m_hi - d_Z) ≤ (1 / 2 : ℝ) ^ (h / 100) := by
      rw [hm_sub]
      exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hd100
    have hu_card : ((B_hi.filter (fun x_hi => ¬ good_hi x_hi)).card : ℝ) ≤
        (B₁.card : ℝ) + (B₂.card : ℝ) := by
      exact_mod_cast (card_le_card hsub_u).trans (card_union_le B₁ B₂)
    calc
      ((B_hi.filter (fun x_hi => ¬ good_hi x_hi)).card : ℝ)
        ≤ (B₁.card : ℝ) + (B₂.card : ℝ) := hu_card
      _ ≤ (B_hi.card : ℝ) * (1 / 2 : ℝ) ^ (m_hi - d_Z) +
            (B_hi.card : ℝ) * (1 / 2 : ℝ) ^ (m_hi - d_Z) := add_le_add hB1_le hB2_le
      _ = 2 * (B_hi.card : ℝ) * (1 / 2 : ℝ) ^ (m_hi - d_Z) := by ring
      _ ≤ 2 * (B_hi.card : ℝ) * (1 / 2 : ℝ) ^ (h / 100) :=
          mul_le_mul_of_nonneg_left hpow_mono (by positivity)
  exact ⟨hBlow_pos, hBhi_pos, havg_split, hcell_props, hbad_card⟩

set_option maxHeartbeats 16000000 in
theorem pointwise_WR_main (b : ℕ) (hb : 100 ≤ b) :
    ∃ C_pm c_pm : ℝ, ∃ h_pm : ℕ, 0 < C_pm ∧ 0 < c_pm ∧ 1000 ≤ h_pm ∧
      ∀ (dstep K h : ℕ) (hpos : 0 < h)
        (σ : Fin h → ℤ) (ℓ r : Fin h → ℕ) (eps : ℤ),
        h_pm ≤ h →
        PCDist.Cases b dstep K →
        (∀ j, σ j = 1 ∨ σ j = -1) →
        (∀ j, r j ≤ K) →
        (∀ j, PCDist.Caps b dstep K (ℓ j)) →
        (eps = -1 ∨ eps = 1) →
        N_of b dstep σ ℓ r eps ≠ 0 →
        let L := Real.log ((b ^ h : ℕ) : ℝ)
        (|W_of b dstep σ ℓ r eps - sing_of b dstep hpos σ ℓ r eps -
            D_of b dstep σ ℓ r eps| ≤
          C_pm * Real.exp (-c_pm * Real.sqrt L)) ∧
        (|L ^ 2 * R_of b dstep σ ℓ r eps / ((box_of b dstep σ ℓ r).card : ℝ) -
            sing_of b dstep hpos σ ℓ r eps * J_of b dstep σ ℓ r eps -
            D_w_of b dstep σ ℓ r eps| ≤
          C_pm * Real.exp (-c_pm * Real.sqrt L)) := by
  obtain ⟨C_cell, c_cell, h_cell, hCc_pos, hcc_pos, hhc_1000, hcell_corr⟩ :=
    cell_LambdaQZ_corr b hb
  have hlog2_pos : 0 < Real.log 2 := lt_of_lt_of_le (by norm_num) log_two_ge_half
  let ε_m : ℝ := Real.log 2 / 2000
  have hε_pos : 0 < ε_m := by dsimp only [ε_m]; positivity
  obtain ⟨B_ε, hBε_ge1, hM_exp⟩ := endpoint_exp_bound b hb hε_pos
  let α100 : ℝ := Real.log 2 / (2 * (100 : ℝ))
  let α250 : ℝ := Real.log 2 / (2 * (250 : ℝ))
  let c_pm : ℝ := min c_cell (Real.log 2 / 1000)
  have hcpm_pos : 0 < c_pm := lt_min hcc_pos (by positivity)
  let h_pm : ℕ := max h_cell (Nat.ceil (Real.log (b : ℝ)) + 1000)
  have hhpm_1000 : 1000 ≤ h_pm := le_trans (by omega) (le_max_right _ _)
  let K100 : ℝ := 48 * (Real.log (b : ℝ)) ^ 4 / (α100 ^ 4)
  let K250 : ℝ := 48 * (Real.log (b : ℝ)) ^ 4 / (α250 ^ 4)
  let C_pm : ℝ := 4 * C_cell + (2 + 17280 * (b : ℝ) ^ 2) * K100 +
    34560 * (b : ℝ) ^ 2 * K250 + 32 * B_ε ^ 2 + 1
  have hlogb_pos : 0 < Real.log (b : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < b by omega))
  have hCpm_pos : 0 < C_pm := by dsimp only [C_pm, K100, K250, α100, α250]; positivity
  refine ⟨C_pm, c_pm, h_pm, hCpm_pos, hcpm_pos, hhpm_1000, ?_⟩
  intro dstep K h hpos σ ℓ r eps hh hc hs hr hl he hN L
  have hh_cell : h_cell ≤ h := (le_max_left _ _).trans hh
  have hh_1000 : 1000 ≤ h := hhpm_1000.trans hh
  have hh_ceil : Nat.ceil (Real.log (b : ℝ)) ≤ h :=
    le_trans (by omega) ((le_max_right _ _).trans hh)
  obtain ⟨hL_ge1, hsqrt_le_h, _, hK100_bd⟩ :=
    geom_poly_le_exp_sqrt (M := 100) hb hh_1000 hh_ceil (by decide)
  obtain ⟨_, _, hpow250_bd, hK250_bd⟩ :=
    geom_poly_le_exp_sqrt (M := 250) hb hh_1000 hh_ceil (by decide)
  obtain ⟨hsing_nn, hsing_le⟩ := sing_of_upper_le (hpos := hpos) hc (by omega) hs hr hl hN
  obtain ⟨hBlow_pos, hBhi_pos, havg_split, hcell_props, hbad_card⟩ :=
    box_split_high_low (σ := σ) (ℓ := ℓ) (r := r) (eps := eps) hh_1000 hc hs hr hl he
  let k_low := h_low h
  let m_hi := h - k_low
  let k_Z := Nat.ceil ((985 : ℝ) * (h : ℝ) / 1000)
  let d_Z := k_Z - k_low
  let B_low := Fintype.piFinset (fun j : Fin k_low =>
    I_set b dstep σ ℓ r ⟨j.1, lt_of_lt_of_le j.2 (Nat.div_le_of_le_mul (by linarith))⟩)
  let B_hi := Fintype.piFinset (fun k : Fin m_hi =>
    I_set b dstep σ ℓ r ⟨k_low + k.1, by omega⟩)
  let y_hi : (Fin m_hi → ℕ) → (Fin m_hi → ℕ) := fun x_hi k =>
    let idx : Fin h := ⟨k_low + k.1, by omega⟩
    y_dual b (dstep * (ℓ idx + r idx)) eps (σ idx) (x_hi k)
  let y_low : (Fin k_low → ℕ) → (Fin k_low → ℕ) := fun x_low i =>
    let idx : Fin h := ⟨i.1, lt_of_lt_of_le i.2 (Nat.div_le_of_le_mul (by linarith))⟩
    y_dual b (dstep * (ℓ idx + r idx)) eps (σ idx) (x_low i)
  let good_hi : (Fin m_hi → ℕ) → Prop := fun x_hi =>
    b ^ d_Z ≤ valD b x_hi ∧ b ^ d_Z ≤ valD b (y_hi x_hi)
  have hk_low1 : 1 ≤ h_low h := (cut_exponents_spec hh_1000).1
  have hP_wt_le : ∀ u : ℕ, u < b ^ h → 0 ≤ P_wt u ∧ P_wt u ≤ L := by
    intro u hu
    unfold P_wt
    split_ifs with hp
    · exact ⟨Real.log_nonneg (by exact_mod_cast hp.one_le),
        Real.log_le_log (by exact_mod_cast hp.pos) (by exact_mod_cast hu.le)⟩
    · exact ⟨le_rfl, le_trans zero_le_one hL_ge1⟩
  have hexp_c_le : ∀ β : ℝ, c_pm ≤ β →
      Real.exp (-β * Real.sqrt L) ≤ Real.exp (-c_pm * Real.sqrt L) := fun β hβ =>
    Real.exp_le_exp.mpr (by nlinarith [Real.sqrt_nonneg L])
  have hK100_cpm : L ^ 4 * (1 / 2 : ℝ) ^ (h / 100) ≤
      K100 * Real.exp (-c_pm * Real.sqrt L) := by
    refine hK100_bd.trans (mul_le_mul_of_nonneg_left (hexp_c_le α100 ?_)
      (by positivity))
    refine le_trans (min_le_right _ _) ?_
    dsimp only [α100]; linarith
  have hK250_cpm : L ^ 4 * (1 / 2 : ℝ) ^ (h / 250) ≤
      K250 * Real.exp (-c_pm * Real.sqrt L) := by
    refine hK250_bd.trans (mul_le_mul_of_nonneg_left (hexp_c_le α250 ?_)
      (by positivity))
    refine le_trans (min_le_right _ _) ?_
    dsimp only [α250]; linarith
  have hL2_le_L4 : L ^ 2 ≤ L ^ 4 := by nlinarith [sq_nonneg (L ^ 2 - 1), hL_ge1]
  have havg_bad_bound : ∀ (φ : (Fin m_hi → ℕ) → ℝ) (A B_bd : ℝ),
      0 ≤ A → 0 ≤ B_bd →
      (∀ x_hi ∈ B_hi, good_hi x_hi → |φ x_hi| ≤ A) →
      (∀ x_hi ∈ B_hi, ¬ good_hi x_hi → |φ x_hi| ≤ B_bd) →
      |((B_hi.card : ℝ)⁻¹) * ∑ x_hi ∈ B_hi, φ x_hi| ≤
        A + 2 * B_bd * (1 / 2 : ℝ) ^ (h / 100) := by
    intro φ A B_bd hA hB hg_bd hng_bd
    rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
    refine (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _)
      (inv_nonneg.mpr (Nat.cast_nonneg _))).trans ?_
    rw [← sum_filter_add_sum_filter_not B_hi good_hi]
    have hs1 : ∑ x_hi ∈ B_hi.filter good_hi, |φ x_hi| ≤ (B_hi.card : ℝ) * A := by
      calc
        ∑ x_hi ∈ B_hi.filter good_hi, |φ x_hi|
          ≤ ∑ _x ∈ B_hi.filter good_hi, A :=
            sum_le_sum fun x_hi hx => hg_bd x_hi (mem_filter.mp hx).1 (mem_filter.mp hx).2
        _ = ((B_hi.filter good_hi).card : ℝ) * A := by rw [sum_const, nsmul_eq_mul]
        _ ≤ (B_hi.card : ℝ) * A :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast card_le_card (filter_subset _ _)) hA
    have hs2 : ∑ x_hi ∈ B_hi.filter (fun x => ¬ good_hi x), |φ x_hi| ≤
        (B_hi.card : ℝ) * (2 * B_bd * (1 / 2 : ℝ) ^ (h / 100)) := by
      calc
        ∑ x_hi ∈ B_hi.filter (fun x => ¬ good_hi x), |φ x_hi|
          ≤ ∑ _x ∈ B_hi.filter (fun x => ¬ good_hi x), B_bd :=
            sum_le_sum fun x_hi hx => hng_bd x_hi (mem_filter.mp hx).1 (mem_filter.mp hx).2
        _ = ((B_hi.filter (fun x => ¬ good_hi x)).card : ℝ) * B_bd := by
            rw [sum_const, nsmul_eq_mul]
        _ ≤ (2 * (B_hi.card : ℝ) * (1 / 2 : ℝ) ^ (h / 100)) * B_bd :=
            mul_le_mul_of_nonneg_right hbad_card hB
        _ = (B_hi.card : ℝ) * (2 * B_bd * (1 / 2 : ℝ) ^ (h / 100)) := by ring
    calc
      ((B_hi.card : ℝ)⁻¹) *
          ((∑ x_hi ∈ B_hi.filter good_hi, |φ x_hi|) +
            ∑ x_hi ∈ B_hi.filter (fun x => ¬ good_hi x), |φ x_hi|)
        ≤ ((B_hi.card : ℝ)⁻¹) *
            ((B_hi.card : ℝ) * A + (B_hi.card : ℝ) * (2 * B_bd * (1 / 2 : ℝ) ^ (h / 100))) :=
          mul_le_mul_of_nonneg_left (add_le_add hs1 hs2) (inv_nonneg.mpr (Nat.cast_nonneg _))
      _ = A + 2 * B_bd * (1 / 2 : ℝ) ^ (h / 100) := by
          rw [← mul_add, ← mul_assoc,
            inv_mul_cancel₀ (by exact_mod_cast hBhi_pos.ne'), one_mul]
  have hsing_const : sing_of b dstep hpos σ ℓ r eps =
      ((B_hi.card : ℝ)⁻¹) * ∑ _x_hi ∈ B_hi, sing_of b dstep hpos σ ℓ r eps := by
    rw [sum_const, nsmul_eq_mul, ← mul_assoc,
      inv_mul_cancel₀ (by exact_mod_cast hBhi_pos.ne'), one_mul]
  -- Part 1: Pointwise main term for W_of
  have hW_main : |W_of b dstep σ ℓ r eps - sing_of b dstep hpos σ ℓ r eps -
      D_of b dstep σ ℓ r eps| ≤ C_pm * Real.exp (-c_pm * Real.sqrt L) := by
    rw [W_of_eq_B_box hc hs hr hl he]
    unfold D_of
    have hrew : B_box b dstep σ ℓ r eps P_wt P_wt - sing_of b dstep hpos σ ℓ r eps -
        (B_box b dstep σ ℓ r eps (P0 b h) (P0 b h) - B_box b dstep σ ℓ r eps (M0 b h) (M0 b h)) =
        (B_box b dstep σ ℓ r eps P_wt P_wt - B_box b dstep σ ℓ r eps (P0 b h) (P0 b h)) +
        (B_box b dstep σ ℓ r eps (M0 b h) (M0 b h) - sing_of b dstep hpos σ ℓ r eps) := by ring
    rw [hrew]
    have hW_A : |B_box b dstep σ ℓ r eps P_wt P_wt - B_box b dstep σ ℓ r eps (P0 b h) (P0 b h)| ≤
        2 * L ^ 2 * (1 / 2 : ℝ) ^ (h / 100) := by
      unfold B_box
      rw [← mul_sub, ← sum_sub_distrib,
        havg_split (fun x => P_wt (valD b x) * P_wt (N_of b dstep σ ℓ r eps + eps * (valD b x : ℤ)).natAbs -
          P0 b h (valD b x) * P0 b h (N_of b dstep σ ℓ r eps + eps * (valD b x : ℤ)).natAbs)]
      simpa only [zero_add] using havg_bad_bound
        (fun x_hi => ((B_low.card : ℝ)⁻¹) * ∑ x_low ∈ B_low,
          (let x := join_hl h k_low x_low x_hi
           P_wt (valD b x) * P_wt (N_of b dstep σ ℓ r eps + eps * (valD b x : ℤ)).natAbs -
           P0 b h (valD b x) * P0 b h (N_of b dstep σ ℓ r eps + eps * (valD b x : ℤ)).natAbs))
        0 (L ^ 2) le_rfl (sq_nonneg L)
        (fun x_hi hx_hi hg => by
          have h0 : ∀ x_low ∈ B_low,
              (let x := join_hl h k_low x_low x_hi
               P_wt (valD b x) * P_wt (N_of b dstep σ ℓ r eps + eps * (valD b x : ℤ)).natAbs -
               P0 b h (valD b x) * P0 b h (N_of b dstep σ ℓ r eps + eps * (valD b x : ℤ)).natAbs) = 0 := by
            intro x_low hx_low
            obtain ⟨_, _, _, _, _, _, _, hgood_p, _⟩ := hcell_props x_hi hx_hi x_low hx_low
            obtain ⟨_, _, hZx, hxX, hZy, hyX⟩ := hgood_p hg
            dsimp only
            unfold P0
            rw [ite_eq_left_iff.mpr fun hc' => (hc' ⟨hZx, hxX⟩).elim,
                ite_eq_left_iff.mpr fun hc' => (hc' ⟨hZy, hyX⟩).elim, sub_self]
          rw [sum_eq_zero h0, mul_zero, abs_zero])
        (fun x_hi hx_hi hng => by
          rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
          refine (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _)
            (inv_nonneg.mpr (Nat.cast_nonneg _))).trans ?_
          have hpt : ∀ x_low ∈ B_low,
              |(let x := join_hl h k_low x_low x_hi
                P_wt (valD b x) * P_wt (N_of b dstep σ ℓ r eps + eps * (valD b x : ℤ)).natAbs -
                P0 b h (valD b x) * P0 b h (N_of b dstep σ ℓ r eps + eps * (valD b x : ℤ)).natAbs)| ≤ L ^ 2 := by
            intro x_low hx_low
            obtain ⟨hx_box, _, _, _, _, _, _, _, hbad_p⟩ := hcell_props x_hi hx_hi x_low hx_low
            obtain ⟨hvx_lt, _, hvy_lt⟩ := mem_box_bounds hc hs hr hl he hx_box
            have hP0_zero : P0 b h (valD b (join_hl h k_low x_low x_hi)) *
                P0 b h (N_of b dstep σ ℓ r eps + eps * (valD b (join_hl h k_low x_low x_hi) : ℤ)).natAbs = 0 := by
              unfold P0
              rcases hbad_p hng with hlt_x | hlt_y
              · rw [ite_eq_right_iff.mpr fun hc' => (not_le_of_gt hlt_x hc'.1).elim, zero_mul]
              · rw [mul_comm, ite_eq_right_iff.mpr fun hc' => (not_le_of_gt hlt_y hc'.1).elim, zero_mul]
            dsimp only
            rw [hP0_zero, sub_zero, abs_of_nonneg
              (mul_nonneg (hP_wt_le _ hvx_lt).1 (hP_wt_le _ hvy_lt).1), sq]
            exact mul_le_mul (hP_wt_le _ hvx_lt).2 (hP_wt_le _ hvy_lt).2
              (hP_wt_le _ hvy_lt).1 (le_trans zero_le_one hL_ge1)
          calc
            ((B_low.card : ℝ)⁻¹) * ∑ x_low ∈ B_low, _
              ≤ ((B_low.card : ℝ)⁻¹) * ∑ _x ∈ B_low, L ^ 2 :=
                mul_le_mul_of_nonneg_left (sum_le_sum hpt) (inv_nonneg.mpr (Nat.cast_nonneg _))
            _ = L ^ 2 := by
                rw [sum_const, nsmul_eq_mul, ← mul_assoc,
                  inv_mul_cancel₀ (by exact_mod_cast hBlow_pos.ne'), one_mul])
    have hW_B : |B_box b dstep σ ℓ r eps (M0 b h) (M0 b h) - sing_of b dstep hpos σ ℓ r eps| ≤
        C_cell * Real.exp (-c_cell * Real.sqrt L) +
          2 * (2160 * (b : ℝ) ^ 2 * L ^ 2) * (1 / 2 : ℝ) ^ (h / 100) := by
      unfold B_box
      rw [havg_split (fun x => M0 b h (valD b x) * M0 b h (N_of b dstep σ ℓ r eps + eps * (valD b x : ℤ)).natAbs)]
      conv_lhs => rw [hsing_const, ← mul_sub, ← sum_sub_distrib]
      refine havg_bad_bound
        (fun x_hi => (((B_low.card : ℝ)⁻¹) * ∑ x_low ∈ B_low,
          (let x := join_hl h k_low x_low x_hi
           M0 b h (valD b x) * M0 b h (N_of b dstep σ ℓ r eps + eps * (valD b x : ℤ)).natAbs)) -
          sing_of b dstep hpos σ ℓ r eps)
        (C_cell * Real.exp (-c_cell * Real.sqrt L))
        (2160 * (b : ℝ) ^ 2 * L ^ 2)
        (by positivity) (by positivity)
        (fun x_hi hx_hi hg => by
          have heq_sum : ∑ x_low ∈ B_low,
              (let x := join_hl h k_low x_low x_hi
               M0 b h (valD b x) * M0 b h (N_of b dstep σ ℓ r eps + eps * (valD b x : ℤ)).natAbs) =
              ∑ x_low ∈ B_low,
                LambdaQZ (Q_cut (b ^ h)) ((valD b x_hi * Y_cut b h + valD b x_low : ℕ) : ℤ) *
                  LambdaQZ (Q_cut (b ^ h))
                    (N_of b dstep σ ℓ r eps + eps * ((valD b x_hi * Y_cut b h + valD b x_low : ℕ) : ℤ)) := by
            refine sum_congr rfl fun x_low hx_low => ?_
            obtain ⟨hx_box, hvx_eq, _, _, _, _, _, hgood_p, _⟩ := hcell_props x_hi hx_hi x_low hx_low
            obtain ⟨_, _, hZx, hxX, hZy, hyX⟩ := hgood_p hg
            have hy0 := (mem_box_bounds hc hs hr hl he hx_box).2.1
            dsimp only
            unfold M0
            rw [ite_eq_left_iff.mpr fun hc' => (hc' ⟨hZx, hxX⟩).elim,
                ite_eq_left_iff.mpr fun hc' => (hc' ⟨hZy, hyX⟩).elim,
                ← LambdaQZ_nat, ← LambdaQZ_nat, Int.natAbs_of_nonneg hy0, hvx_eq]
          rw [heq_sum]
          exact hcell_corr dstep K h hpos hk_low1 σ ℓ r eps (valD b x_hi) hh_cell hc hs hr hl he hN)
        (fun x_hi hx_hi hng => by
          have h0 : ∑ x_low ∈ B_low,
              (let x := join_hl h k_low x_low x_hi
               M0 b h (valD b x) * M0 b h (N_of b dstep σ ℓ r eps + eps * (valD b x : ℤ)).natAbs) = 0 := by
            refine sum_eq_zero fun x_low hx_low => ?_
            obtain ⟨_, _, _, _, _, _, _, _, hbad_p⟩ := hcell_props x_hi hx_hi x_low hx_low
            dsimp only
            unfold M0
            rcases hbad_p hng with hlt_x | hlt_y
            · rw [ite_eq_right_iff.mpr fun hc' => (not_le_of_gt hlt_x hc'.1).elim, zero_mul]
            · rw [mul_comm, ite_eq_right_iff.mpr fun hc' => (not_le_of_gt hlt_y hc'.1).elim, zero_mul]
          rw [h0, mul_zero, zero_sub, abs_neg, abs_of_nonneg hsing_nn]
          exact hsing_le)
    have hc_cell_le : Real.exp (-c_cell * Real.sqrt L) ≤ Real.exp (-c_pm * Real.sqrt L) :=
      hexp_c_le c_cell (min_le_left _ _)
    have hL2_100 : L ^ 2 * (1 / 2 : ℝ) ^ (h / 100) ≤ K100 * Real.exp (-c_pm * Real.sqrt L) :=
      (mul_le_mul_of_nonneg_right hL2_le_L4 (by positivity)).trans hK100_cpm
    have htri := abs_add_le
      (B_box b dstep σ ℓ r eps P_wt P_wt - B_box b dstep σ ℓ r eps (P0 b h) (P0 b h))
      (B_box b dstep σ ℓ r eps (M0 b h) (M0 b h) - sing_of b dstep hpos σ ℓ r eps)
    have hexp_pos : 0 < Real.exp (-c_pm * Real.sqrt L) := Real.exp_pos _
    have hK250_nn : 0 ≤ 34560 * (b : ℝ) ^ 2 * K250 := by dsimp only [K250, α250]; positivity
    have hBε_nn : 0 ≤ 32 * B_ε ^ 2 := by positivity
    dsimp only [C_pm]
    have p1 := mul_le_mul_of_nonneg_left hL2_100 (sq_nonneg (b:ℝ))
    have p2 := mul_le_mul_of_nonneg_left hc_cell_le hCc_pos.le
    linarith only [htri,hW_A,hW_B,hL2_100,p1,p2,hexp_pos,
      mul_nonneg hK250_nn hexp_pos.le, mul_nonneg hBε_nn hexp_pos.le,
      mul_nonneg hCc_pos.le hexp_pos.le,
      show 0 ≤ (b:ℝ)^2*K100*Real.exp (-c_pm * Real.sqrt L) by positivity]
  -- Part 2: Pointwise main term for R_of
  have hR_main : |L ^ 2 * R_of b dstep σ ℓ r eps / ((box_of b dstep σ ℓ r).card : ℝ) -
      sing_of b dstep hpos σ ℓ r eps * J_of b dstep σ ℓ r eps -
      D_w_of b dstep σ ℓ r eps| ≤ C_pm * Real.exp (-c_pm * Real.sqrt L) := by
    unfold D_w_of
    have hrew : L ^ 2 * R_of b dstep σ ℓ r eps / ((box_of b dstep σ ℓ r).card : ℝ) -
        sing_of b dstep hpos σ ℓ r eps * J_of b dstep σ ℓ r eps -
        (B_box b dstep σ ℓ r eps (P0_w b h) (P0_w b h) - B_box b dstep σ ℓ r eps (M0_w b h) (M0_w b h)) =
        (L ^ 2 * R_of b dstep σ ℓ r eps / ((box_of b dstep σ ℓ r).card : ℝ) -
          B_box b dstep σ ℓ r eps (P0_w b h) (P0_w b h)) +
        (B_box b dstep σ ℓ r eps (M0_w b h) (M0_w b h) -
          sing_of b dstep hpos σ ℓ r eps * J_of b dstep σ ℓ r eps) := by ring
    rw [hrew]
    let R_ind : (Fin h → ℕ) → ℝ := fun x =>
      let yZ := N_of b dstep σ ℓ r eps + eps * (valD b x : ℤ)
      if Nat.Prime (valD b x) ∧ (2 ≤ yZ ∧ Nat.Prime yZ.natAbs) then L ^ 2 else 0
    have hR_eq : L ^ 2 * R_of b dstep σ ℓ r eps / ((box_of b dstep σ ℓ r).card : ℝ) =
        (((box_of b dstep σ ℓ r).card : ℝ)⁻¹) * ∑ x ∈ box_of b dstep σ ℓ r, R_ind x := by
      unfold R_of
      rw [div_eq_inv_mul, mul_comm (L ^ 2)]
      congr 1
      rw [← nsmul_eq_mul, ← sum_const, sum_filter]
    have hR_A : |L ^ 2 * R_of b dstep σ ℓ r eps / ((box_of b dstep σ ℓ r).card : ℝ) -
        B_box b dstep σ ℓ r eps (P0_w b h) (P0_w b h)| ≤
        2 * L ^ 2 * (1 / 2 : ℝ) ^ (h / 100) := by
      rw [hR_eq]
      unfold B_box
      rw [← mul_sub, ← sum_sub_distrib,
        havg_split (fun x => R_ind x -
          P0_w b h (valD b x) * P0_w b h (N_of b dstep σ ℓ r eps + eps * (valD b x : ℤ)).natAbs)]
      simpa only [zero_add] using havg_bad_bound
        (fun x_hi => ((B_low.card : ℝ)⁻¹) * ∑ x_low ∈ B_low,
          (let x := join_hl h k_low x_low x_hi
           R_ind x - P0_w b h (valD b x) * P0_w b h (N_of b dstep σ ℓ r eps + eps * (valD b x : ℤ)).natAbs))
        0 (L ^ 2) le_rfl (sq_nonneg L)
        (fun x_hi hx_hi hg => by
          have h0 : ∀ x_low ∈ B_low,
              (let x := join_hl h k_low x_low x_hi
               R_ind x - P0_w b h (valD b x) *
                 P0_w b h (N_of b dstep σ ℓ r eps + eps * (valD b x : ℤ)).natAbs) = 0 := by
            intro x_low hx_low
            obtain ⟨hx_box, _, _, _, _, _, _, hgood_p, _⟩ := hcell_props x_hi hx_hi x_low hx_low
            obtain ⟨_, _, hZx, hxX, hZy, hyX⟩ := hgood_p hg
            have hy0 := (mem_box_bounds hc hs hr hl he hx_box).2.1
            let x := join_hl h k_low x_low x_hi
            let vx := valD b x
            let yZ := N_of b dstep σ ℓ r eps + eps * (vx : ℤ)
            let vy := yZ.natAbs
            change R_ind x - P0_w b h vx * P0_w b h vy = 0
            change (if Nat.Prime vx ∧ (2 ≤ yZ ∧ Nat.Prime vy) then L^2 else 0) -
              P0_w b h vx * P0_w b h vy = 0
            have ex : Z_cut b h ≤ vx ∧ vx < b^h := ⟨hZx,hxX⟩
            have ey : Z_cut b h ≤ vy ∧ vy < b^h := ⟨hZy,hyX⟩
            simp only [P0_w,omega_wt,P0,P_wt,ite_eq_left ex,ite_eq_left ey]
            by_cases hpx : Nat.Prime vx
            · by_cases hpy : Nat.Prime vy
              · have hy2 : 2 ≤ yZ := by
                  have hp2 := hpy.two_le
                  change 0 ≤ yZ at hy0
                  change 2 ≤ yZ.natAbs at hp2
                  omega
                have hall : Nat.Prime vx ∧ (2 ≤ yZ ∧ Nat.Prime vy) := ⟨hpx, hy2, hpy⟩
                rw [ite_eq_left hall,ite_eq_left hpx,ite_eq_left hpy]
                have hlx_ne : Real.log (vx : ℝ) ≠ 0 :=
                  (Real.log_pos (by exact_mod_cast hpx.one_lt)).ne'
                have hly_ne : Real.log (vy : ℝ) ≠ 0 :=
                  (Real.log_pos (by exact_mod_cast hpy.one_lt)).ne'
                change L ^ 2 - (L / Real.log (vx : ℝ) * Real.log (vx : ℝ)) *
                  (L / Real.log (vy : ℝ) * Real.log (vy : ℝ)) = 0
                rw [div_mul_cancel₀ _ hlx_ne, div_mul_cancel₀ _ hly_ne, sq, sub_self]
              · have hnall : ¬ (Nat.Prime vx ∧ (2 ≤ yZ ∧ Nat.Prime vy)) := fun hc' => hpy hc'.2.2
                simp only [ite_eq_right hnall,ite_eq_right hpy,mul_zero,sub_self]
            · have hnall : ¬ (Nat.Prime vx ∧ (2 ≤ yZ ∧ Nat.Prime vy)) := fun hc' => hpx hc'.1
              simp only [ite_eq_right hnall,ite_eq_right hpx,mul_zero,zero_mul,sub_self]
          rw [sum_eq_zero h0, mul_zero, abs_zero])
        (fun x_hi hx_hi hng => by
          rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
          refine (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _)
            (inv_nonneg.mpr (Nat.cast_nonneg _))).trans ?_
          have hpt : ∀ x_low ∈ B_low,
              |(let x := join_hl h k_low x_low x_hi
                R_ind x - P0_w b h (valD b x) *
                  P0_w b h (N_of b dstep σ ℓ r eps + eps * (valD b x : ℤ)).natAbs)| ≤ L ^ 2 := by
            intro x_low hx_low
            obtain ⟨_, _, _, _, _, _, _, _, hbad_p⟩ := hcell_props x_hi hx_hi x_low hx_low
            have hP0w_zero : P0_w b h (valD b (join_hl h k_low x_low x_hi)) *
                P0_w b h (N_of b dstep σ ℓ r eps + eps * (valD b (join_hl h k_low x_low x_hi) : ℤ)).natAbs = 0 := by
              unfold P0_w P0
              rcases hbad_p hng with hlt_x | hlt_y
              · rw [ite_eq_right_iff.mpr fun hc' => (not_le_of_gt hlt_x hc'.1).elim, mul_zero, zero_mul]
              · rw [mul_comm, ite_eq_right_iff.mpr fun hc' => (not_le_of_gt hlt_y hc'.1).elim, mul_zero, zero_mul]
            dsimp only
            rw [hP0w_zero, sub_zero]
            dsimp only [R_ind]
            split_ifs
            · exact (abs_of_nonneg (sq_nonneg L)).le
            · rw [abs_zero]; exact sq_nonneg L
          calc
            ((B_low.card : ℝ)⁻¹) * ∑ x_low ∈ B_low, _
              ≤ ((B_low.card : ℝ)⁻¹) * ∑ _x ∈ B_low, L ^ 2 :=
                mul_le_mul_of_nonneg_left (sum_le_sum hpt) (inv_nonneg.mpr (Nat.cast_nonneg _))
            _ = L ^ 2 := by
                rw [sum_const, nsmul_eq_mul, ← mul_assoc,
                  inv_mul_cancel₀ (by exact_mod_cast hBlow_pos.ne'), one_mul])
    let J_ind : (Fin h → ℕ) → ℝ := fun x =>
      let yZ := N_of b dstep σ ℓ r eps + eps * (valD b x : ℤ)
      if 2 ≤ valD b x ∧ 2 ≤ yZ then
        L ^ 2 / (Real.log (valD b x : ℝ) * Real.log (yZ : ℝ))
      else 0
    have hJ_eq : J_of b dstep σ ℓ r eps =
        (((box_of b dstep σ ℓ r).card : ℝ)⁻¹) * ∑ x ∈ box_of b dstep σ ℓ r, J_ind x := by
      unfold J_of
      dsimp only
      rw [sum_filter]
    have hR_B : |B_box b dstep σ ℓ r eps (M0_w b h) (M0_w b h) -
        sing_of b dstep hpos σ ℓ r eps * J_of b dstep σ ℓ r eps| ≤
        (4 * C_cell * Real.exp (-c_cell * Real.sqrt L) +
          16 * B_ε ^ 2 * Real.exp ((Real.log 2 / 1000) * (h : ℝ)) * (1 / 2 : ℝ) ^ (h / 250) +
          16 * (2160 * (b : ℝ) ^ 2 * L ^ 2) * (1 / 2 : ℝ) ^ (h / 250)) +
        2 * (8640 * (b : ℝ) ^ 2 * L ^ 4) * (1 / 2 : ℝ) ^ (h / 100) := by
      rw [hJ_eq]
      unfold B_box
      rw [havg_split (fun x => M0_w b h (valD b x) * M0_w b h (N_of b dstep σ ℓ r eps + eps * (valD b x : ℤ)).natAbs),
          havg_split J_ind, ← mul_assoc (sing_of b dstep hpos σ ℓ r eps),
          mul_comm (sing_of b dstep hpos σ ℓ r eps) ((B_hi.card : ℝ)⁻¹), mul_assoc,
          mul_sum _ _ (sing_of b dstep hpos σ ℓ r eps), ← mul_sub, ← sum_sub_distrib]
      refine havg_bad_bound
        (fun x_hi => (((B_low.card : ℝ)⁻¹) * ∑ x_low ∈ B_low,
          (let x := join_hl h k_low x_low x_hi
           M0_w b h (valD b x) * M0_w b h (N_of b dstep σ ℓ r eps + eps * (valD b x : ℤ)).natAbs)) -
          sing_of b dstep hpos σ ℓ r eps *
            (((B_low.card : ℝ)⁻¹) * ∑ x_low ∈ B_low, J_ind (join_hl h k_low x_low x_hi)))
        (4 * C_cell * Real.exp (-c_cell * Real.sqrt L) +
          16 * B_ε ^ 2 * Real.exp ((Real.log 2 / 1000) * (h : ℝ)) * (1 / 2 : ℝ) ^ (h / 250) +
          16 * (2160 * (b : ℝ) ^ 2 * L ^ 2) * (1 / 2 : ℝ) ^ (h / 250))
        (8640 * (b : ℝ) ^ 2 * L ^ 4)
        (by positivity) (by positivity)
        (fun x_hi hx_hi hg => by
          let X₀ := valD b x_hi * Y_cut b h
          let Y₀ := valD b (y_hi x_hi) * Y_cut b h
          let w₀ := omega_wt b h X₀ * omega_wt b h Y₀
          have hom_X0 := omega_wt_bounds (h := h) (x := X₀) hb (by omega)
          have hom_Y0 := omega_wt_bounds (h := h) (x := Y₀) hb (by omega)
          have hw0_nn : 0 ≤ w₀ := mul_nonneg hom_X0.1 hom_Y0.1
          have hw0_le4 : w₀ ≤ 4 :=
            (mul_le_mul hom_X0.2 hom_Y0.2 hom_Y0.1 (by norm_num)).trans_eq (by norm_num)
          have hw_diff : ∀ x_low ∈ B_low,
              let x := join_hl h k_low x_low x_hi
              let vx := valD b x
              let vy := (N_of b dstep σ ℓ r eps + eps * (vx : ℤ)).natAbs
              |omega_wt b h vx * omega_wt b h vy - w₀| ≤ 16 * (1 / 2 : ℝ) ^ (h / 250) ∧
              J_ind x = omega_wt b h vx * omega_wt b h vy := by
            intro x_low hx_low x vx vy
            obtain ⟨hx_box, hvx_eq, hxl_lt, hvy_eq, hyl_lt, hX0_lt, hY0_lt, hgood_p, _⟩ :=
              hcell_props x_hi hx_hi x_low hx_low
            obtain ⟨hZX0, hZY0, hZx, hxX, hZy, hyX⟩ := hgood_p hg
            have hy0 := (mem_box_bounds hc hs hr hl he hx_box).2.1
            have hd_x : |omega_wt b h vx - omega_wt b h X₀| ≤ 4 * (1 / 2 : ℝ) ^ (h / 250) := by
              dsimp only [vx, X₀]; rw [hvx_eq]
              exact omega_wt_cell_diff_le hb hh_1000 hxl_lt hZX0 hX0_lt
            have hd_y : |omega_wt b h vy - omega_wt b h Y₀| ≤ 4 * (1 / 2 : ℝ) ^ (h / 250) := by
              dsimp only [vy, Y₀]; rw [hvy_eq]
              exact omega_wt_cell_diff_le hb hh_1000 hyl_lt hZY0 hY0_lt
            have hom_vx := omega_wt_bounds (h := h) (x := vx) hb (by omega)
            have hsplit_w : omega_wt b h vx * omega_wt b h vy - w₀ =
                omega_wt b h vx * (omega_wt b h vy - omega_wt b h Y₀) +
                (omega_wt b h vx - omega_wt b h X₀) * omega_wt b h Y₀ := by
              dsimp only [w₀]; ring
            have h16 : |omega_wt b h vx * omega_wt b h vy - w₀| ≤ 16 * (1 / 2 : ℝ) ^ (h / 250) := by
              rw [hsplit_w]
              refine (abs_add_le _ _).trans ?_
              rw [abs_mul, abs_mul, abs_of_nonneg hom_vx.1, abs_of_nonneg hom_Y0.1]
              have p1 : omega_wt b h vx * |omega_wt b h vy - omega_wt b h Y₀| ≤
                  2 * (4 * (1 / 2 : ℝ) ^ (h / 250)) :=
                mul_le_mul hom_vx.2 hd_y (abs_nonneg _) (by norm_num)
              have p2 : |omega_wt b h vx - omega_wt b h X₀| * omega_wt b h Y₀ ≤
                  (4 * (1 / 2 : ℝ) ^ (h / 250)) * 2 :=
                mul_le_mul hd_x hom_Y0.2 hom_Y0.1 (by positivity)
              linarith
            have hZ_ge2 : 2 ≤ Z_cut b h := by
              unfold Z_cut
              have hkZ1 : 1 ≤ k_Z := (lt_of_le_of_lt hk_low1 (cut_exponents_spec hh_1000).2.1).le
              calc
                2 ≤ 100 ^ 1 := by decide
                _ ≤ b ^ 1 := Nat.pow_le_pow_left hb 1
                _ ≤ b ^ k_Z := Nat.pow_le_pow_right (by omega) hkZ1
            have hJ_val : J_ind x = omega_wt b h vx * omega_wt b h vy := by
              dsimp only [J_ind, vx, vy]
              have hvx2 : 2 ≤ valD b x := hZ_ge2.trans hZx
              have hvy2 : 2 ≤ N_of b dstep σ ℓ r eps + eps * (valD b x : ℤ) := by
                have := hZ_ge2.trans hZy
                change 0 ≤ N_of b dstep σ ℓ r eps + eps * (valD b x : ℤ) at hy0
                change 2 ≤ (N_of b dstep σ ℓ r eps + eps * (valD b x : ℤ)).natAbs at this
                omega
              rw [ite_eq_left_iff.mpr fun hc' => (hc' ⟨hvx2, hvy2⟩).elim]
              unfold omega_wt
              rw [ite_eq_left_iff.mpr fun hc' => (hc' ⟨hZx, hxX⟩).elim,
                  ite_eq_left_iff.mpr fun hc' => (hc' ⟨hZy, hyX⟩).elim]
              have hcast_y : ((N_of b dstep σ ℓ r eps + eps * (valD b x : ℤ) : ℤ) : ℝ) =
                  (((N_of b dstep σ ℓ r eps + eps * (valD b x : ℤ)).natAbs : ℕ) : ℝ) := by
                simpa only [Int.cast_natCast] using congrArg (fun v : ℤ => (v : ℝ)) (Int.natAbs_of_nonneg hy0).symm
              rw [hcast_y]
              change L ^ 2 / (Real.log (valD b x : ℝ) * Real.log (vy : ℝ)) =
                (L / Real.log (valD b x : ℝ)) * (L / Real.log (vy : ℝ))
              rw [div_mul_div_comm, sq]
            exact ⟨h16, hJ_val⟩
          let Avg_M := ((B_low.card : ℝ)⁻¹) * ∑ x_low ∈ B_low,
            (let x := join_hl h k_low x_low x_hi
             M0 b h (valD b x) * M0 b h (N_of b dstep σ ℓ r eps + eps * (valD b x : ℤ)).natAbs)
          have hstep1 : |(((B_low.card : ℝ)⁻¹) * ∑ x_low ∈ B_low,
              (let x := join_hl h k_low x_low x_hi
               M0_w b h (valD b x) * M0_w b h (N_of b dstep σ ℓ r eps + eps * (valD b x : ℤ)).natAbs)) -
              w₀ * Avg_M| ≤
              16 * B_ε ^ 2 * Real.exp ((Real.log 2 / 1000) * (h : ℝ)) * (1 / 2 : ℝ) ^ (h / 250) := by
            dsimp only [Avg_M]
            rw [← mul_assoc, mul_comm w₀, mul_assoc, mul_sum _ _ w₀, ← mul_sub, ← sum_sub_distrib,
                abs_mul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
            refine (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _)
              (inv_nonneg.mpr (Nat.cast_nonneg _))).trans ?_
            have hpt : ∀ x_low ∈ B_low,
                |(let x := join_hl h k_low x_low x_hi
                  M0_w b h (valD b x) * M0_w b h (N_of b dstep σ ℓ r eps + eps * (valD b x : ℤ)).natAbs) -
                  w₀ * (let x := join_hl h k_low x_low x_hi
                    M0 b h (valD b x) * M0 b h (N_of b dstep σ ℓ r eps + eps * (valD b x : ℤ)).natAbs)| ≤
                16 * B_ε ^ 2 * Real.exp ((Real.log 2 / 1000) * (h : ℝ)) * (1 / 2 : ℝ) ^ (h / 250) := by
              intro x_low hx_low
              let x := join_hl h k_low x_low x_hi
              let vx := valD b x
              let vy := (N_of b dstep σ ℓ r eps + eps * (vx : ℤ)).natAbs
              change |M0_w b h vx * M0_w b h vy - w₀ * (M0 b h vx * M0 b h vy)| ≤ _
              unfold M0_w
              have hfac : (omega_wt b h vx * M0 b h vx) * (omega_wt b h vy * M0 b h vy) -
                  w₀ * (M0 b h vx * M0 b h vy) =
                  (omega_wt b h vx * omega_wt b h vy - w₀) * (M0 b h vx * M0 b h vy) := by ring
              rw [hfac, abs_mul, abs_mul]
              have hm1 := hM_exp h vx (by omega) (M0 b h) (Or.inr (Or.inl rfl))
              have hm2 := hM_exp h vy (by omega) (M0 b h) (Or.inr (Or.inl rfl))
              have hm12 : |M0 b h vx| * |M0 b h vy| ≤
                  B_ε ^ 2 * Real.exp ((Real.log 2 / 1000) * (h : ℝ)) := by
                calc
                  |M0 b h vx| * |M0 b h vy|
                    ≤ (B_ε * Real.exp (ε_m * (h : ℝ))) * (B_ε * Real.exp (ε_m * (h : ℝ))) :=
                      mul_le_mul hm1 hm2 (abs_nonneg _) (by positivity)
                  _ = B_ε ^ 2 * (Real.exp (ε_m * (h : ℝ)) * Real.exp (ε_m * (h : ℝ))) := by ring
                  _ = B_ε ^ 2 * Real.exp ((Real.log 2 / 1000) * (h : ℝ)) := by
                      rw [← Real.exp_add]
                      congr 2; dsimp only [ε_m]; ring
              calc
                |omega_wt b h vx * omega_wt b h vy - w₀| * (|M0 b h vx| * |M0 b h vy|)
                  ≤ (16 * (1 / 2 : ℝ) ^ (h / 250)) *
                      (B_ε ^ 2 * Real.exp ((Real.log 2 / 1000) * (h : ℝ))) :=
                    mul_le_mul (hw_diff x_low hx_low).1 hm12 (by positivity) (by positivity)
                _ = 16 * B_ε ^ 2 * Real.exp ((Real.log 2 / 1000) * (h : ℝ)) *
                      (1 / 2 : ℝ) ^ (h / 250) := by ring
            calc
              ((B_low.card : ℝ)⁻¹) * ∑ x_low ∈ B_low, _
                ≤ ((B_low.card : ℝ)⁻¹) * ∑ _x ∈ B_low,
                    (16 * B_ε ^ 2 * Real.exp ((Real.log 2 / 1000) * (h : ℝ)) * (1 / 2 : ℝ) ^ (h / 250)) :=
                  mul_le_mul_of_nonneg_left (sum_le_sum hpt) (inv_nonneg.mpr (Nat.cast_nonneg _))
              _ = 16 * B_ε ^ 2 * Real.exp ((Real.log 2 / 1000) * (h : ℝ)) *
                    (1 / 2 : ℝ) ^ (h / 250) := by
                  rw [sum_const, nsmul_eq_mul, ← mul_assoc,
                    inv_mul_cancel₀ (by exact_mod_cast hBlow_pos.ne'), one_mul]
          have hstep2 : |w₀ * Avg_M - w₀ * sing_of b dstep hpos σ ℓ r eps| ≤
              4 * C_cell * Real.exp (-c_cell * Real.sqrt L) := by
            rw [← mul_sub, abs_mul, abs_of_nonneg hw0_nn]
            have heq_sum : Avg_M = ((B_low.card : ℝ)⁻¹) * ∑ x_low ∈ B_low,
                LambdaQZ (Q_cut (b ^ h)) ((valD b x_hi * Y_cut b h + valD b x_low : ℕ) : ℤ) *
                  LambdaQZ (Q_cut (b ^ h))
                    (N_of b dstep σ ℓ r eps + eps * ((valD b x_hi * Y_cut b h + valD b x_low : ℕ) : ℤ)) := by
              dsimp only [Avg_M]
              congr 1
              refine sum_congr rfl fun x_low hx_low => ?_
              obtain ⟨hx_box, hvx_eq, _, _, _, _, _, hgood_p, _⟩ := hcell_props x_hi hx_hi x_low hx_low
              obtain ⟨_, _, hZx, hxX, hZy, hyX⟩ := hgood_p hg
              have hy0 := (mem_box_bounds hc hs hr hl he hx_box).2.1
              unfold M0
              rw [ite_eq_left_iff.mpr fun hc' => (hc' ⟨hZx, hxX⟩).elim,
                  ite_eq_left_iff.mpr fun hc' => (hc' ⟨hZy, hyX⟩).elim,
                  ← LambdaQZ_nat, ← LambdaQZ_nat, Int.natAbs_of_nonneg hy0, hvx_eq]
            rw [heq_sum]
            have hc_bd := hcell_corr dstep K h hpos hk_low1 σ ℓ r eps (valD b x_hi) hh_cell hc hs hr hl he hN
            calc
              w₀ * |_ - sing_of b dstep hpos σ ℓ r eps|
                ≤ 4 * (C_cell * Real.exp (-c_cell * Real.sqrt L)) :=
                  mul_le_mul hw0_le4 hc_bd (abs_nonneg _) (by norm_num)
              _ = 4 * C_cell * Real.exp (-c_cell * Real.sqrt L) := by ring
          have hstep3 : |w₀ * sing_of b dstep hpos σ ℓ r eps -
              sing_of b dstep hpos σ ℓ r eps *
                (((B_low.card : ℝ)⁻¹) * ∑ x_low ∈ B_low, J_ind (join_hl h k_low x_low x_hi))| ≤
              16 * (2160 * (b : ℝ) ^ 2 * L ^ 2) * (1 / 2 : ℝ) ^ (h / 250) := by
            have hw0_const : w₀ = ((B_low.card : ℝ)⁻¹) * ∑ _x ∈ B_low, w₀ := by
              rw [sum_const, nsmul_eq_mul, ← mul_assoc,
                inv_mul_cancel₀ (by exact_mod_cast hBlow_pos.ne'), one_mul]
            rw [mul_comm w₀, ← mul_sub, abs_mul, abs_of_nonneg hsing_nn]
            have hJ_w : |w₀ - ((B_low.card : ℝ)⁻¹) * ∑ x_low ∈ B_low,
                J_ind (join_hl h k_low x_low x_hi)| ≤ 16 * (1 / 2 : ℝ) ^ (h / 250) := by
              conv_lhs => rw [hw0_const, ← mul_sub, ← sum_sub_distrib]
              rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
              refine (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _)
                (inv_nonneg.mpr (Nat.cast_nonneg _))).trans ?_
              have hpt : ∀ x_low ∈ B_low,
                  |w₀ - J_ind (join_hl h k_low x_low x_hi)| ≤ 16 * (1 / 2 : ℝ) ^ (h / 250) := by
                intro x_low hx_low
                obtain ⟨h16, hJ_val⟩ := hw_diff x_low hx_low
                rw [hJ_val, abs_sub_comm]
                exact h16
              calc
                ((B_low.card : ℝ)⁻¹) * ∑ x_low ∈ B_low, _
                  ≤ ((B_low.card : ℝ)⁻¹) * ∑ _x ∈ B_low, (16 * (1 / 2 : ℝ) ^ (h / 250)) :=
                    mul_le_mul_of_nonneg_left (sum_le_sum hpt) (inv_nonneg.mpr (Nat.cast_nonneg _))
                _ = 16 * (1 / 2 : ℝ) ^ (h / 250) := by
                    rw [sum_const, nsmul_eq_mul, ← mul_assoc,
                      inv_mul_cancel₀ (by exact_mod_cast hBlow_pos.ne'), one_mul]
            calc
              sing_of b dstep hpos σ ℓ r eps * |w₀ - _|
                ≤ (2160 * (b : ℝ) ^ 2 * L ^ 2) * (16 * (1 / 2 : ℝ) ^ (h / 250)) :=
                  mul_le_mul hsing_le hJ_w (abs_nonneg _) (by positivity)
              _ = 16 * (2160 * (b : ℝ) ^ 2 * L ^ 2) * (1 / 2 : ℝ) ^ (h / 250) := by ring
          have ht12 := abs_sub_le
            (((B_low.card : ℝ)⁻¹) * ∑ x_low ∈ B_low,
              (let x := join_hl h k_low x_low x_hi
               M0_w b h (valD b x) * M0_w b h (N_of b dstep σ ℓ r eps + eps * (valD b x : ℤ)).natAbs))
            (w₀ * Avg_M)
            (w₀ * sing_of b dstep hpos σ ℓ r eps)
          have ht13 := abs_sub_le
            (((B_low.card : ℝ)⁻¹) * ∑ x_low ∈ B_low,
              (let x := join_hl h k_low x_low x_hi
               M0_w b h (valD b x) * M0_w b h (N_of b dstep σ ℓ r eps + eps * (valD b x : ℤ)).natAbs))
            (w₀ * sing_of b dstep hpos σ ℓ r eps)
            (sing_of b dstep hpos σ ℓ r eps *
              (((B_low.card : ℝ)⁻¹) * ∑ x_low ∈ B_low, J_ind (join_hl h k_low x_low x_hi)))
          exact (ht13.trans (add_le_add (ht12.trans (add_le_add hstep1 hstep2)) hstep3)).trans_eq
            (by ring))
        (fun x_hi hx_hi hng => by
          have h0 : ∑ x_low ∈ B_low,
              (let x := join_hl h k_low x_low x_hi
               M0_w b h (valD b x) * M0_w b h (N_of b dstep σ ℓ r eps + eps * (valD b x : ℤ)).natAbs) = 0 := by
            refine sum_eq_zero fun x_low hx_low => ?_
            obtain ⟨_, _, _, _, _, _, _, _, hbad_p⟩ := hcell_props x_hi hx_hi x_low hx_low
            dsimp only
            unfold M0_w M0
            rcases hbad_p hng with hlt_x | hlt_y
            · rw [ite_eq_right_iff.mpr fun hc' => (not_le_of_gt hlt_x hc'.1).elim, mul_zero, zero_mul]
            · rw [mul_comm, ite_eq_right_iff.mpr fun hc' => (not_le_of_gt hlt_y hc'.1).elim, mul_zero, zero_mul]
          have hJ_bd : ∀ x_low ∈ B_low,
              0 ≤ J_ind (join_hl h k_low x_low x_hi) ∧
              J_ind (join_hl h k_low x_low x_hi) ≤ 4 * L ^ 2 := by
            intro x_low _
            dsimp only [J_ind]
            split_ifs with h22
            · have hl1 : (1 / 2 : ℝ) ≤ Real.log (valD b (join_hl h k_low x_low x_hi) : ℝ) :=
                log_two_ge_half.trans (Real.log_le_log (by norm_num) (by exact_mod_cast h22.1))
              have hl2 : (1 / 2 : ℝ) ≤
                  Real.log ((N_of b dstep σ ℓ r eps + eps * (valD b (join_hl h k_low x_low x_hi) : ℤ) : ℤ) : ℝ) :=
                log_two_ge_half.trans (Real.log_le_log (by norm_num) (by exact_mod_cast h22.2))
              have hden : (1 / 4 : ℝ) ≤
                  Real.log (valD b (join_hl h k_low x_low x_hi) : ℝ) *
                    Real.log ((N_of b dstep σ ℓ r eps + eps * (valD b (join_hl h k_low x_low x_hi) : ℤ) : ℤ) : ℝ) := by
                nlinarith
              refine ⟨div_nonneg (sq_nonneg L) (by linarith), ?_⟩
              calc
                L ^ 2 / _ ≤ L ^ 2 / (1 / 4 : ℝ) :=
                  div_le_div_of_nonneg_left (sq_nonneg L) (by norm_num) hden
                _ = 4 * L ^ 2 := by ring
            · exact ⟨le_rfl, by positivity⟩
          have hJ_avg_nn : 0 ≤ ((B_low.card : ℝ)⁻¹) * ∑ x_low ∈ B_low,
              J_ind (join_hl h k_low x_low x_hi) :=
            mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
              (sum_nonneg fun x_low hx_low => (hJ_bd x_low hx_low).1)
          have hJ_avg_le : ((B_low.card : ℝ)⁻¹) * ∑ x_low ∈ B_low,
              J_ind (join_hl h k_low x_low x_hi) ≤ 4 * L ^ 2 := by
            calc
              ((B_low.card : ℝ)⁻¹) * ∑ x_low ∈ B_low, J_ind (join_hl h k_low x_low x_hi)
                ≤ ((B_low.card : ℝ)⁻¹) * ∑ _x ∈ B_low, (4 * L ^ 2) :=
                  mul_le_mul_of_nonneg_left (sum_le_sum fun x_low hx_low => (hJ_bd x_low hx_low).2)
                    (inv_nonneg.mpr (Nat.cast_nonneg _))
              _ = 4 * L ^ 2 := by
                  rw [sum_const, nsmul_eq_mul, ← mul_assoc,
                    inv_mul_cancel₀ (by exact_mod_cast hBlow_pos.ne'), one_mul]
          rw [h0, mul_zero, zero_sub, abs_neg, abs_of_nonneg (mul_nonneg hsing_nn hJ_avg_nn)]
          calc
            sing_of b dstep hpos σ ℓ r eps * (((B_low.card : ℝ)⁻¹) * ∑ x_low ∈ B_low, _)
              ≤ (2160 * (b : ℝ) ^ 2 * L ^ 2) * (4 * L ^ 2) :=
                mul_le_mul hsing_le hJ_avg_le hJ_avg_nn (by positivity)
            _ = 8640 * (b : ℝ) ^ 2 * L ^ 4 := by ring)
    have hc_cell_le : Real.exp (-c_cell * Real.sqrt L) ≤ Real.exp (-c_pm * Real.sqrt L) :=
      hexp_c_le c_cell (min_le_left _ _)
    have hL2_100 : L ^ 2 * (1 / 2 : ℝ) ^ (h / 100) ≤ K100 * Real.exp (-c_pm * Real.sqrt L) :=
      (mul_le_mul_of_nonneg_right hL2_le_L4 (by positivity)).trans hK100_cpm
    have hL2_250 : L ^ 2 * (1 / 2 : ℝ) ^ (h / 250) ≤ K250 * Real.exp (-c_pm * Real.sqrt L) :=
      (mul_le_mul_of_nonneg_right hL2_le_L4 (by positivity)).trans hK250_cpm
    have hBε_term : Real.exp ((Real.log 2 / 1000) * (h : ℝ)) * (1 / 2 : ℝ) ^ (h / 250) ≤
        2 * Real.exp (-c_pm * Real.sqrt L) := by
      have h1 : Real.exp ((Real.log 2 / 1000) * (h : ℝ)) * (1 / 2 : ℝ) ^ (h / 250) ≤
          2 * (Real.exp ((Real.log 2 / 1000) * (h : ℝ)) * Real.exp (-(2 * α250) * (h : ℝ))) := by
        calc
          Real.exp ((Real.log 2 / 1000) * (h : ℝ)) * (1 / 2 : ℝ) ^ (h / 250)
            ≤ Real.exp ((Real.log 2 / 1000) * (h : ℝ)) *
                (2 * Real.exp (-(2 * α250) * (h : ℝ))) :=
              mul_le_mul_of_nonneg_left hpow250_bd (Real.exp_pos _).le
          _ = 2 * (Real.exp ((Real.log 2 / 1000) * (h : ℝ)) *
                Real.exp (-(2 * α250) * (h : ℝ))) := by ring
      rw [← Real.exp_add] at h1
      have hexp_comb : (Real.log 2 / 1000) * (h : ℝ) + -(2 * α250) * (h : ℝ) =
          -(3 * Real.log 2 / 1000) * (h : ℝ) := by
        dsimp only [α250]; ring
      rw [hexp_comb] at h1
      refine h1.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num))
      have hc_le : c_pm ≤ Real.log 2 / 1000 := min_le_right _ _
      have hl2 := log_two_ge_half
      linarith only [mul_le_mul_of_nonneg_right hc_le (Real.sqrt_nonneg L),
        mul_le_mul_of_nonneg_left (show Real.sqrt L ≤ (h:ℝ) from hsqrt_le_h)
          (show 0 ≤ Real.log 2 by linarith),
        mul_nonneg (show 0 ≤ Real.log 2 by linarith) (Real.sqrt_nonneg L)]
    have hBε_mul : 16 * B_ε ^ 2 * Real.exp ((Real.log 2 / 1000) * (h : ℝ)) *
        (1 / 2 : ℝ) ^ (h / 250) ≤ 32 * B_ε ^ 2 * Real.exp (-c_pm * Real.sqrt L) := by
      calc
        16 * B_ε ^ 2 * Real.exp ((Real.log 2 / 1000) * (h : ℝ)) * (1 / 2 : ℝ) ^ (h / 250)
          = 16 * B_ε ^ 2 *
              (Real.exp ((Real.log 2 / 1000) * (h : ℝ)) * (1 / 2 : ℝ) ^ (h / 250)) := by ring
        _ ≤ 16 * B_ε ^ 2 * (2 * Real.exp (-c_pm * Real.sqrt L)) :=
            mul_le_mul_of_nonneg_left hBε_term (by positivity)
        _ = 32 * B_ε ^ 2 * Real.exp (-c_pm * Real.sqrt L) := by ring
    have htri := abs_add_le
      (L ^ 2 * R_of b dstep σ ℓ r eps / ((box_of b dstep σ ℓ r).card : ℝ) -
        B_box b dstep σ ℓ r eps (P0_w b h) (P0_w b h))
      (B_box b dstep σ ℓ r eps (M0_w b h) (M0_w b h) -
        sing_of b dstep hpos σ ℓ r eps * J_of b dstep σ ℓ r eps)
    have hexp_pos : 0 < Real.exp (-c_pm * Real.sqrt L) := Real.exp_pos _
    have hb2_nn : 0 ≤ (b : ℝ) ^ 2 := sq_nonneg _
    have h1 : (4 * C_cell * Real.exp (-c_cell * Real.sqrt L)) ≤
        4 * C_cell * Real.exp (-c_pm * Real.sqrt L) :=
      mul_le_mul_of_nonneg_left hc_cell_le (by positivity)
    have h2 : 16 * (2160 * (b : ℝ) ^ 2 * L ^ 2) * (1 / 2 : ℝ) ^ (h / 250) ≤
        34560 * (b : ℝ) ^ 2 * K250 * Real.exp (-c_pm * Real.sqrt L) := by
      calc
        16 * (2160 * (b : ℝ) ^ 2 * L ^ 2) * (1 / 2 : ℝ) ^ (h / 250)
          = 34560 * (b : ℝ) ^ 2 * (L ^ 2 * (1 / 2 : ℝ) ^ (h / 250)) := by ring
        _ ≤ 34560 * (b : ℝ) ^ 2 * (K250 * Real.exp (-c_pm * Real.sqrt L)) :=
            mul_le_mul_of_nonneg_left hL2_250 (by positivity)
        _ = 34560 * (b : ℝ) ^ 2 * K250 * Real.exp (-c_pm * Real.sqrt L) := by ring
    have h3 : 2 * L ^ 2 * (1 / 2 : ℝ) ^ (h / 100) +
        2 * (8640 * (b : ℝ) ^ 2 * L ^ 4) * (1 / 2 : ℝ) ^ (h / 100) ≤
        (2 + 17280 * (b : ℝ) ^ 2) * K100 * Real.exp (-c_pm * Real.sqrt L) := by
      have p1 : 2 * L ^ 2 * (1 / 2 : ℝ) ^ (h / 100) ≤
          2 * (K100 * Real.exp (-c_pm * Real.sqrt L)) := by
        rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hL2_100 (by norm_num)
      have p2 : 2 * (8640 * (b : ℝ) ^ 2 * L ^ 4) * (1 / 2 : ℝ) ^ (h / 100) ≤
          17280 * (b : ℝ) ^ 2 * (K100 * Real.exp (-c_pm * Real.sqrt L)) := by
        calc
          2 * (8640 * (b : ℝ) ^ 2 * L ^ 4) * (1 / 2 : ℝ) ^ (h / 100)
            = 17280 * (b : ℝ) ^ 2 * (L ^ 4 * (1 / 2 : ℝ) ^ (h / 100)) := by ring
          _ ≤ 17280 * (b : ℝ) ^ 2 * (K100 * Real.exp (-c_pm * Real.sqrt L)) :=
              mul_le_mul_of_nonneg_left hK100_cpm (by positivity)
      calc
        2 * L ^ 2 * (1 / 2 : ℝ) ^ (h / 100) +
            2 * (8640 * (b : ℝ) ^ 2 * L ^ 4) * (1 / 2 : ℝ) ^ (h / 100)
          ≤ 2 * (K100 * Real.exp (-c_pm * Real.sqrt L)) +
              17280 * (b : ℝ) ^ 2 * (K100 * Real.exp (-c_pm * Real.sqrt L)) := add_le_add p1 p2
        _ = (2 + 17280 * (b : ℝ) ^ 2) * K100 * Real.exp (-c_pm * Real.sqrt L) := by ring
    calc
      |L ^ 2 * R_of b dstep σ ℓ r eps / ((box_of b dstep σ ℓ r).card : ℝ) -
          B_box b dstep σ ℓ r eps (P0_w b h) (P0_w b h) +
        (B_box b dstep σ ℓ r eps (M0_w b h) (M0_w b h) -
          sing_of b dstep hpos σ ℓ r eps * J_of b dstep σ ℓ r eps)|
        ≤ (2 * L ^ 2 * (1 / 2 : ℝ) ^ (h / 100)) +
            ((4 * C_cell * Real.exp (-c_cell * Real.sqrt L) +
              16 * B_ε ^ 2 * Real.exp ((Real.log 2 / 1000) * (h : ℝ)) * (1 / 2 : ℝ) ^ (h / 250) +
              16 * (2160 * (b : ℝ) ^ 2 * L ^ 2) * (1 / 2 : ℝ) ^ (h / 250)) +
              2 * (8640 * (b : ℝ) ^ 2 * L ^ 4) * (1 / 2 : ℝ) ^ (h / 100)) :=
          htri.trans (add_le_add hR_A hR_B)
      _ ≤ C_pm * Real.exp (-c_pm * Real.sqrt L) := by
          dsimp only [C_pm]
          linarith [h1, hBε_mul, h2, h3, hexp_pos]
  exact ⟨hW_main, hR_main⟩

end PCSphere
end
end SphMS
