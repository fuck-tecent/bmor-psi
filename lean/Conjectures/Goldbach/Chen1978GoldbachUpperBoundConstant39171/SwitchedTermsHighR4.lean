import Mathlib
import Conjectures.Goldbach.Chen1978GoldbachUpperBoundConstant39171.Defs
import Conjectures.Goldbach.Chen1978GoldbachUpperBoundConstant39171.WeightedInequalities
import Conjectures.Goldbach.Chen1978GoldbachUpperBoundConstant39171.MertensAndRough
import Conjectures.Goldbach.Chen1978GoldbachUpperBoundConstant39171.SwitchedSieveCore
import Conjectures.Goldbach.Chen1978GoldbachUpperBoundConstant39171.SwitchedTermsBase
import Conjectures.Goldbach.Chen1978GoldbachUpperBoundConstant39171.SwitchedTermsAux
import Conjectures.Goldbach.Chen1978GoldbachUpperBoundConstant39171.SwitchedTermsHighCore

open scoped BigOperators Classical
open Finset Filter

namespace Chen1978

/-!
# Evaluation of `r = 4` Switched Terms (`Γ₁₆..Γ₁₉`)
-/

/-- Upper bound for `Gamma16`: `p₁ < p₂ < p₃ < p₄` all in `[Y^{a₂}, Y^{a₃})`. -/
theorem switched_Gamma16_upper (k : ℕ) {a₂ a₃ ε : ℝ}
    (ha2 : (1 / 5 : ℝ) ≤ a₂) (h23 : a₂ < a₃) (ha3 : a₃ ≤ 10 / 21) (hε : 0 < ε) :
    ∃ N₁ : ℕ, 4 ≤ N₁ ∧ ∀ N : ℕ, N₁ ≤ N → Even N → ∀ spec : FactorSpec k N,
      ∑ d ∈ Finset.Icc 1 N, sigmaWeight N spec.Vs d *
        Gamma16 N d ((dBar N d) ^ a₂) ((dBar N d) ^ a₃) ≤
      (2 * (2 * ((1 / a₂) * (Real.log (a₃ / a₂)) ^ 4 / 24)) + ε) * Theta N spec.Vs := by
  set V_val : ℝ := (Real.log (a₃ / a₂)) ^ 4 / 24
  have hV_nn : 0 ≤ V_val := by
    have hL : 0 ≤ Real.log (a₃ / a₂) := Real.log_nonneg ((one_le_div (by linarith)).mpr h23.le)
    dsimp [V_val]; positivity
  obtain ⟨ε_R, hε_R, hε_R1, N_core, hNc4, hCore⟩ := switched_high_r4_core k (a_sift := a₂) (b_hi := a₃)
    (V_val := V_val) ha2 (by linarith) ha3 hV_nn hε
  obtain ⟨N_o4, hNo4, hO4⟩ := ordSum_primeBinY_Pmax_upper k 4 ha2 h23.le ha3 hε_R
  obtain ⟨N_o3, hNo3, hO3⟩ := ordSum_primeBinY_fixed_upper k 3 ha2 h23 zero_lt_one
  set N₁ : ℕ := max (max N_core N_o4) N_o3
  have hN₁4 : 4 ≤ N₁ := hNc4.trans ((le_max_left _ _).trans (le_max_left _ _))
  refine ⟨N₁, hN₁4, fun N hN hEven spec => ?_⟩
  have hN_c : N_core ≤ N := ((le_max_left _ _).trans (le_max_left _ _)).trans hN
  have hN_o4 : N_o4 ≤ N := ((le_max_right _ _).trans (le_max_left _ _)).trans hN
  have hN_o3 : N_o3 ≤ N := (le_max_right _ _).trans hN
  have hN4 : 4 ≤ N := hN₁4.trans hN
  have hN2 : 2 ≤ N := by omega
  have hNgt1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 1 < N)
  set η : ℝ := δ₀ ^ (1 + k) / 10
  have hη : 0 < η := div_pos (pow_pos δ₀_pos _) (by norm_num)
  set P_max := Pmax N spec.Vs a₃
  let S (d : ℕ) := siftBand N d ((dBar N d) ^ a₂) ((dBar N d) ^ a₃)
  let P3 (d : ℕ) : Finset (ℕ × ℕ × ℕ) :=
    (S d ×ˢ (S d ×ˢ S d)).filter (fun x => x.1 < x.2.1 ∧ x.2.1 < x.2.2)
  let B (d : ℕ) : Finset ℕ := (P3 d).image (fun x => x.1 * x.2.1 * x.2.2)
  let loCut (_ b : ℕ) : ℕ := maxPrimeFac b
  let innerBand (d b : ℕ) : Finset ℕ := (S d).filter (maxPrimeFac b < ·)
  have hP3_inj : ∀ d, Set.InjOn (fun x : ℕ × ℕ × ℕ => x.1 * x.2.1 * x.2.2) (P3 d : Set (ℕ × ℕ × ℕ)) := by
    intro d x hx y hy heq
    rcases Finset.mem_filter.mp hx with ⟨hxP, hx12, hx23⟩
    rcases Finset.mem_product.mp hxP with ⟨hx1, hx23P⟩
    rcases Finset.mem_product.mp hx23P with ⟨hx2, hx3⟩
    rcases Finset.mem_filter.mp hy with ⟨hyP, hy12, hy23⟩
    rcases Finset.mem_product.mp hyP with ⟨hy1, hy23P⟩
    rcases Finset.mem_product.mp hy23P with ⟨hy2, hy3⟩
    have h := prime_prod3_inj (mem_siftBand.mp hx1).1 (mem_siftBand.mp hx2).1 (mem_siftBand.mp hx3).1
      hx12 hx23 (mem_siftBand.mp hy1).1 (mem_siftBand.mp hy2).1 (mem_siftBand.mp hy3).1 hy12 hy23 heq
    exact Prod.ext h.1 (Prod.ext h.2.1 h.2.2)
  have hB_sum : ∀ d (f : ℕ → ℝ),
      ∑ b ∈ B d, f b =
        ∑ p₁ ∈ S d, ∑ p₂ ∈ (S d).filter (p₁ < ·), ∑ p₃ ∈ (S d).filter (p₂ < ·),
          f (p₁ * p₂ * p₃) := by
    intro d f
    dsimp only [B, P3]
    rw [Finset.sum_image (hP3_inj d), Finset.sum_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun p₁ _ => ?_
    rw [Finset.sum_product, Finset.sum_filter]
    refine Finset.sum_congr rfl fun p₂ _ => ?_
    by_cases h12 : p₁ < p₂
    · simp only [h12, true_and, ↓reduceIte]; rw [Finset.sum_filter]
    · simp [h12]
  have hLHS_eq :
      (∑ d ∈ Finset.Icc 1 N, sigmaWeight N spec.Vs d *
        Gamma16 N d ((dBar N d) ^ a₂) ((dBar N d) ^ a₃)) =
      ∑ d ∈ Finset.Icc 1 N, sigmaWeight N spec.Vs d *
        ∑ b ∈ B d, ∑ p ∈ innerBand d b, siftCount N (d * b * p) (maxPrimeFac b : ℝ) := by
    refine Finset.sum_congr rfl fun d _ => congrArg (sigmaWeight N spec.Vs d * ·) ?_
    unfold Gamma16; rw [hB_sum]
    refine Finset.sum_congr rfl fun p₁ hp₁ => Finset.sum_congr rfl fun p₂ hp₂ =>
      Finset.sum_congr rfl fun p₃ hp₃ => ?_
    rcases Finset.mem_filter.mp hp₂ with ⟨hp₂S, h12⟩
    rcases Finset.mem_filter.mp hp₃ with ⟨hp₃S, h23⟩
    have hmp := prime_prod3_maxPrimeFac (mem_siftBand.mp hp₁).1 (mem_siftBand.mp hp₂S).1
      (mem_siftBand.mp hp₃S).1 h12 h23
    dsimp only [innerBand]; rw [hmp]
    exact Finset.sum_congr rfl fun p₄ _ => by congr 1; ring
  rw [hLHS_eq]
  have hProps : ∀ d ∈ Finset.Icc 1 N, sigmaWeight N spec.Vs d ≠ 0 →
      ∀ b ∈ B d,
        1 ≤ b ∧ b.primeFactors.Nonempty ∧ b.primeFactors.card ≤ 5 ∧
        (∀ ℓ ∈ b.primeFactors, (N : ℝ) ^ η ≤ (ℓ : ℝ)) ∧
        (dBar N d) ^ a₂ ≤ (maxPrimeFac b : ℝ) ∧
        maxPrimeFac b ≤ loCut d b ∧
        (N : ℝ) ^ η ≤ (loCut d b : ℝ) ∧
        (loCut d b : ℝ) ≤ P_max ∧
        (∀ p ∈ innerBand d b, p.Prime ∧ loCut d b < p ∧ (p : ℝ) < P_max) := by
    intro d _ hsig b hbB
    rcases Finset.mem_image.mp hbB with ⟨⟨p₁, p₂, p₃⟩, hx, rfl⟩
    rcases Finset.mem_filter.mp hx with ⟨hxP, h12, h23⟩
    rcases Finset.mem_product.mp hxP with ⟨hp₁, hx23⟩
    rcases Finset.mem_product.mp hx23 with ⟨hp₂, hp₃⟩
    have h1P := (mem_siftBand.mp hp₁).1
    have h2P := (mem_siftBand.mp hp₂).1
    have h3P := (mem_siftBand.mp hp₃).1
    have hpf := prime_prod3_primeFactors h1P h2P h3P h12
    have hmp := prime_prod3_maxPrimeFac h1P h2P h3P h12 h23
    have hNη_le_Y : (N : ℝ) ^ η ≤ (dBar N d) ^ a₂ :=
      Y_rpow_ge_Neta hN2 spec hsig ha2
    have hP_lo := (Pmax_bounds_of_support hN2 spec hsig (b := a₃) (by linarith) (by linarith)).1
    refine ⟨Nat.mul_pos (Nat.mul_pos h1P.pos h2P.pos) h3P.pos, ?_, ?_, ?_, ?_, le_rfl, ?_, ?_, ?_⟩
    · rw [hpf]; exact ⟨p₁, by simp⟩
    · rw [hpf]
      exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ
        ((Finset.card_insert_le _ _).trans (by simp)))
    · intro ℓ hℓ; rw [hpf] at hℓ
      simp only [Finset.mem_insert, Finset.mem_singleton] at hℓ
      rcases hℓ with rfl | rfl | rfl
      · exact hNη_le_Y.trans (mem_siftBand.mp hp₁).2.2.2.1
      · exact hNη_le_Y.trans (mem_siftBand.mp hp₂).2.2.2.1
      · exact hNη_le_Y.trans (mem_siftBand.mp hp₃).2.2.2.1
    · rw [hmp]; exact (mem_siftBand.mp hp₃).2.2.2.1
    · dsimp only [loCut]; rw [hmp]; exact hNη_le_Y.trans (mem_siftBand.mp hp₃).2.2.2.1
    · dsimp only [loCut]; rw [hmp]; exact (mem_siftBand.mp hp₃).2.2.2.2.le.trans hP_lo
    · intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hpS, hlt⟩
      exact ⟨(mem_siftBand.mp hpS).1, hlt, lt_of_lt_of_le (mem_siftBand.mp hpS).2.2.2.2 hP_lo⟩
  have hBcard : ∀ d ∈ Finset.Icc 1 N, sigmaWeight N spec.Vs d ≠ 0 →
      ((B d).card : ℝ) ≤ P_max ^ 3 := by
    intro d _ hsig
    have hP_lo := (Pmax_bounds_of_support hN2 spec hsig (b := a₃) (by linarith) (by linarith)).1
    have hY_pos : 0 < dBar N d := lt_of_lt_of_le (Wlevel_pos k (by omega)) (dBar_ge_W hN2 spec hsig)
    have hS : ∀ p ∈ S d, 1 ≤ p ∧ (p : ℝ) < P_max := fun p hp =>
      ⟨(mem_siftBand.mp hp).1.one_le, lt_of_lt_of_le (mem_siftBand.mp hp).2.2.2.2 hP_lo⟩
    exact card_image_prod3_le (le_trans (Real.rpow_nonneg hY_pos.le _) hP_lo) hS hS hS
      (Finset.filter_subset _ _)
  have hBrecip : ∀ d ∈ Finset.Icc 1 N, sigmaWeight N spec.Vs d ≠ 0 →
      ∑ b ∈ B d, (1 : ℝ) / (b : ℝ) ≤ (1 + Real.log (N : ℝ)) ^ 5 := by
    intro d _ hsig
    rw [hB_sum]
    have hord : (∑ p₁ ∈ S d, ∑ p₂ ∈ (S d).filter (p₁ < ·), ∑ p₃ ∈ (S d).filter (p₂ < ·),
        (1 : ℝ) / ((p₁ * p₂ * p₃ : ℕ) : ℝ)) ≤
        ordSum 3 (primeBinY (dBar N d) a₂ a₃) (fun p => (1 : ℝ) / (p : ℝ)) := by
      have heq : (∑ p₁ ∈ S d, ∑ p₂ ∈ (S d).filter (p₁ < ·), ∑ p₃ ∈ (S d).filter (p₂ < ·),
          (1 : ℝ) / ((p₁ * p₂ * p₃ : ℕ) : ℝ)) =
          ordSum 3 (S d) (fun p => (1 : ℝ) / (p : ℝ)) := by
        rw [ordSum_three]
        exact Finset.sum_congr rfl fun p₁ _ => Finset.sum_congr rfl fun p₂ _ =>
          Finset.sum_congr rfl fun p₃ _ => by push_cast; ring
      rw [heq]
      exact ordSum_mono (fun _ => by positivity) 3 siftBand_subset_primeBinY'
    have h3 := hO3 N hN_o3 spec d hsig
    have hL_le : Real.log (a₃ / a₂) ≤ 2 := by
      have h1 : Real.log (a₃ / a₂) ≤ a₃ / a₂ - 1 := Real.log_le_sub_one_of_pos (div_pos (by linarith) (by linarith))
      have h2 : a₃ / a₂ ≤ 50 / 21 := by rw [div_le_iff₀ (by linarith)]; linarith
      linarith
    have hL_nn : 0 ≤ Real.log (a₃ / a₂) := Real.log_nonneg ((one_le_div (by linarith)).mpr h23.le)
    have hpow3 : (Real.log (a₃ / a₂)) ^ 3 / ((3 : ℕ).factorial : ℝ) + 1 ≤ 32 := by
      have hp : (Real.log (a₃ / a₂)) ^ 3 ≤ (2 : ℝ) ^ 3 := pow_le_pow_left₀ hL_nn hL_le 3
      norm_num [Nat.factorial] at hp ⊢; linarith
    exact hord.trans (h3.trans (hpow3.trans (thirty_two_le_one_add_log_pow5 hN4)))
  have hRfull : ∀ d ∈ Finset.Icc 1 N, sigmaWeight N spec.Vs d ≠ 0 →
      ∑ b ∈ B d,
        ∑ p ∈ (Finset.Icc 1 N).filter (fun p : ℕ =>
          p.Prime ∧ (loCut d b : ℝ) < (p : ℝ) ∧ (p : ℝ) < P_max),
          ((1 : ℝ) / (b : ℝ)) * ((1 : ℝ) / (p : ℝ)) ≤ V_val + ε_R := by
    intro d _ hsig
    have hY_gt1 : 1 < dBar N d :=
      lt_of_lt_of_le (Real.one_lt_rpow hNgt1 (pow_pos δ₀_pos _)) (dBar_ge_W hN2 spec hsig)
    have hP_lo := (Pmax_bounds_of_support hN2 spec hsig (b := a₃) (by linarith) (by linarith)).1
    have hP_pos : 0 < P_max := lt_of_lt_of_le (Real.rpow_pos_of_pos (by linarith) _) hP_lo
    set T := primeBinY (dBar N d) a₂ (Real.log P_max / Real.log (dBar N d))
    have hST : S d ⊆ T := siftBand_subset_primeBinY_Pmax hY_gt1 hP_pos hP_lo
    rw [hB_sum]
    have hstep : (∑ p₁ ∈ S d, ∑ p₂ ∈ (S d).filter (p₁ < ·), ∑ p₃ ∈ (S d).filter (p₂ < ·),
        ∑ p₄ ∈ (Finset.Icc 1 N).filter (fun p : ℕ =>
          p.Prime ∧ (loCut d (p₁ * p₂ * p₃) : ℝ) < (p : ℝ) ∧ (p : ℝ) < P_max),
          ((1 : ℝ) / ((p₁ * p₂ * p₃ : ℕ) : ℝ)) * ((1 : ℝ) / (p₄ : ℝ))) ≤
        ordSum 4 T (fun p => (1 : ℝ) / (p : ℝ)) := by
      rw [ordSum_four]
      have h1 : (∑ p₁ ∈ S d, ∑ p₂ ∈ (S d).filter (p₁ < ·), ∑ p₃ ∈ (S d).filter (p₂ < ·),
          ∑ p₄ ∈ (Finset.Icc 1 N).filter (fun p : ℕ =>
            p.Prime ∧ (loCut d (p₁ * p₂ * p₃) : ℝ) < (p : ℝ) ∧ (p : ℝ) < P_max),
            ((1 : ℝ) / ((p₁ * p₂ * p₃ : ℕ) : ℝ)) * ((1 : ℝ) / (p₄ : ℝ))) ≤
          ∑ p₁ ∈ S d, ∑ p₂ ∈ (S d).filter (p₁ < ·), ∑ p₃ ∈ (S d).filter (p₂ < ·),
            ∑ p₄ ∈ T.filter (p₃ < ·),
              (1 : ℝ) / (p₁ : ℝ) * ((1 : ℝ) / (p₂ : ℝ)) * ((1 : ℝ) / (p₃ : ℝ)) * ((1 : ℝ) / (p₄ : ℝ)) := by
        refine Finset.sum_le_sum fun p₁ hp₁ => Finset.sum_le_sum fun p₂ hp₂ =>
          Finset.sum_le_sum fun p₃ hp₃ => ?_
        rcases Finset.mem_filter.mp hp₂ with ⟨hp₂S, h12⟩
        rcases Finset.mem_filter.mp hp₃ with ⟨hp₃S, h23⟩
        have hmp := prime_prod3_maxPrimeFac (mem_siftBand.mp hp₁).1 (mem_siftBand.mp hp₂S).1
          (mem_siftBand.mp hp₃S).1 h12 h23
        have hsub : (Finset.Icc 1 N).filter (fun p : ℕ =>
            p.Prime ∧ (loCut d (p₁ * p₂ * p₃) : ℝ) < (p : ℝ) ∧ (p : ℝ) < P_max) ⊆ T.filter (p₃ < ·) := by
          intro p hp
          rcases Finset.mem_filter.mp hp with ⟨hpI, hpP, hlo, hpPmax⟩
          have hlo' : (p₃ : ℝ) < (p : ℝ) := by dsimp only [loCut] at hlo; rwa [hmp] at hlo
          exact Pset_subset_primeBinY_filter_gt hY_gt1 hP_pos (mem_siftBand.mp hp₃S).2.2.2.1
            (Finset.mem_filter.mpr ⟨hpI, hpP, hlo', hpPmax⟩)
        calc _ = ∑ p₄ ∈ (Finset.Icc 1 N).filter (fun p : ℕ =>
                p.Prime ∧ (loCut d (p₁ * p₂ * p₃) : ℝ) < (p : ℝ) ∧ (p : ℝ) < P_max),
                (1 : ℝ) / (p₁ : ℝ) * ((1 : ℝ) / (p₂ : ℝ)) * ((1 : ℝ) / (p₃ : ℝ)) * ((1 : ℝ) / (p₄ : ℝ)) :=
              Finset.sum_congr rfl fun _ _ => by push_cast; ring
          _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
      have h2 : (∑ p₁ ∈ S d, ∑ p₂ ∈ (S d).filter (p₁ < ·), ∑ p₃ ∈ (S d).filter (p₂ < ·),
            ∑ p₄ ∈ T.filter (p₃ < ·),
              (1 : ℝ) / (p₁ : ℝ) * ((1 : ℝ) / (p₂ : ℝ)) * ((1 : ℝ) / (p₃ : ℝ)) * ((1 : ℝ) / (p₄ : ℝ))) ≤
          ∑ p₁ ∈ T, ∑ p₂ ∈ T.filter (p₁ < ·), ∑ p₃ ∈ T.filter (p₂ < ·), ∑ p₄ ∈ T.filter (p₃ < ·),
            (1 : ℝ) / (p₁ : ℝ) * ((1 : ℝ) / (p₂ : ℝ)) * ((1 : ℝ) / (p₃ : ℝ)) * ((1 : ℝ) / (p₄ : ℝ)) := by
        refine (Finset.sum_le_sum fun p₁ _ => (Finset.sum_le_sum fun p₂ _ =>
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset_filter _ hST)
            fun _ _ _ => Finset.sum_nonneg fun _ _ => by positivity).trans
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset_filter _ hST)
            fun _ _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity)).trans
          (Finset.sum_le_sum_of_subset_of_nonneg hST fun _ _ _ =>
            Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity)
      exact h1.trans h2
    have h4 := hO4 N hN_o4 spec d hsig
    exact hstep.trans (h4.trans_eq (by dsimp [V_val]; norm_num [Nat.factorial]))
  have hfinal := hCore N hN_c hEven spec B loCut innerBand hProps hBcard hBrecip hRfull
  simpa only [V_val, mul_div_assoc] using hfinal

/-- Upper bound for `Gamma17`: `p₁ < p₂ < p₃` in `[Y^{a₂}, Y^{a₃})`, `p₄` in `[Y^{a₃}, Y^{a₄})`. -/
theorem switched_Gamma17_upper (k : ℕ) {a₂ a₃ a₄ ε : ℝ}
    (ha2 : (1 / 5 : ℝ) ≤ a₂) (h23 : a₂ < a₃) (h34 : a₃ ≤ a₄) (ha4 : a₄ ≤ 10 / 21) (hε : 0 < ε) :
    ∃ N₁ : ℕ, 4 ≤ N₁ ∧ ∀ N : ℕ, N₁ ≤ N → Even N → ∀ spec : FactorSpec k N,
      ∑ d ∈ Finset.Icc 1 N, sigmaWeight N spec.Vs d *
        Gamma17 N d ((dBar N d) ^ a₂) ((dBar N d) ^ a₃) ((dBar N d) ^ a₄) ≤
      (2 * (2 * ((1 / a₂) * (Real.log (a₃ / a₂)) ^ 3 / 6 * Real.log (a₄ / a₃))) + ε) * Theta N spec.Vs := by
  rcases eq_or_lt_of_le h34 with rfl | h34_lt
  · obtain ⟨N₀, hN₀4, hTh⟩ := Theta_pos_of_lower k
    refine ⟨N₀, hN₀4, fun N hN _ spec => ?_⟩
    have hzero : (∑ d ∈ Finset.Icc 1 N, sigmaWeight N spec.Vs d *
        Gamma17 N d ((dBar N d) ^ a₂) ((dBar N d) ^ a₃) ((dBar N d) ^ a₃)) = 0 :=
      Finset.sum_eq_zero fun d _ => by unfold Gamma17; simp [siftBand_empty_of_eq']
    rw [hzero, div_self (by linarith), Real.log_one]
    have hThp := hTh N hN spec
    have hcoef : (0 : ℝ) ≤ 2 * (2 * ((1 / a₂) * (Real.log (a₃ / a₂)) ^ 3 / 6 * 0)) + ε := by linarith
    exact mul_nonneg hcoef hThp.le
  · set A₀ : ℝ := (Real.log (a₃ / a₂)) ^ 3 / 6
    set B₀ : ℝ := Real.log (a₄ / a₃)
    have hA₀_nn : 0 ≤ A₀ := by
      have := Real.log_nonneg ((one_le_div (by linarith)).mpr h23.le)
      dsimp [A₀]; positivity
    have hB₀_nn : 0 ≤ B₀ := Real.log_nonneg ((one_le_div (by linarith)).mpr h34_lt.le)
    set V_val : ℝ := A₀ * B₀
    obtain ⟨ε_R, hε_R, hε_R1, N_core, hNc4, hCore⟩ := switched_high_r4_core k (a_sift := a₂) (b_hi := a₄)
      (V_val := V_val) ha2 (by linarith) ha4 (mul_nonneg hA₀_nn hB₀_nn) hε
    set δ : ℝ := min 1 (ε_R / (A₀ + B₀ + 2))
    have hδ : 0 < δ := lt_min zero_lt_one (by positivity)
    obtain ⟨N_o3, hNo3, hO3⟩ := ordSum_primeBinY_fixed_upper k 3 ha2 h23 hδ
    obtain ⟨N_p4, hNp4, hP4⟩ := primeBinY_recip_upper_of_le_Pmax k (a_min := 1 / 5) (b_hi := a₄)
      (ε := δ) (by norm_num) (by linarith) (by linarith) hδ
    set η : ℝ := δ₀ ^ (1 + k) / 10
    have hη : 0 < η := div_pos (pow_pos δ₀_pos _) (by norm_num)
    set N_eta : ℕ := max 4 (Nat.ceil ((2 : ℝ) ^ (η⁻¹)))
    set N₁ : ℕ := max (max N_core N_o3) (max N_p4 N_eta)
    have hN₁4 : 4 ≤ N₁ := hNc4.trans ((le_max_left _ _).trans (le_max_left _ _))
    refine ⟨N₁, hN₁4, fun N hN hEven spec => ?_⟩
    have hN_c : N_core ≤ N := ((le_max_left _ _).trans (le_max_left _ _)).trans hN
    have hN_o3 : N_o3 ≤ N := ((le_max_right _ _).trans (le_max_left _ _)).trans hN
    have hN_p4 : N_p4 ≤ N := ((le_max_left _ _).trans (le_max_right _ _)).trans hN
    have hN_eta : N_eta ≤ N := ((le_max_right _ _).trans (le_max_right _ _)).trans hN
    have hN4 : 4 ≤ N := hN₁4.trans hN
    have hN2 : 2 ≤ N := by omega
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    have hNgt1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 1 < N)
    have hNη_ge2 : (2 : ℝ) ≤ (N : ℝ) ^ η := by
      have h1 : (2 : ℝ) ^ (η⁻¹) ≤ (N : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hN_eta)
      calc (2 : ℝ) = ((2 : ℝ) ^ (η⁻¹)) ^ η := by
            rw [← Real.rpow_mul (by norm_num), inv_mul_cancel₀ hη.ne', Real.rpow_one]
        _ ≤ (N : ℝ) ^ η := Real.rpow_le_rpow (by positivity) h1 hη.le
    have hN2η_ge : (N : ℝ) ^ η + 1 ≤ (N : ℝ) ^ (2 * η) := by
      have hsq : (N : ℝ) ^ (2 * η) = (N : ℝ) ^ η * (N : ℝ) ^ η := by
        rw [← Real.rpow_add hNpos]; congr 1; ring
      nlinarith only [hNη_ge2, hsq]
    set P_max := Pmax N spec.Vs a₄
    let S23 (d : ℕ) := siftBand N d ((dBar N d) ^ a₂) ((dBar N d) ^ a₃)
    let S34 (d : ℕ) := siftBand N d ((dBar N d) ^ a₃) ((dBar N d) ^ a₄)
    let P3 (d : ℕ) : Finset (ℕ × ℕ × ℕ) :=
      (S23 d ×ˢ (S23 d ×ˢ S23 d)).filter (fun x => x.1 < x.2.1 ∧ x.2.1 < x.2.2)
    let B (d : ℕ) : Finset ℕ := (P3 d).image (fun x => x.1 * x.2.1 * x.2.2)
    let loCut (d _ : ℕ) : ℕ := Nat.ceil ((dBar N d) ^ a₃) - 1
    let innerBand (d _ : ℕ) : Finset ℕ := S34 d
    have hP3_inj : ∀ d, Set.InjOn (fun x : ℕ × ℕ × ℕ => x.1 * x.2.1 * x.2.2) (P3 d : Set (ℕ × ℕ × ℕ)) := by
      intro d x hx y hy heq
      rcases Finset.mem_filter.mp hx with ⟨hxP, hx12, hx23⟩
      rcases Finset.mem_product.mp hxP with ⟨hx1, hx23P⟩
      rcases Finset.mem_product.mp hx23P with ⟨hx2, hx3⟩
      rcases Finset.mem_filter.mp hy with ⟨hyP, hy12, hy23⟩
      rcases Finset.mem_product.mp hyP with ⟨hy1, hy23P⟩
      rcases Finset.mem_product.mp hy23P with ⟨hy2, hy3⟩
      have h := prime_prod3_inj (mem_siftBand.mp hx1).1 (mem_siftBand.mp hx2).1 (mem_siftBand.mp hx3).1
        hx12 hx23 (mem_siftBand.mp hy1).1 (mem_siftBand.mp hy2).1 (mem_siftBand.mp hy3).1 hy12 hy23 heq
      exact Prod.ext h.1 (Prod.ext h.2.1 h.2.2)
    have hB_sum : ∀ d (f : ℕ → ℝ),
        ∑ b ∈ B d, f b =
          ∑ p₁ ∈ S23 d, ∑ p₂ ∈ (S23 d).filter (p₁ < ·), ∑ p₃ ∈ (S23 d).filter (p₂ < ·),
            f (p₁ * p₂ * p₃) := by
      intro d f
      dsimp only [B, P3]
      rw [Finset.sum_image (hP3_inj d), Finset.sum_filter, Finset.sum_product]
      refine Finset.sum_congr rfl fun p₁ _ => ?_
      rw [Finset.sum_product, Finset.sum_filter]
      refine Finset.sum_congr rfl fun p₂ _ => ?_
      by_cases h12 : p₁ < p₂
      · simp only [h12, true_and, ↓reduceIte]; rw [Finset.sum_filter]
      · simp [h12]
    have hLHS_eq :
        (∑ d ∈ Finset.Icc 1 N, sigmaWeight N spec.Vs d *
          Gamma17 N d ((dBar N d) ^ a₂) ((dBar N d) ^ a₃) ((dBar N d) ^ a₄)) =
        ∑ d ∈ Finset.Icc 1 N, sigmaWeight N spec.Vs d *
          ∑ b ∈ B d, ∑ p ∈ innerBand d b, siftCount N (d * b * p) (maxPrimeFac b : ℝ) := by
      refine Finset.sum_congr rfl fun d _ => congrArg (sigmaWeight N spec.Vs d * ·) ?_
      unfold Gamma17; rw [hB_sum]
      refine Finset.sum_congr rfl fun p₁ hp₁ => Finset.sum_congr rfl fun p₂ hp₂ =>
        Finset.sum_congr rfl fun p₃ hp₃ => ?_
      rcases Finset.mem_filter.mp hp₂ with ⟨hp₂S, h12⟩
      rcases Finset.mem_filter.mp hp₃ with ⟨hp₃S, h23⟩
      have hmp := prime_prod3_maxPrimeFac (mem_siftBand.mp hp₁).1 (mem_siftBand.mp hp₂S).1
        (mem_siftBand.mp hp₃S).1 h12 h23
      dsimp only [innerBand]; rw [hmp]
      exact Finset.sum_congr rfl fun p₄ _ => by congr 1; ring
    rw [hLHS_eq]
    have hProps : ∀ d ∈ Finset.Icc 1 N, sigmaWeight N spec.Vs d ≠ 0 →
        ∀ b ∈ B d,
          1 ≤ b ∧ b.primeFactors.Nonempty ∧ b.primeFactors.card ≤ 5 ∧
          (∀ ℓ ∈ b.primeFactors, (N : ℝ) ^ η ≤ (ℓ : ℝ)) ∧
          (dBar N d) ^ a₂ ≤ (maxPrimeFac b : ℝ) ∧
          maxPrimeFac b ≤ loCut d b ∧
          (N : ℝ) ^ η ≤ (loCut d b : ℝ) ∧
          (loCut d b : ℝ) ≤ P_max ∧
          (∀ p ∈ innerBand d b, p.Prime ∧ loCut d b < p ∧ (p : ℝ) < P_max) := by
      intro d _ hsig b hbB
      rcases Finset.mem_image.mp hbB with ⟨⟨p₁, p₂, p₃⟩, hx, rfl⟩
      rcases Finset.mem_filter.mp hx with ⟨hxP, h12, h23⟩
      rcases Finset.mem_product.mp hxP with ⟨hp₁, hx23⟩
      rcases Finset.mem_product.mp hx23 with ⟨hp₂, hp₃⟩
      have h1P := (mem_siftBand.mp hp₁).1
      have h2P := (mem_siftBand.mp hp₂).1
      have h3P := (mem_siftBand.mp hp₃).1
      have hpf := prime_prod3_primeFactors h1P h2P h3P h12
      have hmp := prime_prod3_maxPrimeFac h1P h2P h3P h12 h23
      have hY_gt1 : 1 < dBar N d :=
        lt_of_lt_of_le (Real.one_lt_rpow hNgt1 (pow_pos δ₀_pos _)) (dBar_ge_W hN2 spec hsig)
      have hNη_le_Y2 : (N : ℝ) ^ η ≤ (dBar N d) ^ a₂ :=
        Y_rpow_ge_Neta hN2 spec hsig ha2
      have hY3_ge : (N : ℝ) ^ (2 * η) ≤ (dBar N d) ^ a₃ := by dsimp only [η]; exact Y_rpow_ge_N2eta hN2 spec hsig (by linarith)
      have hceil_ge1 : 1 ≤ Nat.ceil ((dBar N d) ^ a₃) := by
        have h2 : (2 : ℝ) ≤ (dBar N d) ^ a₃ := by linarith
        exact Nat.one_le_iff_ne_zero.mpr fun h0 => by have := Nat.ceil_eq_zero.mp h0; linarith
      have hP_lo := (Pmax_bounds_of_support hN2 spec hsig (b := a₄) (by linarith) (by linarith)).1
      refine ⟨Nat.mul_pos (Nat.mul_pos h1P.pos h2P.pos) h3P.pos, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hpf]; exact ⟨p₁, by simp⟩
      · rw [hpf]
        exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ
          ((Finset.card_insert_le _ _).trans (by simp)))
      · intro ℓ hℓ; rw [hpf] at hℓ
        simp only [Finset.mem_insert, Finset.mem_singleton] at hℓ
        rcases hℓ with rfl | rfl | rfl
        · exact hNη_le_Y2.trans (mem_siftBand.mp hp₁).2.2.2.1
        · exact hNη_le_Y2.trans (mem_siftBand.mp hp₂).2.2.2.1
        · exact hNη_le_Y2.trans (mem_siftBand.mp hp₃).2.2.2.1
      · rw [hmp]; exact (mem_siftBand.mp hp₃).2.2.2.1
      · dsimp only [loCut]; rw [hmp]
        exact Nat.le_sub_one_of_lt (Nat.lt_ceil.mpr (mem_siftBand.mp hp₃).2.2.2.2)
      · dsimp only [loCut]
        rw [Nat.cast_sub hceil_ge1, Nat.cast_one]
        have hc := Nat.le_ceil ((dBar N d) ^ a₃)
        linarith
      · dsimp only [loCut]
        rw [Nat.cast_sub hceil_ge1, Nat.cast_one]
        have hc := Nat.ceil_lt_add_one (Real.rpow_nonneg (by linarith : 0 ≤ dBar N d) a₃)
        have h34Y : (dBar N d) ^ a₃ ≤ (dBar N d) ^ a₄ := Real.rpow_le_rpow_of_exponent_le hY_gt1.le h34_lt.le
        linarith
      · intro p hp
        rcases mem_siftBand.mp hp with ⟨hpP, _, _, hp_lo, hp_hi⟩
        refine ⟨hpP, ?_, lt_of_lt_of_le hp_hi hP_lo⟩
        have hge : Nat.ceil ((dBar N d) ^ a₃) ≤ p := Nat.ceil_le.mpr hp_lo
        dsimp only [loCut]; omega
    have hBcard : ∀ d ∈ Finset.Icc 1 N, sigmaWeight N spec.Vs d ≠ 0 →
        ((B d).card : ℝ) ≤ P_max ^ 3 := by
      intro d _ hsig
      have hY_gt1 : 1 < dBar N d :=
        lt_of_lt_of_le (Real.one_lt_rpow hNgt1 (pow_pos δ₀_pos _)) (dBar_ge_W hN2 spec hsig)
      have hP_lo := (Pmax_bounds_of_support hN2 spec hsig (b := a₄) (by linarith) (by linarith)).1
      have h34Y : (dBar N d) ^ a₃ ≤ (dBar N d) ^ a₄ := Real.rpow_le_rpow_of_exponent_le hY_gt1.le h34_lt.le
      have hS : ∀ p ∈ S23 d, 1 ≤ p ∧ (p : ℝ) < P_max := fun p hp =>
        ⟨(mem_siftBand.mp hp).1.one_le, lt_of_lt_of_le (mem_siftBand.mp hp).2.2.2.2 (h34Y.trans hP_lo)⟩
      exact card_image_prod3_le (le_trans (Real.rpow_nonneg (by linarith : 0 ≤ dBar N d) _) hP_lo)
        hS hS hS (Finset.filter_subset _ _)
    have hB_ord3 : ∀ d, sigmaWeight N spec.Vs d ≠ 0 →
        ∑ b ∈ B d, (1 : ℝ) / (b : ℝ) ≤ A₀ + δ := by
      intro d hsig
      rw [hB_sum]
      have heq : (∑ p₁ ∈ S23 d, ∑ p₂ ∈ (S23 d).filter (p₁ < ·), ∑ p₃ ∈ (S23 d).filter (p₂ < ·),
          (1 : ℝ) / ((p₁ * p₂ * p₃ : ℕ) : ℝ)) =
          ordSum 3 (S23 d) (fun p => (1 : ℝ) / (p : ℝ)) := by
        rw [ordSum_three]
        exact Finset.sum_congr rfl fun p₁ _ => Finset.sum_congr rfl fun p₂ _ =>
          Finset.sum_congr rfl fun p₃ _ => by push_cast; ring
      rw [heq]
      refine (ordSum_mono (fun _ => by positivity) 3 siftBand_subset_primeBinY').trans ?_
      exact (hO3 N hN_o3 spec d hsig).trans_eq (by dsimp [A₀]; norm_num [Nat.factorial])
    have hBrecip : ∀ d ∈ Finset.Icc 1 N, sigmaWeight N spec.Vs d ≠ 0 →
        ∑ b ∈ B d, (1 : ℝ) / (b : ℝ) ≤ (1 + Real.log (N : ℝ)) ^ 5 := by
      intro d _ hsig
      have h1 := hB_ord3 d hsig
      have hδ1 : δ ≤ 1 := min_le_left _ _
      have hL_le : Real.log (a₃ / a₂) ≤ 2 := by
        have h1' : Real.log (a₃ / a₂) ≤ a₃ / a₂ - 1 := Real.log_le_sub_one_of_pos (div_pos (by linarith) (by linarith))
        have h2' : a₃ / a₂ ≤ 50 / 21 := by rw [div_le_iff₀ (by linarith)]; linarith
        linarith
      have hL_nn : 0 ≤ Real.log (a₃ / a₂) := Real.log_nonneg ((one_le_div (by linarith)).mpr h23.le)
      have hA_le : A₀ + δ ≤ 32 := by
        have hp : (Real.log (a₃ / a₂)) ^ 3 ≤ (2 : ℝ) ^ 3 := pow_le_pow_left₀ hL_nn hL_le 3
        dsimp [A₀]; norm_num at hp; linarith
      exact h1.trans (hA_le.trans (thirty_two_le_one_add_log_pow5 hN4))
    have hRfull : ∀ d ∈ Finset.Icc 1 N, sigmaWeight N spec.Vs d ≠ 0 →
        ∑ b ∈ B d,
          ∑ p ∈ (Finset.Icc 1 N).filter (fun p : ℕ =>
            p.Prime ∧ (loCut d b : ℝ) < (p : ℝ) ∧ (p : ℝ) < P_max),
            ((1 : ℝ) / (b : ℝ)) * ((1 : ℝ) / (p : ℝ)) ≤ V_val + ε_R := by
      intro d _ hsig
      have hY_gt1 : 1 < dBar N d :=
        lt_of_lt_of_le (Real.one_lt_rpow hNgt1 (pow_pos δ₀_pos _)) (dBar_ge_W hN2 spec hsig)
      have hP_lo := (Pmax_bounds_of_support hN2 spec hsig (b := a₄) (by linarith) (by linarith)).1
      have hP_pos : 0 < P_max := lt_of_lt_of_le (Real.rpow_pos_of_pos (by linarith) _) hP_lo
      set T34 := primeBinY (dBar N d) a₃ (Real.log P_max / Real.log (dBar N d))
      have hYa3_ge1 : 1 ≤ (dBar N d) ^ a₃ := Real.one_le_rpow hY_gt1.le (by linarith)
      have hPsub : (Finset.Icc 1 N).filter (fun p : ℕ =>
          p.Prime ∧ ((Nat.ceil ((dBar N d) ^ a₃) - 1 : ℕ) : ℝ) < (p : ℝ) ∧ (p : ℝ) < P_max) ⊆ T34 :=
        Pset_subset_primeBinY_of_ceil hY_gt1 hP_pos hYa3_ge1
      have hfac : (∑ b ∈ B d,
          ∑ p ∈ (Finset.Icc 1 N).filter (fun p : ℕ =>
            p.Prime ∧ (loCut d b : ℝ) < (p : ℝ) ∧ (p : ℝ) < P_max),
            ((1 : ℝ) / (b : ℝ)) * ((1 : ℝ) / (p : ℝ))) ≤
          (∑ b ∈ B d, (1 : ℝ) / (b : ℝ)) * (∑ p ∈ T34, (1 : ℝ) / (p : ℝ)) := by
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun b _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum_of_subset_of_nonneg hPsub fun _ _ _ => by positivity
      have hB_nn : 0 ≤ ∑ b ∈ B d, (1 : ℝ) / (b : ℝ) := Finset.sum_nonneg fun _ _ => by positivity
      have hT_nn : 0 ≤ ∑ p ∈ T34, (1 : ℝ) / (p : ℝ) := Finset.sum_nonneg fun _ _ => by positivity
      have hT_ub := (hP4 N hN_p4 spec d hsig a₃ (by linarith) h34_lt.le).2
      exact hfac.trans (mul_le_mul_add_eps hB_nn hT_nn hA₀_nn hB₀_nn hε_R rfl (hB_ord3 d hsig) hT_ub)
    have hfinal := hCore N hN_c hEven spec B loCut innerBand hProps hBcard hBrecip hRfull
    refine hfinal.trans_eq ?_
    dsimp only [V_val, A₀, B₀]; ring

/-- Upper bound for `Gamma18`: `p₁ < p₂` in `[Y^{a₂}, Y^{a₃})`, `p₃ < p₄` in `[Y^{a₃}, Y^{a₄})`. -/
theorem switched_Gamma18_upper (k : ℕ) {a₂ a₃ a₄ ε : ℝ}
    (ha2 : (1 / 5 : ℝ) ≤ a₂) (h23 : a₂ < a₃) (h34 : a₃ ≤ a₄) (ha4 : a₄ ≤ 10 / 21) (hε : 0 < ε) :
    ∃ N₁ : ℕ, 4 ≤ N₁ ∧ ∀ N : ℕ, N₁ ≤ N → Even N → ∀ spec : FactorSpec k N,
      ∑ d ∈ Finset.Icc 1 N, sigmaWeight N spec.Vs d *
        Gamma18 N d ((dBar N d) ^ a₂) ((dBar N d) ^ a₃) ((dBar N d) ^ a₄) ≤
      (2 * (2 * ((1 / a₃) * ((Real.log (a₃ / a₂)) ^ 2 / 2) * ((Real.log (a₄ / a₃)) ^ 2 / 2))) + ε) *
        Theta N spec.Vs := by
  rcases eq_or_lt_of_le h34 with rfl | h34_lt
  · obtain ⟨N₀, hN₀4, hTh⟩ := Theta_pos_of_lower k
    refine ⟨N₀, hN₀4, fun N hN _ spec => ?_⟩
    have hzero : (∑ d ∈ Finset.Icc 1 N, sigmaWeight N spec.Vs d *
        Gamma18 N d ((dBar N d) ^ a₂) ((dBar N d) ^ a₃) ((dBar N d) ^ a₃)) = 0 :=
      Finset.sum_eq_zero fun d _ => by unfold Gamma18; simp [siftBand_empty_of_eq']
    rw [hzero, div_self (by linarith), Real.log_one]
    have hThp := hTh N hN spec
    have hcoef : (0 : ℝ) ≤ 2 * (2 * ((1 / a₃) * ((Real.log (a₃ / a₂)) ^ 2 / 2) * ((0 : ℝ) ^ 2 / 2))) + ε := by
      norm_num; linarith
    exact mul_nonneg hcoef hThp.le
  · set A₀ : ℝ := (Real.log (a₃ / a₂)) ^ 2 / 2
    set B₀ : ℝ := (Real.log (a₄ / a₃)) ^ 2 / 2
    have hA₀_nn : 0 ≤ A₀ := by dsimp [A₀]; positivity
    have hB₀_nn : 0 ≤ B₀ := by dsimp [B₀]; positivity
    set V_val : ℝ := A₀ * B₀
    obtain ⟨ε_R, hε_R, hε_R1, N_core, hNc4, hCore⟩ := switched_high_r4_core k (a_sift := a₃) (b_hi := a₄)
      (V_val := V_val) (by linarith) (by linarith) ha4 (mul_nonneg hA₀_nn hB₀_nn) hε
    set δ : ℝ := min 1 (ε_R / (A₀ + B₀ + 2))
    have hδ : 0 < δ := lt_min zero_lt_one (by positivity)
    obtain ⟨N_o2a, hNo2a, hO2a⟩ := ordSum_primeBinY_fixed_upper k 2 ha2 h23 hδ
    obtain ⟨N_o2b, hNo2b, hO2b⟩ := ordSum_primeBinY_Pmax_upper k 2 (by linarith) h34_lt.le ha4 hδ
    obtain ⟨N_p1, hNp1, hP1⟩ := primeBinY_recip_fixed_upper k (by linarith) h34_lt zero_lt_one
    set N₁ : ℕ := max (max N_core N_o2a) (max N_o2b N_p1)
    have hN₁4 : 4 ≤ N₁ := hNc4.trans ((le_max_left _ _).trans (le_max_left _ _))
    refine ⟨N₁, hN₁4, fun N hN hEven spec => ?_⟩
    have hN_c : N_core ≤ N := ((le_max_left _ _).trans (le_max_left _ _)).trans hN
    have hN_o2a : N_o2a ≤ N := ((le_max_right _ _).trans (le_max_left _ _)).trans hN
    have hN_o2b : N_o2b ≤ N := ((le_max_left _ _).trans (le_max_right _ _)).trans hN
    have hN_p1 : N_p1 ≤ N := ((le_max_right _ _).trans (le_max_right _ _)).trans hN
    have hN4 : 4 ≤ N := hN₁4.trans hN
    have hN2 : 2 ≤ N := by omega
    have hNgt1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 1 < N)
    set η : ℝ := δ₀ ^ (1 + k) / 10
    have hη : 0 < η := div_pos (pow_pos δ₀_pos _) (by norm_num)
    set P_max := Pmax N spec.Vs a₄
    let S23 (d : ℕ) := siftBand N d ((dBar N d) ^ a₂) ((dBar N d) ^ a₃)
    let S34 (d : ℕ) := siftBand N d ((dBar N d) ^ a₃) ((dBar N d) ^ a₄)
    let P3 (d : ℕ) : Finset (ℕ × ℕ × ℕ) :=
      (S23 d ×ˢ (S23 d ×ˢ S34 d)).filter (fun x => x.1 < x.2.1)
    let B (d : ℕ) : Finset ℕ := (P3 d).image (fun x => x.1 * x.2.1 * x.2.2)
    let loCut (_ b : ℕ) : ℕ := maxPrimeFac b
    let innerBand (d b : ℕ) : Finset ℕ := (S34 d).filter (maxPrimeFac b < ·)
    have h23_lt : ∀ d {p₂ p₃ : ℕ}, p₂ ∈ S23 d → p₃ ∈ S34 d → p₂ < p₃ := fun d p₂ p₃ h2 h3 => by
      have := lt_of_lt_of_le (mem_siftBand.mp h2).2.2.2.2 (mem_siftBand.mp h3).2.2.2.1
      exact_mod_cast this
    have hP3_inj : ∀ d, Set.InjOn (fun x : ℕ × ℕ × ℕ => x.1 * x.2.1 * x.2.2) (P3 d : Set (ℕ × ℕ × ℕ)) := by
      intro d x hx y hy heq
      rcases Finset.mem_filter.mp hx with ⟨hxP, hx12⟩
      rcases Finset.mem_product.mp hxP with ⟨hx1, hx23P⟩
      rcases Finset.mem_product.mp hx23P with ⟨hx2, hx3⟩
      rcases Finset.mem_filter.mp hy with ⟨hyP, hy12⟩
      rcases Finset.mem_product.mp hyP with ⟨hy1, hy23P⟩
      rcases Finset.mem_product.mp hy23P with ⟨hy2, hy3⟩
      have h := prime_prod3_inj (mem_siftBand.mp hx1).1 (mem_siftBand.mp hx2).1 (mem_siftBand.mp hx3).1
        hx12 (h23_lt d hx2 hx3) (mem_siftBand.mp hy1).1 (mem_siftBand.mp hy2).1 (mem_siftBand.mp hy3).1
        hy12 (h23_lt d hy2 hy3) heq
      exact Prod.ext h.1 (Prod.ext h.2.1 h.2.2)
    have hB_sum : ∀ d (f : ℕ → ℝ),
        ∑ b ∈ B d, f b =
          ∑ p₁ ∈ S23 d, ∑ p₂ ∈ (S23 d).filter (p₁ < ·), ∑ p₃ ∈ S34 d, f (p₁ * p₂ * p₃) := by
      intro d f
      dsimp only [B, P3]
      rw [Finset.sum_image (hP3_inj d), Finset.sum_filter, Finset.sum_product]
      refine Finset.sum_congr rfl fun p₁ _ => ?_
      rw [Finset.sum_product, Finset.sum_filter]
      refine Finset.sum_congr rfl fun p₂ _ => ?_
      by_cases h12 : p₁ < p₂ <;> simp [h12]
    have hLHS_eq :
        (∑ d ∈ Finset.Icc 1 N, sigmaWeight N spec.Vs d *
          Gamma18 N d ((dBar N d) ^ a₂) ((dBar N d) ^ a₃) ((dBar N d) ^ a₄)) =
        ∑ d ∈ Finset.Icc 1 N, sigmaWeight N spec.Vs d *
          ∑ b ∈ B d, ∑ p ∈ innerBand d b, siftCount N (d * b * p) (maxPrimeFac b : ℝ) := by
      refine Finset.sum_congr rfl fun d _ => congrArg (sigmaWeight N spec.Vs d * ·) ?_
      unfold Gamma18; rw [hB_sum]
      refine Finset.sum_congr rfl fun p₁ hp₁ => Finset.sum_congr rfl fun p₂ hp₂ =>
        Finset.sum_congr rfl fun p₃ hp₃ => ?_
      rcases Finset.mem_filter.mp hp₂ with ⟨hp₂S, h12⟩
      have hmp := prime_prod3_maxPrimeFac (mem_siftBand.mp hp₁).1 (mem_siftBand.mp hp₂S).1
        (mem_siftBand.mp hp₃).1 h12 (h23_lt d hp₂S hp₃)
      dsimp only [innerBand]; rw [hmp]
      exact Finset.sum_congr rfl fun p₄ _ => by congr 1; ring
    rw [hLHS_eq]
    have hProps : ∀ d ∈ Finset.Icc 1 N, sigmaWeight N spec.Vs d ≠ 0 →
        ∀ b ∈ B d,
          1 ≤ b ∧ b.primeFactors.Nonempty ∧ b.primeFactors.card ≤ 5 ∧
          (∀ ℓ ∈ b.primeFactors, (N : ℝ) ^ η ≤ (ℓ : ℝ)) ∧
          (dBar N d) ^ a₃ ≤ (maxPrimeFac b : ℝ) ∧
          maxPrimeFac b ≤ loCut d b ∧
          (N : ℝ) ^ η ≤ (loCut d b : ℝ) ∧
          (loCut d b : ℝ) ≤ P_max ∧
          (∀ p ∈ innerBand d b, p.Prime ∧ loCut d b < p ∧ (p : ℝ) < P_max) := by
      intro d _ hsig b hbB
      rcases Finset.mem_image.mp hbB with ⟨⟨p₁, p₂, p₃⟩, hx, rfl⟩
      rcases Finset.mem_filter.mp hx with ⟨hxP, h12⟩
      rcases Finset.mem_product.mp hxP with ⟨hp₁, hx23⟩
      rcases Finset.mem_product.mp hx23 with ⟨hp₂, hp₃⟩
      have h1P := (mem_siftBand.mp hp₁).1
      have h2P := (mem_siftBand.mp hp₂).1
      have h3P := (mem_siftBand.mp hp₃).1
      have hpf := prime_prod3_primeFactors h1P h2P h3P h12
      have hmp := prime_prod3_maxPrimeFac h1P h2P h3P h12 (h23_lt d hp₂ hp₃)
      have hNη_le_Y2 : (N : ℝ) ^ η ≤ (dBar N d) ^ a₂ :=
        Y_rpow_ge_Neta hN2 spec hsig ha2
      have hNη_le_Y3 : (N : ℝ) ^ η ≤ (dBar N d) ^ a₃ :=
        Y_rpow_ge_Neta hN2 spec hsig (by linarith)
      have hP_lo := (Pmax_bounds_of_support hN2 spec hsig (b := a₄) (by linarith) (by linarith)).1
      refine ⟨Nat.mul_pos (Nat.mul_pos h1P.pos h2P.pos) h3P.pos, ?_, ?_, ?_, ?_, le_rfl, ?_, ?_, ?_⟩
      · rw [hpf]; exact ⟨p₁, by simp⟩
      · rw [hpf]
        exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ
          ((Finset.card_insert_le _ _).trans (by simp)))
      · intro ℓ hℓ; rw [hpf] at hℓ
        simp only [Finset.mem_insert, Finset.mem_singleton] at hℓ
        rcases hℓ with rfl | rfl | rfl
        · exact hNη_le_Y2.trans (mem_siftBand.mp hp₁).2.2.2.1
        · exact hNη_le_Y2.trans (mem_siftBand.mp hp₂).2.2.2.1
        · exact hNη_le_Y3.trans (mem_siftBand.mp hp₃).2.2.2.1
      · rw [hmp]; exact (mem_siftBand.mp hp₃).2.2.2.1
      · dsimp only [loCut]; rw [hmp]; exact hNη_le_Y3.trans (mem_siftBand.mp hp₃).2.2.2.1
      · dsimp only [loCut]; rw [hmp]; exact (mem_siftBand.mp hp₃).2.2.2.2.le.trans hP_lo
      · intro p hp
        rcases Finset.mem_filter.mp hp with ⟨hpS, hlt⟩
        exact ⟨(mem_siftBand.mp hpS).1, hlt, lt_of_lt_of_le (mem_siftBand.mp hpS).2.2.2.2 hP_lo⟩
    have hBcard : ∀ d ∈ Finset.Icc 1 N, sigmaWeight N spec.Vs d ≠ 0 →
        ((B d).card : ℝ) ≤ P_max ^ 3 := by
      intro d _ hsig
      have hY_gt1 : 1 < dBar N d :=
        lt_of_lt_of_le (Real.one_lt_rpow hNgt1 (pow_pos δ₀_pos _)) (dBar_ge_W hN2 spec hsig)
      have hP_lo := (Pmax_bounds_of_support hN2 spec hsig (b := a₄) (by linarith) (by linarith)).1
      have h34Y : (dBar N d) ^ a₃ ≤ (dBar N d) ^ a₄ := Real.rpow_le_rpow_of_exponent_le hY_gt1.le h34_lt.le
      have hS1 : ∀ p ∈ S23 d, 1 ≤ p ∧ (p : ℝ) < P_max := fun p hp =>
        ⟨(mem_siftBand.mp hp).1.one_le, lt_of_lt_of_le (mem_siftBand.mp hp).2.2.2.2 (h34Y.trans hP_lo)⟩
      have hS2 : ∀ p ∈ S34 d, 1 ≤ p ∧ (p : ℝ) < P_max := fun p hp =>
        ⟨(mem_siftBand.mp hp).1.one_le, lt_of_lt_of_le (mem_siftBand.mp hp).2.2.2.2 hP_lo⟩
      exact card_image_prod3_le (le_trans (Real.rpow_nonneg (by linarith : 0 ≤ dBar N d) _) hP_lo)
        hS1 hS1 hS2 (Finset.filter_subset _ _)
    have hBrecip : ∀ d ∈ Finset.Icc 1 N, sigmaWeight N spec.Vs d ≠ 0 →
        ∑ b ∈ B d, (1 : ℝ) / (b : ℝ) ≤ (1 + Real.log (N : ℝ)) ^ 5 := by
      intro d _ hsig
      rw [hB_sum]
      have hfac : (∑ p₁ ∈ S23 d, ∑ p₂ ∈ (S23 d).filter (p₁ < ·), ∑ p₃ ∈ S34 d,
          (1 : ℝ) / ((p₁ * p₂ * p₃ : ℕ) : ℝ)) =
          ordSum 2 (S23 d) (fun p => (1 : ℝ) / (p : ℝ)) * (∑ p₃ ∈ S34 d, (1 : ℝ) / (p₃ : ℝ)) := by
        rw [ordSum_two, Finset.sum_mul]
        refine Finset.sum_congr rfl fun p₁ _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun p₂ _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun p₃ _ => by push_cast; ring
      rw [hfac]
      have h1 : ordSum 2 (S23 d) (fun p => (1 : ℝ) / (p : ℝ)) ≤ A₀ + δ :=
        (ordSum_mono (fun _ => by positivity) 2 siftBand_subset_primeBinY').trans
          (hO2a N hN_o2a spec d hsig)
      have h2 : ∑ p₃ ∈ S34 d, (1 : ℝ) / (p₃ : ℝ) ≤ Real.log (a₄ / a₃) + 1 :=
        (Finset.sum_le_sum_of_subset_of_nonneg siftBand_subset_primeBinY' fun _ _ _ => by positivity).trans
          (hP1 N hN_p1 spec d hsig)
      have hL1 : Real.log (a₃ / a₂) ≤ 2 := by
        have := Real.log_le_sub_one_of_pos (div_pos (by linarith) (by linarith) : 0 < a₃ / a₂)
        have : a₃ / a₂ ≤ 50 / 21 := by rw [div_le_iff₀ (by linarith)]; linarith
        linarith
      have hL2 : Real.log (a₄ / a₃) ≤ 2 := by
        have := Real.log_le_sub_one_of_pos (div_pos (by linarith) (by linarith) : 0 < a₄ / a₃)
        have : a₄ / a₃ ≤ 50 / 21 := by rw [div_le_iff₀ (by linarith)]; linarith
        linarith
      have hA_le : A₀ + δ ≤ 3 := by
        have hL1_nn : 0 ≤ Real.log (a₃ / a₂) := Real.log_nonneg ((one_le_div (by linarith)).mpr h23.le)
        have hsq : (Real.log (a₃ / a₂)) ^ 2 ≤ 4 := by nlinarith only [hL1_nn, hL1]
        have hδ1 : δ ≤ 1 := min_le_left _ _
        dsimp [A₀]; linarith
      have hmul : ordSum 2 (S23 d) (fun p => (1 : ℝ) / (p : ℝ)) * (∑ p₃ ∈ S34 d, (1 : ℝ) / (p₃ : ℝ)) ≤ 9 := by
        have := mul_le_mul (h1.trans hA_le) (h2.trans (by linarith : Real.log (a₄ / a₃) + 1 ≤ 3))
          (Finset.sum_nonneg fun _ _ => by positivity) (by norm_num)
        linarith
      exact hmul.trans ((by norm_num : (9 : ℝ) ≤ 32).trans (thirty_two_le_one_add_log_pow5 hN4))
    have hRfull : ∀ d ∈ Finset.Icc 1 N, sigmaWeight N spec.Vs d ≠ 0 →
        ∑ b ∈ B d,
          ∑ p ∈ (Finset.Icc 1 N).filter (fun p : ℕ =>
            p.Prime ∧ (loCut d b : ℝ) < (p : ℝ) ∧ (p : ℝ) < P_max),
            ((1 : ℝ) / (b : ℝ)) * ((1 : ℝ) / (p : ℝ)) ≤ V_val + ε_R := by
      intro d _ hsig
      have hY_gt1 : 1 < dBar N d :=
        lt_of_lt_of_le (Real.one_lt_rpow hNgt1 (pow_pos δ₀_pos _)) (dBar_ge_W hN2 spec hsig)
      have hP_lo := (Pmax_bounds_of_support hN2 spec hsig (b := a₄) (by linarith) (by linarith)).1
      have hP_pos : 0 < P_max := lt_of_lt_of_le (Real.rpow_pos_of_pos (by linarith) _) hP_lo
      set T23 := primeBinY (dBar N d) a₂ a₃
      set T34 := primeBinY (dBar N d) a₃ (Real.log P_max / Real.log (dBar N d))
      have hST34 : S34 d ⊆ T34 := siftBand_subset_primeBinY_Pmax hY_gt1 hP_pos hP_lo
      rw [hB_sum]
      have hfac : (∑ p₁ ∈ S23 d, ∑ p₂ ∈ (S23 d).filter (p₁ < ·), ∑ p₃ ∈ S34 d,
          ∑ p₄ ∈ (Finset.Icc 1 N).filter (fun p : ℕ =>
            p.Prime ∧ (loCut d (p₁ * p₂ * p₃) : ℝ) < (p : ℝ) ∧ (p : ℝ) < P_max),
            ((1 : ℝ) / ((p₁ * p₂ * p₃ : ℕ) : ℝ)) * ((1 : ℝ) / (p₄ : ℝ))) ≤
          ordSum 2 T23 (fun p => (1 : ℝ) / (p : ℝ)) * ordSum 2 T34 (fun p => (1 : ℝ) / (p : ℝ)) := by
        have h1 : (∑ p₁ ∈ S23 d, ∑ p₂ ∈ (S23 d).filter (p₁ < ·), ∑ p₃ ∈ S34 d,
            ∑ p₄ ∈ (Finset.Icc 1 N).filter (fun p : ℕ =>
              p.Prime ∧ (loCut d (p₁ * p₂ * p₃) : ℝ) < (p : ℝ) ∧ (p : ℝ) < P_max),
              ((1 : ℝ) / ((p₁ * p₂ * p₃ : ℕ) : ℝ)) * ((1 : ℝ) / (p₄ : ℝ))) ≤
            ∑ p₁ ∈ S23 d, ∑ p₂ ∈ (S23 d).filter (p₁ < ·),
              ((1 : ℝ) / (p₁ : ℝ) * ((1 : ℝ) / (p₂ : ℝ))) * ordSum 2 T34 (fun p => (1 : ℝ) / (p : ℝ)) := by
          refine Finset.sum_le_sum fun p₁ hp₁ => Finset.sum_le_sum fun p₂ hp₂ => ?_
          rcases Finset.mem_filter.mp hp₂ with ⟨hp₂S, h12⟩
          rw [ordSum_two, Finset.mul_sum]
          have hinner : (∑ p₃ ∈ S34 d,
              ∑ p₄ ∈ (Finset.Icc 1 N).filter (fun p : ℕ =>
                p.Prime ∧ (loCut d (p₁ * p₂ * p₃) : ℝ) < (p : ℝ) ∧ (p : ℝ) < P_max),
                ((1 : ℝ) / ((p₁ * p₂ * p₃ : ℕ) : ℝ)) * ((1 : ℝ) / (p₄ : ℝ))) ≤
              ∑ p₃ ∈ S34 d, ((1 : ℝ) / (p₁ : ℝ) * ((1 : ℝ) / (p₂ : ℝ))) *
                ∑ p₄ ∈ T34.filter (p₃ < ·), (1 : ℝ) / (p₃ : ℝ) * ((1 : ℝ) / (p₄ : ℝ)) := by
            refine Finset.sum_le_sum fun p₃ hp₃ => ?_
            have hmp := prime_prod3_maxPrimeFac (mem_siftBand.mp hp₁).1 (mem_siftBand.mp hp₂S).1
              (mem_siftBand.mp hp₃).1 h12 (h23_lt d hp₂S hp₃)
            have hsub : (Finset.Icc 1 N).filter (fun p : ℕ =>
                p.Prime ∧ (loCut d (p₁ * p₂ * p₃) : ℝ) < (p : ℝ) ∧ (p : ℝ) < P_max) ⊆ T34.filter (p₃ < ·) := by
              intro p hp
              rcases Finset.mem_filter.mp hp with ⟨hpI, hpP, hlo, hpPmax⟩
              have hlo' : (p₃ : ℝ) < (p : ℝ) := by dsimp only [loCut] at hlo; rwa [hmp] at hlo
              exact Pset_subset_primeBinY_filter_gt hY_gt1 hP_pos (mem_siftBand.mp hp₃).2.2.2.1
                (Finset.mem_filter.mpr ⟨hpI, hpP, hlo', hpPmax⟩)
            rw [Finset.mul_sum]
            calc _ = ∑ p₄ ∈ (Finset.Icc 1 N).filter (fun p : ℕ =>
                  p.Prime ∧ (loCut d (p₁ * p₂ * p₃) : ℝ) < (p : ℝ) ∧ (p : ℝ) < P_max),
                  (1 : ℝ) / (p₁ : ℝ) * ((1 : ℝ) / (p₂ : ℝ)) * ((1 : ℝ) / (p₃ : ℝ) * ((1 : ℝ) / (p₄ : ℝ))) :=
                Finset.sum_congr rfl fun _ _ => by push_cast; ring
              _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
          exact hinner.trans (Finset.sum_le_sum_of_subset_of_nonneg hST34 fun _ _ _ =>
            mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => by positivity))
        refine h1.trans ?_
        have hpull : (∑ p₁ ∈ S23 d, ∑ p₂ ∈ (S23 d).filter (p₁ < ·),
            ((1 : ℝ) / (p₁ : ℝ) * ((1 : ℝ) / (p₂ : ℝ))) * ordSum 2 T34 (fun p => (1 : ℝ) / (p : ℝ))) =
            ordSum 2 (S23 d) (fun p => (1 : ℝ) / (p : ℝ)) * ordSum 2 T34 (fun p => (1 : ℝ) / (p : ℝ)) := by
          rw [ordSum_two (S23 d), Finset.sum_mul]
          refine Finset.sum_congr rfl fun _ _ => (Finset.sum_mul _ _ _).symm
        rw [hpull]
        exact mul_le_mul_of_nonneg_right
          (ordSum_mono (fun _ => by positivity) 2 siftBand_subset_primeBinY')
          (ordSum_nonneg 2 T34 _ fun _ _ => by positivity)
      have hA_ub : ordSum 2 T23 (fun p => (1 : ℝ) / (p : ℝ)) ≤ A₀ + δ :=
        hO2a N hN_o2a spec d hsig
      have hB_ub : ordSum 2 T34 (fun p => (1 : ℝ) / (p : ℝ)) ≤ B₀ + δ :=
        hO2b N hN_o2b spec d hsig
      exact hfac.trans (mul_le_mul_add_eps
        (ordSum_nonneg 2 T23 _ fun _ _ => by positivity)
        (ordSum_nonneg 2 T34 _ fun _ _ => by positivity) hA₀_nn hB₀_nn hε_R rfl hA_ub hB_ub)
    have hfinal := hCore N hN_c hEven spec B loCut innerBand hProps hBcard hBrecip hRfull
    refine hfinal.trans_eq ?_
    dsimp only [V_val, A₀, B₀]; ring

/-- Upper bound for `Gamma19`: `p₁` in `[Y^{a₁}, Y^{a₂})`, `p₂ < p₃ < p₄` in `[Y^{a₃}, Y^{a₄})`. -/
theorem switched_Gamma19_upper (k : ℕ) {a₁ a₂ a₃ a₄ ε : ℝ}
    (ha1 : (1 / 5 : ℝ) ≤ a₁) (h12 : a₁ < a₂) (h23 : a₂ < a₃) (h34 : a₃ ≤ a₄) (ha4 : a₄ ≤ 10 / 21)
    (hε : 0 < ε) :
    ∃ N₁ : ℕ, 4 ≤ N₁ ∧ ∀ N : ℕ, N₁ ≤ N → Even N → ∀ spec : FactorSpec k N,
      ∑ d ∈ Finset.Icc 1 N, sigmaWeight N spec.Vs d *
        Gamma19 N d ((dBar N d) ^ a₁) ((dBar N d) ^ a₂) ((dBar N d) ^ a₃) ((dBar N d) ^ a₄) ≤
      (2 * (2 * ((1 / a₃) * Real.log (a₂ / a₁) * ((Real.log (a₄ / a₃)) ^ 3 / 6))) + ε) *
        Theta N spec.Vs := by
  rcases eq_or_lt_of_le h34 with rfl | h34_lt
  · obtain ⟨N₀, hN₀4, hTh⟩ := Theta_pos_of_lower k
    refine ⟨N₀, hN₀4, fun N hN _ spec => ?_⟩
    have hzero : (∑ d ∈ Finset.Icc 1 N, sigmaWeight N spec.Vs d *
        Gamma19 N d ((dBar N d) ^ a₁) ((dBar N d) ^ a₂) ((dBar N d) ^ a₃) ((dBar N d) ^ a₃)) = 0 :=
      Finset.sum_eq_zero fun d _ => by unfold Gamma19; simp [siftBand_empty_of_eq']
    rw [hzero, div_self (by linarith), Real.log_one]
    have hThp := hTh N hN spec
    have hcoef : (0 : ℝ) ≤ 2 * (2 * ((1 / a₃) * Real.log (a₂ / a₁) * ((0 : ℝ) ^ 3 / 6))) + ε := by
      norm_num; linarith
    exact mul_nonneg hcoef hThp.le
  · set A₀ : ℝ := Real.log (a₂ / a₁)
    set B₀ : ℝ := (Real.log (a₄ / a₃)) ^ 3 / 6
    have hA₀_nn : 0 ≤ A₀ := Real.log_nonneg ((one_le_div (by linarith)).mpr h12.le)
    have hB₀_nn : 0 ≤ B₀ := by
      have := Real.log_nonneg ((one_le_div (by linarith)).mpr h34_lt.le)
      dsimp [B₀]; positivity
    set V_val : ℝ := A₀ * B₀
    obtain ⟨ε_R, hε_R, hε_R1, N_core, hNc4, hCore⟩ := switched_high_r4_core k (a_sift := a₃) (b_hi := a₄)
      (V_val := V_val) (by linarith) (by linarith) ha4 (mul_nonneg hA₀_nn hB₀_nn) hε
    set δ : ℝ := min 1 (ε_R / (A₀ + B₀ + 2))
    have hδ : 0 < δ := lt_min zero_lt_one (by positivity)
    obtain ⟨N_p1, hNp1, hP1⟩ := primeBinY_recip_fixed_upper k ha1 h12 hδ
    obtain ⟨N_o3, hNo3, hO3⟩ := ordSum_primeBinY_Pmax_upper k 3 (by linarith) h34_lt.le ha4 hδ
    obtain ⟨N_o2, hNo2, hO2⟩ := ordSum_primeBinY_fixed_upper k 2 (by linarith) h34_lt zero_lt_one
    set N₁ : ℕ := max (max N_core N_p1) (max N_o3 N_o2)
    have hN₁4 : 4 ≤ N₁ := hNc4.trans ((le_max_left _ _).trans (le_max_left _ _))
    refine ⟨N₁, hN₁4, fun N hN hEven spec => ?_⟩
    have hN_c : N_core ≤ N := ((le_max_left _ _).trans (le_max_left _ _)).trans hN
    have hN_p1 : N_p1 ≤ N := ((le_max_right _ _).trans (le_max_left _ _)).trans hN
    have hN_o3 : N_o3 ≤ N := ((le_max_left _ _).trans (le_max_right _ _)).trans hN
    have hN_o2 : N_o2 ≤ N := ((le_max_right _ _).trans (le_max_right _ _)).trans hN
    have hN4 : 4 ≤ N := hN₁4.trans hN
    have hN2 : 2 ≤ N := by omega
    have hNgt1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 1 < N)
    set η : ℝ := δ₀ ^ (1 + k) / 10
    have hη : 0 < η := div_pos (pow_pos δ₀_pos _) (by norm_num)
    set P_max := Pmax N spec.Vs a₄
    let S12 (d : ℕ) := siftBand N d ((dBar N d) ^ a₁) ((dBar N d) ^ a₂)
    let S34 (d : ℕ) := siftBand N d ((dBar N d) ^ a₃) ((dBar N d) ^ a₄)
    let P3 (d : ℕ) : Finset (ℕ × ℕ × ℕ) :=
      (S12 d ×ˢ (S34 d ×ˢ S34 d)).filter (fun x => x.2.1 < x.2.2)
    let B (d : ℕ) : Finset ℕ := (P3 d).image (fun x => x.1 * x.2.1 * x.2.2)
    let loCut (_ b : ℕ) : ℕ := maxPrimeFac b
    let innerBand (d b : ℕ) : Finset ℕ := (S34 d).filter (maxPrimeFac b < ·)
    have h12_lt : ∀ d, sigmaWeight N spec.Vs d ≠ 0 →
        ∀ {p₁ p₂ : ℕ}, p₁ ∈ S12 d → p₂ ∈ S34 d → p₁ < p₂ := fun d hsig p₁ p₂ h1 h2 => by
      have hY_gt1 : 1 < dBar N d :=
        lt_of_lt_of_le (Real.one_lt_rpow hNgt1 (pow_pos δ₀_pos _)) (dBar_ge_W hN2 spec hsig)
      have h23Y : (dBar N d) ^ a₂ ≤ (dBar N d) ^ a₃ := Real.rpow_le_rpow_of_exponent_le hY_gt1.le h23.le
      exact_mod_cast lt_of_lt_of_le (mem_siftBand.mp h1).2.2.2.2 (h23Y.trans (mem_siftBand.mp h2).2.2.2.1)
    have hP3_inj : ∀ d, sigmaWeight N spec.Vs d ≠ 0 →
        Set.InjOn (fun x : ℕ × ℕ × ℕ => x.1 * x.2.1 * x.2.2) (P3 d : Set (ℕ × ℕ × ℕ)) := by
      intro d hsig x hx y hy heq
      rcases Finset.mem_filter.mp hx with ⟨hxP, hx23⟩
      rcases Finset.mem_product.mp hxP with ⟨hx1, hx23P⟩
      rcases Finset.mem_product.mp hx23P with ⟨hx2, hx3⟩
      rcases Finset.mem_filter.mp hy with ⟨hyP, hy23⟩
      rcases Finset.mem_product.mp hyP with ⟨hy1, hy23P⟩
      rcases Finset.mem_product.mp hy23P with ⟨hy2, hy3⟩
      have h := prime_prod3_inj (mem_siftBand.mp hx1).1 (mem_siftBand.mp hx2).1 (mem_siftBand.mp hx3).1
        (h12_lt d hsig hx1 hx2) hx23 (mem_siftBand.mp hy1).1 (mem_siftBand.mp hy2).1
        (mem_siftBand.mp hy3).1 (h12_lt d hsig hy1 hy2) hy23 heq
      exact Prod.ext h.1 (Prod.ext h.2.1 h.2.2)
    have hB_sum : ∀ d, sigmaWeight N spec.Vs d ≠ 0 → ∀ (f : ℕ → ℝ),
        ∑ b ∈ B d, f b =
          ∑ p₁ ∈ S12 d, ∑ p₂ ∈ S34 d, ∑ p₃ ∈ (S34 d).filter (p₂ < ·), f (p₁ * p₂ * p₃) := by
      intro d hsig f
      dsimp only [B, P3]
      rw [Finset.sum_image (hP3_inj d hsig), Finset.sum_filter, Finset.sum_product]
      refine Finset.sum_congr rfl fun p₁ _ => ?_
      rw [Finset.sum_product]
      refine Finset.sum_congr rfl fun p₂ _ => ?_
      rw [Finset.sum_filter]
    have hLHS_eq :
        (∑ d ∈ Finset.Icc 1 N, sigmaWeight N spec.Vs d *
          Gamma19 N d ((dBar N d) ^ a₁) ((dBar N d) ^ a₂) ((dBar N d) ^ a₃) ((dBar N d) ^ a₄)) =
        ∑ d ∈ Finset.Icc 1 N, sigmaWeight N spec.Vs d *
          ∑ b ∈ B d, ∑ p ∈ innerBand d b, siftCount N (d * b * p) (maxPrimeFac b : ℝ) := by
      refine Finset.sum_congr rfl fun d _ => ?_
      by_cases hsig : sigmaWeight N spec.Vs d = 0
      · simp [hsig]
      · refine congrArg (sigmaWeight N spec.Vs d * ·) ?_
        unfold Gamma19; rw [hB_sum d hsig]
        refine Finset.sum_congr rfl fun p₁ hp₁ => Finset.sum_congr rfl fun p₂ hp₂ =>
          Finset.sum_congr rfl fun p₃ hp₃ => ?_
        rcases Finset.mem_filter.mp hp₃ with ⟨hp₃S, h23'⟩
        have hmp := prime_prod3_maxPrimeFac (mem_siftBand.mp hp₁).1 (mem_siftBand.mp hp₂).1
          (mem_siftBand.mp hp₃S).1 (h12_lt d hsig hp₁ hp₂) h23'
        dsimp only [innerBand]; rw [hmp]
        exact Finset.sum_congr rfl fun p₄ _ => by congr 1; ring
    rw [hLHS_eq]
    have hProps : ∀ d ∈ Finset.Icc 1 N, sigmaWeight N spec.Vs d ≠ 0 →
        ∀ b ∈ B d,
          1 ≤ b ∧ b.primeFactors.Nonempty ∧ b.primeFactors.card ≤ 5 ∧
          (∀ ℓ ∈ b.primeFactors, (N : ℝ) ^ η ≤ (ℓ : ℝ)) ∧
          (dBar N d) ^ a₃ ≤ (maxPrimeFac b : ℝ) ∧
          maxPrimeFac b ≤ loCut d b ∧
          (N : ℝ) ^ η ≤ (loCut d b : ℝ) ∧
          (loCut d b : ℝ) ≤ P_max ∧
          (∀ p ∈ innerBand d b, p.Prime ∧ loCut d b < p ∧ (p : ℝ) < P_max) := by
      intro d _ hsig b hbB
      rcases Finset.mem_image.mp hbB with ⟨⟨p₁, p₂, p₃⟩, hx, rfl⟩
      rcases Finset.mem_filter.mp hx with ⟨hxP, h23'⟩
      rcases Finset.mem_product.mp hxP with ⟨hp₁, hx23⟩
      rcases Finset.mem_product.mp hx23 with ⟨hp₂, hp₃⟩
      have h1P := (mem_siftBand.mp hp₁).1
      have h2P := (mem_siftBand.mp hp₂).1
      have h3P := (mem_siftBand.mp hp₃).1
      have hpf := prime_prod3_primeFactors h1P h2P h3P (h12_lt d hsig hp₁ hp₂)
      have hmp := prime_prod3_maxPrimeFac h1P h2P h3P (h12_lt d hsig hp₁ hp₂) h23'
      have hNη_le_Y1 : (N : ℝ) ^ η ≤ (dBar N d) ^ a₁ :=
        Y_rpow_ge_Neta hN2 spec hsig ha1
      have hNη_le_Y3 : (N : ℝ) ^ η ≤ (dBar N d) ^ a₃ :=
        Y_rpow_ge_Neta hN2 spec hsig (by linarith)
      have hP_lo := (Pmax_bounds_of_support hN2 spec hsig (b := a₄) (by linarith) (by linarith)).1
      refine ⟨Nat.mul_pos (Nat.mul_pos h1P.pos h2P.pos) h3P.pos, ?_, ?_, ?_, ?_, le_rfl, ?_, ?_, ?_⟩
      · rw [hpf]; exact ⟨p₁, by simp⟩
      · rw [hpf]
        exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ
          ((Finset.card_insert_le _ _).trans (by simp)))
      · intro ℓ hℓ; rw [hpf] at hℓ
        simp only [Finset.mem_insert, Finset.mem_singleton] at hℓ
        rcases hℓ with rfl | rfl | rfl
        · exact hNη_le_Y1.trans (mem_siftBand.mp hp₁).2.2.2.1
        · exact hNη_le_Y3.trans (mem_siftBand.mp hp₂).2.2.2.1
        · exact hNη_le_Y3.trans (mem_siftBand.mp hp₃).2.2.2.1
      · rw [hmp]; exact (mem_siftBand.mp hp₃).2.2.2.1
      · dsimp only [loCut]; rw [hmp]; exact hNη_le_Y3.trans (mem_siftBand.mp hp₃).2.2.2.1
      · dsimp only [loCut]; rw [hmp]; exact (mem_siftBand.mp hp₃).2.2.2.2.le.trans hP_lo
      · intro p hp
        rcases Finset.mem_filter.mp hp with ⟨hpS, hlt⟩
        exact ⟨(mem_siftBand.mp hpS).1, hlt, lt_of_lt_of_le (mem_siftBand.mp hpS).2.2.2.2 hP_lo⟩
    have hBcard : ∀ d ∈ Finset.Icc 1 N, sigmaWeight N spec.Vs d ≠ 0 →
        ((B d).card : ℝ) ≤ P_max ^ 3 := by
      intro d _ hsig
      have hY_gt1 : 1 < dBar N d :=
        lt_of_lt_of_le (Real.one_lt_rpow hNgt1 (pow_pos δ₀_pos _)) (dBar_ge_W hN2 spec hsig)
      have hP_lo := (Pmax_bounds_of_support hN2 spec hsig (b := a₄) (by linarith) (by linarith)).1
      have h24Y : (dBar N d) ^ a₂ ≤ (dBar N d) ^ a₄ :=
        Real.rpow_le_rpow_of_exponent_le hY_gt1.le (by linarith)
      have hS1 : ∀ p ∈ S12 d, 1 ≤ p ∧ (p : ℝ) < P_max := fun p hp =>
        ⟨(mem_siftBand.mp hp).1.one_le, lt_of_lt_of_le (mem_siftBand.mp hp).2.2.2.2 (h24Y.trans hP_lo)⟩
      have hS2 : ∀ p ∈ S34 d, 1 ≤ p ∧ (p : ℝ) < P_max := fun p hp =>
        ⟨(mem_siftBand.mp hp).1.one_le, lt_of_lt_of_le (mem_siftBand.mp hp).2.2.2.2 hP_lo⟩
      exact card_image_prod3_le (le_trans (Real.rpow_nonneg (by linarith : 0 ≤ dBar N d) _) hP_lo)
        hS1 hS2 hS2 (Finset.filter_subset _ _)
    have hBrecip : ∀ d ∈ Finset.Icc 1 N, sigmaWeight N spec.Vs d ≠ 0 →
        ∑ b ∈ B d, (1 : ℝ) / (b : ℝ) ≤ (1 + Real.log (N : ℝ)) ^ 5 := by
      intro d _ hsig
      rw [hB_sum d hsig]
      have hfac : (∑ p₁ ∈ S12 d, ∑ p₂ ∈ S34 d, ∑ p₃ ∈ (S34 d).filter (p₂ < ·),
          (1 : ℝ) / ((p₁ * p₂ * p₃ : ℕ) : ℝ)) =
          (∑ p₁ ∈ S12 d, (1 : ℝ) / (p₁ : ℝ)) * ordSum 2 (S34 d) (fun p => (1 : ℝ) / (p : ℝ)) := by
        rw [ordSum_two, Finset.sum_mul]
        refine Finset.sum_congr rfl fun p₁ _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun p₂ _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun p₃ _ => by push_cast; ring
      rw [hfac]
      have h1 : ∑ p₁ ∈ S12 d, (1 : ℝ) / (p₁ : ℝ) ≤ A₀ + δ :=
        (Finset.sum_le_sum_of_subset_of_nonneg siftBand_subset_primeBinY' fun _ _ _ => by positivity).trans
          (hP1 N hN_p1 spec d hsig)
      have h2 : ordSum 2 (S34 d) (fun p => (1 : ℝ) / (p : ℝ)) ≤
          (Real.log (a₄ / a₃)) ^ 2 / 2 + 1 :=
        (ordSum_mono (fun _ => by positivity) 2 siftBand_subset_primeBinY').trans
          ((hO2 N hN_o2 spec d hsig).trans_eq (by norm_num [Nat.factorial]))
      have hL1 : A₀ ≤ 2 := by
        have := Real.log_le_sub_one_of_pos (div_pos (by linarith) (by linarith) : 0 < a₂ / a₁)
        have : a₂ / a₁ ≤ 50 / 21 := by rw [div_le_iff₀ (by linarith)]; linarith
        dsimp [A₀]; linarith
      have hL2 : Real.log (a₄ / a₃) ≤ 2 := by
        have := Real.log_le_sub_one_of_pos (div_pos (by linarith) (by linarith) : 0 < a₄ / a₃)
        have : a₄ / a₃ ≤ 50 / 21 := by rw [div_le_iff₀ (by linarith)]; linarith
        linarith
      have hL2_nn : 0 ≤ Real.log (a₄ / a₃) := Real.log_nonneg ((one_le_div (by linarith)).mpr h34_lt.le)
      have h2_le : (Real.log (a₄ / a₃)) ^ 2 / 2 + 1 ≤ 3 := by
        have hsq : (Real.log (a₄ / a₃)) ^ 2 ≤ 4 := by nlinarith only [hL2_nn, hL2]
        linarith
      have hδ1 : δ ≤ 1 := min_le_left _ _
      have hmul : (∑ p₁ ∈ S12 d, (1 : ℝ) / (p₁ : ℝ)) * ordSum 2 (S34 d) (fun p => (1 : ℝ) / (p : ℝ)) ≤ 9 := by
        have := mul_le_mul (h1.trans (by linarith : A₀ + δ ≤ 3)) (h2.trans h2_le)
          (ordSum_nonneg 2 _ _ fun _ _ => by positivity) (by norm_num)
        linarith
      exact hmul.trans ((by norm_num : (9 : ℝ) ≤ 32).trans (thirty_two_le_one_add_log_pow5 hN4))
    have hRfull : ∀ d ∈ Finset.Icc 1 N, sigmaWeight N spec.Vs d ≠ 0 →
        ∑ b ∈ B d,
          ∑ p ∈ (Finset.Icc 1 N).filter (fun p : ℕ =>
            p.Prime ∧ (loCut d b : ℝ) < (p : ℝ) ∧ (p : ℝ) < P_max),
            ((1 : ℝ) / (b : ℝ)) * ((1 : ℝ) / (p : ℝ)) ≤ V_val + ε_R := by
      intro d _ hsig
      have hY_gt1 : 1 < dBar N d :=
        lt_of_lt_of_le (Real.one_lt_rpow hNgt1 (pow_pos δ₀_pos _)) (dBar_ge_W hN2 spec hsig)
      have hP_lo := (Pmax_bounds_of_support hN2 spec hsig (b := a₄) (by linarith) (by linarith)).1
      have hP_pos : 0 < P_max := lt_of_lt_of_le (Real.rpow_pos_of_pos (by linarith) _) hP_lo
      set T12 := primeBinY (dBar N d) a₁ a₂
      set T34 := primeBinY (dBar N d) a₃ (Real.log P_max / Real.log (dBar N d))
      have hST34 : S34 d ⊆ T34 := siftBand_subset_primeBinY_Pmax hY_gt1 hP_pos hP_lo
      rw [hB_sum d hsig]
      have hfac : (∑ p₁ ∈ S12 d, ∑ p₂ ∈ S34 d, ∑ p₃ ∈ (S34 d).filter (p₂ < ·),
          ∑ p₄ ∈ (Finset.Icc 1 N).filter (fun p : ℕ =>
            p.Prime ∧ (loCut d (p₁ * p₂ * p₃) : ℝ) < (p : ℝ) ∧ (p : ℝ) < P_max),
            ((1 : ℝ) / ((p₁ * p₂ * p₃ : ℕ) : ℝ)) * ((1 : ℝ) / (p₄ : ℝ))) ≤
          (∑ p₁ ∈ T12, (1 : ℝ) / (p₁ : ℝ)) * ordSum 3 T34 (fun p => (1 : ℝ) / (p : ℝ)) := by
        have h1 : (∑ p₁ ∈ S12 d, ∑ p₂ ∈ S34 d, ∑ p₃ ∈ (S34 d).filter (p₂ < ·),
            ∑ p₄ ∈ (Finset.Icc 1 N).filter (fun p : ℕ =>
              p.Prime ∧ (loCut d (p₁ * p₂ * p₃) : ℝ) < (p : ℝ) ∧ (p : ℝ) < P_max),
              ((1 : ℝ) / ((p₁ * p₂ * p₃ : ℕ) : ℝ)) * ((1 : ℝ) / (p₄ : ℝ))) ≤
            ∑ p₁ ∈ S12 d, ((1 : ℝ) / (p₁ : ℝ)) * ordSum 3 T34 (fun p => (1 : ℝ) / (p : ℝ)) := by
          refine Finset.sum_le_sum fun p₁ hp₁ => ?_
          rw [ordSum_three, Finset.mul_sum]
          have hinner : (∑ p₂ ∈ S34 d, ∑ p₃ ∈ (S34 d).filter (p₂ < ·),
              ∑ p₄ ∈ (Finset.Icc 1 N).filter (fun p : ℕ =>
                p.Prime ∧ (loCut d (p₁ * p₂ * p₃) : ℝ) < (p : ℝ) ∧ (p : ℝ) < P_max),
                ((1 : ℝ) / ((p₁ * p₂ * p₃ : ℕ) : ℝ)) * ((1 : ℝ) / (p₄ : ℝ))) ≤
              ∑ p₂ ∈ S34 d, ((1 : ℝ) / (p₁ : ℝ)) * ∑ p₃ ∈ T34.filter (p₂ < ·),
                ∑ p₄ ∈ T34.filter (p₃ < ·),
                  (1 : ℝ) / (p₂ : ℝ) * ((1 : ℝ) / (p₃ : ℝ)) * ((1 : ℝ) / (p₄ : ℝ)) := by
            refine Finset.sum_le_sum fun p₂ hp₂ => ?_
            rw [Finset.mul_sum]
            have hinner2 : (∑ p₃ ∈ (S34 d).filter (p₂ < ·),
                ∑ p₄ ∈ (Finset.Icc 1 N).filter (fun p : ℕ =>
                  p.Prime ∧ (loCut d (p₁ * p₂ * p₃) : ℝ) < (p : ℝ) ∧ (p : ℝ) < P_max),
                  ((1 : ℝ) / ((p₁ * p₂ * p₃ : ℕ) : ℝ)) * ((1 : ℝ) / (p₄ : ℝ))) ≤
                ∑ p₃ ∈ (S34 d).filter (p₂ < ·), ((1 : ℝ) / (p₁ : ℝ)) *
                  ∑ p₄ ∈ T34.filter (p₃ < ·),
                    (1 : ℝ) / (p₂ : ℝ) * ((1 : ℝ) / (p₃ : ℝ)) * ((1 : ℝ) / (p₄ : ℝ)) := by
              refine Finset.sum_le_sum fun p₃ hp₃ => ?_
              rcases Finset.mem_filter.mp hp₃ with ⟨hp₃S, h23'⟩
              have hmp := prime_prod3_maxPrimeFac (mem_siftBand.mp hp₁).1 (mem_siftBand.mp hp₂).1
                (mem_siftBand.mp hp₃S).1 (h12_lt d hsig hp₁ hp₂) h23'
              have hsub : (Finset.Icc 1 N).filter (fun p : ℕ =>
                  p.Prime ∧ (loCut d (p₁ * p₂ * p₃) : ℝ) < (p : ℝ) ∧ (p : ℝ) < P_max) ⊆ T34.filter (p₃ < ·) := by
                intro p hp
                rcases Finset.mem_filter.mp hp with ⟨hpI, hpP, hlo, hpPmax⟩
                have hlo' : (p₃ : ℝ) < (p : ℝ) := by dsimp only [loCut] at hlo; rwa [hmp] at hlo
                exact Pset_subset_primeBinY_filter_gt hY_gt1 hP_pos (mem_siftBand.mp hp₃S).2.2.2.1
                  (Finset.mem_filter.mpr ⟨hpI, hpP, hlo', hpPmax⟩)
              rw [Finset.mul_sum]
              calc _ = ∑ p₄ ∈ (Finset.Icc 1 N).filter (fun p : ℕ =>
                    p.Prime ∧ (loCut d (p₁ * p₂ * p₃) : ℝ) < (p : ℝ) ∧ (p : ℝ) < P_max),
                    (1 : ℝ) / (p₁ : ℝ) * ((1 : ℝ) / (p₂ : ℝ) * ((1 : ℝ) / (p₃ : ℝ)) * ((1 : ℝ) / (p₄ : ℝ))) :=
                  Finset.sum_congr rfl fun _ _ => by push_cast; ring
                _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
            exact hinner2.trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset_filter _ hST34)
              fun _ _ _ => mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => by positivity))
          exact hinner.trans (Finset.sum_le_sum_of_subset_of_nonneg hST34 fun _ _ _ =>
            mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity))
        refine h1.trans ?_
        rw [← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right
          (Finset.sum_le_sum_of_subset_of_nonneg siftBand_subset_primeBinY' fun _ _ _ => by positivity)
          (ordSum_nonneg 3 T34 _ fun _ _ => by positivity)
      have hA_ub : ∑ p₁ ∈ T12, (1 : ℝ) / (p₁ : ℝ) ≤ A₀ + δ := hP1 N hN_p1 spec d hsig
      have hB_ub : ordSum 3 T34 (fun p => (1 : ℝ) / (p : ℝ)) ≤ B₀ + δ :=
        (hO3 N hN_o3 spec d hsig).trans_eq (by dsimp [B₀]; norm_num [Nat.factorial])
      exact hfac.trans (mul_le_mul_add_eps
        (Finset.sum_nonneg fun _ _ => by positivity)
        (ordSum_nonneg 3 T34 _ fun _ _ => by positivity) hA₀_nn hB₀_nn hε_R rfl hA_ub hB_ub)
    have hfinal := hCore N hN_c hEven spec B loCut innerBand hProps hBcard hBrecip hRfull
    refine hfinal.trans_eq ?_
    dsimp only [V_val, A₀, B₀]; ring


end Chen1978
