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
# Evaluation of `r = 5, 6` Switched Terms (`Γ₂₀`, `Γ₂₁`)
-/

/-- Upper bound for `Gamma20`: `p₁` in `[Y^{a₂}, Y^{a₃})`, `p₂ < p₃ < p₄ < p₅` in `[Y^{a₃}, Y^{a₄})`. -/
theorem switched_Gamma20_upper (k : ℕ) {a₂ a₃ a₄ ε : ℝ}
    (ha2 : (1 / 5 : ℝ) ≤ a₂) (h23 : a₂ < a₃) (h34 : a₃ ≤ a₄) (ha4 : a₄ ≤ 10 / 21) (hε : 0 < ε) :
    ∃ N₁ : ℕ, 4 ≤ N₁ ∧ ∀ N : ℕ, N₁ ≤ N → Even N → ∀ spec : FactorSpec k N,
      ∑ d ∈ Finset.Icc 1 N, sigmaWeight N spec.Vs d *
        Gamma20 N d ((dBar N d) ^ a₂) ((dBar N d) ^ a₃) ((dBar N d) ^ a₄) ≤
      (2 * (2 * ((1 / a₃) * Real.log (a₃ / a₂) * ((Real.log (a₄ / a₃)) ^ 4 / 24)) +
        2 * (Real.log (a₃ / a₂) * ((Real.log (a₄ / a₃)) ^ 3 / 6) * (1 / a₃))) + ε) *
        Theta N spec.Vs := by
  rcases eq_or_lt_of_le h34 with rfl | h34_lt
  · obtain ⟨N₀, hN₀4, hTh⟩ := Theta_pos_of_lower k
    refine ⟨N₀, hN₀4, fun N hN _ spec => ?_⟩
    have hzero : (∑ d ∈ Finset.Icc 1 N, sigmaWeight N spec.Vs d *
        Gamma20 N d ((dBar N d) ^ a₂) ((dBar N d) ^ a₃) ((dBar N d) ^ a₃)) = 0 :=
      Finset.sum_eq_zero fun d _ => by unfold Gamma20; simp [siftBand_empty_of_eq']
    rw [hzero, div_self (by linarith), Real.log_one]
    have hThp := hTh N hN spec
    have hcoef : (0 : ℝ) ≤ 2 * (2 * ((1 / a₃) * Real.log (a₃ / a₂) * ((0 : ℝ) ^ 4 / 24)) +
        2 * (Real.log (a₃ / a₂) * ((0 : ℝ) ^ 3 / 6) * (1 / a₃))) + ε := by
      norm_num; linarith
    exact mul_nonneg hcoef hThp.le
  · set A₀ : ℝ := Real.log (a₃ / a₂)
    set Bf₀ : ℝ := (Real.log (a₄ / a₃)) ^ 4 / 24
    set Bp₀ : ℝ := (Real.log (a₄ / a₃)) ^ 3 / 6
    have hA₀_nn : 0 ≤ A₀ := Real.log_nonneg ((one_le_div (by linarith)).mpr h23.le)
    have hL34_nn : 0 ≤ Real.log (a₄ / a₃) := Real.log_nonneg ((one_le_div (by linarith)).mpr h34_lt.le)
    have hBf₀_nn : 0 ≤ Bf₀ := by dsimp [Bf₀]; positivity
    have hBp₀_nn : 0 ≤ Bp₀ := by dsimp [Bp₀]; positivity
    set V_full : ℝ := A₀ * Bf₀
    set V_pref : ℝ := A₀ * Bp₀
    obtain ⟨ε_R, hε_R, hε_R1, N_core, hNc4, hCore⟩ := switched_high_r56_core k (a_sift := a₃) (b_hi := a₄)
      (V_full := V_full) (V_pref := V_pref) (by linarith) (by linarith) ha4
      (mul_nonneg hA₀_nn hBf₀_nn) (mul_nonneg hA₀_nn hBp₀_nn) hε
    set δf : ℝ := min 1 (ε_R / (A₀ + Bf₀ + 2))
    set δp : ℝ := min 1 (ε_R / (A₀ + Bp₀ + 2))
    set δ : ℝ := min δf δp
    have hδf : 0 < δf := lt_min zero_lt_one (by positivity)
    have hδp : 0 < δp := lt_min zero_lt_one (by positivity)
    have hδ : 0 < δ := lt_min hδf hδp
    obtain ⟨N_p1, hNp1, hP1⟩ := primeBinY_recip_fixed_upper k ha2 h23 hδ
    obtain ⟨N_o4, hNo4, hO4⟩ := ordSum_primeBinY_Pmax_upper k 4 (by linarith) h34_lt.le ha4 hδf
    obtain ⟨N_o3, hNo3, hO3⟩ := ordSum_primeBinY_fixed_upper k 3 (by linarith) h34_lt hδp
    set N₁ : ℕ := max (max N_core N_p1) (max N_o4 N_o3)
    have hN₁4 : 4 ≤ N₁ := hNc4.trans ((le_max_left _ _).trans (le_max_left _ _))
    refine ⟨N₁, hN₁4, fun N hN hEven spec => ?_⟩
    have hN_c : N_core ≤ N := ((le_max_left _ _).trans (le_max_left _ _)).trans hN
    have hN_p1 : N_p1 ≤ N := ((le_max_right _ _).trans (le_max_left _ _)).trans hN
    have hN_o4 : N_o4 ≤ N := ((le_max_left _ _).trans (le_max_right _ _)).trans hN
    have hN_o3 : N_o3 ≤ N := ((le_max_right _ _).trans (le_max_right _ _)).trans hN
    have hN4 : 4 ≤ N := hN₁4.trans hN
    have hN2 : 2 ≤ N := by omega
    have hNgt1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 1 < N)
    set η : ℝ := δ₀ ^ (1 + k) / 10
    have hη : 0 < η := div_pos (pow_pos δ₀_pos _) (by norm_num)
    set P_max := Pmax N spec.Vs a₄
    let S23 (d : ℕ) := siftBand N d ((dBar N d) ^ a₂) ((dBar N d) ^ a₃)
    let S34 (d : ℕ) := siftBand N d ((dBar N d) ^ a₃) ((dBar N d) ^ a₄)
    let P4 (d : ℕ) : Finset (ℕ × ℕ × ℕ × ℕ) :=
      (S23 d ×ˢ (S34 d ×ˢ (S34 d ×ˢ S34 d))).filter (fun x => x.2.1 < x.2.2.1 ∧ x.2.2.1 < x.2.2.2)
    let B (d : ℕ) : Finset ℕ := (P4 d).image (fun x => x.1 * x.2.1 * x.2.2.1 * x.2.2.2)
    let loCut (_ b : ℕ) : ℕ := maxPrimeFac b
    let innerBand (d b : ℕ) : Finset ℕ := (S34 d).filter (maxPrimeFac b < ·)
    have h12_lt : ∀ d {p₁ p₂ : ℕ}, p₁ ∈ S23 d → p₂ ∈ S34 d → p₁ < p₂ := fun d p₁ p₂ h1 h2 =>
      by exact_mod_cast lt_of_lt_of_le (mem_siftBand.mp h1).2.2.2.2 (mem_siftBand.mp h2).2.2.2.1
    have hP4_inj : ∀ d, Set.InjOn (fun x : ℕ × ℕ × ℕ × ℕ => x.1 * x.2.1 * x.2.2.1 * x.2.2.2)
        (P4 d : Set (ℕ × ℕ × ℕ × ℕ)) := by
      intro d x hx y hy heq
      rcases Finset.mem_filter.mp hx with ⟨hxP, hx23, hx34⟩
      rcases Finset.mem_product.mp hxP with ⟨hx1, hx234⟩
      rcases Finset.mem_product.mp hx234 with ⟨hx2, hx34P⟩
      rcases Finset.mem_product.mp hx34P with ⟨hx3, hx4⟩
      rcases Finset.mem_filter.mp hy with ⟨hyP, hy23, hy34⟩
      rcases Finset.mem_product.mp hyP with ⟨hy1, hy234⟩
      rcases Finset.mem_product.mp hy234 with ⟨hy2, hy34P⟩
      rcases Finset.mem_product.mp hy34P with ⟨hy3, hy4⟩
      have h := prime_prod4_inj (mem_siftBand.mp hx1).1 (mem_siftBand.mp hx2).1
        (mem_siftBand.mp hx3).1 (mem_siftBand.mp hx4).1 (h12_lt d hx1 hx2) hx23 hx34
        (mem_siftBand.mp hy1).1 (mem_siftBand.mp hy2).1 (mem_siftBand.mp hy3).1
        (mem_siftBand.mp hy4).1 (h12_lt d hy1 hy2) hy23 hy34 heq
      exact Prod.ext h.1 (Prod.ext h.2.1 (Prod.ext h.2.2.1 h.2.2.2))
    have hB_sum : ∀ d (f : ℕ → ℝ),
        ∑ b ∈ B d, f b =
          ∑ p₁ ∈ S23 d, ∑ p₂ ∈ S34 d, ∑ p₃ ∈ (S34 d).filter (p₂ < ·),
            ∑ p₄ ∈ (S34 d).filter (p₃ < ·), f (p₁ * p₂ * p₃ * p₄) := by
      intro d f
      dsimp only [B, P4]
      rw [Finset.sum_image (hP4_inj d), Finset.sum_filter, Finset.sum_product]
      refine Finset.sum_congr rfl fun p₁ _ => ?_
      rw [Finset.sum_product]
      refine Finset.sum_congr rfl fun p₂ _ => ?_
      rw [Finset.sum_product, Finset.sum_filter]
      refine Finset.sum_congr rfl fun p₃ _ => ?_
      by_cases h23' : p₂ < p₃
      · simp only [h23', true_and, ↓reduceIte]; rw [Finset.sum_filter]
      · simp [h23']
    have hLHS_eq :
        (∑ d ∈ Finset.Icc 1 N, sigmaWeight N spec.Vs d *
          Gamma20 N d ((dBar N d) ^ a₂) ((dBar N d) ^ a₃) ((dBar N d) ^ a₄)) =
        ∑ d ∈ Finset.Icc 1 N, sigmaWeight N spec.Vs d *
          ∑ b ∈ B d, ∑ p ∈ innerBand d b, siftCount N (d * b * p) (maxPrimeFac b : ℝ) := by
      refine Finset.sum_congr rfl fun d _ => congrArg (sigmaWeight N spec.Vs d * ·) ?_
      unfold Gamma20; rw [hB_sum]
      refine Finset.sum_congr rfl fun p₁ hp₁ => Finset.sum_congr rfl fun p₂ hp₂ =>
        Finset.sum_congr rfl fun p₃ hp₃ => Finset.sum_congr rfl fun p₄ hp₄ => ?_
      rcases Finset.mem_filter.mp hp₃ with ⟨hp₃S, h23'⟩
      rcases Finset.mem_filter.mp hp₄ with ⟨hp₄S, h34'⟩
      have hmp := prime_prod4_maxPrimeFac (mem_siftBand.mp hp₁).1 (mem_siftBand.mp hp₂).1
        (mem_siftBand.mp hp₃S).1 (mem_siftBand.mp hp₄S).1 (h12_lt d hp₁ hp₂) h23' h34'
      dsimp only [innerBand]; rw [hmp]
      exact Finset.sum_congr rfl fun p₅ _ => by congr 1; ring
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
      rcases Finset.mem_image.mp hbB with ⟨⟨p₁, p₂, p₃, p₄⟩, hx, rfl⟩
      rcases Finset.mem_filter.mp hx with ⟨hxP, h23', h34'⟩
      rcases Finset.mem_product.mp hxP with ⟨hp₁, hx234⟩
      rcases Finset.mem_product.mp hx234 with ⟨hp₂, hx34P⟩
      rcases Finset.mem_product.mp hx34P with ⟨hp₃, hp₄⟩
      have h1P := (mem_siftBand.mp hp₁).1
      have h2P := (mem_siftBand.mp hp₂).1
      have h3P := (mem_siftBand.mp hp₃).1
      have h4P := (mem_siftBand.mp hp₄).1
      have hpf := prime_prod4_primeFactors h1P h2P h3P h4P (h12_lt d hp₁ hp₂)
      have hmp := prime_prod4_maxPrimeFac h1P h2P h3P h4P (h12_lt d hp₁ hp₂) h23' h34'
      have hNη_le_Y2 : (N : ℝ) ^ η ≤ (dBar N d) ^ a₂ :=
        Y_rpow_ge_Neta hN2 spec hsig ha2
      have hNη_le_Y3 : (N : ℝ) ^ η ≤ (dBar N d) ^ a₃ :=
        Y_rpow_ge_Neta hN2 spec hsig (by linarith)
      have hP_lo := (Pmax_bounds_of_support hN2 spec hsig (b := a₄) (by linarith) (by linarith)).1
      refine ⟨Nat.mul_pos (Nat.mul_pos (Nat.mul_pos h1P.pos h2P.pos) h3P.pos) h4P.pos,
        ?_, ?_, ?_, ?_, le_rfl, ?_, ?_, ?_⟩
      · rw [hpf]; exact ⟨p₁, by simp⟩
      · rw [hpf]
        exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ
          ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ
            ((Finset.card_insert_le _ _).trans (by simp)))))
      · intro ℓ hℓ; rw [hpf] at hℓ
        simp only [Finset.mem_insert, Finset.mem_singleton] at hℓ
        rcases hℓ with rfl | rfl | rfl | rfl
        · exact hNη_le_Y2.trans (mem_siftBand.mp hp₁).2.2.2.1
        · exact hNη_le_Y3.trans (mem_siftBand.mp hp₂).2.2.2.1
        · exact hNη_le_Y3.trans (mem_siftBand.mp hp₃).2.2.2.1
        · exact hNη_le_Y3.trans (mem_siftBand.mp hp₄).2.2.2.1
      · rw [hmp]; exact (mem_siftBand.mp hp₄).2.2.2.1
      · dsimp only [loCut]; rw [hmp]; exact hNη_le_Y3.trans (mem_siftBand.mp hp₄).2.2.2.1
      · dsimp only [loCut]; rw [hmp]; exact (mem_siftBand.mp hp₄).2.2.2.2.le.trans hP_lo
      · intro p hp
        rcases Finset.mem_filter.mp hp with ⟨hpS, hlt⟩
        exact ⟨(mem_siftBand.mp hpS).1, hlt, lt_of_lt_of_le (mem_siftBand.mp hpS).2.2.2.2 hP_lo⟩
    have hRpref : ∀ d ∈ Finset.Icc 1 N, sigmaWeight N spec.Vs d ≠ 0 →
        ∑ b ∈ B d, (1 : ℝ) / (b : ℝ) ≤ V_pref + ε_R := by
      intro d _ hsig
      rw [hB_sum]
      have hfac : (∑ p₁ ∈ S23 d, ∑ p₂ ∈ S34 d, ∑ p₃ ∈ (S34 d).filter (p₂ < ·),
          ∑ p₄ ∈ (S34 d).filter (p₃ < ·), (1 : ℝ) / ((p₁ * p₂ * p₃ * p₄ : ℕ) : ℝ)) =
          (∑ p₁ ∈ S23 d, (1 : ℝ) / (p₁ : ℝ)) * ordSum 3 (S34 d) (fun p => (1 : ℝ) / (p : ℝ)) := by
        rw [ordSum_three, Finset.sum_mul]
        refine Finset.sum_congr rfl fun p₁ _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun p₂ _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun p₃ _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun p₄ _ => by push_cast; ring
      rw [hfac]
      have hA_ub : ∑ p₁ ∈ S23 d, (1 : ℝ) / (p₁ : ℝ) ≤ A₀ + δp :=
        (Finset.sum_le_sum_of_subset_of_nonneg siftBand_subset_primeBinY' fun _ _ _ => by positivity).trans
          ((hP1 N hN_p1 spec d hsig).trans (by linarith [min_le_right δf δp]))
      have hB_ub : ordSum 3 (S34 d) (fun p => (1 : ℝ) / (p : ℝ)) ≤ Bp₀ + δp :=
        (ordSum_mono (fun _ => by positivity) 3 siftBand_subset_primeBinY').trans
          ((hO3 N hN_o3 spec d hsig).trans_eq (by dsimp [Bp₀]; norm_num [Nat.factorial]))
      exact mul_le_mul_add_eps (Finset.sum_nonneg fun _ _ => by positivity)
        (ordSum_nonneg 3 _ _ fun _ _ => by positivity) hA₀_nn hBp₀_nn hε_R rfl hA_ub hB_ub
    have hBrecip : ∀ d ∈ Finset.Icc 1 N, sigmaWeight N spec.Vs d ≠ 0 →
        ∑ b ∈ B d, (1 : ℝ) / (b : ℝ) ≤ (1 + Real.log (N : ℝ)) ^ 5 := by
      intro d hdI hsig
      have h1 := hRpref d hdI hsig
      have hA_le : A₀ ≤ 2 := by
        have := Real.log_le_sub_one_of_pos (div_pos (by linarith) (by linarith) : 0 < a₃ / a₂)
        have : a₃ / a₂ ≤ 50 / 21 := by rw [div_le_iff₀ (by linarith)]; linarith
        dsimp [A₀]; linarith
      have hL34_le : Real.log (a₄ / a₃) ≤ 2 := by
        have := Real.log_le_sub_one_of_pos (div_pos (by linarith) (by linarith) : 0 < a₄ / a₃)
        have : a₄ / a₃ ≤ 50 / 21 := by rw [div_le_iff₀ (by linarith)]; linarith
        linarith
      have hBp_le : Bp₀ ≤ 2 := by
        have hp : (Real.log (a₄ / a₃)) ^ 3 ≤ (2 : ℝ) ^ 3 := pow_le_pow_left₀ hL34_nn hL34_le 3
        dsimp [Bp₀]; norm_num at hp; linarith
      have hV_le : V_pref + ε_R ≤ 32 := by
        have hεR1 : ε_R ≤ 1 := hε_R1
        have hmul : A₀ * Bp₀ ≤ 4 := by nlinarith only [hA₀_nn, hBp₀_nn, hA_le, hBp_le]
        dsimp [V_pref]; linarith
      exact h1.trans (hV_le.trans (thirty_two_le_one_add_log_pow5 hN4))
    have hRfull : ∀ d ∈ Finset.Icc 1 N, sigmaWeight N spec.Vs d ≠ 0 →
        ∑ b ∈ B d,
          ∑ p ∈ (Finset.Icc 1 N).filter (fun p : ℕ =>
            p.Prime ∧ (loCut d b : ℝ) < (p : ℝ) ∧ (p : ℝ) < P_max),
            ((1 : ℝ) / (b : ℝ)) * ((1 : ℝ) / (p : ℝ)) ≤ V_full + ε_R := by
      intro d _ hsig
      have hY_gt1 : 1 < dBar N d :=
        lt_of_lt_of_le (Real.one_lt_rpow hNgt1 (pow_pos δ₀_pos _)) (dBar_ge_W hN2 spec hsig)
      have hP_lo := (Pmax_bounds_of_support hN2 spec hsig (b := a₄) (by linarith) (by linarith)).1
      have hP_pos : 0 < P_max := lt_of_lt_of_le (Real.rpow_pos_of_pos (by linarith) _) hP_lo
      set T23 := primeBinY (dBar N d) a₂ a₃
      set T34 := primeBinY (dBar N d) a₃ (Real.log P_max / Real.log (dBar N d))
      have hST34 : S34 d ⊆ T34 := siftBand_subset_primeBinY_Pmax hY_gt1 hP_pos hP_lo
      rw [hB_sum]
      have hfac : (∑ p₁ ∈ S23 d, ∑ p₂ ∈ S34 d, ∑ p₃ ∈ (S34 d).filter (p₂ < ·),
          ∑ p₄ ∈ (S34 d).filter (p₃ < ·),
          ∑ p₅ ∈ (Finset.Icc 1 N).filter (fun p : ℕ =>
            p.Prime ∧ (loCut d (p₁ * p₂ * p₃ * p₄) : ℝ) < (p : ℝ) ∧ (p : ℝ) < P_max),
            ((1 : ℝ) / ((p₁ * p₂ * p₃ * p₄ : ℕ) : ℝ)) * ((1 : ℝ) / (p₅ : ℝ))) ≤
          (∑ p₁ ∈ T23, (1 : ℝ) / (p₁ : ℝ)) * ordSum 4 T34 (fun p => (1 : ℝ) / (p : ℝ)) := by
        have h1 : (∑ p₁ ∈ S23 d, ∑ p₂ ∈ S34 d, ∑ p₃ ∈ (S34 d).filter (p₂ < ·),
            ∑ p₄ ∈ (S34 d).filter (p₃ < ·),
            ∑ p₅ ∈ (Finset.Icc 1 N).filter (fun p : ℕ =>
              p.Prime ∧ (loCut d (p₁ * p₂ * p₃ * p₄) : ℝ) < (p : ℝ) ∧ (p : ℝ) < P_max),
              ((1 : ℝ) / ((p₁ * p₂ * p₃ * p₄ : ℕ) : ℝ)) * ((1 : ℝ) / (p₅ : ℝ))) ≤
            ∑ p₁ ∈ S23 d, ((1 : ℝ) / (p₁ : ℝ)) * ordSum 4 T34 (fun p => (1 : ℝ) / (p : ℝ)) := by
          refine Finset.sum_le_sum fun p₁ hp₁ => ?_
          rw [ordSum_four, Finset.mul_sum]
          refine (Finset.sum_le_sum fun p₂ hp₂ => ?_).trans
            (Finset.sum_le_sum_of_subset_of_nonneg hST34 fun _ _ _ =>
              mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
                Finset.sum_nonneg fun _ _ => by positivity))
          rw [Finset.mul_sum]
          refine (Finset.sum_le_sum fun p₃ hp₃ => ?_).trans
            (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset_filter _ hST34) fun _ _ _ =>
              mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity))
          rw [Finset.mul_sum]
          refine (Finset.sum_le_sum fun p₄ hp₄ => ?_).trans
            (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset_filter _ hST34) fun _ _ _ =>
              mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => by positivity))
          rcases Finset.mem_filter.mp hp₃ with ⟨hp₃S, h23'⟩
          rcases Finset.mem_filter.mp hp₄ with ⟨hp₄S, h34'⟩
          have hmp := prime_prod4_maxPrimeFac (mem_siftBand.mp hp₁).1 (mem_siftBand.mp hp₂).1
            (mem_siftBand.mp hp₃S).1 (mem_siftBand.mp hp₄S).1 (h12_lt d hp₁ hp₂) h23' h34'
          have hsub : (Finset.Icc 1 N).filter (fun p : ℕ =>
              p.Prime ∧ (loCut d (p₁ * p₂ * p₃ * p₄) : ℝ) < (p : ℝ) ∧ (p : ℝ) < P_max) ⊆
              T34.filter (p₄ < ·) := by
            intro p hp
            rcases Finset.mem_filter.mp hp with ⟨hpI, hpP, hlo, hpPmax⟩
            have hlo' : (p₄ : ℝ) < (p : ℝ) := by dsimp only [loCut] at hlo; rwa [hmp] at hlo
            exact Pset_subset_primeBinY_filter_gt hY_gt1 hP_pos (mem_siftBand.mp hp₄S).2.2.2.1
              (Finset.mem_filter.mpr ⟨hpI, hpP, hlo', hpPmax⟩)
          rw [Finset.mul_sum]
          calc _ = ∑ p₅ ∈ (Finset.Icc 1 N).filter (fun p : ℕ =>
                p.Prime ∧ (loCut d (p₁ * p₂ * p₃ * p₄) : ℝ) < (p : ℝ) ∧ (p : ℝ) < P_max),
                (1 : ℝ) / (p₁ : ℝ) * ((1 : ℝ) / (p₂ : ℝ) * ((1 : ℝ) / (p₃ : ℝ)) *
                  ((1 : ℝ) / (p₄ : ℝ)) * ((1 : ℝ) / (p₅ : ℝ))) :=
              Finset.sum_congr rfl fun _ _ => by push_cast; ring
            _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
        refine h1.trans ?_
        rw [← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right
          (Finset.sum_le_sum_of_subset_of_nonneg siftBand_subset_primeBinY' fun _ _ _ => by positivity)
          (ordSum_nonneg 4 T34 _ fun _ _ => by positivity)
      have hA_ub : ∑ p₁ ∈ T23, (1 : ℝ) / (p₁ : ℝ) ≤ A₀ + δf :=
        (hP1 N hN_p1 spec d hsig).trans (by linarith [min_le_left δf δp])
      have hB_ub : ordSum 4 T34 (fun p => (1 : ℝ) / (p : ℝ)) ≤ Bf₀ + δf :=
        (hO4 N hN_o4 spec d hsig).trans_eq (by dsimp [Bf₀]; norm_num [Nat.factorial])
      exact hfac.trans (mul_le_mul_add_eps
        (Finset.sum_nonneg fun _ _ => by positivity)
        (ordSum_nonneg 4 T34 _ fun _ _ => by positivity) hA₀_nn hBf₀_nn hε_R rfl hA_ub hB_ub)
    have hfinal := hCore N hN_c hEven spec B loCut innerBand hProps hBrecip hRfull hRpref
    refine hfinal.trans_eq ?_
    dsimp only [V_full, V_pref, A₀, Bf₀, Bp₀]; ring

/-- Upper bound for `Gamma21`: `p₁ < p₂ < p₃ < p₄ < p₅ < p₆` all in `[Y^{a₃}, Y^{a₄})`. -/
theorem switched_Gamma21_upper (k : ℕ) {a₃ a₄ ε : ℝ}
    (ha3 : (1 / 5 : ℝ) ≤ a₃) (h34 : a₃ ≤ a₄) (ha4 : a₄ ≤ 10 / 21) (hε : 0 < ε) :
    ∃ N₁ : ℕ, 4 ≤ N₁ ∧ ∀ N : ℕ, N₁ ≤ N → Even N → ∀ spec : FactorSpec k N,
      ∑ d ∈ Finset.Icc 1 N, sigmaWeight N spec.Vs d *
        Gamma21 N d ((dBar N d) ^ a₃) ((dBar N d) ^ a₄) ≤
      (2 * (2 * ((1 / a₃) * ((Real.log (a₄ / a₃)) ^ 6 / 720)) +
        2 * (((Real.log (a₄ / a₃)) ^ 5 / 120) * (1 / a₃))) + ε) * Theta N spec.Vs := by
  rcases eq_or_lt_of_le h34 with rfl | h34_lt
  · obtain ⟨N₀, hN₀4, hTh⟩ := Theta_pos_of_lower k
    refine ⟨N₀, hN₀4, fun N hN _ spec => ?_⟩
    have hzero : (∑ d ∈ Finset.Icc 1 N, sigmaWeight N spec.Vs d *
        Gamma21 N d ((dBar N d) ^ a₃) ((dBar N d) ^ a₃)) = 0 :=
      Finset.sum_eq_zero fun d _ => by unfold Gamma21; simp [siftBand_empty_of_eq']
    rw [hzero, div_self (by linarith), Real.log_one]
    have hThp := hTh N hN spec
    have hcoef : (0 : ℝ) ≤ 2 * (2 * ((1 / a₃) * ((0 : ℝ) ^ 6 / 720)) +
        2 * (((0 : ℝ) ^ 5 / 120) * (1 / a₃))) + ε := by norm_num; linarith
    exact mul_nonneg hcoef hThp.le
  · have hL_nn : 0 ≤ Real.log (a₄ / a₃) := Real.log_nonneg ((one_le_div (by linarith)).mpr h34_lt.le)
    set V_full : ℝ := (Real.log (a₄ / a₃)) ^ 6 / 720
    set V_pref : ℝ := (Real.log (a₄ / a₃)) ^ 5 / 120
    have hVf_nn : 0 ≤ V_full := by dsimp [V_full]; positivity
    have hVp_nn : 0 ≤ V_pref := by dsimp [V_pref]; positivity
    obtain ⟨ε_R, hε_R, hε_R1, N_core, hNc4, hCore⟩ := switched_high_r56_core k (a_sift := a₃) (b_hi := a₄)
      (V_full := V_full) (V_pref := V_pref) ha3 (by linarith) ha4 hVf_nn hVp_nn hε
    obtain ⟨N_o6, hNo6, hO6⟩ := ordSum_primeBinY_Pmax_upper k 6 ha3 h34_lt.le ha4 hε_R
    obtain ⟨N_o5, hNo5, hO5⟩ := ordSum_primeBinY_fixed_upper k 5 ha3 h34_lt hε_R
    set N₁ : ℕ := max (max N_core N_o6) N_o5
    have hN₁4 : 4 ≤ N₁ := hNc4.trans ((le_max_left _ _).trans (le_max_left _ _))
    refine ⟨N₁, hN₁4, fun N hN hEven spec => ?_⟩
    have hN_c : N_core ≤ N := ((le_max_left _ _).trans (le_max_left _ _)).trans hN
    have hN_o6 : N_o6 ≤ N := ((le_max_right _ _).trans (le_max_left _ _)).trans hN
    have hN_o5 : N_o5 ≤ N := (le_max_right _ _).trans hN
    have hN4 : 4 ≤ N := hN₁4.trans hN
    have hN2 : 2 ≤ N := by omega
    have hNgt1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 1 < N)
    set η : ℝ := δ₀ ^ (1 + k) / 10
    have hη : 0 < η := div_pos (pow_pos δ₀_pos _) (by norm_num)
    set P_max := Pmax N spec.Vs a₄
    let S (d : ℕ) := siftBand N d ((dBar N d) ^ a₃) ((dBar N d) ^ a₄)
    let P5 (d : ℕ) : Finset (ℕ × ℕ × ℕ × ℕ × ℕ) :=
      (S d ×ˢ (S d ×ˢ (S d ×ˢ (S d ×ˢ S d)))).filter
        (fun x => x.1 < x.2.1 ∧ x.2.1 < x.2.2.1 ∧ x.2.2.1 < x.2.2.2.1 ∧ x.2.2.2.1 < x.2.2.2.2)
    let B (d : ℕ) : Finset ℕ := (P5 d).image (fun x => x.1 * x.2.1 * x.2.2.1 * x.2.2.2.1 * x.2.2.2.2)
    let loCut (_ b : ℕ) : ℕ := maxPrimeFac b
    let innerBand (d b : ℕ) : Finset ℕ := (S d).filter (maxPrimeFac b < ·)
    have hP5_inj : ∀ d, Set.InjOn
        (fun x : ℕ × ℕ × ℕ × ℕ × ℕ => x.1 * x.2.1 * x.2.2.1 * x.2.2.2.1 * x.2.2.2.2)
        (P5 d : Set (ℕ × ℕ × ℕ × ℕ × ℕ)) := by
      intro d x hx y hy heq
      rcases Finset.mem_filter.mp hx with ⟨hxP, hx12, hx23, hx34, hx45⟩
      rcases Finset.mem_product.mp hxP with ⟨hx1, hx2345⟩
      rcases Finset.mem_product.mp hx2345 with ⟨hx2, hx345⟩
      rcases Finset.mem_product.mp hx345 with ⟨hx3, hx45P⟩
      rcases Finset.mem_product.mp hx45P with ⟨hx4, hx5⟩
      rcases Finset.mem_filter.mp hy with ⟨hyP, hy12, hy23, hy34, hy45⟩
      rcases Finset.mem_product.mp hyP with ⟨hy1, hy2345⟩
      rcases Finset.mem_product.mp hy2345 with ⟨hy2, hy345⟩
      rcases Finset.mem_product.mp hy345 with ⟨hy3, hy45P⟩
      rcases Finset.mem_product.mp hy45P with ⟨hy4, hy5⟩
      have h := prime_prod5_inj (mem_siftBand.mp hx1).1 (mem_siftBand.mp hx2).1
        (mem_siftBand.mp hx3).1 (mem_siftBand.mp hx4).1 (mem_siftBand.mp hx5).1
        hx12 hx23 hx34 hx45 (mem_siftBand.mp hy1).1 (mem_siftBand.mp hy2).1
        (mem_siftBand.mp hy3).1 (mem_siftBand.mp hy4).1 (mem_siftBand.mp hy5).1
        hy12 hy23 hy34 hy45 heq
      exact Prod.ext h.1 (Prod.ext h.2.1 (Prod.ext h.2.2.1 (Prod.ext h.2.2.2.1 h.2.2.2.2)))
    have hB_sum : ∀ d (f : ℕ → ℝ),
        ∑ b ∈ B d, f b =
          ∑ p₁ ∈ S d, ∑ p₂ ∈ (S d).filter (p₁ < ·), ∑ p₃ ∈ (S d).filter (p₂ < ·),
            ∑ p₄ ∈ (S d).filter (p₃ < ·), ∑ p₅ ∈ (S d).filter (p₄ < ·),
              f (p₁ * p₂ * p₃ * p₄ * p₅) := by
      intro d f
      dsimp only [B, P5]
      rw [Finset.sum_image (hP5_inj d), Finset.sum_filter, Finset.sum_product]
      refine Finset.sum_congr rfl fun p₁ _ => ?_
      rw [Finset.sum_product, Finset.sum_filter]
      refine Finset.sum_congr rfl fun p₂ _ => ?_
      by_cases h12 : p₁ < p₂
      · simp only [h12, true_and, ↓reduceIte]
        rw [Finset.sum_product, Finset.sum_filter]
        refine Finset.sum_congr rfl fun p₃ _ => ?_
        by_cases h23 : p₂ < p₃
        · simp only [h23, true_and, ↓reduceIte]
          rw [Finset.sum_product, Finset.sum_filter]
          refine Finset.sum_congr rfl fun p₄ _ => ?_
          by_cases h34' : p₃ < p₄
          · simp only [h34', true_and, ↓reduceIte]; rw [Finset.sum_filter]
          · simp [h34']
        · simp [h23]
      · simp [h12]
    have hLHS_eq :
        (∑ d ∈ Finset.Icc 1 N, sigmaWeight N spec.Vs d *
          Gamma21 N d ((dBar N d) ^ a₃) ((dBar N d) ^ a₄)) =
        ∑ d ∈ Finset.Icc 1 N, sigmaWeight N spec.Vs d *
          ∑ b ∈ B d, ∑ p ∈ innerBand d b, siftCount N (d * b * p) (maxPrimeFac b : ℝ) := by
      refine Finset.sum_congr rfl fun d _ => congrArg (sigmaWeight N spec.Vs d * ·) ?_
      unfold Gamma21; rw [hB_sum]
      refine Finset.sum_congr rfl fun p₁ hp₁ => Finset.sum_congr rfl fun p₂ hp₂ =>
        Finset.sum_congr rfl fun p₃ hp₃ => Finset.sum_congr rfl fun p₄ hp₄ =>
          Finset.sum_congr rfl fun p₅ hp₅ => ?_
      rcases Finset.mem_filter.mp hp₂ with ⟨hp₂S, h12⟩
      rcases Finset.mem_filter.mp hp₃ with ⟨hp₃S, h23⟩
      rcases Finset.mem_filter.mp hp₄ with ⟨hp₄S, h34'⟩
      rcases Finset.mem_filter.mp hp₅ with ⟨hp₅S, h45⟩
      have hmp := prime_prod5_maxPrimeFac (mem_siftBand.mp hp₁).1 (mem_siftBand.mp hp₂S).1
        (mem_siftBand.mp hp₃S).1 (mem_siftBand.mp hp₄S).1 (mem_siftBand.mp hp₅S).1
        h12 h23 h34' h45
      dsimp only [innerBand]; rw [hmp]
      exact Finset.sum_congr rfl fun p₆ _ => by congr 1; ring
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
      rcases Finset.mem_image.mp hbB with ⟨⟨p₁, p₂, p₃, p₄, p₅⟩, hx, rfl⟩
      rcases Finset.mem_filter.mp hx with ⟨hxP, h12, h23, h34', h45⟩
      rcases Finset.mem_product.mp hxP with ⟨hp₁, hx2345⟩
      rcases Finset.mem_product.mp hx2345 with ⟨hp₂, hx345⟩
      rcases Finset.mem_product.mp hx345 with ⟨hp₃, hx45P⟩
      rcases Finset.mem_product.mp hx45P with ⟨hp₄, hp₅⟩
      have h1P := (mem_siftBand.mp hp₁).1
      have h2P := (mem_siftBand.mp hp₂).1
      have h3P := (mem_siftBand.mp hp₃).1
      have h4P := (mem_siftBand.mp hp₄).1
      have h5P := (mem_siftBand.mp hp₅).1
      have hpf := prime_prod5_primeFactors h1P h2P h3P h4P h5P h12
      have hmp := prime_prod5_maxPrimeFac h1P h2P h3P h4P h5P h12 h23 h34' h45
      have hNη_le_Y3 : (N : ℝ) ^ η ≤ (dBar N d) ^ a₃ :=
        Y_rpow_ge_Neta hN2 spec hsig ha3
      have hP_lo := (Pmax_bounds_of_support hN2 spec hsig (b := a₄) (by linarith) (by linarith)).1
      refine ⟨Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos h1P.pos h2P.pos) h3P.pos) h4P.pos) h5P.pos,
        ?_, ?_, ?_, ?_, le_rfl, ?_, ?_, ?_⟩
      · rw [hpf]; exact ⟨p₁, by simp⟩
      · rw [hpf]
        exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ
          ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ
            ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ
              ((Finset.card_insert_le _ _).trans (by simp)))))))
      · intro ℓ hℓ; rw [hpf] at hℓ
        simp only [Finset.mem_insert, Finset.mem_singleton] at hℓ
        rcases hℓ with rfl | rfl | rfl | rfl | rfl
        · exact hNη_le_Y3.trans (mem_siftBand.mp hp₁).2.2.2.1
        · exact hNη_le_Y3.trans (mem_siftBand.mp hp₂).2.2.2.1
        · exact hNη_le_Y3.trans (mem_siftBand.mp hp₃).2.2.2.1
        · exact hNη_le_Y3.trans (mem_siftBand.mp hp₄).2.2.2.1
        · exact hNη_le_Y3.trans (mem_siftBand.mp hp₅).2.2.2.1
      · rw [hmp]; exact (mem_siftBand.mp hp₅).2.2.2.1
      · dsimp only [loCut]; rw [hmp]; exact hNη_le_Y3.trans (mem_siftBand.mp hp₅).2.2.2.1
      · dsimp only [loCut]; rw [hmp]; exact (mem_siftBand.mp hp₅).2.2.2.2.le.trans hP_lo
      · intro p hp
        rcases Finset.mem_filter.mp hp with ⟨hpS, hlt⟩
        exact ⟨(mem_siftBand.mp hpS).1, hlt, lt_of_lt_of_le (mem_siftBand.mp hpS).2.2.2.2 hP_lo⟩
    have hRpref : ∀ d ∈ Finset.Icc 1 N, sigmaWeight N spec.Vs d ≠ 0 →
        ∑ b ∈ B d, (1 : ℝ) / (b : ℝ) ≤ V_pref + ε_R := by
      intro d _ hsig
      rw [hB_sum]
      have heq : (∑ p₁ ∈ S d, ∑ p₂ ∈ (S d).filter (p₁ < ·), ∑ p₃ ∈ (S d).filter (p₂ < ·),
          ∑ p₄ ∈ (S d).filter (p₃ < ·), ∑ p₅ ∈ (S d).filter (p₄ < ·),
          (1 : ℝ) / ((p₁ * p₂ * p₃ * p₄ * p₅ : ℕ) : ℝ)) =
          ordSum 5 (S d) (fun p => (1 : ℝ) / (p : ℝ)) := by
        rw [ordSum_five]
        exact Finset.sum_congr rfl fun p₁ _ => Finset.sum_congr rfl fun p₂ _ =>
          Finset.sum_congr rfl fun p₃ _ => Finset.sum_congr rfl fun p₄ _ =>
            Finset.sum_congr rfl fun p₅ _ => by push_cast; ring
      rw [heq]
      refine (ordSum_mono (fun _ => by positivity) 5 siftBand_subset_primeBinY').trans ?_
      exact (hO5 N hN_o5 spec d hsig).trans_eq (by dsimp [V_pref]; norm_num [Nat.factorial])
    have hBrecip : ∀ d ∈ Finset.Icc 1 N, sigmaWeight N spec.Vs d ≠ 0 →
        ∑ b ∈ B d, (1 : ℝ) / (b : ℝ) ≤ (1 + Real.log (N : ℝ)) ^ 5 := by
      intro d hdI hsig
      have h1 := hRpref d hdI hsig
      have hL_le : Real.log (a₄ / a₃) ≤ 2 := by
        have := Real.log_le_sub_one_of_pos (div_pos (by linarith) (by linarith) : 0 < a₄ / a₃)
        have : a₄ / a₃ ≤ 50 / 21 := by rw [div_le_iff₀ (by linarith)]; linarith
        linarith
      have hV_le : V_pref + ε_R ≤ 32 := by
        have hεR1 : ε_R ≤ 1 := hε_R1
        have hp : (Real.log (a₄ / a₃)) ^ 5 ≤ (2 : ℝ) ^ 5 := pow_le_pow_left₀ hL_nn hL_le 5
        dsimp [V_pref]; norm_num at hp; linarith
      exact h1.trans (hV_le.trans (thirty_two_le_one_add_log_pow5 hN4))
    have hRfull : ∀ d ∈ Finset.Icc 1 N, sigmaWeight N spec.Vs d ≠ 0 →
        ∑ b ∈ B d,
          ∑ p ∈ (Finset.Icc 1 N).filter (fun p : ℕ =>
            p.Prime ∧ (loCut d b : ℝ) < (p : ℝ) ∧ (p : ℝ) < P_max),
            ((1 : ℝ) / (b : ℝ)) * ((1 : ℝ) / (p : ℝ)) ≤ V_full + ε_R := by
      intro d _ hsig
      have hY_gt1 : 1 < dBar N d :=
        lt_of_lt_of_le (Real.one_lt_rpow hNgt1 (pow_pos δ₀_pos _)) (dBar_ge_W hN2 spec hsig)
      have hP_lo := (Pmax_bounds_of_support hN2 spec hsig (b := a₄) (by linarith) (by linarith)).1
      have hP_pos : 0 < P_max := lt_of_lt_of_le (Real.rpow_pos_of_pos (by linarith) _) hP_lo
      set T := primeBinY (dBar N d) a₃ (Real.log P_max / Real.log (dBar N d))
      have hST : S d ⊆ T := siftBand_subset_primeBinY_Pmax hY_gt1 hP_pos hP_lo
      rw [hB_sum]
      have hstep : (∑ p₁ ∈ S d, ∑ p₂ ∈ (S d).filter (p₁ < ·), ∑ p₃ ∈ (S d).filter (p₂ < ·),
          ∑ p₄ ∈ (S d).filter (p₃ < ·), ∑ p₅ ∈ (S d).filter (p₄ < ·),
          ∑ p₆ ∈ (Finset.Icc 1 N).filter (fun p : ℕ =>
            p.Prime ∧ (loCut d (p₁ * p₂ * p₃ * p₄ * p₅) : ℝ) < (p : ℝ) ∧ (p : ℝ) < P_max),
            ((1 : ℝ) / ((p₁ * p₂ * p₃ * p₄ * p₅ : ℕ) : ℝ)) * ((1 : ℝ) / (p₆ : ℝ))) ≤
          ordSum 6 T (fun p => (1 : ℝ) / (p : ℝ)) := by
        rw [ordSum_six]
        refine (Finset.sum_le_sum fun p₁ hp₁ => ?_).trans
          (Finset.sum_le_sum_of_subset_of_nonneg hST fun _ _ _ =>
            Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
              Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity)
        refine (Finset.sum_le_sum fun p₂ hp₂ => ?_).trans
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset_filter _ hST) fun _ _ _ =>
            Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
              Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity)
        refine (Finset.sum_le_sum fun p₃ hp₃ => ?_).trans
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset_filter _ hST) fun _ _ _ =>
            Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity)
        refine (Finset.sum_le_sum fun p₄ hp₄ => ?_).trans
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset_filter _ hST) fun _ _ _ =>
            Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity)
        refine (Finset.sum_le_sum fun p₅ hp₅ => ?_).trans
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset_filter _ hST) fun _ _ _ =>
            Finset.sum_nonneg fun _ _ => by positivity)
        rcases Finset.mem_filter.mp hp₂ with ⟨hp₂S, h12⟩
        rcases Finset.mem_filter.mp hp₃ with ⟨hp₃S, h23⟩
        rcases Finset.mem_filter.mp hp₄ with ⟨hp₄S, h34'⟩
        rcases Finset.mem_filter.mp hp₅ with ⟨hp₅S, h45⟩
        have hmp := prime_prod5_maxPrimeFac (mem_siftBand.mp hp₁).1 (mem_siftBand.mp hp₂S).1
          (mem_siftBand.mp hp₃S).1 (mem_siftBand.mp hp₄S).1 (mem_siftBand.mp hp₅S).1
          h12 h23 h34' h45
        have hsub : (Finset.Icc 1 N).filter (fun p : ℕ =>
            p.Prime ∧ (loCut d (p₁ * p₂ * p₃ * p₄ * p₅) : ℝ) < (p : ℝ) ∧ (p : ℝ) < P_max) ⊆
            T.filter (p₅ < ·) := by
          intro p hp
          rcases Finset.mem_filter.mp hp with ⟨hpI, hpP, hlo, hpPmax⟩
          have hlo' : (p₅ : ℝ) < (p : ℝ) := by dsimp only [loCut] at hlo; rwa [hmp] at hlo
          exact Pset_subset_primeBinY_filter_gt hY_gt1 hP_pos (mem_siftBand.mp hp₅S).2.2.2.1
            (Finset.mem_filter.mpr ⟨hpI, hpP, hlo', hpPmax⟩)
        calc _ = ∑ p₆ ∈ (Finset.Icc 1 N).filter (fun p : ℕ =>
              p.Prime ∧ (loCut d (p₁ * p₂ * p₃ * p₄ * p₅) : ℝ) < (p : ℝ) ∧ (p : ℝ) < P_max),
              (1 : ℝ) / (p₁ : ℝ) * ((1 : ℝ) / (p₂ : ℝ)) * ((1 : ℝ) / (p₃ : ℝ)) *
                ((1 : ℝ) / (p₄ : ℝ)) * ((1 : ℝ) / (p₅ : ℝ)) * ((1 : ℝ) / (p₆ : ℝ)) :=
            Finset.sum_congr rfl fun _ _ => by push_cast; ring
          _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
      have h6 := hO6 N hN_o6 spec d hsig
      exact hstep.trans (h6.trans_eq (by dsimp [V_full]; norm_num [Nat.factorial]))
    exact hCore N hN_c hEven spec B loCut innerBand hProps hBrecip hRfull hRpref

end Chen1978
