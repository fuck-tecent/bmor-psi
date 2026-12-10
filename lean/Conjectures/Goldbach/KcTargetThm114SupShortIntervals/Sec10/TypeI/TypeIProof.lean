import Mathlib
import Conjectures.Goldbach.KcTargetThm114SupShortIntervals.Sec10.TypeI.TypeIProofF

/-! Block (c) (owner KTc3): proof of `TypeIStmt` (Proposition 8.3 with per-multiplier intervals,
the weight `log q`, two cutoffs `N^u`, `N^w`, and the prime number theorem). -/

namespace KcSec10.TypeI

open Finset
open scoped BigOperators Classical
open KcSatheTarget

/-- Summing per-multiplier bounds. -/
lemma sum_abs_le_of_per (S : Finset ℕ) (D : ℕ → ℝ) (c1 c2 N : ℝ) (hc1 : 0 ≤ c1) (hN : 0 ≤ N)
    (h : ∀ a ∈ S, |D a| ≤ c1 * (N / (a : ℝ)) + c2) (Sinv Scard : ℝ)
    (hinv : ∑ a ∈ S, (1 : ℝ) / (a : ℝ) ≤ Sinv) (hcard : (S.card : ℝ) ≤ Scard) (hc2 : 0 ≤ c2) :
    |∑ a ∈ S, D a| ≤ c1 * N * Sinv + c2 * Scard := by
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) (le_trans (Finset.sum_le_sum h) ?_)
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
  have e : ∑ a ∈ S, c1 * (N / (a : ℝ)) = c1 * N * ∑ a ∈ S, (1 : ℝ) / (a : ℝ) := by
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro a _; ring
  rw [e]
  have h1 := mul_le_mul_of_nonneg_left hinv (mul_nonneg hc1 hN)
  have h2 := mul_le_mul_of_nonneg_right hcard hc2
  linarith

set_option maxHeartbeats 4000000 in
theorem typeI : TypeIStmt := by
  intro u w hu hw huw θ₂ ζ hθ₂ hθζ hζ1 k hk B hB A hA
  have hζ0 : 0 < ζ := lt_trans hθ₂ hθζ
  have hθ1 : θ₂ < 1 := lt_trans hθζ hζ1
  set ε : ℝ := (1 / 2 - u - w) / 4 with hεdef
  have hε : 0 < ε := by rw [hεdef]; linarith
  have huwε : u + w = 1 / 2 - 4 * ε := by rw [hεdef]; ring
  set A' : ℝ := A + k + 4 with hA'def
  have hA' : 0 < A' := by positivity
  obtain ⟨Cg, hCg, hgrh⟩ := grhAP_exists
  obtain ⟨Cm, hCm, Nm, hmain⟩ := dmUV_asymp u w hu hw huw ζ hζ0 hζ1 A' hA'
  obtain ⟨C1, _, Nbt, hbt⟩ := Brun.brun_tail ζ hζ0 hζ1 A' hA' ε hε
  obtain ⟨Cp, hCp, hth⟩ := theta_err
  obtain ⟨Lz, _, hLz⟩ := TIM.ev_rpow_le_exp_rpow 2 1 ζ one_pos hζ0
  obtain ⟨Ls, _, hLs⟩ := ev_pow_le (2 * (k : ℝ)) θ₂ ε (by positivity) hθ1 hε
  set K : ℝ := 54 * Cg + 54 * 2 ^ k * Cp with hK
  obtain ⟨NL, hNL⟩ := TIM.ev_log_ge_real (max (max 4 Lz) (max Ls K))
  obtain ⟨Np, hNp⟩ := ev_logpow' (A + 5) (2 * ε) (by positivity)
  refine ⟨(64 + Cm) * 3 ^ k + 1, by positivity, max (max Nm Nbt) (max NL (max Np 4)), ?_⟩
  intro N hN hEven lam hF S hS J hJ
  have hNm : Nm ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
  have hNbt : Nbt ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
  have hNL' : NL ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN
  have hNp' : Np ≤ N := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
    (le_max_right _ _))) hN
  have hN4 : 4 ≤ N := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
    (le_max_right _ _))) hN
  have hN3 : 3 ≤ N := by omega
  have hNpos : (0 : ℝ) < N := by positivity
  have hN1r : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  set L : ℝ := Real.log (N : ℝ) with hLdef
  have hLbig := hNL N hNL'
  have hL4 : 4 ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hLbig
  have hLLz : Lz ≤ L := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hLbig
  have hLLs : Ls ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hLbig
  have hLK : K ≤ L := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hLbig
  have hL1 : 1 ≤ L := by linarith
  have hL0 : 0 < L := by linarith
  -- the sifting level
  set z : ℝ := zcut ζ N with hzdef
  have hz4 : 4 * L ≤ z := by
    have h := hLz L hLLz
    rw [one_mul] at h
    have h2 : L ^ (2 : ℝ) = L * L := by
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq]
    rw [h2] at h
    have : 4 * L ≤ L * L := by nlinarith
    exact le_trans this h
  -- the family
  have hlam1 : 0 ≤ lam 1 := by
    have h1 := hF.1
    have : 0 ≤ Real.log L := Real.log_nonneg hL1
    nlinarith
  have hSA : S ⊆ KcThm114.Aset N k lam := hS
  -- cutoffs
  set U : ℕ := ⌊(N : ℝ) ^ u⌋₊ with hUdef
  set W : ℕ := ⌊(N : ℝ) ^ w⌋₊ with hWdef
  have hUr : (U : ℝ) ≤ (N : ℝ) ^ u := Nat.floor_le (by positivity)
  have hWr : (W : ℝ) ≤ (N : ℝ) ^ w := Nat.floor_le (by positivity)
  have hUWr : ((U * W : ℕ) : ℝ) ≤ (N : ℝ) ^ (u + w) := by
    push_cast
    rw [Real.rpow_add hNpos]
    exact mul_le_mul hUr hWr (Nat.cast_nonneg _) (by positivity)
  have hNle : ∀ e : ℝ, e ≤ 1 → (N : ℝ) ^ e ≤ (N : ℝ) := fun e he => by
    simpa using Real.rpow_le_rpow_of_exponent_le hN1r he
  have hUWN : U * W ≤ N := by
    have : ((U * W : ℕ) : ℝ) ≤ (N : ℝ) := le_trans hUWr (hNle _ (by linarith))
    exact_mod_cast this
  have hWN : W ≤ N := by
    have : (W : ℝ) ≤ (N : ℝ) := le_trans hWr (hNle _ (by linarith))
    exact_mod_cast this
  have hW1 : 1 ≤ W := Nat.le_floor (by push_cast; exact Real.one_le_rpow hN1r hw.le)
  have hsqN : Real.sqrt (N : ℝ) = (N : ℝ) ^ ((1 : ℝ) / 2) := Real.sqrt_eq_rpow _
  have hsqN1 : 1 ≤ Real.sqrt (N : ℝ) := by rw [Real.one_le_sqrt]; exact hN1r
  have hUWε : ((U * W : ℕ) : ℝ) * (N : ℝ) ^ ε ≤ Real.sqrt (N : ℝ) := by
    calc ((U * W : ℕ) : ℝ) * (N : ℝ) ^ ε ≤ (N : ℝ) ^ (u + w) * (N : ℝ) ^ ε :=
          mul_le_mul_of_nonneg_right hUWr (by positivity)
      _ = (N : ℝ) ^ (u + w + ε) := (Real.rpow_add hNpos (u + w) ε).symm
      _ ≤ (N : ℝ) ^ ((1 : ℝ) / 2) := Real.rpow_le_rpow_of_exponent_le hN1r (by linarith)
      _ = Real.sqrt (N : ℝ) := hsqN.symm
  -- Brun data and main term
  obtain ⟨hbt_sum, hbt_card, hbt_f⟩ := hbt N hNbt
  have hmainN := hmain N hNm hEven
  set ε0 : ℝ := L ^ (-A') with hε0def
  have hε0 : 0 ≤ ε0 := by positivity
  -- the constants of the per-multiplier bound
  set c1 : ℝ := (64 + Cm) * L ^ 4 * ε0 with hc1def
  set c2 : ℝ := K * L ^ 4 * ((N : ℝ) ^ ε * (N : ℝ) ^ (u + w) * Real.sqrt (N : ℝ)) with hc2def
  have hc1 : 0 ≤ c1 := by positivity
  have hK0 : 0 ≤ K := by positivity
  have hc2 : 0 ≤ c2 := by positivity
  -- singular series bound
  have hSa : ∀ a ∈ S, 0 ≤ KcThm114.Sa N a ∧ KcThm114.Sa N a ≤ 2 ^ k * (12 * L) := by
    intro a ha
    obtain ⟨s0, s1⟩ := sa_bounds N a hN3
    obtain ⟨_, g1⟩ := sing_bounds N hN3
    obtain ⟨_, _, _, hcard⟩ := aset_facts hF hlam1 (hSA ha)
    rw [hcard] at s1
    refine ⟨s0, le_trans s1 ?_⟩
    have he : Real.exp 1 < 3 := Real.exp_one_lt_three
    have : KcThm114.Sing N ≤ 12 * L := by
      nlinarith [mul_le_mul_of_nonneg_right he.le (by linarith : (0 : ℝ) ≤ L + 2)]
    exact mul_le_mul_of_nonneg_left this (by positivity)
  -- per-multiplier bound
  have hper : ∀ a ∈ S,
      |(∑ q ∈ (Finset.Ioc (qlo N a (J a).2) (qhi N a (J a).1)).filter Nat.Prime,
          Real.log (q : ℝ) * (Rr z (N - a * q) * wUV U W (N - a * q))) -
        KcThm114.Sa N a * max 0 ((J a).2 - (J a).1) / (a : ℝ)| ≤
        c1 * ((N : ℝ) / (a : ℝ)) + c2 := by
    intro a ha
    obtain ⟨ha1, hcop, _, _⟩ := aset_facts hF hlam1 (hSA ha)
    have haN : a ≤ N := (Finset.mem_Icc.mp (Finset.mem_filter.mp (hSA ha)).1).2
    have hapos : (0 : ℝ) < a := by exact_mod_cast ha1
    have ha1r : (1 : ℝ) ≤ a := by exact_mod_cast ha1
    set x := (J a).1 with hx
    set y := (J a).2 with hy
    obtain ⟨hxw, hya⟩ := hJ a ha
    rw [← hsqN] at hya
    have hx0 : 0 < x := lt_of_le_of_lt (by positivity) hxw
    have hRHS0 : 0 ≤ c1 * ((N : ℝ) / (a : ℝ)) + c2 := by positivity
    by_cases hxy : x ≤ y
    swap
    · push_neg at hxy
      have hz : (∑ q ∈ (Finset.Ioc (qlo N a y) (qhi N a x)).filter Nat.Prime,
          Real.log (q : ℝ) * (Rr z (N - a * q) * wUV U W (N - a * q))) = 0 := by
        apply Finset.sum_eq_zero
        intro q hq
        obtain ⟨hq1, hpr⟩ := Finset.mem_filter.mp hq
        obtain ⟨h1, h2⟩ := Finset.mem_Ioc.mp hq1
        have := (mem_qrange ha1 hpr.one_lt.le).mp ⟨h1, h2⟩
        linarith [this.1, this.2]
      rw [hz, max_eq_left (by linarith), mul_zero, zero_div, sub_zero, abs_zero]
      exact hRHS0
    -- the data
    have hr1 : (1 : ℝ) < ((N : ℝ) - y) / (a : ℝ) := by
      rw [lt_div_iff₀ hapos]; nlinarith
    have hY1 : 1 ≤ qlo N a y := by
      unfold qlo
      have : 1 < ⌈((N : ℝ) - y) / (a : ℝ)⌉₊ := Nat.lt_ceil.mpr (by exact_mod_cast hr1)
      omega
    have hY2N : qhi N a x ≤ N := by
      unfold qhi
      apply Nat.floor_le_of_le
      rw [div_le_iff₀ hapos]; nlinarith
    have hq : ∀ q, qlo N a y < q → q ≤ qhi N a x →
        a * q < N ∧ ((U * W : ℕ) : ℝ) * (N : ℝ) ^ ε < (q : ℝ) := by
      intro q h1 h2
      have hq1 : 1 ≤ q := by omega
      have hr := (mem_qrange ha1 hq1).mp ⟨h1, h2⟩
      refine ⟨?_, ?_⟩
      · have : ((a * q : ℕ) : ℝ) < (N : ℝ) := by push_cast; linarith [hr.2]
        exact_mod_cast this
      · refine lt_of_le_of_lt hUWε ?_
        have : (a : ℝ) * Real.sqrt (N : ℝ) < (a : ℝ) * q := by linarith [hr.1]
        exact lt_of_mul_lt_mul_left this hapos.le
    have P : PerData ζ Cg ε ε0 N a (qlo N a y) (qhi N a x) U W (Brun.R0of C1 N) :=
      { hCg := hCg, hgrh := hgrh, hN4 := hN4, hz4 := hz4, hL1 := hL1, hε0 := hε0,
        hbt_sum := hbt_sum, hbt_card := hbt_card, hbt_f := hbt_f, ha := ha1, hcop := hcop,
        hY1 := hY1, hY2N := hY2N, hW1 := hW1, hUWN := hUWN, hWN := hWN, hq := hq }
    have hM : ∀ t : ℝ, 0 ≤ t → t ≤ L →
        |Vz ζ N a * DmUV ζ N a U W t - KcThm114.Sa N a| ≤ Cm * ε0 :=
      fun t ht0 htL => hmainN a ha1 hcop haN t ht0 htL
    have hP := sum_log_qrange Cp hCp hth N a x y hN3 ha1 hx0 hxy (by nlinarith)
    obtain ⟨hSa0, hSa1⟩ := hSa a ha
    have h := perA P (KcThm114.Sa N a) (Cm * ε0) (2 * Cp * Real.sqrt (N : ℝ) * L ^ 2 + 1)
      ((y - x) / (a : ℝ)) hSa0 (by positivity) hM hP
    rw [max_eq_right (by linarith), mul_div_assoc]
    refine le_trans h ?_
    -- numerics
    set Y2 := qhi N a x with hY2def
    have hY2a : (Y2 : ℝ) ≤ (N : ℝ) / (a : ℝ) := by
      have h1 : (Y2 : ℝ) ≤ ((N : ℝ) - x) / (a : ℝ) := Nat.floor_le (by
        apply div_nonneg _ hapos.le
        have : (0 : ℝ) ≤ (a : ℝ) * Real.sqrt (N : ℝ) := by positivity
        linarith)
      exact le_trans h1 (div_le_div_of_nonneg_right (by linarith) hapos.le)
    have hY20 : (0 : ℝ) ≤ Y2 := Nat.cast_nonneg _
    have hsqY : Real.sqrt (Y2 : ℝ) ≤ Real.sqrt (N : ℝ) :=
      Real.sqrt_le_sqrt (by exact_mod_cast hY2N)
    have hNa0 : 0 ≤ (N : ℝ) / (a : ℝ) := by positivity
    have hL34 : L ^ 3 ≤ L ^ 4 := pow_le_pow_right₀ hL1 (by norm_num)
    have hNε1 : 1 ≤ (N : ℝ) ^ ε * (N : ℝ) ^ (u + w) := by
      have := Real.one_le_rpow hN1r hε.le
      have := Real.one_le_rpow hN1r (by linarith : (0 : ℝ) ≤ u + w)
      nlinarith
    -- part I
    have hI : 2 * L * (32 * ε0 * L ^ 3 * (Y2 : ℝ)) + Cm * ε0 * L * (Y2 : ℝ) ≤
        c1 * ((N : ℝ) / (a : ℝ)) := by
      have e1 : 2 * L * (32 * ε0 * L ^ 3 * (Y2 : ℝ)) = 64 * ε0 * L ^ 4 * (Y2 : ℝ) := by ring
      have hLL4 : L ≤ L ^ 4 := by nlinarith [hL34]
      have e2 : Cm * ε0 * L * (Y2 : ℝ) ≤ Cm * ε0 * L ^ 4 * (Y2 : ℝ) := by
        have := mul_le_mul_of_nonneg_left hLL4 (by positivity : 0 ≤ Cm * ε0)
        exact mul_le_mul_of_nonneg_right this hY20
      have e3 : 64 * ε0 * L ^ 4 * (Y2 : ℝ) + Cm * ε0 * L ^ 4 * (Y2 : ℝ) = c1 * (Y2 : ℝ) := by
        rw [hc1def]; ring
      have e4 : c1 * (Y2 : ℝ) ≤ c1 * ((N : ℝ) / (a : ℝ)) := mul_le_mul_of_nonneg_left hY2a hc1
      rw [e1]; linarith
    -- part II
    have hII : 2 * L * (27 * Cg * L ^ 3 * (N : ℝ) ^ ε * ((U * W : ℕ) : ℝ) *
        Real.sqrt (Y2 : ℝ)) ≤ 54 * Cg * L ^ 4 *
          ((N : ℝ) ^ ε * (N : ℝ) ^ (u + w) * Real.sqrt (N : ℝ)) := by
      have e : 2 * L * (27 * Cg * L ^ 3 * (N : ℝ) ^ ε * ((U * W : ℕ) : ℝ) *
          Real.sqrt (Y2 : ℝ)) = 54 * Cg * L ^ 4 *
            ((N : ℝ) ^ ε * ((U * W : ℕ) : ℝ) * Real.sqrt (Y2 : ℝ)) := by ring
      rw [e]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have := mul_le_mul hUWr hsqY (Real.sqrt_nonneg _) (by positivity)
      calc (N : ℝ) ^ ε * ((U * W : ℕ) : ℝ) * Real.sqrt (Y2 : ℝ)
          = (N : ℝ) ^ ε * (((U * W : ℕ) : ℝ) * Real.sqrt (Y2 : ℝ)) := by ring
        _ ≤ (N : ℝ) ^ ε * ((N : ℝ) ^ (u + w) * Real.sqrt (N : ℝ)) :=
            mul_le_mul_of_nonneg_left this (by positivity)
        _ = _ := by ring
    -- part III
    have hIII : KcThm114.Sa N a * (2 * Cp * Real.sqrt (N : ℝ) * L ^ 2 + 1) ≤
        54 * 2 ^ k * Cp * L ^ 4 * ((N : ℝ) ^ ε * (N : ℝ) ^ (u + w) * Real.sqrt (N : ℝ)) := by
      have h1 : 2 * Cp * Real.sqrt (N : ℝ) * L ^ 2 + 1 ≤ 3 * Cp * Real.sqrt (N : ℝ) * L ^ 2 := by
        have : 1 ≤ Cp * Real.sqrt (N : ℝ) * L ^ 2 := by
          have := one_le_pow₀ (n := 2) hL1
          calc (1 : ℝ) = 1 * 1 * 1 := by ring
            _ ≤ Cp * Real.sqrt (N : ℝ) * L ^ 2 := by gcongr
        linarith
      have h2 : KcThm114.Sa N a * (2 * Cp * Real.sqrt (N : ℝ) * L ^ 2 + 1) ≤
          2 ^ k * (12 * L) * (3 * Cp * Real.sqrt (N : ℝ) * L ^ 2) :=
        mul_le_mul hSa1 h1 (by positivity) (by positivity)
      have h3 : 2 ^ k * (12 * L) * (3 * Cp * Real.sqrt (N : ℝ) * L ^ 2) =
          36 * 2 ^ k * Cp * L ^ 3 * Real.sqrt (N : ℝ) := by ring
      have h4 : 36 * 2 ^ k * Cp * L ^ 3 * Real.sqrt (N : ℝ) ≤
          54 * 2 ^ k * Cp * L ^ 4 * ((N : ℝ) ^ ε * (N : ℝ) ^ (u + w) * Real.sqrt (N : ℝ)) := by
        have hsq0 : 0 ≤ Real.sqrt (N : ℝ) := Real.sqrt_nonneg _
        have e : 54 * 2 ^ k * Cp * L ^ 4 * ((N : ℝ) ^ ε * (N : ℝ) ^ (u + w) * Real.sqrt (N : ℝ)) =
            (18 * 2 ^ k * Cp * Real.sqrt (N : ℝ)) *
              (3 * L ^ 4 * ((N : ℝ) ^ ε * (N : ℝ) ^ (u + w)))  := by ring
        rw [e]
        have e2 : 36 * 2 ^ k * Cp * L ^ 3 * Real.sqrt (N : ℝ) =
            (18 * 2 ^ k * Cp * Real.sqrt (N : ℝ)) * (2 * L ^ 3) := by ring
        rw [e2]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        have : L ^ 4 ≤ L ^ 4 * ((N : ℝ) ^ ε * (N : ℝ) ^ (u + w)) :=
          le_mul_of_one_le_right (by positivity) hNε1
        nlinarith
      linarith
    have hc2' : c2 = 54 * Cg * L ^ 4 * ((N : ℝ) ^ ε * (N : ℝ) ^ (u + w) * Real.sqrt (N : ℝ)) +
        54 * 2 ^ k * Cp * L ^ 4 * ((N : ℝ) ^ ε * (N : ℝ) ^ (u + w) * Real.sqrt (N : ℝ)) := by
      rw [hc2def, hK]; ring
    have hexp : 2 * L * (32 * ε0 * L ^ 3 * (Y2 : ℝ) + 27 * Cg * L ^ 3 * (N : ℝ) ^ ε *
        ((U * W : ℕ) : ℝ) * Real.sqrt (Y2 : ℝ)) + Cm * ε0 * L * (Y2 : ℝ) +
        KcThm114.Sa N a * (2 * Cp * Real.sqrt (N : ℝ) * L ^ 2 + 1) =
        (2 * L * (32 * ε0 * L ^ 3 * (Y2 : ℝ)) + Cm * ε0 * L * (Y2 : ℝ)) +
        2 * L * (27 * Cg * L ^ 3 * (N : ℝ) ^ ε * ((U * W : ℕ) : ℝ) * Real.sqrt (Y2 : ℝ)) +
        KcThm114.Sa N a * (2 * Cp * Real.sqrt (N : ℝ) * L ^ 2 + 1) := by ring
    rw [hexp, hc2']
    linarith
  -- assemble
  have hzE : Real.exp (Real.log (N : ℝ) ^ ζ) = z := rfl
  rw [hzE, T1_sub_T2_cells z N U W S J,
    sum_FcR_eq N S J (fun v => Rr z v * wUV U W v) (fun a ha =>
      ⟨(aset_facts hF hlam1 (hSA ha)).1, lt_of_le_of_lt (by positivity) (hJ a ha).1⟩),
    ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, ← Finset.sum_sub_distrib]
  have hS1 := sum_inv_S_le hF hlam1 hL1 hθ1.le hSA
  have hS2 := card_S_le hF hlam1 hSA
  have hbound := sum_abs_le_of_per S _ c1 c2 (N : ℝ) hc1 hNpos.le hper _ _ hS1 hS2 hc2
  refine le_trans hbound ?_
  -- final numerics
  have hAmax : Real.exp (2 * (k : ℝ) * L ^ θ₂) ≤ (N : ℝ) ^ ε := by
    rw [Real.rpow_def_of_pos hNpos, Real.exp_le_exp]
    have := hLs L hLLs
    rw [← hLdef]; linarith
  have hT1 : c1 * (N : ℝ) * (3 * L) ^ k = (64 + Cm) * 3 ^ k * ((N : ℝ) * L ^ (-A)) := by
    rw [hc1def, hε0def, mul_pow]
    have : L ^ 4 * L ^ (-A') * L ^ k = L ^ (-A) := by
      rw [← Real.rpow_natCast L k, show (L ^ 4 : ℝ) = L ^ ((4 : ℕ) : ℝ) by
        rw [Real.rpow_natCast], ← Real.rpow_add hL0, ← Real.rpow_add hL0, hA'def]
      congr 1; push_cast; ring
    calc (64 + Cm) * L ^ 4 * L ^ (-A') * (N : ℝ) * (3 ^ k * L ^ k)
        = (64 + Cm) * 3 ^ k * ((N : ℝ) * (L ^ 4 * L ^ (-A') * L ^ k)) := by ring
      _ = _ := by rw [this]
  have hT2 : c2 * Real.exp (2 * (k : ℝ) * L ^ θ₂) ≤ (N : ℝ) * L ^ (-A) := by
    have h1 : c2 * Real.exp (2 * (k : ℝ) * L ^ θ₂) ≤ c2 * (N : ℝ) ^ ε :=
      mul_le_mul_of_nonneg_left hAmax hc2
    have hpow : (N : ℝ) ^ ε * (N : ℝ) ^ (u + w) * Real.sqrt (N : ℝ) * (N : ℝ) ^ ε =
        (N : ℝ) ^ (1 - 2 * ε) := by
      rw [hsqN, ← Real.rpow_add hNpos, ← Real.rpow_add hNpos, ← Real.rpow_add hNpos, huwε]
      congr 1; ring
    have h2 : c2 * (N : ℝ) ^ ε = K * L ^ 4 * (N : ℝ) ^ (1 - 2 * ε) := by
      rw [hc2def, ← hpow]; ring
    have hLp : L ^ (A + 5) ≤ (N : ℝ) ^ (2 * ε) := hNp N hNp'
    have h3 : K * L ^ 4 * L ^ A ≤ (N : ℝ) ^ (2 * ε) := by
      have e : L ^ (A + 5) = L * (L ^ 4 * L ^ A) := by
        rw [Real.rpow_add hL0, show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        ring
      have : K * (L ^ 4 * L ^ A) ≤ L * (L ^ 4 * L ^ A) :=
        mul_le_mul_of_nonneg_right hLK (by positivity)
      nlinarith
    have hsplitN : (N : ℝ) = (N : ℝ) ^ (1 - 2 * ε) * (N : ℝ) ^ (2 * ε) := by
      rw [← Real.rpow_add hNpos]; simp
    have hLA : L ^ (-A) * L ^ A = 1 := by
      rw [← Real.rpow_add hL0]; simp
    have hN12 : 0 ≤ (N : ℝ) ^ (1 - 2 * ε) := by positivity
    calc c2 * Real.exp (2 * (k : ℝ) * L ^ θ₂) ≤ K * L ^ 4 * (N : ℝ) ^ (1 - 2 * ε) := by
          rw [← h2]; exact h1
      _ = (N : ℝ) ^ (1 - 2 * ε) * (K * L ^ 4 * L ^ A) * L ^ (-A) := by
          rw [mul_assoc (N ^ (1 - 2 * ε) : ℝ), mul_assoc (K * L ^ 4), mul_comm (L ^ A), hLA]
          ring
      _ ≤ (N : ℝ) ^ (1 - 2 * ε) * (N : ℝ) ^ (2 * ε) * L ^ (-A) := by
          gcongr
      _ = (N : ℝ) * L ^ (-A) := by rw [← hsplitN]
  rw [hT1]
  have : ((64 + Cm) * 3 ^ k + 1) * (N : ℝ) * L ^ (-A) =
      (64 + Cm) * 3 ^ k * ((N : ℝ) * L ^ (-A)) + (N : ℝ) * L ^ (-A) := by ring
  rw [this]
  linarith

end KcSec10.TypeI
