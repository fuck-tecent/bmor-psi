import Mathlib
import Conjectures.Goldbach.KcTargetThm114SupShortIntervals.Sec10.TypeI.AsmE
import Conjectures.Goldbach.KcTargetThm114SupShortIntervals.Sec10.TypeI.AsmF

/-! Block (c) (owner KTc): Proposition 10.20 (`KcThm114.Prop1020Stmt`) from the Type I
statement, the Type II statement for the cells and the upper-bound sieve. -/

namespace KcSec10.TypeI

open Finset Filter
open Classical

theorem log_facts (N : ℕ) (h100 : (100 : ℝ) ≤ N) :
    4 ≤ Real.log (N : ℝ) ∧ 1 ≤ Real.log (Real.log (N : ℝ)) := by
  have he4 : Real.exp 4 ≤ 100 := by
    have h := Real.exp_one_lt_d9
    have h0 := Real.exp_pos 1
    have h1 : Real.exp 4 = Real.exp 1 ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
    have h2 : Real.exp 1 ^ 4 ≤ (2.72 : ℝ) ^ 4 := pow_le_pow_left₀ h0.le (by linarith) 4
    rw [h1]; norm_num at h2; linarith
  have hL4 : 4 ≤ Real.log (N : ℝ) :=
    calc (4 : ℝ) = Real.log (Real.exp 4) := (Real.log_exp 4).symm
      _ ≤ Real.log (N : ℝ) := Real.log_le_log (Real.exp_pos 4) (he4.trans h100)
  refine ⟨hL4, ?_⟩
  have : Real.exp 1 ≤ Real.log (N : ℝ) := by have := Real.exp_one_lt_d9; linarith
  calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
    _ ≤ Real.log (Real.log (N : ℝ)) := Real.log_le_log (Real.exp_pos 1) this

theorem pow_facts (L γ : ℝ) (hL4 : 4 ≤ L) :
    L ^ (4 * γ + 3) = L ^ (4 * γ + 3 / 2) * L * L ^ ((1 : ℝ) / 2) ∧
    L ^ ((1 : ℝ) / 2) * L ^ ((1 : ℝ) / 2) = L ∧ 2 ≤ L ^ ((1 : ℝ) / 2) ∧
    2 * L ^ (4 * γ + 3 / 2) ≤ L ^ (4 * γ + 3) := by
  have hL0 : 0 < L := by linarith
  have h1 : L ^ (4 * γ + 3) = L ^ (4 * γ + 3 / 2) * L * L ^ ((1 : ℝ) / 2) := by
    rw [show 4 * γ + 3 = (4 * γ + 3 / 2) + 1 + 1 / 2 by ring, Real.rpow_add hL0,
      Real.rpow_add hL0, Real.rpow_one]
  have h2 : L ^ ((1 : ℝ) / 2) * L ^ ((1 : ℝ) / 2) = L := by
    rw [← Real.rpow_add hL0]; norm_num
  have h3 : 2 ≤ L ^ ((1 : ℝ) / 2) := by
    have h0 := Real.rpow_nonneg hL0.le ((1 : ℝ) / 2)
    nlinarith
  refine ⟨h1, h2, h3, ?_⟩
  rw [h1]
  have hP := Real.rpow_pos_of_pos hL0 (4 * γ + 3 / 2)
  have : 2 ≤ L * L ^ ((1 : ℝ) / 2) := by nlinarith
  calc 2 * L ^ (4 * γ + 3 / 2) ≤ L ^ (4 * γ + 3 / 2) * (L * L ^ ((1 : ℝ) / 2)) := by nlinarith
    _ = _ := by ring

theorem nat_sqrt_log_le (N : ℕ) (hN : 1 ≤ N) :
    ((Nat.sqrt N * Nat.log 2 N : ℕ) : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 2) * (2 * Real.log (N : ℝ)) := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  push_cast
  have h1 : (Nat.sqrt N : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 2) := by
    rw [← Real.sqrt_eq_rpow]; exact Real.nat_sqrt_le_real_sqrt
  have h2 : (Nat.log 2 N : ℝ) ≤ 2 * Real.log (N : ℝ) := by
    have h := Real.natLog_le_logb N 2
    rw [Real.logb] at h
    have hl2 : (1 : ℝ) / 2 < Real.log 2 := by have := Real.log_two_gt_d9; linarith
    have hL : 0 ≤ Real.log (N : ℝ) := Real.log_natCast_nonneg N
    have h3 : Real.log (N : ℝ) / Real.log 2 ≤ 2 * Real.log (N : ℝ) := by
      rw [div_le_iff₀ (by linarith)]; nlinarith
    have h4 : ((Nat.log 2 N : ℕ) : ℝ) ≤ Real.log ((N : ℕ) : ℝ) / Real.log ((2 : ℕ) : ℝ) := h
    push_cast at h4
    linarith
  exact mul_le_mul h1 h2 (Nat.cast_nonneg _) (Real.rpow_nonneg hNpos.le _)

theorem epsI_le (C₁ N L c P W : ℝ) (hC₁ : 0 < C₁) (hN : 0 < N) (hL0 : 0 < L) (hP : 0 < P)
    (hLc1 : 2 * P ≤ L ^ c) (hW : N / (2 * P) ≤ W) : C₁ * N * L ^ (-c) ≤ C₁ * W := by
  rw [Real.rpow_neg hL0.le, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hC₁.le
  refine le_trans ?_ hW
  rw [← div_eq_mul_inv]
  exact div_le_div_of_nonneg_left hN.le (by positivity) hLc1

theorem epp_le (card L K N cA P W h : ℝ) (hL0 : 0 < L) (hP : 0 < P) (hN : 0 < N) (hh : 0 ≤ h)
    (hcard : card ≤ L ^ cA) (hc0 : 0 ≤ card) (hK : K ≤ h * (2 * L)) (hK0 : 0 ≤ K)
    (h7 : 8 * (L ^ cA * L ^ 3 * P) ≤ h) (hN12 : h * h = N) (hW : N / (2 * P) ≤ W) :
    card * L ^ 2 * K ≤ W / 2 := by
  have hLcA := Real.rpow_pos_of_pos hL0 cA
  have hW2 : N / (4 * P) ≤ W / 2 := by
    have : N / (4 * P) = N / (2 * P) / 2 := by field_simp; ring
    rw [this]; linarith
  refine le_trans ?_ hW2
  rw [le_div_iff₀ (by positivity)]
  calc card * L ^ 2 * K * (4 * P) ≤ L ^ cA * L ^ 2 * (h * (2 * L)) * (4 * P) := by gcongr
    _ = (8 * (L ^ cA * L ^ 3 * P)) * h := by ring
    _ ≤ h * h := by gcongr
    _ = N := hN12

theorem ends_le (C₃ N L Lg P c W Ssum Ke e₁ B7 : ℝ) (k : ℕ) (hC₃ : 0 < C₃) (hN : 0 < N)
    (hL4 : 4 ≤ L) (hLg1 : 1 ≤ Lg) (hP : 0 < P) (hB7 : 0 ≤ B7) (he₁ : 0 < e₁)
    (hLc : L ^ c = P * L * L ^ ((1 : ℝ) / 2)) (hLc0 : 0 < L ^ c)
    (hS0 : 0 ≤ Ssum)
    (hSum : Ssum ≤ 2 ^ k * (2 * e₁ * (L + 2)) * (1 + 2 * (B7 * Lg)) ^ k)
    (hKe : Ke = 8 * e₁ * (2 * C₃ + 2) * 2 ^ k * (1 + 2 * B7) ^ k)
    (h8 : Ke * Lg ^ k ≤ L ^ ((1 : ℝ) / 2)) (hW : N / (2 * P) ≤ W) :
    (2 * C₃ + 2) * (N / L ^ c) * Ssum ≤ W := by
  refine le_trans ?_ hW
  have hL0 : 0 < L := by linarith
  have hLg' : 1 + 2 * (B7 * Lg) ≤ (1 + 2 * B7) * Lg := by nlinarith
  have hpow : (1 + 2 * (B7 * Lg)) ^ k ≤ ((1 + 2 * B7) * Lg) ^ k :=
    pow_le_pow_left₀ (by positivity) hLg' k
  have hbound : Ssum ≤ 2 ^ k * (2 * e₁ * (2 * L)) * ((1 + 2 * B7) ^ k * Lg ^ k) := by
    refine hSum.trans ?_
    rw [← mul_pow]
    gcongr
    linarith
  have hprod : (2 * C₃ + 2) * Ssum ≤ Ke * Lg ^ k * L / 2 := by
    calc (2 * C₃ + 2) * Ssum ≤ (2 * C₃ + 2) * (2 ^ k * (2 * e₁ * (2 * L)) * ((1 + 2 * B7) ^ k * Lg ^ k)) :=
          mul_le_mul_of_nonneg_left hbound (by linarith)
      _ = Ke * Lg ^ k * L / 2 := by rw [hKe]; ring
  have hsq := Real.rpow_pos_of_pos hL0 ((1 : ℝ) / 2)
  rw [le_div_iff₀ (by positivity), hLc]
  calc (2 * C₃ + 2) * (N / (P * L * L ^ ((1 : ℝ) / 2))) * Ssum * (2 * P)
      = (N * (2 * P) / (P * L * L ^ ((1 : ℝ) / 2))) * ((2 * C₃ + 2) * Ssum) := by ring
    _ ≤ (N * (2 * P) / (P * L * L ^ ((1 : ℝ) / 2))) * (Ke * Lg ^ k * L / 2) := by gcongr
    _ ≤ (N * (2 * P) / (P * L * L ^ ((1 : ℝ) / 2))) * (L ^ ((1 : ℝ) / 2) * L / 2) := by gcongr
    _ = N := by field_simp

set_option maxHeartbeats 1000000 in
theorem prop1020_of_parts (hI : TypeIStmt)
    (hII : TypeIICellsStmt (1 / 10) (1 / 10)) (hS : KcThm114.SieveUpperStmt) :
    KcThm114.Prop1020Stmt := by
  intro hyp γ hγ k hk
  obtain ⟨ζ, hζ0, hζ1, B₁, hB₁2, hII'⟩ := hII hyp γ hγ k hk
  refine ⟨B₁, hB₁2, fun B hB => ?_⟩
  have hB2 : 2 ≤ B := le_trans hB₁2 hB
  have hB0 : 0 ≤ B := by linarith
  have hk1 : 1 ≤ k := by
    have : (1 : ℝ) ≤ k := by linarith
    exact_mod_cast this
  obtain ⟨C₂, hC₂, N₂, hT3⟩ := hII' B hB
  set c : ℝ := 4 * γ + 3 with hc
  obtain ⟨C₁, hC₁, N₁, hTI⟩ := hI (1 / 10) (1 / 10) (by norm_num) (by norm_num) (by norm_num)
    (ζ / 2) ζ (by linarith) (by linarith) hζ1 k hk1 B hB2 c (by positivity)
  obtain ⟨C₃, hC₃, N₃, hSv⟩ := hS k hk1 B hB2
  set cA : ℝ := 2 * k * (7 : ℝ) ^ k * B with hcA
  set Ke : ℝ := 8 * Real.exp 1 * (2 * C₃ + 2) * 2 ^ k * (1 + 2 * (7 : ℝ) ^ k * B) ^ k with hKe
  have ev : ∀ᶠ N : ℕ in atTop, (N₁ ≤ N ∧ N₂ ≤ N ∧ N₃ ≤ N ∧ 100 ≤ N) ∧
      (2 * Real.log (N : ℝ) ^ c ≤ (N : ℝ) ^ ((9 : ℝ) / 10)) ∧
      (2 * Real.log (N : ℝ) ^ (cA + c) ≤ (N : ℝ) ^ ((1 : ℝ) / 2)) ∧
      (1 * Real.log (N : ℝ) ^ c ≤ (N : ℝ) ^ ((1 : ℝ) / 5)) ∧
      (11 ≤ Real.log (N : ℝ) ^ (1 - ζ)) ∧
      ((7 : ℝ) ^ ((k : ℝ) - 1) * B * Real.log (Real.log (N : ℝ)) ^ (1 : ℝ) ≤
        Real.log (N : ℝ) ^ (ζ / 2)) ∧
      (8 * Real.log (N : ℝ) ^ (cA + 3 + (4 * γ + 3 / 2)) ≤ (N : ℝ) ^ ((1 : ℝ) / 2)) ∧
      (Ke * Real.log (Real.log (N : ℝ)) ^ (k : ℝ) ≤ Real.log (N : ℝ) ^ ((1 : ℝ) / 2)) := by
    have q1 := ev_nat 2 c ((9 : ℝ) / 10) (by norm_num)
    have q2 := ev_nat 2 (cA + c) ((1 : ℝ) / 2) (by norm_num)
    have q3 := ev_nat 1 c ((1 : ℝ) / 5) (by norm_num)
    have q4 := ((tendsto_rpow_atTop (by linarith : 0 < 1 - ζ)).comp
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)).eventually_ge_atTop 11
    have q5 := ev_nat_loglog ((7 : ℝ) ^ ((k : ℝ) - 1) * B) 1 (ζ / 2) (by linarith)
    have q6 := ev_nat 8 (cA + 3 + (4 * γ + 3 / 2)) ((1 : ℝ) / 2) (by norm_num)
    have q7 := ev_nat_loglog Ke k ((1 : ℝ) / 2) (by norm_num)
    filter_upwards [eventually_ge_atTop N₁, eventually_ge_atTop N₂, eventually_ge_atTop N₃,
      eventually_ge_atTop 100, q1, q2, q3, q4, q5, q6, q7] with N h1 h2 h3 h4 r1 r2 r3 r4 r5 r6 r7
    exact ⟨⟨h1, h2, h3, h4⟩, r1, r2, r3, r4, r5, r6, r7⟩
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp ev
  refine ⟨2 * C₁ + 2 * C₂ + 2, by positivity, N₀, ?_⟩
  intro N hN hEven Pm Pp l hPm hPmPp hPpN hl hlT hw J hJ
  obtain ⟨⟨hN1, hN2, hN3, hN100⟩, P2, P3, P4, P5, P6, P7, P8⟩ := hN₀ N hN
  have h100 : (100 : ℝ) ≤ N := by exact_mod_cast hN100
  have hNpos : (0 : ℝ) < N := by linarith
  set L := Real.log (N : ℝ) with hLdef
  set Lg := Real.log L with hLgdef
  obtain ⟨hL4, hLg1⟩ := log_facts N h100
  have hL0 : 0 < L := by linarith
  have hL1 : 1 ≤ L := by linarith
  have hLg0 : 0 ≤ Lg := by linarith
  set P := L ^ (4 * γ + 3 / 2) with hP
  have hP0 : 0 < P := Real.rpow_pos_of_pos hL0 _
  obtain ⟨hLc, hsq, hhalf, hLc1⟩ := pow_facts L γ hL4
  rw [← hc] at hLc hLc1
  have hLc0 : 0 < L ^ c := Real.rpow_pos_of_pos hL0 _
  -- N powers
  have hN910 : (N : ℝ) ^ ((1 : ℝ) / 10) * (N : ℝ) ^ ((9 : ℝ) / 10) = N := by
    rw [← Real.rpow_add hNpos]; norm_num
  have hN12 : (N : ℝ) ^ ((1 : ℝ) / 2) * (N : ℝ) ^ ((1 : ℝ) / 2) = N := by
    rw [← Real.rpow_add hNpos]; norm_num
  have hN45 : (N : ℝ) ^ ((4 : ℝ) / 5) * (N : ℝ) ^ ((1 : ℝ) / 5) = N := by
    rw [← Real.rpow_add hNpos]; norm_num
  -- the cut point
  set e : ℝ := (N : ℝ) * L ^ (-(4 * γ + 3)) with he
  have he' : e = (N : ℝ) / L ^ c := by
    rw [he, hc, Real.rpow_neg hL0.le, div_eq_mul_inv]
  have he0 : 0 < e := by rw [he']; positivity
  have heN : e ≤ N := by
    rw [he', div_le_iff₀ hLc0]
    have hP1 : 1 ≤ P := Real.one_le_rpow hL1 (by positivity)
    have : 1 ≤ L ^ c := le_trans (by linarith) hLc1
    nlinarith
  have hNe : (N : ℝ) ^ ((1 : ℝ) / 10) < e := by
    rw [he', lt_div_iff₀ hLc0]
    have h1 := Real.rpow_pos_of_pos hNpos ((1 : ℝ) / 10)
    nlinarith
  have he45 : (N : ℝ) ^ ((4 : ℝ) / 5) ≤ e := by
    rw [he', le_div_iff₀ hLc0]
    have h1 := Real.rpow_pos_of_pos hNpos ((4 : ℝ) / 5)
    nlinarith
  have hz : Real.exp (L ^ ζ) < e := by
    refine lt_trans ?_ hNe
    rw [Real.rpow_def_of_pos hNpos]
    apply Real.exp_lt_exp.mpr
    have hsplit : L = L ^ ζ * L ^ (1 - ζ) := by
      rw [← Real.rpow_add hL0]; simp
    have hz0 := Real.rpow_pos_of_pos hL0 ζ
    nlinarith
  have haN : ∀ a ∈ KcThm114.Aset N k (KcThm114.stdLam N B),
      (a : ℝ) * (N : ℝ) ^ ((1 : ℝ) / 2) < e := by
    intro a ha
    have h1 := aset_le_std hB0 hL1 ha
    rw [he', lt_div_iff₀ hLc0]
    have h2 : L ^ (cA + c) = L ^ cA * L ^ c := Real.rpow_add hL0 _ _
    have h3 := Real.rpow_pos_of_pos hNpos ((1 : ℝ) / 2)
    have h4 : (a : ℝ) * L ^ c ≤ L ^ cA * L ^ c := mul_le_mul_of_nonneg_right h1 hLc0.le
    nlinarith
  -- w
  obtain ⟨-, hwlow⟩ := wTl_lower N Pm Pp l (γ + 1 / 2) hL0 hPm hPpN hl hlT hw
  set w := KcThm114.wTl N Pm Pp l with hwdef
  set W := L ^ (-γ) * w with hW
  have hLg_ : L ^ (-γ) = (L ^ γ)⁻¹ := Real.rpow_neg hL0.le γ
  have hLγ0 : 0 < L ^ γ := Real.rpow_pos_of_pos hL0 γ
  have hPγ : P = L ^ γ * L ^ (3 * (γ + 1 / 2)) := by
    rw [hP, ← Real.rpow_add hL0]; congr 1; ring
  have hWlow : (N : ℝ) / (2 * P) ≤ W := by
    rw [hW, hLg_, hPγ]
    have h3 := Real.rpow_pos_of_pos hL0 (3 * (γ + 1 / 2))
    rw [div_le_iff₀ (by positivity)]
    rw [div_le_iff₀ (by positivity)] at hwlow
    calc (N : ℝ) ≤ w * (2 * L ^ (3 * (γ + 1 / 2))) := hwlow
      _ = (L ^ γ)⁻¹ * w * (2 * (L ^ γ * L ^ (3 * (γ + 1 / 2)))) := by field_simp
  have hW0 : 0 < W := lt_of_lt_of_le (by positivity) hWlow
  -- the core bound
  set As := KcThm114.Aset N k (KcThm114.stdLam N B)
  set z := Real.exp (L ^ ζ)
  set U := ⌊(N : ℝ) ^ ((1 : ℝ) / 10)⌋₊
  have hfam : KcThm26.Family N k (KcThm114.stdLam N B) B (ζ / 2) := by
    refine stdLam_family hB0 (ζ / 2) ?_
    simpa [Real.rpow_one] using P6
  have hcore := core_bound N As J e z U U ((N : ℝ) ^ ((1 : ℝ) / 10))
    (C₁ * (N : ℝ) * L ^ (-c)) (C₂ * L ^ (-γ) * w) C₃
    (fun a ha => by
      have := (mem_filter.mp ha).1; exact (mem_Icc.mp this).1)
    (fun a ha => by
      obtain ⟨h1, h2, h3, _⟩ := hJ a ha
      exact ⟨le_trans hPm h1, h2, le_trans h3 hPpN⟩)
    he0.le hz
    (fun S hS => by
      have hv := vaughan_rough_pow ζ ((1 : ℝ) / 10) ((1 : ℝ) / 10) (by norm_num) (by norm_num) N
        (by omega) (Fcells N S (cutJ N e J)) ?_
      · exact hv
      intro v hv0
      by_contra hcon
      apply hv0
      unfold Fcells
      refine sum_eq_zero fun a ha => ?_
      exfalso
      obtain ⟨_, hvN, _, _, hx, _⟩ := mem_filter.mp ha
      apply hcon
      refine ⟨lt_of_lt_of_le hNe (le_trans (le_max_right _ _) hx), by exact_mod_cast hvN⟩)
    (fun S hS => by
      refine hTI N hN1 hEven (KcThm114.stdLam N B) hfam S
        ((hS.trans (filter_subset _ _))) (cutJ N e J) fun a ha => ?_
      have haA : a ∈ As := (filter_subset _ _) (hS ha)
      refine ⟨lt_of_lt_of_le hNe (le_max_right _ _), ?_⟩
      have : (cutJ N e J a).2 ≤ (N : ℝ) - e := min_le_right _ _
      have := haN a haA
      linarith)
    (fun S hS => by
      refine hT3 N hN2 hEven Pm Pp l hPm hPmPp hPpN hl hlT hw S
        ((hS.trans (filter_subset _ _))) (cutJ N e J) (fun a ha => ?_) (fun a ha => ?_)
      · have haA : a ∈ As := (filter_subset _ _) (hS ha)
        have hne := (mem_filter.mp (hS ha)).2
        obtain ⟨h1, h2, h3, h4⟩ := hJ a haA
        have hx : (J a).1 ≤ (cutJ N e J a).1 := le_max_left _ _
        have hy : (cutJ N e J a).2 ≤ (J a).2 := min_le_left _ _
        exact ⟨le_trans h1 hx, hne, le_trans hy h3, by linarith⟩
      · exact ⟨le_max_right _ _, min_le_right _ _⟩)
    (fun a ha => by
      have h1 := hSv N hN3 hEven a ha 0 e le_rfl he0.le heN (by simpa using he45)
      have h2 := hSv N hN3 hEven a ha ((N : ℝ) - e) N (by linarith) (by linarith) le_rfl
        (by simpa using he45)
      have h1' : KcThm114.Rsum N a 0 e ≤ C₃ * KcThm114.Sa N a * e / (a : ℝ) := by
        simpa using h1
      have h2' : KcThm114.Rsum N a ((N : ℝ) - e) N ≤ C₃ * KcThm114.Sa N a * e / (a : ℝ) := by
        simpa using h2
      have : 2 * C₃ * KcThm114.Sa N a * e / (a : ℝ) =
          C₃ * KcThm114.Sa N a * e / (a : ℝ) + C₃ * KcThm114.Sa N a * e / (a : ℝ) := by ring
      rw [this]; exact add_le_add h1' h2')
    (fun a _ => (sa_bounds N a (by omega)).1)
  -- bounding the three terms
  have hεI := epsI_le C₁ N L c P W hC₁ hNpos hL0 hP0 hLc1 hWlow
  have hcard := card_aset_std (N := N) (k := k) hB0 hL1
  have hK := nat_sqrt_log_le N (by omega)
  have hEpp : (As.card : ℝ) * L ^ 2 * ((Nat.sqrt N * Nat.log 2 N : ℕ) : ℝ) ≤ W / 2 := by
    have h7 : L ^ (cA + 3 + (4 * γ + 3 / 2)) = L ^ cA * L ^ 3 * P := by
      rw [Real.rpow_add hL0, Real.rpow_add hL0]; norm_num; left; rfl
    rw [h7] at P7
    exact epp_le _ L _ N cA P W _ hL0 hP0 hNpos (Real.rpow_nonneg hNpos.le _) hcard
      (Nat.cast_nonneg _) hK (Nat.cast_nonneg _) P7 hN12 hWlow
  have hSum := sum_Sa_div_std (N := N) (k := k) hB0 (by omega) hL1
  have hEnds : (2 * C₃ + 2) * e * ∑ a ∈ As, KcThm114.Sa N a / (a : ℝ) ≤ W := by
    rw [Real.rpow_natCast] at P8
    rw [he']
    exact ends_le C₃ N L Lg P c W _ Ke (Real.exp 1) ((7 : ℝ) ^ k * B) k hC₃ hNpos hL4 hLg1 hP0
      (by positivity) (Real.exp_pos 1) hLc hLc0
      (sum_nonneg fun a _ => div_nonneg (sa_bounds N a (by omega)).1 (Nat.cast_nonneg _))
      hSum (by rw [hKe]; ring) P8 hWlow
  calc ∑ a ∈ As, |KcThm114.Delta N a (J a).1 (J a).2|
      ≤ 2 * (C₁ * (N : ℝ) * L ^ (-c) + C₂ * L ^ (-γ) * w +
          (As.card : ℝ) * L ^ 2 * ((Nat.sqrt N * Nat.log 2 N : ℕ) : ℝ)) +
          (2 * C₃ + 2) * e * ∑ a ∈ As, KcThm114.Sa N a / (a : ℝ) := hcore
    _ ≤ 2 * (C₁ * W + C₂ * W + W / 2) + W := by
        have : C₂ * L ^ (-γ) * w = C₂ * W := by rw [hW]; ring
        rw [this]; gcongr
    _ = (2 * C₁ + 2 * C₂ + 2) * L ^ (-γ) * w := by rw [hW]; ring

end KcSec10.TypeI
