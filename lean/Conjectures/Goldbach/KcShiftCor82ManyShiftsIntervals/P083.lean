import Mathlib
import Conjectures.Goldbach.KcShiftCor82ManyShiftsIntervals.P013
import Conjectures.Goldbach.KcShiftCor82ManyShiftsIntervals.P063

/- Original component Conjectures.Goldbach.KcShiftProp71WeightedCount.TypeII.F.PerronSigma.
Source SHA256 de8c8c10932adea3245f5bfe52c76f4e9aadacb30f09125f910aaf926f11d8cc; Git blob 73dd5bfcc65aa67653f0e2f24eaeb47dc38a1415.
Original notices remain below; full upstream license accompanies provenance. -/
section SourcePart001


/-! The Perron step with the factor `ς(c)` (Defs v4, `PerronSigmaStmt`): the proof of
`perronStmt_holds` (F/Perron.lean) with Theorem 2.3 in the form `Thm23hSigmaStmt`, the height
`T = L^Z` with `Z = 2C + E + 6`, so that the truncation error is `O(X L^(-E/2-1))`. -/

namespace KcShiftTII.F

open Finset Complex

open Classical in
set_option maxHeartbeats 8000000 in
/-- The Perron step with the factor `ς(c)`. -/
theorem perronSigma : PerronSigmaStmt := by
  intro hT23 θ₂ ζ ι ϱ δ C E ζβ k hP N hN
  obtain ⟨C₀, hC₀, x₀, hx₀, hmain⟩ := hT23 θ₂ ζ ι ϱ δ C E ζβ k hP N hN
  obtain ⟨hθ0, hθ1, hθζ, hζ1, hζh, hι, hϱ1, hϱ2, hδ, hδ2, hC, hE, hζβ, hF, hk, hιk⟩ := hP
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have htpar : 0 < tpar C E ζ ζβ ι ϱ k := by
    unfold tpar
    have h1 : 0 < (1 / 2) * ((1 / 2) * (ι * (k : ℝ) - ϱ) - Fpar C E ζ ζβ) := by linarith
    have h2 := lt_min one_pos h1
    linarith
  have hA₀ : 0 < A0par C E ζ ζβ ι ϱ k := by unfold A0par; linarith
  have hA₁ : 0 < A1par C E ζ ζβ ι ϱ k := by unfold A1par; linarith
  have hB₀ : 0 < B0par δ C E ζ ζβ ι ϱ k := by
    unfold B0par
    have h0 : 0 < 2 * (k : ℝ) * ι := by positivity
    have h1 : 0 < 12 * (2 * (k : ℝ) * ι + E + 4 * C + 3 * A0par C E ζ ζβ ι ϱ k + 3) := by
      linarith
    exact lt_of_lt_of_le h1 (le_trans (le_max_left _ _) (le_max_left _ _))
  obtain ⟨C₂, hC₂, x₁, hx₁, h22⟩ := Conjectures.Goldbach.KcShiftLem22RoughMoebiusCharacter δ
    (A0par C E ζ ζβ ι ϱ k) (A1par C E ζ ζβ ι ϱ k + 1) ζ hδ hA₀ (by linarith) (by linarith) hζ1 N hN
  obtain ⟨L₀, hL₀⟩ := ev_bounds (2 * C + E + 6) (C + E / 2 + 1) δ θ₂ ζ C₂ (4 * (k : ℝ))
    (by positivity) hδ hθ0 hθζ (by linarith) (by positivity)
  refine ⟨(2 * C + E + 6 + 4) * C₀ + 1, by positivity, max (max x₀ x₁) (Real.exp L₀),
    le_trans hx₀ (le_trans (le_max_left _ _) (le_max_left _ _)), ?_⟩
  intro x hx lam hfam M₁ M₂ hR a b ha hb u v huv β hβ hβs c hc ς hς hςc
  have hxx₀ : x₀ ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hxx₁ : x₁ ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hxe : Real.exp L₀ ≤ x := le_trans (le_max_right _ _) hx
  have hx3 : 3 ≤ x := le_trans hx₀ hxx₀
  have hxpos : 0 < x := by linarith
  have hLL₀ : L₀ ≤ Real.log x := by
    rw [← Real.log_exp L₀]; exact Real.log_le_log (Real.exp_pos _) hxe
  obtain ⟨e98, eC₂, eZ, eθ, eexp⟩ := hL₀ (Real.log x) hLL₀
  have hfam' := hfam
  obtain ⟨hlam1, hlamk, hlam7⟩ := hfam'
  obtain ⟨hM₁δ, hM₂δ, hX1, hX2, -, -, -, -⟩ := hR
  set L := Real.log x with hLdef
  have hL0 : 0 < L := by linarith
  have hL1 : 1 ≤ L := by linarith
  have hlogL : 1 ≤ Real.log L := by
    rw [Real.le_log_iff_exp_le hL0]
    have := Real.exp_one_lt_d9
    linarith
  have hexpL : Real.exp L = x := Real.exp_log hxpos
  have hxδ : 1 ≤ x ^ δ := Real.one_le_rpow (by linarith) hδ.le
  have hM₁r : (1 : ℝ) ≤ M₁ := le_trans hxδ hM₁δ
  have hM₂r : (1 : ℝ) ≤ M₂ := le_trans hxδ hM₂δ
  have hM₁1 : 1 ≤ M₁ := by exact_mod_cast hM₁r
  have hM₂1 : 1 ≤ M₂ := by exact_mod_cast hM₂r
  have hM₁x : (M₁ : ℝ) ≤ x := by nlinarith
  have hB₀L : B0par δ C E ζ ζβ ι ϱ k ≤ B0par δ C E ζ ζβ ι ϱ k * Real.log L :=
    le_mul_of_one_le_right hB₀.le hlogL
  have hadm : Adm k lam := ⟨by linarith, hlam7⟩
  have hcop : ∀ a' ∈ Aset x N k lam, ∀ m : ℕ, (m = 1 ∨ Real.exp (L ^ ζ) < (m.minFac : ℝ)) →
      Nat.Coprime m a' := by
    intro a' ha' m hm
    rcases hm with h1 | h1
    · rw [h1]; exact Nat.coprime_one_left a'
    · have hA : InA x N k lam a' := (Finset.mem_filter.mp ha').2
      apply coprime_of_rough hadm hA
      have : Real.exp (2 * lam k) ≤ Real.exp (L ^ ζ) := Real.exp_le_exp.mpr (by linarith)
      linarith
  set Z : ℝ := 2 * C + E + 6 with hZ
  have hZ4 : 4 ≤ Z := by rw [hZ]; linarith
  set T : ℝ := L ^ Z with hT
  set ℓ : ℝ := L + 10 with hℓ
  set Λ₀ : ℝ := 2 + Real.log (max 1 (T * ℓ)) with hΛ₀
  have hTL : L ≤ T := by
    rw [hT]
    calc L = L ^ (1 : ℝ) := (Real.rpow_one L).symm
      _ ≤ L ^ Z := Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
  have hT4 : 4 ≤ T := by linarith
  have hT0 : 0 < T := by linarith
  have hℓ0 : 0 < ℓ := by rw [hℓ]; linarith
  have hTℓ1 : 1 ≤ T * ℓ := by nlinarith
  have hmaxTℓ : max 1 (T * ℓ) = T * ℓ := max_eq_right hTℓ1
  have hlogT : Real.log T = Z * Real.log L := Real.log_rpow hL0 Z
  have hlogℓ : Real.log ℓ ≤ 1 + Real.log L := by
    have h2L : ℓ ≤ 2 * L := by rw [hℓ]; linarith
    have := Real.log_le_log hℓ0 h2L
    rw [Real.log_mul (by norm_num) hL0.ne'] at this
    have hl2 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num); linarith
    linarith
  have hΛ₀le : Λ₀ ≤ (Z + 4) * Real.log L := by
    rw [hΛ₀, hmaxTℓ, Real.log_mul hT0.ne' hℓ0.ne', hlogT]
    nlinarith
  have hΛ₀L : Λ₀ ≤ L := le_trans hΛ₀le eZ
  have hΛ₀0 : 0 ≤ Λ₀ := by
    rw [hΛ₀]
    have := Real.log_nonneg (le_max_left 1 (T * ℓ))
    linarith
  have hTx3 : T ≤ x ^ 3 := by
    rw [hT, Real.rpow_def_of_pos hL0, ← hexpL, ← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    have : Z * Real.log L ≤ L := le_trans (by nlinarith) eZ
    push_cast; nlinarith
  have hsqrtT : Real.sqrt T = L ^ (Z / 2) := by
    rw [Real.sqrt_eq_rpow, hT, ← Real.rpow_mul hL0.le]; ring_nf
  -- the endpoints
  have hv0 : ∀ y, 0 ≤ v y := fun y => le_trans (huv y).1.le (huv y).2.1
  have hα : ∀ y, 0 < (⌈u y⌉₊ : ℝ) - 1 / 2 := by
    intro y
    have h1 : 1 ≤ ⌈u y⌉₊ := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (huv y).1).ne'
    have h2 : (1 : ℝ) ≤ ⌈u y⌉₊ := by exact_mod_cast h1
    linarith
  have hβ0 : ∀ y, 0 < (⌊v y⌋₊ : ℝ) + 1 / 2 := fun y => by positivity
  have hαβ : ∀ y, (⌈u y⌉₊ : ℝ) - 1 / 2 ≤ (⌊v y⌋₊ : ℝ) + 1 / 2 := by
    intro y
    have h1 : ⌈u y⌉₊ ≤ ⌈v y⌉₊ := Nat.ceil_mono (huv y).2.1
    have h2 := Nat.ceil_le_floor_add_one (v y)
    have h3 : (⌈u y⌉₊ : ℝ) ≤ (⌊v y⌋₊ : ℝ) + 1 := by exact_mod_cast le_trans h1 h2
    linarith
  have hℓαβ : ∀ y, Real.log ((⌊v y⌋₊ : ℝ) + 1 / 2) - Real.log ((⌈u y⌉₊ : ℝ) - 1 / 2) ≤ ℓ := by
    intro y
    have hfl : (⌊v y⌋₊ : ℝ) ≤ 5 * x := le_trans (Nat.floor_le (hv0 y)) (huv y).2.2
    have h1 : Real.log ((⌊v y⌋₊ : ℝ) + 1 / 2) ≤ Real.log (6 * x) :=
      Real.log_le_log (hβ0 y) (by linarith)
    rw [Real.log_mul (by norm_num) hxpos.ne'] at h1
    have h6 : Real.log 6 ≤ 5 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 6 by norm_num); linarith
    have hc1 : (1 : ℝ) ≤ ⌈u y⌉₊ := by
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (huv y).1).ne'
    have h2 : Real.log (1 / 2) ≤ Real.log ((⌈u y⌉₊ : ℝ) - 1 / 2) :=
      Real.log_le_log (by norm_num) (by linarith)
    have h3 : Real.log (1 / 2) = - Real.log 2 := by
      rw [one_div, Real.log_inv]
    have hl2 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num); linarith
    rw [hℓ]
    linarith
  -- the data of the sums
  set ν : ℕ → ℂ := fun m => if m = 1 ∨ Real.exp (L ^ ζ) < (m.minFac : ℝ) then
    ((ArithmeticFunction.moebius m : ℤ) : ℂ) else 0 with hν
  set Vc : ℂ := 1 / (Vmass x N k lam : ℂ) with hVc
  set F : (ℕ × ℕ) × ℕ → ℂ := fun i => ν i.1.1 * (β i.1.2 * Vc *
    (if 0 < ((i.1.1 * i.1.2 : ℕ) : ℤ) - N ∧ i.2 ∣ (((i.1.1 * i.1.2 : ℕ) : ℤ) - N).toNat
      then c ((((i.1.1 * i.1.2 : ℕ) : ℤ) - N).toNat / i.2) else 0)) with hFdef
  set s := (Finset.Ioc a b ×ˢ (Finset.Ioc M₂ (2 * M₂)).filter
    (fun n => Nat.Coprime n N.natAbs)) ×ˢ Aset x N k lam with hs
  set B : ℝ := C₀ * Sbound k lam * ((M₁ : ℝ) * (M₂ : ℝ)) * L ^ (-(E / 2)) * ς with hBdef
  have hLC : 1 ≤ L ^ C := Real.one_le_rpow hL1 hC.le
  have hS1 : 1 ≤ Sbound k lam := by
    unfold Sbound
    have h1 : 0 ≤ ∑ i ∈ Finset.Icc 1 k, lam i := by
      apply Finset.sum_nonneg
      intro i hi
      rw [Finset.mem_Icc] at hi
      exact (lam_pos hadm i hi.1 hi.2).le
    have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have h3 : 0 ≤ (∑ i ∈ Finset.Icc 1 k, lam i) / Real.log 2 := div_nonneg h1 h2.le
    linarith
  have hB0 : 0 ≤ B := by
    rw [hBdef]
    have := Real.rpow_nonneg hL0.le (-(E / 2))
    have : (0 : ℝ) ≤ (M₁ : ℝ) * M₂ := by positivity
    have : 0 ≤ Sbound k lam := by linarith
    exact mul_nonneg (by positivity) hς
  -- Step 1: the sum as a sum over triples
  have hLHS := lhs_eq a b M₂ (fun n => Nat.Coprime n N.natAbs) (Aset x N k lam) ν β c Vc N u v hv0
  refine le_trans (le_of_eq (congrArg norm hLHS)) ?_
  -- Step 2: Theorem 2.3 at every height
  have hB : ∀ t : ℝ, |t| ≤ T → ∀ h : ℕ → ℂ, (∀ y, ‖h y‖ ≤ 1) →
      ‖∑ i ∈ s, h i.2 * F i * ((i.1.1 * i.1.2 : ℕ) : ℂ) ^ (I * (t : ℂ))‖ ≤ B := by
    intro t ht h hh
    have htx : |t| ≤ x ^ 3 := le_trans ht hTx3
    refine le_trans (le_of_eq (congrArg norm (hB_eq a b M₂ (fun n => Nat.Coprime n N.natAbs)
      (Aset x N k lam) ν β c h Vc N t))) ?_
    have hcoef : Coeffs x N C ζ ζβ a b M₂ (2 * M₂)
        (fun m => if a < m ∧ m ≤ b then ν m * (m : ℂ) ^ (I * (t : ℂ)) else 0)
        (fun n => if Nat.Coprime n N.natAbs then β n * (n : ℂ) ^ (I * (t : ℂ)) else 0) := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro m
        dsimp only
        split_ifs with hm
        · rw [norm_mul, norm_natCpow_le m (by omega) t, mul_one]
          have : ‖ν m‖ ≤ 1 := by simp only [hν]; exact norm_nu_le _ m
          linarith
        · rw [norm_zero]; linarith
      · intro n
        dsimp only
        split_ifs with hn
        · by_cases hn0 : n = 0
          · rw [hβs n (fun h' => absurd h'.1 (by omega)), zero_mul, norm_zero]; linarith
          · rw [norm_mul, norm_natCpow_le n (by omega) t, mul_one]; exact hβ n
        · rw [norm_zero]; linarith
      · intro m hm
        dsimp only
        split_ifs with h1
        · have : ν m = 0 := by
            simp only [hν]; rw [if_neg (fun h2 => hm ⟨h1.1, h1.2, h2⟩)]
          rw [this, zero_mul]
        · rfl
      · intro n hn
        dsimp only
        split_ifs with h1
        · rw [hβs n hn, zero_mul]
        · rfl
    have hcond : CondMStar x N (A0par C E ζ ζβ ι ϱ k) (A1par C E ζ ζβ ι ϱ k) M₁
        (fun m => if a < m ∧ m ≤ b then ν m * (m : ℂ) ^ (I * (t : ℂ)) else 0) := by
      intro q _ ξ hq t' ht' u' v' hu' hv'
      have key := h22 x hxx₁ M₁ hM₁δ hM₁x (max u' a) (min v' b) (le_max_of_le_left hu')
        (min_le_of_left_le hv') 0 le_rfl zero_le_one t htx q ξ hq t' ht'
      rw [← hLdef] at key
      refine le_trans (le_of_eq (congrArg norm ?_)) (le_trans key ?_)
      · have hset : Finset.Ioc (max u' a) (min v' b) =
            (Finset.Ioc u' v').filter (fun m => a < m ∧ m ≤ b) := by
          ext m; simp only [Finset.mem_Ioc, Finset.mem_filter, max_lt_iff, le_min_iff]; omega
        rw [hset, Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro m hm
        rw [Finset.mem_Ioc] at hm
        dsimp only
        by_cases hab : a < m ∧ m ≤ b
        · rw [if_pos hab, if_pos hab]
          have hm0 : (m : ℂ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
          rw [Real.rpow_zero, Complex.ofReal_one, mul_one]
          have hexp : (-((0 : ℝ) : ℂ) + I * ((t + t' : ℝ) : ℂ)) =
              I * (t : ℂ) + I * (t' : ℂ) := by push_cast; ring
          rw [hexp, Complex.cpow_add _ _ hm0]
          simp only [hν]
          ring
        · rw [if_neg hab, if_neg hab]; ring
      · rw [show -(A1par C E ζ ζβ ι ϱ k + 1) = -A1par C E ζ ζβ ι ϱ k + -1 by ring,
          Real.rpow_add hL0, Real.rpow_neg_one]
        have hp : 0 ≤ (M₁ : ℝ) * L ^ (-A1par C E ζ ζβ ι ϱ k) := by positivity
        have hc2 : C₂ * L⁻¹ ≤ 1 := by
          rw [← div_eq_mul_inv, div_le_one hL0]; exact eC₂
        calc C₂ * (M₁ : ℝ) * (L ^ (-A1par C E ζ ζβ ι ϱ k) * L⁻¹) =
            (C₂ * L⁻¹) * ((M₁ : ℝ) * L ^ (-A1par C E ζ ζβ ι ϱ k)) := by ring
          _ ≤ 1 * ((M₁ : ℝ) * L ^ (-A1par C E ζ ζβ ι ϱ k)) :=
            mul_le_mul_of_nonneg_right hc2 hp
          _ = _ := one_mul _
    exact hmain x hxx₀ lam M₁ M₂ a b M₂ (2 * M₂) _ _
      ⟨hfam, ⟨hM₁δ, hM₂δ, hX1, hX2, ha, hb, le_rfl, le_rfl⟩, hcoef⟩ hcond h hh c hc ς hς hςc
  have hmem : ∀ i ∈ s, a < i.1.1 ∧ i.1.1 ≤ b ∧ M₂ < i.1.2 ∧ i.1.2 ≤ 2 * M₂ := by
    rintro ⟨⟨m, n⟩, a'⟩ hi
    simp only [hs, Finset.mem_product, Finset.mem_Ioc, Finset.mem_filter] at hi
    exact ⟨hi.1.1.1, hi.1.1.2, hi.1.2.1.1, hi.1.2.1.2⟩
  have hvpos : ∀ i ∈ s, 0 < (fun i : (ℕ × ℕ) × ℕ => i.1.1 * i.1.2) i := by
    intro i hi
    obtain ⟨h1, -, h3, -⟩ := hmem i hi
    exact Nat.mul_pos (by omega) (by omega)
  have hPW := perron_weighted s (fun i => i.1.1 * i.1.2) (fun i => i.2) F
    (fun y => (⌈u y⌉₊ : ℝ) - 1 / 2) (fun y => (⌊v y⌋₊ : ℝ) + 1 / 2) hα hαβ ℓ hℓ0 hℓαβ
    hvpos (fun i _ => half_ne_sub _ _) (fun i _ => half_ne_add _ _) T B hT0 hB
  refine le_trans hPW ?_
  -- Step 3: the error of the truncation
  have hF : ∀ i ∈ s, ‖F i‖ ≤ if Nat.Coprime i.1.1 i.2 ∧
      (i.2 : ℤ) ∣ ((i.1.1 * i.1.2 : ℕ) : ℤ) - N then L ^ C * ‖Vc‖ else 0 := by
    rintro ⟨⟨m, n⟩, a'⟩ hi
    simp only [hs, Finset.mem_product, Finset.mem_Ioc, Finset.mem_filter] at hi
    obtain ⟨⟨⟨hm1, hm2⟩, ⟨hn1, hn2⟩, hnP⟩, ha'⟩ := hi
    simp only [hFdef]
    have hW0 : 0 ≤ L ^ C * ‖Vc‖ := by positivity
    by_cases hνm : m = 1 ∨ Real.exp (L ^ ζ) < (m.minFac : ℝ)
    · by_cases hQ : 0 < ((m * n : ℕ) : ℤ) - N ∧ a' ∣ (((m * n : ℕ) : ℤ) - N).toNat
      · have hdv : (a' : ℤ) ∣ ((m * n : ℕ) : ℤ) - N := by
          have e := Int.toNat_of_nonneg hQ.1.le
          rw [← e]; exact Int.natCast_dvd_natCast.mpr hQ.2
        rw [if_pos hQ, if_pos ⟨hcop a' ha' m hνm, hdv⟩, norm_mul, norm_mul, norm_mul]
        have h1 : ‖ν m‖ ≤ 1 := by simp only [hν]; exact norm_nu_le _ m
        have h2 := hβ n
        have h3 := hc ((((m * n : ℕ) : ℤ) - N).toNat / a')
        have h4 : 0 ≤ ‖Vc‖ := norm_nonneg _
        calc ‖ν m‖ * (‖β n‖ * ‖Vc‖ * ‖c ((((m * n : ℕ) : ℤ) - N).toNat / a')‖) ≤
            1 * (L ^ C * ‖Vc‖ * 1) := by
              apply mul_le_mul h1 _ (by positivity) zero_le_one
              apply mul_le_mul (mul_le_mul_of_nonneg_right h2 h4) h3 (norm_nonneg _)
              positivity
          _ = L ^ C * ‖Vc‖ := by ring
      · rw [if_neg hQ, mul_zero, mul_zero, norm_zero]
        split_ifs
        · exact hW0
        · exact le_rfl
    · have : ν m = 0 := by simp only [hν]; rw [if_neg hνm]
      rw [this, zero_mul, norm_zero]
      split_ifs
      · exact hW0
      · exact le_rfl
  have hApos : ∀ a' ∈ Aset x N k lam, 0 < a' := by
    intro a' ha'
    have h1 := Finset.mem_Icc.mp (Finset.mem_filter.mp ha').1
    omega
  have hErr := err_total M₁ M₂ a b hM₁1 ha hb N
    ((Finset.Ioc M₂ (2 * M₂)).filter (fun n => Nat.Coprime n N.natAbs)) (Aset x N k lam)
    (Finset.filter_subset _ _) hApos F (L ^ C * ‖Vc‖) (by positivity) hF T Λ₀ hT4 hΛ₀0
    (fun y => (⌈u y⌉₊ : ℝ) - 1 / 2) (fun y => (⌊v y⌋₊ : ℝ) + 1 / 2) hα hβ0
  refine le_trans (add_le_add le_rfl hErr) ?_
  -- Step 4: the arithmetic
  have hsum : ∑ a' ∈ Aset x N k lam, (((M₁ : ℝ) * M₂) *
      (1 / Real.sqrt T + 48 * Λ₀ * (1 / Real.sqrt T)) / a' + M₁ * (1 / Real.sqrt T + 2 * Λ₀)) =
      ((M₁ : ℝ) * M₂) * (1 / Real.sqrt T + 48 * Λ₀ * (1 / Real.sqrt T)) *
        ∑ a' ∈ Aset x N k lam, (1 : ℝ) / a' +
      ((Aset x N k lam).card : ℝ) * (M₁ * (1 / Real.sqrt T + 2 * Λ₀)) := by
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl; intro a' _; ring
  rw [hsum]
  have hW1 := inv_V_sum_le (x := x) (N := N) hadm
  have hW2 := inv_V_card_le (x := x) (N := N) hadm
  have hsTpos : 0 < L ^ (Z / 2) := Real.rpow_pos_of_pos hL0 _
  have hsT1 : 1 ≤ L ^ (Z / 2) := Real.one_le_rpow hL1 (by positivity)
  set K1 : ℝ := 1 / Real.sqrt T + 48 * Λ₀ * (1 / Real.sqrt T) with hK1
  set K2 : ℝ := 1 / Real.sqrt T + 2 * Λ₀ with hK2
  have hK1le : K1 ≤ 49 * L / L ^ (Z / 2) := by
    rw [hK1, hsqrtT]
    have : 1 + 48 * Λ₀ ≤ 49 * L := by linarith
    calc 1 / L ^ (Z / 2) + 48 * Λ₀ * (1 / L ^ (Z / 2)) = (1 + 48 * Λ₀) / L ^ (Z / 2) := by ring
      _ ≤ 49 * L / L ^ (Z / 2) := by gcongr
  have hK2le : K2 ≤ 3 * L := by
    rw [hK2, hsqrtT]
    have : 1 / L ^ (Z / 2) ≤ 1 := by rw [div_le_one hsTpos]; exact hsT1
    linarith
  have hK1pos : 0 ≤ K1 := by rw [hK1]; positivity
  have hK2pos : 0 ≤ K2 := by rw [hK2]; positivity
  set X : ℝ := (M₁ : ℝ) * M₂ with hX
  have hX0 : 0 ≤ X := by positivity
  have hM₁0 : (0 : ℝ) ≤ M₁ := by positivity
  set R : ℝ := L ^ (-(E / 2)) with hRdef
  have hR0 : 0 < R := Real.rpow_pos_of_pos hL0 _
  have hLC0 : 0 ≤ L ^ C := by positivity
  have hE1 : L ^ C * ‖Vc‖ * (X * K1 * ∑ a' ∈ Aset x N k lam, (1 : ℝ) / a' +
      ((Aset x N k lam).card : ℝ) * (M₁ * K2)) ≤
      L ^ C * (X * K1 * 1) + L ^ C * (Real.exp (4 * (k : ℝ) * lam k) * (M₁ * K2)) := by
    have e : L ^ C * ‖Vc‖ * (X * K1 * ∑ a' ∈ Aset x N k lam, (1 : ℝ) / a' +
        ((Aset x N k lam).card : ℝ) * (M₁ * K2)) =
        L ^ C * (X * K1 * (‖Vc‖ * ∑ a' ∈ Aset x N k lam, (1 : ℝ) / a')) +
        L ^ C * ((‖Vc‖ * ((Aset x N k lam).card : ℝ)) * (M₁ * K2)) := by ring
    rw [e]
    exact add_le_add
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hW1 (mul_nonneg hX0 hK1pos)) hLC0)
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hW2 (mul_nonneg hM₁0 hK2pos)) hLC0)
  have hpow1 : L ^ C * L * L * L = R * L ^ (Z / 2) := by
    rw [hRdef, ← Real.rpow_add hL0]
    have e1 : L ^ C * L * L * L = L ^ (C + 1 + 1 + 1) := by
      rw [Real.rpow_add hL0, Real.rpow_add hL0, Real.rpow_add hL0, Real.rpow_one]
    rw [e1]; congr 1; rw [hZ]; ring
  have hq : L ^ C * L / L ^ (Z / 2) = R / (L * L) := by
    rw [div_eq_div_iff hsTpos.ne' (by positivity), ← hpow1]; ring
  have hT1 : L ^ C * (X * K1 * 1) ≤ X * R / (2 * L) := by
    calc L ^ C * (X * K1 * 1) ≤ L ^ C * (X * (49 * L / L ^ (Z / 2))) := by
          rw [mul_one]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hK1le hX0) hLC0
      _ = 49 * X * (L ^ C * L / L ^ (Z / 2)) := by ring
      _ = 49 * X * (R / (L * L)) := by rw [hq]
      _ = X * R / L * (49 / L) := by field_simp
      _ ≤ X * R / L * (1 / 2) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          rw [div_le_iff₀ hL0]; linarith
      _ = X * R / (2 * L) := by field_simp
  have hexpk : Real.exp (4 * (k : ℝ) * lam k) ≤ Real.exp (4 * (k : ℝ) * L ^ θ₂) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hlamk (by positivity))
  have hM₁exp : (M₁ : ℝ) * Real.exp (δ * L) ≤ X := by
    have h1 : x ^ δ = Real.exp (δ * L) := by rw [Real.rpow_def_of_pos hxpos, mul_comm]
    rw [hX, ← h1]
    exact mul_le_mul_of_nonneg_left hM₂δ hM₁0
  have hq2 : 6 * (L ^ C * L * L) * Real.exp (4 * (k : ℝ) * L ^ θ₂) ≤ Real.exp (δ * L) * R := by
    have e1 : L ^ (C + E / 2 + 1 + 1) = (L ^ C * L * L) * L ^ (E / 2) := by
      rw [show C + E / 2 + 1 + 1 = (C + 1 + 1) + E / 2 by ring, Real.rpow_add hL0,
        Real.rpow_add hL0, Real.rpow_add hL0, Real.rpow_one]
    have e2 : L ^ (E / 2) * R = 1 := by
      rw [hRdef, ← Real.rpow_add hL0, add_neg_cancel, Real.rpow_zero]
    have h3 := mul_le_mul_of_nonneg_right eexp hR0.le
    rw [e1] at h3
    calc 6 * (L ^ C * L * L) * Real.exp (4 * (k : ℝ) * L ^ θ₂) =
        6 * (L ^ C * L * L * L ^ (E / 2)) * Real.exp (4 * (k : ℝ) * L ^ θ₂) * R := by
          rw [show 6 * (L ^ C * L * L * L ^ (E / 2)) * Real.exp (4 * (k : ℝ) * L ^ θ₂) * R =
            6 * (L ^ C * L * L) * Real.exp (4 * (k : ℝ) * L ^ θ₂) * (L ^ (E / 2) * R) by ring, e2,
            mul_one]
      _ ≤ Real.exp (δ * L) * R := h3
  have hT2 : L ^ C * (Real.exp (4 * (k : ℝ) * lam k) * (M₁ * K2)) ≤ X * R / (2 * L) := by
    calc L ^ C * (Real.exp (4 * (k : ℝ) * lam k) * (M₁ * K2)) ≤
        L ^ C * (Real.exp (4 * (k : ℝ) * L ^ θ₂) * (M₁ * (3 * L))) := by
          apply mul_le_mul_of_nonneg_left _ hLC0
          exact mul_le_mul hexpk (mul_le_mul_of_nonneg_left hK2le hM₁0) (by positivity)
            (by positivity)
      _ = (6 * (L ^ C * L * L) * Real.exp (4 * (k : ℝ) * L ^ θ₂)) * M₁ / (2 * L) := by
          field_simp; ring
      _ ≤ (Real.exp (δ * L) * R) * M₁ / (2 * L) := by
          apply div_le_div_of_nonneg_right _ (by positivity)
          exact mul_le_mul_of_nonneg_right hq2 hM₁0
      _ = ((M₁ : ℝ) * Real.exp (δ * L)) * R / (2 * L) := by ring
      _ ≤ X * R / (2 * L) := by
          apply div_le_div_of_nonneg_right _ (by positivity)
          exact mul_le_mul_of_nonneg_right hM₁exp hR0.le
  have hΛ1 : 1 + Real.log (max 1 (T * ℓ)) ≤ (Z + 4) * Real.log L := by
    rw [hΛ₀] at hΛ₀le; linarith
  have hSL : 1 ≤ Sbound k lam * Real.log L := by nlinarith
  have hXR : X * R ≤ Sbound k lam * X * R * Real.log L := by
    have h0 : 0 ≤ X * R := mul_nonneg hX0 hR0.le
    nlinarith
  calc (1 + Real.log (max 1 (T * ℓ))) * B + L ^ C * ‖Vc‖ * (X * K1 * ∑ a' ∈ Aset x N k lam,
        (1 : ℝ) / a' + ((Aset x N k lam).card : ℝ) * (M₁ * K2)) ≤
      (Z + 4) * Real.log L * B + (X * R / (2 * L) + X * R / (2 * L)) :=
        (add_le_add (mul_le_mul_of_nonneg_right hΛ1 hB0) (le_trans hE1 (add_le_add hT1 hT2)))
    _ ≤ ((Z + 4) * C₀ + 1) * Sbound k lam * X * R * (ς + 1 / L) * Real.log L := by
        have hS0 : 0 ≤ Sbound k lam := by linarith
        have hl0 : (0 : ℝ) ≤ Real.log L := by linarith
        have hiL : (0 : ℝ) ≤ 1 / L := by positivity
        have n1 : 0 ≤ (Z + 4) * C₀ * Sbound k lam * X * R * (1 / L) * Real.log L :=
          mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
            (by linarith) hC₀.le) hS0) hX0) hR0.le) hiL) hl0
        have n2 : 0 ≤ Sbound k lam * X * R * ς * Real.log L :=
          mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hS0 hX0) hR0.le) hς) hl0
        have h2 : X * R / (2 * L) + X * R / (2 * L) = X * R * (1 / L) := by field_simp; ring
        have hXR' := mul_le_mul_of_nonneg_right hXR hiL
        have expand : ((Z + 4) * C₀ + 1) * Sbound k lam * X * R * (ς + 1 / L) * Real.log L =
            (Z + 4) * Real.log L * (C₀ * Sbound k lam * X * R * ς) +
            (Z + 4) * C₀ * Sbound k lam * X * R * (1 / L) * Real.log L +
            Sbound k lam * X * R * ς * Real.log L +
            Sbound k lam * X * R * Real.log L * (1 / L) := by ring
        rw [hBdef, expand, h2]
        linarith

/- Uniform Perron step using the fixed-shift1 rough-character estimate. -/
open Classical in
set_option maxHeartbeats 8000000 in
theorem perronSigma_uniformN (hT23 : KcCor82Uniform.Thm23SigmaUniform) :
    KcCor82Uniform.Cor62SigmaUniform := by
  intro θ₂ ζ ι ϱ δ C E ζβ k hP H hH
  obtain ⟨B₂, hB₂2, hB₂base, hT⟩ := hT23 θ₂ ζ ι ϱ δ C E ζβ k hP H hH
  refine ⟨B₂, hB₂2, hB₂base, ?_⟩
  intro Bstrong hBstrong
  obtain ⟨C₀, hC₀, x₀, hx₀, hmain⟩ := hT Bstrong hBstrong
  obtain ⟨hθ0, hθ1, hθζ, hζ1, hζh, hι, hϱ1, hϱ2, hδ, hδ2, hC, hE, hζβ, hF, hk, hιk⟩ := hP
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have htpar : 0 < tpar C E ζ ζβ ι ϱ k := by
    unfold tpar
    have h1 : 0 < (1 / 2) * ((1 / 2) * (ι * (k : ℝ) - ϱ) - Fpar C E ζ ζβ) := by linarith
    have h2 := lt_min one_pos h1
    linarith
  have hA₀ : 0 < A0par C E ζ ζβ ι ϱ k := by unfold A0par; linarith
  have hA₁ : 0 < A1par C E ζ ζβ ι ϱ k := by unfold A1par; linarith
  have hB₀ : 0 < B0par δ C E ζ ζβ ι ϱ k := by
    unfold B0par
    have h0 : 0 < 2 * (k : ℝ) * ι := by positivity
    have h1 : 0 < 12 * (2 * (k : ℝ) * ι + E + 4 * C + 3 * A0par C E ζ ζβ ι ϱ k + 3) := by
      linarith
    exact lt_of_lt_of_le h1 (le_trans (le_max_left _ _) (le_max_left _ _))
  obtain ⟨x₁, hx₁, hrough⟩ := KcCor82Uniform.rough_condMStar_uniform δ
    (A0par C E ζ ζβ ι ϱ k) (A1par C E ζ ζβ ι ϱ k + 5 * H / 2) ζ H
    hδ hA₀ (by linarith) (by linarith) hζ1 hH
  obtain ⟨L₀, hL₀⟩ := ev_bounds (2 * C + E + 6) (C + E / 2 + 1) δ θ₂ ζ 1 (4 * (k : ℝ))
    (by positivity) hδ hθ0 hθζ (by linarith) (by positivity)
  refine ⟨(2 * C + E + 6 + 4) * C₀ + 1, by positivity, max (max x₀ x₁) (Real.exp L₀),
    le_trans hx₀ (le_trans (le_max_left _ _) (le_max_left _ _)), ?_⟩
  intro x hx N hN hNlog lam hfam M₁ M₂ hR a b ha hb u v huv β hβ hβs c hc ς hς hςc
  have hxx₀ : x₀ ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hxx₁ : x₁ ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hxe : Real.exp L₀ ≤ x := le_trans (le_max_right _ _) hx
  have hx3 : 3 ≤ x := le_trans hx₀ hxx₀
  have hxpos : 0 < x := by linarith
  have hLL₀ : L₀ ≤ Real.log x := by
    rw [← Real.log_exp L₀]; exact Real.log_le_log (Real.exp_pos _) hxe
  obtain ⟨e98, eC₂, eZ, eθ, eexp⟩ := hL₀ (Real.log x) hLL₀
  have hfamStrong := hfam
  have hxlog1 : 1 ≤ Real.log x := by linarith
  have hfam : Family x k lam (B0par δ C E ζ ζβ ι ϱ k) θ₂ :=
    ⟨(mul_le_mul_of_nonneg_right (hB₂base.trans hBstrong)
      (Real.log_nonneg hxlog1)).trans hfamStrong.1, hfamStrong.2⟩
  have hfam' := hfam
  obtain ⟨hlam1, hlamk, hlam7⟩ := hfam'
  obtain ⟨hM₁δ, hM₂δ, hX1, hX2, -, -, -, -⟩ := hR
  set L := Real.log x with hLdef
  have hL0 : 0 < L := by linarith
  have hL1 : 1 ≤ L := by linarith
  have hlogL : 1 ≤ Real.log L := by
    rw [Real.le_log_iff_exp_le hL0]
    have := Real.exp_one_lt_d9
    linarith
  have hexpL : Real.exp L = x := Real.exp_log hxpos
  have hxδ : 1 ≤ x ^ δ := Real.one_le_rpow (by linarith) hδ.le
  have hM₁r : (1 : ℝ) ≤ M₁ := le_trans hxδ hM₁δ
  have hM₂r : (1 : ℝ) ≤ M₂ := le_trans hxδ hM₂δ
  have hM₁1 : 1 ≤ M₁ := by exact_mod_cast hM₁r
  have hM₂1 : 1 ≤ M₂ := by exact_mod_cast hM₂r
  have hM₁x : (M₁ : ℝ) ≤ x := by nlinarith
  have hB₀L : B0par δ C E ζ ζβ ι ϱ k ≤ B0par δ C E ζ ζβ ι ϱ k * Real.log L :=
    le_mul_of_one_le_right hB₀.le hlogL
  have hadm : Adm k lam := ⟨by linarith, hlam7⟩
  have hcop : ∀ a' ∈ Aset x N k lam, ∀ m : ℕ, (m = 1 ∨ Real.exp (L ^ ζ) < (m.minFac : ℝ)) →
      Nat.Coprime m a' := by
    intro a' ha' m hm
    rcases hm with h1 | h1
    · rw [h1]; exact Nat.coprime_one_left a'
    · have hA : InA x N k lam a' := (Finset.mem_filter.mp ha').2
      apply coprime_of_rough hadm hA
      have : Real.exp (2 * lam k) ≤ Real.exp (L ^ ζ) := Real.exp_le_exp.mpr (by linarith)
      linarith
  set Z : ℝ := 2 * C + E + 6 with hZ
  have hZ4 : 4 ≤ Z := by rw [hZ]; linarith
  set T : ℝ := L ^ Z with hT
  set ℓ : ℝ := L + 10 with hℓ
  set Λ₀ : ℝ := 2 + Real.log (max 1 (T * ℓ)) with hΛ₀
  have hTL : L ≤ T := by
    rw [hT]
    calc L = L ^ (1 : ℝ) := (Real.rpow_one L).symm
      _ ≤ L ^ Z := Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
  have hT4 : 4 ≤ T := by linarith
  have hT0 : 0 < T := by linarith
  have hℓ0 : 0 < ℓ := by rw [hℓ]; linarith
  have hTℓ1 : 1 ≤ T * ℓ := by nlinarith
  have hmaxTℓ : max 1 (T * ℓ) = T * ℓ := max_eq_right hTℓ1
  have hlogT : Real.log T = Z * Real.log L := Real.log_rpow hL0 Z
  have hlogℓ : Real.log ℓ ≤ 1 + Real.log L := by
    have h2L : ℓ ≤ 2 * L := by rw [hℓ]; linarith
    have := Real.log_le_log hℓ0 h2L
    rw [Real.log_mul (by norm_num) hL0.ne'] at this
    have hl2 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num); linarith
    linarith
  have hΛ₀le : Λ₀ ≤ (Z + 4) * Real.log L := by
    rw [hΛ₀, hmaxTℓ, Real.log_mul hT0.ne' hℓ0.ne', hlogT]
    nlinarith
  have hΛ₀L : Λ₀ ≤ L := le_trans hΛ₀le eZ
  have hΛ₀0 : 0 ≤ Λ₀ := by
    rw [hΛ₀]
    have := Real.log_nonneg (le_max_left 1 (T * ℓ))
    linarith
  have hTx3 : T ≤ x ^ 3 := by
    rw [hT, Real.rpow_def_of_pos hL0, ← hexpL, ← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    have : Z * Real.log L ≤ L := le_trans (by nlinarith) eZ
    push_cast; nlinarith
  have hsqrtT : Real.sqrt T = L ^ (Z / 2) := by
    rw [Real.sqrt_eq_rpow, hT, ← Real.rpow_mul hL0.le]; ring_nf
  -- the endpoints
  have hv0 : ∀ y, 0 ≤ v y := fun y => le_trans (huv y).1.le (huv y).2.1
  have hα : ∀ y, 0 < (⌈u y⌉₊ : ℝ) - 1 / 2 := by
    intro y
    have h1 : 1 ≤ ⌈u y⌉₊ := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (huv y).1).ne'
    have h2 : (1 : ℝ) ≤ ⌈u y⌉₊ := by exact_mod_cast h1
    linarith
  have hβ0 : ∀ y, 0 < (⌊v y⌋₊ : ℝ) + 1 / 2 := fun y => by positivity
  have hαβ : ∀ y, (⌈u y⌉₊ : ℝ) - 1 / 2 ≤ (⌊v y⌋₊ : ℝ) + 1 / 2 := by
    intro y
    have h1 : ⌈u y⌉₊ ≤ ⌈v y⌉₊ := Nat.ceil_mono (huv y).2.1
    have h2 := Nat.ceil_le_floor_add_one (v y)
    have h3 : (⌈u y⌉₊ : ℝ) ≤ (⌊v y⌋₊ : ℝ) + 1 := by exact_mod_cast le_trans h1 h2
    linarith
  have hℓαβ : ∀ y, Real.log ((⌊v y⌋₊ : ℝ) + 1 / 2) - Real.log ((⌈u y⌉₊ : ℝ) - 1 / 2) ≤ ℓ := by
    intro y
    have hfl : (⌊v y⌋₊ : ℝ) ≤ 5 * x := le_trans (Nat.floor_le (hv0 y)) (huv y).2.2
    have h1 : Real.log ((⌊v y⌋₊ : ℝ) + 1 / 2) ≤ Real.log (6 * x) :=
      Real.log_le_log (hβ0 y) (by linarith)
    rw [Real.log_mul (by norm_num) hxpos.ne'] at h1
    have h6 : Real.log 6 ≤ 5 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 6 by norm_num); linarith
    have hc1 : (1 : ℝ) ≤ ⌈u y⌉₊ := by
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (huv y).1).ne'
    have h2 : Real.log (1 / 2) ≤ Real.log ((⌈u y⌉₊ : ℝ) - 1 / 2) :=
      Real.log_le_log (by norm_num) (by linarith)
    have h3 : Real.log (1 / 2) = - Real.log 2 := by
      rw [one_div, Real.log_inv]
    have hl2 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num); linarith
    rw [hℓ]
    linarith
  -- the data of the sums
  set ν : ℕ → ℂ := fun m => if m = 1 ∨ Real.exp (L ^ ζ) < (m.minFac : ℝ) then
    ((ArithmeticFunction.moebius m : ℤ) : ℂ) else 0 with hν
  set Vc : ℂ := 1 / (Vmass x N k lam : ℂ) with hVc
  set F : (ℕ × ℕ) × ℕ → ℂ := fun i => ν i.1.1 * (β i.1.2 * Vc *
    (if 0 < ((i.1.1 * i.1.2 : ℕ) : ℤ) - N ∧ i.2 ∣ (((i.1.1 * i.1.2 : ℕ) : ℤ) - N).toNat
      then c ((((i.1.1 * i.1.2 : ℕ) : ℤ) - N).toNat / i.2) else 0)) with hFdef
  set s := (Finset.Ioc a b ×ˢ (Finset.Ioc M₂ (2 * M₂)).filter
    (fun n => Nat.Coprime n N.natAbs)) ×ˢ Aset x N k lam with hs
  set B : ℝ := C₀ * Sbound k lam * ((M₁ : ℝ) * (M₂ : ℝ)) * L ^ (-(E / 2)) * ς with hBdef
  have hLC : 1 ≤ L ^ C := Real.one_le_rpow hL1 hC.le
  have hS1 : 1 ≤ Sbound k lam := by
    unfold Sbound
    have h1 : 0 ≤ ∑ i ∈ Finset.Icc 1 k, lam i := by
      apply Finset.sum_nonneg
      intro i hi
      rw [Finset.mem_Icc] at hi
      exact (lam_pos hadm i hi.1 hi.2).le
    have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have h3 : 0 ≤ (∑ i ∈ Finset.Icc 1 k, lam i) / Real.log 2 := div_nonneg h1 h2.le
    linarith
  have hB0 : 0 ≤ B := by
    rw [hBdef]
    have := Real.rpow_nonneg hL0.le (-(E / 2))
    have : (0 : ℝ) ≤ (M₁ : ℝ) * M₂ := by positivity
    have : 0 ≤ Sbound k lam := by linarith
    exact mul_nonneg (by positivity) hς
  -- Step 1: the sum as a sum over triples
  have hLHS := lhs_eq a b M₂ (fun n => Nat.Coprime n N.natAbs) (Aset x N k lam) ν β c Vc N u v hv0
  refine le_trans (le_of_eq (congrArg norm hLHS)) ?_
  -- Step 2: Theorem 2.3 at every height
  have hB : ∀ t : ℝ, |t| ≤ T → ∀ h : ℕ → ℂ, (∀ y, ‖h y‖ ≤ 1) →
      ‖∑ i ∈ s, h i.2 * F i * ((i.1.1 * i.1.2 : ℕ) : ℂ) ^ (I * (t : ℂ))‖ ≤ B := by
    intro t ht h hh
    have htx : |t| ≤ x ^ 3 := le_trans ht hTx3
    refine le_trans (le_of_eq (congrArg norm (hB_eq a b M₂ (fun n => Nat.Coprime n N.natAbs)
      (Aset x N k lam) ν β c h Vc N t))) ?_
    have hcoef : Coeffs x N C ζ ζβ a b M₂ (2 * M₂)
        (fun m => if a < m ∧ m ≤ b then ν m * (m : ℂ) ^ (I * (t : ℂ)) else 0)
        (fun n => if Nat.Coprime n N.natAbs then β n * (n : ℂ) ^ (I * (t : ℂ)) else 0) := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro m
        dsimp only
        split_ifs with hm
        · rw [norm_mul, norm_natCpow_le m (by omega) t, mul_one]
          have : ‖ν m‖ ≤ 1 := by simp only [hν]; exact norm_nu_le _ m
          linarith
        · rw [norm_zero]; linarith
      · intro n
        dsimp only
        split_ifs with hn
        · by_cases hn0 : n = 0
          · rw [hβs n (fun h' => absurd h'.1 (by omega)), zero_mul, norm_zero]; linarith
          · rw [norm_mul, norm_natCpow_le n (by omega) t, mul_one]; exact hβ n
        · rw [norm_zero]; linarith
      · intro m hm
        dsimp only
        split_ifs with h1
        · have : ν m = 0 := by
            simp only [hν]; rw [if_neg (fun h2 => hm ⟨h1.1, h1.2, h2⟩)]
          rw [this, zero_mul]
        · rfl
      · intro n hn
        dsimp only
        split_ifs with h1
        · rw [hβs n hn, zero_mul]
        · rfl
    have hcond : CondMStar x N (A0par C E ζ ζβ ι ϱ k)
        (A1par C E ζ ζβ ι ϱ k + 5 * H / 2) M₁
        (fun m => if a < m ∧ m ≤ b then ν m * (m : ℂ) ^ (I * (t : ℂ)) else 0) := by
      simpa only [hν, hLdef] using
        hrough x hxx₁ N hNlog M₁ hM₁δ hM₁x a b ha hb t htx
    exact hmain x hxx₀ N hN hNlog lam M₁ M₂ a b M₂ (2 * M₂) _ _
      ⟨hfamStrong, ⟨hM₁δ, hM₂δ, hX1, hX2, ha, hb, le_rfl, le_rfl⟩, hcoef⟩ hcond h hh c hc ς hς hςc
  have hmem : ∀ i ∈ s, a < i.1.1 ∧ i.1.1 ≤ b ∧ M₂ < i.1.2 ∧ i.1.2 ≤ 2 * M₂ := by
    rintro ⟨⟨m, n⟩, a'⟩ hi
    simp only [hs, Finset.mem_product, Finset.mem_Ioc, Finset.mem_filter] at hi
    exact ⟨hi.1.1.1, hi.1.1.2, hi.1.2.1.1, hi.1.2.1.2⟩
  have hvpos : ∀ i ∈ s, 0 < (fun i : (ℕ × ℕ) × ℕ => i.1.1 * i.1.2) i := by
    intro i hi
    obtain ⟨h1, -, h3, -⟩ := hmem i hi
    exact Nat.mul_pos (by omega) (by omega)
  have hPW := perron_weighted s (fun i => i.1.1 * i.1.2) (fun i => i.2) F
    (fun y => (⌈u y⌉₊ : ℝ) - 1 / 2) (fun y => (⌊v y⌋₊ : ℝ) + 1 / 2) hα hαβ ℓ hℓ0 hℓαβ
    hvpos (fun i _ => half_ne_sub _ _) (fun i _ => half_ne_add _ _) T B hT0 hB
  refine le_trans hPW ?_
  -- Step 3: the error of the truncation
  have hF : ∀ i ∈ s, ‖F i‖ ≤ if Nat.Coprime i.1.1 i.2 ∧
      (i.2 : ℤ) ∣ ((i.1.1 * i.1.2 : ℕ) : ℤ) - N then L ^ C * ‖Vc‖ else 0 := by
    rintro ⟨⟨m, n⟩, a'⟩ hi
    simp only [hs, Finset.mem_product, Finset.mem_Ioc, Finset.mem_filter] at hi
    obtain ⟨⟨⟨hm1, hm2⟩, ⟨hn1, hn2⟩, hnP⟩, ha'⟩ := hi
    simp only [hFdef]
    have hW0 : 0 ≤ L ^ C * ‖Vc‖ := by positivity
    by_cases hνm : m = 1 ∨ Real.exp (L ^ ζ) < (m.minFac : ℝ)
    · by_cases hQ : 0 < ((m * n : ℕ) : ℤ) - N ∧ a' ∣ (((m * n : ℕ) : ℤ) - N).toNat
      · have hdv : (a' : ℤ) ∣ ((m * n : ℕ) : ℤ) - N := by
          have e := Int.toNat_of_nonneg hQ.1.le
          rw [← e]; exact Int.natCast_dvd_natCast.mpr hQ.2
        rw [if_pos hQ, if_pos ⟨hcop a' ha' m hνm, hdv⟩, norm_mul, norm_mul, norm_mul]
        have h1 : ‖ν m‖ ≤ 1 := by simp only [hν]; exact norm_nu_le _ m
        have h2 := hβ n
        have h3 := hc ((((m * n : ℕ) : ℤ) - N).toNat / a')
        have h4 : 0 ≤ ‖Vc‖ := norm_nonneg _
        calc ‖ν m‖ * (‖β n‖ * ‖Vc‖ * ‖c ((((m * n : ℕ) : ℤ) - N).toNat / a')‖) ≤
            1 * (L ^ C * ‖Vc‖ * 1) := by
              apply mul_le_mul h1 _ (by positivity) zero_le_one
              apply mul_le_mul (mul_le_mul_of_nonneg_right h2 h4) h3 (norm_nonneg _)
              positivity
          _ = L ^ C * ‖Vc‖ := by ring
      · rw [if_neg hQ, mul_zero, mul_zero, norm_zero]
        split_ifs
        · exact hW0
        · exact le_rfl
    · have : ν m = 0 := by simp only [hν]; rw [if_neg hνm]
      rw [this, zero_mul, norm_zero]
      split_ifs
      · exact hW0
      · exact le_rfl
  have hApos : ∀ a' ∈ Aset x N k lam, 0 < a' := by
    intro a' ha'
    have h1 := Finset.mem_Icc.mp (Finset.mem_filter.mp ha').1
    omega
  have hErr := err_total M₁ M₂ a b hM₁1 ha hb N
    ((Finset.Ioc M₂ (2 * M₂)).filter (fun n => Nat.Coprime n N.natAbs)) (Aset x N k lam)
    (Finset.filter_subset _ _) hApos F (L ^ C * ‖Vc‖) (by positivity) hF T Λ₀ hT4 hΛ₀0
    (fun y => (⌈u y⌉₊ : ℝ) - 1 / 2) (fun y => (⌊v y⌋₊ : ℝ) + 1 / 2) hα hβ0
  refine le_trans (add_le_add le_rfl hErr) ?_
  -- Step 4: the arithmetic
  have hsum : ∑ a' ∈ Aset x N k lam, (((M₁ : ℝ) * M₂) *
      (1 / Real.sqrt T + 48 * Λ₀ * (1 / Real.sqrt T)) / a' + M₁ * (1 / Real.sqrt T + 2 * Λ₀)) =
      ((M₁ : ℝ) * M₂) * (1 / Real.sqrt T + 48 * Λ₀ * (1 / Real.sqrt T)) *
        ∑ a' ∈ Aset x N k lam, (1 : ℝ) / a' +
      ((Aset x N k lam).card : ℝ) * (M₁ * (1 / Real.sqrt T + 2 * Λ₀)) := by
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl; intro a' _; ring
  rw [hsum]
  have hW1 := inv_V_sum_le (x := x) (N := N) hadm
  have hW2 := inv_V_card_le (x := x) (N := N) hadm
  have hsTpos : 0 < L ^ (Z / 2) := Real.rpow_pos_of_pos hL0 _
  have hsT1 : 1 ≤ L ^ (Z / 2) := Real.one_le_rpow hL1 (by positivity)
  set K1 : ℝ := 1 / Real.sqrt T + 48 * Λ₀ * (1 / Real.sqrt T) with hK1
  set K2 : ℝ := 1 / Real.sqrt T + 2 * Λ₀ with hK2
  have hK1le : K1 ≤ 49 * L / L ^ (Z / 2) := by
    rw [hK1, hsqrtT]
    have : 1 + 48 * Λ₀ ≤ 49 * L := by linarith
    calc 1 / L ^ (Z / 2) + 48 * Λ₀ * (1 / L ^ (Z / 2)) = (1 + 48 * Λ₀) / L ^ (Z / 2) := by ring
      _ ≤ 49 * L / L ^ (Z / 2) := by gcongr
  have hK2le : K2 ≤ 3 * L := by
    rw [hK2, hsqrtT]
    have : 1 / L ^ (Z / 2) ≤ 1 := by rw [div_le_one hsTpos]; exact hsT1
    linarith
  have hK1pos : 0 ≤ K1 := by rw [hK1]; positivity
  have hK2pos : 0 ≤ K2 := by rw [hK2]; positivity
  set X : ℝ := (M₁ : ℝ) * M₂ with hX
  have hX0 : 0 ≤ X := by positivity
  have hM₁0 : (0 : ℝ) ≤ M₁ := by positivity
  set R : ℝ := L ^ (-(E / 2)) with hRdef
  have hR0 : 0 < R := Real.rpow_pos_of_pos hL0 _
  have hLC0 : 0 ≤ L ^ C := by positivity
  have hE1 : L ^ C * ‖Vc‖ * (X * K1 * ∑ a' ∈ Aset x N k lam, (1 : ℝ) / a' +
      ((Aset x N k lam).card : ℝ) * (M₁ * K2)) ≤
      L ^ C * (X * K1 * 1) + L ^ C * (Real.exp (4 * (k : ℝ) * lam k) * (M₁ * K2)) := by
    have e : L ^ C * ‖Vc‖ * (X * K1 * ∑ a' ∈ Aset x N k lam, (1 : ℝ) / a' +
        ((Aset x N k lam).card : ℝ) * (M₁ * K2)) =
        L ^ C * (X * K1 * (‖Vc‖ * ∑ a' ∈ Aset x N k lam, (1 : ℝ) / a')) +
        L ^ C * ((‖Vc‖ * ((Aset x N k lam).card : ℝ)) * (M₁ * K2)) := by ring
    rw [e]
    exact add_le_add
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hW1 (mul_nonneg hX0 hK1pos)) hLC0)
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hW2 (mul_nonneg hM₁0 hK2pos)) hLC0)
  have hpow1 : L ^ C * L * L * L = R * L ^ (Z / 2) := by
    rw [hRdef, ← Real.rpow_add hL0]
    have e1 : L ^ C * L * L * L = L ^ (C + 1 + 1 + 1) := by
      rw [Real.rpow_add hL0, Real.rpow_add hL0, Real.rpow_add hL0, Real.rpow_one]
    rw [e1]; congr 1; rw [hZ]; ring
  have hq : L ^ C * L / L ^ (Z / 2) = R / (L * L) := by
    rw [div_eq_div_iff hsTpos.ne' (by positivity), ← hpow1]; ring
  have hT1 : L ^ C * (X * K1 * 1) ≤ X * R / (2 * L) := by
    calc L ^ C * (X * K1 * 1) ≤ L ^ C * (X * (49 * L / L ^ (Z / 2))) := by
          rw [mul_one]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hK1le hX0) hLC0
      _ = 49 * X * (L ^ C * L / L ^ (Z / 2)) := by ring
      _ = 49 * X * (R / (L * L)) := by rw [hq]
      _ = X * R / L * (49 / L) := by field_simp
      _ ≤ X * R / L * (1 / 2) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          rw [div_le_iff₀ hL0]; linarith
      _ = X * R / (2 * L) := by field_simp
  have hexpk : Real.exp (4 * (k : ℝ) * lam k) ≤ Real.exp (4 * (k : ℝ) * L ^ θ₂) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hlamk (by positivity))
  have hM₁exp : (M₁ : ℝ) * Real.exp (δ * L) ≤ X := by
    have h1 : x ^ δ = Real.exp (δ * L) := by rw [Real.rpow_def_of_pos hxpos, mul_comm]
    rw [hX, ← h1]
    exact mul_le_mul_of_nonneg_left hM₂δ hM₁0
  have hq2 : 6 * (L ^ C * L * L) * Real.exp (4 * (k : ℝ) * L ^ θ₂) ≤ Real.exp (δ * L) * R := by
    have e1 : L ^ (C + E / 2 + 1 + 1) = (L ^ C * L * L) * L ^ (E / 2) := by
      rw [show C + E / 2 + 1 + 1 = (C + 1 + 1) + E / 2 by ring, Real.rpow_add hL0,
        Real.rpow_add hL0, Real.rpow_add hL0, Real.rpow_one]
    have e2 : L ^ (E / 2) * R = 1 := by
      rw [hRdef, ← Real.rpow_add hL0, add_neg_cancel, Real.rpow_zero]
    have h3 := mul_le_mul_of_nonneg_right eexp hR0.le
    rw [e1] at h3
    calc 6 * (L ^ C * L * L) * Real.exp (4 * (k : ℝ) * L ^ θ₂) =
        6 * (L ^ C * L * L * L ^ (E / 2)) * Real.exp (4 * (k : ℝ) * L ^ θ₂) * R := by
          rw [show 6 * (L ^ C * L * L * L ^ (E / 2)) * Real.exp (4 * (k : ℝ) * L ^ θ₂) * R =
            6 * (L ^ C * L * L) * Real.exp (4 * (k : ℝ) * L ^ θ₂) * (L ^ (E / 2) * R) by ring, e2,
            mul_one]
      _ ≤ Real.exp (δ * L) * R := h3
  have hT2 : L ^ C * (Real.exp (4 * (k : ℝ) * lam k) * (M₁ * K2)) ≤ X * R / (2 * L) := by
    calc L ^ C * (Real.exp (4 * (k : ℝ) * lam k) * (M₁ * K2)) ≤
        L ^ C * (Real.exp (4 * (k : ℝ) * L ^ θ₂) * (M₁ * (3 * L))) := by
          apply mul_le_mul_of_nonneg_left _ hLC0
          exact mul_le_mul hexpk (mul_le_mul_of_nonneg_left hK2le hM₁0) (by positivity)
            (by positivity)
      _ = (6 * (L ^ C * L * L) * Real.exp (4 * (k : ℝ) * L ^ θ₂)) * M₁ / (2 * L) := by
          field_simp; ring
      _ ≤ (Real.exp (δ * L) * R) * M₁ / (2 * L) := by
          apply div_le_div_of_nonneg_right _ (by positivity)
          exact mul_le_mul_of_nonneg_right hq2 hM₁0
      _ = ((M₁ : ℝ) * Real.exp (δ * L)) * R / (2 * L) := by ring
      _ ≤ X * R / (2 * L) := by
          apply div_le_div_of_nonneg_right _ (by positivity)
          exact mul_le_mul_of_nonneg_right hM₁exp hR0.le
  have hΛ1 : 1 + Real.log (max 1 (T * ℓ)) ≤ (Z + 4) * Real.log L := by
    rw [hΛ₀] at hΛ₀le; linarith
  have hSL : 1 ≤ Sbound k lam * Real.log L := by nlinarith
  have hXR : X * R ≤ Sbound k lam * X * R * Real.log L := by
    have h0 : 0 ≤ X * R := mul_nonneg hX0 hR0.le
    nlinarith
  calc (1 + Real.log (max 1 (T * ℓ))) * B + L ^ C * ‖Vc‖ * (X * K1 * ∑ a' ∈ Aset x N k lam,
        (1 : ℝ) / a' + ((Aset x N k lam).card : ℝ) * (M₁ * K2)) ≤
      (Z + 4) * Real.log L * B + (X * R / (2 * L) + X * R / (2 * L)) :=
        (add_le_add (mul_le_mul_of_nonneg_right hΛ1 hB0) (le_trans hE1 (add_le_add hT1 hT2)))
    _ ≤ ((Z + 4) * C₀ + 1) * Sbound k lam * X * R * (ς + 1 / L) * Real.log L := by
        have hS0 : 0 ≤ Sbound k lam := by linarith
        have hl0 : (0 : ℝ) ≤ Real.log L := by linarith
        have hiL : (0 : ℝ) ≤ 1 / L := by positivity
        have n1 : 0 ≤ (Z + 4) * C₀ * Sbound k lam * X * R * (1 / L) * Real.log L :=
          mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
            (by linarith) hC₀.le) hS0) hX0) hR0.le) hiL) hl0
        have n2 : 0 ≤ Sbound k lam * X * R * ς * Real.log L :=
          mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hS0 hX0) hR0.le) hς) hl0
        have h2 : X * R / (2 * L) + X * R / (2 * L) = X * R * (1 / L) := by field_simp; ring
        have hXR' := mul_le_mul_of_nonneg_right hXR hiL
        have expand : ((Z + 4) * C₀ + 1) * Sbound k lam * X * R * (ς + 1 / L) * Real.log L =
            (Z + 4) * Real.log L * (C₀ * Sbound k lam * X * R * ς) +
            (Z + 4) * C₀ * Sbound k lam * X * R * (1 / L) * Real.log L +
            Sbound k lam * X * R * ς * Real.log L +
            Sbound k lam * X * R * Real.log L * (1 / L) := by ring
        rw [hBdef, expand, h2]
        linarith

end KcShiftTII.F

end SourcePart001

