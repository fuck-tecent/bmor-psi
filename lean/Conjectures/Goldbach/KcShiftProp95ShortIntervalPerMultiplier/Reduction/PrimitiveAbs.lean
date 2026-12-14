import Conjectures.Goldbach.KcShiftProp95ShortIntervalPerMultiplier.Reduction.MinorDefs
import Conjectures.Goldbach.KcShiftProp71WeightedCount.TypeII.C2.Red.SabsPrim
noncomputable section
open Finset Classical
namespace KcShift95.Reduction
open KcShiftTII KcShiftTII.C2Red
set_option maxHeartbeats 4000000 in
lemma primitive_abs_unweighted (θ₂ ζ δ C ζβ A₀ B₀ : ℝ) (k : ℕ)
    (hθ₂ : 0 < θ₂) (hθ₂h : θ₂ < 1/2) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1/2)
    (hC : 0 < C) (hA₀_pos : 0 < A₀) (hB₀_ge2 : 2 ≤ B₀)
    (η ψ : ℝ → ℝ) (hη : IsBump η) (hψ : IsCutoff ψ) (N : ℤ) (hN : N ≠ 0) :
    ∃ C' : ℝ, 0 < C' ∧ ∃ x₀ : ℝ, 3 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x →
    ∀ (lam : ℕ → ℝ) (M₁ M₂ a b c₂ d₂ : ℕ) (α β : ℕ → ℂ),
      TIIData x N k lam B₀ θ₂ δ C ζ ζβ M₁ M₂ a b c₂ d₂ α β →
    ∀ h : ℕ → ℂ, (∀ a', ‖h a'‖ ≤ 1) →
    ∀ Y : ℕ, 1 ≤ Y → (AY x N k lam Y).Nonempty →
      SabsPrim x N k lam η ψ A₀ ζ h a b c₂ d₂ Y α β ≤
      C' * Vmass x N k lam^2*((M₁ : ℝ)*(M₂ : ℝ))*(Y : ℝ)*Real.log x^(4*C+3*A₀+8) := by
  set C' : ℝ := 1024 + 16384 * (10 * (N.natAbs : ℝ) + 1) with hC'def
  have hC'pos : 0 < C' := by positivity
  set L₁ : ℝ := max (max 4 ((N.natAbs : ℝ) + 1))
    ((4 * (k : ℝ) / δ) ^ (1 / (1 - θ₂))) with hL₁def
  set x₀ : ℝ := max (max (max 14 ((N.natAbs : ℝ) + 10))
    (((N.natAbs : ℝ) + 1) ^ ((4 : ℝ) / 3))) (Real.exp L₁) with hx₀def
  have hx₀3 : (3 : ℝ) ≤ x₀ := by
    have h1 : (14 : ℝ) ≤ x₀ :=
      le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _))
    linarith
  refine ⟨C', hC'pos, x₀, hx₀3, ?_⟩
  intro x hx lam M₁ M₂ a b c₂ d₂ α β hD h hh Y hY1 _hAYne
  obtain ⟨hFam, hRng, hCoe⟩ := hD
  obtain ⟨hM₁_x, hM₂_x, hX34, hX1, hMa, hb, hMc, hd⟩ := hRng
  obtain ⟨hαb, hβb, _, _⟩ := hCoe
  set L := Real.log x with hLdef
  have hx14 : (14 : ℝ) ≤ x :=
    le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hx))
  have hxpos : 0 < x := by linarith
  have hxN10 : (N.natAbs : ℝ) + 10 ≤ x :=
    le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hx))
  have hxN34 : ((N.natAbs : ℝ) + 1) ^ ((4 : ℝ) / 3) ≤ x :=
    le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hx)
  have hxexpL1 : Real.exp L₁ ≤ x := le_trans (le_max_right _ _) hx
  have hL_ge_L1 : L₁ ≤ L := by
    rw [← Real.log_exp L₁]
    exact Real.log_le_log (Real.exp_pos L₁) hxexpL1
  have hL4 : (4 : ℝ) ≤ L :=
    le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hL_ge_L1)
  have hLN : (N.natAbs : ℝ) + 1 ≤ L :=
    le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hL_ge_L1)
  have hL_kδ : (4 * (k : ℝ) / δ) ^ (1 / (1 - θ₂)) ≤ L :=
    le_trans (le_max_right _ _) hL_ge_L1
  have hL1 : (1 : ℝ) ≤ L := by linarith
  have hLpos : 0 < L := by linarith
  have hV0 : 0 ≤ Vmass x N k lam := by
    unfold Vmass
    exact Finset.prod_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity
  have hrhs_nn : 0 ≤ C' * Vmass x N k lam ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) *
      L ^ (4 * C + 3 * A₀ + 8) := by positivity
  by_cases hab : a ≤ b
  swap
  · have hemp : Finset.Ioc a b = ∅ := Finset.Ioc_eq_empty (by omega)
    have hzero : SabsPrim x N k lam η ψ A₀ ζ h a b c₂ d₂ Y α β = 0 := by
      simp [SabsPrim, hemp]
    rw [hzero]; exact hrhs_nn
  by_cases hcd : c₂ ≤ d₂
  swap
  · have hemp : Finset.Ioc c₂ d₂ = ∅ := Finset.Ioc_eq_empty (by omega)
    have hzero : SabsPrim x N k lam η ψ A₀ ζ h a b c₂ d₂ Y α β = 0 := by
      simp [SabsPrim, hemp]
    rw [hzero]; exact hrhs_nn
  -- Basic inequalities for M₁, M₂, Adm, AY
  have hxδ1 : (1 : ℝ) ≤ x ^ δ := Real.one_le_rpow (by linarith) hδ0.le
  have hM₁_pos : 1 ≤ M₁ := by
    have : (1 : ℝ) ≤ (M₁ : ℝ) := hxδ1.trans hM₁_x
    exact_mod_cast this
  have hM₂_pos : 1 ≤ M₂ := by
    have : (1 : ℝ) ≤ (M₂ : ℝ) := hxδ1.trans hM₂_x
    exact_mod_cast this
  have hMN_gt : (N.natAbs : ℤ) < (M₁ : ℤ) * (M₂ : ℤ) := by
    have h1 : (N.natAbs : ℝ) + 1 ≤ x ^ (3 / 4 : ℝ) := by
      calc (N.natAbs : ℝ) + 1
          = (((N.natAbs : ℝ) + 1) ^ ((4 : ℝ) / 3)) ^ ((3 : ℝ) / 4) := by
              rw [← Real.rpow_mul (by positivity)]; norm_num
        _ ≤ x ^ ((3 : ℝ) / 4) := Real.rpow_le_rpow (by positivity) hxN34 (by norm_num)
    have h2 : (N.natAbs : ℝ) < (M₁ : ℝ) * (M₂ : ℝ) := by linarith
    exact_mod_cast h2
  have hAdm : KcShiftTII.F.Adm k lam := by
    refine ⟨?_, hFam.2.2⟩
    have hlogL : 0 < Real.log L := Real.log_pos (by linarith)
    have : B₀ * Real.log L ≤ lam 1 := hFam.1
    nlinarith
  have h4k_le : 4 * (k : ℝ) * L ^ θ₂ ≤ δ * L := by
    have h1θ : 0 < 1 - θ₂ := by linarith
    have hpow : 4 * (k : ℝ) / δ ≤ L ^ (1 - θ₂) := by
      calc 4 * (k : ℝ) / δ
          = ((4 * (k : ℝ) / δ) ^ (1 / (1 - θ₂))) ^ (1 - θ₂) := by
              rw [← Real.rpow_mul (by positivity), one_div_mul_cancel h1θ.ne', Real.rpow_one]
        _ ≤ L ^ (1 - θ₂) := Real.rpow_le_rpow (by positivity) hL_kδ h1θ.le
    have hLθ_pos : 0 < L ^ θ₂ := Real.rpow_pos_of_pos hLpos θ₂
    have h1 : (4 * (k : ℝ) / δ) * (δ * L ^ θ₂) ≤ L ^ (1 - θ₂) * (δ * L ^ θ₂) :=
      mul_le_mul_of_nonneg_right hpow (by positivity)
    have h2 : (4 * (k : ℝ) / δ) * (δ * L ^ θ₂) = 4 * (k : ℝ) * L ^ θ₂ := by
      field_simp [hδ0.ne']
    have h3 : L ^ (1 - θ₂) * (δ * L ^ θ₂) = δ * L := by
      rw [show L ^ (1 - θ₂) * (δ * L ^ θ₂) = δ * (L ^ (1 - θ₂) * L ^ θ₂) by ring,
        ← Real.rpow_add hLpos, show (1 - θ₂) + θ₂ = 1 by ring, Real.rpow_one]
    linarith
  have hAY_sq : ∀ d ∈ AY x N k lam Y, d * d ≤ M₁ ∧ (d : ℝ) ≤ x := by
    intro d hd_mem
    have hInA := (Finset.mem_filter.mp hd_mem).2
    have hd_exp : (d : ℝ) ≤ Real.exp (2 * (k : ℝ) * lam k) := KcShiftTII.F.le_exp_top hAdm hInA
    have hlamk : lam k ≤ L ^ θ₂ := hFam.2.1
    have hd_exp2 : (d : ℝ) ≤ Real.exp (2 * (k : ℝ) * L ^ θ₂) :=
      hd_exp.trans (Real.exp_le_exp.mpr (by
        have hk0 : (0 : ℝ) ≤ 2 * (k : ℝ) := by positivity
        exact mul_le_mul_of_nonneg_left hlamk hk0))
    have hsq : ((d * d : ℕ) : ℝ) ≤ (M₁ : ℝ) := by
      push_cast
      calc (d : ℝ) * (d : ℝ)
          ≤ Real.exp (2 * (k : ℝ) * L ^ θ₂) * Real.exp (2 * (k : ℝ) * L ^ θ₂) :=
            mul_le_mul hd_exp2 hd_exp2 (Nat.cast_nonneg _) (by positivity)
        _ = Real.exp (4 * (k : ℝ) * L ^ θ₂) := by rw [← Real.exp_add]; ring_nf
        _ ≤ Real.exp (δ * L) := Real.exp_le_exp.mpr h4k_le
        _ = x ^ δ := by rw [Real.rpow_def_of_pos hxpos, mul_comm]
        _ ≤ (M₁ : ℝ) := hM₁_x
    have hdx : (d : ℝ) ≤ x := by
      calc (d : ℝ) ≤ Real.exp (2 * (k : ℝ) * L ^ θ₂) := hd_exp2
        _ ≤ Real.exp L := Real.exp_le_exp.mpr (by
            have hLθ0 : 0 ≤ L ^ θ₂ := Real.rpow_nonneg hLpos.le θ₂
            nlinarith)
        _ = x := Real.exp_log hxpos
    exact ⟨by exact_mod_cast hsq, hdx⟩
  have hAY_copN : ∀ d ∈ AY x N k lam Y, Nat.Coprime d N.natAbs := by
    intro d hd_mem
    have hInA := (Finset.mem_filter.mp hd_mem).2
    apply Nat.coprime_of_dvd
    intro p hp hpd hpN
    have hpf : p ∈ d.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpd, hInA.1.ne_zero⟩
    rw [KcShiftTII.F.primeFactors_eq_image hAdm hInA] at hpf
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hpf
    have hm := KcShiftTII.F.pr_mem_markSet hInA i
    have hgt : Real.exp (lam ((i : ℕ) + 1)) < (KcShiftTII.F.pr x N k lam d i : ℝ) :=
      (Finset.mem_filter.mp hm).2.2.1
    have hlam_ge : lam 1 ≤ lam ((i : ℕ) + 1) := by
      rcases eq_or_lt_of_le (show 1 ≤ (i : ℕ) + 1 by omega) with h1 | h1
      · rw [← h1]
      · have := KcShiftTII.F.lam_mono hAdm 1 ((i : ℕ) + 1) le_rfl h1 (by omega)
        have := hAdm.1
        linarith
    have hexp_ge : L ≤ Real.exp (lam 1) := by
      have hlogL : 0 ≤ Real.log L := Real.log_nonneg hL1
      have h1 : Real.log L ≤ lam 1 := by nlinarith [hFam.1]
      calc L = Real.exp (Real.log L) := (Real.exp_log hLpos).symm
        _ ≤ Real.exp (lam 1) := Real.exp_le_exp.mpr h1
    have hple : (KcShiftTII.F.pr x N k lam d i : ℝ) ≤ (N.natAbs : ℝ) := by
      exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hN)) hpN
    have hexp_mono : Real.exp (lam 1) ≤ Real.exp (lam ((i : ℕ) + 1)) :=
      Real.exp_le_exp.mpr hlam_ge
    linarith
  -- Step 1: Split SabsPrim into diagonal + window using coefficient bounds and hmin_norm_le
  set I₁' := Finset.Ioc a b with hI₁'def
  set I₁ := I₁'.filter (fun m => m = 1 ∨ Real.exp (Real.log x ^ ζ) < (m.minFac : ℝ)) with hI₁def
  set I₂ := Finset.Ioc c₂ d₂ with hI₂def
  set DiagSum : ℝ :=
    ∑ a' ∈ AY x N k lam Y, ∑ b' ∈ AY x N k lam Y,
      if Nat.Coprime a' b' then
        ∑ m ∈ I₁', ∑ r ∈ I₁', ∑ n ∈ I₂, ∑ s ∈ I₂,
          if (b' : ℤ) * m * n - (a' : ℤ) * r * s = N * ((b' : ℤ) - (a' : ℤ)) then (1 : ℝ) else 0
      else 0 with hDdef
  set WinSum : ℝ :=
    ∑ a' ∈ AY x N k lam Y, ∑ b' ∈ AY x N k lam Y,
      ∑ m ∈ I₁', ∑ r ∈ I₁', ∑ n ∈ I₂, ∑ s ∈ I₂,
        if |(b' : ℝ) * ((m * n : ℕ) : ℝ) - (a' : ℝ) * ((r * s : ℕ) : ℝ)| ≤
            5 * (N.natAbs : ℝ) * (Y : ℝ)
        then (1 : ℝ) else 0 with hWdef
  have hL4C : L ^ (4 * C) = L ^ C * L ^ C * L ^ C * L ^ C := by
    rw [show 4 * C = C + C + C + C by ring, Real.rpow_add hLpos, Real.rpow_add hLpos,
      Real.rpow_add hLpos]
  have hsplit : SabsPrim x N k lam η ψ A₀ ζ h a b c₂ d₂ Y α β ≤
      L ^ (4 * C) * (DiagSum + (16 * L ^ (3 * A₀) / (Y : ℝ)) * WinSum) := by
    have hRHS : L ^ (4 * C) * (DiagSum + (16 * L ^ (3 * A₀) / (Y : ℝ)) * WinSum) =
        ∑ a' ∈ AY x N k lam Y, ∑ b' ∈ AY x N k lam Y, L ^ (4 * C) *
          ((if Nat.Coprime a' b' then
            ∑ m ∈ I₁', ∑ r ∈ I₁', ∑ n ∈ I₂, ∑ s ∈ I₂,
              (if (b' : ℤ) * m * n - (a' : ℤ) * r * s = N * ((b' : ℤ) - (a' : ℤ)) then (1 : ℝ) else 0)
            else 0) +
          (16 * L ^ (3 * A₀) / (Y : ℝ)) *
            ∑ m ∈ I₁', ∑ r ∈ I₁', ∑ n ∈ I₂, ∑ s ∈ I₂,
              (if |(b' : ℝ) * ((m * n : ℕ) : ℝ) - (a' : ℝ) * ((r * s : ℕ) : ℝ)| ≤
                  5 * (N.natAbs : ℝ) * (Y : ℝ) then (1 : ℝ) else 0)) := by
      rw [hDdef, hWdef]
      simp only [Finset.mul_sum, mul_add, Finset.sum_add_distrib]
    rw [hRHS]
    unfold SabsPrim
    refine Finset.sum_le_sum fun a' ha' => Finset.sum_le_sum fun b' hb' => ?_
    have hterm_le : ∀ m r n s : ℕ,
        (if Nat.Coprime a' b' ∧ Nat.Coprime b' s ∧ Nat.Coprime a' n ∧ Nat.Coprime m s ∧
            Nat.Coprime r n then
          ‖((η ((a' : ℝ) / (Y : ℝ)) * η ((b' : ℝ) / (Y : ℝ)) : ℝ) : ℂ) * h a' * star (h b') *
            α m * star (α r) * β n * star (β s) *
            Hmin x N ψ A₀ Y ((b' : ℤ) * m * n - (a' : ℤ) * r * s) a' b'‖
        else 0) ≤
        L ^ (4 * C) *
          ((if Nat.Coprime a' b' then
              (if (b' : ℤ) * m * n - (a' : ℤ) * r * s = N * ((b' : ℤ) - (a' : ℤ)) then (1 : ℝ) else 0)
            else 0) +
           (16 * L ^ (3 * A₀) / (Y : ℝ)) *
             (if |(b' : ℝ) * ((m * n : ℕ) : ℝ) - (a' : ℝ) * ((r * s : ℕ) : ℝ)| ≤
                 5 * (N.natAbs : ℝ) * (Y : ℝ)
              then (1 : ℝ) else 0)) := by
      intro m r n s
      have hW0 : 0 ≤ (16 * L ^ (3 * A₀) / (Y : ℝ)) *
          (if |(b' : ℝ) * ((m * n : ℕ) : ℝ) - (a' : ℝ) * ((r * s : ℕ) : ℝ)| ≤
              5 * (N.natAbs : ℝ) * (Y : ℝ)
           then (1 : ℝ) else 0) := by
        split_ifs <;> positivity
      have hD0 : 0 ≤ (if Nat.Coprime a' b' then
          (if (b' : ℤ) * m * n - (a' : ℤ) * r * s = N * ((b' : ℤ) - (a' : ℤ)) then (1 : ℝ) else 0)
        else 0) := by
        split_ifs <;> norm_num
      by_cases hcond : Nat.Coprime a' b' ∧ Nat.Coprime b' s ∧ Nat.Coprime a' n ∧ Nat.Coprime m s ∧
          Nat.Coprime r n
      · rw [if_pos hcond]
        have hcop_ab : Nat.Coprime a' b' := hcond.1
        rw [if_pos hcop_ab]
        have hηa := hη.2.2 ((a' : ℝ) / (Y : ℝ))
        have hηb := hη.2.2 ((b' : ℝ) / (Y : ℝ))
        have hcoeff : ‖((η ((a' : ℝ) / (Y : ℝ)) * η ((b' : ℝ) / (Y : ℝ)) : ℝ) : ℂ) *
            h a' * star (h b') * α m * star (α r) * β n * star (β s)‖ ≤ L ^ (4 * C) := by
          simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_star]
          rw [abs_of_nonneg hηa.1, abs_of_nonneg hηb.1, hL4C]
          have h1 : η ((a' : ℝ) / (Y : ℝ)) * η ((b' : ℝ) / (Y : ℝ)) ≤ 1 := by nlinarith
          have h2 : η ((a' : ℝ) / (Y : ℝ)) * η ((b' : ℝ) / (Y : ℝ)) * ‖h a'‖ ≤ 1 := by
            have := hh a'
            have := norm_nonneg (h a')
            nlinarith
          have h3 : η ((a' : ℝ) / (Y : ℝ)) * η ((b' : ℝ) / (Y : ℝ)) * ‖h a'‖ * ‖h b'‖ ≤ 1 := by
            have := hh b'
            have := norm_nonneg (h b')
            nlinarith
          have h4 : ‖α m‖ * ‖α r‖ ≤ L ^ C * L ^ C :=
            mul_le_mul (hαb m) (hαb r) (norm_nonneg _) (by positivity)
          have h5 : ‖β n‖ * ‖β s‖ ≤ L ^ C * L ^ C :=
            mul_le_mul (hβb n) (hβb s) (norm_nonneg _) (by positivity)
          have h6 : (‖α m‖ * ‖α r‖) * (‖β n‖ * ‖β s‖) ≤ (L ^ C * L ^ C) * (L ^ C * L ^ C) :=
            mul_le_mul h4 h5 (by positivity) (by positivity)
          have h7 : η ((a' : ℝ) / (Y : ℝ)) * η ((b' : ℝ) / (Y : ℝ)) * ‖h a'‖ * ‖h b'‖ *
              ‖α m‖ * ‖α r‖ * ‖β n‖ * ‖β s‖ =
              (η ((a' : ℝ) / (Y : ℝ)) * η ((b' : ℝ) / (Y : ℝ)) * ‖h a'‖ * ‖h b'‖) *
              ((‖α m‖ * ‖α r‖) * (‖β n‖ * ‖β s‖)) := by ring
          rw [h7]
          have h8 : 0 ≤ (‖α m‖ * ‖α r‖) * (‖β n‖ * ‖β s‖) := by positivity
          calc _ ≤ 1 * ((L ^ C * L ^ C) * (L ^ C * L ^ C)) :=
                mul_le_mul h3 h6 h8 zero_le_one
            _ = L ^ C * L ^ C * L ^ C * L ^ C := by ring
        have hker := SabsP.hmin_norm_le x N hN ψ hψ A₀ hA₀_pos hL1 Y hY1
          ((b' : ℤ) * m * n - (a' : ℤ) * r * s) a' b'
        have hker_eq : (if |(b' : ℤ) * m * n - (a' : ℤ) * r * s| ≤ 5 * |N| * (Y : ℤ)
            then 16 * L ^ (3 * A₀) / (Y : ℝ) else 0) =
            (16 * L ^ (3 * A₀) / (Y : ℝ)) *
              (if |(b' : ℝ) * ((m * n : ℕ) : ℝ) - (a' : ℝ) * ((r * s : ℕ) : ℝ)| ≤
                  5 * (N.natAbs : ℝ) * (Y : ℝ)
               then (1 : ℝ) else 0) := by
          have hiff : |(b' : ℤ) * m * n - (a' : ℤ) * r * s| ≤ 5 * |N| * (Y : ℤ) ↔
              |(b' : ℝ) * ((m * n : ℕ) : ℝ) - (a' : ℝ) * ((r * s : ℕ) : ℝ)| ≤
                5 * (N.natAbs : ℝ) * (Y : ℝ) := by
            have h1 : ((|(b' : ℤ) * m * n - (a' : ℤ) * r * s| : ℤ) : ℝ) =
                |(b' : ℝ) * ((m * n : ℕ) : ℝ) - (a' : ℝ) * ((r * s : ℕ) : ℝ)| := by
              rw [Int.cast_abs]; push_cast; ring_nf
            have h2 : ((5 * |N| * (Y : ℤ) : ℤ) : ℝ) = 5 * (N.natAbs : ℝ) * (Y : ℝ) := by
              rw [Nat.cast_natAbs, Int.cast_abs]; push_cast; ring
            rw [← h1, ← h2]
            exact Int.cast_le.symm
          by_cases hcond' : |(b' : ℤ) * m * n - (a' : ℤ) * r * s| ≤ 5 * |N| * (Y : ℤ)
          · have hcond'' := hiff.mp hcond'
            simp only [hcond', hcond'', ↓reduceIte, mul_one]
          · have hcond'' : ¬ |(b' : ℝ) * ((m * n : ℕ) : ℝ) - (a' : ℝ) * ((r * s : ℕ) : ℝ)| ≤
                5 * (N.natAbs : ℝ) * (Y : ℝ) := fun h => hcond' (hiff.mpr h)
            simp only [hcond', hcond'', ↓reduceIte, mul_zero]
        rw [hker_eq] at hker
        rw [norm_mul]
        exact mul_le_mul hcoeff hker (norm_nonneg _) (by positivity)
      · rw [if_neg hcond]
        exact mul_nonneg (Real.rpow_nonneg hLpos.le _) (add_nonneg hD0 hW0)
    have hsub1 : I₁ ⊆ I₁' := Finset.filter_subset _ _
    have hinner : ∑ m ∈ I₁, ∑ r ∈ I₁, ∑ n ∈ I₂, ∑ s ∈ I₂,
        (if Nat.Coprime a' b' ∧ Nat.Coprime b' s ∧ Nat.Coprime a' n ∧ Nat.Coprime m s ∧
            Nat.Coprime r n then
          ‖((η ((a' : ℝ) / (Y : ℝ)) * η ((b' : ℝ) / (Y : ℝ)) : ℝ) : ℂ) * h a' * star (h b') *
            α m * star (α r) * β n * star (β s) *
            Hmin x N ψ A₀ Y ((b' : ℤ) * m * n - (a' : ℤ) * r * s) a' b'‖
        else 0) ≤
        ∑ m ∈ I₁', ∑ r ∈ I₁', ∑ n ∈ I₂, ∑ s ∈ I₂,
        L ^ (4 * C) *
          ((if Nat.Coprime a' b' then
              (if (b' : ℤ) * m * n - (a' : ℤ) * r * s = N * ((b' : ℤ) - (a' : ℤ)) then (1 : ℝ) else 0)
            else 0) +
           (16 * L ^ (3 * A₀) / (Y : ℝ)) *
             (if |(b' : ℝ) * ((m * n : ℕ) : ℝ) - (a' : ℝ) * ((r * s : ℕ) : ℝ)| ≤
                 5 * (N.natAbs : ℝ) * (Y : ℝ)
              then (1 : ℝ) else 0)) := by
      have hnn : ∀ m r n s : ℕ, 0 ≤ L ^ (4 * C) *
          ((if Nat.Coprime a' b' then
              (if (b' : ℤ) * m * n - (a' : ℤ) * r * s = N * ((b' : ℤ) - (a' : ℤ)) then (1 : ℝ) else 0)
            else 0) +
           (16 * L ^ (3 * A₀) / (Y : ℝ)) *
             (if |(b' : ℝ) * ((m * n : ℕ) : ℝ) - (a' : ℝ) * ((r * s : ℕ) : ℝ)| ≤
                 5 * (N.natAbs : ℝ) * (Y : ℝ)
              then (1 : ℝ) else 0)) := fun m r n s => by
        refine mul_nonneg (by positivity) (add_nonneg ?_ ?_) <;> split_ifs <;> positivity
      calc _ ≤ ∑ m ∈ I₁, ∑ r ∈ I₁, ∑ n ∈ I₂, ∑ s ∈ I₂,
            L ^ (4 * C) *
              ((if Nat.Coprime a' b' then
                  (if (b' : ℤ) * m * n - (a' : ℤ) * r * s = N * ((b' : ℤ) - (a' : ℤ)) then (1 : ℝ) else 0)
                else 0) +
               (16 * L ^ (3 * A₀) / (Y : ℝ)) *
                 (if |(b' : ℝ) * ((m * n : ℕ) : ℝ) - (a' : ℝ) * ((r * s : ℕ) : ℝ)| ≤
                     5 * (N.natAbs : ℝ) * (Y : ℝ)
                  then (1 : ℝ) else 0)) :=
            Finset.sum_le_sum fun m _ => Finset.sum_le_sum fun r _ =>
              Finset.sum_le_sum fun n _ => Finset.sum_le_sum fun s _ => hterm_le m r n s
        _ ≤ ∑ m ∈ I₁', ∑ r ∈ I₁, ∑ n ∈ I₂, ∑ s ∈ I₂, _ :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub1 fun m _ _ =>
              Finset.sum_nonneg fun r _ => Finset.sum_nonneg fun n _ =>
                Finset.sum_nonneg fun s _ => hnn m r n s
        _ ≤ ∑ m ∈ I₁', ∑ r ∈ I₁', ∑ n ∈ I₂, ∑ s ∈ I₂, _ :=
            Finset.sum_le_sum fun m _ =>
              Finset.sum_le_sum_of_subset_of_nonneg hsub1 fun r _ _ =>
                Finset.sum_nonneg fun n _ => Finset.sum_nonneg fun s _ => hnn m r n s
    refine hinner.trans_eq ?_
    simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.mul_sum]
    congr 1
    by_cases hcop : Nat.Coprime a' b'
    · simp [hcop]
    · simp [hcop]
  -- Step 2: Bound WinSum
  have hcardAY : ((AY x N k lam Y).card : ℝ) ≤ 4 * (Y : ℝ) * Vmass x N k lam :=
    SabsP.card_AY_le hAdm hY1
  have hWinSum : WinSum ≤
      1024 * (10 * (N.natAbs : ℝ) + 1) * Vmass x N k lam ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) *
        (Y : ℝ) ^ 2 * L ^ 4 := by
    set X := 4 * M₁ * M₂ with hXdef
    have hI : ∀ m ∈ I₁', ∀ n ∈ I₂, 1 ≤ m * n ∧ m * n ≤ X := by
      intro m hm n hn
      have hm1 : 1 ≤ m := by have := (Finset.mem_Ioc.mp hm).1; omega
      have hn1 : 1 ≤ n := by have := (Finset.mem_Ioc.mp hn).1; omega
      have hm2 : m ≤ 2 * M₁ := le_trans (Finset.mem_Ioc.mp hm).2 hb
      have hn2 : n ≤ 2 * M₂ := le_trans (Finset.mem_Ioc.mp hn).2 hd
      refine ⟨Nat.mul_pos hm1 hn1, ?_⟩
      calc m * n ≤ (2 * M₁) * (2 * M₂) := Nat.mul_le_mul hm2 hn2
        _ = X := by ring
    have htau : ∑ v ∈ Finset.Ioc 0 X, (v.divisors.card : ℝ) ^ 2 ≤
        64 * ((M₁ : ℝ) * (M₂ : ℝ)) * L ^ 4 := by
      have hIeq : Finset.Ioc 0 X = Finset.Icc 1 X := by
        ext v; simp only [Finset.mem_Ioc, Finset.mem_Icc]; omega
      rw [hIeq]
      have h1 := KcThm26.MinRed.sum_tau_sq_le X
      have hXle4x : (X : ℝ) ≤ 4 * x := by
        simp only [X]; push_cast; linarith
      have hXge1 : (1 : ℝ) ≤ (X : ℝ) := by
        have : 1 ≤ X := by nlinarith
        exact_mod_cast this
      have hlog4x : Real.log (max (X : ℝ) 1) + 1 ≤ 2 * L := by
        rw [max_eq_left hXge1]
        have hlog4 : Real.log 4 ≤ 2 := by
          have h2 : Real.log 2 < 1 := by
            rw [Real.log_lt_iff_lt_exp (by norm_num)]
            linarith [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)]
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; linarith
        calc Real.log (X : ℝ) + 1 ≤ Real.log (4 * x) + 1 := by
              linarith [Real.log_le_log (by linarith) hXle4x]
          _ = Real.log 4 + L + 1 := by rw [Real.log_mul (by norm_num) hxpos.ne']
          _ ≤ 2 * L := by linarith
      have hpow : (Real.log (max (X : ℝ) 1) + 1) ^ 4 ≤ (2 * L) ^ 4 :=
        pow_le_pow_left₀ (by have := Real.log_nonneg (le_max_right (X : ℝ) 1); linarith) hlog4x 4
      calc ∑ v ∈ Finset.Icc 1 X, (v.divisors.card : ℝ) ^ 2
          ≤ (X : ℝ) * (Real.log (max (X : ℝ) 1) + 1) ^ 4 := h1
        _ ≤ (X : ℝ) * (2 * L) ^ 4 := mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg _)
        _ = 64 * ((M₁ : ℝ) * (M₂ : ℝ)) * L ^ 4 := by simp only [X]; push_cast; ring
    have hpair_win : ∀ a' ∈ AY x N k lam Y, ∀ b' ∈ AY x N k lam Y,
        ∑ m ∈ I₁', ∑ r ∈ I₁', ∑ n ∈ I₂, ∑ s ∈ I₂,
          (if |(b' : ℝ) * ((m * n : ℕ) : ℝ) - (a' : ℝ) * ((r * s : ℕ) : ℝ)| ≤
              5 * (N.natAbs : ℝ) * (Y : ℝ)
           then (1 : ℝ) else 0) ≤
        (10 * (N.natAbs : ℝ) + 1) * (64 * ((M₁ : ℝ) * (M₂ : ℝ)) * L ^ 4) := by
      intro a' ha' b' hb'
      have haY : Y ≤ a' := (Finset.mem_Icc.mp (Finset.mem_filter.mp ha').1).1
      have hbY : Y ≤ b' := (Finset.mem_Icc.mp (Finset.mem_filter.mp hb').1).1
      have ha1 : 1 ≤ a' := le_trans hY1 haY
      have hb1 : 1 ≤ b' := le_trans hY1 hbY
      have hw := SabsP.window_le I₁' I₂ X hI a' b' ha1 hb1 (5 * (N.natAbs : ℝ) * (Y : ℝ))
        (by positivity)
      have hYpos : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast hY1
      have hfa : 5 * (N.natAbs : ℝ) * (Y : ℝ) / (a' : ℝ) ≤ 5 * (N.natAbs : ℝ) := by
        rw [div_le_iff₀ (by exact_mod_cast ha1 : (0 : ℝ) < a')]
        have : (Y : ℝ) ≤ (a' : ℝ) := by exact_mod_cast haY
        nlinarith
      have hfb : 5 * (N.natAbs : ℝ) * (Y : ℝ) / (b' : ℝ) ≤ 5 * (N.natAbs : ℝ) := by
        rw [div_le_iff₀ (by exact_mod_cast hb1 : (0 : ℝ) < b')]
        have : (Y : ℝ) ≤ (b' : ℝ) := by exact_mod_cast hbY
        nlinarith
      refine hw.trans ?_
      exact mul_le_mul (by linarith) htau (Finset.sum_nonneg fun _ _ => sq_nonneg _)
        (by positivity)
    calc WinSum
        ≤ ∑ _a' ∈ AY x N k lam Y, ∑ _b' ∈ AY x N k lam Y,
            (10 * (N.natAbs : ℝ) + 1) * (64 * ((M₁ : ℝ) * (M₂ : ℝ)) * L ^ 4) :=
          Finset.sum_le_sum fun a' ha' => Finset.sum_le_sum fun b' hb' => hpair_win a' ha' b' hb'
      _ = ((AY x N k lam Y).card : ℝ) ^ 2 *
            ((10 * (N.natAbs : ℝ) + 1) * (64 * ((M₁ : ℝ) * (M₂ : ℝ)) * L ^ 4)) := by
          simp [sq, mul_assoc]
      _ ≤ (4 * (Y : ℝ) * Vmass x N k lam) ^ 2 *
            ((10 * (N.natAbs : ℝ) + 1) * (64 * ((M₁ : ℝ) * (M₂ : ℝ)) * L ^ 4)) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hcardAY 2)
            (by positivity)
      _ = 1024 * (10 * (N.natAbs : ℝ) + 1) * Vmass x N k lam ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) *
            (Y : ℝ) ^ 2 * L ^ 4 := by ring
  -- Step 3: Bound DiagSum
  have hDiagSum : DiagSum ≤
      1024 * Vmass x N k lam ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) * L ^ 2 := by
    have hcof : ∀ d ∈ AY x N k lam Y,
        ∑ q ∈ Finset.Icc 1 (4 * M₁ * M₂ + N.natAbs),
          (((I₁' ×ˢ I₂).filter (fun p => ((p.1 * p.2 : ℕ) : ℤ) - N = (d : ℤ) * (q : ℤ))).card : ℝ) ^ 2 ≤
        256 * ((M₁ : ℝ) * (M₂ : ℝ)) * L ^ 2 / (d : ℝ) := by
      intro d hd_mem
      have hdY : Y ≤ d := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd_mem).1).1
      have hd1 : 1 ≤ d := le_trans hY1 hdY
      have hdsq := (hAY_sq d hd_mem).1
      have hdx := (hAY_sq d hd_mem).2
      have hcopN := hAY_copN d hd_mem
      have h1 := SabsP.cofactor_sq_sum_shift_le (N := N) hM₁_pos hM₂_pos hMa hab hb hMc hcd hd
        hd1 hcopN hdsq
      set K := 4 * M₁ * M₂ + N.natAbs + 10
      set H := ((K : ℤ) * (d : ℤ) + N).toNat
      have hH_le : 2 * (H : ℝ) ≤ x ^ 3 := by
        have hNle : N ≤ (N.natAbs : ℤ) := le_trans (le_abs_self N) (by rw [Int.abs_eq_natAbs])
        have hHz : (H : ℤ) ≤ (K : ℤ) * (d : ℤ) + (N.natAbs : ℤ) := by
          have h0 : (0 : ℤ) ≤ (K : ℤ) * (d : ℤ) + N := by
            have hN_ge : -(N.natAbs : ℤ) ≤ N := neg_le_of_abs_le (by rw [Int.abs_eq_natAbs])
            have hKd : (K : ℤ) ≤ (K : ℤ) * (d : ℤ) := by
              have : (1 : ℤ) ≤ (d : ℤ) := by exact_mod_cast hd1
              nlinarith [show (0 : ℤ) ≤ (K : ℤ) by positivity]
            have hKeq : (K : ℤ) = 4 * (M₁ : ℤ) * (M₂ : ℤ) + (N.natAbs : ℤ) + 10 := by
              simp only [K]; push_cast; ring
            linarith
          rw [Int.toNat_of_nonneg h0]; linarith
        have hHr : (H : ℝ) ≤ (K : ℝ) * (d : ℝ) + (N.natAbs : ℝ) := by exact_mod_cast hHz
        have hKr : (K : ℝ) ≤ 5 * x := by
          simp only [K]; push_cast; linarith
        have hH6 : (H : ℝ) ≤ 5 * x * x + x := by nlinarith
        have h2H : 2 * (H : ℝ) ≤ 14 * x ^ 2 := by nlinarith
        nlinarith [sq_nonneg x]
      have hHpos : (0 : ℝ) < 2 * (H : ℝ) := by
        have h0 : (1 : ℤ) ≤ (K : ℤ) * (d : ℤ) + N := by
          have hN_ge : -(N.natAbs : ℤ) ≤ N := neg_le_of_abs_le (by rw [Int.abs_eq_natAbs])
          have hKd : (K : ℤ) ≤ (K : ℤ) * (d : ℤ) := by
            have : (1 : ℤ) ≤ (d : ℤ) := by exact_mod_cast hd1
            nlinarith [show (0 : ℤ) ≤ (K : ℤ) by positivity]
          have hKeq : (K : ℤ) = 4 * (M₁ : ℤ) * (M₂ : ℤ) + (N.natAbs : ℤ) + 10 := by
            simp only [K]; push_cast; ring
          linarith
        have : 1 ≤ H := by omega
        exact_mod_cast (show 0 < 2 * H by omega)
      have hlogH : Real.log (2 * (H : ℝ)) + 1 ≤ 4 * L := by
        have hlog1 : Real.log (2 * (H : ℝ)) ≤ Real.log (x ^ 3) := Real.log_le_log hHpos hH_le
        rw [Real.log_pow] at hlog1; push_cast at hlog1; linarith
      have hlogH_nn : 0 ≤ Real.log (2 * (H : ℝ)) + 1 := by
        have h1 : (1 : ℝ) ≤ 2 * (H : ℝ) := by
          have h0 : (1 : ℤ) ≤ (K : ℤ) * (d : ℤ) + N := by
            have hN_ge : -(N.natAbs : ℤ) ≤ N := neg_le_of_abs_le (by rw [Int.abs_eq_natAbs])
            have hKd : (K : ℤ) ≤ (K : ℤ) * (d : ℤ) := by
              have : (1 : ℤ) ≤ (d : ℤ) := by exact_mod_cast hd1
              nlinarith [show (0 : ℤ) ≤ (K : ℤ) by positivity]
            have hKeq : (K : ℤ) = 4 * (M₁ : ℤ) * (M₂ : ℤ) + (N.natAbs : ℤ) + 10 := by
              simp only [K]; push_cast; ring
            linarith
          exact_mod_cast (show 1 ≤ 2 * H by omega)
        linarith [Real.log_nonneg h1]
      have hsq : (Real.log (2 * (H : ℝ)) + 1) ^ 2 ≤ (4 * L) ^ 2 :=
        pow_le_pow_left₀ hlogH_nn hlogH 2
      refine h1.trans ?_
      rw [show 256 * ((M₁ : ℝ) * (M₂ : ℝ)) * L ^ 2 / (d : ℝ) =
          16 * (M₁ : ℝ) * (M₂ : ℝ) * (4 * L) ^ 2 / (d : ℝ) by ring]
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hsq (by positivity)) (Nat.cast_nonneg _)
    have hpair_diag : ∀ a' ∈ AY x N k lam Y, ∀ b' ∈ AY x N k lam Y,
        (if Nat.Coprime a' b' then
          ∑ m ∈ I₁', ∑ r ∈ I₁', ∑ n ∈ I₂, ∑ s ∈ I₂,
            if (b' : ℤ) * m * n - (a' : ℤ) * r * s = N * ((b' : ℤ) - (a' : ℤ)) then (1 : ℝ) else 0
        else 0) ≤
        128 * ((M₁ : ℝ) * (M₂ : ℝ)) * L ^ 2 * ((1 : ℝ) / (a' : ℝ) + (1 : ℝ) / (b' : ℝ)) := by
      intro a' ha' b' hb'
      split_ifs with hcop
      · have ha1 : 1 ≤ a' := le_trans hY1 (Finset.mem_Icc.mp (Finset.mem_filter.mp ha').1).1
        have hb1 : 1 ≤ b' := le_trans hY1 (Finset.mem_Icc.mp (Finset.mem_filter.mp hb').1).1
        have h1 := SabsP.diag_pair_le hMa hb hMc hd hMN_gt ha1 hb1 hcop
        have h2 := hcof a' ha'
        have h3 := hcof b' hb'
        have e1 : 256 * ((M₁ : ℝ) * (M₂ : ℝ)) * L ^ 2 / (a' : ℝ) =
            2 * (128 * ((M₁ : ℝ) * (M₂ : ℝ)) * L ^ 2 * ((1 : ℝ) / (a' : ℝ))) := by ring
        have e2 : 256 * ((M₁ : ℝ) * (M₂ : ℝ)) * L ^ 2 / (b' : ℝ) =
            2 * (128 * ((M₁ : ℝ) * (M₂ : ℝ)) * L ^ 2 * ((1 : ℝ) / (b' : ℝ))) := by ring
        rw [e1] at h2
        rw [e2] at h3
        nlinarith
      · positivity
    have hsum_inv : ∑ a' ∈ AY x N k lam Y, (1 : ℝ) / (a' : ℝ) ≤ Vmass x N k lam :=
      KcShiftTII.F.sum_inv_le_V hAdm (AY x N k lam Y) (fun a' ha' => (Finset.mem_filter.mp ha').2)
    have hsum_pair : ∑ a' ∈ AY x N k lam Y, ∑ b' ∈ AY x N k lam Y,
        ((1 : ℝ) / (a' : ℝ) + (1 : ℝ) / (b' : ℝ)) ≤ 8 * (Y : ℝ) * Vmass x N k lam ^ 2 := by
      have heq : ∑ a' ∈ AY x N k lam Y, ∑ b' ∈ AY x N k lam Y,
          ((1 : ℝ) / (a' : ℝ) + (1 : ℝ) / (b' : ℝ)) =
          2 * ((AY x N k lam Y).card : ℝ) * ∑ a' ∈ AY x N k lam Y, (1 : ℝ) / (a' : ℝ) := by
        simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
        ring
      rw [heq]
      have h1 : ((AY x N k lam Y).card : ℝ) * ∑ a' ∈ AY x N k lam Y, (1 : ℝ) / (a' : ℝ) ≤
          (4 * (Y : ℝ) * Vmass x N k lam) * Vmass x N k lam :=
        mul_le_mul hcardAY hsum_inv (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
      linarith
    calc DiagSum
        ≤ ∑ a' ∈ AY x N k lam Y, ∑ b' ∈ AY x N k lam Y,
            128 * ((M₁ : ℝ) * (M₂ : ℝ)) * L ^ 2 * ((1 : ℝ) / (a' : ℝ) + (1 : ℝ) / (b' : ℝ)) :=
          Finset.sum_le_sum fun a' ha' => Finset.sum_le_sum fun b' hb' => hpair_diag a' ha' b' hb'
      _ = 128 * ((M₁ : ℝ) * (M₂ : ℝ)) * L ^ 2 *
            ∑ a' ∈ AY x N k lam Y, ∑ b' ∈ AY x N k lam Y,
              ((1 : ℝ) / (a' : ℝ) + (1 : ℝ) / (b' : ℝ)) := by
          simp_rw [← Finset.mul_sum]
      _ ≤ 128 * ((M₁ : ℝ) * (M₂ : ℝ)) * L ^ 2 * (8 * (Y : ℝ) * Vmass x N k lam ^ 2) :=
          mul_le_mul_of_nonneg_left hsum_pair (by positivity)
      _ = 1024 * Vmass x N k lam ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) * L ^ 2 := by ring
  -- Step 4: Combine diagonal and window bounds
  have hYpos : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast hY1
  have hWinTerm : (16 * L ^ (3 * A₀) / (Y : ℝ)) * WinSum ≤
      16384 * (10 * (N.natAbs : ℝ) + 1) * Vmass x N k lam ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) *
        (Y : ℝ) * (L ^ (3 * A₀) * L ^ 4) := by
    calc (16 * L ^ (3 * A₀) / (Y : ℝ)) * WinSum
        ≤ (16 * L ^ (3 * A₀) / (Y : ℝ)) *
            (1024 * (10 * (N.natAbs : ℝ) + 1) * Vmass x N k lam ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) *
              (Y : ℝ) ^ 2 * L ^ 4) :=
          mul_le_mul_of_nonneg_left hWinSum (by positivity)
      _ = 16384 * (10 * (N.natAbs : ℝ) + 1) * Vmass x N k lam ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) *
            (Y : ℝ) * (L ^ (3 * A₀) * L ^ 4) := by field_simp [hYpos.ne']; ring
  have hL2_le : L ^ (4 * C) * L ^ 2 ≤ L ^ (4 * C + 3 * A₀ + 8) := by
    rw [← Real.rpow_natCast L 2, ← Real.rpow_add hLpos]
    exact Real.rpow_le_rpow_of_exponent_le hL1 (by push_cast; linarith)
  have hL4_le : L ^ (4 * C) * (L ^ (3 * A₀) * L ^ 4) ≤ L ^ (4 * C + 3 * A₀ + 8) := by
    rw [← Real.rpow_natCast L 4, ← Real.rpow_add hLpos, ← Real.rpow_add hLpos]
    exact Real.rpow_le_rpow_of_exponent_le hL1 (by push_cast; linarith)
  have hscale_nn : 0 ≤ Vmass x N k lam ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) := by positivity
  calc SabsPrim x N k lam η ψ A₀ ζ h a b c₂ d₂ Y α β
      ≤ L ^ (4 * C) * (DiagSum + (16 * L ^ (3 * A₀) / (Y : ℝ)) * WinSum) := hsplit
    _ ≤ L ^ (4 * C) * (1024 * Vmass x N k lam ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) * L ^ 2 +
          16384 * (10 * (N.natAbs : ℝ) + 1) * Vmass x N k lam ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) *
            (Y : ℝ) * (L ^ (3 * A₀) * L ^ 4)) :=
        mul_le_mul_of_nonneg_left (add_le_add hDiagSum hWinTerm) (by positivity)
    _ = 1024 * (Vmass x N k lam ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ)) * (L ^ (4 * C) * L ^ 2) +
          16384 * (10 * (N.natAbs : ℝ) + 1) *
            (Vmass x N k lam ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ)) *
            (L ^ (4 * C) * (L ^ (3 * A₀) * L ^ 4)) := by ring
    _ ≤ 1024 * (Vmass x N k lam ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ)) *
            L ^ (4 * C + 3 * A₀ + 8) +
          16384 * (10 * (N.natAbs : ℝ) + 1) *
            (Vmass x N k lam ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ)) *
            L ^ (4 * C + 3 * A₀ + 8) := add_le_add
          (mul_le_mul_of_nonneg_left hL2_le (by positivity))
          (mul_le_mul_of_nonneg_left hL4_le (by positivity))
    _ = C' * Vmass x N k lam ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) *
          L ^ (4 * C + 3 * A₀ + 8) := by simp only [hC'def]; ring


end KcShift95.Reduction
