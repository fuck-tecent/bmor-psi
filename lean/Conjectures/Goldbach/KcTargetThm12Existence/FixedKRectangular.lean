import Conjectures.Goldbach.KcTargetThm12Existence.FixedKScale
import Conjectures.Goldbach.KcTargetThm12Existence.ReductionMass

open scoped BigOperators
open Finset

namespace KcThm26.MinRed

open KcThm26

set_option maxHeartbeats 2500000 in
/-- Fixed mark count, with the cofactor treated by its mean square and the
number of scales counted using the upper bound on the last mark. -/
theorem fixedK_rectangular_of_blocks
    {θ₂ ζ ι ϱ C E A₀ Alam ν : ℝ} {k : ℕ}
    (hZF : ∃ β₀ : ℝ, β₀ < 1 ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
      (s : ℂ), β₀ < s.re → DirichletCharacter.LFunction χ s ≠ 0)
    (hθ₂ : 0 < θ₂) (hθ₂' : θ₂ < 1 / 2) (hζ : θ₂ < ζ) (hζ' : ζ < 1)
    (hC : 0 < C) (hE : 0 < E) (hA₀ : 0 < A₀) (hAlam : 0 < Alam) (hν : 0 ≤ ν)
    (hk : 1 ≤ k) (h33 : Prop33Stmt)
    (h34 : Prop34At θ₂ ζ ι ϱ C E A₀ k bump0 cutoff0) (hV : VLowerStmt) :
    FixedKRectangularBound θ₂ ζ C E A₀ Alam ν k := by
  classical
  obtain ⟨A₁, hA₁, h33a⟩ :=
    h33 θ₂ ζ hθ₂ hθ₂' hζ hζ' C E A₀ hC hE hA₀ bump0 cutoff0 isBump_bump0 isCutoff_cutoff0
  obtain ⟨Bminor, h34a⟩ := h34
  let B₁ := max (max 2 (A₁ + 2)) Bminor
  have hB₁2 : 2 ≤ B₁ := (le_max_left _ _).trans (le_max_left _ _)
  have hB₁A : A₁ + 2 ≤ B₁ := (le_max_right _ _).trans (le_max_left _ _)
  have hB₁minor : Bminor ≤ B₁ := le_max_right _ _
  refine ⟨A₁, B₁, hA₁, hB₁2, hB₁A, ?_⟩
  intro B₀ hB₀ δ η W σ hδ hδ' hη hη' hW
  have hB₀2 : 2 ≤ B₀ := hB₁2.trans hB₀
  have hBpos : 0 < B₀ := by linarith only [hB₀2]
  obtain ⟨C3, hC3, N3, h33b⟩ :=
    h33a k hk B₀ hB₀2 (hB₁A.trans hB₀) δ η hδ hδ' hη hη'
  obtain ⟨C4, hC4, N4, h34b⟩ :=
    h34a B₀ hB₀2 (hB₁minor.trans hB₀) δ η hδ hδ' hη hη'
  obtain ⟨NV, hVN⟩ := hV hZF θ₂ hθ₂ hθ₂'
  obtain ⟨Nscale, hNscale⟩ := eventually_scale_fourth_root k (show θ₂ < 1 by linarith only [hθ₂'])
  let K := (2 : ℝ) ^ k * (4 * (k : ℝ) * Alam + 3) * Real.sqrt (W * (C3 + C4))
  refine ⟨K, by unfold K; positivity,
    max (max N3 N4) (max NV (max Nscale 100)), ?_⟩
  intro N _ hN lam hFam hlam M₁ M₂ a b c₂ d₂ hRanges α β hCoeffs hrough hCond hP c hc
  have hN3 : N3 ≤ N := ((le_max_left _ _).trans (le_max_left _ _)).trans hN
  have hN4 : N4 ≤ N := ((le_max_right _ _).trans (le_max_left _ _)).trans hN
  have hNV : NV ≤ N := ((le_max_left _ _).trans (le_max_right _ _)).trans hN
  have hNS : Nscale ≤ N :=
    (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hN
  have hN100 : 100 ≤ N :=
    (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hN
  let L := Real.log (N : ℝ)
  have hL3 : 3 ≤ L := log_ge_three hN100
  have hL : 0 < L := by linarith only [hL3]
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hX := hRanges.2.2.2.1
  have hmn' := hRanges.2.2.2.2.2.2.2.2
  have hmn : ∀ m ∈ Ioc a b, ∀ n ∈ Ioc c₂ d₂, m * n < N := by
    intro m hm n hn
    have hstrict := mul_lt_mul_of_pos_right (show 1 - η < 1 by linarith only [hη]) hNpos
    have h := (hmn' m hm n hn).trans_lt (by simpa only [one_mul] using hstrict)
    exact_mod_cast h
  let V := Vmass N k lam
  have hlogL : 0 ≤ Real.log L := Real.log_nonneg (by linarith only [hL3])
  have hFam2 : Family N k lam 2 θ₂ :=
    ⟨(mul_le_mul_of_nonneg_right hB₀2 hlogL).trans hFam.1, hFam.2⟩
  have hVi := hVN N hNV k lam hFam2
  have hVlow : ((1 : ℝ) / 2) ^ k ≤ V := by
    have h : ∏ _i : Fin k, ((1 : ℝ) / 2) ≤ V :=
      prod_le_prod₀ (fun _ _ => by norm_num) (fun i _ => hVi i)
    simpa only [prod_const, card_univ, Fintype.card_fin] using h
  have hVpos : 0 < V := lt_of_lt_of_le (by positivity) hVlow
  have hinvV : ‖1 / (V : ℂ)‖ ≤ (2 : ℝ) ^ k := by
    rw [norm_div, norm_one, Complex.norm_real, Real.norm_of_nonneg hVpos.le, div_le_iff₀ hVpos]
    have hInv : (2 : ℝ) ^ k * ((1 : ℝ) / 2) ^ k = 1 := by rw [← mul_pow]; norm_num
    exact hInv ▸ mul_le_mul_of_nonneg_left hVlow (by positivity)
  let J := Nat.log 2 N + 1
  have hA : ∀ a, 1 ≤ a → a ≤ N → InA N k lam a → 2 ≤ a ∧ a ≤ 2 ^ J := by
    intro a ha1 haN hInA
    refine ⟨?_, haN.trans (Nat.lt_pow_succ_log_self (by norm_num) N).le⟩
    by_contra h2
    have ha : a = 1 := by omega
    have h := hInA.2.1
    rw [ha, Nat.primeFactors_one, card_empty] at h
    omega
  have hdec := decomp N k lam J (Ioc a b) (Ioc c₂ d₂) α β c
    (fun u => (Icc 1 N).filter (fun a => InA N k lam a ∧ a ∣ u))
    (fun u a => by simp only [mem_filter]) hmn hA
  let S := fun j => ∑ q ∈ Icc 1 N,
    c q * SY N k lam bump0 (Ioc a b) (Ioc c₂ d₂) α β (2 ^ j) q
  have hsum :
      (∑ m ∈ Ioc a b, ∑ n ∈ Ioc c₂ d₂,
        α m * β n * fixedKDivisorWeight N k lam c (N - m * n)) =
      (1 / (V : ℂ)) * ∑ j ∈ range J, S j := by
    change _ = (1 / (V : ℂ)) * ∑ j ∈ range J, ∑ q ∈ Icc 1 N,
      c q * SY N k lam bump0 (Ioc a b) (Ioc c₂ d₂) α β (2 ^ j) q
    rw [← hdec, mul_sum]
    refine sum_congr rfl (fun m _ => ?_)
    rw [mul_sum]
    refine sum_congr rfl (fun n _ => ?_)
    unfold fixedKDivisorWeight
    change α m * β n * ((1 / (V : ℂ)) * _) = _
    ring
  let Active := (range J).filter (fun j => (AY N k lam (2 ^ j)).Nonempty)
  have hActive : (Active.card : ℝ) ≤ (4 * (k : ℝ) * Alam + 3) * L ^ ν :=
    card_active_dyadic_le hN100 hBpos hFam hAlam hν hlam
  have hsupport : (∑ j ∈ range J, S j) = ∑ j ∈ Active, S j := by
    symm
    refine sum_subset (filter_subset _ _) (fun j hj hnot => ?_)
    have hEmpty : ¬ (AY N k lam (2 ^ j)).Nonempty :=
      fun hne => hnot (mem_filter.mpr ⟨hj, hne⟩)
    unfold S
    simp only [SY_empty _ _ _ _ _ _ _ _ _ _ hEmpty, mul_zero, sum_const_zero]
  let Kscale := Real.sqrt (W * (C3 + C4)) * (N : ℝ) * L ^ (-(E / 2 + σ / 2))
  have hKscale : 0 ≤ Kscale := by unfold Kscale; positivity
  have hLpow : L ^ (-σ) * L ^ (-E) = (L ^ (-(E / 2 + σ / 2))) ^ 2 := by
    rw [← Real.rpow_add hL, ← Real.rpow_natCast, ← Real.rpow_mul hL.le]
    congr 1
    push_cast
    ring
  have hS (j : ℕ) (hj : j ∈ Active) : ‖S j‖ ≤ Kscale := by
    let Y := (2 : ℕ) ^ j
    have hY : 1 ≤ Y := Nat.one_le_two_pow
    have hYpos : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast (show 0 < Y by omega)
    have hne : (AY N k lam Y).Nonempty := (mem_filter.mp hj).2
    have hQ3 := h33b N hN3 lam hFam M₁ M₂ a b c₂ d₂ hRanges α β hCoeffs hCond hP Y hY hne
    have hQ4 := h34b N hN4 lam hFam M₁ M₂ a b c₂ d₂ hRanges α β hCoeffs hrough Y hY hne
    obtain ⟨x, hx⟩ := hne
    have hxY : Y ≤ x := (mem_Icc.mp (mem_filter.mp hx).1).1
    have hxprod := admissible_product_le_top hFam hBpos (by omega) (mem_filter.mp hx).2
    have hYscale : (Y : ℝ) ≤ (N : ℝ) ^ (1 / 4 : ℝ) := by
      calc
        _ ≤ (x : ℝ) := by exact_mod_cast hxY
        _ ≤ Real.exp (2 * (k : ℝ) * lam k) := hxprod
        _ ≤ Real.exp (2 * (k : ℝ) * L ^ θ₂) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hFam.2.1 (by positivity))
        _ ≤ _ := hNscale N hNS hN100
    have hU := div_scale_ge_sqrt hN100 (show 0 < Y by omega) hYscale
    let Q := QY N k lam bump0 (Ioc a b) (Ioc c₂ d₂) α β Y
    let Qm := QmajY N k lam bump0 cutoff0 A₀ (Ioc a b) (Ioc c₂ d₂) α β Y
    have hQle : Q ≤ (C3 + C4) * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) * L ^ (-E) := by
      have h1 : Q ≤ ‖(Q : ℂ)‖ := by rw [Complex.norm_real]; exact le_abs_self Q
      have h2 : ‖(Q : ℂ)‖ ≤ ‖(Q : ℂ) - Qm‖ + ‖Qm‖ := by
        simpa using norm_add_le ((Q : ℂ) - Qm) Qm
      change ‖Qm‖ ≤ C3 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) * L ^ (-E) at hQ3
      change ‖(Q : ℂ) - Qm‖ ≤ C4 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) * L ^ (-E) at hQ4
      calc
        _ ≤ ‖(Q : ℂ) - Qm‖ + ‖Qm‖ := h1.trans h2
        _ ≤ _ := by linarith only [hQ3, hQ4]
    have hCS := cauchy_scale_mean_square N k Y lam bump0 (Ioc a b) (Ioc c₂ d₂)
      α β c W σ hW.le (show 0 < Y by omega) hU hc
    have hsq : ‖S j‖ ^ 2 ≤ Kscale ^ 2 := by
      refine hCS.trans ?_
      change W * ((N : ℝ) / (Y : ℝ)) * L ^ (-σ) * Q ≤ _
      have hCC : 0 ≤ W * (C3 + C4) := by positivity
      calc
        _ ≤ W * ((N : ℝ) / (Y : ℝ)) * L ^ (-σ) *
            ((C3 + C4) * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) * L ^ (-E)) :=
          mul_le_mul_of_nonneg_left hQle (by positivity)
        _ = (W * (C3 + C4)) * (N : ℝ) * ((M₁ : ℝ) * (M₂ : ℝ)) *
            (L ^ (-σ) * L ^ (-E)) := by field_simp
        _ ≤ (W * (C3 + C4)) * (N : ℝ) * (N : ℝ) * (L ^ (-σ) * L ^ (-E)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hX (by positivity)) (by positivity)
        _ = Kscale ^ 2 := by
          unfold Kscale
          rw [hLpow, mul_pow, mul_pow, Real.sq_sqrt hCC]
          ring
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) hKscale two_ne_zero).mp hsq
  have hnorm : ‖∑ j ∈ Active, S j‖ ≤ (Active.card : ℝ) * Kscale := by
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _j ∈ Active, Kscale := sum_le_sum hS
      _ = _ := by rw [sum_const, nsmul_eq_mul]
  rw [hsum, hsupport, norm_mul]
  calc
    _ ≤ (2 : ℝ) ^ k * ((Active.card : ℝ) * Kscale) :=
      mul_le_mul hinvV hnorm (norm_nonneg _) (by positivity)
    _ ≤ (2 : ℝ) ^ k * (((4 * (k : ℝ) * Alam + 3) * L ^ ν) * Kscale) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hActive hKscale) (by positivity)
    _ = K * (N : ℝ) * L ^ (-(E / 2 + σ / 2 - ν)) := by
      have hfinal : L ^ ν * L ^ (-(E / 2 + σ / 2)) = L ^ (-(E / 2 + σ / 2 - ν)) := by
        rw [← Real.rpow_add hL]
        congr 1
        ring
      unfold K Kscale
      rw [← hfinal]
      ring


end KcThm26.MinRed
