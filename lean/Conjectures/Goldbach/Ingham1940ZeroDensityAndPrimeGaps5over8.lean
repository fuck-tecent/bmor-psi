import Mathlib
import Main
import Conjectures.Goldbach.GrhProgressionError
import Conjectures.Goldbach.ZetaZeroCountExplicit

namespace Conjectures.Goldbach.Ingham1940ZeroDensityAndPrimeGaps5over8Aux

theorem log_sq_le {y : ℝ} (hy : 1 ≤ y) : Real.log y ^ 2 ≤ 2304 * y ^ (1 / 24 : ℝ) := by
  have hy0 : 0 < y := by linarith
  have hlog0 : 0 ≤ Real.log y := Real.log_nonneg hy
  have hlog : Real.log y ≤ 48 * y ^ (1 / 48 : ℝ) := by
    have h := Real.log_le_rpow_div hy0.le (by norm_num : (0 : ℝ) < 1 / 48)
    have e : y ^ (1 / 48 : ℝ) / (1 / 48) = 48 * y ^ (1 / 48 : ℝ) := by ring
    linarith
  have h := pow_le_pow_left₀ hlog0 hlog 2
  have e1 : (y ^ (1 / 48 : ℝ)) ^ 2 = y ^ (1 / 24 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hy0.le]
    norm_num
  rw [mul_pow, e1] at h
  linarith

theorem psi_bound {C : ℝ} (hC : 0 < C) (ψ : ℕ → ℝ)
    (hψ : ∀ Y : ℕ, 2 ≤ Y →
      |ψ Y - (Y : ℝ)| ≤ C * Real.sqrt (Y : ℝ) * (Real.log (2 * (Y : ℝ))) ^ 2)
    (Y : ℕ) (hY : 2 ≤ Y) : |ψ Y - (Y : ℝ)| ≤ 4608 * C * (Y : ℝ) ^ (13 / 24 : ℝ) := by
  have hY2 : (2 : ℝ) ≤ (Y : ℝ) := by exact_mod_cast hY
  have hY0 : (0 : ℝ) < (Y : ℝ) := by linarith
  have h1 := log_sq_le (y := 2 * (Y : ℝ)) (by linarith)
  have h2 : (2 * (Y : ℝ)) ^ (1 / 24 : ℝ) ≤ 2 * (Y : ℝ) ^ (1 / 24 : ℝ) := by
    rw [Real.mul_rpow (by norm_num) hY0.le]
    have h := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
      (by norm_num : (1 / 24 : ℝ) ≤ 1)
    rw [Real.rpow_one] at h
    exact mul_le_mul_of_nonneg_right h (Real.rpow_nonneg hY0.le _)
  have h3 : Real.sqrt (Y : ℝ) * (Y : ℝ) ^ (1 / 24 : ℝ) = (Y : ℝ) ^ (13 / 24 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hY0]
    norm_num
  calc |ψ Y - (Y : ℝ)| ≤ C * Real.sqrt (Y : ℝ) * (Real.log (2 * (Y : ℝ))) ^ 2 := hψ Y hY
    _ ≤ C * Real.sqrt (Y : ℝ) * (4608 * (Y : ℝ) ^ (1 / 24 : ℝ)) :=
        mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hC.le (Real.sqrt_nonneg _))
    _ = 4608 * C * (Real.sqrt (Y : ℝ) * (Y : ℝ) ^ (1 / 24 : ℝ)) := by ring
    _ = 4608 * C * (Y : ℝ) ^ (13 / 24 : ℝ) := by rw [h3]

theorem core (C : ℝ) (hC : 0 < C) (ψ : ℕ → ℝ)
    (hψ : ∀ Y : ℕ, 2 ≤ Y →
      |ψ Y - (Y : ℝ)| ≤ C * Real.sqrt (Y : ℝ) * (Real.log (2 * (Y : ℝ))) ^ 2)
    (θ : ℝ) (hθ : 13 / 24 < θ) (hθ1 : θ < 1) (δ : ℝ) (hδ : 0 < δ) :
    ∃ X0 : ℕ, 4 ≤ X0 ∧ ∀ X : ℕ, X0 ≤ X →
      |ψ (X + ⌊(X : ℝ) ^ θ⌋₊) - ψ X - (⌊(X : ℝ) ^ θ⌋₊ : ℝ)| ≤
        δ * (⌊(X : ℝ) ^ θ⌋₊ : ℝ) := by
  obtain ⟨γ, hγdef⟩ : ∃ γ : ℝ, γ = θ - 13 / 24 := ⟨_, rfl⟩
  have hγ : 0 < γ := by
    rw [hγdef]
    linarith
  have hγθ : (13 / 24 : ℝ) + γ = θ := by
    rw [hγdef]
    ring
  obtain ⟨K, hKdef⟩ : ∃ K : ℝ, K = 27648 * C / δ := ⟨_, rfl⟩
  have hK0 : 0 < K := by
    rw [hKdef]
    positivity
  refine ⟨max 4 ⌈K ^ (1 / γ)⌉₊, le_max_left _ _, ?_⟩
  intro X hX
  have hX4 : 4 ≤ X := le_trans (le_max_left _ _) hX
  have hXK : ⌈K ^ (1 / γ)⌉₊ ≤ X := le_trans (le_max_right _ _) hX
  obtain ⟨x, hxdef⟩ : ∃ x : ℝ, x = (X : ℝ) := ⟨_, rfl⟩
  have hx4 : (4 : ℝ) ≤ x := by
    rw [hxdef]
    exact_mod_cast hX4
  have hx0 : (0 : ℝ) < x := by linarith
  have hxK : K ^ (1 / γ) ≤ x := by
    rw [hxdef]
    exact (Nat.le_ceil _).trans (by exact_mod_cast hXK)
  have hKγ : K ≤ x ^ γ := by
    have h := Real.rpow_le_rpow (Real.rpow_nonneg hK0.le _) hxK hγ.le
    have e : (K ^ (1 / γ)) ^ γ = K := by
      rw [← Real.rpow_mul hK0.le, one_div, inv_mul_cancel₀ hγ.ne', Real.rpow_one]
    rwa [e] at h
  have ha : 0 < x ^ (13 / 24 : ℝ) := Real.rpow_pos_of_pos hx0 _
  have hsplit : x ^ θ = x ^ (13 / 24 : ℝ) * x ^ γ := by
    rw [← Real.rpow_add hx0, hγθ]
  have hθle : x ^ θ ≤ x := by
    have h := Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ x) hθ1.le
    rwa [Real.rpow_one] at h
  have hθge : (2 : ℝ) ≤ x ^ θ := by
    have h1 := Real.rpow_le_rpow (by norm_num) hx4 (by norm_num : (0 : ℝ) ≤ 1 / 2)
    have e : (4 : ℝ) ^ (1 / 2 : ℝ) = 2 := by
      rw [show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
      norm_num
    have h2 := Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ x)
      (by linarith : (1 / 2 : ℝ) ≤ θ)
    linarith
  rw [← hxdef]
  obtain ⟨H, hHdef⟩ : ∃ H : ℕ, H = ⌊x ^ θ⌋₊ := ⟨_, rfl⟩
  rw [← hHdef]
  have hHle : (H : ℝ) ≤ x ^ θ := by
    rw [hHdef]
    exact Nat.floor_le (by linarith)
  have hHgt : x ^ θ < (H : ℝ) + 1 := by
    rw [hHdef]
    exact Nat.lt_floor_add_one _
  have hH0 : (0 : ℝ) ≤ (H : ℝ) := Nat.cast_nonneg H
  have hcast : ((X + H : ℕ) : ℝ) = x + (H : ℝ) := by
    rw [hxdef]
    push_cast
    ring
  have hb1 := psi_bound hC ψ hψ (X + H) (by omega)
  have hb2 := psi_bound hC ψ hψ X (by omega)
  rw [hcast] at hb1
  rw [← hxdef] at hb2
  have hpow : (x + (H : ℝ)) ^ (13 / 24 : ℝ) ≤ 2 * x ^ (13 / 24 : ℝ) := by
    have h1 : (x + (H : ℝ)) ^ (13 / 24 : ℝ) ≤ (2 * x) ^ (13 / 24 : ℝ) :=
      Real.rpow_le_rpow (by linarith) (by linarith) (by norm_num)
    rw [Real.mul_rpow (by norm_num) hx0.le] at h1
    have h2 := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
      (by norm_num : (13 / 24 : ℝ) ≤ 1)
    rw [Real.rpow_one] at h2
    have h3 := mul_le_mul_of_nonneg_right h2 ha.le
    linarith
  have hC0 : (0 : ℝ) ≤ 4608 * C := by linarith
  have hb1' : |ψ (X + H) - (x + (H : ℝ))| ≤ 9216 * C * x ^ (13 / 24 : ℝ) := by
    have h := mul_le_mul_of_nonneg_left hpow hC0
    linarith
  have hmain : 13824 * C * x ^ (13 / 24 : ℝ) ≤ δ * (H : ℝ) := by
    have h1 : K * x ^ (13 / 24 : ℝ) ≤ x ^ θ := by
      rw [hsplit, mul_comm]
      exact mul_le_mul_of_nonneg_left hKγ ha.le
    have h3 : δ * (K * x ^ (13 / 24 : ℝ)) = 27648 * C * x ^ (13 / 24 : ℝ) := by
      rw [hKdef]
      field_simp
    have h4 := mul_le_mul_of_nonneg_left (h1.trans (by linarith : x ^ θ ≤ 2 * (H : ℝ)))
      hδ.le
    linarith
  rw [abs_le] at hb1' hb2 ⊢
  constructor <;> linarith [hb1'.1, hb1'.2, hb2.1, hb2.2]

theorem sum_Ioc_eq (f : ℕ → ℝ) (X H : ℕ) :
    ∑ n ∈ Finset.Ioc X (X + H), f n =
      ∑ k ∈ Finset.range (X + H + 1), f k - ∑ k ∈ Finset.range (X + 1), f k := by
  have e : Finset.Ioc X (X + H) = Finset.Ico (X + 1) (X + H + 1) := by
    ext n
    simp only [Finset.mem_Ioc, Finset.mem_Ico]
    omega
  rw [e, Finset.sum_Ico_eq_sub _ (by omega)]

theorem ap_one (C : ℝ) (Y : ℕ)
    (h : |(Finset.sum ((Finset.range (Y + 1)).filter (fun k => k % 1 = 0 % 1))
        (fun k => ArithmeticFunction.vonMangoldt k)) - (Y : ℝ) / (Nat.totient 1 : ℝ)| ≤
        C * Real.sqrt (Y : ℝ) * (Real.log (2 * ((1 : ℕ) : ℝ) * (Y : ℝ))) ^ 2) :
    |(∑ k ∈ Finset.range (Y + 1), ArithmeticFunction.vonMangoldt k) - (Y : ℝ)| ≤
      C * Real.sqrt (Y : ℝ) * (Real.log (2 * (Y : ℝ))) ^ 2 := by
  have e : (Finset.range (Y + 1)).filter (fun k => k % 1 = 0 % 1) = Finset.range (Y + 1) :=
    Finset.filter_true_of_mem (fun k _ => by rw [Nat.mod_one, Nat.mod_one])
  rw [e, Nat.totient_one, Nat.cast_one, div_one, mul_one] at h
  exact h

theorem zeta_order_pos {ρ : ℂ} (hρ1 : ρ ≠ 1) (hz : riemannZeta ρ = 0) :
    1 ≤ analyticOrderNatAt riemannZeta ρ := by
  have hd : DifferentiableOn ℂ riemannZeta ({1}ᶜ : Set ℂ) :=
    fun s hs => (differentiableAt_riemannZeta hs).differentiableWithinAt
  have han : AnalyticOnNhd ℂ riemannZeta ({1}ᶜ : Set ℂ) :=
    hd.analyticOnNhd isOpen_compl_singleton
  have hconn : IsPreconnected ({1}ᶜ : Set ℂ) :=
    (isConnected_compl_singleton_of_one_lt_rank (by simp) (1 : ℂ)).isPreconnected
  have h2mem : (2 : ℂ) ∈ ({1}ᶜ : Set ℂ) := by
    rw [Set.mem_compl_singleton_iff]
    norm_num
  have h2 : analyticOrderAt riemannZeta 2 ≠ ⊤ := by
    have h2ne : riemannZeta 2 ≠ 0 := riemannZeta_ne_zero_of_one_lt_re (by norm_num)
    have h0 : analyticOrderAt riemannZeta 2 = 0 :=
      (han 2 h2mem).analyticOrderAt_eq_zero.mpr h2ne
    rw [h0]
    exact ENat.zero_ne_top
  have htop : analyticOrderAt riemannZeta ρ ≠ ⊤ :=
    han.analyticOrderAt_ne_top_of_isPreconnected hconn h2mem hρ1 h2
  have hne0 : analyticOrderAt riemannZeta ρ ≠ 0 :=
    fun h => ((han ρ hρ1).analyticOrderAt_eq_zero.mp h) hz
  by_contra hlt
  have h0 : analyticOrderNatAt riemannZeta ρ = 0 := by omega
  have hc := Nat.cast_analyticOrderNatAt htop
  rw [h0, Nat.cast_zero] at hc
  exact hne0 hc.symm

theorem card_le (P : ℂ → Prop) (Z : Finset ℂ) (h : ∀ s, P s → s ∈ Z) :
    Nat.card {s : ℂ // P s} ≤ Z.card := by
  have h1 : {s : ℂ | P s} ⊆ (↑Z : Set ℂ) := fun s hs => Finset.mem_coe.mpr (h s hs)
  have h2 := Set.ncard_le_ncard h1 Z.finite_toSet
  rw [Set.ncard_coe_finset] at h2
  exact h2

theorem count_le
    (hZ : ∀ T : ℝ, 3 ≤ T → ∃ Z : Finset ℂ,
      (∀ s : ℂ, s ∈ Z ↔ 0 < s.re ∧ s.re < 1 ∧ 0 < s.im ∧ s.im ≤ T ∧ riemannZeta s = 0) ∧
      |((∑ ρ ∈ Z, analyticOrderNatAt riemannZeta ρ : ℕ) : ℝ) -
        ((T / (2 * Real.pi)) * Real.log (T / (2 * Real.pi * Real.exp 1)) + 7 / 8)| ≤
        0.2 * Real.log T + 5)
    (σ T : ℝ) (hσ : 1 / 2 ≤ σ) (hT : 2 ≤ T) :
    (Nat.card {s : ℂ // σ ≤ s.re ∧ s.re ≤ 1 ∧ 0 < s.im ∧ s.im ≤ T ∧
      riemannZeta s = 0} : ℝ) ≤ 8 * T * Real.log T := by
  obtain ⟨Z, hZmem, hZcount⟩ := hZ (T + 1) (by linarith)
  have hsub : ∀ s : ℂ, (σ ≤ s.re ∧ s.re ≤ 1 ∧ 0 < s.im ∧ s.im ≤ T ∧ riemannZeta s = 0) →
      s ∈ Z := by
    rintro s ⟨h1, h2, h3, h4, h5⟩
    rw [hZmem]
    refine ⟨by linarith, ?_, h3, by linarith, h5⟩
    by_contra hge
    exact riemannZeta_ne_zero_of_one_le_re (by linarith) h5
  have hcard := card_le _ Z hsub
  have hord : Z.card ≤ ∑ ρ ∈ Z, analyticOrderNatAt riemannZeta ρ := by
    rw [Finset.card_eq_sum_ones]
    apply Finset.sum_le_sum
    intro ρ hρ
    obtain ⟨_, hre1, _, _, hz⟩ := (hZmem ρ).mp hρ
    refine zeta_order_pos (fun h => ?_) hz
    rw [h, Complex.one_re] at hre1
    exact lt_irrefl _ hre1
  have hN : (Nat.card {s : ℂ // σ ≤ s.re ∧ s.re ≤ 1 ∧ 0 < s.im ∧ s.im ≤ T ∧
      riemannZeta s = 0} : ℝ) ≤ ((∑ ρ ∈ Z, analyticOrderNatAt riemannZeta ρ : ℕ) : ℝ) := by
    exact_mod_cast hcard.trans hord
  have hupper := (abs_le.mp hZcount).2
  have hT0 : (0 : ℝ) < T := by linarith
  have hT1 : (0 : ℝ) < T + 1 := by linarith
  have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have he : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp (by norm_num)
  have hden : (1 : ℝ) ≤ 2 * Real.pi * Real.exp 1 := by nlinarith
  have hl2 : (0.69 : ℝ) ≤ Real.log T := by
    have h := Real.log_le_log (by norm_num : (0 : ℝ) < 2) hT
    have h' := Real.log_two_gt_d9
    norm_num at h' ⊢
    linarith
  have hlogT1 : Real.log (T + 1) ≤ 2 * Real.log T := by
    have h : T + 1 ≤ T ^ 2 := by nlinarith
    have h' := Real.log_le_log hT1 h
    rwa [Real.log_pow, Nat.cast_ofNat] at h'
  have hlogq : Real.log ((T + 1) / (2 * Real.pi * Real.exp 1)) ≤ Real.log (T + 1) :=
    Real.log_le_log (by positivity) (div_le_self hT1.le hden)
  have hfrac0 : 0 ≤ (T + 1) / (2 * Real.pi) := by positivity
  have hfrac : (T + 1) / (2 * Real.pi) ≤ T / 4 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have hmainterm : (T + 1) / (2 * Real.pi) * Real.log ((T + 1) / (2 * Real.pi * Real.exp 1)) ≤
      T / 4 * (2 * Real.log T) := by
    have h1 := mul_le_mul_of_nonneg_left (hlogq.trans hlogT1) hfrac0
    have h2 := mul_le_mul_of_nonneg_right hfrac (by linarith : (0 : ℝ) ≤ 2 * Real.log T)
    linarith
  have hTL : (1.38 : ℝ) ≤ T * Real.log T := by nlinarith
  have hTL2 : Real.log T ≤ T * Real.log T / 2 := by nlinarith
  linarith

theorem count_zero (hRH : RiemannHypothesis) (σ T : ℝ) (hσ : 1 / 2 < σ) :
    Nat.card {s : ℂ // σ ≤ s.re ∧ s.re ≤ 1 ∧ 0 < s.im ∧ s.im ≤ T ∧
      riemannZeta s = 0} = 0 := by
  have hempty : IsEmpty {s : ℂ // σ ≤ s.re ∧ s.re ≤ 1 ∧ 0 < s.im ∧ s.im ≤ T ∧
      riemannZeta s = 0} := ⟨by
    rintro ⟨s, hs, _, hi, _, hz⟩
    have hn : s ≠ 1 := by
      intro h
      rw [h, Complex.one_im] at hi
      exact lt_irrefl _ hi
    have hh := hRH s hz (by
      rintro ⟨n, hn'⟩
      rw [hn'] at hi
      simp at hi) hn
    linarith⟩
  exact @Nat.card_of_isEmpty _ hempty

theorem ingham_num (T : ℝ) (hT : 2 ≤ T) :
    8 * T * Real.log T ≤ 40 * (T ^ (3 * (1 - (1 : ℝ) / 2) / (2 - (1 : ℝ) / 2))) *
      (Real.log T) ^ 5 := by
  have hT0 : (0 : ℝ) < T := by linarith
  have hexp : (3 * (1 - (1 : ℝ) / 2) / (2 - (1 : ℝ) / 2)) = 1 := by norm_num
  rw [hexp, Real.rpow_one]
  have hl2 : (0.69 : ℝ) ≤ Real.log T := by
    have h := Real.log_le_log (by norm_num : (0 : ℝ) < 2) hT
    have h' := Real.log_two_gt_d9
    norm_num at h' ⊢
    linarith
  have h4 : (0.2 : ℝ) ≤ Real.log T ^ 4 := by
    have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 0.69) hl2 4
    norm_num at h ⊢
    linarith
  have hTL : 0 ≤ T * Real.log T := mul_nonneg hT0.le (by linarith)
  have e : 40 * T * Real.log T ^ 5 = 40 * (T * Real.log T) * Real.log T ^ 4 := by ring
  rw [e]
  nlinarith [mul_le_mul_of_nonneg_left h4 hTL]

theorem theta_bound {C : ℝ}
    (hψ : ∀ Y : ℕ, 2 ≤ Y →
      |(∑ k ∈ Finset.range (Y + 1), ArithmeticFunction.vonMangoldt k) - (Y : ℝ)| ≤
        C * Real.sqrt (Y : ℝ) * (Real.log (2 * (Y : ℝ))) ^ 2)
    (Y : ℕ) (hY : 2 ≤ Y) :
    |Chebyshev.theta (Y : ℝ) - (Y : ℝ)| ≤
      (C + 2) * Real.sqrt (Y : ℝ) * (Real.log (2 * (Y : ℝ))) ^ 2 := by
  have hY2 : (2 : ℝ) ≤ (Y : ℝ) := by exact_mod_cast hY
  have hpsi : Chebyshev.psi (Y : ℝ) =
      ∑ k ∈ Finset.range (Y + 1), ArithmeticFunction.vonMangoldt k := by
    rw [Chebyshev.psi_eq_sum_Icc, Nat.floor_natCast]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext k
    simp only [Finset.mem_Icc, Finset.mem_range]
    omega
  have h1 := hψ Y hY
  rw [← hpsi] at h1
  have h2 := Chebyshev.abs_psi_sub_theta_le_sqrt_mul_log (x := (Y : ℝ)) (by linarith)
  have hlog4 : 1 ≤ Real.log (2 * (Y : ℝ)) := by
    have h4 : Real.log 4 ≤ Real.log (2 * (Y : ℝ)) :=
      Real.log_le_log (by norm_num) (by linarith)
    have h41 : (1 : ℝ) ≤ Real.log 4 := by
      rw [Real.le_log_iff_exp_le (by norm_num)]
      have h := Real.exp_one_lt_d9
      linarith
    linarith
  have hlogle : Real.log (Y : ℝ) ≤ Real.log (2 * (Y : ℝ)) :=
    Real.log_le_log (by linarith) (by linarith)
  have hsq : Real.log (2 * (Y : ℝ)) ≤ Real.log (2 * (Y : ℝ)) ^ 2 := by nlinarith
  have hs0 := Real.sqrt_nonneg (Y : ℝ)
  have h3 : 2 * Real.sqrt (Y : ℝ) * Real.log (Y : ℝ) ≤
      2 * Real.sqrt (Y : ℝ) * Real.log (2 * (Y : ℝ)) ^ 2 :=
    mul_le_mul_of_nonneg_left (hlogle.trans hsq) (by positivity)
  have e : Chebyshev.theta (Y : ℝ) - (Y : ℝ) =
      (Chebyshev.psi (Y : ℝ) - (Y : ℝ)) -
        (Chebyshev.psi (Y : ℝ) - Chebyshev.theta (Y : ℝ)) := by ring
  have e2 : (C + 2) * Real.sqrt (Y : ℝ) * Real.log (2 * (Y : ℝ)) ^ 2 =
      C * Real.sqrt (Y : ℝ) * Real.log (2 * (Y : ℝ)) ^ 2 +
        2 * Real.sqrt (Y : ℝ) * Real.log (2 * (Y : ℝ)) ^ 2 := by ring
  rw [e, e2]
  have h5 := abs_sub (Chebyshev.psi (Y : ℝ) - (Y : ℝ))
    (Chebyshev.psi (Y : ℝ) - Chebyshev.theta (Y : ℝ))
  linarith

theorem prime_gap {C : ℝ} (hC : 0 < C)
    (hψ : ∀ Y : ℕ, 2 ≤ Y →
      |(∑ k ∈ Finset.range (Y + 1), ArithmeticFunction.vonMangoldt k) - (Y : ℝ)| ≤
        C * Real.sqrt (Y : ℝ) * (Real.log (2 * (Y : ℝ))) ^ 2)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ X0 : ℕ, 2 ≤ X0 ∧ ∀ X : ℕ, X0 ≤ X →
      ∃ p : ℕ, Nat.Prime p ∧ X < p ∧
        (p : ℝ) ≤ (X : ℝ) + (X : ℝ) ^ (((5 : ℝ) / 8) + ε) := by
  obtain ⟨θ, hθdef⟩ : ∃ θ : ℝ, θ = 5 / 8 + min ε (1 / 8) := ⟨_, rfl⟩
  have hmin0 : 0 < min ε (1 / 8) := lt_min hε (by norm_num)
  have hmin1 : min ε (1 / 8) ≤ 1 / 8 := min_le_right _ _
  have hmin2 : min ε (1 / 8) ≤ ε := min_le_left _ _
  have hθ : 13 / 24 < θ := by
    rw [hθdef]
    linarith
  have hθ1 : θ < 1 := by
    rw [hθdef]
    linarith
  have hθε : θ ≤ (5 : ℝ) / 8 + ε := by
    rw [hθdef]
    linarith
  obtain ⟨X0, h4, hX⟩ := core (C + 2) (by linarith) (fun Y => Chebyshev.theta (Y : ℝ))
    (fun Y hY => theta_bound hψ Y hY) θ hθ hθ1 (1 / 2) (by norm_num)
  refine ⟨X0, by omega, fun X hX0 => ?_⟩
  have hX4 : 4 ≤ X := le_trans h4 hX0
  have hx1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (by omega : 1 ≤ X)
  have h := hX X hX0
  obtain ⟨H, hHdef⟩ : ∃ H : ℕ, H = ⌊(X : ℝ) ^ θ⌋₊ := ⟨_, rfl⟩
  rw [← hHdef] at h
  have hH1 : 1 ≤ H := by
    rw [hHdef]
    exact Nat.floor_pos.mpr (Real.one_le_rpow hx1 (by linarith))
  have hHle : (H : ℝ) ≤ (X : ℝ) ^ θ := by
    rw [hHdef]
    exact Nat.floor_le (Real.rpow_nonneg (by linarith) _)
  have hHR : (1 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH1
  by_contra hno
  have hno' : ∀ p : ℕ, Nat.Prime p → X < p → p ≤ X + H → False := by
    intro p hp hlt hle
    apply hno
    refine ⟨p, hp, hlt, ?_⟩
    have h1 : (p : ℝ) ≤ (X : ℝ) + (H : ℝ) := by exact_mod_cast hle
    have h2 : (X : ℝ) ^ θ ≤ (X : ℝ) ^ ((5 : ℝ) / 8 + ε) :=
      Real.rpow_le_rpow_of_exponent_le hx1 hθε
    linarith
  have heq : Chebyshev.theta ((X + H : ℕ) : ℝ) = Chebyshev.theta (X : ℝ) := by
    unfold Chebyshev.theta
    rw [Nat.floor_natCast, Nat.floor_natCast]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext p
    simp only [Finset.mem_filter, Finset.mem_Ioc]
    constructor
    · rintro ⟨⟨h0, h1⟩, hp⟩
      refine ⟨⟨h0, ?_⟩, hp⟩
      by_contra hlt
      exact hno' p hp (by omega) h1
    · rintro ⟨⟨h0, h1⟩, hp⟩
      exact ⟨⟨h0, by omega⟩, hp⟩
  rw [heq, abs_le] at h
  linarith [h.1]

end Conjectures.Goldbach.Ingham1940ZeroDensityAndPrimeGaps5over8Aux

theorem Conjectures.Goldbach.Ingham1940ZeroDensityAndPrimeGaps5over8 : (letI := Classical.propDecidable;
(∃ C : ℝ, 0 < C ∧
  ∀ σ T : ℝ, (1 : ℝ) / 2 ≤ σ → σ ≤ 1 → 2 ≤ T →
    (Nat.card {s : ℂ // σ ≤ s.re ∧ s.re ≤ 1 ∧ 0 < s.im ∧ s.im ≤ T ∧
      riemannZeta s = 0} : ℝ) ≤
      C * (T ^ (3 * (1 - σ) / (2 - σ))) * (Real.log T) ^ 5) ∧
(∀ ε : ℝ, 0 < ε →
  ∃ X0 : ℕ, 2 ≤ X0 ∧
    ∀ X : ℕ, X0 ≤ X →
      ∃ p : ℕ, Nat.Prime p ∧ X < p ∧
        (p : ℝ) ≤ (X : ℝ) + (X : ℝ) ^ (((5 : ℝ) / 8) + ε))) := by
  obtain ⟨C, hC, hAP⟩ := Conjectures.Goldbach.GrhProgressionError LFunction_eq_zero_re
  constructor
  · refine ⟨40, by norm_num, fun σ T hσ _ hT => ?_⟩
    rcases hσ.eq_or_lt with h | h
    · subst h
      exact (Conjectures.Goldbach.Ingham1940ZeroDensityAndPrimeGaps5over8Aux.count_le
        Conjectures.Goldbach.ZetaZeroCountExplicit (1 / 2) T le_rfl hT).trans
        (Conjectures.Goldbach.Ingham1940ZeroDensityAndPrimeGaps5over8Aux.ingham_num T hT)
    · rw [Conjectures.Goldbach.Ingham1940ZeroDensityAndPrimeGaps5over8Aux.count_zero riemannHypothesis σ T h, Nat.cast_zero]
      exact mul_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg (by linarith) _))
        (pow_nonneg (Real.log_nonneg (by linarith)) 5)
  · intro ε hε
    exact Conjectures.Goldbach.Ingham1940ZeroDensityAndPrimeGaps5over8Aux.prime_gap hC
      (fun Y hY => Conjectures.Goldbach.Ingham1940ZeroDensityAndPrimeGaps5over8Aux.ap_one C Y
        (hAP 1 0 Y Nat.one_pos (Nat.coprime_one_right 0) hY)) ε hε
