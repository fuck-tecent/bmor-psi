import Mathlib
import Main
import Conjectures.Goldbach.GrhProgressionError
import Conjectures.Goldbach.ZetaZeroCountExplicit

namespace Conjectures.Goldbach.Huxley1972ZeroDensity12over5AndPrimeGaps7over12Aux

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

theorem huxley_num (T : ℝ) (hT : 2 ≤ T) (ε : ℝ) (hε : 0 < ε) :
    8 * T * Real.log T ≤ 40 * T ^ (((12 : ℝ) / 5) * (1 - 1 / 2) + ε) := by
  have hT0 : (0 : ℝ) < T := by linarith
  have hlog : Real.log T ≤ 5 * T ^ (1 / 5 : ℝ) := by
    have h := Real.log_le_rpow_div hT0.le (by norm_num : (0 : ℝ) < 1 / 5)
    have e : T ^ (1 / 5 : ℝ) / (1 / 5) = 5 * T ^ (1 / 5 : ℝ) := by ring
    linarith
  have h65 : T * T ^ (1 / 5 : ℝ) = T ^ (6 / 5 : ℝ) := by
    have h := Real.rpow_add hT0 1 (1 / 5)
    rw [Real.rpow_one] at h
    rw [← h]
    norm_num
  have hexp : ((12 : ℝ) / 5) * (1 - 1 / 2) + ε = 6 / 5 + ε := by ring
  have hmono : T ^ (6 / 5 : ℝ) ≤ T ^ ((6 : ℝ) / 5 + ε) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  rw [hexp]
  have h1 := mul_le_mul_of_nonneg_left hlog hT0.le
  have h2 : T * (5 * T ^ (1 / 5 : ℝ)) = 5 * T ^ (6 / 5 : ℝ) := by
    rw [← h65]
    ring
  linarith

end Conjectures.Goldbach.Huxley1972ZeroDensity12over5AndPrimeGaps7over12Aux

theorem Conjectures.Goldbach.Huxley1972ZeroDensity12over5AndPrimeGaps7over12 : (letI := Classical.propDecidable;
(∀ ε : ℝ, 0 < ε →
  ∃ C : ℝ, 0 < C ∧
    ∀ σ T : ℝ, (1 : ℝ) / 2 ≤ σ → σ ≤ 1 → 2 ≤ T →
      (Nat.card {s : ℂ // σ ≤ s.re ∧ s.re ≤ 1 ∧ 0 < s.im ∧ s.im ≤ T ∧
        riemannZeta s = 0} : ℝ) ≤
        C * (T ^ (((12 : ℝ) / 5) * (1 - σ) + ε))) ∧
(∀ ε δ : ℝ, 0 < ε → ε < 5 / 12 → 0 < δ →
  ∃ X0 : ℕ, 4 ≤ X0 ∧
    ∀ X : ℕ, X0 ≤ X →
      let H : ℕ := Nat.floor ((X : ℝ) ^ (((7 : ℝ) / 12) + ε))
      |(Finset.sum (Finset.Ioc X (X + H)) (fun n => ArithmeticFunction.vonMangoldt n)) - (H : ℝ)| ≤
        δ * (H : ℝ))) := by
  obtain ⟨C, hC, hAP⟩ := Conjectures.Goldbach.GrhProgressionError LFunction_eq_zero_re
  constructor
  · intro ε hε
    refine ⟨40, by norm_num, fun σ T hσ _ hT => ?_⟩
    rcases hσ.eq_or_lt with h | h
    · subst h
      exact (Conjectures.Goldbach.Huxley1972ZeroDensity12over5AndPrimeGaps7over12Aux.count_le
        Conjectures.Goldbach.ZetaZeroCountExplicit (1 / 2) T le_rfl hT).trans
        (Conjectures.Goldbach.Huxley1972ZeroDensity12over5AndPrimeGaps7over12Aux.huxley_num T hT ε hε)
    · rw [Conjectures.Goldbach.Huxley1972ZeroDensity12over5AndPrimeGaps7over12Aux.count_zero riemannHypothesis σ T h, Nat.cast_zero]
      exact mul_nonneg (by norm_num) (Real.rpow_nonneg (by linarith) _)
  · intro ε δ hε hε1 hδ
    obtain ⟨X0, h4, hX⟩ := Conjectures.Goldbach.Huxley1972ZeroDensity12over5AndPrimeGaps7over12Aux.core C hC
      (fun Y => ∑ k ∈ Finset.range (Y + 1), ArithmeticFunction.vonMangoldt k)
      (fun Y hY => Conjectures.Goldbach.Huxley1972ZeroDensity12over5AndPrimeGaps7over12Aux.ap_one C Y
        (hAP 1 0 Y Nat.one_pos (Nat.coprime_one_right 0) hY))
      ((7 : ℝ) / 12 + ε) (by linarith) (by linarith) δ hδ
    refine ⟨X0, h4, fun X hX0 => ?_⟩
    intro H
    rw [Conjectures.Goldbach.Huxley1972ZeroDensity12over5AndPrimeGaps7over12Aux.sum_Ioc_eq]
    exact hX X hX0
