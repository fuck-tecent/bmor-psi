import Mathlib
import Conjectures.Goldbach.KcShiftProp71WeightedCount.TypeII.B.Main
import Conjectures.Goldbach.KcShiftProp71WeightedCount.TypeII.F.Lem41
import Conjectures.Goldbach.KcShiftSevenPrimeMultiplier.SharpDefs
import Conjectures.Goldbach.KcShiftOneMultiplierManyShifts.UnifDefs

/-! Uniform-in-shift (`0 < |N| ≤ (log x)^β`) Block H-B: Proposition 3.3 with weight `h`,
assuming Lemma 4.1. -/

noncomputable section

open Finset MeasureTheory

namespace KcShiftUnif

open KcShiftTII KcShiftTII.HB KcShiftSharp

set_option maxHeartbeats 4000000 in
theorem prop33hU_of_lem41 (h41 : Lem41Stmt) : Prop33hUStmt := by
  intro β θ₂ ζ ι ϱ δ C E ζβ k hPU η ψ hη hψ
  obtain ⟨hP, hβ0, hβ1, _hβζ, hF32⟩ := hPU
  have hP' := hP
  obtain ⟨hθ0, hθ12, hθζ, hζ1, hζ12, hι, hθι, hϱ, hδ0, hδ12, hC0, hE0, hζβ, hF0, hk, h2F, hFϱ⟩ := hP'
  obtain ⟨_, _, hFt, _, _, _, _, hB50, _, hB3s, _⟩ := paramHypS_facts hP
  set A₀ := A0parS C E ζ ζβ ι ϱ k with hA₀
  set A₁ := A1parS C E ζ ζβ ι ϱ k with hA₁
  set A₂ := A2parS C E ζ ζβ ι ϱ k with hA₂
  set B₀ := B0parS δ C E ζ ζβ ι ϱ k with hB₀
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have htpos : 0 < tparS C E ζ ζβ ι ϱ k := by linarith
  have hA0 : 1 < A₀ := by rw [hA₀]; unfold A0parS; linarith
  have hA0_gt : (5 : ℝ) / 2 < A₀ := by rw [hA₀]; unfold A0parS; linarith
  have hA1e : 2 * A₁ = E + 10 * A₀ + 1 + 2 * C + 2 := by rw [hA₁, hA₀]; unfold A1parS; ring
  have hA2e : 2 * A₂ = E + 10 * A₀ + 1 + A₀ + 4 * C + 4 := by rw [hA₂, hA₀]; unfold A2parS; ring
  have hA2 : 0 < A₂ := by linarith
  have hkι : 0 ≤ 2 * (k : ℝ) * ι := by positivity
  have hB1 : 12 * (2 * (k : ℝ) * ι + E + 4 * C + 3 * A₀ + 3) ≤ B₀ := by
    linarith [hB50]
  have hB3 : 600 * (4 * A₂ + 2 * (k : ℝ) + 3) / δ ^ 3 ≤ B₀ := hB3s
  have hB2 : 2 ≤ B₀ := by linarith
  have hBA : A₀ + 1 ≤ B₀ := by linarith
  have hB0pos : 0 < B₀ := by linarith
  have hexpo : (4 * A₂ + 2 * (k : ℝ) + 3) / B₀ ≤ δ ^ 3 / 600 := by
    rw [div_le_div_iff₀ hB0pos (by norm_num)]
    rw [div_le_iff₀ (by positivity)] at hB3
    linarith
  -- the inputs (all independent of N)
  obtain ⟨Cρ, hCρ, h41'⟩ := h41 ψ rhoF hψ isRho_rhoF
  obtain ⟨C31, hC31, hdiv⟩ := divisor_moment
  obtain ⟨C5, hC5, h45⟩ := Conjectures.Goldbach.KcShiftLem45LargeSieveSmallMeasure
  obtain ⟨x45, _, h45x⟩ := h45 δ hδ0 hδ12
  obtain ⟨x43, hx43, hexc⟩ := exc_bound θ₂ B₀ A₂ hθ0 hθ12 hB2 k hk hA2
  set Kbig := 4 * A₀ + 4 * C + 3 + (E + 10 * A₀ + 1) + 1 with hKbig
  obtain ⟨x₁, hx₁, hpl1⟩ := polylog_le Kbig 1 (by positivity) one_pos
  obtain ⟨x₂, hx₂, hpl2⟩ := polylog_le A₀ 3 (by linarith) (by norm_num)
  obtain ⟨x₄, _hx₄, hpl4⟩ :=
    polylog_le ((4 : ℝ) / 3) ((10 : ℝ) ^ ((4 : ℝ) / 3)) (by norm_num) (by positivity)
  obtain ⟨L₃, hL₃⟩ := Filter.eventually_atTop.mp
    (ev_mul_rpow_beta_add_one_le (α := 1) (c := 1) hβ0 hβ1 one_pos)
  set c₀ : ℝ := 3 * Real.pi * Cρ * (11910144 * C31 + 16 * C5) with hc₀
  have hc₀0 : 0 ≤ c₀ := by positivity
  refine ⟨16 * c₀ + 1, by positivity,
    max (max (max x₁ x₂) (max x45 x43)) (max (max x₄ 4) (Real.exp (max L₃ 2))),
    le_trans hx₁ (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _))), ?_⟩
  intro x hx N hN hNβ lam M₁ M₂ a b c₂ d₂ α βc hD hMs h hh Y hY hne
  simp only [max_le_iff] at hx
  obtain ⟨⟨⟨hxx₁, hxx₂⟩, hxx45, hxx43⟩, ⟨hxx₄, hx4⟩, hxe⟩ := hx
  obtain ⟨hFam, hRan, hCo⟩ := hD
  obtain ⟨hM₁x, hM₂x, hXlow, hXx, ha, hb, hc, hd⟩ := hRan
  have hx0 : 0 < x := by linarith
  set L := Real.log x with hL
  have hLL₃2 : max L₃ 2 ≤ L := by rw [hL, Real.le_log_iff_exp_le hx0]; exact hxe
  have hL2 : 2 ≤ L := le_trans (le_max_right _ _) hLL₃2
  have hL1 : 1 ≤ L := by linarith
  have hL0 : 0 < L := by linarith
  have hlogL : 0 < Real.log L := Real.log_pos (by linarith)
  have hLβ : L ^ β + 1 ≤ L := by
    simpa [Real.rpow_one] using hL₃ L (le_trans (le_max_left _ _) hLL₃2)
  set Na : ℝ := (N.natAbs : ℝ) with hNa
  have hNa1 : 1 ≤ Na := by
    rw [hNa]; exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr hN)
  have hLN : Na + 1 ≤ L := by
    have hNaβ : Na ≤ L ^ β := hNβ
    linarith
  have hpos : 0 < lam 1 := lt_of_lt_of_le (by positivity) hFam.1
  have hsep := hFam.2.2
  have hxδ : 1 ≤ x ^ δ := Real.one_le_rpow (by linarith) hδ0.le
  have hM₁1 : 1 ≤ M₁ := by
    have : (1 : ℝ) ≤ M₁ := le_trans hxδ hM₁x
    exact_mod_cast this
  have hM₂1 : 1 ≤ M₂ := by
    have : (1 : ℝ) ≤ M₂ := le_trans hxδ hM₂x
    exact_mod_cast this
  have hM₁r : (1 : ℝ) ≤ M₁ := by exact_mod_cast hM₁1
  have hM₂r : (1 : ℝ) ≤ M₂ := by exact_mod_cast hM₂1
  set Xr : ℝ := ((M₁ * M₂ : ℕ) : ℝ) with hXr
  have hXr' : Xr = (M₁ : ℝ) * (M₂ : ℝ) := by rw [hXr]; push_cast; ring
  have hXr1 : 1 ≤ Xr := by rw [hXr']; nlinarith
  have hXrx : Xr ≤ x := by rw [hXr']; exact hXx
  have hYr : (1 : ℝ) ≤ Y := by exact_mod_cast hY
  set V := Vmass x N k lam with hV
  have hV0 : 0 ≤ V := le_of_lt (Vmass_pos hpos hsep hne)
  -- the coprimality bounds
  have hLB : L ^ B₀ ≤ Real.exp (lam 1) := by
    rw [Real.rpow_def_of_pos hL0]
    exact Real.exp_le_exp.mpr (by rw [mul_comm]; exact hFam.1)
  have hQexp : ∀ q : ℕ, (q : ℝ) ≤ L ^ A₀ → ((N.natAbs * q : ℕ) : ℝ) < Real.exp (lam 1) := by
    intro q hq
    have h1 : ((N.natAbs * q : ℕ) : ℝ) ≤ Na * L ^ A₀ := by
      push_cast; rw [hNa]; exact mul_le_mul_of_nonneg_left hq (by positivity)
    have h2 : Na * L ^ A₀ < L * L ^ A₀ :=
      mul_lt_mul_of_pos_right (by linarith) (Real.rpow_pos_of_pos hL0 _)
    have h3 : L * L ^ A₀ = L ^ (A₀ + 1) := by
      rw [Real.rpow_add hL0, Real.rpow_one, mul_comm]
    have h4 : L ^ (A₀ + 1) ≤ L ^ B₀ := Real.rpow_le_rpow_of_exponent_le hL1 hBA
    linarith
  have hlamζ : Real.exp (lam 1) ≤ Real.exp (L ^ ζ) := by
    apply Real.exp_le_exp.mpr
    have h1 := lam_le_top hpos hsep ⟨0, hk⟩
    simp only [Fin.val_mk, zero_add] at h1
    have h2 : L ^ θ₂ ≤ L ^ ζ := Real.rpow_le_rpow_of_exponent_le hL1 hθζ.le
    linarith [hFam.2.1]
  -- Ξ
  have hΞa : Xr / Na = |Xr / (N : ℝ)| := by
    rw [abs_div, abs_of_pos (by linarith), hNa, Nat.cast_natAbs, Int.cast_abs]
  have h10Na : (10 * Na) ^ ((4 : ℝ) / 3) ≤ x := by
    calc (10 * Na) ^ ((4 : ℝ) / 3)
        ≤ (10 * L) ^ ((4 : ℝ) / 3) :=
          Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
      _ = (10 : ℝ) ^ ((4 : ℝ) / 3) * L ^ ((4 : ℝ) / 3) :=
          Real.mul_rpow (by norm_num) hL0.le
      _ ≤ x := hpl4 x hxx₄
  have hΞ10 : 10 ≤ Xr / Na := by
    rw [le_div_iff₀ (by linarith)]
    have h1 : 10 * Na ≤ x ^ ((3 : ℝ) / 4) := by
      have h2 : ((10 * Na) ^ ((4 : ℝ) / 3)) ^ ((3 : ℝ) / 4) ≤ x ^ ((3 : ℝ) / 4) :=
        Real.rpow_le_rpow (by positivity) h10Na (by norm_num)
      rwa [← Real.rpow_mul (by positivity), show (4 : ℝ) / 3 * (3 / 4) = 1 by norm_num,
        Real.rpow_one] at h2
    rw [hXr']; linarith
  have hΞ1 : 1 ≤ Xr / Na := by linarith
  -- the kernel
  set Gb : ℝ := c₀ * Na ^ 5 * V ^ 2 * (Y : ℝ) ^ 2 * Xr * L ^ (5 * A₀ - (E + 10 * A₀ + 1) - 1)
    with hGb
  have hLA1 : 1 ≤ L ^ A₀ := Real.one_le_rpow hL1 (by linarith)
  have hpoint : ∀ θ ∈ majorArcs L A₀ Y,
      ‖Gθ x N k lam η ψ h (Ioc a b) (Ioc c₂ d₂) α βc Y θ‖ ≤ Gb := by
    intro θ hθ
    obtain ⟨_, _, q, hqI, j, _, _, hθj⟩ := hθ
    obtain ⟨hq1, hqL⟩ := mem_Icc.mp hqI
    have hq : 0 < q := hq1
    have hqLr : (q : ℝ) ≤ L ^ A₀ := le_trans (by exact_mod_cast hqL) (Nat.floor_le (by positivity))
    set lamv := (θ - (j : ℝ) / q) * Y with hlamv
    have hlamv : |lamv| ≤ 2 * L ^ A₀ := by
      rw [hlamv, abs_mul, abs_of_pos (by linarith : (0 : ℝ) < Y)]
      calc |θ - (j : ℝ) / q| * Y ≤ (2 * L ^ A₀ / Y) * Y :=
            mul_le_mul_of_nonneg_right hθj (by linarith)
        _ = 2 * L ^ A₀ := by field_simp
    set Λ := 1 + |lamv| with hΛ
    have hΛ1 : 1 ≤ Λ := by rw [hΛ]; linarith [abs_nonneg lamv]
    have hΛ3 : Λ ≤ 3 * L ^ A₀ := by rw [hΛ]; linarith
    have h3LA : 3 * L ^ A₀ ≤ x := hpl2 x hxx₂
    obtain ⟨F, hFc, hFi, hrep41, hFb41⟩ :=
      h41' (Xr / (N : ℝ)) (by rw [← hΞa]; exact hΞ10) lamv
    have hrep : ∀ w w' : ℝ, 1 ≤ w → w ≤ 16 → 1 ≤ w' → w' ≤ 16 →
        Kf ψ (Xr / N) lamv w w' =
          ∫ p : ℝ × ℝ, F p * ((w : ℝ) : ℂ) ^ (Complex.I * (p.1 : ℂ)) *
            ((w' : ℝ) : ℂ) ^ (Complex.I * (p.2 : ℂ)) := by
      intro w w' h1 h2 h3 h4
      have := hrep41 w w' (by linarith) (by linarith)
      rw [rhoF_one h1 h2, rhoF_one h3 h4, mul_one, mul_one] at this
      unfold Kf
      rw [this]
    have hFb : ∀ τ₁ τ₂ : ℝ, ‖F (τ₁, τ₂)‖ ≤
        Cρ / (Xr / Na) * wt Λ 0 (τ₁ + τ₂) * wt (Λ * (Xr / Na)) 0 (τ₁ - τ₂) := by
      intro τ₁ τ₂
      rw [wt_zero_eq (by linarith), wt_zero_eq (by positivity), hΞa, hΛ]
      exact hFb41 τ₁ τ₂
    have hT : Λ * (Xr / Na) / 2 ≤ x ^ 2 := by
      have h1 : Xr / Na ≤ x := le_trans (div_le_self (by linarith) hNa1) hXrx
      have h2 : Λ * (Xr / Na) ≤ x * x :=
        mul_le_mul (by linarith) h1 (by positivity) (by linarith)
      nlinarith
    have hth := theta_bound x (by linarith) hN k lam η ψ hη h hh hM₁1 hM₂1 ha hb hc hd α βc
      (K := L ^ C) (by positivity) hCo.1 hCo.2.1 (by omega)
      (CB := 4 * Y * V) (by positivity)
      (fun wB hw τ => norm_Bs_le hpos hsep Y wB hw τ)
      (ρ := V * Y * L ^ (-A₂)) (mT := x ^ ((4 * A₂ + 2 * (k : ℝ) + 3) / B₀)) (by positivity)
      (fun wB hw hw0 s => hexc x hxx43 N lam Y hFam hne wB hw hw0 s)
      (KM := M₁ * L ^ (-A₁)) (by positivity) (Qmax := Na * L ^ A₀)
      (fun Q _ χ hQ t ht => hMs Q χ (by rw [hNa] at hQ; exact hQ) t ht a b ha hb)
      (KN := C5 * M₂ * L * (M₂ * (L ^ C) ^ 2))
      (by
        intro g hg T₀ Es hEs hsub hvol
        by_cases hcd : c₂ ≤ d₂
        · have hvol' : volume.real Es ≤ (M₂ : ℝ) ^ (δ ^ 2 / 600) := by
            refine le_trans hvol ?_
            have h1 : x ^ ((4 * A₂ + 2 * (k : ℝ) + 3) / B₀) ≤ x ^ (δ ^ 3 / 600) :=
              Real.rpow_le_rpow_of_exponent_le (by linarith) hexpo
            have h2 : x ^ (δ ^ 3 / 600) = (x ^ δ) ^ (δ ^ 2 / 600) := by
              rw [← Real.rpow_mul hx0.le]; congr 1; ring
            have h3 : (x ^ δ) ^ (δ ^ 2 / 600) ≤ (M₂ : ℝ) ^ (δ ^ 2 / 600) :=
              Real.rpow_le_rpow (by positivity) hM₂x (by positivity)
            linarith
          have hM2x : (M₂ : ℝ) ≤ x := le_trans (by nlinarith) hXx
          have := h45x x hxx45 M₂ hM₂x hM2x c₂ d₂ (by exact_mod_cast hc)
            (by exact_mod_cast hcd) (by exact_mod_cast hd) T₀ Es hEs hsub hvol' g
          simp only [Nat.floor_natCast] at this
          refine le_trans this ?_
          rw [← hL]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          calc ∑ n ∈ Ioc c₂ d₂, ‖g n‖ ^ 2 ≤ ∑ _n ∈ Ioc c₂ d₂, (L ^ C) ^ 2 :=
                sum_le_sum fun n _ => pow_le_pow_left₀ (norm_nonneg _) (hg n) 2
            _ = ((d₂ - c₂ : ℕ) : ℝ) * (L ^ C) ^ 2 := by
                rw [sum_const, Nat.card_Ioc, nsmul_eq_mul]
            _ ≤ M₂ * (L ^ C) ^ 2 := by
                refine mul_le_mul_of_nonneg_right ?_ (by positivity)
                exact_mod_cast (by omega : d₂ - c₂ ≤ M₂)
        · have : Ioc c₂ d₂ = ∅ := Finset.Ioc_eq_empty (by omega)
          simp only [this, sum_empty, norm_zero]
          simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, integral_zero]
          positivity)
      C31 hC31 hdiv θ hq j
      (by push_cast; rw [hNa]; exact mul_le_mul_of_nonneg_left hqLr (by positivity))
      (fun b' hb' => AY_coprime hpos hsep hb' _ (Nat.mul_pos (by omega) hq) (hQexp q hqLr))
      (by
        intro m hm
        rcases (by by_contra hcon; exact hm (hCo.2.2.1 m hcon) :
          a < m ∧ m ≤ b ∧ (m = 1 ∨ Real.exp (L ^ ζ) < (m.minFac : ℝ))) with ⟨_, _, h1 | h1⟩
        · rw [h1]; exact Nat.coprime_one_left _
        · apply Nat.coprime_of_dvd
          intro p hp hpm hpQ
          have hQ0 : 0 < N.natAbs * q := Nat.mul_pos (by omega) hq
          have e1 : m.minFac ≤ p := Nat.minFac_le_of_dvd hp.two_le hpm
          have e2 : p ≤ N.natAbs * q := Nat.le_of_dvd hQ0 hpQ
          have e3 : ((m.minFac : ℕ) : ℝ) ≤ ((N.natAbs * q : ℕ) : ℝ) := by exact_mod_cast e1.trans e2
          have := hQexp q hqLr
          linarith)
      F hFc hFi hCρ.le hrep (Λ := Λ) (Ξa := Xr / Na) rfl hΞa hΞ1 hFb hT (by linarith)
    refine le_trans hth ?_
    have harith := arith_point (L := L) (x := x) (V := V) (Y := (Y : ℝ)) (Xr := Xr)
      (M₁ := (M₁ : ℝ)) (M₂ := (M₂ : ℝ)) (Na := Na) (Λ := Λ) (C := C) (A₀ := A₀) (A₁ := A₁)
      (A₂ := A₂) (E := E) (C31 := C31) (C5 := C5) (Cρ := Cρ)
      (q4 := ((N.natAbs * q : ℕ) : ℝ) ^ 4) (U := ((4 * M₁ * M₂ : ℕ) : ℝ))
      (S := (L ^ C) ^ 4 * (C31 * ((4 * M₁ * M₂ : ℕ) : ℝ) *
        Real.log ((4 * M₁ * M₂ : ℕ) : ℝ) ^ 3))
      hL1 (by linarith) hV0 (by linarith) hM₁r hM₂r hXr' hXrx hNa1 hΛ1 hΛ3 (by linarith)
      hC0.le hC31.le hC5.le hCρ.le hA1e hA2e
      (by have := hpl1 x hxx₁; linarith)
      (by rw [hXr]; push_cast; ring)
      (by
        have hU4 : (0 : ℝ) < ((4 * M₁ * M₂ : ℕ) : ℝ) := by
          exact_mod_cast Nat.pos_of_ne_zero (by positivity)
        have hUx : ((4 * M₁ * M₂ : ℕ) : ℝ) ≤ x ^ 2 := by
          have : ((4 * M₁ * M₂ : ℕ) : ℝ) = 4 * Xr := by rw [hXr]; push_cast; ring
          rw [this]; nlinarith only [hXrx, hx4]
        calc Real.log ((4 * M₁ * M₂ : ℕ) : ℝ) ≤ Real.log (x ^ 2) := Real.log_le_log hU4 hUx
          _ = 2 * L := by rw [Real.log_pow]; push_cast; ring)
      rfl
      (by
        have : ((N.natAbs * q : ℕ) : ℝ) ≤ Na * L ^ A₀ := by
          push_cast; rw [hNa]; exact mul_le_mul_of_nonneg_left hqLr (by positivity)
        calc ((N.natAbs * q : ℕ) : ℝ) ^ 4 ≤ (Na * L ^ A₀) ^ 4 :=
              pow_le_pow_left₀ (by positivity) this 4
          _ = Na ^ 4 * (L ^ A₀) ^ 4 := by ring)
      (by positivity)
    exact le_of_eq_of_le rfl harith
  -- the integral over the arcs
  rw [Qmaj_eq_int]
  have hvol := vol_major L A₀ Y hY hL1 (by linarith)
  have hint := norm_setIntegral_le_of_norm_le_const
    (lt_of_le_of_lt hvol ENNReal.ofReal_lt_top) hpoint
  refine le_trans hint ?_
  have hvr : volume.real (majorArcs L A₀ Y) ≤ 16 * L ^ (3 * A₀) / (Y : ℝ) :=
    ENNReal.toReal_le_of_le_ofReal (by positivity) hvol
  have hGb0 : 0 ≤ Gb := by rw [hGb]; positivity
  calc Gb * volume.real (majorArcs L A₀ Y) ≤ Gb * (16 * L ^ (3 * A₀) / (Y : ℝ)) :=
        mul_le_mul_of_nonneg_left hvr hGb0
    _ = 16 * c₀ * V ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) *
          (Na ^ 5 * (L ^ (5 * A₀ - (E + 10 * A₀ + 1) - 1) * L ^ (3 * A₀))) := by
        rw [hGb, hXr']; field_simp
    _ ≤ 16 * c₀ * V ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) * L ^ (-E) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have hNa5 : Na ^ 5 ≤ L ^ (5 : ℝ) := by
          rw [show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
          exact pow_le_pow_left₀ (by linarith) (by linarith) 5
        calc Na ^ 5 * (L ^ (5 * A₀ - (E + 10 * A₀ + 1) - 1) * L ^ (3 * A₀))
            ≤ L ^ (5 : ℝ) * (L ^ (5 * A₀ - (E + 10 * A₀ + 1) - 1) * L ^ (3 * A₀)) :=
              mul_le_mul_of_nonneg_right hNa5 (by positivity)
          _ = L ^ (5 + ((5 * A₀ - (E + 10 * A₀ + 1) - 1) + 3 * A₀)) := by
              rw [← Real.rpow_add hL0, ← Real.rpow_add hL0]
          _ ≤ L ^ (-E) := Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
    _ ≤ (16 * c₀ + 1) * Vmass x N k lam ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) *
          L ^ (-E) := by
        have : 0 ≤ Vmass x N k lam ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) * L ^ (-E) := by
          positivity
        rw [← hV]
        nlinarith

theorem prop33hU : Prop33hUStmt :=
  prop33hU_of_lem41 KcShiftTII.L41.lem41

end KcShiftUnif
