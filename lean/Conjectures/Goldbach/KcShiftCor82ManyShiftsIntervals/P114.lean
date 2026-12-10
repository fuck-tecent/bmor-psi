import Mathlib
import Conjectures.Goldbach.KcShiftCor82ManyShiftsIntervals.UniformArith
import Conjectures.Goldbach.KcShiftCor82ManyShiftsIntervals.P113

/- Original component Conjectures.Goldbach.KcShiftProp71WeightedCount.TypeII.B.Prop33.
Source SHA256 145363dd20ea5a2676f7650375991d93b50ad5c1b436434e47618967251f61fd; Git blob bc043bcffca01cc90f75a4392fcf309404d6eeaf.
Original notices remain below; full upstream license accompanies provenance. -/
section SourcePart001

/-! Block H-B: Proposition 3.3 with the weight `h` (Section 4 of the fixed-shift paper),
assuming Lemma 4.1. -/

noncomputable section

open Finset MeasureTheory

namespace KcShiftTII.HB

open KcShiftTII

set_option maxHeartbeats 4000000 in
theorem prop33h_of_lem41 (h41 : Lem41Stmt) : Prop33hStmt := by
  intro θ₂ ζ ι ϱ δ C E ζβ k hP η ψ hη hψ N hN
  obtain ⟨hθ0, hθ12, hθζ, hζ1, hζ12, hι, hθι, hϱ, hδ0, hδ12, hC0, hE0, hζβ, hF0, hk, hιk⟩ := hP
  set A₀ := A0par C E ζ ζβ ι ϱ k with hA₀
  set A₁ := A1par C E ζ ζβ ι ϱ k with hA₁
  set A₂ := A2par C E ζ ζβ ι ϱ k with hA₂
  set B₀ := B0par δ C E ζ ζβ ι ϱ k with hB₀
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have htpos : 0 < tpar C E ζ ζβ ι ϱ k := by
    unfold tpar
    have : 0 < min 1 ((1 / 2) * ((1 / 2) * (ι * (k : ℝ) - ϱ) - Fpar C E ζ ζβ)) :=
      lt_min one_pos (by linarith)
    linarith
  have hA0 : 1 < A₀ := by rw [hA₀]; unfold A0par; linarith
  have hA1e : 2 * A₁ = E + 10 * A₀ + 1 + 2 * C + 2 := by rw [hA₁, hA₀]; unfold A1par; ring
  have hA2e : 2 * A₂ = E + 10 * A₀ + 1 + A₀ + 4 * C + 4 := by rw [hA₂, hA₀]; unfold A2par; ring
  have hA2 : 0 < A₂ := by linarith
  have hB1 : 12 * (2 * (k : ℝ) * ι + E + 4 * C + 3 * A₀ + 3) ≤ B₀ := by
    rw [hB₀]; unfold B0par; exact le_trans (le_max_left _ _) (le_max_left _ _)
  have hB3 : 600 * (4 * A₂ + 2 * (k : ℝ) + 3) / δ ^ 3 ≤ B₀ := by
    rw [hB₀]; unfold B0par; exact le_max_right _ _
  have hkι : 0 ≤ 2 * (k : ℝ) * ι := by positivity
  have hB2 : 2 ≤ B₀ := by linarith
  have hBA : A₀ + 1 ≤ B₀ := by linarith
  have hB0pos : 0 < B₀ := by linarith
  have hexpo : (4 * A₂ + 2 * (k : ℝ) + 3) / B₀ ≤ δ ^ 3 / 600 := by
    rw [div_le_div_iff₀ hB0pos (by norm_num)]
    rw [div_le_iff₀ (by positivity)] at hB3
    linarith
  -- the inputs
  obtain ⟨Cρ, hCρ, h41'⟩ := h41 ψ rhoF hψ isRho_rhoF
  obtain ⟨C31, hC31, hdiv⟩ := divisor_moment
  obtain ⟨C5, hC5, h45⟩ := Conjectures.Goldbach.KcShiftLem45LargeSieveSmallMeasure
  obtain ⟨x45, _, h45x⟩ := h45 δ hδ0 hδ12
  obtain ⟨x43, hx43, hexc⟩ := exc_bound θ₂ B₀ A₂ hθ0 hθ12 hB2 k hk hA2
  set Na : ℝ := (N.natAbs : ℝ) with hNa
  have hNa1 : 1 ≤ Na := by
    rw [hNa]; exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr hN)
  set Kbig := 4 * A₀ + 4 * C + 3 + (E + 10 * A₀ + 1) + 1 with hKbig
  obtain ⟨x₁, hx₁, hpl1⟩ := polylog_le Kbig 1 (by positivity) one_pos
  obtain ⟨x₂, hx₂, hpl2⟩ := polylog_le A₀ 3 (by linarith) (by norm_num)
  set c₀ : ℝ := 3 * Real.pi * Cρ * (11910144 * C31 + 16 * C5) with hc₀
  have hc₀0 : 0 ≤ c₀ := by positivity
  refine ⟨16 * c₀ * Na ^ 5 + 1, by positivity,
    max (max (max x₁ x₂) (max x45 x43)) (max (Real.exp (Na + 1)) ((10 * Na) ^ ((4 : ℝ) / 3) + 4)),
    le_trans hx₁ (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _))), ?_⟩
  intro x hx lam M₁ M₂ a b c₂ d₂ α β hD hMs h hh Y hY hne
  simp only [max_le_iff] at hx
  obtain ⟨⟨⟨hxx₁, hxx₂⟩, hxx45, hxx43⟩, hxe, hx10⟩ := hx
  obtain ⟨hFam, hRan, hCo⟩ := hD
  obtain ⟨hM₁x, hM₂x, hXlow, hXx, ha, hb, hc, hd⟩ := hRan
  have hx4 : 4 ≤ x := by
    have : 0 ≤ (10 * Na) ^ ((4 : ℝ) / 3) := by positivity
    linarith
  have hx0 : 0 < x := by linarith
  set L := Real.log x with hL
  have hLN : Na + 1 ≤ L := by rw [hL, Real.le_log_iff_exp_le hx0]; exact hxe
  have hL1 : 1 ≤ L := by linarith
  have hL0 : 0 < L := by linarith
  have hlogL : 0 < Real.log L := Real.log_pos (by linarith)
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
  have hΞ10 : 10 ≤ Xr / Na := by
    rw [le_div_iff₀ (by linarith)]
    have h1 : 10 * Na ≤ x ^ ((3 : ℝ) / 4) := by
      have h2 : ((10 * Na) ^ ((4 : ℝ) / 3)) ^ ((3 : ℝ) / 4) ≤ x ^ ((3 : ℝ) / 4) :=
        Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
      rwa [← Real.rpow_mul (by positivity), show (4 : ℝ) / 3 * (3 / 4) = 1 by norm_num,
        Real.rpow_one] at h2
    rw [hXr']; linarith
  have hΞ1 : 1 ≤ Xr / Na := by linarith
  -- the kernel
  set Gb : ℝ := c₀ * Na ^ 5 * V ^ 2 * (Y : ℝ) ^ 2 * Xr * L ^ (5 * A₀ - (E + 10 * A₀ + 1) - 1)
    with hGb
  have hLA1 : 1 ≤ L ^ A₀ := Real.one_le_rpow hL1 (by linarith)
  have hpoint : ∀ θ ∈ majorArcs L A₀ Y,
      ‖Gθ x N k lam η ψ h (Ioc a b) (Ioc c₂ d₂) α β Y θ‖ ≤ Gb := by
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
    have hth := theta_bound x (by linarith) hN k lam η ψ hη h hh hM₁1 hM₂1 ha hb hc hd α β
      (K := L ^ C) (by positivity) hCo.1 hCo.2.1 (by omega)
      (CB := 4 * Y * V) (by positivity)
      (fun wB hw τ => norm_Bs_le hpos hsep Y wB hw τ)
      (ρ := V * Y * L ^ (-A₂)) (mT := x ^ ((4 * A₂ + 2 * (k : ℝ) + 3) / B₀)) (by positivity)
      (fun wB hw hw0 s => hexc x hxx43 N lam Y hFam hne wB hw hw0 s)
      (KM := M₁ * L ^ (-A₁)) (by positivity) (Qmax := Na * L ^ A₀)
      (fun Q _ χ hQ t ht => hMs Q χ (by rw [hNa] at hQ; exact hQ) t ht a b ha hb)
      (KN := C5 * M₂ * L * (M₂ * (L ^ C) ^ 2))
      (by
        intro g hg T₀ E hE hsub hvol
        by_cases hcd : c₂ ≤ d₂
        · have hvol' : volume.real E ≤ (M₂ : ℝ) ^ (δ ^ 2 / 600) := by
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
            (by exact_mod_cast hcd) (by exact_mod_cast hd) T₀ E hE hsub hvol' g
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
          rw [this]; nlinarith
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
    _ = 16 * c₀ * Na ^ 5 * V ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) *
          (L ^ (5 * A₀ - (E + 10 * A₀ + 1) - 1) * L ^ (3 * A₀)) := by
        rw [hGb, hXr']; field_simp
    _ ≤ 16 * c₀ * Na ^ 5 * V ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) * L ^ (-E) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [← Real.rpow_add hL0]
        exact Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
    _ ≤ (16 * c₀ * Na ^ 5 + 1) * Vmass x N k lam ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) *
          L ^ (-E) := by
        have : 0 ≤ Vmass x N k lam ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) * L ^ (-E) := by
          positivity
        rw [← hV]
        nlinarith

/- Uniform major-arc extension; only its arithmetic accuracy spends5H. -/
set_option maxHeartbeats 4000000 in
theorem prop33h_uniformN (h41 : Lem41Stmt) :
  ∀ (θ₂ ζ ι ϱ δ C E ζβ : ℝ) (k : ℕ), ParamHyp θ₂ ζ ι ϱ δ C E ζβ k →
  ∀ H : ℝ, 0 ≤ H →
  ∃ B₂ : ℝ, 2 ≤ B₂ ∧ B0par δ C E ζ ζβ ι ϱ k ≤ B₂ ∧
  ∀ B : ℝ, B₂ ≤ B → ∀ (η ψ : ℝ → ℝ), IsBump η → IsCutoff ψ →
  ∃ C' : ℝ, 0 < C' ∧ ∃ x₀ : ℝ, 3 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x →
  ∀ N : ℤ, N ≠ 0 → (N.natAbs : ℝ) ≤ Real.log x ^ H →
    (10 * (N.natAbs : ℝ)) ^ (4 / 3 : ℝ) + 4 ≤ x →
  ∀ (lam : ℕ → ℝ) (M₁ M₂ a b c₂ d₂ : ℕ) (α β : ℕ → ℂ),
    TIIData x N k lam B θ₂ δ C ζ ζβ M₁ M₂ a b c₂ d₂ α β →
    CondMStar x N (A0par C E ζ ζβ ι ϱ k)
      (A1par C E ζ ζβ ι ϱ k + 5 * H / 2) M₁ α →
  ∀ h : ℕ → ℂ, (∀ a, ‖h a‖ ≤ 1) →
  ∀ Y : ℕ, 1 ≤ Y → (AY x N k lam Y).Nonempty →
    ‖QmajY x N k lam η ψ (A0par C E ζ ζβ ι ϱ k) h
      (Finset.Ioc a b) (Finset.Ioc c₂ d₂) α β Y‖ ≤
      C' * Vmass x N k lam ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) *
        (Y : ℝ) * Real.log x ^ (-E) := by
  intro θ₂ ζ ι ϱ δ C E ζβ k hP H hH
  obtain ⟨hθ0, hθ12, hθζ, hζ1, hζ12, hι, hθι, hϱ, hδ0, hδ12, hC0, hE0, hζβ, hF0, hk, hιk⟩ := hP
  set A₀ := A0par C E ζ ζβ ι ϱ k with hA₀
  set A₁ := A1par C E ζ ζβ ι ϱ k + 5 * H / 2 with hA₁
  set A₂ := A2par C E ζ ζβ ι ϱ k + 5 * H / 2 with hA₂
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have htpos : 0 < tpar C E ζ ζβ ι ϱ k := by
    unfold tpar
    have : 0 < min 1 ((1 / 2) * ((1 / 2) * (ι * (k : ℝ) - ϱ) - Fpar C E ζ ζβ)) :=
      lt_min one_pos (by linarith)
    linarith
  have hA0 : 1 < A₀ := by rw [hA₀]; unfold A0par; linarith
  have hA1e : 2 * A₁ = (E + 5 * H) + 10 * A₀ + 1 + 2 * C + 2 := by rw [hA₁, hA₀]; unfold A1par; ring
  have hA2e : 2 * A₂ = (E + 5 * H) + 10 * A₀ + 1 + A₀ + 4 * C + 4 := by rw [hA₂, hA₀]; unfold A2par; ring
  have hA2 : 0 < A₂ := by linarith
  let Bbase := B0par δ C E ζ ζβ ι ϱ k
  let B₂ := max Bbase (max (600 * (4 * A₂ + 2 * (k : ℝ) + 3) / δ ^ 3) (A₀ + H + 2))
  have hBbase : Bbase ≤ B₂ := le_max_left _ _
  have hBtune : 600 * (4 * A₂ + 2 * (k : ℝ) + 3) / δ ^ 3 ≤ B₂ :=
    (le_max_left _ _).trans (le_max_right _ _)
  have hBshift : A₀ + H + 2 ≤ B₂ :=
    (le_max_right _ _).trans (le_max_right _ _)
  have hBbase2 : 2 ≤ Bbase := by
    have hb : 12 * (2 * (k : ℝ) * ι + E + 4 * C + 3 * A₀ + 3) ≤ Bbase := by
      dsimp only [Bbase]
      unfold B0par
      exact le_trans (le_max_left _ _) (le_max_left _ _)
    have hkι : 0 ≤ (k : ℝ) * ι := mul_nonneg (Nat.cast_nonneg _) hι.le
    linarith
  refine ⟨B₂, hBbase2.trans hBbase, hBbase, ?_⟩
  intro B₀ hB₂ η ψ hη hψ
  have hB1 : 12 * (2 * (k : ℝ) * ι + E + 4 * C + 3 * A₀ + 3) ≤ B₀ := by
    have hb : 12 * (2 * (k : ℝ) * ι + E + 4 * C + 3 * A₀ + 3) ≤ Bbase := by
      dsimp only [Bbase]
      unfold B0par
      exact le_trans (le_max_left _ _) (le_max_left _ _)
    exact hb.trans (hBbase.trans hB₂)
  have hB3 : 600 * (4 * A₂ + 2 * (k : ℝ) + 3) / δ ^ 3 ≤ B₀ := hBtune.trans hB₂
  have hkι : 0 ≤ 2 * (k : ℝ) * ι := by positivity
  have hB2 : 2 ≤ B₀ := by linarith
  have hBA : A₀ + H + 1 < B₀ := by linarith [hBshift.trans hB₂]
  have hB0pos : 0 < B₀ := by linarith
  have hexpo : (4 * A₂ + 2 * (k : ℝ) + 3) / B₀ ≤ δ ^ 3 / 600 := by
    rw [div_le_div_iff₀ hB0pos (by norm_num)]
    rw [div_le_iff₀ (by positivity)] at hB3
    linarith
  -- the inputs
  obtain ⟨Cρ, hCρ, h41'⟩ := h41 ψ rhoF hψ isRho_rhoF
  obtain ⟨C31, hC31, hdiv⟩ := divisor_moment
  obtain ⟨C5, hC5, h45⟩ := Conjectures.Goldbach.KcShiftLem45LargeSieveSmallMeasure
  obtain ⟨x45, _, h45x⟩ := h45 δ hδ0 hδ12
  obtain ⟨x43, hx43, hexc⟩ := exc_bound θ₂ B₀ A₂ hθ0 hθ12 hB2 k hk hA2
  set Kbig := 4 * A₀ + 4 * C + 3 + ((E + 5 * H) + 10 * A₀ + 1) + 1 with hKbig
  obtain ⟨x₁, hx₁, hpl1⟩ := polylog_le Kbig 1 (by positivity) one_pos
  obtain ⟨x₂, hx₂, hpl2⟩ := polylog_le A₀ 3 (by linarith) (by norm_num)
  set c₀ : ℝ := 3 * Real.pi * Cρ * (11910144 * C31 + 16 * C5) with hc₀
  have hc₀0 : 0 ≤ c₀ := by positivity
  refine ⟨16 * c₀ + 1, by positivity,
    max (max (max x₁ x₂) (max x45 x43)) (Real.exp 2),
    le_trans hx₁ (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _))), ?_⟩
  intro x hx N hN hNpower hx10 lam M₁ M₂ a b c₂ d₂ α β hD hMs h hh Y hY hne
  simp only [max_le_iff] at hx
  obtain ⟨⟨⟨hxx₁, hxx₂⟩, hxx45, hxx43⟩, hxe⟩ := hx
  set Na : ℝ := (N.natAbs : ℝ) with hNa
  have hNa1 : 1 ≤ Na := by
    rw [hNa]; exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr hN)
  obtain ⟨hFam, hRan, hCo⟩ := hD
  obtain ⟨hM₁x, hM₂x, hXlow, hXx, ha, hb, hc, hd⟩ := hRan
  have hx4 : 4 ≤ x := by
    have : 0 ≤ (10 * Na) ^ ((4 : ℝ) / 3) := by positivity
    linarith
  have hx0 : 0 < x := by linarith
  set L := Real.log x with hL
  have hL2 : 2 ≤ L := by rw [hL, Real.le_log_iff_exp_le hx0]; exact hxe
  have hL1 : 1 ≤ L := by linarith
  have hNaH : Na ≤ L ^ H := by simpa only [hNa, hL] using hNpower
  have hL0 : 0 < L := by linarith
  have hlogL : 0 < Real.log L := Real.log_pos (by linarith)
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
    have h2 : Na * L ^ A₀ ≤ L ^ H * L ^ A₀ :=
      mul_le_mul_of_nonneg_right hNaH (Real.rpow_nonneg hL0.le _)
    have h3 : L ^ H * L ^ A₀ = L ^ (A₀ + H) := by
      rw [← Real.rpow_add hL0]
      congr 1
      ring
    have h4 : L ^ (A₀ + H) < L ^ B₀ :=
      Real.rpow_lt_rpow_of_exponent_lt (by linarith) (by linarith)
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
  have hΞ10 : 10 ≤ Xr / Na := by
    rw [le_div_iff₀ (by linarith)]
    have h1 : 10 * Na ≤ x ^ ((3 : ℝ) / 4) := by
      have h2 : ((10 * Na) ^ ((4 : ℝ) / 3)) ^ ((3 : ℝ) / 4) ≤ x ^ ((3 : ℝ) / 4) :=
        Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
      rwa [← Real.rpow_mul (by positivity), show (4 : ℝ) / 3 * (3 / 4) = 1 by norm_num,
        Real.rpow_one] at h2
    rw [hXr']; linarith
  have hΞ1 : 1 ≤ Xr / Na := by linarith
  -- the kernel
  set Gb : ℝ := c₀ * V ^ 2 * (Y : ℝ) ^ 2 * Xr * L ^ (5 * A₀ - (E + 10 * A₀ + 1) - 1)
    with hGb
  have hLA1 : 1 ≤ L ^ A₀ := Real.one_le_rpow hL1 (by linarith)
  have hpoint : ∀ θ ∈ majorArcs L A₀ Y,
      ‖Gθ x N k lam η ψ h (Ioc a b) (Ioc c₂ d₂) α β Y θ‖ ≤ Gb := by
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
    have hth := theta_bound x (by linarith) hN k lam η ψ hη h hh hM₁1 hM₂1 ha hb hc hd α β
      (K := L ^ C) (by positivity) hCo.1 hCo.2.1 (by omega)
      (CB := 4 * Y * V) (by positivity)
      (fun wB hw τ => norm_Bs_le hpos hsep Y wB hw τ)
      (ρ := V * Y * L ^ (-A₂)) (mT := x ^ ((4 * A₂ + 2 * (k : ℝ) + 3) / B₀)) (by positivity)
      (fun wB hw hw0 s => hexc x hxx43 N lam Y hFam hne wB hw hw0 s)
      (KM := M₁ * L ^ (-A₁)) (by positivity) (Qmax := Na * L ^ A₀)
      (fun Q _ χ hQ t ht => hMs Q χ (by rw [hNa] at hQ; exact hQ) t ht a b ha hb)
      (KN := C5 * M₂ * L * (M₂ * (L ^ C) ^ 2))
      (by
        intro g hg T₀ E hE hsub hvol
        by_cases hcd : c₂ ≤ d₂
        · have hvol' : volume.real E ≤ (M₂ : ℝ) ^ (δ ^ 2 / 600) := by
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
            (by exact_mod_cast hcd) (by exact_mod_cast hd) T₀ E hE hsub hvol' g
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
    have harith := KcCor82Uniform.arith_point_uniform (H := H) (L := L) (x := x) (V := V) (Y := (Y : ℝ)) (Xr := Xr)
      (M₁ := (M₁ : ℝ)) (M₂ := (M₂ : ℝ)) (Na := Na) (Λ := Λ) (C := C) (A₀ := A₀) (A₁ := A₁)
      (A₂ := A₂) (E := E) (C31 := C31) (C5 := C5) (Cρ := Cρ)
      (q4 := ((N.natAbs * q : ℕ) : ℝ) ^ 4) (U := ((4 * M₁ * M₂ : ℕ) : ℝ))
      (S := (L ^ C) ^ 4 * (C31 * ((4 * M₁ * M₂ : ℕ) : ℝ) *
        Real.log ((4 * M₁ * M₂ : ℕ) : ℝ) ^ 3))
      hL1 (by linarith) hV0 (by linarith) hM₁r hM₂r hXr' hXrx hNa1 hNaH hΛ1 hΛ3 (by linarith)
      hC0.le hC31.le hC5.le hCρ.le hA1e hA2e
      (by have := hpl1 x hxx₁; linarith)
      (by rw [hXr]; push_cast; ring)
      (by
        have hU4 : (0 : ℝ) < ((4 * M₁ * M₂ : ℕ) : ℝ) := by
          exact_mod_cast Nat.pos_of_ne_zero (by positivity)
        have hUx : ((4 * M₁ * M₂ : ℕ) : ℝ) ≤ x ^ 2 := by
          have : ((4 * M₁ * M₂ : ℕ) : ℝ) = 4 * Xr := by rw [hXr]; push_cast; ring
          rw [this]; nlinarith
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
          (L ^ (5 * A₀ - (E + 10 * A₀ + 1) - 1) * L ^ (3 * A₀)) := by
        rw [hGb, hXr']; field_simp
    _ ≤ 16 * c₀ * V ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) * L ^ (-E) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [← Real.rpow_add hL0]
        exact Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
    _ ≤ (16 * c₀ + 1) * Vmass x N k lam ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) *
          L ^ (-E) := by
        have : 0 ≤ Vmass x N k lam ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) * L ^ (-E) := by
          positivity
        rw [← hV]
        nlinarith

end KcShiftTII.HB

end
end SourcePart001

