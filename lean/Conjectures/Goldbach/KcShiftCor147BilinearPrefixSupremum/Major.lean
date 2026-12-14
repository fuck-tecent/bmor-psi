import Mathlib
import Conjectures.Goldbach.KcShiftCor147BilinearPrefixSupremum.Defs
import Conjectures.Goldbach.KcShiftProp148WeightedCountSizeX.Major.Prop33X

/-!
# Generalized-δ Major-Arc Bound (`Prop33XdStmt`)

Adapts `KcShift148.Major.prop33X` from fixed `δ = 1 / 20` to arbitrary `0 < δ ≤ 39 / 100`,
importing all public Fourier/mean-value/side-bound infrastructure from
`KcShiftProp148WeightedCountSizeX.Major.Prop33X`.
-/

noncomputable section

open scoped BigOperators
open Finset Complex MeasureTheory

namespace KcShiftCor147

open KcShiftTII KcShiftTII.HB KcShift148 KcShift148.Major

private def rhoFXd (w : ℝ) : ℝ :=
  Real.smoothTransition (2 * w - 1) * Real.smoothTransition ((32 - w) / 16)

private lemma isRho_rhoFXd : IsRho rhoFXd := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold rhoFXd
    exact (Real.smoothTransition.contDiff.comp (by fun_prop)).mul
      (Real.smoothTransition.contDiff.comp (by fun_prop))
  · intro w
    unfold rhoFXd
    exact ⟨mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _),
      (mul_le_mul (Real.smoothTransition.le_one _) (Real.smoothTransition.le_one _)
        (Real.smoothTransition.nonneg _) zero_le_one).trans_eq (mul_one _)⟩
  · intro w h1 h2
    unfold rhoFXd
    rw [Real.smoothTransition.one_of_one_le (by linarith),
      Real.smoothTransition.one_of_one_le (by rw [le_div_iff₀ (by norm_num)]; linarith), mul_one]
  · intro w h
    unfold rhoFXd
    rcases h with h | h
    · rw [Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul]
    · rw [Real.smoothTransition.zero_of_nonpos (x := (32 - w) / 16) (by linarith), mul_zero]

private lemma rhoFXd_one {w : ℝ} (h1 : 1 ≤ w) (h2 : w ≤ 16) : rhoFXd w = 1 :=
  isRho_rhoFXd.2.2.1 w h1 h2

private lemma polylog_leXd (K c : ℝ) (hK : 0 ≤ K) (hc : 0 < c) :
    ∃ x₀ : ℝ, 3 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x → c * Real.log x ^ K ≤ x := by
  set L₀ := max (max (16 * K ^ 2) (2 * |Real.log c|)) 1 with hL₀
  refine ⟨max 3 (Real.exp L₀), le_max_left _ _, fun x hx => ?_⟩
  have hxpos : 0 < x := by linarith [le_max_left 3 (Real.exp L₀)]
  set L := Real.log x with hL
  have hLL₀ : L₀ ≤ L := by
    rw [hL, Real.le_log_iff_exp_le hxpos]; exact le_trans (le_max_right _ _) hx
  have hL1 : 1 ≤ L := le_trans (le_max_right _ _) hLL₀
  have hLpos : 0 < L := by linarith
  have hsq : 0 < Real.sqrt L := Real.sqrt_pos.mpr hLpos
  have hlogL : Real.log L ≤ 2 * Real.sqrt L := by
    have h1 := Real.log_le_sub_one_of_pos hsq
    rw [Real.log_sqrt hLpos.le] at h1
    linarith
  have h4K : 4 * K ≤ Real.sqrt L := by
    have : Real.sqrt (16 * K ^ 2) ≤ Real.sqrt L :=
      Real.sqrt_le_sqrt (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hLL₀)
    rwa [show (16 : ℝ) * K ^ 2 = (4 * K) ^ 2 by ring, Real.sqrt_sq (by positivity)] at this
  have hKL : K * Real.log L ≤ L / 2 := by
    have hss : Real.sqrt L * Real.sqrt L = L := Real.mul_self_sqrt hLpos.le
    calc K * Real.log L ≤ K * (2 * Real.sqrt L) := mul_le_mul_of_nonneg_left hlogL hK
      _ = (4 * K) * Real.sqrt L / 2 := by ring
      _ ≤ Real.sqrt L * Real.sqrt L / 2 := by gcongr
      _ = L / 2 := by rw [hss]
  have hc' : Real.log c ≤ L / 2 := by
    have := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hLL₀
    have := le_abs_self (Real.log c)
    linarith
  calc c * L ^ K = Real.exp (Real.log c + K * Real.log L) := by
        rw [Real.exp_add, Real.exp_log hc, Real.rpow_def_of_pos hLpos, mul_comm K]
    _ ≤ Real.exp L := Real.exp_le_exp.mpr (by linarith)
    _ = x := Real.exp_log hxpos

private lemma vol_majorXd (L A₀ : ℝ) (Y : ℕ) (hY : 1 ≤ Y) (hL : 1 ≤ L) (hA₀ : 0 < A₀) :
    volume (majorArcs L A₀ Y) ≤ ENNReal.ofReal (16 * L ^ (3 * A₀) / (Y : ℝ)) := by
  have hLA : 1 ≤ L ^ A₀ := Real.one_le_rpow hL hA₀.le
  have hYpos : (0 : ℝ) < Y := by exact_mod_cast hY
  have hδ : 0 ≤ 2 * L ^ A₀ / (Y : ℝ) := by positivity
  have h := (KcThm26.MinRed.major_arc_measurable_and_vol ⌊L ^ A₀⌋₊ (2 * L ^ A₀ / (Y : ℝ)) hδ).2.2
  refine le_trans h (ENNReal.ofReal_le_ofReal ?_)
  have hQ : (⌊L ^ A₀⌋₊ : ℝ) ≤ L ^ A₀ := Nat.floor_le (by positivity)
  have h3 : L ^ (3 * A₀) = L ^ A₀ * L ^ A₀ * L ^ A₀ := by
    rw [← Real.rpow_add (by linarith), ← Real.rpow_add (by linarith)]; ring_nf
  rw [h3]
  have hle : (⌊L ^ A₀⌋₊ : ℝ) * (3 * (⌊L ^ A₀⌋₊ : ℝ) + 1) ≤ L ^ A₀ * (4 * L ^ A₀) :=
    mul_le_mul hQ (by linarith) (by positivity) (by positivity)
  calc (⌊L ^ A₀⌋₊ : ℝ) * (3 * (⌊L ^ A₀⌋₊ : ℝ) + 1) * (2 * (2 * L ^ A₀ / (Y : ℝ)))
      ≤ L ^ A₀ * (4 * L ^ A₀) * (2 * (2 * L ^ A₀ / (Y : ℝ))) :=
        mul_le_mul_of_nonneg_right hle (by positivity)
    _ = 16 * (L ^ A₀ * L ^ A₀ * L ^ A₀) / (Y : ℝ) := by ring

private lemma wt_zero_eqXd {T : ℝ} (hT : 0 < T) (s : ℝ) : wt T 0 s = ((1 + |s| / T) ^ 4)⁻¹ := by
  unfold wt
  rw [sub_zero, Real.rpow_neg (by positivity), show ((4 : ℝ)) = ((4 : ℕ) : ℝ) by norm_num,
    Real.rpow_natCast]

private lemma prop33Xd_pointwise
    {θ₂ ζ ζβ C E A₀ A₁ D₁ B₀ Ktail Cρ C31 x : ℝ} {k M₁ M₂ a b c₂ d₂ Y : ℕ} {N : ℤ}
    {η ψ : ℝ → ℝ} {lam : ℕ → ℝ} {α β h : ℕ → ℂ}
    (hC0 : 0 < C) (hE0 : 0 < E) (hA0_gt1 : 1 < A₀) (hB0_pos : 0 < B₀)
    (hA1e : 2 * A₁ = E + 9 * A₀ + 1 + 2 * C + 2)
    (hD1e : 2 * D₁ = E + 9 * A₀ + 1 + 2 * A₀ + 4 * C + 3)
    (hKt : Ktail = E + 10 * A₀ + 4 * C + 20)
    (hexpo143 : (8 * D₁ + 4 * (k : ℝ) + 5) / B₀ ≤ 1 / 1000)
    (hCρ : 0 < Cρ) (hC31 : 0 < C31)
    (h41' : ∀ Ξ : ℝ, 10 ≤ |Ξ| → ∀ lamv : ℝ, ∃ F : ℝ × ℝ → ℂ,
      Continuous F ∧ Integrable F volume ∧
      (∀ w w' : ℝ, 0 < w → 0 < w' →
        ((ψ (Ξ * (w - w')) * rhoFXd w * rhoFXd w' : ℝ) : ℂ) * ee (lamv * Ξ * (w - w')) =
          ∫ p : ℝ × ℝ, F p * ((w : ℝ) : ℂ) ^ (Complex.I * (p.1 : ℂ)) *
            ((w' : ℝ) : ℂ) ^ (Complex.I * (p.2 : ℂ))) ∧
      (∀ τ₁ τ₂ : ℝ, ‖F (τ₁, τ₂)‖ ≤
        Cρ / |Ξ| * ((1 + |τ₁ + τ₂| / (1 + |lamv|)) ^ 4)⁻¹ *
          ((1 + |τ₁ - τ₂| / ((1 + |lamv|) * |Ξ|)) ^ 4)⁻¹))
    (hdiv : ∀ y : ℝ, 3 ≤ y → ∑ u ∈ Finset.Icc 1 ⌊y⌋₊, ((u.divisors.card : ℝ) ^ 2) ≤
      C31 * y * Real.log y ^ 3)
    (hη : IsBump η) (hN : N ≠ 0) (hx10 : 10 ≤ x)
    (hpl1x : 1 * Real.log x ^ (E + 9 * A₀ + 4 * C + 3) ≤ x)
    (hpl2x : 3 * Real.log x ^ A₀ ≤ x)
    (hpl3x : 5 * Real.log x ^ (2 * A₀ + Ktail) ≤ x ^ (1 / 1000 : ℝ))
    (hpl4x : 3 * Real.log x ^ (A₀ + Ktail) ≤ x)
    (hFam : Family x k lam B₀ θ₂) (hCo : CoeffsX x N C ζ ζβ a b c₂ d₂ α β)
    (hM₁1 : 1 ≤ M₁) (hM₂1 : 1 ≤ M₂) (hM₂x : x ^ (39 / 100 : ℝ) ≤ (M₂ : ℝ))
    (hXx : (M₁ : ℝ) * (M₂ : ℝ) ≤ x) (hNX : (N.natAbs : ℝ) ≤ (M₁ : ℝ) * (M₂ : ℝ) / 250)
    (ha : M₁ ≤ a) (hb : b ≤ 2 * M₁) (hc : M₂ ≤ c₂) (hd : d₂ ≤ 2 * M₂)
    (hMs : CondMSharpX x N A₀ A₁ M₁ α) (hh : ∀ a', ‖h a'‖ ≤ 1)
    (hY : 1 ≤ Y)
    (hlamζ : Real.exp (lam 1) ≤ Real.exp (Real.log x ^ ζ))
    (hLA_lt_exp : Real.log x ^ A₀ < Real.exp (lam 1))
    (h142x : ∀ (Q₁ : ℕ), 0 < Q₁ → ∀ D : ℝ, 1 ≤ D → (Q₁ : ℝ) * (D + 2) ≤ x ^ (1 + 1 / 1000 : ℝ) →
      ∀ N₂ : ℝ, x ^ (39 / 100 : ℝ) ≤ N₂ → N₂ ≤ x → ∀ a₂ b₂ : ℝ, N₂ ≤ a₂ → a₂ ≤ b₂ → b₂ ≤ 2 * N₂ →
      ∀ (T₀ : ℝ) (Eset : DirichletCharacter ℂ Q₁ → Set ℝ),
        (∀ χ, MeasurableSet (Eset χ)) → (∀ χ, Eset χ ⊆ Set.Icc T₀ (T₀ + D)) →
        ∑ χ : DirichletCharacter ℂ Q₁, volume.real (Eset χ) ≤ x ^ (1 / 1000 : ℝ) →
      ∀ g₀ : ℕ → ℂ,
        ∑ χ : DirichletCharacter ℂ Q₁, ∫ t in Eset χ,
          ‖∑ n ∈ Finset.Ioc (Nat.floor a₂) (Nat.floor b₂),
            g₀ n * χ (n : ZMod Q₁) * ((n : ℂ) ^ (Complex.I * (t : ℂ)))‖ ^ 2 ≤
          15 * N₂ * Real.log x * ∑ n ∈ Finset.Ioc (Nat.floor a₂) (Nat.floor b₂), ‖g₀ n‖ ^ 2)
    (h143x : ∀ (wB0 : ℕ → ℂ), (∀ b', ‖wB0 b'‖ ≤ 1) → (∀ b', ¬ (Y ≤ b' ∧ b' ≤ 4 * Y) → wB0 b' = 0) →
      ∀ (Q₁ : ℕ), 0 < Q₁ → (Q₁ : ℝ) ≤ x ^ 2 → ∀ (T₀ D : ℝ), 0 < D → D ≤ 4 * x ^ 2 →
      ∑ χ : DirichletCharacter ℂ Q₁,
        volume.real {t ∈ Set.Icc T₀ (T₀ + D) |
          VmassX x N k lam * (Y : ℝ) * Real.log x ^ (-D₁) <
            ‖∑ b' ∈ AYX x N k lam Y, wB0 b' * χ (b' : ZMod Q₁) *
              ((b' : ℂ) ^ (Complex.I * (t : ℂ)))‖} ≤
        x ^ ((8 * D₁ + 4 * (k : ℝ) + 5) / B₀)) :
    ∀ θ ∈ majorArcs (Real.log x) A₀ Y,
      ‖GθX x N k lam η ψ h (Finset.Ioc a b) (Finset.Ioc c₂ d₂) α β Y θ‖ ≤
        (3 * Real.pi * Cρ * (12000000 * C31 + 5760)) *
          VmassX x N k lam ^ 2 * (Y : ℝ) ^ 2 * ((M₁ * M₂ : ℕ) : ℝ) *
          Real.log x ^ (-(E + 3 * A₀)) := by
  intro θ hθ
  set L := Real.log x with hL
  have hx3 : 3 ≤ x := by linarith
  have hx0 : 0 < x := by linarith
  have hL1gt : 1 < L := by
    have : Real.exp 1 < x := lt_of_lt_of_le Real.exp_one_lt_d9 (by linarith)
    exact (Real.lt_log_iff_exp_lt hx0).mpr this
  have hL1 : 1 ≤ L := hL1gt.le
  have hL0 : 0 < L := by linarith
  have hM₁r : (1 : ℝ) ≤ (M₁ : ℝ) := by exact_mod_cast hM₁1
  have hM₂r : (1 : ℝ) ≤ (M₂ : ℝ) := by exact_mod_cast hM₂1
  set Xr : ℝ := ((M₁ * M₂ : ℕ) : ℝ) with hXr
  have hXr' : Xr = (M₁ : ℝ) * (M₂ : ℝ) := by rw [hXr]; push_cast; ring
  have hXrx : Xr ≤ x := by rw [hXr']; exact hXx
  set Na : ℝ := (N.natAbs : ℝ) with hNa
  have hNpos : 0 < N.natAbs := Int.natAbs_pos.mpr hN
  have hNa1 : 1 ≤ Na := by rw [hNa]; exact_mod_cast hNpos
  have hNaX : Na ≤ Xr / 250 := by rw [hNa, hXr']; exact hNX
  have hNax : Na ≤ x := by linarith
  have hΞa : Xr / Na = |Xr / (N : ℝ)| := by
    rw [abs_div, abs_of_pos (by rw [hXr']; positivity), hNa, Nat.cast_natAbs, Int.cast_abs]
  have hΞ10 : 10 ≤ Xr / Na := by rw [le_div_iff₀ (by linarith)]; linarith
  set V := VmassX x N k lam with hV
  have hV0 : 0 ≤ V := by
    unfold V VmassX
    exact Finset.prod_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity
  have hLA1 : 1 ≤ L ^ A₀ := Real.one_le_rpow hL1 (by linarith)
  obtain ⟨_, _, q, hqI, j, _, _, hθj⟩ := hθ
  obtain ⟨hq1, hqL⟩ := Finset.mem_Icc.mp hqI
  have hq : 0 < q := hq1
  have hqLr : (q : ℝ) ≤ L ^ A₀ := le_trans (by exact_mod_cast hqL) (Nat.floor_le (by positivity))
  set lamv := (θ - (j : ℝ) / q) * Y with hlamv
  have hlamv_le : |lamv| ≤ 2 * L ^ A₀ := by
    rw [hlamv, abs_mul, abs_of_pos (by exact_mod_cast hY : (0 : ℝ) < (Y : ℝ))]
    calc |θ - (j : ℝ) / q| * (Y : ℝ) ≤ (2 * L ^ A₀ / (Y : ℝ)) * (Y : ℝ) :=
          mul_le_mul_of_nonneg_right hθj (by positivity)
      _ = 2 * L ^ A₀ := by field_simp
  set Λ := 1 + |lamv| with hΛ
  have hΛ1 : 1 ≤ Λ := by rw [hΛ]; linarith [abs_nonneg lamv]
  have hΛ3 : Λ ≤ 3 * L ^ A₀ := by rw [hΛ]; linarith
  obtain ⟨F, hFc, hFi, hrep41, hFb41⟩ := h41' (Xr / (N : ℝ)) (by rw [← hΞa]; exact hΞ10) lamv
  have hrep : ∀ w w' : ℝ, 1 ≤ w → w ≤ 16 → 1 ≤ w' → w' ≤ 16 →
      Kf ψ (Xr / N) lamv w w' =
        ∫ p : ℝ × ℝ, F p * ((w : ℝ) : ℂ) ^ (Complex.I * (p.1 : ℂ)) *
          ((w' : ℝ) : ℂ) ^ (Complex.I * (p.2 : ℂ)) := by
    intro w w' h1 h2 h3 h4
    have := hrep41 w w' (by linarith) (by linarith)
    rw [rhoFXd_one h1 h2, rhoFXd_one h3 h4, mul_one, mul_one] at this
    unfold Kf; rw [this]
  have hFb : ∀ τ₁ τ₂ : ℝ, ‖F (τ₁, τ₂)‖ ≤
      Cρ / (Xr / Na) * wt Λ 0 (τ₁ + τ₂) * wt (Λ * (Xr / Na)) 0 (τ₁ - τ₂) := by
    intro τ₁ τ₂
    rw [wt_zero_eqXd (by linarith), wt_zero_eqXd (by positivity), hΞa, hΛ]
    exact hFb41 τ₁ τ₂
  set T := Λ * (Xr / Na) / 2 with hT
  set H := T * L ^ Ktail with hH
  have hTpos : 0 < T := by rw [hT]; positivity
  have hKt_nn : 0 ≤ Ktail := by rw [hKt]; linarith
  have hTH : T ≤ H := le_mul_of_one_le_right hTpos.le (Real.one_le_rpow hL1 hKt_nn)
  have hH_le_x2 : H ≤ x ^ 2 := by
    have h1 : Xr / Na ≤ x := (div_le_self (by rw [hXr']; positivity) hNa1).trans hXrx
    have h2 : Λ * L ^ Ktail ≤ x := by
      calc Λ * L ^ Ktail ≤ (3 * L ^ A₀) * L ^ Ktail :=
            mul_le_mul_of_nonneg_right hΛ3 (Real.rpow_nonneg hL0.le _)
        _ = 3 * L ^ (A₀ + Ktail) := by rw [mul_assoc, ← Real.rpow_add hL0]
        _ ≤ x := hpl4x
    have h3 : T * L ^ Ktail = (Λ * L ^ Ktail) * (Xr / Na) / 2 := by rw [hT]; ring
    rw [hH, h3]
    nlinarith only [mul_le_mul h2 h1 (by positivity) hx0.le]
  have hHx3 : x / 2 + H ≤ x ^ 3 := by nlinarith only [hx10, hH_le_x2]
  have hD_ge1 : 1 ≤ 2 * H := by
    have hT5 : 5 ≤ T := by rw [hT]; nlinarith only [hΛ1, hΞ10]
    linarith only [hTH, hT5]
  have hD_le4x2 : 2 * H ≤ 4 * x ^ 2 := by nlinarith only [hH_le_x2, sq_nonneg x]
  set qN := qPartN N q with hqN
  set Q₁ := Qmod N qN with hQ₁
  have hqN_le : (qN : ℝ) ≤ (q : ℝ) := by exact_mod_cast qPartN_le N hq
  have hQ₁_le_Q : (Q₁ : ℝ) ≤ Na * L ^ A₀ := by
    rw [hQ₁, Qmod, Nat.cast_mul, ← hNa]
    exact mul_le_mul_of_nonneg_left (hqN_le.trans hqLr) (by positivity)
  have hQ₁_le_x2 : (Q₁ : ℝ) ≤ x ^ 2 := by
    have h1 : Na * L ^ A₀ ≤ x * x :=
      mul_le_mul hNax (by linarith only [hpl2x, hΛ3, hΛ1]) (by positivity) hx0.le
    nlinarith only [hQ₁_le_Q, h1]
  have hQ₁D : (Q₁ : ℝ) * (2 * H + 2) ≤ x ^ (1 + 1 / 1000 : ℝ) := by
    have h1 : (Q₁ : ℝ) * (2 * H) ≤ 3 * L ^ (2 * A₀ + Ktail) * x := by
      have hQNa : (Q₁ : ℝ) = Na * (qN : ℝ) := by rw [hQ₁, Qmod, Nat.cast_mul, hNa]
      have h2H : 2 * H = Λ * (Xr / Na) * L ^ Ktail := by rw [hH, hT]; ring
      rw [hQNa, h2H]
      have hcancel : Na * (qN : ℝ) * (Λ * (Xr / Na) * L ^ Ktail) =
          ((qN : ℝ) * Λ * L ^ Ktail) * Xr := by field_simp [show Na ≠ 0 by linarith]
      rw [hcancel]
      have hfac : (qN : ℝ) * Λ * L ^ Ktail ≤ 3 * L ^ (2 * A₀ + Ktail) := by
        calc (qN : ℝ) * Λ * L ^ Ktail
            ≤ L ^ A₀ * (3 * L ^ A₀) * L ^ Ktail := by gcongr; exact hqN_le.trans hqLr
          _ = 3 * (L ^ A₀ * L ^ A₀ * L ^ Ktail) := by ring
          _ = 3 * L ^ (2 * A₀ + Ktail) := by
              rw [← Real.rpow_add hL0, ← Real.rpow_add hL0]; congr 2; ring
      exact mul_le_mul hfac hXrx (by rw [hXr']; positivity) (by positivity)
    have h2 : (Q₁ : ℝ) * 2 ≤ 2 * L ^ (2 * A₀ + Ktail) * x := by
      have hLA_le : L ^ A₀ ≤ L ^ (2 * A₀ + Ktail) :=
        Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
      calc (Q₁ : ℝ) * 2 ≤ (Na * L ^ A₀) * 2 := by linarith
        _ ≤ (x * L ^ (2 * A₀ + Ktail)) * 2 := by gcongr
        _ = 2 * L ^ (2 * A₀ + Ktail) * x := by ring
    calc (Q₁ : ℝ) * (2 * H + 2) = (Q₁ : ℝ) * (2 * H) + (Q₁ : ℝ) * 2 := by ring
      _ ≤ 5 * L ^ (2 * A₀ + Ktail) * x := by linarith
      _ ≤ x ^ (1 / 1000 : ℝ) * x := mul_le_mul_of_nonneg_right hpl3x hx0.le
      _ = x ^ (1 + 1 / 1000 : ℝ) := by rw [Real.rpow_add hx0, Real.rpow_one, mul_comm]
  have hth := theta_boundX hx3 hN hFam hB0_pos hL1gt η ψ hη h hh hM₁1 hM₂1 ha hb hc hd α β
    (K := L ^ C) (by positivity) hCo.1 hCo.2.1 hY
    (fun m hm => by by_contra hnc; exact hm (hCo.2.2.1 m (fun h => hnc h.2.2.2)))
    (fun n hn => by by_contra hnc; exact hn (hCo.2.2.2 n (fun h => hnc h.2.2.1)))
    hq j θ
    (fun b' hb' => AYX_coprime_Qmod hFam hB0_pos hL1gt hb' hq (lt_of_le_of_lt hqLr hLA_lt_exp))
    (fun m hm => by
      have hm' : a < m ∧ m ≤ b ∧ (m = 1 ∨ Real.exp (L ^ ζ) < (m.minFac : ℝ)) ∧
          Nat.Coprime m N.natAbs := by
        by_contra hnot; exact hm (hCo.2.2.1 m hnot)
      apply Nat.Coprime.mul_right hm'.2.2.2
      rcases hm'.2.2.1 with rfl | hmin
      · exact Nat.coprime_one_left _
      · apply Nat.coprime_of_dvd
        intro p hp hpm hpq
        have e1 : m.minFac ≤ p := Nat.minFac_le_of_dvd hp.two_le hpm
        have e2 : p ≤ q := Nat.le_of_dvd hq hpq
        have e3 : ((m.minFac : ℕ) : ℝ) ≤ (q : ℝ) := by exact_mod_cast e1.trans e2
        linarith [hlamζ, hLA_lt_exp])
    F hFc hFi hCρ.le hrep (Λ := Λ) (Ξa := Xr / Na) (H := H)
    (ρ := V * (Y : ℝ) * L ^ (-D₁)) (mT := x ^ ((8 * D₁ + 4 * (k : ℝ) + 5) / B₀))
    (KM := (M₁ : ℝ) * L ^ (-A₁)) (KN := 15 * (M₂ : ℝ) * L * ((M₂ : ℝ) * (L ^ C) ^ 2))
    (C31 := C31) rfl hΞa (by linarith) (by linarith) hFb hTH hHx3
    (by positivity) (by positivity) (by positivity) hC31 hdiv
    (fun ξ t ht =>
      letI : NeZero (Qmod N q) := ⟨(Qmod_pos hN hq).ne'⟩
      hMs (Qmod N q) ξ ⟨q, hq1, hqLr, rfl⟩ t ht a b ha hb)
    (fun wB0 hwB0 hsupp s => by
      have h1 := h143x wB0 hwB0 hsupp Q₁ (Qmod_pos hN (qPartN_pos N hq)) hQ₁_le_x2
        (s / 2 - H) (2 * H) (by positivity) hD_le4x2
      have hIcc : s / 2 - H + 2 * H = s / 2 + H := by ring
      rwa [hIcc] at h1)
    (fun g₀ hg₀ T₀ Eset hEm hEs hEv => by
      by_cases hcd : c₂ ≤ d₂
      · have hvol' : ∑ χ : DirichletCharacter ℂ Q₁, volume.real (Eset χ) ≤ x ^ (1 / 1000 : ℝ) :=
          hEv.trans (Real.rpow_le_rpow_of_exponent_le (by linarith) hexpo143)
        have hM2x : (M₂ : ℝ) ≤ x :=
          le_trans (le_mul_of_one_le_left (by positivity) hM₁r) hXx
        have hls := h142x Q₁ (Qmod_pos hN (qPartN_pos N hq)) (2 * H) hD_ge1 hQ₁D
          (M₂ : ℝ) hM₂x hM2x (c₂ : ℝ) (d₂ : ℝ) (by exact_mod_cast hc) (by exact_mod_cast hcd)
          (by exact_mod_cast hd) T₀ Eset hEm hEs hvol' g₀
        simp only [Nat.floor_natCast] at hls
        refine hls.trans ?_
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        calc ∑ n ∈ Finset.Ioc c₂ d₂, ‖g₀ n‖ ^ 2 ≤ ∑ _n ∈ Finset.Ioc c₂ d₂, (L ^ C) ^ 2 :=
              Finset.sum_le_sum fun n _ => pow_le_pow_left₀ (norm_nonneg _) (hg₀ n) 2
          _ = ((d₂ - c₂ : ℕ) : ℝ) * (L ^ C) ^ 2 := by
              rw [Finset.sum_const, Nat.card_Ioc, nsmul_eq_mul]
          _ ≤ (M₂ : ℝ) * (L ^ C) ^ 2 := by
              refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              exact_mod_cast (by omega : d₂ - c₂ ≤ M₂)
      · have hemp : Finset.Ioc c₂ d₂ = ∅ := Finset.Ioc_eq_empty (by omega)
        simp only [hemp, Finset.sum_empty, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
          not_false_eq_true, zero_pow, integral_zero, Finset.sum_const_zero]
        positivity)
  refine hth.trans ?_
  have hφQ₁_pos : (0 : ℝ) < (Q₁.totient : ℝ) :=
    Nat.cast_pos.mpr (Nat.totient_pos.mpr (Qmod_pos hN (qPartN_pos N hq)))
  have hNaφ : Na / (Q₁.totient : ℝ) ≤ 24 * L := by
    have hdvd : N.natAbs.totient ∣ Q₁.totient :=
      Nat.totient_dvd_of_dvd (dvd_mul_right N.natAbs qN)
    have hle : (N.natAbs.totient : ℝ) ≤ (Q₁.totient : ℝ) :=
      Nat.cast_le.mpr (Nat.le_of_dvd (Nat.totient_pos.mpr (Qmod_pos hN (qPartN_pos N hq))) hdvd)
    have hNφ_pos : (0 : ℝ) < (N.natAbs.totient : ℝ) :=
      Nat.cast_pos.mpr (Nat.totient_pos.mpr hNpos)
    calc Na / (Q₁.totient : ℝ) ≤ Na / (N.natAbs.totient : ℝ) :=
          div_le_div_of_nonneg_left (by positivity) hNφ_pos hle
      _ ≤ 24 * L := nat_div_totient_le_24_log hx3 hNpos hNax
  have hQ₁_ge_Na : Na ≤ (Q₁ : ℝ) := by
    rw [hNa, hQ₁, Qmod]
    exact_mod_cast Nat.le_mul_of_pos_right N.natAbs (qPartN_pos N hq)
  have hTU_le : T + ((4 * M₁ * M₂ : ℕ) : ℝ) / Na ≤ 6 * L ^ A₀ * (Xr / Na) := by
    have hUeq : ((4 * M₁ * M₂ : ℕ) : ℝ) = 4 * Xr := by rw [hXr]; push_cast; ring
    rw [hUeq, hT]
    have h1 : Λ * (Xr / Na) / 2 ≤ 3 / 2 * L ^ A₀ * (Xr / Na) := by
      have := mul_le_mul_of_nonneg_right hΛ3 (by positivity : 0 ≤ Xr / Na)
      linarith
    have h2 : 4 * Xr / Na ≤ 4 * L ^ A₀ * (Xr / Na) := by
      have := mul_le_mul_of_nonneg_right hLA1 (by positivity : 0 ≤ Xr / Na)
      linarith [show 4 * Xr / Na = 4 * (Xr / Na) by ring]
    linarith
  have hlogU : Real.log ((4 * M₁ * M₂ : ℕ) : ℝ) ≤ 2 * L := by
    have hU4 : (0 : ℝ) < ((4 * M₁ * M₂ : ℕ) : ℝ) := by
      exact_mod_cast Nat.pos_of_ne_zero (by positivity)
    have hUx : ((4 * M₁ * M₂ : ℕ) : ℝ) ≤ x ^ 2 := by
      have : ((4 * M₁ * M₂ : ℕ) : ℝ) = 4 * Xr := by rw [hXr]; push_cast; ring
      rw [this]; nlinarith only [hXrx, hx10]
    calc Real.log ((4 * M₁ * M₂ : ℕ) : ℝ) ≤ Real.log (x ^ 2) := Real.log_le_log hU4 hUx
      _ = 2 * L := by rw [Real.log_pow]; push_cast; ring
  exact arith_pointX (L := L) (x := x) (V := V) (Y := (Y : ℝ)) (Xr := Xr)
    (M₁ := (M₁ : ℝ)) (M₂ := (M₂ : ℝ)) (Na := Na) (φQ₁ := (Q₁.totient : ℝ))
    (Λ := Λ) (C := C) (A₀ := A₀) (A₁ := A₁) (D₁ := D₁) (Ktail := Ktail) (E := E)
    (C31 := C31) (Cρ := Cρ) (q2 := (q : ℝ) ^ 2) (T := T) (H := H)
    (U := ((4 * M₁ * M₂ : ℕ) : ℝ))
    (S := (L ^ C) ^ 4 * (C31 * ((4 * M₁ * M₂ : ℕ) : ℝ) *
      Real.log ((4 * M₁ * M₂ : ℕ) : ℝ) ^ 3))
    hL1 hx3 hV0 (by exact_mod_cast hY) hM₁r hM₂r hXr' hXrx hNa1 hφQ₁_pos hNaφ
    hΛ1 hΛ3 (by linarith) hC0 hE0 hC31 hCρ hA1e hD1e hKt
    (by linarith only [hpl1x]) rfl rfl (by rw [hXr]; push_cast; ring)
    hTU_le hlogU rfl (pow_le_pow_left₀ (Nat.cast_nonneg q) hqLr 2) (sq_nonneg _)
    (Q₁ : ℝ) hQ₁_ge_Na

theorem prop33Xd : Prop33XdStmt := by
  intro θ₂ ζ ι ϱ δ C E ζβ k hδ0 _hδ39 hP η ψ hη hψ
  have hP' := hP
  obtain ⟨hθ0, hθ12, hθζ, hζ1, hζ56, hι, hθι, hϱ, hC0, hE0, hζβ, hF0, hk, hιk⟩ := hP'
  obtain ⟨_, _, hA0_gt1, _, hD1_pos, _, _, _, hB0_ge_D1, hB0_ge_1000⟩ := paramHypX_facts hP
  set A₀ := A0par C E ζ ζβ ι ϱ k with hA₀
  set Es := EsParX E A₀ with hEs
  set D₁ := D1ParX C E A₀ with hD₁
  set A₁ := (Es + 2 * C + 2) / 2 with hA₁
  set B₀ := B0parX C E ζ ζβ ι ϱ k with hB₀
  set Ktail := E + 10 * A₀ + 4 * C + 20 with hKt
  have hA1e : 2 * A₁ = E + 9 * A₀ + 1 + 2 * C + 2 := by rw [hA₁, hEs]; unfold EsParX; ring
  have hD1e : 2 * D₁ = E + 9 * A₀ + 1 + 2 * A₀ + 4 * C + 3 := by rw [hD₁]; unfold D1ParX EsParX; ring
  have hB0_ge2 : 2 ≤ B₀ := by linarith only [hB0_ge_1000]
  have hB0_pos : 0 < B₀ := by linarith only [hB0_ge_1000]
  have hexpo143 : (8 * D₁ + 4 * (k : ℝ) + 5) / B₀ ≤ 1 / 1000 := by
    rw [div_le_div_iff₀ hB0_pos (by norm_num)]; linarith only [hB0_ge_D1]
  obtain ⟨Cρ, hCρ, h41'⟩ := KcShiftTII.L41.lem41 ψ rhoFXd hψ isRho_rhoFXd
  obtain ⟨C31, hC31, hdiv⟩ := divisor_moment
  obtain ⟨x142, hx142, h142⟩ := Conjectures.Goldbach.KcShiftLem142LargeSieveShortFrequency
  obtain ⟨x143, hx143, h143⟩ := exc_boundX θ₂ B₀ D₁ hθ0 hθ12 hB0_ge2 k hk hD1_pos
  obtain ⟨x₁, hx₁, hpl1⟩ := polylog_leXd (E + 9 * A₀ + 4 * C + 3) 1 (by positivity) one_pos
  obtain ⟨x₂, hx₂, hpl2⟩ := polylog_leXd A₀ 3 (by linarith) (by norm_num)
  obtain ⟨x₃, hx₃, hpl3⟩ := polylog_le_rpow (2 * A₀ + Ktail) 5 (1 / 1000 : ℝ) (by positivity)
    (by norm_num) (by norm_num)
  obtain ⟨x₄, hx₄, hpl4⟩ := polylog_leXd (A₀ + Ktail) 3 (by positivity) (by norm_num)
  set c₀ : ℝ := 3 * Real.pi * Cρ * (12000000 * C31 + 5760) with hc₀
  refine ⟨16 * c₀ + 1, by positivity,
    max (max (max x142 x143) (max x₁ x₂)) (max (max x₃ x₄) 10),
    le_trans hx142 (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _))), ?_⟩
  intro x hx N hN lam M₁ M₂ a b c₂ d₂ α β hD hMs h hh Y hY hne
  simp only [max_le_iff] at hx
  obtain ⟨⟨⟨hxx142, hxx143⟩, hxx₁, hxx₂⟩, ⟨hxx₃, hxx₄⟩, hx10⟩ := hx
  obtain ⟨hFam, hRan, hCo⟩ := hD
  obtain ⟨hM₁x, hM₂x, _hXlow, hXx, hNX, ha, hb, hc, hd⟩ := hRan
  have hx0 : 0 < x := by linarith
  set L := Real.log x with hL
  have hL1gt : 1 < L := by
    have : Real.exp 1 < x := lt_of_lt_of_le Real.exp_one_lt_d9 (by linarith)
    exact (Real.lt_log_iff_exp_lt hx0).mpr this
  have hL1 : 1 ≤ L := hL1gt.le
  have hL0 : 0 < L := by linarith
  have hlogL : 0 < Real.log L := Real.log_pos hL1gt
  have hpos : 0 < lam 1 := lt_of_lt_of_le (by positivity) hFam.1
  have hM₁1 : 1 ≤ M₁ := by
    have : (1 : ℝ) ≤ (M₁ : ℝ) := (Real.one_le_rpow (by linarith) hδ0.le).trans hM₁x
    exact_mod_cast this
  have hM₂1 : 1 ≤ M₂ := by
    have : (1 : ℝ) ≤ (M₂ : ℝ) := (Real.one_le_rpow (by linarith) (by norm_num)).trans hM₂x
    exact_mod_cast this
  have hNax : (N.natAbs : ℝ) ≤ x := by
    have : (0 : ℝ) ≤ (M₁ : ℝ) * (M₂ : ℝ) := by positivity
    linarith
  have hLB : L ^ B₀ ≤ Real.exp (lam 1) := by
    rw [Real.rpow_def_of_pos hL0]
    exact Real.exp_le_exp.mpr (by rw [mul_comm]; exact hFam.1)
  have hlamζ : Real.exp (lam 1) ≤ Real.exp (L ^ ζ) := by
    apply Real.exp_le_exp.mpr
    have h1 := lam_le_topX hpos hFam.2.2 ⟨0, hk⟩
    simp only [zero_add] at h1
    have h2 : L ^ θ₂ ≤ L ^ ζ := Real.rpow_le_rpow_of_exponent_le hL1 hθζ.le
    linarith [hFam.2.1]
  have hLA_lt_exp : L ^ A₀ < Real.exp (lam 1) := by
    have h1 : L ^ A₀ < L ^ B₀ := Real.rpow_lt_rpow_of_exponent_lt hL1gt (by linarith)
    linarith
  have hpoint := prop33Xd_pointwise hC0 hE0 hA0_gt1 hB0_pos hA1e hD1e hKt hexpo143 hCρ hC31
    h41' hdiv hη hN hx10 (hpl1 x hxx₁) (hpl2 x hxx₂) (hpl3 x hxx₃) (hpl4 x hxx₄)
    hFam hCo hM₁1 hM₂1 hM₂x hXx hNX ha hb hc hd hMs hh hY hlamζ hLA_lt_exp
    (fun Q₁ hQ₁ D hD1 hQ₁D N₂ hN₂lo hN₂hi a₂ b₂ ha₂ hab₂ hb₂ T₀ Eset hEm hEs hvol g₀ =>
      letI : NeZero Q₁ := ⟨hQ₁.ne'⟩
      h142 x hxx142 Q₁ hQ₁ D hD1 hQ₁D N₂ hN₂lo hN₂hi a₂ b₂ ha₂ hab₂ hb₂ T₀ Eset hEm hEs hvol g₀)
    (fun wB0 hwB0 hsupp Q₁ hQ₁ hQ₁x T₀ D hD0 hDhi =>
      letI : NeZero Q₁ := ⟨hQ₁.ne'⟩
      h143 x hxx143 N hN hNax lam Y hFam hne wB0 hwB0 hsupp Q₁ hQ₁ hQ₁x T₀ D hD0.le hDhi)
  rw [QmajYX_eq_int]
  have hvol := vol_majorXd L A₀ Y hY hL1 (by linarith)
  have hint := norm_setIntegral_le_of_norm_le_const
    (lt_of_le_of_lt hvol ENNReal.ofReal_lt_top) hpoint
  refine hint.trans ?_
  have hvr : volume.real (majorArcs L A₀ Y) ≤ 16 * L ^ (3 * A₀) / (Y : ℝ) :=
    ENNReal.toReal_le_of_le_ofReal (by positivity) hvol
  set V := VmassX x N k lam
  have hV0 : 0 ≤ V := by
    unfold V VmassX
    exact Finset.prod_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity
  have hGb0 : 0 ≤ c₀ * V ^ 2 * (Y : ℝ) ^ 2 * ((M₁ * M₂ : ℕ) : ℝ) * L ^ (-(E + 3 * A₀)) := by
    positivity
  calc (c₀ * V ^ 2 * (Y : ℝ) ^ 2 * ((M₁ * M₂ : ℕ) : ℝ) * L ^ (-(E + 3 * A₀))) *
        volume.real (majorArcs L A₀ Y)
      ≤ (c₀ * V ^ 2 * (Y : ℝ) ^ 2 * ((M₁ * M₂ : ℕ) : ℝ) * L ^ (-(E + 3 * A₀))) *
          (16 * L ^ (3 * A₀) / (Y : ℝ)) := mul_le_mul_of_nonneg_left hvr hGb0
    _ = 16 * c₀ * V ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) *
          (L ^ (-(E + 3 * A₀)) * L ^ (3 * A₀)) := by push_cast; field_simp
    _ = 16 * c₀ * V ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) * L ^ (-E) := by
        congr 1; rw [← Real.rpow_add hL0]; congr 1; ring
    _ ≤ (16 * c₀ + 1) * V ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) * L ^ (-E) := by
        have hnn : 0 ≤ V ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) * L ^ (-E) := by positivity
        linarith only [hnn]

end KcShiftCor147
