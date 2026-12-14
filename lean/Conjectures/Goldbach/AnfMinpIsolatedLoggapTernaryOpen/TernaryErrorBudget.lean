import Conjectures.Goldbach.AnfMinpIsolatedLoggapTernaryOpen.Projection
import Conjectures.Goldbach.AnfMinpIsolatedLoggapTernaryOpen.VaughanProjection

namespace Goldbach.IsolatedLoggap

open Filter
open scoped Topology


noncomputable def ternaryArcCutoff (N : ℕ) : ℕ := ⌊(N : ℝ)^(1/40 : ℝ)⌋₊

private theorem eventually_power_log_le {a b C ε : ℝ} (hab : a < b) (hC : 0 ≤ C)
    (hε : 0 < ε) (k : ℕ) : ∀ᶠ N : ℕ in atTop,
      C * (N : ℝ)^a * (Real.log N)^k ≤ ε * (N : ℝ)^b := by
  have he : 0 < ε / (C + 1) := by positivity
  have hlog := ((isLittleO_log_rpow_rpow_atTop (k : ℝ) (sub_pos.mpr hab)).comp_tendsto
    (tendsto_natCast_atTop_atTop (R := ℝ))).bound he
  filter_upwards [eventually_ge_atTop (1 : ℕ), hlog] with N hN hlog
  have hN₁ : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hN₀ : 0 < (N : ℝ) := zero_lt_one.trans_le hN₁
  have hL : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg hN₁
  simp only [Function.comp_apply, Real.rpow_natCast, Real.norm_of_nonneg (pow_nonneg hL _),
    Real.norm_of_nonneg (Real.rpow_nonneg hN₀.le _)] at hlog
  have hcoef : C * (ε / (C + 1)) ≤ ε := by
    rw [← mul_div_assoc]
    exact (div_le_iff₀ (by positivity)).2 (by nlinarith)
  calc
    _ ≤ C * (N : ℝ)^a * (ε / (C + 1) * (N : ℝ)^(b-a)) := by gcongr
    _ = C * (ε / (C + 1)) * (N : ℝ)^b := by
      rw [← show a+(b-a)=b by ring, Real.rpow_add hN₀]
      ring
    _ ≤ _ := by gcongr

private theorem arcCutoff_le (N : ℕ) : (ternaryArcCutoff N : ℝ) ≤ (N : ℝ)^(1/40 : ℝ) :=
  Nat.floor_le (by positivity)

private theorem eventually_arcCutoff_lower : ∀ᶠ N : ℕ in atTop,
    1 ≤ ternaryArcCutoff N ∧ (N : ℝ)^(1/40 : ℝ) / 2 ≤ (ternaryArcCutoff N : ℝ) := by
  have ht := (tendsto_rpow_atTop (by norm_num : 0 < (1/40 : ℝ))).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [ht.eventually_ge_atTop 2] with N hN
  change (2 : ℝ) ≤ (N : ℝ)^(1/40 : ℝ) at hN
  have hp := Nat.lt_floor_add_one ((N : ℝ)^(1/40 : ℝ))
  change (N : ℝ)^(1/40 : ℝ) < (ternaryArcCutoff N : ℝ) + 1 at hp
  have hp₁ : (1 : ℝ) ≤ (ternaryArcCutoff N : ℝ) := by linarith only [hN, hp]
  exact ⟨by exact_mod_cast hp₁, by linarith only [hN, hp]⟩


theorem eventually_ternary_arc_geometry (T : ℕ) : ∀ᶠ N : ℕ in atTop,
    let P := ternaryArcCutoff N
    1 ≤ N ∧ 1 ≤ P ∧ P ≤ N ∧ T ≤ (2*N)/P ∧ 1 ≤ Real.log (2*N : ℕ) ∧
      ∀ W : ℕ, 0 < W → (W : ℝ) ≤ (N : ℝ)^(1/1000 : ℝ) → 2 * W * P^3 < N := by
  have hgeom := eventually_power_log_le (a := (1/1000 : ℝ)+3*(1/40 : ℝ)) (b := 1) (C := 2) (ε := 1/2)
    (by norm_num) (by norm_num) (by norm_num) 0
  have hT := eventually_power_log_le (a := (1/40 : ℝ)) (b := 1) (C := T) (ε := 1)
    (by norm_num) (by positivity) (by norm_num) 0
  have hL := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_ge_atTop (1 : ℕ), eventually_arcCutoff_lower, hgeom, hT,
    hL.eventually_ge_atTop 1] with N hN hp hgeom hT hlog
  dsimp only
  let P := ternaryArcCutoff N
  have hN₁ : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hN₀ : 0 < (N : ℝ) := zero_lt_one.trans_le hN₁
  have hPₙ : P ≤ N := by
    apply (Nat.cast_le (α := ℝ)).mp
    have hle := Real.rpow_le_rpow_of_exponent_le hN₁ (show (1/40 : ℝ) ≤ (1 : ℝ) by norm_num)
    exact (arcCutoff_le N).trans (by simpa only [Real.rpow_one] using hle)
  have hTp : T * P ≤ 2*N := by
    simp only [pow_zero, mul_one, Real.rpow_one, one_mul] at hT
    exact_mod_cast (calc
      (T : ℝ) * (P : ℝ) ≤ (T : ℝ) * (N : ℝ)^(1/40 : ℝ) := by gcongr; exact arcCutoff_le N
      _ ≤ 2 * (N : ℝ) := hT.trans (by linarith))
  have hlogN : 1 ≤ Real.log (N : ℝ) := hlog
  refine ⟨hN, hp.1, hPₙ, (Nat.le_div_iff_mul_le hp.1).2 hTp,
    hlogN.trans (Real.log_le_log hN₀ (by push_cast; linarith)), ?_⟩
  intro W hW hWbound
  simp only [pow_zero, mul_one, Real.rpow_one] at hgeom
  exact_mod_cast (calc
    2 * (W : ℝ) * (P : ℝ)^3 ≤ 2 * (N : ℝ)^(1/1000 : ℝ) * ((N : ℝ)^(1/40 : ℝ))^3 := by
      gcongr
      exact arcCutoff_le N
    _ = 2 * (N : ℝ)^((1/1000 : ℝ)+3*(1/40 : ℝ)) := by
      rw [← Real.rpow_mul_natCast hN₀.le, mul_assoc, ← Real.rpow_add hN₀]
      congr 2
      ring
    _ ≤ 1/2 * (N : ℝ) := hgeom
    _ < N := by linarith)

private theorem pointwiseMajorError_le {C : ℝ} (hC : 0 ≤ C) {N P W : ℕ}
    (hN : 2 ≤ N) (hP : 1 ≤ P) (hPN : P ≤ N) (hW : 1 ≤ W) (hWN : W ≤ N) :
    IsolatedGoldbachFourier.errorBound C N (P*W) ((P : ℝ) / N) ≤
      19600 * C * (W : ℝ) * (P : ℝ)^2 * Real.sqrt N * (Real.log N)^2 := by
  have hN₂ : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hN₀ : 0 < (N : ℝ) := by linarith
  have hP' : (1 : ℝ) ≤ P := by exact_mod_cast hP
  have hW' : (1 : ℝ) ≤ W := by exact_mod_cast hW
  have hPN' : (P : ℝ) ≤ N := by exact_mod_cast hPN
  have hWN' : (W : ℝ) ≤ N := by exact_mod_cast hWN
  have hNadd : (N : ℝ) + 1 ≤ 2 * N := by linarith only [hN₂]
  have hL₀ : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by linarith)
  have harg₀ : 1 ≤ 8 * ((P : ℝ)*W) * ((N : ℝ)+1) := by
    calc
      (1 : ℝ) ≤ 8 * (1*1) * 1 := by norm_num
      _ ≤ _ := by gcongr; linarith
  have harg : 8 * ((P : ℝ)*W) * ((N : ℝ)+1) ≤ (N : ℝ)^7 := by
    calc
      _ ≤ 8 * ((N : ℝ)*N) * (2 * N) := by gcongr
      _ = 16 * (N : ℝ)^3 := by ring
      _ ≤ (N : ℝ)^4 * (N : ℝ)^3 := by
        gcongr
        exact (by norm_num : (16 : ℝ) = 2^4).le.trans (pow_le_pow_left₀ (by norm_num) hN₂ 4)
      _ = _ := by ring
  have hlog : Real.log (8 * ((P : ℝ)*W) * ((N : ℝ)+1)) ≤ 7 * Real.log (N : ℝ) := by
    simpa only [Real.log_pow, Nat.cast_ofNat] using Real.log_le_log (by linarith) harg
  have harg_log := Real.log_nonneg harg₀
  have hs : Real.sqrt ((N : ℝ)+1) ≤ 2 * Real.sqrt (N : ℝ) := by
    calc
      _ ≤ Real.sqrt (4 * (N : ℝ)) := Real.sqrt_le_sqrt (by linarith)
      _ = _ := by rw [Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by norm_num]
  have hcancel : (N : ℝ) * ((P : ℝ) / N) = P := by field_simp
  unfold IsolatedGoldbachFourier.errorBound
  rw [Nat.cast_mul, abs_of_nonneg (by positivity), hcancel]
  calc
    _ ≤ 100 * C * ((P : ℝ)*W) * (2*P) * (2 * Real.sqrt N) * (7 * Real.log N)^2 := by
      have hPadd : (1 : ℝ) + P ≤ 2*P := by linarith only [hP']
      gcongr
    _ = _ := by ring

theorem eventually_ternary_major_error_le {C ε : ℝ} (hC : 0 ≤ C) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ W : ℕ, 0 < W → (W : ℝ) ≤ (N : ℝ)^(1/1000 : ℝ) →
      let P := ternaryArcCutoff N
      ∀ B : ℝ, 0 ≤ B → B ≤ (P : ℝ) →
        let M := 3 * (N : ℝ) / W.totient
        let E := IsolatedGoldbachFourier.errorBound C N (P * W) (B / N)
        (W : ℝ) * (P : ℝ)^2 * (3 * E * (M + E)^2 * (2 * B / (N : ℝ))) ≤
          ε * (N : ℝ)^(2-2*(1/1000 : ℝ) : ℝ) := by
  have hlocal := eventually_power_log_le (a := (1/1000 : ℝ)+2*(1/40 : ℝ)+1/2) (b := 1) (C := 19600*C) (ε := 1)
    (by norm_num) (by positivity) (by norm_num) 2
  have hglobal := eventually_power_log_le (a := 3/2+2*(1/1000 : ℝ)+5*(1/40 : ℝ)) (b := 2-2*(1/1000 : ℝ)) (C := 96*19600*C)
    (by norm_num) (by positivity) hε 2
  filter_upwards [eventually_ge_atTop (2 : ℕ), eventually_arcCutoff_lower, hlocal, hglobal]
    with N hN hP hlocal hglobal
  intro W hW hWbound P B hB hBP M E
  have hN₂ : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hN₁ : (1 : ℝ) ≤ N := by linarith
  have hN₀ : 0 < (N : ℝ) := by linarith
  have hPbound := arcCutoff_le N
  have hPN : P ≤ N := (Nat.cast_le (α := ℝ)).mp (hPbound.trans
    (by simpa using Real.rpow_le_rpow_of_exponent_le hN₁ (show (1/40 : ℝ) ≤ (1 : ℝ) by norm_num)))
  have hWN : W ≤ N := (Nat.cast_le (α := ℝ)).mp (hWbound.trans
    (by simpa using Real.rpow_le_rpow_of_exponent_le hN₁ (show (1/1000 : ℝ) ≤ (1 : ℝ) by norm_num)))
  have hE₀ : 0 ≤ E := by dsimp [E, IsolatedGoldbachFourier.errorBound]; positivity
  have hsmall : E ≤ 19600 * C * (W : ℝ) * (P : ℝ)^2 * Real.sqrt N * (Real.log N)^2 := by
    refine le_trans ?_ (pointwiseMajorError_le hC hN hP.1 hPN hW hWN)
    dsimp [E, IsolatedGoldbachFourier.errorBound]
    rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
    gcongr
  have hloc_pow : (N : ℝ)^(1/1000 : ℝ) * ((N : ℝ)^(1/40 : ℝ))^2 * Real.sqrt N = (N : ℝ)^((1/1000 : ℝ)+2*(1/40 : ℝ)+1/2 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast hN₀.le, ← Real.rpow_add hN₀, ← Real.rpow_add hN₀]
    congr 1
    push_cast
    ring
  have hEN : E ≤ N := calc
    _ ≤ _ := hsmall
    _ ≤ 19600 * C * (N : ℝ)^(1/1000 : ℝ) * ((N : ℝ)^(1/40 : ℝ))^2 * Real.sqrt N * (Real.log N)^2 := by gcongr
    _ = 19600 * C * (N : ℝ)^((1/1000 : ℝ)+2*(1/40 : ℝ)+1/2 : ℝ) * (Real.log N)^2 := by rw [← hloc_pow]; ring
    _ ≤ _ := by simpa only [one_mul, Real.rpow_one] using hlocal
  have hM : M ≤ 3*(N : ℝ) := div_le_self (by positivity) (Nat.one_le_cast.mpr (Nat.totient_pos.mpr hW))
  have hME : M+E ≤ 4*(N : ℝ) := by linarith
  have hM₀ : 0 ≤ M := by dsimp [M]; positivity
  have hglob_pow : ((N : ℝ)^(1/1000 : ℝ))^2 * ((N : ℝ)^(1/40 : ℝ))^5 * Real.sqrt N * (N : ℝ) =
      (N : ℝ)^(3/2+2*(1/1000 : ℝ)+5*(1/40 : ℝ) : ℝ) := by
    have hone : ((N : ℝ)^(1:ℝ)) = N := Real.rpow_one _
    calc
      _ = ((N : ℝ)^(1/1000 : ℝ))^2 * ((N : ℝ)^(1/40 : ℝ))^5 * Real.sqrt N * (N : ℝ)^(1:ℝ) := by rw [hone]
      _ = _ := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast hN₀.le, ← Real.rpow_mul_natCast hN₀.le,
          ← Real.rpow_add hN₀, ← Real.rpow_add hN₀, ← Real.rpow_add hN₀]
        congr 1
        push_cast
        ring
  calc
    _ ≤ (W : ℝ) * (P : ℝ)^2 *
        (3 * (19600*C*W*(P : ℝ)^2*Real.sqrt N*(Real.log N)^2) * (4*(N : ℝ))^2 * (2*P/(N : ℝ))) := by
      gcongr
    _ = 96*19600*C * (W : ℝ)^2 * (P : ℝ)^5 * Real.sqrt N * (N : ℝ) * (Real.log N)^2 := by
      field_simp
      ring
    _ ≤ 96*19600*C * ((N : ℝ)^(1/1000 : ℝ))^2 * ((N : ℝ)^(1/40 : ℝ))^5 * Real.sqrt N * (N : ℝ) * (Real.log N)^2 := by
      gcongr
    _ = 96*19600*C * (N : ℝ)^(3/2+2*(1/1000 : ℝ)+5*(1/40 : ℝ) : ℝ) * (Real.log N)^2 := by rw [← hglob_pow]; ring
    _ ≤ _ := hglobal

theorem eventually_ternary_minor_error_le {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ W : ℕ, 0 < W →
      let P := ternaryArcCutoff N
      (2 * Real.sqrt 2 * MinorArc.vaughanBudget (2 * N) P) *
        (((2 * N / W + 1 : ℕ) : ℝ) * (Real.sqrt 2 * Real.log (2 * N : ℕ)) ^ 2) ≤
        ε * (N : ℝ)^(2-2*(1/1000 : ℝ) : ℝ) := by
  have hglobal := eventually_power_log_le (a := 2-(1/40 : ℝ)/2) (b := 2-2*(1/1000 : ℝ)) (C := 500000000)
    (by norm_num) (by norm_num) hε 6
  filter_upwards [eventually_ge_atTop (2 : ℕ), eventually_arcCutoff_lower, hglobal]
    with N hN hP hglobal
  intro W hW P
  have hN₂ : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hN₁ : (1 : ℝ) ≤ N := by linarith
  have hN₀ : 0 < (N : ℝ) := by linarith
  have hlog₀ := Real.log_nonneg hN₁
  have hP₀ : 0 < (P : ℝ) := Nat.cast_pos.mpr hP.1
  have hsqrt₂ : Real.sqrt 2 ≤ 2 := (Real.sqrt_le_iff).2 (by norm_num)
  have hsqrt : (1/2 : ℝ) * (N : ℝ)^((1/40 : ℝ)/2 : ℝ) ≤ Real.sqrt (P : ℝ) := by
    apply (Real.le_sqrt (by positivity) hP₀.le).2
    rw [mul_pow, ← Real.rpow_mul_natCast hN₀.le,
      show ((1/40 : ℝ)/2 : ℝ) * (↑(2 : ℕ) : ℝ) = (1/40 : ℝ) by norm_num]
    calc
      _ ≤ (1/2 : ℝ) * (N : ℝ)^(1/40 : ℝ) :=
        mul_le_mul_of_nonneg_right (by norm_num) (Real.rpow_nonneg hN₀.le _)
      _ ≤ _ := by simpa only [one_div, inv_mul_eq_div] using hP.2
  have hlarge : 2 * ((2 * N : ℕ) : ℝ) / Real.sqrt (P : ℝ) ≤ 8 * (N : ℝ)^(1-(1/40 : ℝ)/2 : ℝ) := by
    apply (div_le_iff₀ (Real.sqrt_pos.2 hP₀)).2
    calc
      _ = (8 * (N : ℝ)^(1-(1/40 : ℝ)/2 : ℝ)) * ((1/2 : ℝ) * (N : ℝ)^((1/40 : ℝ)/2 : ℝ)) := by
        rw [show (8 * (N : ℝ)^(1-(1/40 : ℝ)/2 : ℝ)) * ((1/2 : ℝ) * (N : ℝ)^((1/40 : ℝ)/2 : ℝ)) =
          4 * ((N : ℝ)^(1-(1/40 : ℝ)/2 : ℝ) * (N : ℝ)^((1/40 : ℝ)/2 : ℝ)) by ring,
          ← Real.rpow_add hN₀, show (1-(1/40 : ℝ)/2 : ℝ) + (1/40 : ℝ)/2 = 1 by ring, Real.rpow_one]
        push_cast
        ring
      _ ≤ _ := by gcongr
  have hsmall : ((2*N : ℕ) : ℝ)^(4/5 : ℝ) ≤ 2 * (N : ℝ)^(1-(1/40 : ℝ)/2 : ℝ) := by
    push_cast
    rw [Real.mul_rpow (by norm_num) hN₀.le]
    have h2 : (2 : ℝ)^(4/5 : ℝ) ≤ 2 := by
      have hle := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) (by norm_num : (4/5:ℝ) ≤ 1)
      simpa only [Real.rpow_one] using hle
    have hnr : (N : ℝ)^(4/5 : ℝ) ≤ (N : ℝ)^(1-(1/40 : ℝ)/2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hN₁ (by norm_num)
    exact mul_le_mul h2 hnr (Real.rpow_nonneg hN₀.le _) (by norm_num)
  have hlog₂ : Real.log (2*N : ℕ) ≤ 2 * Real.log (N : ℝ) := by
    have hlog₂ := Real.log_le_log (by norm_num : (0 : ℝ) < 2) hN₂
    push_cast
    rw [Real.log_mul (by norm_num) hN₀.ne']
    linarith
  have hlog₂₀ : 0 ≤ Real.log (2*N : ℕ) := Real.log_nonneg (by push_cast; linarith)
  have henergy : ((2*N/W+1 : ℕ) : ℝ) ≤ 3*(N : ℝ) := by
    have ht := Nat.div_le_self (2*N) W
    have ht' : ((2*N/W : ℕ) : ℝ) ≤ (2*N : ℕ) := by exact_mod_cast ht
    push_cast at ht' ⊢
    linarith
  have hkernel : 2 * ((2*N : ℕ) : ℝ) / Real.sqrt (P : ℝ) + ((2*N : ℕ) : ℝ)^(4/5 : ℝ) ≤
      10 * (N : ℝ)^(1-(1/40 : ℝ)/2 : ℝ) := by linarith only [hlarge, hsmall]
  have hpow : (N : ℝ)^(1-(1/40 : ℝ)/2 : ℝ) * (N : ℝ) = (N : ℝ)^(2-(1/40 : ℝ)/2 : ℝ) := by
    nth_rw 2 [← Real.rpow_one (N : ℝ)]
    rw [← Real.rpow_add hN₀]
    congr 1
    ring
  unfold MinorArc.vaughanBudget
  calc
    _ ≤ (2*2*(16200*(2*Real.log (N : ℝ))^4*(10*(N : ℝ)^(1-(1/40 : ℝ)/2 : ℝ)))) *
        ((3*(N : ℝ))*(2*(2*Real.log (N : ℝ)))^2) := by gcongr
    _ ≤ 500000000 * (N : ℝ)^(2-(1/40 : ℝ)/2 : ℝ) * (Real.log N)^6 := by
      rw [← hpow]
      nlinarith only [mul_nonneg (mul_nonneg (Real.rpow_nonneg hN₀.le (1-(1/40 : ℝ)/2)) hN₀.le)
        (pow_nonneg hlog₀ 6)]
    _ ≤ _ := hglobal

end Goldbach.IsolatedLoggap
