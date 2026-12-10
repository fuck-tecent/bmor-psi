import Mathlib
import Main
import Conjectures.Goldbach.KcDeviationSqrtBothSignsPairCount.MomentInputs

/-!
Final assembly: for every `d ≥ 2`, all but `O(|P| / ℓ)` of the shifted primes give many ordered
prime pairs for both signs.
-/

open Real Filter Finset
open Conjectures.Goldbach.MajorFixed144_aux.GoldbachMajorArc (phase)
open scoped BigOperators

noncomputable section

namespace KcSqrtPair

open KcWPM

/-- Ordered prime pairs in the window, as in the frozen statement. -/
def pairCount (M n : ℕ) (W : ℝ) : ℕ :=
  ((Finset.range (n+1)).filter (fun p => p.Prime ∧ (n-p).Prime ∧
    |(p : ℝ) - (M : ℝ)/2| ≤ W ∧ |((n-p : ℕ) : ℝ) - (M : ℝ)/2| ≤ W)).card

lemma RΦ_le_pairCount {M n : ℕ} (hMeven : Even M) {W : ℝ} (hW : 1 ≤ W)
    (hWM : W + 2 ≤ (M : ℝ) / 2) (hnM : n ≤ 2 * M) (hM2 : 2 ≤ M) :
    RΦ M W n ≤ (Real.log (3 * (M : ℝ))) ^ 2 * (pairCount M n W : ℝ) := by
  have h := RΦ_le_pair_card hMeven hW hWM hnM hM2
  have hc : ((Finset.range (n + 1)).filter (fun p : ℕ =>
        Nat.Prime p ∧ |(p : ℝ) - (M : ℝ) / 2| ≤ W ∧ Nat.Prime (n - p) ∧
        |((n - p : ℕ) : ℝ) - (M : ℝ) / 2| ≤ W)).card = pairCount M n W := by
    unfold pairCount
    congr 1
    apply Finset.filter_congr
    intro p _
    tauto
  rw [hc] at h
  exact h

lemma primeSet_eq_prs (Y : ℝ) : primeSet Y = KcNPS.prs Y := by
  unfold primeSet KcNPS.prs
  ext r
  simp only [Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨h1, h2⟩, hp, hY⟩
    refine ⟨⟨h1, h2⟩, hY, ?_, hp⟩
    by_cases hY0 : 0 ≤ 2 * Y
    · exact (Nat.le_floor_iff hY0).mp h2
    · push Not at hY0
      have : ⌊2 * Y⌋₊ = 0 := Nat.floor_of_nonpos hY0.le
      omega
  · rintro ⟨⟨h1, h2⟩, hY, _, hp⟩
    exact ⟨⟨h1, h2⟩, hp, hY⟩

lemma log_three_ge_one : (1 : ℝ) ≤ Real.log 3 := by
  rw [Real.le_log_iff_exp_le (by norm_num)]
  have := Real.exp_one_lt_d9
  linarith

set_option maxHeartbeats 4000000 in
theorem main_generic (d θ k₂ m : ℕ) (hd : 2 ≤ d)
    (hκ : 5 * (if d = 2 then 4 else 2 ^ (d + 1) + 2) + 4 = θ + k₂ + 1) (hk₂ : 2 * θ + 2 ≤ k₂)
    (hm2 : 2 ≤ m) (KJ : ℝ → ℝ) (hKJ : ∀ ca, 0 ≤ KJ ca) (YJ : ℝ) (hYJ : 1 ≤ YJ)
    (hmom : ∀ (ca : ℝ) (M : ℕ) (Y L W : ℝ) (B : Finset ℕ) (plus : Bool), YJ ≤ Y →
      B ⊆ primeSet Y → (∀ r ∈ B, 2 * r ^ d ≤ M) → 1 ≤ L → 1 + Real.log (2 * Y) ≤ L →
      W = 2 ^ (d + 5) * Y ^ d →
      (ca * W / L ^ θ) ^ 2 / (Y / L ^ 3) ^ (m - 2) *
          (∫ x in (0 : ℝ)..1, ‖Kdual M d B plus x‖ ^ m) ≤ KJ ca * W * Y ^ 2 / L ^ 5) :
    ∃ c C : ℝ, 0<c ∧ 0<C ∧ ∃ M₀ : ℕ, 4≤M₀ ∧ ∀ M≥M₀, Even M →
      let ℓ := Real.log (3*(M : ℝ))
      let s : ℕ := if d=2 then 4 else 2^(d+1)+2
      let κ := 5*s+4
      let Yd := Real.sqrt (M : ℝ)*ℓ^κ
      let W := (2 : ℝ)^(d+5) * Yd
      let Y := Real.rpow Yd ((d : ℝ)⁻¹)
      let P := (Finset.Icc (1 : ℕ) ⌊(2*Y)⌋₊).filter (fun (r : ℕ) => r.Prime ∧ Y < (r : ℝ))
      let good := fun r : ℕ => 2*r^d≤M ∧
        c*W/ℓ^2 ≤ (pairCount M (M-2*r^d) W : ℝ) ∧
        c*W/ℓ^2 ≤ (pairCount M (M+2*r^d) W : ℝ)
      (P.filter good).Nonempty ∧ ((P.filter (fun r => ¬good r)).card : ℝ) ≤ C*(P.card : ℝ)/ℓ := by
  classical
  obtain ⟨Cs, hCs, Hsup⟩ := sup_dev
  obtain ⟨Cw, hCw, HW2⟩ := int_norm_WΦ_sq_le
  obtain ⟨Yprs, hYprs4, Hprs⟩ := prs_card_lower_bound
  set κ : ℕ := 5 * (if d = 2 then 4 else 2 ^ (d + 1) + 2) + 4 with hκdef
  set ca : ℝ := 1 + 2 * Cs + 2 ^ (2 * d + 12) * Cs with hca
  set cL : ℝ := 2 * (3 + Cw) + 72 with hcL
  set K : ℝ := KJ ca with hK
  set cB : ℝ := 8 * (cL + K + 1) with hcB
  set C : ℝ := 4 * cB with hC
  have hca0 : 0 ≤ ca := by rw [hca]; positivity
  have hcL0 : 0 ≤ cL := by rw [hcL]; positivity
  have hK0 : 0 ≤ K := hKJ ca
  have hcB0 : 0 < cB := by rw [hcB]; positivity
  have hC0 : 0 < C := by rw [hC]; positivity
  refine ⟨1 / 8, C, by norm_num, hC0, ?_⟩
  -- thresholds
  set K₀ : ℕ := 4 * k₂ + κ + 8 with hK₀
  set Cbig : ℝ := 1000 * 2 ^ (d + 5) with hCbig
  set Yreq : ℝ := max (max YJ Yprs) 4 with hYreq
  have htend : Tendsto (fun x : ℝ => Real.log (3 * x)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 3))
  have hev : ∀ᶠ x : ℝ in atTop, Cbig * Real.log (3 * x) ^ K₀ ≤ Real.sqrt x ∧
      C + 2 ≤ Real.log (3 * x) ∧ Yreq ^ (2 * d) + 100 ≤ x :=
    (eventually_logpow_le_sqrt Cbig K₀).and
      ((htend.eventually_ge_atTop (C + 2)).and (eventually_ge_atTop _))
  obtain ⟨X, hX⟩ := Filter.eventually_atTop.mp hev
  refine ⟨⌈X⌉₊ + 4, by omega, ?_⟩
  intro M hM hMeven
  have hMX : X ≤ (M : ℝ) := by
    have h1 : (⌈X⌉₊ : ℝ) ≤ (M : ℝ) := by exact_mod_cast (by omega : ⌈X⌉₊ ≤ M)
    exact (Nat.le_ceil X).trans h1
  obtain ⟨hpoly, hLbig, hMbig⟩ := hX (M : ℝ) hMX
  intro ℓ s κ' Yd W Y P good
  -- basic quantities
  set x : ℝ := (M : ℝ) with hx
  set r : ℝ := Real.sqrt x with hr
  have hYreq4 : 4 ≤ Yreq := le_max_right _ _
  have hYreq0 : 0 ≤ Yreq := by linarith
  have hx100 : 100 ≤ x := by
    have : 0 ≤ Yreq ^ (2 * d) := by positivity
    linarith
  have hx0 : 0 < x := by linarith
  have hr0 : 0 < r := Real.sqrt_pos.mpr hx0
  have hrx : r ^ 2 = x := Real.sq_sqrt hx0.le
  have hr10 : 10 ≤ r := by
    rw [hr, show (10 : ℝ) = Real.sqrt 100 by
      rw [show (100 : ℝ) = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt hx100
  have hℓ : ℓ = Real.log (3 * x) := rfl
  have hL2 : 2 ≤ ℓ := by rw [hℓ]; linarith
  have hL1 : 1 ≤ ℓ := by linarith
  have hL0 : 0 < ℓ := by linarith
  have hκ' : κ' = κ := rfl
  have hκθ : κ = θ + k₂ + 1 := hκ
  have hYd : Yd = r * ℓ ^ κ := rfl
  have hWdef : W = 2 ^ (d + 5) * Yd := rfl
  -- powers of ℓ
  have hLK : ∀ e : ℕ, e ≤ K₀ → ℓ ^ e ≤ ℓ ^ K₀ := fun e he => pow_le_pow_right₀ hL1 he
  have hCbig0 : 0 < Cbig := by rw [hCbig]; positivity
  have hpolyL : ℓ ^ K₀ ≤ r / Cbig := by
    rw [le_div_iff₀ hCbig0, mul_comm]
    rw [hℓ, hr]; exact hpoly
  have hrCbig : r / Cbig ≤ r := div_le_self hr0.le (by rw [hCbig]; nlinarith [one_le_pow₀ (show (1:ℝ) ≤ 2 by norm_num) (n := d + 5)])
  have hLκ1 : 1 ≤ ℓ ^ κ := one_le_pow₀ hL1
  have hYd1 : r ≤ Yd := by rw [hYd]; exact le_mul_of_one_le_right hr0.le hLκ1
  have h2d : (1 : ℝ) ≤ 2 ^ (d + 5) := one_le_pow₀ (by norm_num)
  have h2d128 : (128 : ℝ) ≤ 2 ^ (d + 5) := by
    calc (128 : ℝ) = 2 ^ 7 := by norm_num
      _ ≤ 2 ^ (d + 5) := pow_le_pow_right₀ (by norm_num) (by omega)
  have hW0 : 0 < W := by rw [hWdef]; nlinarith
  have hWYd : Yd ≤ W := by rw [hWdef]; nlinarith
  have hW_le : W ≤ x / 10 := by
    have h1 : ℓ ^ κ ≤ r / Cbig := (hLK κ (by omega)).trans hpolyL
    have h2 : W ≤ 2 ^ (d + 5) * (r * (r / Cbig)) := by
      rw [hWdef, hYd]; gcongr
    have h3 : 2 ^ (d + 5) * (r * (r / Cbig)) = x / 1000 := by
      rw [hCbig, ← hrx]; field_simp
    linarith
  have hW_ge : Real.sqrt (x / 2) ≤ W := by
    have : Real.sqrt (x / 2) ≤ r := Real.sqrt_le_sqrt (by linarith)
    linarith
  have hW16 : 16 ≤ W := by
    have : 128 ≤ W := by
      rw [hWdef]
      have : 1 ≤ Yd := by linarith
      nlinarith
    linarith
  have hWM : W + 2 ≤ x / 2 := by linarith
  -- the arc level
  set Q : ℕ := ⌊ℓ ^ (2 * k₂)⌋₊ with hQ
  have hLk2 : 2 ≤ ℓ ^ (2 * k₂) := by
    calc (2 : ℝ) ≤ ℓ := hL2
      _ = ℓ ^ 1 := (pow_one ℓ).symm
      _ ≤ ℓ ^ (2 * k₂) := pow_le_pow_right₀ hL1 (by omega)
  have hQle : (Q : ℝ) ≤ ℓ ^ (2 * k₂) := Nat.floor_le (by positivity)
  have hQge : ℓ ^ (2 * k₂) ≤ 2 * (Q : ℝ) := by
    have := Nat.lt_floor_add_one (ℓ ^ (2 * k₂))
    linarith
  have hQ1 : 1 ≤ Q := Nat.le_floor (by push_cast; linarith)
  have hL4k : ℓ ^ (4 * k₂) ≤ r / Cbig := (hLK (4 * k₂) (by omega)).trans hpolyL
  have hL2k_le : ℓ ^ (2 * k₂) ≤ ℓ ^ (4 * k₂) := pow_le_pow_right₀ hL1 (by omega)
  have hQx : (Q : ℝ) ≤ x / 2 := by
    have : r ≤ x / 2 := by nlinarith
    linarith
  have hQM : Q ≤ M := by
    have : (Q : ℝ) ≤ (M : ℝ) := by rw [← hx]; linarith
    exact_mod_cast this
  have hQW : 512 * (Q : ℝ) ^ 2 + 1 ≤ W / 4 := by
    have hQ2 : (Q : ℝ) ^ 2 ≤ ℓ ^ (4 * k₂) := by
      calc (Q : ℝ) ^ 2 ≤ (ℓ ^ (2 * k₂)) ^ 2 := pow_le_pow_left₀ (by positivity) hQle 2
        _ = ℓ ^ (4 * k₂) := by rw [← pow_mul]; ring_nf
    have hCb : 1000 ≤ Cbig := by rw [hCbig]; nlinarith
    have h1 : 513 * ℓ ^ (4 * k₂) ≤ r := by
      have := hL4k
      rw [le_div_iff₀ hCbig0] at this
      nlinarith [pow_pos hL0 (4 * k₂)]
    have h2 : r ≤ W / 4 := by
      have : 4 * r ≤ W := by nlinarith
      linarith
    have hone : 1 ≤ ℓ ^ (4 * k₂) := one_le_pow₀ hL1
    nlinarith
  have hpoly32 : 32 * ℓ ^ (4 * k₂) ≤ r := by
    have := hL4k
    rw [le_div_iff₀ hCbig0] at this
    have hCb : 32 ≤ Cbig := by rw [hCbig]; nlinarith
    nlinarith [pow_pos hL0 (4 * k₂)]
  have hlogx : 2 * Real.log x + 1 ≤ 2 * ℓ := by
    rw [hℓ, Real.log_mul (by norm_num) hx0.ne']
    linarith [log_three_ge_one]
  have hlogx_le : Real.log x ≤ ℓ := by
    rw [hℓ, Real.log_mul (by norm_num) hx0.ne']
    linarith [log_three_ge_one]
  have hlogx1 : Real.log x + 1 ≤ ℓ := by
    rw [hℓ, Real.log_mul (by norm_num) hx0.ne']
    linarith [log_three_ge_one]
  have hM32 : (32 : ℝ) ≤ (M : ℕ) := by rw [← hx]; linarith
  -- sup bound
  have hsup : ∀ α, ‖WΦ M W α - QmodΦ M W Q (tauQ Q) α‖ ≤ ca * W / ℓ ^ θ := by
    intro α
    have h1 := Hsup M Q W α hMeven hM32 hW_ge hW_le hQ1 hQx
    have h2 := sup_param (d := d) hCs hκθ hk₂ (L := ℓ) (r := r) (W := W) (M := x) (Q := (Q : ℝ))
      hL1 hr0 hrx.symm hlogx (by linarith) (by rw [hWdef, hYd]; ring) hQle hQge hpoly32
    rw [← hca] at h2
    exact h1.trans h2
  -- mean squares
  obtain ⟨C1, hC1⟩ := KcNPS.assembly_arcSum_bdd Q (tauQ Q) (VΦ M W) ((winI M W).card : ℝ)
    fun η => by
      unfold VΦ
      calc ‖∑ m ∈ winI M W, (bumpW ((M : ℝ) / 2) W (m : ℝ) : ℂ) * phase ((m : ℝ) * η)‖
          ≤ ∑ m ∈ winI M W, ‖(bumpW ((M : ℝ) / 2) W (m : ℝ) : ℂ) * phase ((m : ℝ) * η)‖ :=
            norm_sum_le _ _
        _ ≤ ∑ _m ∈ winI M W, (1 : ℝ) := Finset.sum_le_sum fun m _ => by
            rw [norm_mul, KcWPM.norm_phase, mul_one, Complex.norm_real, Real.norm_eq_abs]
            exact abs_bump_le_one _
        _ = ((winI M W).card : ℝ) := by simp
  have hWb : ∀ α, ‖WΦ M W α‖ ≤ ∑ m ∈ winI M W, ‖(((bumpW ((M : ℝ) / 2) W (m : ℝ) *
      KcNPS.w m : ℝ)) : ℂ)‖ := by
    intro α
    unfold WΦ
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ => ?_)
    rw [norm_mul, KcWPM.norm_phase, mul_one]
  have hQb : ∀ α, ‖QmodΦ M W Q (tauQ Q) α‖ ≤ C1 := fun α => by unfold QmodΦ; exact hC1 α
  have hWmeas : Measurable (WΦ M W) := (WΦ_continuous M W).measurable
  have hQmeas : Measurable (QmodΦ M W Q (tauQ Q)) := QmodΦ_measurable M Q W (tauQ Q)
  have hIW : (∫ x in (0 : ℝ)..1, ‖WΦ M W x‖ ^ 2) ≤ (3 + Cw) * W * ℓ := by
    have h1 := HW2 M W hMeven hM32 hW_ge hW_le
    have hlog0 : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
    have h2 : r * (Real.log x + 1) ≤ W := by
      have : r * (Real.log x + 1) ≤ r * ℓ := by
        apply mul_le_mul_of_nonneg_left _ hr0.le
        linarith [hlogx1]
      have h3 : r * ℓ ≤ Yd := by
        rw [hYd]
        apply mul_le_mul_of_nonneg_left _ hr0.le
        calc ℓ = ℓ ^ 1 := (pow_one ℓ).symm
          _ ≤ ℓ ^ κ := pow_le_pow_right₀ hL1 (by omega)
      linarith
    calc (∫ x in (0 : ℝ)..1, ‖WΦ M W x‖ ^ 2)
        ≤ Real.log x * (3 * W + Cw * Real.sqrt x * (Real.log x + 1)) := h1
      _ ≤ ℓ * (3 * W + Cw * W) := by
          rw [← hr, mul_assoc Cw]
          apply mul_le_mul hlogx_le _ (by positivity) hL0.le
          nlinarith
      _ = (3 + Cw) * W * ℓ := by ring
  have hIQ : (∫ x in (0 : ℝ)..1, ‖QmodΦ M W Q (tauQ Q) x‖ ^ 2) ≤ 36 * W * ℓ := by
    have h1 := int_norm_QmodΦ_sq_le (M := M) (Q := Q) (W := W) (τ := tauQ Q) hW0.le hQ1
      (tauQ_sep hQ1) hQM (by omega)
    have hlog0 : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
    calc _ ≤ 12 * Real.log (M : ℝ) * (2 * W + 1) := h1
      _ ≤ 12 * ℓ * (3 * W) := by
          rw [← hx]
          apply mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
      _ = 36 * W * ℓ := by ring
  have hLA : (∫ x in (0 : ℝ)..1, ‖WΦ M W x - QmodΦ M W Q (tauQ Q) x‖ ^ 2) ≤ cL * W * ℓ := by
    have h := int_norm_add_sq_le hWmeas hQmeas hWb hQb (-1) (by simp)
    have heq : (fun x => ‖WΦ M W x - QmodΦ M W Q (tauQ Q) x‖ ^ 2) =
        fun x => ‖WΦ M W x + (-1) * QmodΦ M W Q (tauQ Q) x‖ ^ 2 := by
      funext x; congr 2; ring
    rw [heq]
    rw [hcL]
    nlinarith
  have hLG : (∫ x in (0 : ℝ)..1, ‖WΦ M W x + QmodΦ M W Q (tauQ Q) x‖ ^ 2) ≤ cL * W * ℓ := by
    have h := int_norm_add_sq_le hWmeas hQmeas hWb hQb 1 (by simp)
    have heq : (fun x => ‖WΦ M W x + QmodΦ M W Q (tauQ Q) x‖ ^ 2) =
        fun x => ‖WΦ M W x + 1 * QmodΦ M W Q (tauQ Q) x‖ ^ 2 := by
      funext x; rw [one_mul]
    rw [heq]
    rw [hcL]
    nlinarith
  -- the scale Y
  have hYd0 : 0 ≤ Yd := by linarith
  have hdpos : (d : ℝ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
  have hYdef : Y = Yd ^ ((d : ℝ)⁻¹) := rfl
  have hYpow : Y ^ d = Yd := by
    rw [hYdef]
    exact Real.rpow_inv_natCast_pow hYd0 (by omega)
  have hY0 : 0 < Y := by rw [hYdef]; exact Real.rpow_pos_of_pos (by linarith) _
  have hYreqY : Yreq ≤ Y := by
    have h1 : Yreq ^ d ≤ Y ^ d := by
      rw [hYpow]
      have h2 : Yreq ^ (2 * d) ≤ x := by linarith
      have h3 : Yreq ^ d ≤ r := by
        rw [hr, show Yreq ^ d = Real.sqrt ((Yreq ^ d) ^ 2) by
          rw [Real.sqrt_sq (by positivity)]]
        apply Real.sqrt_le_sqrt
        rw [← pow_mul, mul_comm]; exact h2
      linarith
    exact le_of_pow_le_pow_left₀ (by omega) hY0.le h1
  have hY4 : 4 ≤ Y := le_trans hYreq4 hYreqY
  have hYJY : YJ ≤ Y := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hYreqY
  have hYprsY : Yprs ≤ Y := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hYreqY
  have hYYd : Y ≤ Yd := by
    have h1 : Y ≤ Y ^ d := le_self_pow₀ (by linarith) (by omega)
    rw [hYpow] at h1; exact h1
  have hWY : W = 2 ^ (d + 5) * Y ^ d := by rw [hYpow]
  have h2Yx : 2 * Y ≤ x := by
    have : 2 * Yd ≤ W := by rw [hWdef]; nlinarith
    linarith
  have hlog2Y : 1 + Real.log (2 * Y) ≤ ℓ := by
    have h1 : Real.log (2 * Y) ≤ Real.log x := Real.log_le_log (by linarith) h2Yx
    linarith [hlogx1]
  have hlog2Y_pos : 0 < Real.log (2 * Y) := Real.log_pos (by linarith)
  -- membership facts for the shifted primes
  have hPmem : ∀ r' ∈ P, 2 * r' ^ d ≤ M ∧ 2 * (r' : ℝ) ^ d ≤ W / 16 := by
    intro r' hr'
    have h1 := Finset.mem_filter.mp hr'
    have hrI := Finset.mem_Icc.mp h1.1
    have hr2Y : (r' : ℝ) ≤ 2 * Y := (Nat.le_floor_iff (by linarith)).mp hrI.2
    have hpow : (r' : ℝ) ^ d ≤ (2 * Y) ^ d := pow_le_pow_left₀ (Nat.cast_nonneg _) hr2Y d
    have hW16' : 2 * (r' : ℝ) ^ d ≤ W / 16 := by
      have : 2 * (2 * Y) ^ d = W / 16 := by
        rw [hWY, mul_pow, pow_add]; ring
      linarith
    refine ⟨?_, hW16'⟩
    have : ((2 * r' ^ d : ℕ) : ℝ) ≤ (M : ℝ) := by push_cast; rw [← hx]; linarith
    exact_mod_cast this
  -- bad sets
  have ht : (0 : ℝ) < Y / ℓ ^ 3 := by positivity
  have hbad : ∀ plus : Bool,
      (((P.filter (fun r' => RΦ M W (target M d r' plus) ≤ W / 8)).card : ℝ)) ≤ cB * Y / ℓ ^ 2 := by
    intro plus
    set B := P.filter (fun r' => RΦ M W (target M d r' plus) ≤ W / 8) with hBdef
    have hBP : B ⊆ P := Finset.filter_subset _ _
    have hB : ∀ r' ∈ B, 2 * r' ^ d ≤ M ∧ 2 * (r' : ℝ) ^ d ≤ W / 16 ∧
        RΦ M W (target M d r' plus) ≤ W / 8 := by
      intro r' hr'
      have h1 := Finset.mem_filter.mp hr'
      exact ⟨(hPmem r' h1.1).1, (hPmem r' h1.1).2, h1.2⟩
    have hsq := bad_set_sq_le (m := m) (ℓ := ℓ) (t := Y / ℓ ^ 3) (a := ca * W / ℓ ^ θ)
      (cL := cL) (J₀ := ∫ x in (0 : ℝ)..1, ‖Kdual M d B plus x‖ ^ m) hm2 B plus hMeven hW16
      (by rw [← hx]; exact hWM) hQ1 hQW hB hsup hLA hLG le_rfl ht
    have hJ := hmom ca M Y ℓ W B plus hYJY hBP (fun r' hr' => (hB r' hr').1) hL1 hlog2Y hWY
    have := combine_bound (b := (B.card : ℝ)) (Nat.cast_nonneg _) hW0 hY0 hL1 rfl hcL0 hK0 hJ hsq
    rw [hcB]
    exact this
  -- good shifts
  have hgood : ∀ r' ∈ P, r' ∉ P.filter (fun r' => RΦ M W (target M d r' true) ≤ W / 8) →
      r' ∉ P.filter (fun r' => RΦ M W (target M d r' false) ≤ W / 8) → good r' := by
    intro r' hr' hnt hnf
    have hmem := hPmem r' hr'
    have hRt : W / 8 < RΦ M W (M + 2 * r' ^ d) := by
      by_contra h
      push Not at h
      exact hnt (Finset.mem_filter.mpr ⟨hr', by unfold target; simpa using h⟩)
    have hRf : W / 8 < RΦ M W (M - 2 * r' ^ d) := by
      by_contra h
      push Not at h
      exact hnf (Finset.mem_filter.mpr ⟨hr', by unfold target; simpa using h⟩)
    have hW1 : (1 : ℝ) ≤ W := by linarith
    have hWMr : W + 2 ≤ (M : ℝ) / 2 := by rw [← hx]; exact hWM
    have hM2 : 2 ≤ M := by
      have : (2 : ℝ) ≤ (M : ℝ) := by rw [← hx]; linarith
      exact_mod_cast this
    have hcnt : ∀ n : ℕ, n ≤ 2 * M → W / 8 < RΦ M W n →
        1 / 8 * W / ℓ ^ 2 ≤ (pairCount M n W : ℝ) := by
      intro n hn hR
      have h1 := RΦ_le_pairCount hMeven hW1 hWMr hn hM2
      have hℓ2 : 0 < ℓ ^ 2 := by positivity
      rw [div_le_iff₀ hℓ2]
      have : Real.log (3 * (M : ℝ)) = ℓ := rfl
      rw [this] at h1
      nlinarith
    refine ⟨hmem.1, hcnt _ (by omega) hRf, hcnt _ (by omega) hRt⟩
  -- the prime set is large
  have hPeq : P = primeSet Y := rfl
  have hPcard : Y / (2 * ℓ) ≤ (P.card : ℝ) := by
    have h1 := Hprs Y hYprsY
    rw [← primeSet_eq_prs, ← hPeq] at h1
    refine le_trans ?_ h1
    apply div_le_div_of_nonneg_left hY0.le (by positivity)
    linarith
  have hPpos : 0 < (P.card : ℝ) := lt_of_lt_of_le (by positivity) hPcard
  -- the exceptional set
  have hsubset : P.filter (fun r' => ¬ good r') ⊆
      P.filter (fun r' => RΦ M W (target M d r' true) ≤ W / 8) ∪
        P.filter (fun r' => RΦ M W (target M d r' false) ≤ W / 8) := by
    intro r' hr'
    have h1 := Finset.mem_filter.mp hr'
    by_contra hn
    rw [Finset.mem_union, not_or] at hn
    exact h1.2 (hgood r' h1.1 hn.1 hn.2)
  have hbadcard : (((P.filter (fun r' => ¬ good r')).card : ℝ)) ≤ 2 * cB * Y / ℓ ^ 2 := by
    have h1 := Finset.card_le_card hsubset
    have h2 := Finset.card_union_le (P.filter (fun r' => RΦ M W (target M d r' true) ≤ W / 8))
      (P.filter (fun r' => RΦ M W (target M d r' false) ≤ W / 8))
    have h3 : (((P.filter (fun r' => ¬ good r')).card : ℝ)) ≤
        ((P.filter (fun r' => RΦ M W (target M d r' true) ≤ W / 8)).card : ℝ) +
          ((P.filter (fun r' => RΦ M W (target M d r' false) ≤ W / 8)).card : ℝ) := by
      exact_mod_cast h1.trans h2
    have := hbad true
    have := hbad false
    have h4 : 2 * cB * Y / ℓ ^ 2 = cB * Y / ℓ ^ 2 + cB * Y / ℓ ^ 2 := by ring
    linarith
  have hYP : Y ≤ 2 * ℓ * (P.card : ℝ) := by
    rw [div_le_iff₀ (by positivity)] at hPcard
    linarith
  have hfinal : (((P.filter (fun r' => ¬ good r')).card : ℝ)) ≤ C * (P.card : ℝ) / ℓ := by
    refine hbadcard.trans ?_
    rw [hC, div_le_div_iff₀ (by positivity) hL0]
    have : 2 * cB * Y * ℓ ≤ 2 * cB * (2 * ℓ * (P.card : ℝ)) * ℓ := by
      have h0 : 0 ≤ 2 * cB := by positivity
      have := mul_le_mul_of_nonneg_left hYP h0
      nlinarith
    nlinarith
  refine ⟨?_, hfinal⟩
  -- nonemptiness
  have hlt : (((P.filter (fun r' => ¬ good r')).card : ℝ)) < (P.card : ℝ) := by
    refine lt_of_le_of_lt hfinal ?_
    rw [div_lt_iff₀ hL0]
    have hCℓ : C < ℓ := by rw [hℓ]; linarith
    nlinarith
  by_contra hne
  rw [Finset.not_nonempty_iff_eq_empty] at hne
  have hall : P.filter (fun r' => ¬ good r') = P := by
    apply Finset.filter_true_of_mem
    intro r' hr' hg
    have hmem : r' ∈ P.filter good := Finset.mem_filter.mpr ⟨hr', hg⟩
    rw [hne] at hmem
    exact Finset.notMem_empty _ hmem
  rw [hall] at hlt
  exact lt_irrefl _ hlt

end KcSqrtPair
