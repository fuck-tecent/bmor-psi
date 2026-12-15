import Mathlib
import Conjectures.Goldbach.Bfi1986WellFactorable4over7AndShiftedConvolution.BfiDispStage1Diag

/-!
Layer 2C (Part 3 — `BfiDispS3`):
1. Clean ratio bound `totient_ratio_le_divisors_div_bfi` (`φ(d) / φ(d * r) ≤ τ(r) / r`),
2. Uniform Mellin–Fourier separation `mellinSepS` for `𝓕 dispPhiS (y / r)` (`r ∈ [1, 16]`)
   with `‖𝓕 (mellinSepS y) ξ‖ ≤ C_sep / (1 + ξ²)` completely uniform in `y, ξ ∈ ℝ`,
3. Complete proof of `stage1S3Bfi_sub_M3_bound`:
   `‖stage1S3Bfi - stage1M3Bfi‖ ≤ (1 / 16) * (M₁ K₁² / D₁) * X^(-ε/40)`
   for ALL `K₁ ≤ 16 X^(1/2)` (using `D₂ ≤ K₁ / X^(ε/10)` ⇒ `D₁ / M₁ ≤ 256 X^(-3ε/40)`!).
-/

namespace Bfi47

open Finset ArithmeticFunction Filter MeasureTheory Goldbach.Dyadic2k.HighModulus
open scoped FourierTransform SchwartzMap Classical

noncomputable section

/-! ### 1. Clean totient ratio bound -/

/-- Clean ratio bound `φ(d) / φ(d * r) ≤ τ(r) / r` for all `d ≥ 1, r ≥ 1`. -/
theorem totient_ratio_le_divisors_div_bfi {d r : ℕ} (hd : 1 ≤ d) (hr : 1 ≤ r) :
    (Nat.totient d : ℝ) / (Nat.totient (d * r) : ℝ) ≤ (r.divisors.card : ℝ) / (r : ℝ) := by
  have hpr : (0 : ℝ) < (Nat.totient r : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (by omega)
  have hpdr : (0 : ℝ) < (Nat.totient (d * r) : ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr (Nat.mul_pos (by omega) (by omega))
  have h1 : (Nat.totient d : ℝ) / (Nat.totient (d * r) : ℝ) ≤ 1 / (Nat.totient r : ℝ) := by
    rw [div_le_div_iff₀ hpdr hpr, one_mul]
    exact_mod_cast totient_mul_ge_mul_totient d r
  exact h1.trans (inv_totient_le_divisors_div hr)

/-! ### 2. Uniform Mellin–Fourier separation `mellinSepS` for `𝓕 dispPhiS (y / r)` -/

/-- Smooth bump on `log`-space: `= 1` on `[0, 3]` (covering `log r` for `r ∈ [1, 16]`),
supported in `[-1, 4]`. -/
def bumpLog (v : ℝ) : ℝ :=
  Real.smoothTransition (v + 1) * Real.smoothTransition (4 - v)

theorem bumpLog_eq_one {v : ℝ} (hv : v ∈ Set.Icc (0 : ℝ) 3) : bumpLog v = 1 := by
  dsimp only [bumpLog]
  rw [Real.smoothTransition.one_of_one_le (by linarith [hv.1]),
      Real.smoothTransition.one_of_one_le (by linarith [hv.2]), one_mul]

theorem bumpLog_eq_zero_of_not_mem {v : ℝ} (hv : v ∉ Set.Icc (-1 : ℝ) 4) : bumpLog v = 0 := by
  dsimp only [bumpLog]
  simp only [Set.mem_Icc, not_and_or, not_le] at hv
  rcases hv with hlt | hgt
  · rw [Real.smoothTransition.zero_of_nonpos (by linarith : v + 1 ≤ 0), zero_mul]
  · rw [Real.smoothTransition.zero_of_nonpos (by linarith : 4 - v ≤ 0), mul_zero]

theorem bumpLog_contDiff : ContDiff ℝ (⊤ : ℕ∞) bumpLog :=
  (Real.smoothTransition.contDiff.comp (by fun_prop)).mul
    (Real.smoothTransition.contDiff.comp (by fun_prop))

theorem bumpLog_support : Function.support bumpLog ⊆ Set.Icc (-1 : ℝ) 4 := by
  intro v hv
  by_contra hnot
  exact hv (bumpLog_eq_zero_of_not_mem hnot)

/-- Schwartz separation kernel `v ↦ bumpLog v * 𝓕 dispPhiS (y * exp (-v))` for any `y : ℝ`. -/
def mellinSepS (y : ℝ) : 𝓢(ℝ, ℂ) :=
  let F : 𝓢(ℝ, ℂ) := 𝓕 dispPhiS
  have hcomp : HasCompactSupport (fun v : ℝ => (bumpLog v : ℂ) * F (y * Real.exp (-v))) :=
    HasCompactSupport.of_support_subset_isCompact isCompact_Icc fun v hv =>
      bumpLog_support fun h0 => hv (by simp [h0])
  have hsm : ContDiff ℝ (⊤ : ℕ∞) (fun v : ℝ => (bumpLog v : ℂ) * F (y * Real.exp (-v))) :=
    (Complex.ofRealCLM.contDiff.comp bumpLog_contDiff).mul
      ((F.smooth (⊤ : ℕ∞)).comp (contDiff_const.mul (Real.contDiff_exp.comp contDiff_neg)))
  hcomp.toSchwartzMap hsm

theorem mellinSepS_apply (y v : ℝ) :
    mellinSepS y v = (bumpLog v : ℂ) * 𝓕 (dispPhiS : ℝ → ℂ) (y * Real.exp (-v)) := by
  change (bumpLog v : ℂ) * (𝓕 dispPhiS : 𝓢(ℝ, ℂ)) (y * Real.exp (-v)) = _
  rw [SchwartzMap.fourier_coe]

theorem mellinSepS_eq_zero_of_not_mem (y : ℝ) {v : ℝ} (hv : v ∉ Set.Icc (-1 : ℝ) 4) :
    mellinSepS y v = 0 := by
  rw [mellinSepS_apply, bumpLog_eq_zero_of_not_mem hv, Complex.ofReal_zero, zero_mul]

/-- Exact multiplicative Mellin–Fourier separation on `r ∈ [1, 16]` for EVERY `y : ℝ`:
`𝓕 dispPhiS (y / r) = ∫ ξ, 𝓕 (mellinSepS y) ξ * crossCuspExp (ξ * Real.log r)`. -/
theorem mellinSepS_eq_fourier_inv (y : ℝ) {r : ℝ} (hr : r ∈ Set.Icc (1 : ℝ) 16) :
    𝓕 (dispPhiS : ℝ → ℂ) (y / r) =
      ∫ ξ : ℝ, 𝓕 (mellinSepS y : ℝ → ℂ) ξ * crossCuspExp (ξ * Real.log r) := by
  have hr_pos : 0 < r := lt_of_lt_of_le zero_lt_one hr.1
  have hlog_mem : Real.log r ∈ Set.Icc (0 : ℝ) 3 := by
    refine ⟨Real.log_nonneg hr.1, ?_⟩
    have h16 : Real.log r ≤ Real.log 16 := Real.log_le_log hr_pos hr.2
    have hlog16 : Real.log (16 : ℝ) = 4 * Real.log 2 := by
      have : (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) := by norm_num
      rw [this, Real.log_pow]; norm_num
    have hlog2 : Real.log 2 < 3 / 4 := by
      have := Real.log_two_lt_d9
      linarith only [this]
    linarith only [h16, hlog16, hlog2]
  have hval : mellinSepS y (Real.log r) = 𝓕 (dispPhiS : ℝ → ℂ) (y / r) := by
    rw [mellinSepS_apply, bumpLog_eq_one hlog_mem, Complex.ofReal_one, one_mul,
      Real.exp_neg, Real.exp_log hr_pos, div_eq_mul_inv]
  rw [← hval]
  exact fourier_inv_schwartz (mellinSepS y) (Real.log r)

set_option maxHeartbeats 600000 in
/-- Uniform `O((1 + ξ²)⁻¹)` decay of `𝓕 (mellinSepS y) ξ`, COMPLETELY INDEPENDENT OF `y ∈ ℝ`! -/
theorem exists_mellinSepS_fourier_bound_bfi :
    ∃ C_sep : ℝ, 0 < C_sep ∧ ∀ (y ξ : ℝ),
      ‖𝓕 (mellinSepS y : ℝ → ℂ) ξ‖ ≤ C_sep / (1 + ξ ^ 2) := by
  obtain ⟨C0, hC0_pos, hC0⟩ := schwartz_fourier_deriv_decay dispPhiS 0 0
  obtain ⟨C1, hC1_pos, hC1⟩ := schwartz_fourier_deriv_decay dispPhiS 1 1
  obtain ⟨C2, hC2_pos, hC2⟩ := schwartz_fourier_deriv_decay dispPhiS 2 2
  have hbm_comp : HasCompactSupport (fun v : ℝ => (bumpLog v : ℂ)) :=
    HasCompactSupport.of_support_subset_isCompact isCompact_Icc fun v hv =>
      bumpLog_support fun h0 => hv (by simp [h0])
  let bS : 𝓢(ℝ, ℂ) := hbm_comp.toSchwartzMap (Complex.ofRealCLM.contDiff.comp bumpLog_contDiff)
  obtain ⟨B0, hB0_pos, hB0⟩ := exists_schwartz_Ck_bound bS 0
  obtain ⟨B1, hB1_pos, hB1⟩ := exists_schwartz_Ck_bound bS 1
  obtain ⟨B2, hB2_pos, hB2⟩ := exists_schwartz_Ck_bound bS 2
  let M0 : ℝ := B0 * C0
  let M2 : ℝ := B2 * C0 + 2 * B1 * C1 + B0 * (C2 + C1)
  have hM0_pos : 0 < M0 := by positivity
  have hM2_pos : 0 < M2 := by positivity
  let C_sep : ℝ := max (10 * M0) (10 * M2)
  refine ⟨C_sep, lt_of_lt_of_le (by positivity) (le_max_left _ _), ?_⟩
  intro y ξ
  let F : ℝ → ℂ := 𝓕 (dispPhiS : ℝ → ℂ)
  have hF_sm : ContDiff ℝ (⊤ : ℕ∞) F := by
    have heq : F = (𝓕 dispPhiS : 𝓢(ℝ, ℂ)) := by
      funext u; exact (SchwartzMap.fourier_coe dispPhiS) ▸ rfl
    rw [heq]; exact (𝓕 dispPhiS).smooth (⊤ : ℕ∞)
  have hF0 : ∀ u : ℝ, ‖F u‖ ≤ C0 := fun u => by
    have h := hC0 u; simpa only [iteratedDeriv_zero, pow_zero, div_one] using h
  have hF1 : ∀ u : ℝ, ‖deriv F u‖ * |u| ≤ C1 := fun u => by
    have h := hC1 u; rw [iteratedDeriv_one, pow_one] at h
    calc ‖deriv F u‖ * |u| ≤ (C1 / (1 + |u|)) * |u| := mul_le_mul_of_nonneg_right h (abs_nonneg u)
      _ = C1 * (|u| / (1 + |u|)) := by ring
      _ ≤ C1 * 1 := mul_le_mul_of_nonneg_left ((div_le_one (by positivity)).mpr (by linarith)) hC1_pos.le
      _ = C1 := mul_one C1
  have hF2 : ∀ u : ℝ, ‖deriv (deriv F) u‖ * |u| ^ 2 ≤ C2 := fun u => by
    have h := hC2 u; rw [iteratedDeriv_succ, iteratedDeriv_one] at h
    calc ‖deriv (deriv F) u‖ * |u| ^ 2
        ≤ (C2 / (1 + |u|) ^ 2) * |u| ^ 2 := mul_le_mul_of_nonneg_right h (sq_nonneg _)
      _ = C2 * (|u| ^ 2 / (1 + |u|) ^ 2) := by ring
      _ ≤ C2 * 1 := mul_le_mul_of_nonneg_left
          ((div_le_one (by positivity)).mpr (pow_le_pow_left₀ (abs_nonneg _) (by linarith) 2)) hC2_pos.le
      _ = C2 := mul_one C2
  let Φ : ℝ → ℂ := fun v => mellinSepS y v
  let g : ℝ → ℂ := fun v => F (y * Real.exp (-v))
  have hΦ_eq : Φ = fun v => (bS : ℝ → ℂ) v * g v := by funext v; exact mellinSepS_apply y v
  have hΦ_sm : ContDiff ℝ (⊤ : ℕ∞) Φ := (mellinSepS y).smooth (⊤ : ℕ∞)
  have hg_sm : ContDiff ℝ (⊤ : ℕ∞) g := hF_sm.comp (contDiff_const.mul (Real.contDiff_exp.comp contDiff_neg))
  have hb_sm : ContDiff ℝ (⊤ : ℕ∞) (bS : ℝ → ℂ) := bS.smooth (⊤ : ℕ∞)
  have harg_deriv : ∀ v : ℝ, HasDerivAt (fun t : ℝ => y * Real.exp (-t)) (-(y * Real.exp (-v))) v := by
    intro v
    have h1 : HasDerivAt (fun t : ℝ => -t) (-1 : ℝ) v := (hasDerivAt_id v).neg
    have h2 : HasDerivAt (fun t : ℝ => Real.exp (-t)) (Real.exp (-v) * (-1)) v := h1.exp
    simpa [mul_comm, mul_left_comm, mul_assoc] using h2.const_mul y
  have hg_deriv : ∀ v : ℝ, HasDerivAt g (deriv F (y * Real.exp (-v)) * ((-(y * Real.exp (-v)) : ℝ) : ℂ)) v := by
    intro v
    have h1 : HasDerivAt F (deriv F (y * Real.exp (-v))) (y * Real.exp (-v)) :=
      (hF_sm.differentiable (by decide) _).hasDerivAt
    have h2 := h1.scomp v (harg_deriv v)
    have heq : (-(y * Real.exp (-v))) • deriv F (y * Real.exp (-v)) =
        deriv F (y * Real.exp (-v)) * ((-(y * Real.exp (-v)) : ℝ) : ℂ) := by
      rw [Complex.real_smul]; ring
    exact heq ▸ h2
  have hg'_eq : deriv g = fun v : ℝ => deriv F (y * Real.exp (-v)) * ((-(y * Real.exp (-v)) : ℝ) : ℂ) := by
    funext v; exact (hg_deriv v).deriv
  have hg''_deriv : ∀ v : ℝ, HasDerivAt (deriv g)
      (deriv (deriv F) (y * Real.exp (-v)) * (((y * Real.exp (-v)) ^ 2 : ℝ) : ℂ) +
       deriv F (y * Real.exp (-v)) * (((y * Real.exp (-v)) : ℝ) : ℂ)) v := by
    intro v
    rw [hg'_eq]
    have hF1_sm : ContDiff ℝ 1 (deriv F) := (contDiff_succ_iff_deriv (n := 1)).mp (hF_sm.of_le (by decide)) |>.2.2
    have hd1 : HasDerivAt (fun t : ℝ => deriv F (y * Real.exp (-t)))
        (deriv (deriv F) (y * Real.exp (-v)) * ((-(y * Real.exp (-v)) : ℝ) : ℂ)) v := by
      have ha : HasDerivAt (deriv F) (deriv (deriv F) (y * Real.exp (-v))) (y * Real.exp (-v)) :=
        (hF1_sm.differentiable (by decide) _).hasDerivAt
      have h2 := ha.scomp v (harg_deriv v)
      have heq : (-(y * Real.exp (-v))) • deriv (deriv F) (y * Real.exp (-v)) =
          deriv (deriv F) (y * Real.exp (-v)) * ((-(y * Real.exp (-v)) : ℝ) : ℂ) := by
        rw [Complex.real_smul]; ring
      exact heq ▸ h2
    have hd2 : HasDerivAt (fun t : ℝ => ((-(y * Real.exp (-t)) : ℝ) : ℂ))
        (((y * Real.exp (-v) : ℝ) : ℂ)) v := by
      have ha : HasDerivAt (fun t : ℝ => -(y * Real.exp (-t))) (y * Real.exp (-v)) v := by
        have h := (harg_deriv v).neg; rwa [neg_neg] at h
      exact ha.ofReal_comp
    have hmul := hd1.mul hd2
    convert hmul using 1; push_cast; ring
  have hΦ0_bd : ∀ v : ℝ, ‖Φ v‖ ≤ M0 := fun v => by
    rw [hΦ_eq, norm_mul]
    have hb0 : ‖(bS : ℝ → ℂ) v‖ ≤ B0 := by simpa only [iteratedDeriv_zero] using hB0 0 le_rfl v
    exact mul_le_mul hb0 (hF0 _) (norm_nonneg _) hB0_pos.le
  have hg1_bd : ∀ v : ℝ, ‖deriv g v‖ ≤ C1 := fun v => by
    rw [hg'_eq, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_neg]; exact hF1 (y * Real.exp (-v))
  have hg2_bd : ∀ v : ℝ, ‖deriv (deriv g) v‖ ≤ C2 + C1 := fun v => by
    rw [(hg''_deriv v).deriv]
    calc ‖deriv (deriv F) (y * Real.exp (-v)) * (((y * Real.exp (-v)) ^ 2 : ℝ) : ℂ) +
            deriv F (y * Real.exp (-v)) * (((y * Real.exp (-v)) : ℝ) : ℂ)‖
        ≤ ‖deriv (deriv F) (y * Real.exp (-v))‖ * |y * Real.exp (-v)| ^ 2 +
          ‖deriv F (y * Real.exp (-v))‖ * |y * Real.exp (-v)| := by
          refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
          · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_pow, sq_abs]
          · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      _ ≤ C2 + C1 := add_le_add (hF2 _) (hF1 _)
  have hΦ'_eq : deriv Φ = fun v : ℝ => deriv (bS : ℝ → ℂ) v * g v + (bS : ℝ → ℂ) v * deriv g v := by
    funext v; rw [hΦ_eq]
    exact ((hb_sm.differentiable (by decide) v).hasDerivAt.mul
      (hg_sm.differentiable (by decide) v).hasDerivAt).deriv
  have hΦ''_eq : deriv (deriv Φ) = fun v : ℝ =>
      deriv (deriv (bS : ℝ → ℂ)) v * g v + 2 * deriv (bS : ℝ → ℂ) v * deriv g v +
      (bS : ℝ → ℂ) v * deriv (deriv g) v := by
    funext v; rw [hΦ'_eq]
    have hb1_sm : ContDiff ℝ 1 (deriv (bS : ℝ → ℂ)) := (contDiff_succ_iff_deriv (n := 1)).mp (hb_sm.of_le (by decide)) |>.2.2
    have hg1_sm : ContDiff ℝ 1 (deriv g) := (contDiff_succ_iff_deriv (n := 1)).mp (hg_sm.of_le (by decide)) |>.2.2
    have h1 := (hb1_sm.differentiable (by decide) v).hasDerivAt.mul (hg_sm.differentiable (by decide) v).hasDerivAt
    have h2 := (hb_sm.differentiable (by decide) v).hasDerivAt.mul (hg1_sm.differentiable (by decide) v).hasDerivAt
    exact (h1.add h2).deriv.trans (by ring)
  have hΦ2_bd : ∀ v : ℝ, ‖deriv (deriv Φ) v‖ ≤ M2 := fun v => by
    rw [hΦ''_eq]
    have hb0 : ‖(bS : ℝ → ℂ) v‖ ≤ B0 := by simpa only [iteratedDeriv_zero] using hB0 0 le_rfl v
    have hb1 : ‖deriv (bS : ℝ → ℂ) v‖ ≤ B1 := by simpa only [iteratedDeriv_one] using hB1 1 le_rfl v
    have hb2 : ‖deriv (deriv (bS : ℝ → ℂ)) v‖ ≤ B2 := by
      simpa only [iteratedDeriv_succ, iteratedDeriv_one, iteratedDeriv_zero] using hB2 2 le_rfl v
    calc ‖deriv (deriv (bS : ℝ → ℂ)) v * g v + 2 * deriv (bS : ℝ → ℂ) v * deriv g v +
            (bS : ℝ → ℂ) v * deriv (deriv g) v‖
        ≤ ‖deriv (deriv (bS : ℝ → ℂ)) v * g v‖ + ‖2 * deriv (bS : ℝ → ℂ) v * deriv g v‖ +
            ‖(bS : ℝ → ℂ) v * deriv (deriv g) v‖ :=
          (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      _ ≤ B2 * C0 + 2 * B1 * C1 + B0 * (C2 + C1) := by
          refine add_le_add (add_le_add ?_ ?_) ?_
          · rw [norm_mul]; exact mul_le_mul hb2 (hF0 _) (norm_nonneg _) hB2_pos.le
          · rw [norm_mul, norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num, mul_assoc]
            exact (mul_le_mul_of_nonneg_left (mul_le_mul hb1 (hg1_bd v) (norm_nonneg _) hB1_pos.le)
              (by norm_num : (0 : ℝ) ≤ 2)).trans_eq (by ring)
          · rw [norm_mul]; exact mul_le_mul hb0 (hg2_bd v) (norm_nonneg _) hB0_pos.le
  have hsuppΦ : ∀ v ∉ Set.Icc (-1 : ℝ) 4, Φ v = 0 := fun v hv => mellinSepS_eq_zero_of_not_mem y hv
  have hsupp_of_open : ∀ (f : ℝ → ℂ), (∀ v ∉ Set.Icc (-1 : ℝ) 4, f v = 0) →
      ∀ v ∉ Set.Icc (-1 : ℝ) 4, deriv f v = 0 := by
    intro f hf v hv
    have hopen : IsOpen (Set.Icc (-1 : ℝ) 4)ᶜ := isClosed_Icc.isOpen_compl
    have hev : f =ᶠ[nhds v] 0 := Filter.eventually_of_mem (hopen.mem_nhds hv) fun t ht => hf t ht
    rw [hev.deriv_eq]; exact deriv_const v (0 : ℂ)
  have hsuppΦ1 : ∀ v ∉ Set.Icc (-1 : ℝ) 4, deriv Φ v = 0 := hsupp_of_open Φ hsuppΦ
  have hsuppΦ2 : ∀ v ∉ Set.Icc (-1 : ℝ) 4, deriv (deriv Φ) v = 0 := hsupp_of_open (deriv Φ) hsuppΦ1
  have hbound_int : ∀ {h : ℝ → ℂ} {M : ℝ}, 0 ≤ M → Continuous h →
      (∀ v ∉ Set.Icc (-1 : ℝ) 4, h v = 0) → (∀ v, ‖h v‖ ≤ M) →
      ‖∫ v : ℝ, h v‖ ≤ 5 * M := by
    intro h M _ _ hsupp hbd
    have hsplit : (∫ v : ℝ, h v) = ∫ v in Set.Icc (-1 : ℝ) 4, h v := by
      symm; refine setIntegral_eq_integral_of_forall_compl_eq_zero fun v hv => hsupp v hv
    rw [hsplit]
    have hvol : volume.real (Set.Icc (-1 : ℝ) 4) = 5 := by
      rw [Measure.real_def, Real.volume_Icc, ENNReal.toReal_ofReal (by norm_num)]; norm_num
    refine (norm_setIntegral_le_of_norm_le_const
      (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top) (fun v _ => hbd v)).trans_eq ?_
    rw [hvol, mul_comm]
  let eξ : ℝ → ℂ := fun v => Complex.exp (-(2 * Real.pi * Complex.I * (v : ℂ) * (ξ : ℂ)))
  have heξ_norm : ∀ v : ℝ, ‖eξ v‖ = 1 := fun v => by
    dsimp only [eξ]
    rw [show -(2 * Real.pi * Complex.I * (v : ℂ) * (ξ : ℂ)) = (((-(2 * Real.pi * v * ξ) : ℝ) : ℂ) * Complex.I) by
      push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  have heξ_cont : Continuous eξ := by dsimp only [eξ]; fun_prop
  have hF_eq : 𝓕 (mellinSepS y : ℝ → ℂ) ξ = ∫ v : ℝ, eξ v * Φ v := by
    rw [Real.fourier_eq']
    refine integral_congr_ae (Filter.Eventually.of_forall fun v => ?_)
    change Complex.exp (↑(-2 * Real.pi * (ξ * v)) * Complex.I) * Φ v = eξ v * Φ v
    dsimp only [eξ]; congr 2; push_cast; ring
  have hbd0 : ‖𝓕 (mellinSepS y : ℝ → ℂ) ξ‖ ≤ 5 * M0 := by
    rw [hF_eq]
    exact hbound_int hM0_pos.le (heξ_cont.mul hΦ_sm.continuous)
      (fun v hv => by simp [hsuppΦ v hv])
      (fun v => by rw [norm_mul, heξ_norm, one_mul]; exact hΦ0_bd v)
  by_cases hξ : |ξ| ≤ 1
  · have h12 : 1 + ξ ^ 2 ≤ 2 := by
      have : ξ ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg ξ]
      linarith
    calc ‖𝓕 (mellinSepS y : ℝ → ℂ) ξ‖ ≤ 5 * M0 := hbd0
      _ = 10 * M0 / 2 := by ring
      _ ≤ 10 * M0 / (1 + ξ ^ 2) := div_le_div_of_nonneg_left (by positivity) (by positivity) h12
      _ ≤ C_sep / (1 + ξ ^ 2) := div_le_div_of_nonneg_right (le_max_left _ _) (by positivity)
  · push Not at hξ
    have hξ_ne : ξ ≠ 0 := by intro h0; subst h0; simp at hξ; linarith
    let c : ℂ := -(2 * Real.pi * Complex.I * (ξ : ℂ))
    have hc_ne : c ≠ 0 := by
      dsimp only [c]
      refine neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) ?_) Complex.I_ne_zero) ?_)
      · exact_mod_cast Real.pi_ne_zero
      · exact_mod_cast hξ_ne
    have heξ_deriv : ∀ v : ℝ, HasDerivAt (fun t : ℝ => c⁻¹ * eξ t) (eξ v) v := by
      intro v
      have h1 : HasDerivAt (fun t : ℝ => c * (t : ℂ)) c v := by
        have hid : HasDerivAt (fun t : ℝ => (t : ℂ)) (1 : ℂ) v := (hasDerivAt_id v).ofReal_comp
        simpa [mul_one] using hid.const_mul c
      have h2 : HasDerivAt eξ (eξ v * c) v := by
        have heq : eξ = fun t : ℝ => Complex.exp (c * (t : ℂ)) := by funext t; dsimp only [eξ, c]; congr 1; ring
        rw [heq]; exact h1.cexp
      have h3 := h2.const_mul c⁻¹
      convert h3 using 1; field_simp [hc_ne]
    have hsm1 : ContDiff ℝ 1 (deriv Φ) := (contDiff_succ_iff_deriv (n := 1)).mp (hΦ_sm.of_le (by decide)) |>.2.2
    have hcont2 : Continuous (deriv (deriv Φ)) := hsm1.continuous_deriv le_rfl
    have hint_g : ∀ {h : ℝ → ℂ}, Continuous h → (∀ v ∉ Set.Icc (-1 : ℝ) 4, h v = 0) →
        Integrable (h * eξ) ∧ Integrable (h * fun t => c⁻¹ * eξ t) := by
      intro h hcont hs
      have h1 : HasCompactSupport (h * eξ) :=
        HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := (-1 : ℝ)) (b := 4))
          fun v hv => by by_contra hn; exact hv (by simp [Pi.mul_apply, hs v hn])
      have h2 : HasCompactSupport (h * fun t => c⁻¹ * eξ t) :=
        HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := (-1 : ℝ)) (b := 4))
          fun v hv => by by_contra hn; exact hv (by simp [Pi.mul_apply, hs v hn])
      exact ⟨(hcont.mul heξ_cont).integrable_of_hasCompactSupport h1,
        (hcont.mul (continuous_const.mul heξ_cont)).integrable_of_hasCompactSupport h2⟩
    have hibp1 : (∫ v : ℝ, Φ v * eξ v) = - ∫ v : ℝ, deriv Φ v * (c⁻¹ * eξ v) :=
      integral_mul_deriv_eq_deriv_mul_of_integrable
        (fun v _ => (hΦ_sm.differentiable (by decide) v).hasDerivAt)
        (fun v _ => heξ_deriv v)
        (hint_g hΦ_sm.continuous hsuppΦ).1 (hint_g hsm1.continuous hsuppΦ1).2
        (hint_g hΦ_sm.continuous hsuppΦ).2
    have hibp2 : (∫ v : ℝ, deriv Φ v * eξ v) = - ∫ v : ℝ, deriv (deriv Φ) v * (c⁻¹ * eξ v) :=
      integral_mul_deriv_eq_deriv_mul_of_integrable
        (fun v _ => (hsm1.differentiable (by decide) v).hasDerivAt)
        (fun v _ => heξ_deriv v)
        (hint_g hsm1.continuous hsuppΦ1).1 (hint_g hcont2 hsuppΦ2).2
        (hint_g hsm1.continuous hsuppΦ1).2
    have hF_ibp : 𝓕 (mellinSepS y : ℝ → ℂ) ξ = (c⁻¹) ^ 2 * ∫ v : ℝ, eξ v * deriv (deriv Φ) v := by
      rw [hF_eq]
      have hcomm1 : (∫ v : ℝ, eξ v * Φ v) = ∫ v : ℝ, Φ v * eξ v :=
        integral_congr_ae (Filter.Eventually.of_forall fun v => mul_comm _ _)
      rw [hcomm1, hibp1]
      have hpull1 : (∫ v : ℝ, deriv Φ v * (c⁻¹ * eξ v)) = c⁻¹ * ∫ v : ℝ, deriv Φ v * eξ v := by
        rw [← integral_const_mul]; exact integral_congr_ae (Filter.Eventually.of_forall fun v => by ring)
      rw [hpull1, hibp2]
      have hpull2 : (∫ v : ℝ, deriv (deriv Φ) v * (c⁻¹ * eξ v)) =
          c⁻¹ * ∫ v : ℝ, eξ v * deriv (deriv Φ) v := by
        rw [← integral_const_mul]; exact integral_congr_ae (Filter.Eventually.of_forall fun v => by ring)
      rw [hpull2]; ring
    have hbd2 : ‖∫ v : ℝ, eξ v * deriv (deriv Φ) v‖ ≤ 5 * M2 :=
      hbound_int hM2_pos.le (heξ_cont.mul hcont2) (fun v hv => by simp [hsuppΦ2 v hv])
        (fun v => by rw [norm_mul, heξ_norm, one_mul]; exact hΦ2_bd v)
    have hc_norm : ‖c‖ = 2 * Real.pi * |ξ| := by
      dsimp only [c]
      rw [norm_neg, norm_mul, norm_mul, norm_mul, Complex.norm_I, mul_one,
        show ‖(2 : ℂ)‖ = 2 by norm_num, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
        Real.norm_eq_abs, abs_of_pos Real.pi_pos]
    have h4pi2 : (1 : ℝ) ≤ 4 * Real.pi ^ 2 := by
      have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three; nlinarith only [hpi]
    have h12 : 1 + ξ ^ 2 ≤ 2 * ξ ^ 2 := by
      have : (1 : ℝ) < ξ ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg ξ]
      linarith
    calc ‖𝓕 (mellinSepS y : ℝ → ℂ) ξ‖
        = ‖c‖⁻¹ ^ 2 * ‖∫ v : ℝ, eξ v * deriv (deriv Φ) v‖ := by rw [hF_ibp, norm_mul, norm_pow, norm_inv]
      _ ≤ (4 * Real.pi ^ 2 * ξ ^ 2)⁻¹ * (5 * M2) := by
          rw [hc_norm]
          have hsq : (2 * Real.pi * |ξ|) ^ 2 = 4 * Real.pi ^ 2 * ξ ^ 2 := by
            rw [mul_pow, mul_pow, sq_abs]; ring
          rw [inv_pow, hsq]; exact mul_le_mul_of_nonneg_left hbd2 (by positivity)
      _ ≤ (1 * ξ ^ 2)⁻¹ * (5 * M2) := by
          refine mul_le_mul_of_nonneg_right (inv_anti₀ (by positivity) ?_) (by positivity)
          nlinarith only [h4pi2, sq_nonneg ξ]
      _ = 10 * M2 / (2 * ξ ^ 2) := by ring
      _ ≤ 10 * M2 / (1 + ξ ^ 2) := div_le_div_of_nonneg_left (by positivity) (by positivity) h12
      _ ≤ C_sep / (1 + ξ ^ 2) := div_le_div_of_nonneg_right (le_max_right _ _) (by positivity)

/-! ### 3. Complete `S_3 - M_3` bound (`stage1S3Bfi_sub_M3_bound`) -/

/-- For `d, r₁, r₂ ≥ 1`, `d.Coprime a.natAbs`, `k₁.Coprime (d * r₁)`, `k₂.Coprime (d * r₂)`,
`k₁ % d = k₂ % d`: evaluating the smooth `m`-sum in `stage1S3Bfi` via Möbius + CRT + uniform
1-var Poisson gives the exact `stage1M3Bfi` density plus error `≤ C_p * τ(r₁ * r₂)`. -/
theorem stage1S3Bfi_inner_m_bound {C_p : ℝ} (hC_p : 0 < C_p)
    (hPois : ∀ (M₁ q : ℕ) (b : ℤ), 1 ≤ M₁ → 1 ≤ q →
      ‖(∑ m ∈ (Finset.Icc 1 (3 * M₁)).filter (fun m : ℕ => (m : ℤ) ≡ b [ZMOD q]),
          dispPhiS ((m : ℝ) / (M₁ : ℝ))) -
        ((((M₁ : ℝ) / (q : ℝ)) : ℝ) : ℂ) * 𝓕 (dispPhiS : ℝ → ℂ) 0‖ ≤ C_p)
    {a : ℤ} {M₁ d r₁ r₂ k₁ k₂ : ℕ}
    (hM₁ : 1 ≤ M₁) (hd : 1 ≤ d) (hr₁ : 1 ≤ r₁) (hr₂ : 1 ≤ r₂)
    (hda : d.Coprime a.natAbs) (hk₁ : k₁.Coprime (d * r₁)) (hk₂ : k₂.Coprime (d * r₂))
    (hmod : k₁ % d = k₂ % d) :
    ‖(∑ m ∈ Finset.Icc 1 (3 * M₁),
        if ((d : ℤ) ∣ (((m * k₁ : ℕ) : ℤ) - a)) ∧ Nat.Coprime (m * k₁) r₁ ∧
           ((d : ℤ) ∣ (((m * k₂ : ℕ) : ℤ) - a)) ∧ Nat.Coprime (m * k₂) r₂ then
          dispPhiS ((m : ℝ) / (M₁ : ℝ)) else 0) -
      (M₁ : ℂ) * 𝓕 (dispPhiS : ℝ → ℂ) 0 *
        ((Nat.totient (d * r₁ * r₂) : ℂ) / ((d : ℂ) * (r₁ : ℂ) * (r₂ : ℂ) * (Nat.totient d : ℂ)))‖ ≤
      C_p * ((r₁ * r₂).divisors.card : ℝ) := by
  have : NeZero d := ⟨by omega⟩
  have hk₁_d : k₁.Coprime d := hk₁.coprime_dvd_right (dvd_mul_right d r₁)
  have hk₁_r₁ : k₁.Coprime r₁ := hk₁.coprime_dvd_right (dvd_mul_left r₁ d)
  have hk₂_r₂ : k₂.Coprime r₂ := hk₂.coprime_dvd_right (dvd_mul_left r₂ d)
  let u₁ : (ZMod d)ˣ := ZMod.unitOfCoprime k₁ hk₁_d
  let x₁ : ℕ := ((a : ZMod d) * (↑u₁⁻¹ : ZMod d)).val
  have hx₁ : ((x₁ * k₁ : ℕ) : ℤ) ≡ a [ZMOD d] := by
    have hz : (((x₁ * k₁ : ℕ) : ℤ) : ZMod d) = (a : ZMod d) := by
      rw [Int.cast_natCast, Nat.cast_mul]; dsimp only [x₁]
      rw [ZMod.natCast_zmod_val, mul_assoc (a : ZMod d)]
      have hu : (↑u₁⁻¹ : ZMod d) * (k₁ : ZMod d) = 1 := by
        change (↑u₁⁻¹ : ZMod d) * (u₁ : ZMod d) = 1
        rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
      rw [hu, mul_one]
    exact (ZMod.intCast_eq_intCast_iff _ _ _).mp hz
  have hx₁_cop : x₁.Coprime d := (coprime_of_dvd_sub_int hda (dvd_sub_iff_modEqZ.mpr hx₁)).2
  have hcond_iff : ∀ m : ℕ,
      (((d : ℤ) ∣ (((m * k₁ : ℕ) : ℤ) - a)) ∧ Nat.Coprime (m * k₁) r₁ ∧
       ((d : ℤ) ∣ (((m * k₂ : ℕ) : ℤ) - a)) ∧ Nat.Coprime (m * k₂) r₂) ↔
      ((m : ℤ) ≡ (x₁ : ℤ) [ZMOD d] ∧ m.Coprime (r₁ * r₂)) := by
    intro m
    have h1 : ((d : ℤ) ∣ (((m * k₁ : ℕ) : ℤ) - a)) ↔ (m : ℤ) ≡ (x₁ : ℤ) [ZMOD d] := by
      rw [dvd_sub_iff_modEqZ]
      have ha_eq : ((m * k₁ : ℕ) : ℤ) ≡ a [ZMOD d] ↔ ((m * k₁ : ℕ) : ℤ) ≡ ((x₁ * k₁ : ℕ) : ℤ) [ZMOD d] :=
        ⟨fun h => h.trans hx₁.symm, fun h => h.trans hx₁⟩
      rw [ha_eq, Int.natCast_modEq_iff, Int.natCast_modEq_iff]
      exact ⟨fun h => Nat.ModEq.cancel_right_of_coprime hk₁_d.symm h, fun h => Nat.ModEq.mul_right k₁ h⟩
    have h2 : ((d : ℤ) ∣ (((m * k₁ : ℕ) : ℤ) - a)) → ((d : ℤ) ∣ (((m * k₂ : ℕ) : ℤ) - a)) := fun hm1 => by
      rw [dvd_sub_iff_modEqZ] at hm1 ⊢
      have hmk : ((m * k₂ : ℕ) : ℤ) ≡ ((m * k₁ : ℕ) : ℤ) [ZMOD d] :=
        Int.natCast_modEq_iff.mpr (Nat.ModEq.mul_left m hmod.symm)
      exact hmk.trans hm1
    have hcop1 : (m * k₁).Coprime r₁ ↔ m.Coprime r₁ :=
      ⟨fun h => h.coprime_dvd_left (dvd_mul_right m k₁), fun h => h.mul_left hk₁_r₁⟩
    have hcop2 : (m * k₂).Coprime r₂ ↔ m.Coprime r₂ :=
      ⟨fun h => h.coprime_dvd_left (dvd_mul_right m k₂), fun h => h.mul_left hk₂_r₂⟩
    rw [hcop1, hcop2, Nat.coprime_mul_iff_right]
    constructor
    · rintro ⟨hm1, hmr1, _, hmr2⟩; exact ⟨h1.mp hm1, hmr1, hmr2⟩
    · rintro ⟨hmx, hmr1, hmr2⟩
      have hm1 := h1.mpr hmx
      exact ⟨hm1, hmr1, h2 hm1, hmr2⟩
  have hS_eq : (∑ m ∈ Finset.Icc 1 (3 * M₁),
      if ((d : ℤ) ∣ (((m * k₁ : ℕ) : ℤ) - a)) ∧ Nat.Coprime (m * k₁) r₁ ∧
         ((d : ℤ) ∣ (((m * k₂ : ℕ) : ℤ) - a)) ∧ Nat.Coprime (m * k₂) r₂ then
        dispPhiS ((m : ℝ) / (M₁ : ℝ)) else 0) =
      ∑ e ∈ (r₁ * r₂).divisors.filter (fun e => e.Coprime d),
        ((ArithmeticFunction.moebius e : ℤ) : ℂ) *
          ∑ m ∈ (Finset.Icc 1 (3 * M₁)).filter (fun m : ℕ => (m : ℤ) ≡ (x₁ : ℤ) [ZMOD d] ∧ e ∣ m),
            dispPhiS ((m : ℝ) / (M₁ : ℝ)) := by
    have hstep1 : ∀ m ∈ Finset.Icc 1 (3 * M₁),
        (if ((d : ℤ) ∣ (((m * k₁ : ℕ) : ℤ) - a)) ∧ Nat.Coprime (m * k₁) r₁ ∧
            ((d : ℤ) ∣ (((m * k₂ : ℕ) : ℤ) - a)) ∧ Nat.Coprime (m * k₂) r₂ then
          dispPhiS ((m : ℝ) / (M₁ : ℝ)) else 0) =
        ∑ e ∈ (r₁ * r₂).divisors.filter (fun e => e.Coprime d),
          if (m : ℤ) ≡ (x₁ : ℤ) [ZMOD d] ∧ e ∣ m then
            ((ArithmeticFunction.moebius e : ℤ) : ℂ) * dispPhiS ((m : ℝ) / (M₁ : ℝ)) else 0 := by
      intro m _
      by_cases hmx : (m : ℤ) ≡ (x₁ : ℤ) [ZMOD d]
      · have hm_cop_d : m.Coprime d := by
          have hmmod : m % d = x₁ % d := Int.natCast_modEq_iff.mp hmx
          rw [Nat.Coprime, Nat.gcd_comm, Nat.gcd_rec, hmmod, ← Nat.gcd_rec, Nat.gcd_comm]
          exact hx₁_cop
        have hLHS : (if ((d : ℤ) ∣ (((m * k₁ : ℕ) : ℤ) - a)) ∧ Nat.Coprime (m * k₁) r₁ ∧
            ((d : ℤ) ∣ (((m * k₂ : ℕ) : ℤ) - a)) ∧ Nat.Coprime (m * k₂) r₂ then
            dispPhiS ((m : ℝ) / (M₁ : ℝ)) else 0) =
            (if m.Coprime (r₁ * r₂) then (1 : ℂ) else 0) * dispPhiS ((m : ℝ) / (M₁ : ℝ)) := by
          by_cases hc : m.Coprime (r₁ * r₂)
          · rw [ite_eq_left ((hcond_iff m).mpr ⟨hmx, hc⟩), ite_eq_left hc, one_mul]
          · rw [ite_eq_right (fun h => hc ((hcond_iff m).mp h).2), ite_eq_right hc, zero_mul]
        rw [hLHS, coprime_eq_sum_moebius_dvd m (r₁ * r₂) (Nat.mul_pos hr₁ hr₂), Finset.sum_mul]
        symm; rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun e _ => ?_
        by_cases hed : e.Coprime d
        · rw [ite_eq_left hed]
          by_cases hem : e ∣ m
          · rw [ite_eq_left ⟨hmx, hem⟩, ite_eq_left hem]
          · rw [ite_eq_right (fun h => hem h.2), ite_eq_right hem, zero_mul]
        · rw [ite_eq_right hed]
          have hnot : ¬ e ∣ m := fun hem => hed (hm_cop_d.coprime_dvd_left hem)
          rw [ite_eq_right hnot, zero_mul]
      · rw [ite_eq_right (fun h => hmx ((hcond_iff m).mp h).1)]
        symm; refine Finset.sum_eq_zero fun e _ => ite_eq_right (fun h => hmx h.1)
    rw [Finset.sum_congr rfl hstep1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [Finset.sum_filter, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => by split_ifs <;> ring
  have hM_eq : (M₁ : ℂ) * 𝓕 (dispPhiS : ℝ → ℂ) 0 *
      ((Nat.totient (d * r₁ * r₂) : ℂ) / ((d : ℂ) * (r₁ : ℂ) * (r₂ : ℂ) * (Nat.totient d : ℂ))) =
      ∑ e ∈ (r₁ * r₂).divisors.filter (fun e => e.Coprime d),
        ((ArithmeticFunction.moebius e : ℤ) : ℂ) *
          (((((M₁ : ℝ) / ((d * e : ℕ) : ℝ)) : ℝ) : ℂ) * 𝓕 (dispPhiS : ℝ → ℂ) 0) := by
    have hmoeb := moebius_inv_sum_coprime_eq_totient_ratio hd (Nat.mul_pos hr₁ hr₂)
    have hrew : (∑ e ∈ (r₁ * r₂).divisors.filter (fun e => e.Coprime d),
        ((ArithmeticFunction.moebius e : ℤ) : ℂ) *
          (((((M₁ : ℝ) / ((d * e : ℕ) : ℝ)) : ℝ) : ℂ) * 𝓕 (dispPhiS : ℝ → ℂ) 0)) =
        ((M₁ : ℂ) / (d : ℂ)) * 𝓕 (dispPhiS : ℝ → ℂ) 0 *
          ∑ e ∈ (r₁ * r₂).divisors.filter (fun e => e.Coprime d),
            ((ArithmeticFunction.moebius e : ℤ) : ℂ) / (e : ℂ) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun e _ => by push_cast; ring
    rw [hrew, hmoeb, mul_assoc d r₁ r₂]; push_cast; ring
  rw [hS_eq, hM_eq, ← Finset.sum_sub_distrib]
  calc ‖∑ e ∈ (r₁ * r₂).divisors.filter (fun e => e.Coprime d),
          (((ArithmeticFunction.moebius e : ℤ) : ℂ) *
            ∑ m ∈ (Finset.Icc 1 (3 * M₁)).filter (fun m : ℕ => (m : ℤ) ≡ (x₁ : ℤ) [ZMOD d] ∧ e ∣ m),
              dispPhiS ((m : ℝ) / (M₁ : ℝ)) -
           ((ArithmeticFunction.moebius e : ℤ) : ℂ) *
            (((((M₁ : ℝ) / ((d * e : ℕ) : ℝ)) : ℝ) : ℂ) * 𝓕 (dispPhiS : ℝ → ℂ) 0))‖
      ≤ ∑ e ∈ (r₁ * r₂).divisors.filter (fun e => e.Coprime d),
          ‖((ArithmeticFunction.moebius e : ℤ) : ℂ) *
            ((∑ m ∈ (Finset.Icc 1 (3 * M₁)).filter (fun m : ℕ => (m : ℤ) ≡ (x₁ : ℤ) [ZMOD d] ∧ e ∣ m),
              dispPhiS ((m : ℝ) / (M₁ : ℝ))) -
             ((((M₁ : ℝ) / ((d * e : ℕ) : ℝ)) : ℝ) : ℂ) * 𝓕 (dispPhiS : ℝ → ℂ) 0)‖ := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun e _ => by rw [mul_sub])
    _ ≤ ∑ _e ∈ (r₁ * r₂).divisors.filter (fun e => e.Coprime d), C_p := by
        refine Finset.sum_le_sum fun e he => ?_
        obtain ⟨hedvd, hecop⟩ := Finset.mem_filter.mp he
        have he_pos : 1 ≤ e := Nat.pos_of_mem_divisors hedvd
        have hbez : (d : ℤ) * Nat.gcdA d e + (e : ℤ) * Nat.gcdB d e = 1 := by
          have h := Nat.gcd_eq_gcd_ab d e; rw [hecop.symm.gcd_eq_one, Nat.cast_one] at h; linarith only [h]
        let b_e : ℤ := (x₁ : ℤ) * (e : ℤ) * Nat.gcdB d e
        have hfilt : (Finset.Icc 1 (3 * M₁)).filter (fun m : ℕ => (m : ℤ) ≡ (x₁ : ℤ) [ZMOD d] ∧ e ∣ m) =
            (Finset.Icc 1 (3 * M₁)).filter (fun m : ℕ => (m : ℤ) ≡ b_e [ZMOD ((d * e : ℕ) : ℤ)]) := by
          ext m; simp only [Finset.mem_filter]; refine and_congr_right fun _ => ?_
          rw [Int.modEq_iff_dvd, Int.modEq_iff_dvd]
          have hd_b : ((d : ℤ)) ∣ b_e - (x₁ : ℤ) := ⟨-(x₁ : ℤ) * Nat.gcdA d e, by dsimp only [b_e]; nlinarith only [hbez]⟩
          have he_b : (e : ℤ) ∣ b_e := ⟨(x₁ : ℤ) * Nat.gcdB d e, by dsimp only [b_e]; ring⟩
          constructor
          · rintro ⟨hmd, hem⟩
            have hmd' : (d : ℤ) ∣ b_e - (m : ℤ) := by
              have : b_e - (m : ℤ) = (b_e - (x₁ : ℤ)) + ((x₁ : ℤ) - (m : ℤ)) := by ring
              rw [this]; exact dvd_add hd_b hmd
            have hme' : (e : ℤ) ∣ b_e - (m : ℤ) := dvd_sub he_b (Int.natCast_dvd_natCast.mpr hem)
            push_cast; exact hecop.symm.isCoprime.mul_dvd hmd' hme'
          · intro hde; push_cast at hde
            have h1 : (d : ℤ) ∣ b_e - (m : ℤ) := dvd_trans (dvd_mul_right (d : ℤ) (e : ℤ)) hde
            have h2 : (e : ℤ) ∣ b_e - (m : ℤ) := dvd_trans (dvd_mul_left (e : ℤ) (d : ℤ)) hde
            refine ⟨?_, ?_⟩
            · have : (x₁ : ℤ) - (m : ℤ) = (b_e - (m : ℤ)) - (b_e - (x₁ : ℤ)) := by ring
              rw [this]; exact dvd_sub h1 hd_b
            · have : (e : ℤ) ∣ (m : ℤ) := by
                have hm_eq : (m : ℤ) = b_e - (b_e - (m : ℤ)) := by ring
                rw [hm_eq]; exact dvd_sub he_b h2
              exact Int.natCast_dvd_natCast.mp this
        rw [hfilt, norm_mul]
        have hμ1 : ‖((ArithmeticFunction.moebius e : ℤ) : ℂ)‖ ≤ 1 := by
          rw [Complex.norm_intCast]; exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := e)
        calc ‖((ArithmeticFunction.moebius e : ℤ) : ℂ)‖ * _
            ≤ 1 * C_p := mul_le_mul hμ1 (hPois M₁ (d * e) b_e hM₁ (Nat.mul_pos hd he_pos))
              (norm_nonneg _) zero_le_one
          _ = C_p := one_mul C_p
    _ = (((r₁ * r₂).divisors.filter (fun e => e.Coprime d)).card : ℝ) * C_p := by simp
    _ ≤ ((r₁ * r₂).divisors.card : ℝ) * C_p :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_filter_le _ _) hC_p.le
    _ = C_p * ((r₁ * r₂).divisors.card : ℝ) := mul_comm _ _

set_option maxHeartbeats 1000000 in
/-- Complete proof of `stage1S3Bfi - stage1M3Bfi` bound (`≤ (1/16) * (M₁ K₁² / D₁) * X^(-ε/40)`)
for normalized `‖β k‖ ≤ 1`, `|γr r| ≤ 1`, valid all the way up to `K₂ ≤ 16 * X^(1/2)`! -/
theorem stage1S3Bfi_sub_M3_bound {a : ℤ} {ε : ℝ} (hε : 0 < ε) (hε_le : ε ≤ 1 / 100) :
    ∃ (X₀ : ℝ), Real.exp 2000 ≤ X₀ ∧
      ∀ (X : ℕ), X₀ ≤ (X : ℝ) →
        ∀ (M₁ M₂ K₁ K₂ D₁ D₂ R₁ R₂ : ℕ),
          1 ≤ M₁ → M₁ ≤ M₂ → M₂ ≤ 2 * M₁ →
          1 ≤ K₁ → K₁ ≤ K₂ → K₂ ≤ 2 * K₁ →
          (K₂ : ℝ) ≤ 16 * (X : ℝ) ^ ((1 : ℝ) / 2) →
          (X : ℝ) ^ (1 - ε / 40) ≤ ((M₁ * K₁ : ℕ) : ℝ) →
          1 ≤ D₁ → D₁ ≤ D₂ → D₂ ≤ 2 * D₁ →
          1 ≤ R₁ → R₁ ≤ R₂ → R₂ ≤ 2 * R₁ →
          (D₂ : ℝ) ≤ (K₁ : ℝ) / (X : ℝ) ^ (ε / 10) →
          ((D₂ * R₂ : ℕ) : ℝ) ≤ 2 * (X : ℝ) ^ ((4 : ℝ) / 7 - ε) →
          ∀ (β : ℕ → ℂ) (γr : ℕ → ℝ),
            (∀ k ∈ Finset.Icc K₁ K₂, ‖β k‖ ≤ 1) →
            (∀ r, |γr r| ≤ 1) →
            let Dset := (Finset.Icc D₁ D₂).filter (fun d => Odd d ∧ Nat.Coprime d a.natAbs)
            let Rset := (Finset.Icc R₁ R₂).filter (fun r => Odd r ∧ Nat.Coprime r a.natAbs)
            ‖stage1S3Bfi a M₁ Dset Rset γr K₁ K₂ β -
              stage1M3Bfi M₁ Dset Rset γr K₁ K₂ β‖ ≤
              (1 / 16 : ℝ) * (((M₁ : ℝ) * (K₁ : ℝ) ^ 2) / (D₁ : ℝ)) * (X : ℝ) ^ (-(ε / 40)) := by
  obtain ⟨C_p, hC_p, hPois⟩ := exists_uniform_poisson_Icc_modEq_error_bfi
  let η : ℝ := ε / 2000
  have hη : 0 < η := by dsimp only [η]; positivity
  obtain ⟨Cdiv, hCdiv_pos, hDiv⟩ := exists_divisors_card_le_rpow (η := η) hη
  let Cconst : ℝ := 16 * 80 * 256 * C_p * Cdiv ^ 4 * (4 : ℝ) ^ (4 * η)
  have hCconst_pos : 0 < Cconst := by positivity
  let X₀ : ℝ := max (Real.exp 2000) (max (Cconst ^ (⌈40 / ε⌉₊ + 1)) 2)
  refine ⟨X₀, le_max_left _ _, ?_⟩
  intro X hX M₁ M₂ K₁ K₂ D₁ D₂ R₁ R₂
    hM₁ _hM _hM₂ hK₁ hK hK₂ hK_hi hMK_lo
    hD₁ hD hD₂ hR₁ hR hR₂ hD_hi hDR_hi
    β γr hβ1 hγr Dset Rset
  have hX_exp : Real.exp 2000 ≤ (X : ℝ) := (le_max_left _ _).trans hX
  have hX_C : Cconst ^ (⌈40 / ε⌉₊ + 1) ≤ (X : ℝ) := ((le_max_left _ _).trans (le_max_right _ _)).trans hX
  have hXpos : (0 : ℝ) < (X : ℝ) := lt_of_lt_of_le (Real.exp_pos 2000) hX_exp
  have hX1 : (1 : ℝ) ≤ (X : ℝ) := by linarith [Real.add_one_le_exp (2000 : ℝ)]
  have hM₁_pos : (0 : ℝ) < (M₁ : ℝ) := by positivity
  have hK₁_pos : (0 : ℝ) < (K₁ : ℝ) := by positivity
  have hD₁_pos : (0 : ℝ) < (D₁ : ℝ) := by positivity
  have hR₁_pos : (0 : ℝ) < (R₁ : ℝ) := by positivity
  -- Rewrite `stage1S3Bfi - stage1M3Bfi` term-by-term over `(d, r₁, r₂, k₁, k₂)`.
  have hdiff_eq : stage1S3Bfi a M₁ Dset Rset γr K₁ K₂ β -
      stage1M3Bfi M₁ Dset Rset γr K₁ K₂ β =
      ∑ d ∈ Dset, ∑ r₁ ∈ Rset, ∑ r₂ ∈ Rset,
        ((γr r₁ * γr r₂ : ℝ) : ℂ) *
          ((Nat.totient d : ℂ) / (Nat.totient (d * r₁) : ℂ)) *
          ((Nat.totient d : ℂ) / (Nat.totient (d * r₂) : ℂ)) *
        ∑ k₁ ∈ (Finset.Icc K₁ K₂).filter (fun k => Nat.Coprime k (d * r₁)),
          ∑ k₂ ∈ (Finset.Icc K₁ K₂).filter (fun k => Nat.Coprime k (d * r₂) ∧ k₁ % d = k % d),
            β k₁ * starRingEnd ℂ (β k₂) *
              ((∑ m ∈ Finset.Icc 1 (3 * M₁),
                  if ((d : ℤ) ∣ (((m * k₁ : ℕ) : ℤ) - a)) ∧ Nat.Coprime (m * k₁) r₁ ∧
                     ((d : ℤ) ∣ (((m * k₂ : ℕ) : ℤ) - a)) ∧ Nat.Coprime (m * k₂) r₂ then
                    dispPhiS ((m : ℝ) / (M₁ : ℝ)) else 0) -
               (M₁ : ℂ) * 𝓕 (dispPhiS : ℝ → ℂ) 0 *
                ((Nat.totient (d * r₁ * r₂) : ℂ) /
                  ((d : ℂ) * (r₁ : ℂ) * (r₂ : ℂ) * (Nat.totient d : ℂ)))) := by
    unfold stage1S3Bfi stage1M3Bfi
    have hM3_push : ((M₁ : ℂ) * 𝓕 (dispPhiS : ℝ → ℂ) 0 *
        ∑ d ∈ Dset, ∑ r₁ ∈ Rset, ∑ r₂ ∈ Rset,
          ((γr r₁ * γr r₂ * ((Nat.gcd r₁ r₂ : ℝ) / ((d : ℝ) * (r₁ : ℝ) * (r₂ : ℝ))) : ℝ) : ℂ) *
            ((Nat.totient d : ℂ) / (Nat.totient (d * Nat.gcd r₁ r₂) : ℂ)) *
          ∑ k₁ ∈ (Finset.Icc K₁ K₂).filter (fun k => Nat.Coprime k (d * r₁)),
            ∑ k₂ ∈ (Finset.Icc K₁ K₂).filter (fun k => Nat.Coprime k (d * r₂)),
              if k₁ % d = k₂ % d then β k₁ * starRingEnd ℂ (β k₂) else 0) =
        ∑ d ∈ Dset, ∑ r₁ ∈ Rset, ∑ r₂ ∈ Rset,
          ((M₁ : ℂ) * 𝓕 (dispPhiS : ℝ → ℂ) 0) *
            (((γr r₁ * γr r₂ * ((Nat.gcd r₁ r₂ : ℝ) / ((d : ℝ) * (r₁ : ℝ) * (r₂ : ℝ))) : ℝ) : ℂ) *
            ((Nat.totient d : ℂ) / (Nat.totient (d * Nat.gcd r₁ r₂) : ℂ)) *
          ∑ k₁ ∈ (Finset.Icc K₁ K₂).filter (fun k => Nat.Coprime k (d * r₁)),
            ∑ k₂ ∈ (Finset.Icc K₁ K₂).filter (fun k => Nat.Coprime k (d * r₂)),
              if k₁ % d = k₂ % d then β k₁ * starRingEnd ℂ (β k₂) else 0) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun d _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r₁ _ => ?_
      rw [Finset.mul_sum]
    rw [hM3_push]
    simp only [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun d hd => ?_
    have hd_mem := Finset.mem_filter.mp hd
    have hda : d.Coprime a.natAbs := hd_mem.2.2
    have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd_mem.1).1.trans' hD₁
    refine Finset.sum_congr rfl fun r₁ hr₁ => Finset.sum_congr rfl fun r₂ hr₂ => ?_
    have hr₁_pos : 1 ≤ r₁ := hR₁.trans (Finset.mem_Icc.mp (Finset.mem_filter.mp hr₁).1).1
    have hr₂_pos : 1 ≤ r₂ := hR₁.trans (Finset.mem_Icc.mp (Finset.mem_filter.mp hr₂).1).1
    have hpref : (M₁ : ℂ) * 𝓕 (dispPhiS : ℝ → ℂ) 0 *
        ((((γr r₁ * γr r₂ * ((Nat.gcd r₁ r₂ : ℝ) / ((d : ℝ) * (r₁ : ℝ) * (r₂ : ℝ))) : ℝ) : ℂ) *
          ((Nat.totient d : ℂ) / (Nat.totient (d * Nat.gcd r₁ r₂) : ℂ)))) =
        (((γr r₁ * γr r₂ : ℝ) : ℂ) *
          ((Nat.totient d : ℂ) / (Nat.totient (d * r₁) : ℂ)) *
          ((Nat.totient d : ℂ) / (Nat.totient (d * r₂) : ℂ))) *
        ((M₁ : ℂ) * 𝓕 (dispPhiS : ℝ → ℂ) 0 *
          ((Nat.totient (d * r₁ * r₂) : ℂ) / ((d : ℂ) * (r₁ : ℂ) * (r₂ : ℂ) * (Nat.totient d : ℂ)))) := by
      have htot := totient_mul_mul_gcd_eq d r₁ r₂
      have htotC : (Nat.totient (d * r₁ * r₂) : ℂ) * (Nat.totient (d * Nat.gcd r₁ r₂) : ℂ) =
          (Nat.gcd r₁ r₂ : ℂ) * (Nat.totient (d * r₁) : ℂ) * (Nat.totient (d * r₂) : ℂ) := by exact_mod_cast htot
      have hpd : (Nat.totient d : ℂ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr (by omega)).ne'
      have hpdr1 : (Nat.totient (d * r₁) : ℂ) ≠ 0 := by
        exact_mod_cast (Nat.totient_pos.mpr (Nat.mul_pos (by omega) hr₁_pos)).ne'
      have hpdr2 : (Nat.totient (d * r₂) : ℂ) ≠ 0 := by
        exact_mod_cast (Nat.totient_pos.mpr (Nat.mul_pos (by omega) hr₂_pos)).ne'
      have hpdg : (Nat.totient (d * Nat.gcd r₁ r₂) : ℂ) ≠ 0 := by
        exact_mod_cast (Nat.totient_pos.mpr (Nat.mul_pos (by omega) (Nat.gcd_pos_of_pos_left r₂ hr₁_pos))).ne'
      have hdC : (d : ℂ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
      have hr1C : (r₁ : ℂ) ≠ 0 := by exact_mod_cast (by omega : r₁ ≠ 0)
      have hr2C : (r₂ : ℂ) ≠ 0 := by exact_mod_cast (by omega : r₂ ≠ 0)
      push_cast; field_simp [hpd, hpdr1, hpdr2, hpdg, hdC, hr1C, hr2C]
      linear_combination (M₁ : ℂ) * 𝓕 (dispPhiS : ℝ → ℂ) 0 * (γr r₁ : ℂ) * (γr r₂ : ℂ) * htotC.symm
    have hS3_filt : (∑ k₁ ∈ Finset.Icc K₁ K₂, ∑ k₂ ∈ Finset.Icc K₁ K₂,
        β k₁ * starRingEnd ℂ (β k₂) *
          ∑ m ∈ Finset.Icc 1 (3 * M₁),
            if ((d : ℤ) ∣ (((m * k₁ : ℕ) : ℤ) - a)) ∧ Nat.Coprime (m * k₁) r₁ ∧
               ((d : ℤ) ∣ (((m * k₂ : ℕ) : ℤ) - a)) ∧ Nat.Coprime (m * k₂) r₂ then
              dispPhiS ((m : ℝ) / (M₁ : ℝ)) else 0) =
        ∑ k₁ ∈ (Finset.Icc K₁ K₂).filter (fun k => Nat.Coprime k (d * r₁)),
          ∑ k₂ ∈ (Finset.Icc K₁ K₂).filter (fun k => Nat.Coprime k (d * r₂) ∧ k₁ % d = k % d),
            β k₁ * starRingEnd ℂ (β k₂) *
              ∑ m ∈ Finset.Icc 1 (3 * M₁),
                if ((d : ℤ) ∣ (((m * k₁ : ℕ) : ℤ) - a)) ∧ Nat.Coprime (m * k₁) r₁ ∧
                   ((d : ℤ) ∣ (((m * k₂ : ℕ) : ℤ) - a)) ∧ Nat.Coprime (m * k₂) r₂ then
                  dispPhiS ((m : ℝ) / (M₁ : ℝ)) else 0 := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun k₁ _ => ?_
      by_cases hk1 : k₁.Coprime (d * r₁)
      · rw [ite_eq_left hk1, Finset.sum_filter]
        refine Finset.sum_congr rfl fun k₂ _ => ?_
        by_cases hk2 : k₂.Coprime (d * r₂) ∧ k₁ % d = k₂ % d
        · rw [ite_eq_left hk2]
        · rw [ite_eq_right hk2]
          suffices h0 : (∑ m ∈ Finset.Icc 1 (3 * M₁),
              if ((d : ℤ) ∣ (((m * k₁ : ℕ) : ℤ) - a)) ∧ Nat.Coprime (m * k₁) r₁ ∧
                 ((d : ℤ) ∣ (((m * k₂ : ℕ) : ℤ) - a)) ∧ Nat.Coprime (m * k₂) r₂ then
                dispPhiS ((m : ℝ) / (M₁ : ℝ)) else 0) = 0 by rw [h0, mul_zero]
          refine Finset.sum_eq_zero fun m _ => ite_eq_right fun ⟨hm1, _, hm2, hmr2⟩ => hk2 ?_
          have hkd2 : k₂.Coprime d := (coprime_of_dvd_sub_int hda hm2).1
          have hmd : m.Coprime d := (coprime_of_dvd_sub_int hda hm1).2
          have hkr2 : k₂.Coprime r₂ := hmr2.coprime_dvd_left (dvd_mul_left k₂ m)
          have hmod_eq : k₁ % d = k₂ % d := by
            have hmZ : ((m * k₁ : ℕ) : ℤ) ≡ ((m * k₂ : ℕ) : ℤ) [ZMOD d] :=
              (dvd_sub_iff_modEqZ.mp hm1).trans (dvd_sub_iff_modEqZ.mp hm2).symm
            exact Nat.ModEq.cancel_left_of_coprime hmd.symm (Int.natCast_modEq_iff.mp hmZ)
          exact ⟨hkd2.mul_right hkr2, hmod_eq⟩
      · rw [ite_eq_right hk1]
        refine Finset.sum_eq_zero fun k₂ _ => ?_
        suffices h0 : (∑ m ∈ Finset.Icc 1 (3 * M₁),
            if ((d : ℤ) ∣ (((m * k₁ : ℕ) : ℤ) - a)) ∧ Nat.Coprime (m * k₁) r₁ ∧
               ((d : ℤ) ∣ (((m * k₂ : ℕ) : ℤ) - a)) ∧ Nat.Coprime (m * k₂) r₂ then
              dispPhiS ((m : ℝ) / (M₁ : ℝ)) else 0) = 0 by rw [h0, mul_zero]
        refine Finset.sum_eq_zero fun m _ => ite_eq_right fun ⟨hm1, hmr1, _, _⟩ => hk1 ?_
        exact (coprime_of_dvd_sub_int hda hm1).1.mul_right (hmr1.coprime_dvd_left (dvd_mul_left k₁ m))
    have hM3_filt : (∑ k₁ ∈ (Finset.Icc K₁ K₂).filter (fun k => Nat.Coprime k (d * r₁)),
        ∑ k₂ ∈ (Finset.Icc K₁ K₂).filter (fun k => Nat.Coprime k (d * r₂)),
          if k₁ % d = k₂ % d then β k₁ * starRingEnd ℂ (β k₂) else 0) =
        ∑ k₁ ∈ (Finset.Icc K₁ K₂).filter (fun k => Nat.Coprime k (d * r₁)),
          ∑ k₂ ∈ (Finset.Icc K₁ K₂).filter (fun k => Nat.Coprime k (d * r₂) ∧ k₁ % d = k % d),
            β k₁ * starRingEnd ℂ (β k₂) := by
      refine Finset.sum_congr rfl fun k₁ _ => by rw [← Finset.sum_filter, Finset.filter_filter]
    rw [hS3_filt, hM3_filt, ← mul_assoc ((M₁ : ℂ) * 𝓕 (dispPhiS : ℝ → ℂ) 0), hpref,
      mul_assoc _ ((M₁ : ℂ) * 𝓕 (dispPhiS : ℝ → ℂ) 0 * _), ← mul_sub]
    congr 1
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k₁ _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k₂ _ => by ring
  rw [hdiff_eq]
  have hD_le_K : D₂ ≤ K₁ := by
    have h1 : (1 : ℝ) ≤ (X : ℝ) ^ (ε / 10) := Real.one_le_rpow hX1 (by positivity)
    exact_mod_cast hD_hi.trans (div_le_self hK₁_pos.le h1)
  have hR₂_le_2X : (R₂ : ℝ) ≤ 2 * (X : ℝ) := by
    have h1 : ((D₂ * R₂ : ℕ) : ℝ) ≤ 2 * (X : ℝ) :=
      hDR_hi.trans (mul_le_mul_of_nonneg_left
        ((Real.rpow_le_rpow_of_exponent_le hX1 (by linarith only [hε])).trans_eq (Real.rpow_one _)) (by norm_num))
    have hD2_1 : (1 : ℝ) ≤ (D₂ : ℝ) := by exact_mod_cast (hD₁.trans hD)
    push_cast at h1; nlinarith only [h1, hD2_1, Nat.cast_nonneg (α := ℝ) R₂]
  have hterm_bd : ‖∑ d ∈ Dset, ∑ r₁ ∈ Rset, ∑ r₂ ∈ Rset,
        ((γr r₁ * γr r₂ : ℝ) : ℂ) *
          ((Nat.totient d : ℂ) / (Nat.totient (d * r₁) : ℂ)) *
          ((Nat.totient d : ℂ) / (Nat.totient (d * r₂) : ℂ)) *
        ∑ k₁ ∈ (Finset.Icc K₁ K₂).filter (fun k => Nat.Coprime k (d * r₁)),
          ∑ k₂ ∈ (Finset.Icc K₁ K₂).filter (fun k => Nat.Coprime k (d * r₂) ∧ k₁ % d = k % d),
            β k₁ * starRingEnd ℂ (β k₂) *
              ((∑ m ∈ Finset.Icc 1 (3 * M₁),
                  if ((d : ℤ) ∣ (((m * k₁ : ℕ) : ℤ) - a)) ∧ Nat.Coprime (m * k₁) r₁ ∧
                     ((d : ℤ) ∣ (((m * k₂ : ℕ) : ℤ) - a)) ∧ Nat.Coprime (m * k₂) r₂ then
                    dispPhiS ((m : ℝ) / (M₁ : ℝ)) else 0) -
               (M₁ : ℂ) * 𝓕 (dispPhiS : ℝ → ℂ) 0 *
                ((Nat.totient (d * r₁ * r₂) : ℂ) /
                  ((d : ℂ) * (r₁ : ℂ) * (r₂ : ℂ) * (Nat.totient d : ℂ))))‖ ≤
      80 * C_p * Cdiv ^ 4 * (4 * (X : ℝ)) ^ (4 * η) * (K₁ : ℝ) ^ 2 := by
    have hbound_d : ∀ d ∈ Dset,
        ‖∑ r₁ ∈ Rset, ∑ r₂ ∈ Rset,
          ((γr r₁ * γr r₂ : ℝ) : ℂ) *
            ((Nat.totient d : ℂ) / (Nat.totient (d * r₁) : ℂ)) *
            ((Nat.totient d : ℂ) / (Nat.totient (d * r₂) : ℂ)) *
          ∑ k₁ ∈ (Finset.Icc K₁ K₂).filter (fun k => Nat.Coprime k (d * r₁)),
            ∑ k₂ ∈ (Finset.Icc K₁ K₂).filter (fun k => Nat.Coprime k (d * r₂) ∧ k₁ % d = k % d),
              β k₁ * starRingEnd ℂ (β k₂) *
                ((∑ m ∈ Finset.Icc 1 (3 * M₁),
                    if ((d : ℤ) ∣ (((m * k₁ : ℕ) : ℤ) - a)) ∧ Nat.Coprime (m * k₁) r₁ ∧
                       ((d : ℤ) ∣ (((m * k₂ : ℕ) : ℤ) - a)) ∧ Nat.Coprime (m * k₂) r₂ then
                      dispPhiS ((m : ℝ) / (M₁ : ℝ)) else 0) -
                 (M₁ : ℂ) * 𝓕 (dispPhiS : ℝ → ℂ) 0 *
                  ((Nat.totient (d * r₁ * r₂) : ℂ) /
                    ((d : ℂ) * (r₁ : ℂ) * (r₂ : ℂ) * (Nat.totient d : ℂ))))‖ ≤
        40 * C_p * Cdiv ^ 4 * (4 * (X : ℝ)) ^ (4 * η) * (K₁ : ℝ) ^ 2 / (D₁ : ℝ) := by
      intro d hd
      have hd_mem := Finset.mem_filter.mp hd
      have hd_icc := Finset.mem_Icc.mp hd_mem.1
      have hd1 : 1 ≤ d := hD₁.trans hd_icc.1
      have hda : d.Coprime a.natAbs := hd_mem.2.2
      have hd_le_K : d ≤ K₁ := hd_icc.2.trans hD_le_K
      have hcard_k2 : ∀ k₁ : ℕ,
          (((Finset.Icc K₁ K₂).filter (fun k => k₁ % d = k % d)).card : ℝ) ≤ 4 * (K₁ : ℝ) / (d : ℝ) := by
        intro k₁
        have hsub : (Finset.Icc K₁ K₂).filter (fun k => k₁ % d = k % d) ⊆
            (Finset.Icc 1 (2 * K₁)).filter (fun k : ℕ => (d : ℤ) ∣ (((k * 1 : ℕ) : ℤ) - (k₁ : ℤ))) := by
          intro k hk
          obtain ⟨hkI, hkm⟩ := Finset.mem_filter.mp hk
          have hkI' := Finset.mem_Icc.mp hkI
          refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
          rw [mul_one, dvd_sub_iff_modEqZ, Int.natCast_modEq_iff]
          exact hkm.symm
        have hc := card_Icc_mul_dvd_sub_le (a := (k₁ : ℤ)) (k := 1) (R := 2 * K₁) hd1 (Nat.coprime_one_left d)
        have hle : ((Finset.Icc K₁ K₂).filter (fun k => k₁ % d = k % d)).card ≤ 2 * K₁ / d + 1 :=
          (Finset.card_le_card hsub).trans hc
        have hdiv : ((2 * K₁ / d : ℕ) : ℝ) ≤ (2 * (K₁ : ℝ)) / (d : ℝ) := by
          have := Nat.cast_div_le (α := ℝ) (m := 2 * K₁) (n := d); push_cast at this; exact this
        have h1d : (1 : ℝ) ≤ (K₁ : ℝ) / (d : ℝ) := (one_le_div (by positivity)).mpr (by exact_mod_cast hd_le_K)
        have hcast : (((Finset.Icc K₁ K₂).filter (fun k => k₁ % d = k % d)).card : ℝ) ≤
            ((2 * K₁ / d : ℕ) : ℝ) + 1 := by exact_mod_cast hle
        have hnn : (0 : ℝ) ≤ (K₁ : ℝ) / (d : ℝ) := by positivity
        linarith only [hcast, hdiv, h1d, hnn,
          show (2 * (K₁ : ℝ)) / (d : ℝ) + (K₁ : ℝ) / (d : ℝ) = 3 * ((K₁ : ℝ) / (d : ℝ)) by ring,
          show 4 * (K₁ : ℝ) / (d : ℝ) = 4 * ((K₁ : ℝ) / (d : ℝ)) by ring]
      have hcard_k1 : ((Finset.Icc K₁ K₂).card : ℝ) ≤ 2 * (K₁ : ℝ) := by
        have hle : (Finset.Icc K₁ K₂).card ≤ 2 * K₁ := by rw [Nat.card_Icc]; omega
        exact_mod_cast hle
      have hR_card : (Rset.card : ℝ) ≤ 2 * (R₁ : ℝ) := by
        have hle : Rset.card ≤ 2 * R₁ := (Finset.card_filter_le _ _).trans (by rw [Nat.card_Icc]; omega)
        exact_mod_cast hle
      have hr_each : ∀ r₁ ∈ Rset, ∀ r₂ ∈ Rset,
          ‖((γr r₁ * γr r₂ : ℝ) : ℂ) *
            ((Nat.totient d : ℂ) / (Nat.totient (d * r₁) : ℂ)) *
            ((Nat.totient d : ℂ) / (Nat.totient (d * r₂) : ℂ)) *
          ∑ k₁ ∈ (Finset.Icc K₁ K₂).filter (fun k => Nat.Coprime k (d * r₁)),
            ∑ k₂ ∈ (Finset.Icc K₁ K₂).filter (fun k => Nat.Coprime k (d * r₂) ∧ k₁ % d = k % d),
              β k₁ * starRingEnd ℂ (β k₂) *
                ((∑ m ∈ Finset.Icc 1 (3 * M₁),
                    if ((d : ℤ) ∣ (((m * k₁ : ℕ) : ℤ) - a)) ∧ Nat.Coprime (m * k₁) r₁ ∧
                       ((d : ℤ) ∣ (((m * k₂ : ℕ) : ℤ) - a)) ∧ Nat.Coprime (m * k₂) r₂ then
                      dispPhiS ((m : ℝ) / (M₁ : ℝ)) else 0) -
                 (M₁ : ℂ) * 𝓕 (dispPhiS : ℝ → ℂ) 0 *
                  ((Nat.totient (d * r₁ * r₂) : ℂ) /
                    ((d : ℂ) * (r₁ : ℂ) * (r₂ : ℂ) * (Nat.totient d : ℂ))))‖ ≤
          10 * C_p * Cdiv ^ 4 * (4 * (X : ℝ)) ^ (4 * η) * (K₁ : ℝ) ^ 2 / ((R₁ : ℝ) ^ 2 * (D₁ : ℝ)) := by
        intro r₁ hr₁ r₂ hr₂
        have hr₁_icc := Finset.mem_Icc.mp (Finset.mem_filter.mp hr₁).1
        have hr₂_icc := Finset.mem_Icc.mp (Finset.mem_filter.mp hr₂).1
        have hr₁_pos : 1 ≤ r₁ := hR₁.trans hr₁_icc.1
        have hr₂_pos : 1 ≤ r₂ := hR₁.trans hr₂_icc.1
        have hr₁_hi : (r₁ : ℝ) ≤ 2 * (X : ℝ) := (by exact_mod_cast hr₁_icc.2 : (r₁ : ℝ) ≤ (R₂ : ℝ)).trans hR₂_le_2X
        have hr₂_hi : (r₂ : ℝ) ≤ 2 * (X : ℝ) := (by exact_mod_cast hr₂_icc.2 : (r₂ : ℝ) ≤ (R₂ : ℝ)).trans hR₂_le_2X
        have hτ1 : (r₁.divisors.card : ℝ) ≤ Cdiv * (4 * (X : ℝ)) ^ η :=
          (hDiv r₁ hr₁_pos).trans (mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (by positivity) (by linarith only [hr₁_hi, hXpos]) hη.le) hCdiv_pos.le)
        have hτ2 : (r₂.divisors.card : ℝ) ≤ Cdiv * (4 * (X : ℝ)) ^ η :=
          (hDiv r₂ hr₂_pos).trans (mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (by positivity) (by linarith only [hr₂_hi, hXpos]) hη.le) hCdiv_pos.le)
        have hτ12 : ((r₁ * r₂).divisors.card : ℝ) ≤ (r₁.divisors.card : ℝ) * (r₂.divisors.card : ℝ) := by
          exact_mod_cast card_divisors_mul_le r₁ r₂
        have hγ_le : ‖((γr r₁ * γr r₂ : ℝ) : ℂ)‖ ≤ 1 := by
          rw [Complex.norm_real, Real.norm_eq_abs, abs_mul]
          exact (mul_le_mul (hγr r₁) (hγr r₂) (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
        have hφ1 : ‖(Nat.totient d : ℂ) / (Nat.totient (d * r₁) : ℂ)‖ ≤
            (Cdiv * (4 * (X : ℝ)) ^ η) / (R₁ : ℝ) := by
          rw [norm_div, Complex.norm_natCast, Complex.norm_natCast]
          exact (totient_ratio_le_divisors_div_bfi hd1 hr₁_pos).trans
            (div_le_div₀ (by positivity) hτ1 hR₁_pos (by exact_mod_cast hr₁_icc.1))
        have hφ2 : ‖(Nat.totient d : ℂ) / (Nat.totient (d * r₂) : ℂ)‖ ≤
            (Cdiv * (4 * (X : ℝ)) ^ η) / (R₁ : ℝ) := by
          rw [norm_div, Complex.norm_natCast, Complex.norm_natCast]
          exact (totient_ratio_le_divisors_div_bfi hd1 hr₂_pos).trans
            (div_le_div₀ (by positivity) hτ2 hR₁_pos (by exact_mod_cast hr₂_icc.1))
        have hsum_k : ‖∑ k₁ ∈ (Finset.Icc K₁ K₂).filter (fun k => Nat.Coprime k (d * r₁)),
            ∑ k₂ ∈ (Finset.Icc K₁ K₂).filter (fun k => Nat.Coprime k (d * r₂) ∧ k₁ % d = k % d),
              β k₁ * starRingEnd ℂ (β k₂) *
                ((∑ m ∈ Finset.Icc 1 (3 * M₁),
                    if ((d : ℤ) ∣ (((m * k₁ : ℕ) : ℤ) - a)) ∧ Nat.Coprime (m * k₁) r₁ ∧
                       ((d : ℤ) ∣ (((m * k₂ : ℕ) : ℤ) - a)) ∧ Nat.Coprime (m * k₂) r₂ then
                      dispPhiS ((m : ℝ) / (M₁ : ℝ)) else 0) -
                 (M₁ : ℂ) * 𝓕 (dispPhiS : ℝ → ℂ) 0 *
                  ((Nat.totient (d * r₁ * r₂) : ℂ) /
                    ((d : ℂ) * (r₁ : ℂ) * (r₂ : ℂ) * (Nat.totient d : ℂ))))‖ ≤
            8 * (K₁ : ℝ) ^ 2 / (D₁ : ℝ) * (C_p * (Cdiv * (4 * (X : ℝ)) ^ η) ^ 2) := by
          have hτ12_bd : ((r₁ * r₂).divisors.card : ℝ) ≤ (Cdiv * (4 * (X : ℝ)) ^ η) ^ 2 := by
            calc _ ≤ (r₁.divisors.card : ℝ) * (r₂.divisors.card : ℝ) := hτ12
              _ ≤ (Cdiv * (4 * (X : ℝ)) ^ η) * (Cdiv * (4 * (X : ℝ)) ^ η) :=
                  mul_le_mul hτ1 hτ2 (by positivity) (by positivity)
              _ = _ := by ring
          calc _ ≤ ∑ k₁ ∈ (Finset.Icc K₁ K₂).filter (fun k => Nat.Coprime k (d * r₁)),
                ∑ k₂ ∈ (Finset.Icc K₁ K₂).filter (fun k => Nat.Coprime k (d * r₂) ∧ k₁ % d = k % d),
                  (C_p * (Cdiv * (4 * (X : ℝ)) ^ η) ^ 2) := by
                refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k₁ hk₁ => ?_)
                refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k₂ hk₂ => ?_)
                obtain ⟨hk₁I, hk₁c⟩ := Finset.mem_filter.mp hk₁
                obtain ⟨hk₂I, hk₂c, hmod_k⟩ := Finset.mem_filter.mp hk₂
                rw [norm_mul, norm_mul, RCLike.norm_conj]
                have hβ12 : ‖β k₁‖ * ‖β k₂‖ ≤ 1 :=
                  (mul_le_mul (hβ1 k₁ hk₁I) (hβ1 k₂ hk₂I) (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
                have hin := (stage1S3Bfi_inner_m_bound hC_p hPois hM₁ hd1 hr₁_pos hr₂_pos hda hk₁c hk₂c hmod_k).trans
                  (mul_le_mul_of_nonneg_left hτ12_bd hC_p.le)
                exact (mul_le_mul hβ12 hin (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
            _ ≤ ∑ _k₁ ∈ (Finset.Icc K₁ K₂).filter (fun k => Nat.Coprime k (d * r₁)),
                (4 * (K₁ : ℝ) / (D₁ : ℝ)) * (C_p * (Cdiv * (4 * (X : ℝ)) ^ η) ^ 2) := by
                refine Finset.sum_le_sum fun k₁ _ => ?_
                rw [Finset.sum_const, nsmul_eq_mul]
                refine mul_le_mul_of_nonneg_right ?_ (by positivity)
                have hsub : (Finset.Icc K₁ K₂).filter (fun k => Nat.Coprime k (d * r₂) ∧ k₁ % d = k % d) ⊆
                    (Finset.Icc K₁ K₂).filter (fun k => k₁ % d = k % d) := fun k hk =>
                  Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hk).1, (Finset.mem_filter.mp hk).2.2⟩
                exact ((by exact_mod_cast Finset.card_le_card hsub : _ ≤ _).trans (hcard_k2 k₁)).trans
                  (div_le_div_of_nonneg_left (by positivity) hD₁_pos (by exact_mod_cast hd_icc.1))
            _ ≤ (2 * (K₁ : ℝ)) * ((4 * (K₁ : ℝ) / (D₁ : ℝ)) * (C_p * (Cdiv * (4 * (X : ℝ)) ^ η) ^ 2)) := by
                rw [Finset.sum_const, nsmul_eq_mul]
                exact mul_le_mul_of_nonneg_right
                  ((by exact_mod_cast Finset.card_filter_le _ _ : _ ≤ _).trans hcard_k1) (by positivity)
            _ = _ := by ring
        rw [norm_mul, norm_mul, norm_mul]
        have hpow4 : ((4 * (X : ℝ)) ^ η) ^ 4 = (4 * (X : ℝ)) ^ (4 * η) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; ring_nf
        calc _ ≤ 1 * ((Cdiv * (4 * (X : ℝ)) ^ η) / (R₁ : ℝ)) *
              ((Cdiv * (4 * (X : ℝ)) ^ η) / (R₁ : ℝ)) *
              (8 * (K₁ : ℝ) ^ 2 / (D₁ : ℝ) * (C_p * (Cdiv * (4 * (X : ℝ)) ^ η) ^ 2)) :=
              mul_le_mul (mul_le_mul (mul_le_mul hγ_le hφ1 (norm_nonneg _) zero_le_one)
                hφ2 (norm_nonneg _) (by positivity)) hsum_k (norm_nonneg _) (by positivity)
          _ = 8 * C_p * Cdiv ^ 4 * ((4 * (X : ℝ)) ^ η) ^ 4 * (K₁ : ℝ) ^ 2 / ((R₁ : ℝ) ^ 2 * (D₁ : ℝ)) := by ring
          _ = 8 * C_p * Cdiv ^ 4 * (4 * (X : ℝ)) ^ (4 * η) * (K₁ : ℝ) ^ 2 / ((R₁ : ℝ) ^ 2 * (D₁ : ℝ)) := by rw [hpow4]
          _ ≤ 10 * C_p * Cdiv ^ 4 * (4 * (X : ℝ)) ^ (4 * η) * (K₁ : ℝ) ^ 2 / ((R₁ : ℝ) ^ 2 * (D₁ : ℝ)) := by
              refine div_le_div_of_nonneg_right ?_ (by positivity)
              have hnn : 0 ≤ C_p * Cdiv ^ 4 * (4 * (X : ℝ)) ^ (4 * η) * (K₁ : ℝ) ^ 2 := by positivity
              linarith only [hnn]
      calc _ ≤ ∑ r₁ ∈ Rset, ∑ r₂ ∈ Rset,
            (10 * C_p * Cdiv ^ 4 * (4 * (X : ℝ)) ^ (4 * η) * (K₁ : ℝ) ^ 2 / ((R₁ : ℝ) ^ 2 * (D₁ : ℝ))) := by
            refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun r₁ hr₁ => ?_)
            exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun r₂ hr₂ => hr_each r₁ hr₁ r₂ hr₂)
        _ = (Rset.card : ℝ) * (Rset.card : ℝ) *
              (10 * C_p * Cdiv ^ 4 * (4 * (X : ℝ)) ^ (4 * η) * (K₁ : ℝ) ^ 2 / ((R₁ : ℝ) ^ 2 * (D₁ : ℝ))) := by
            simp only [Finset.sum_const, nsmul_eq_mul]; ring
        _ ≤ (2 * (R₁ : ℝ)) * (2 * (R₁ : ℝ)) *
              (10 * C_p * Cdiv ^ 4 * (4 * (X : ℝ)) ^ (4 * η) * (K₁ : ℝ) ^ 2 / ((R₁ : ℝ) ^ 2 * (D₁ : ℝ))) :=
            mul_le_mul_of_nonneg_right (mul_le_mul hR_card hR_card (by positivity) (by positivity)) (by positivity)
        _ = 40 * C_p * Cdiv ^ 4 * (4 * (X : ℝ)) ^ (4 * η) * (K₁ : ℝ) ^ 2 / (D₁ : ℝ) := by
            field_simp [hR₁_pos.ne', hD₁_pos.ne']; ring
    have hD_card : (Dset.card : ℝ) ≤ 2 * (D₁ : ℝ) := by
      have hle : Dset.card ≤ 2 * D₁ := (Finset.card_filter_le _ _).trans (by rw [Nat.card_Icc]; omega)
      exact_mod_cast hle
    calc _ ≤ ∑ _d ∈ Dset, (40 * C_p * Cdiv ^ 4 * (4 * (X : ℝ)) ^ (4 * η) * (K₁ : ℝ) ^ 2 / (D₁ : ℝ)) :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum hbound_d)
      _ = (Dset.card : ℝ) * (40 * C_p * Cdiv ^ 4 * (4 * (X : ℝ)) ^ (4 * η) * (K₁ : ℝ) ^ 2 / (D₁ : ℝ)) := by
          simp only [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (2 * (D₁ : ℝ)) * (40 * C_p * Cdiv ^ 4 * (4 * (X : ℝ)) ^ (4 * η) * (K₁ : ℝ) ^ 2 / (D₁ : ℝ)) :=
          mul_le_mul_of_nonneg_right hD_card (by positivity)
      _ = 80 * C_p * Cdiv ^ 4 * (4 * (X : ℝ)) ^ (4 * η) * (K₁ : ℝ) ^ 2 := by
          field_simp [hD₁_pos.ne']; ring
  -- Key ratio `D₁ / M₁ ≤ 256 * X^(-3ε/40)` (works all the way up to `K₁ ≤ 16 X^(1/2)`!):
  have hK1_hi : (K₁ : ℝ) ≤ 16 * (X : ℝ) ^ ((1 : ℝ) / 2) := (by exact_mod_cast hK : (K₁ : ℝ) ≤ (K₂ : ℝ)).trans hK_hi
  have hM1_lo : (X : ℝ) ^ (1 - ε / 40) / (K₁ : ℝ) ≤ (M₁ : ℝ) := by
    rw [div_le_iff₀ hK₁_pos]; exact_mod_cast hMK_lo
  have hDM_ratio : (D₁ : ℝ) / (M₁ : ℝ) ≤ 256 * (X : ℝ) ^ (-(3 * ε / 40)) := by
    have hD1_hi : (D₁ : ℝ) ≤ (K₁ : ℝ) / (X : ℝ) ^ (ε / 10) :=
      (by exact_mod_cast hD : (D₁ : ℝ) ≤ (D₂ : ℝ)).trans hD_hi
    calc (D₁ : ℝ) / (M₁ : ℝ)
        ≤ ((K₁ : ℝ) / (X : ℝ) ^ (ε / 10)) / ((X : ℝ) ^ (1 - ε / 40) / (K₁ : ℝ)) :=
          div_le_div₀ (by positivity) hD1_hi (by positivity) hM1_lo
      _ = (K₁ : ℝ) ^ 2 / ((X : ℝ) ^ (ε / 10) * (X : ℝ) ^ (1 - ε / 40)) := by
          field_simp [hK₁_pos.ne', (Real.rpow_pos_of_pos hXpos _).ne']
      _ ≤ (16 * (X : ℝ) ^ ((1 : ℝ) / 2)) ^ 2 / ((X : ℝ) ^ (1 + 3 * ε / 40)) := by
          rw [← Real.rpow_add hXpos, show ε / 10 + (1 - ε / 40) = 1 + 3 * ε / 40 by ring]
          exact div_le_div_of_nonneg_right (pow_le_pow_left₀ hK₁_pos.le hK1_hi 2) (by positivity)
      _ = 256 * (X : ℝ) / ((X : ℝ) ^ (1 + 3 * ε / 40)) := by
          rw [mul_pow, ← Real.rpow_natCast ((X : ℝ) ^ ((1 : ℝ) / 2)) 2, ← Real.rpow_mul hXpos.le]; norm_num
      _ = 256 * (X : ℝ) ^ (-(3 * ε / 40)) := by
          rw [mul_div_assoc]; congr 1
          rw [show -(3 * ε / 40) = 1 - (1 + 3 * ε / 40) by ring, Real.rpow_sub hXpos, Real.rpow_one]
  have hC_le_rpow : Cconst ≤ (X : ℝ) ^ (ε / 40) := by
    have hN : (40 : ℝ) / ε ≤ (⌈40 / ε⌉₊ + 1 : ℕ) := by push_cast; linarith [Nat.le_ceil (40 / ε)]
    have hexp_ge : 1 ≤ (ε / 40) * ((⌈40 / ε⌉₊ + 1 : ℕ) : ℝ) := by
      have := mul_le_mul_of_nonneg_left hN (by positivity : (0 : ℝ) ≤ ε / 40)
      have h1 : (ε / 40) * (40 / ε) = 1 := by field_simp [hε.ne']
      linarith only [this, h1]
    have hpow : Cconst ^ (⌈40 / ε⌉₊ + 1) ≤ ((X : ℝ) ^ (ε / 40)) ^ (⌈40 / ε⌉₊ + 1) := by
      rw [← Real.rpow_natCast ((X : ℝ) ^ (ε / 40)) (⌈40 / ε⌉₊ + 1), ← Real.rpow_mul hXpos.le]
      exact hX_C.trans (by
        calc (X : ℝ) = (X : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
          _ ≤ (X : ℝ) ^ ((ε / 40) * ((⌈40 / ε⌉₊ + 1 : ℕ) : ℝ)) := Real.rpow_le_rpow_of_exponent_le hX1 hexp_ge)
    exact le_of_pow_le_pow_left₀ (Nat.succ_ne_zero _) (by positivity) hpow
  have h_final_prod : 16 * 80 * C_p * Cdiv ^ 4 * (4 * (X : ℝ)) ^ (4 * η) * ((D₁ : ℝ) / (M₁ : ℝ)) *
      (X : ℝ) ^ (ε / 40) ≤ 1 := by
    rw [Real.mul_rpow (by norm_num) hXpos.le]
    calc 16 * 80 * C_p * Cdiv ^ 4 * ((4 : ℝ) ^ (4 * η) * (X : ℝ) ^ (4 * η)) *
          ((D₁ : ℝ) / (M₁ : ℝ)) * (X : ℝ) ^ (ε / 40)
        ≤ 16 * 80 * C_p * Cdiv ^ 4 * ((4 : ℝ) ^ (4 * η) * (X : ℝ) ^ (4 * η)) *
          (256 * (X : ℝ) ^ (-(3 * ε / 40))) * (X : ℝ) ^ (ε / 40) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hDM_ratio (by positivity)) (by positivity)
      _ = Cconst * ((X : ℝ) ^ (4 * η) * (X : ℝ) ^ (-(3 * ε / 40)) * (X : ℝ) ^ (ε / 40)) := by
          dsimp only [Cconst]; ring
      _ ≤ (X : ℝ) ^ (ε / 40) * ((X : ℝ) ^ (4 * η) * (X : ℝ) ^ (-(3 * ε / 40)) * (X : ℝ) ^ (ε / 40)) :=
          mul_le_mul_of_nonneg_right hC_le_rpow (by positivity)
      _ = (X : ℝ) ^ (ε / 40 + 4 * η + (-(3 * ε / 40)) + ε / 40) := by
          rw [← Real.rpow_add hXpos, ← Real.rpow_add hXpos, ← Real.rpow_add hXpos]; congr 1; ring
      _ ≤ (X : ℝ) ^ (0 : ℝ) := Real.rpow_le_rpow_of_exponent_le hX1 (by dsimp only [η]; linarith only [hε])
      _ = 1 := Real.rpow_zero _
  refine hterm_bd.trans ?_
  have hpos_rhs : (0 : ℝ) < (1 / 16 : ℝ) * (((M₁ : ℝ) * (K₁ : ℝ) ^ 2) / (D₁ : ℝ)) * (X : ℝ) ^ (-(ε / 40)) := by
    positivity
  rw [← div_le_one hpos_rhs]
  have hrew : (80 * C_p * Cdiv ^ 4 * (4 * (X : ℝ)) ^ (4 * η) * (K₁ : ℝ) ^ 2) /
      ((1 / 16 : ℝ) * (((M₁ : ℝ) * (K₁ : ℝ) ^ 2) / (D₁ : ℝ)) * (X : ℝ) ^ (-(ε / 40))) =
      16 * 80 * C_p * Cdiv ^ 4 * (4 * (X : ℝ)) ^ (4 * η) * ((D₁ : ℝ) / (M₁ : ℝ)) * (X : ℝ) ^ (ε / 40) := by
    rw [Real.rpow_neg hXpos.le]
    field_simp [hM₁_pos.ne', hK₁_pos.ne', hD₁_pos.ne', (Real.rpow_pos_of_pos hXpos _).ne']
  rw [hrew]
  exact h_final_prod

end
end Bfi47
