import Mathlib
import Conjectures.Goldbach.AgfHighdegShanksSevenHinzTpChenTheorem.SiegelWalfisz

/-
Adapted from Conjectures.Goldbach.AgfHighdegShanksSevenMitsuiTpTernaryTheorem.ModePNT
in https://github.com/CGandGameEngineLearner/goldbach-proofs (Apache-2.0).
-/

/-! Mode-wise Prime Ideal Theorem `mode_pnt7 : ModeEstimateR7 (dedekindZeta_residue K7)⁻¹`
comparing `vm I * qCharEval χ (gen I)` against `(if χ = 1 then κ else 0)` weighted by
any compatible totally-real archimedean mode `modeR χ (m, e)`. -/

open NumberField CMGold
open scoped Classical

noncomputable section

namespace Shanks7

/-- Discrepancy weight comparing prime powers to the ideal lattice on `K7`. -/
def boxCross7 (κ : ℝ) {d : 𝓞 K7} (χ : QChar d) (I : Ideal (𝓞 K7)) : ℂ :=
  (vm I : ℂ) * qCharEval χ (gen I) - if χ = 1 then (κ : ℂ) else 0

/-- Uniform mode-wise discrepancy bound for all compatible totally-real modes `modeR χ (m, e)`. -/
def ModeEstimateR7 (κ : ℝ) : Prop :=
  ∃ k : ℕ, ∀ B : ℕ, ∃ C : ℝ, 0 < C ∧
    ∀ {d : 𝓞 K7}, d ≠ 0 → ∀ (χ : QChar d) (me : RIdx K7), ModeCompatR χ me →
      ∀ N : ℕ, 2 ≤ N →
        ‖∑ I ∈ idealBall K7 N, boxCross7 κ χ I * modeR χ me (emb (gen I))‖ ≤
          C * ((nrm d : ℝ) + ‖fun i => (me.1 i : ℝ)‖ + 2) ^ k * N / Real.log N ^ B

private lemma goodMode_enlarge {ψ : Arch K7 → ℂ} {L L' : ℝ} (hψ : GoodMode ψ L) (h : L ≤ L') :
    GoodMode ψ L' where
  one_le := hψ.one_le.trans h
  norm := hψ.norm
  mul := hψ.mul
  scale := hψ.scale
  lip x y r hr hx hy := (hψ.lip x y r hr hx hy).trans
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h (norm_nonneg _)) hr.le)

private lemma goodMode_sq {ψ : Arch K7 → ℂ} {L : ℝ} (hψ : GoodMode ψ L) :
    GoodMode (fun x => ψ x ^ 2) (2 * L) where
  one_le := by linarith [hψ.one_le]
  norm x hx := by rw [norm_pow, hψ.norm x hx, one_pow]
  mul hx hy := by rw [hψ.mul hx hy, mul_pow]
  scale x hx r hr := by rw [hψ.scale x hx r hr]
  lip x y r hr hx hy := by
    have hx' : ∀ v, x v ≠ 0 := fun v => norm_pos_iff.mp (hr.trans_le (hx v))
    have hy' : ∀ v, y v ≠ 0 := fun v => norm_pos_iff.mp (hr.trans_le (hy v))
    rw [sq_sub_sq, norm_mul]
    calc _ ≤ (‖ψ x‖ + ‖ψ y‖) * ‖ψ x - ψ y‖ := mul_le_mul_of_nonneg_right (norm_add_le _ _) (norm_nonneg _)
      _ = 2 * ‖ψ x - ψ y‖ := by rw [hψ.norm x hx', hψ.norm y hy', one_add_one_eq_two]
      _ ≤ 2 * (L * ‖x - y‖ / r) := mul_le_mul_of_nonneg_left (hψ.lip x y r hr hx hy) (by norm_num)
      _ = _ := by ring

private lemma mode_transfer7 {δ C : ℝ} {k : ℕ} (hδ : 0 < δ) (hC : 1 ≤ C) (hk : 1 ≤ k)
    (hl : LatticeBoundR K7 δ C k) (hsw : SWEstimateR7 δ) (B : ℝ) (hB : 0 < B) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ {d : 𝓞 K7}, d ≠ 0 → ∀ (χ : QChar d) (me : RIdx K7) {L : ℝ},
      GoodMode (modeR χ me) L → GoodMode (radModeR χ me.1) L →
      ModeCompatR χ me → (χ ≠ 1 ∨ ¬ TrivialModeR (modeR χ me)) →
      ∀ N : ℕ, 2 ≤ N →
        ‖∑ I ∈ idealBall K7 N, (vm I : ℂ) * qCharEval χ (gen I) * modeR χ me (emb (gen I))‖ ≤
          D * L * (nrm d : ℝ) ^ k * N / (Real.log N) ^ B := by
  obtain ⟨A, hA, hprime⟩ := hsw B hB
  have hC' : 0 < C := zero_lt_one.trans_le hC
  let D := 1 + δ + A * (2 * C)
  have hD : 1 ≤ D := by unfold D; linarith [mul_pos hA (show 0 < 2 * C by positivity)]
  refine ⟨D, hD, ?_⟩
  intro d hd χ me L hψ hrad hu hnt N hN
  have hnorm : (1 : ℝ) ≤ nrm d := by
    exact_mod_cast (Nat.pos_of_ne_zero (nrm_eq_zero.not.mpr hd))
  have hL : 1 ≤ L := hψ.one_le
  have hL' : 0 < L := zero_lt_one.trans_le hL
  have hcap : (nrm d : ℝ) ≤ C * (2 * L) * (nrm d : ℝ) ^ k := by
    apply (le_self_pow₀ hnorm (show k ≠ 0 by omega)).trans
    exact le_mul_of_one_le_left (by positivity)
      (one_le_mul_of_one_le_of_one_le hC (by linarith))
  obtain ⟨ξ, hξ, heval⟩ := exists_charIdeal hd χ (modeR χ me) hψ.norm hψ.mul hu
  have hb := hl.2 hd (goodMode_enlarge hψ (show L ≤ 2 * L by linarith)) hnt ξ hξ heval
  have hsq : ModeSquareR7 ξ δ (C * (2 * L) * (nrm d : ℝ) ^ k) := by
    by_cases hcase : χ ^ 2 ≠ 1 ∨ ¬ TrivialModeR (radModeR χ me.1)
    · let ξ₂ : Ideal (𝓞 K7) →*₀ ℂ :=
        { toFun := fun I => ξ I ^ 2
          map_zero' := by rw [map_zero]; norm_num
          map_one' := by rw [map_one, one_pow]
          map_mul' := fun I J => by rw [map_mul, mul_pow] }
      have hξ₂ (I) : ‖ξ₂ I‖ ≤ 1 := by
        change ‖ξ I ^ 2‖ ≤ 1; rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (hξ I)
      have hnt₂ : χ ^ 2 ≠ 1 ∨ ¬ TrivialModeR (fun x => radModeR χ me.1 x ^ 2) := by
        refine hcase.imp_right fun hnt_rad hsq_triv => hnt_rad ?_
        have ht := radModeR_sq_trivial_iff χ me.1 hsq_triv
        intro x hx; exact ht (ofRealArch x) (fun v => ofRealArch_ne_zero_iff.mpr (hx v))
      refine Or.inl ⟨ξ₂, hξ₂, fun _ => rfl, hl.2 hd (goodMode_sq hrad) hnt₂ ξ₂ hξ₂ ?_⟩
      intro x hx
      change ξ (spanI x) ^ 2 = qCharEval (χ ^ 2) x * radModeR χ me.1 (emb x) ^ 2
      rw [heval x hx, modeR, mul_pow, mul_pow, sgnChar_emb_sq me.2 hx, one_mul,
        qCharEval, qCharEval, MulChar.pow_apply' χ (by decide : 2 ≠ 0)]
    · push Not at hcase
      obtain ⟨hsqχ, htriv_rad⟩ := hcase
      have hnt_pair : χ ≠ 1 ∨ me.2 ≠ fun _ => false := by
        rcases hnt with h | hm
        · exact Or.inl h
        · right
          intro he0
          apply hm
          intro x hx
          rw [modeR, he0, sgnChar_false, one_mul]
          exact htriv_rad x hx
      refine Or.inr ⟨d, hd, hcap, χ, me.2, hnt_pair, hsqχ, ?_⟩
      intro x hx
      rw [heval x hx, modeR, ← ofRealArch_embR', htriv_rad (embR' x) (embR'_ne_zero hx), mul_one,
        ofRealArch_embR']
  have hsum : (∑ I ∈ idealBall K7 N, (vm I : ℂ) * qCharEval χ (gen I) * modeR χ me (emb (gen I))) =
      ∑ I ∈ idealBall K7 N, (vm I : ℂ) * ξ I := by
    refine Finset.sum_congr rfl fun I hI => ?_
    have h1 := heval _ (gen_ne_zero (mem_idealBall.mp hI).1)
    rw [spanI_gen] at h1
    rw [h1, mul_assoc]
  rw [hsum]
  apply (hprime N hN _ (hnorm.trans hcap) ξ hξ hb hsq).trans
  have hlog : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have hmain : A * (2 * C) ≤ D := le_add_of_nonneg_left (by positivity)
  rw [show A * (C * (2 * L) * (nrm d : ℝ) ^ k) = A * (2 * C) * L * (nrm d : ℝ) ^ k by ring]
  gcongr

private lemma pnt_error_le7 {δ : ℝ} (hδ : 0 < δ) (B : ℕ) {N : ℕ} (hN : 2 ≤ N)
    {A E L d : ℝ} (hA : 0 ≤ A) (hE : 0 ≤ E) (hL : 0 ≤ L) (hd : 1 ≤ d) :
    A * L * d * N / Real.log N ^ (B + 1) + E * L * (N : ℝ) ^ (1 - δ) ≤
      (A / Real.log 2 + E * (B.factorial / δ ^ B)) * L * d * N / Real.log N ^ B := by
  have hlog₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog := Real.log_le_log (by norm_num : (0 : ℝ) < 2) (by exact_mod_cast hN : (2 : ℝ) ≤ N)
  have hlogN := hlog₂.trans_le hlog
  have hx : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hfac : (0 : ℝ) < B.factorial := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hpow : (N : ℝ) ^ (1 - δ) ≤ (B.factorial / δ ^ B) * N / Real.log N ^ B := by
    have h := Real.pow_div_factorial_le_exp (Real.log N * δ) (by positivity) B
    rw [← Real.rpow_def_of_pos hx, mul_pow, div_le_iff₀ hfac] at h
    have hp : (Real.log N) ^ B ≤ (B.factorial / δ ^ B) * (N : ℝ) ^ δ := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity), mul_comm (B.factorial : ℝ)]; exact h
    rw [le_div_iff₀ (by positivity)]
    calc _ ≤ (N : ℝ) ^ (1 - δ) * (B.factorial / δ ^ B * (N : ℝ) ^ δ) :=
          mul_le_mul_of_nonneg_left hp (by positivity)
      _ = B.factorial / δ ^ B * ((N : ℝ) ^ (1 - δ) * (N : ℝ) ^ δ) := by ring
      _ = _ := by rw [← Real.rpow_add hx, sub_add_cancel, Real.rpow_one]
  have h₁ : A * L * d * N / Real.log N ^ (B + 1) ≤ A / Real.log 2 * L * d * N / Real.log N ^ B := by
    rw [pow_succ]
    refine (div_le_div_of_nonneg_left (by positivity) (by positivity)
      (mul_le_mul_of_nonneg_left hlog (pow_nonneg hlogN.le B))).trans_eq (by ring)
  have h₂ : E * L * (N : ℝ) ^ (1 - δ) ≤ E * (B.factorial / δ ^ B) * L * d * N / Real.log N ^ B :=
    (mul_le_mul (le_mul_of_one_le_right (by positivity : 0 ≤ E * L) hd) hpow
      (by positivity) (by positivity)).trans_eq (by ring)
  exact (add_le_add h₁ h₂).trans_eq (by ring)

/-- Mode-wise Prime Ideal Theorem for `K7 = ℚ(ζ_7)^+`. -/
theorem mode_pnt7 : ModeEstimateR7 (dedekindZeta_residue K7)⁻¹ := by
  obtain ⟨δ, C, k, hδ, hδ', hC, hk, hl⟩ := lattice_bound_real K7
  obtain ⟨C', hC', hray⟩ := hl.ray hC
  have hsw : SWEstimateR7 δ := shanks_siegel_walfisz_psi hδ hδ' hC' hray
  have hswp : SWPrincipalEstimate K7 := shanks_siegel_walfisz_principal
  obtain ⟨R, hR, hmode⟩ := modeR_goodMode K7
  have hR₀ := zero_lt_one.trans_le hR
  have hr := dedekindZeta_residue_pos K7
  have hC₀ := zero_lt_one.trans_le hC
  refine ⟨k + 1, fun B => ?_⟩
  obtain ⟨D1, hD1, hnon⟩ := mode_transfer7 hδ hC hk hl hsw ((B + 1 : ℕ) : ℝ) (by positivity)
  obtain ⟨D2, hD2, hprin⟩ := hswp ((B + 1 : ℕ) : ℝ) (by positivity)
  let D := max D1 D2
  have hD : 1 ≤ D := hD1.trans (le_max_left _ _)
  have hD₀ := zero_lt_one.trans_le hD
  let E := (dedekindZeta_residue K7)⁻¹ * C
  let T := D / Real.log 2 + E * (B.factorial / δ ^ B)
  have hE : 0 < E := by unfold E; positivity
  have hT : 0 < T := by have := Real.log_pos (by norm_num : (1 : ℝ) < 2); unfold T; positivity
  refine ⟨T * R, mul_pos hT hR₀, ?_⟩
  intro d hd χ me hu N hN
  let M := ‖fun i => (me.1 i : ℝ)‖
  let L := R * (M + 1)
  have hM : 0 ≤ M := norm_nonneg _
  have hL : 1 ≤ L := one_le_mul_of_one_le_of_one_le hR (by linarith only [hM])
  obtain ⟨hψ, hrad⟩ := hmode χ me
  have hd₁ : (1 : ℝ) ≤ nrm d := by
    exact_mod_cast Nat.pos_of_ne_zero (nrm_eq_zero.not.mpr hd)
  let mainN : ℂ := if χ = 1 ∧ TrivialModeR (modeR χ me) then N else 0
  have hp : ‖(∑ I ∈ idealBall K7 N, (vm I : ℂ) * qCharEval χ (gen I) * modeR χ me (emb (gen I))) -
      mainN‖ ≤ D * L * (nrm d : ℝ) ^ k * N / (Real.log N) ^ (B + 1) := by
    have hlog : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
    by_cases hc : χ = 1 ∧ TrivialModeR (modeR χ me)
    · rw [show mainN = N from ite_eq_left hc]
      obtain ⟨rfl, ht⟩ := hc
      have he : (∑ I ∈ idealBall K7 N, (vm I : ℂ) * qCharEval (1 : QChar d) (gen I) *
          modeR (1 : QChar d) me (emb (gen I))) =
          ∑ I ∈ idealBall K7 N, (vm I : ℂ) * qCharEval (1 : QChar d) (gen I) := by
        refine Finset.sum_congr rfl fun I hI => ?_
        rw [← ofRealArch_embR', ht (embR' (gen I)) (embR'_ne_zero (gen_ne_zero (mem_idealBall.mp hI).1)),
          mul_one]
      rw [he]
      have hcop (I : Ideal (𝓞 K7)) (_ : I ≠ 0) :
          qCharEval (1 : QChar d) (gen I) = if IsCoprime I (spanI d) then 1 else 0 := by
        rw [qCharEval_one_apply, ← isCoprime_spanI_iff, spanI_gen]
      have h := hprin N hN d hd (fun I => qCharEval (1 : QChar d) (gen I)) hcop
      rw [Real.rpow_natCast] at h
      have hd_pow := le_self_pow₀ hd₁ (show k ≠ 0 by omega)
      have hD2' : D2 ≤ D * L := (le_max_right _ _).trans (le_mul_of_one_le_right (by positivity) hL)
      exact h.trans (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul hD2' hd_pow (Nat.cast_nonneg _) (by positivity))
          (Nat.cast_nonneg _)) (by positivity))
    · rw [show mainN = 0 from ite_eq_right hc, sub_zero]
      have h := hnon hd χ me hψ hrad hu (not_and_or.mp hc) N hN
      rw [Real.rpow_natCast] at h
      exact h.trans (by gcongr; exact le_max_left _ _)
  have hv : ‖(∑ I ∈ idealBall K7 N, (if χ = 1 then (((dedekindZeta_residue K7)⁻¹ : ℝ) : ℂ) else 0) *
      modeR χ me (emb (gen I))) - mainN‖ ≤
      E * L * (N : ℝ) ^ (1 - δ) := by
    by_cases hc : χ = 1
    · subst χ
      simp only [mainN, ite_true, true_and, ← Finset.mul_sum]
      by_cases hm : TrivialModeR (modeR (1 : QChar d) me)
      · rw [ite_eq_left hm]
        have he : (∑ I ∈ idealBall K7 N, modeR (1 : QChar d) me (emb (gen I))) =
            (((idealBall K7 N).card : ℝ) : ℂ) := by
          calc _ = ∑ _ ∈ idealBall K7 N, (1 : ℂ) := Finset.sum_congr rfl fun I hI => by
                rw [← ofRealArch_embR']
                exact hm (embR' (gen I)) (embR'_ne_zero (gen_ne_zero (mem_idealBall.mp hI).1))
            _ = _ := by simp
        have heq : ((dedekindZeta_residue K7)⁻¹ : ℝ) * (((idealBall K7 N).card : ℝ) : ℂ) - (N : ℂ) =
            (((dedekindZeta_residue K7)⁻¹ * (((idealBall K7 N).card : ℝ) - N * dedekindZeta_residue K7)
              : ℝ) : ℂ) := by
          rw [Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_natCast N,
            mul_sub, mul_left_comm _ (N : ℂ), ← Complex.ofReal_mul _ (dedekindZeta_residue K7),
            inv_mul_cancel₀ hr.ne', Complex.ofReal_one, mul_one]
        rw [he, heq, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.mpr hr)]
        have h := mul_le_mul_of_nonneg_left (hl.1 N (by omega)) (inv_pos.mpr hr).le
        rw [← mul_assoc] at h
        exact h.trans (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity) hL) (by positivity))
      · rw [ite_eq_right hm, sub_zero, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (inv_pos.mpr hr)]
        have hunit (u : (𝓞 K7)ˣ) : modeR (1 : QChar d) me (emb (u : 𝓞 K7)) = 1 := by
          have h := hu u
          rwa [qCharEval_one_apply, ite_eq_left (qIsCoprime_unit d u), one_mul] at h
        have hq1 (x : 𝓞 K7) : qCharEval (1 : QChar (1 : 𝓞 K7)) x = 1 := by
          rw [qCharEval_one_apply, ite_eq_left isCoprime_one_right]
        obtain ⟨ξ, hξ, hrep⟩ := exists_charIdeal (d := (1 : 𝓞 K7)) one_ne_zero 1 (modeR (1 : QChar d) me)
          hψ.norm hψ.mul (fun u => by rw [hq1, one_mul, hunit])
        have hsum : (∑ I ∈ idealBall K7 N, modeR (1 : QChar d) me (emb (gen I))) =
            ∑ I ∈ idealBall K7 N, ξ I := by
          refine Finset.sum_congr rfl fun I hI => ?_
          have h1 := hrep _ (gen_ne_zero (mem_idealBall.mp hI).1)
          rw [spanI_gen, hq1, one_mul] at h1; exact h1.symm
        rw [hsum]
        have hang := hl.2 (d := (1 : 𝓞 K7)) one_ne_zero (χ := 1) hψ (Or.inr hm) ξ hξ hrep N (by omega)
        simp only [show nrm (1 : 𝓞 K7) = 1 by simp [nrm], Nat.cast_one, one_pow, mul_one] at hang
        exact (mul_le_mul_of_nonneg_left hang (inv_pos.mpr hr).le).trans_eq (by unfold E; ring)
    · simp only [mainN, hc, false_and, ite_false, zero_mul, Finset.sum_const_zero, sub_zero, norm_zero]
      positivity
  have hbound := pnt_error_le7 hδ B hN hD₀.le hE.le (zero_le_one.trans hL) (one_le_pow₀ (n := k) hd₁)
  have hc := (norm_sub_le _ _).trans (add_le_add hp hv)
  rw [sub_sub_sub_cancel_right, ← Finset.sum_sub_distrib] at hc
  have H : ‖∑ I ∈ idealBall K7 N, boxCross7 (dedekindZeta_residue K7)⁻¹ χ I *
      modeR χ me (emb (gen I))‖ ≤ T * L * (nrm d : ℝ) ^ k * N / Real.log N ^ B := by
    simp only [boxCross7, sub_mul]
    exact hc.trans hbound
  have hlog : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have hpol : (M + 1) * (nrm d : ℝ) ^ k ≤ ((nrm d : ℝ) + M + 2) ^ (k + 1) := by
    rw [pow_succ']
    exact mul_le_mul (by linarith only [hd₁])
      (pow_le_pow_left₀ (by positivity) (by linarith only [hM]) k) (by positivity) (by positivity)
  have hcoeff : T * L * (nrm d : ℝ) ^ k ≤ T * R * ((nrm d : ℝ) + M + 2) ^ (k + 1) := by
    rw [show T * L * (nrm d : ℝ) ^ k = T * R * ((M + 1) * (nrm d : ℝ) ^ k) by unfold L; ring]
    exact mul_le_mul_of_nonneg_left hpol (by positivity)
  exact H.trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right hcoeff (Nat.cast_nonneg _)) (by positivity))

end Shanks7
end
