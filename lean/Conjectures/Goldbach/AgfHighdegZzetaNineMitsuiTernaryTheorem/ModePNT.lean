import Conjectures.Goldbach.AgfHighdegZzetaNineMitsuiTernaryTheorem.ModeTransfer
import Conjectures.Goldbach.AgfHighdegZzetaNineMitsuiTernaryTheorem.BoxMode
import Conjectures.Goldbach.AgfHighdegZzetaNineMitsuiTernaryTheorem.ArchLipschitz

/- Compare the prime and lattice sums in each compatible mode. -/
open NumberField
open scoped Classical
noncomputable section
namespace CMGoldNine

private theorem pnt_power_le {δ : ℝ} (hδ : 0 < δ) (B : ℕ) {N : ℕ} (hN : 2 ≤ N) :
    (N : ℝ) ^ (1 - δ) ≤ (B.factorial / δ ^ B) * N / Real.log N ^ B := by
  have hx : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hlog : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have hfac : (0 : ℝ) < B.factorial := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have h := Real.pow_div_factorial_le_exp (Real.log N * δ) (by positivity) B
  rw [← Real.rpow_def_of_pos hx, mul_pow, div_le_iff₀ hfac] at h
  have hp : (Real.log N) ^ B ≤ (B.factorial / δ ^ B) * (N : ℝ) ^ δ := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity), mul_comm (B.factorial : ℝ)]
    exact h
  rw [le_div_iff₀ (by positivity)]
  calc
    _ ≤ (N : ℝ) ^ (1 - δ) * (B.factorial / δ ^ B * (N : ℝ) ^ δ) :=
      mul_le_mul_of_nonneg_left hp (by positivity)
    _ = B.factorial / δ ^ B * ((N : ℝ) ^ (1 - δ) * (N : ℝ) ^ δ) := by ring
    _ = _ := by rw [← Real.rpow_add hx, sub_add_cancel, Real.rpow_one]

private theorem pnt_error_le {δ : ℝ} (hδ : 0 < δ) (B : ℕ) {N : ℕ} (hN : 2 ≤ N)
    {A E L d : ℝ} (hA : 0 ≤ A) (hE : 0 ≤ E) (hL : 0 ≤ L) (hd : 1 ≤ d) :
    A * L * d * N / Real.log N ^ (B + 1) + E * L * (N : ℝ) ^ (1 - δ) ≤
      (A / Real.log 2 + E * (B.factorial / δ ^ B)) * L * d * N / Real.log N ^ B := by
  have hlog₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog := Real.log_le_log (by norm_num : (0 : ℝ) < 2)
    (by exact_mod_cast hN : (2 : ℝ) ≤ N)
  have hlogN := hlog₂.trans_le hlog
  have hd₀ := zero_le_one.trans hd
  have h₁ : A * L * d * N / Real.log N ^ (B + 1) ≤
      A / Real.log 2 * L * d * N / Real.log N ^ B := by
    rw [pow_succ]
    refine (div_le_div_of_nonneg_left (by positivity) (by positivity)
      (mul_le_mul_of_nonneg_left hlog (pow_nonneg hlogN.le B))).trans_eq ?_
    ring
  have h₂ : E * L * (N : ℝ) ^ (1 - δ) ≤
      E * (B.factorial / δ ^ B) * L * d * N / Real.log N ^ B := by
    have he := mul_le_mul (le_mul_of_one_le_right (by positivity : 0 ≤ E * L) hd)
      (pnt_power_le hδ B hN) (by positivity) (by positivity)
    exact he.trans_eq (by ring)
  exact (add_le_add h₁ h₂).trans_eq (by ring)

variable {K : Type} [Field K] [NumberField K] [IsPrincipalIdealRing (𝓞 K)]

private def modeMain {d : 𝓞 K} (χ : QChar d) (ψ : Arch K → ℂ) (N : ℕ) : ℂ :=
  if χ = 1 ∧ TrivialMode ψ then N else 0

/-- For the untwisted comparison sum the angular character descends
at level one. Thus there is no coprimality restriction on this sum. -/
private theorem angular_sum_le {δ C : ℝ} {k : ℕ} (hl : LatticeBound K δ C k)
    {ψ : Arch K → ℂ} {L : ℝ} (hψ : GoodMode ψ L)
    (hu : ∀ u : (𝓞 K)ˣ, ψ (emb (u : 𝓞 K)) = 1) (hn : ¬TrivialMode ψ)
    {N : ℕ} (hN : 1 ≤ N) :
    ‖∑ I ∈ idealBall K N, ψ (emb (gen I))‖ ≤ C * L * (N : ℝ) ^ (1 - δ) := by
  have hq (x : 𝓞 K) : qCharEval (1 : QChar (1 : 𝓞 K)) x = 1 := by
    rw [qCharEval_one_apply, ite_eq_left isCoprime_one_right]
  obtain ⟨ξ, hξ, hrep⟩ := exists_charIdeal (d := (1 : 𝓞 K)) one_ne_zero 1 ψ hψ.norm hψ.mul
    (fun u => by rw [hq, one_mul, hu])
  have h := hl.2 (d := (1 : 𝓞 K)) one_ne_zero (χ := 1) hψ (Or.inr hn) ξ hξ hrep N hN
  have hsum : (∑ I ∈ idealBall K N, ψ (emb (gen I))) = ∑ I ∈ idealBall K N, ξ I := by
    refine Finset.sum_congr rfl fun I hI => ?_
    rw [charIdeal_gen hrep (mem_idealBall.mp hI).1, hq, one_mul]
  rw [hsum]
  simpa only [show nrm (1 : 𝓞 K) = 1 by simp [nrm], Nat.cast_one, one_pow, mul_one] using h

private theorem mode_lattice_error {δ C : ℝ} {k : ℕ} (hC : 1 ≤ C)
    (hl : LatticeBound K δ C k) {d : 𝓞 K} (χ : QChar d)
    {ψ : Arch K → ℂ} {L : ℝ} (hψ : GoodMode ψ L)
    (hu : ∀ u : (𝓞 K)ˣ, qCharEval χ (u : 𝓞 K) * ψ (emb (u : 𝓞 K)) = 1)
    {N : ℕ} (hN : 1 ≤ N) :
    ‖(∑ I ∈ idealBall K N, (if χ = 1 then (((dedekindZeta_residue K)⁻¹ : ℝ) : ℂ) else 0) *
        ψ (emb (gen I))) - modeMain χ ψ N‖ ≤
      (dedekindZeta_residue K)⁻¹ * C * L * (N : ℝ) ^ (1 - δ) := by
  have hr := dedekindZeta_residue_pos K
  have hC₀ := zero_le_one.trans hC
  have hL₀ := zero_le_one.trans hψ.one_le
  by_cases hc : χ = 1
  · subst χ
    simp only [modeMain, ite_true, true_and, ← Finset.mul_sum]
    by_cases hm : TrivialMode ψ
    · rw [ite_eq_left hm]
      have he : (∑ I ∈ idealBall K N, ψ (emb (gen I))) = (((idealBall K N).card : ℝ) : ℂ) := by
        calc
          _ = ∑ _ ∈ idealBall K N, (1 : ℂ) := Finset.sum_congr rfl fun I hI =>
            hm _ (emb_ne_zero (gen_ne_zero (mem_idealBall.mp hI).1))
          _ = _ := by simp
      have heq : ((dedekindZeta_residue K)⁻¹ : ℝ) * (((idealBall K N).card : ℝ) : ℂ) - (N : ℂ) =
          (((dedekindZeta_residue K)⁻¹ * (((idealBall K N).card : ℝ) - N * dedekindZeta_residue K)
            : ℝ) : ℂ) := by
        rw [Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_natCast N,
          mul_sub, mul_left_comm _ (N : ℂ), ← Complex.ofReal_mul _ (dedekindZeta_residue K), inv_mul_cancel₀ hr.ne',
          Complex.ofReal_one, mul_one]
      rw [he, heq, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.mpr hr)]
      have h := mul_le_mul_of_nonneg_left (hl.1 N hN) (inv_pos.mpr hr).le
      rw [← mul_assoc] at h
      exact h.trans (mul_le_mul_of_nonneg_right
        (le_mul_of_one_le_right (by positivity) hψ.one_le) (by positivity))
    · have hunit (u : (𝓞 K)ˣ) : ψ (emb (u : 𝓞 K)) = 1 := by
        have h := hu u
        rwa [qCharEval_one_apply, ite_eq_left (qIsCoprime_unit d u), one_mul] at h
      rw [ite_eq_right hm, sub_zero, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hr)]
      exact (mul_le_mul_of_nonneg_left (angular_sum_le hl hψ hunit hm hN)
        (inv_pos.mpr hr).le).trans_eq (by ring)
  · simp only [modeMain, hc, false_and, ite_false, zero_mul,
      Finset.sum_const_zero, sub_zero, norm_zero]
    positivity

/-- Uniform prime estimate with the main term present precisely when
both the finite character and the archimedean mode are trivial. -/
private theorem mode_prime_error (K : Type) [Field K] [NumberField K] [IsTotallyComplex K]
    [IsPrincipalIdealRing (𝓞 K)] {δ C : ℝ} {k : ℕ}
    (hδ : 0 < δ) (hC : 1 ≤ C) (hk : 1 ≤ k)
    (hl : LatticeBound K δ C k) (hsw : SWEstimate K δ)
    (hswp : SWPrincipalEstimate K) (B : ℕ) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ {d : 𝓞 K}, d ≠ 0 → ∀ (χ : QChar d)
      {ψ : Arch K → ℂ} {L : ℝ}, GoodMode ψ L →
      (∀ u : (𝓞 K)ˣ, qCharEval χ (u : 𝓞 K) * ψ (emb (u : 𝓞 K)) = 1) →
      ∀ N : ℕ, 2 ≤ N →
        ‖(∑ I ∈ idealBall K N, (vm I : ℂ) * qCharEval χ (gen I) * ψ (emb (gen I))) -
          modeMain χ ψ N‖ ≤ D * L * (nrm d : ℝ)^k * N / (Real.log N)^(B + 1) := by
  obtain ⟨D, hD, hnon⟩ := mode_transfer K hδ hC hk hl hsw ((B + 1 : ℕ) : ℝ) (by positivity)
  obtain ⟨E, hE, hprin⟩ := hswp ((B + 1 : ℕ) : ℝ) (by positivity)
  refine ⟨max D E, hD.trans (le_max_left _ _), ?_⟩
  intro d hd χ ψ L hψ hu N hN
  have hlog : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have hL : 1 ≤ L := hψ.one_le
  have hL' := zero_lt_one.trans_le hL
  by_cases hc : χ = 1 ∧ TrivialMode ψ
  · rw [modeMain, ite_eq_left hc]
    obtain ⟨rfl, ht⟩ := hc
    have he : (∑ I ∈ idealBall K N, (vm I : ℂ) * qCharEval (1 : QChar d) (gen I) *
        ψ (emb (gen I))) = ∑ I ∈ idealBall K N, (vm I : ℂ) * qCharEval (1 : QChar d) (gen I) := by
      refine Finset.sum_congr rfl fun I hI => ?_
      rw [ht _ (emb_ne_zero (gen_ne_zero (mem_idealBall.mp hI).1)), mul_one]
    rw [he]
    have hcop (I : Ideal (𝓞 K)) (_ : I ≠ 0) :
        qCharEval (1 : QChar d) (gen I) = if IsCoprime I (spanI d) then 1 else 0 := by
      rw [qCharEval_one_apply, ← isCoprime_spanI_iff, spanI_gen]
    have h := hprin N hN d hd (fun I => qCharEval (1 : QChar d) (gen I)) hcop
    rw [Real.rpow_natCast] at h
    have hd' : (1 : ℝ) ≤ nrm d := by
      exact_mod_cast Nat.pos_of_ne_zero (nrm_eq_zero.not.mpr hd)
    have hd₁ := le_self_pow₀ hd' (show k ≠ 0 by omega)
    have hE₁ : E ≤ max D E * L :=
      (le_max_right _ _).trans (le_mul_of_one_le_right (by positivity) hL)
    exact h.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul hE₁ hd₁ (Nat.cast_nonneg _) (by positivity))
        (Nat.cast_nonneg _)) (by positivity))
  · rw [modeMain, ite_eq_right hc, sub_zero]
    have h := hnon hd χ hψ hu (not_and_or.mp hc) N hN
    rw [Real.rpow_natCast] at h
    exact h.trans (by gcongr; exact le_max_left _ _)

/-- For each compatible mode, the prime sum and the lattice comparison
have the same main term. Only one extra power in the frequency and
modulus bound is needed to account for the Lipschitz constant. -/
theorem mode_pnt (K : Type) [Field K] [NumberField K] [IsTotallyComplex K]
    [IsPrincipalIdealRing (𝓞 K)] {δ C : ℝ} {k : ℕ}
    (hδ : 0 < δ) (hC : 1 ≤ C) (hk : 1 ≤ k)
    (hl : LatticeBound K δ C k) (hsw : SWEstimate K δ)
    (hswp : SWPrincipalEstimate K) :
    ModeEstimate K (dedekindZeta_residue K)⁻¹ := by
  obtain ⟨R, hR, hLip⟩ := mode_lipschitz K
  have hR₀ := zero_lt_one.trans_le hR
  have hr := dedekindZeta_residue_pos K
  have hC₀ := zero_lt_one.trans_le hC
  refine ⟨k + 1, fun B => ?_⟩
  obtain ⟨D, hD, hprime⟩ := mode_prime_error K hδ hC hk hl hsw hswp B
  have hD₀ := zero_lt_one.trans_le hD
  let E := (dedekindZeta_residue K)⁻¹ * C
  let T := D / Real.log 2 + E * (B.factorial / δ ^ B)
  have hE : 0 < E := by unfold E; positivity
  have hT : 0 < T := by
    have h₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
    unfold T
    positivity
  refine ⟨T * R, mul_pos hT hR₀, ?_⟩
  intro d hd χ m hu N hN
  let M := ‖fun i => (m i : ℝ)‖
  let L := R * (M + 1)
  have hM : 0 ≤ M := norm_nonneg _
  have hL : 1 ≤ L := one_le_mul_of_one_le_of_one_le hR (by linarith only [hM])
  have hψ : GoodMode (mode χ m) L :=
    ⟨hL, fun x _ => mode_norm χ m x, fun {_ _} => mode_mul χ m,
      fun _ hx _ hr => mode_scale χ m hx hr, hLip χ m⟩
  have hd₁ : (1 : ℝ) ≤ nrm d := by
    exact_mod_cast Nat.pos_of_ne_zero (nrm_eq_zero.not.mpr hd)
  have hbound := pnt_error_le hδ B hN hD₀.le hE.le (zero_le_one.trans hL)
    (one_le_pow₀ (n := k) hd₁)
  have hp := hprime hd χ hψ hu N hN
  have hv := mode_lattice_error hC hl χ hψ hu (by omega : 1 ≤ N)
  have hc := (norm_sub_le _ _).trans (add_le_add hp hv)
  rw [sub_sub_sub_cancel_right, ← Finset.sum_sub_distrib] at hc
  have H :
      ‖∑ I ∈ idealBall K N, boxCross (dedekindZeta_residue K)⁻¹ χ I *
        mode χ m (emb (gen I))‖ ≤ T * L * (nrm d : ℝ) ^ k * N / Real.log N ^ B := by
    simp only [boxCross, sub_mul]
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

end CMGoldNine
end
