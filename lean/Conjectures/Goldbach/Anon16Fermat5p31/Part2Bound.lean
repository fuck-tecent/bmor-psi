import Conjectures.Goldbach.Anon16Fermat5p31.Part1Parity

import Conjectures.Goldbach.Anon16Fermat5p29.Part2Detect

/- Adapt the numerical estimates of the verified exponent 29 argument.
   The field discriminant bound here allows log absolute discriminant up to 177. -/
noncomputable section
namespace Fermat531.HalfPlane
open Complex Filter Metric Fermat529.HalfPlane
open scoped Topology

/-- A pole of residue one cannot be hidden by two positive real part functions
whose difference away from the pole is supported beyond the indicated norm. -/
theorem pole {F G : ℂ → ℂ} (hf : Right F) (hg : Right G)
    {u v : ℝ} (hu : F (11/10) = u) (hv : G (11/10) = v) (hs : u + v ≤ 189)
    (hr : ∃ A : ℝ, ∀ x : ℝ, 2 ≤ x →
      Real.exp (Real.log 500000 * x) * ‖F x - G x - 1 / ((x : ℂ)-1)‖ ≤ A) : False := by
  obtain ⟨A,hA⟩ := hr
  have ht : ∃ A : ℝ, ∀ x : ℝ, 2 ≤ x →
      Real.exp (Real.log 500000 * x) * ‖kernel F G x‖ ≤ A := by
    refine ⟨A,fun x hx => le_trans ?_ (hA x hx)⟩
    apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
    have hz : 1 / 2 < (x:ℂ).re := by rw [ofReal_re]; linarith
    have hn : (x:ℂ) ≠ 0 := ofReal_ne_zero.mpr (by linarith)
    have hn' : (x:ℂ) - 1 ≠ 0 := by
      rw [sub_ne_zero,Ne,ofReal_eq_one]
      linarith
    unfold kernel
    have he : ((x:ℂ)-1)/x * (F x - G x) - 1/x =
        ((x:ℂ)-1)/x * (F x - G x - 1/((x:ℂ)-1)) := by field_simp
    rw [he,norm_div,norm_mul,norm_mul]
    have hd := mul_le_mul (shift (hf x hz).2) (shift (hg x hz).2)
      (by norm_num) (norm_nonneg _)
    exact (div_le_self (by positivity) (by linarith)).trans
      (mul_le_of_le_one_left (norm_nonneg _) (blaschke hz))
  have hh := transfer (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 500000))
    (kernel_diff hf hg) (kernel_bound hf hg) ht
  rw [Real.exp_half,Real.exp_log (by norm_num : (0:ℝ) < 500000)] at hh
  have hv' : ‖kernel F G 1‖ = 1 / (‖F 1 + 130‖ * ‖G 1 + 130‖) := by
    simp [kernel]
  have hp := mul_le_mul (shift (hf 1 (by norm_num)).2)
    (shift (hg 1 (by norm_num)).2) (by norm_num) (norm_nonneg _)
  rw [hv',←mul_div_assoc,mul_one,div_le_iff₀ (by linarith)] at hh
  have hsum : ‖F 1 + 130‖ + ‖G 1 + 130‖ ≤ 526 := by
    have ha := norm_add_le (F 1) 130
    have hb := norm_add_le (G 1) 130
    norm_num at ha hb
    linarith [harnack hf hu, harnack hg hv]
  have hprod : ‖F 1 + 130‖ * ‖G 1 + 130‖ ≤ 69169 := by
    nlinarith [sq_nonneg (‖F 1 + 130‖ - ‖G 1 + 130‖),
      pow_le_pow_left₀ (by positivity) hsum 2]
  have : (700 : ℝ) ≤ Real.sqrt 500000 := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]
    norm_num
  linarith

open NumberField Ideal IsDedekindDomain Fermat531.Certificate
open scoped nonZeroDivisors
variable {K : Type*} [Field K] [NumberField K]

theorem detects {χ : ClassGroup (𝓞 K) →* ℂˣ} (hd : EulerData χ)
    (hb : Real.log |(discr K : ℝ)| ≤ 177) :
    ∃ I : (Ideal (𝓞 K))⁰, absNorm (I:Ideal (𝓞 K)) ≤ 500000 ∧ χ (ClassGroup.mk0 I) ≠ 1 := by
  by_contra! hχ
  obtain ⟨F,G,a,hf,hg,ha,he⟩ := hd
  obtain ⟨u,v,hu,hv,hu',hv'⟩ := he (11/10) le_rfl
  rw [Complex.ofReal_div,Complex.ofReal_ofNat,Complex.ofReal_ofNat] at hu hv
  apply pole hf hg hu hv
  · linarith [initial_bound hu' hv']
  obtain ⟨u₂,v₂,hu₂,hv₂,hu₂',hv₂'⟩ := he 2 (by norm_num)
  refine ⟨Real.exp (Real.log 500000 * 2) *
    ‖F (↑(2:ℝ)) - G (↑(2:ℝ)) - 1 / ((↑(2:ℝ):ℂ)-1)‖, fun x hx => ?_⟩
  obtain ⟨uₓ,vₓ,huₓ,hvₓ,huₓ',hvₓ'⟩ := he x (by linarith)
  exact hasSum_le (fun i => term_bound hχ i hx)
    ((difference huₓ hvₓ huₓ' hvₓ').mul_left _) ((difference hu₂ hv₂ hu₂' hv₂').mul_left _)

theorem generation_of_euler
    (hd : ∀ χ : ClassGroup (𝓞 K) →* ℂˣ, χ ≠ 1 → (∀ x, χ (x^2) = 1) → EulerData χ)
    (hb : Real.log |(discr K : ℝ)| ≤ 177)
    {P : (Ideal (𝓞 K))⁰} (h : Obstruction P) :
    absNorm (P : Ideal (𝓞 K)) ≤ 500000 := by
  obtain ⟨χ,hχ,hq⟩ := separate h.bad
  obtain ⟨I,hI,hne⟩ := detects (hd χ (by rintro rfl; exact hχ rfl) hq) hb
  by_contra! hn
  obtain ⟨x,hx⟩ := (isSquare_iff_exists_sq _).mp (h.least I (hI.trans_lt hn))
  exact hne (hx.symm ▸ hq x)

theorem log_discr_bound (hd : |discr K| ≤ 31^31 * 10^30) :
    Real.log |(discr K : ℝ)| ≤ 177 := by
  apply (Real.log_le_iff_le_exp (abs_pos.mpr (Int.cast_ne_zero.mpr (discr_ne_zero K)))).mpr
  have h : |(discr K : ℝ)| ≤ 31^31 * 10^30 := by exact_mod_cast hd
  rw [show (177:ℝ) = (↑(177:ℕ):ℝ) * 1 by norm_num, Real.exp_nat_mul]
  apply h.trans
  refine le_trans ?_ (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 27/10)
    (by linarith [Real.exp_one_gt_d9] : (27:ℝ)/10 ≤ Real.exp 1) 177)
  norm_num

end Fermat531.HalfPlane
end
