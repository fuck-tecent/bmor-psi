import Conjectures.Goldbach.Anon16Fermat5p29.Part2Characters

/- Refinement of Anon16Fermat5p29 Parts 2HalfPlane and 2Characters.
   Use the whole half-plane in the Schwarz estimate. -/
noncomputable section
namespace Fermat543.Bounds
open Fermat529.HalfPlane Complex Metric

def disk (z : ℂ) := 1/2 + (3/5)*((1+z)/(1-z))

lemma disk_pos {z : ℂ} (hz : z ∈ ball (0:ℂ) 1) : 1/2 < (disk z).re := by
  rw [mem_ball_zero_iff] at hz
  have hn : 1-z ≠ 0 := sub_ne_zero.mpr (by rintro rfl; simp at hz)
  have hs : z.re*z.re + z.im*z.im < 1 := by
    rw [← normSq_apply, ← Complex.sq_norm]
    nlinarith [norm_nonneg z]
  have hp : 0 < ((1+z)/(1-z)).re := by
    rw [Complex.div_re, ← add_div]
    apply div_pos _ (Complex.normSq_pos.mpr hn)
    simp only [add_re,sub_re,one_re,add_im,sub_im,one_im]
    nlinarith
  unfold disk
  rw [show (1/2:ℂ) = ((1/2 : ℝ):ℂ) by norm_num,
    show (3/5:ℂ) = ((3/5 : ℝ):ℂ) by norm_num, add_re,ofReal_re,re_ofReal_mul]
  linarith

set_option maxHeartbeats 600000 in
lemma harnack6 {F : ℂ → ℂ} (h : Right F) {t : ℝ} (ht : F (11 / 10) = t) :
    ‖F 1‖ ≤ 6 / 5 * t := by
  have hp : 0 < t := by
    have h' := (h (11 / 10) (by norm_num)).2
    rwa [ht, ofReal_re] at h'
  let g := fun z => (F (disk z) - t) / (F (disk z) + t)
  have hd : DifferentiableOn ℂ g (ball 0 1) := by
    intro z hz
    obtain ⟨hd,hp'⟩ := h _ (disk_pos hz)
    have hn : F (disk z) + t ≠ 0 := by
      intro he
      have := congrArg re he
      simp only [add_re, ofReal_re, zero_re] at this
      linarith
    have he : 1-z ≠ 0 := sub_ne_zero.mpr (by rintro rfl; simp at hz)
    have ha : DifferentiableAt ℂ disk z := by unfold disk; fun_prop (disch := assumption)
    have hb := hd.comp z ha
    exact ((hb.sub_const _).div (hb.add_const _) hn).differentiableWithinAt
  have hg : g 0 = 0 := by simp [g,show disk 0 = 11/10 by unfold disk; norm_num,ht]
  have hm : Set.MapsTo g (ball 0 1) (closedBall (g 0) 1) := by
    intro z hz
    rw [hg,mem_closedBall_zero_iff]
    dsimp [g]
    rw [norm_div]
    exact div_le_one_of_le₀ (cayley (h _ (disk_pos hz)).2 hp) (norm_nonneg _)
  have hb := dist_le_div_mul_dist_of_mapsTo_ball hd hm
    (show (-1/11 : ℂ) ∈ ball 0 1 by rw [mem_ball_zero_iff]; norm_num)
  rw [hg,dist_zero_right,dist_zero_right] at hb
  have hn : F 1 + t ≠ 0 := by
    intro h0
    have := congrArg re h0
    simp only [add_re, ofReal_re, zero_re] at this
    linarith [(h 1 (by norm_num)).2]
  unfold g at hb
  rw [show disk (-1/11) = 1 by unfold disk; norm_num, norm_div,
    div_le_iff₀ (norm_pos_iff.mpr hn)] at hb
  norm_num at hb
  have ha := norm_sub_norm_le (F 1) (t:ℂ)
  have hc := norm_add_le (F 1) (t:ℂ)
  rw [Complex.norm_of_nonneg hp.le] at ha hc
  linarith

set_option maxHeartbeats 800000 in
theorem poleN {n : ℕ} (hn : 0 < n) {F G : ℂ → ℂ} (hf : Right F) (hg : Right G)
    {u v : ℝ} (hu : F (11/10) = u) (hv : G (11/10) = v) (hs : 132 / 16900 * (130 + 3/5*(u+v))^2 < Real.sqrt n)
    (hr : ∃ A : ℝ, ∀ x : ℝ, 2 ≤ x →
      Real.exp (Real.log (n:ℝ) * x) * ‖F x - G x - 1 / ((x : ℂ)-1)‖ ≤ A) : False := by
  obtain ⟨A,hA⟩ := hr
  have ht : ∃ A : ℝ, ∀ x : ℝ, 2 ≤ x →
      Real.exp (Real.log (n:ℝ) * x) * ‖kernel F G x‖ ≤ A := by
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
  have hh := transfer (Real.log_nonneg (by exact_mod_cast hn : (1:ℝ) ≤ (n:ℝ)))
    (kernel_diff hf hg) (kernel_bound hf hg) ht
  rw [Real.exp_half,Real.exp_log (by exact_mod_cast hn : (0:ℝ) < (n:ℝ))] at hh
  have hv' : ‖kernel F G 1‖ = 1 / (‖F 1 + 130‖ * ‖G 1 + 130‖) := by
    simp [kernel]
  have hp := mul_le_mul (shift (hf 1 (by norm_num)).2)
    (shift (hg 1 (by norm_num)).2) (by norm_num) (norm_nonneg _)
  rw [hv',←mul_div_assoc,mul_one,div_le_iff₀ (by linarith)] at hh

  have hsum : ‖F 1 + 130‖ + ‖G 1 + 130‖ ≤ 2 * (130 + 3/5*(u+v)) := by
    have ha := norm_add_le (F 1) 130
    have hb := norm_add_le (G 1) 130
    norm_num at ha hb
    linarith [harnack6 hf hu, harnack6 hg hv]
  have hprod : ‖F 1 + 130‖ * ‖G 1 + 130‖ ≤ (130 + 3/5*(u+v))^2 := by
    nlinarith [sq_nonneg (‖F 1 + 130‖ - ‖G 1 + 130‖),
      pow_le_pow_left₀ (by positivity) hsum 2]
  linarith

open NumberField Ideal IsDedekindDomain
open scoped nonZeroDivisors
variable {K : Type} [Field K] [NumberField K]
lemma term_boundN {n : ℕ} (hn : 0 < n) {χ : ClassGroup (𝓞 K) →* ℂˣ}
    (hχ : ∀ I : (Ideal (𝓞 K))⁰, absNorm (I:Ideal (𝓞 K)) ≤ n →
      χ (ClassGroup.mk0 I) = 1) (i : Powers K) {x : ℝ} (hx : 2 ≤ x) :
    Real.exp (Real.log (n:ℝ) * x) * ((1 - sign χ i) * term i x) ≤
    Real.exp (Real.log (n:ℝ) * 2) * ((1 - sign χ i) * term i 2) := by
  by_cases h : absNorm (powerIdeal i : Ideal (𝓞 K)) ≤ n
  · simp [sign,hχ _ h]
  have hl : Real.log (n:ℝ) ≤ logNorm i := by
    apply Real.log_le_log (by exact_mod_cast hn)
    exact_mod_cast le_of_not_ge h
  have hp : 0 ≤ 1 - sign χ i := by unfold sign; split <;> norm_num
  have hq : 1 ≤ i.1.asIdeal.absNorm :=
    absNorm_pos_of_nonZeroDivisors ⟨i.1.asIdeal, mem_nonZeroDivisors_of_ne_zero i.1.ne_bot⟩
  have hm : 0 ≤ Real.log (i.1.asIdeal.absNorm : ℝ) :=
    Real.log_nonneg (by exact_mod_cast hq)
  have he (y : ℝ) : Real.exp (Real.log (n:ℝ) * y) * ((1 - sign χ i) * term i y) =
      ((1 - sign χ i) * Real.log (i.1.asIdeal.absNorm : ℝ)) *
        Real.exp ((Real.log (n:ℝ) - logNorm i) * y) := by
    unfold term
    rw [sub_mul (Real.log (n:ℝ)), sub_eq_add_neg (Real.log (n:ℝ) * y), Real.exp_add]
    ring
  rw [he,he]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg hp hm)
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hx (sub_nonpos.mpr hl))


end Fermat543.Bounds
end
