import Conjectures.Goldbach.KcDeviationShortIntervalExceptionsV2.Spectrum

open Finset MeasureTheory Real
open scoped BigOperators Pointwise NNReal
namespace ShortIntervalExceptions.Spectrum
noncomputable section

abbrev Law := AddMonoidAlgebra ℝ≥0 ℤ
abbrev atoms (P : Law) := P.coeff.support
abbrev wt (P : Law) (x : ℤ) : ℝ := P.coeff x
def total (P : Law) := ∑ x ∈ atoms P, wt P x
def entropy (P : Law) := -(∑ x ∈ atoms P, wt P x * Real.log (wt P x))
def tr (P : Law) := poly (atoms P) (wt P)
def spectrum (P : Law) (ε : ℝ) := Gamma (atoms P) (wt P) ε

private def ev (ξ : Circle₁) : Law →ₐ[ℝ≥0] ℂ :=
  AddMonoidAlgebra.lift ℝ≥0 ℂ ℤ
    { toFun := fun x => char x.toAdd ξ
      map_one' := fourier_zero
      map_mul' := fun _ _ => fourier_add }

lemma tr_eq (P : Law) (ξ : Circle₁) : tr P ξ = ev ξ P := by
  rw [tr,poly_apply,ev,AddMonoidAlgebra.lift_apply']
  rfl

lemma tr_pow_mul (Y U : Law) (m : ℕ) (ξ : Circle₁) :
    tr (Y^m*U) ξ = (tr Y ξ)^m*tr U ξ := by simp only [tr_eq,map_mul,map_pow]

lemma tr_zero (P : Law) : tr P 0 = (total P : ℂ) := by
  simp [tr,poly_apply,total,char,fourier_apply]

lemma norm_tr_le (P : Law) (ξ : Circle₁) : ‖tr P ξ‖ ≤ total P := by
  rw [tr,poly_apply]
  apply (norm_sum_le ..).trans
  simp [total,char,fourier_apply,Circle.norm_coe]

def uniform (A : Finset ℤ) : Law := AddMonoidAlgebra.ofCoeff
  (Finsupp.indicator A fun _ _ => (A.card : ℝ≥0)⁻¹)

lemma uniform_atoms (A : Finset ℤ) (hA : A.Nonempty) : atoms (uniform A) = A := by
  ext x
  simp [uniform,atoms,Finsupp.indicator_apply,Finsupp.mem_support_iff,hA.card_pos.ne']

lemma uniform_wt (A : Finset ℤ) {x : ℤ} (hx : x ∈ A) : wt (uniform A) x = (A.card:ℝ)⁻¹ := by
  simp [wt,uniform,Finsupp.indicator_apply,hx]

lemma total_uniform (A : Finset ℤ) (hA : A.Nonempty) : total (uniform A) = 1 := by
  rw [total,uniform_atoms _ hA]
  simp [Finset.sum_congr rfl (fun a (ha : a ∈ A) => uniform_wt A ha),hA.card_pos.ne']

lemma integral_uniform (A : Finset ℤ) (hA : A.Nonempty) :
    ∫ ξ, ‖tr (uniform A) ξ‖^2 ∂μ = (A.card:ℝ)⁻¹ := by
  rw [tr,parseval,uniform_atoms _ hA]
  calc
    _ = ∑ _ ∈ A, ((A.card:ℝ)⁻¹)^2 := sum_congr rfl fun a ha => by rw [uniform_wt A ha]
    _ = _ := by simp [pow_two,hA.card_pos.ne']

lemma exp_neg_entropy (P : Law) (hP : total P = 1) :
    Real.exp (-entropy P) ≤ ∑ a ∈ atoms P, (wt P a)^2 := by
  have hpos (x) (hx : x ∈ atoms P) : 0 < wt P x :=
    NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hx))
  have hj := strictConcaveOn_log_Ioi.concaveOn.le_map_sum
    (fun x hx => (hpos x hx).le) hP (fun x hx => hpos x hx)
  have hsum : 0 < ∑ a ∈ atoms P, (wt P a)^2 := by
    apply sum_pos (fun a ha => pow_pos (hpos a ha) 2)
    by_contra! he
    simp [total,he] at hP
  rw [← Real.exp_log hsum,Real.exp_le_exp]
  simpa [smul_eq_mul,entropy,pow_two] using hj

/-- Derive a lower bound for the Haar measure of the high spectrum from
the Shannon entropy of the law of m independent summands plus a uniform law. -/
theorem entropy_spectrum (Y : Law) (hY : total Y=1) (A : Finset ℤ) (hA : A.Nonempty)
    (m : ℕ) {ε τ : ℝ} (hε : ε^2 ≤ 1)
    (hcut : τ+Real.log 2 ≤ 2*m*ε^2)
    (hent : entropy (Y^m * uniform A) ≤ Real.log A.card + τ) :
    Real.exp (-τ)/(2*A.card) ≤ μ.real (spectrum Y ε) := by
  let U := uniform A
  let P := Y^m * U
  let G := spectrum Y ε
  have hG : MeasurableSet G := measurable_gamma ..
  have hu : total U = 1 := total_uniform _ hA
  have hP : total P = 1 := by
    have he := tr_pow_mul Y U m 0
    rw [tr_zero,tr_zero,tr_zero,hY,hu] at he
    exact_mod_cast (show (total P : ℂ) = 1 by simpa [P] using he)
  have ha : (0:ℝ) < A.card := by exact_mod_cast hA.card_pos
  have hint (D : Law) : Integrable (fun ξ => ‖tr D ξ‖^2) μ :=
    ((tr D).continuous.norm.pow 2).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hlow : Real.exp (-τ)/A.card ≤ ∫ ξ, ‖tr P ξ‖^2 ∂μ := calc
    _ = Real.exp (-(Real.log A.card + τ)) := by
      rw [neg_add_rev,Real.exp_add,Real.exp_neg (Real.log _),Real.exp_log ha,div_eq_mul_inv]
    _ ≤ Real.exp (-entropy P) := Real.exp_le_exp.mpr (neg_le_neg hent)
    _ ≤ _ := (exp_neg_entropy P hP).trans_eq (parseval ..).symm
  let c := (1-ε^2)^(2*m)
  have hc : 0 ≤ c := pow_nonneg (by linarith) _
  have hsmall : c ≤ Real.exp (-τ)/2 := calc
    _ ≤ (Real.exp (-ε^2))^(2*m) := pow_le_pow_left₀ (by linarith) (Real.one_sub_le_exp_neg _) _
    _ = Real.exp (-(2*m*ε^2)) := by rw [← Real.exp_nat_mul]; push_cast; ring_nf
    _ ≤ Real.exp (-τ-Real.log 2) := Real.exp_le_exp.mpr (by linarith)
    _ = _ := by rw [Real.exp_sub,Real.exp_log (by norm_num : (0:ℝ)<2)]
  have hoff : ∫ ξ in Gᶜ, ‖tr P ξ‖^2 ∂μ ≤ c/A.card := calc
    _ ≤ ∫ ξ in Gᶜ, c*‖tr U ξ‖^2 ∂μ := by
      apply setIntegral_mono_on (hint P).integrableOn ((hint U).const_mul c).integrableOn hG.compl
      intro ξ hξ
      have hξ' : ‖tr Y ξ‖ < 1-ε^2 := lt_of_not_ge hξ
      rw [show P=Y^m*U by rfl,tr_pow_mul,norm_mul,norm_pow,mul_pow,← pow_mul]
      gcongr
      simpa [c,mul_comm] using pow_le_pow_left₀ (norm_nonneg _) hξ'.le (m*2)
    _ ≤ ∫ ξ, c*‖tr U ξ‖^2 ∂μ := setIntegral_le_integral ((hint U).const_mul c)
      (Filter.Eventually.of_forall (fun ξ => mul_nonneg hc (sq_nonneg _)))
    _ = _ := by rw [integral_const_mul,integral_uniform _ hA,div_eq_mul_inv]
  have hon : ∫ ξ in G, ‖tr P ξ‖^2 ∂μ ≤ μ.real G := calc
    _ ≤ ∫ _ in G, (1:ℝ) ∂μ := by
      apply setIntegral_mono_on (hint P).integrableOn (integrable_const _) hG
      intro ξ _
      have hh := (norm_tr_le P ξ).trans_eq hP
      exact pow_le_one₀ (norm_nonneg _) hh
    _ = _ := by simp
  have he := integral_add_compl hG (hint P)
  have hc' : c/A.card ≤ (Real.exp (-τ)/2)/A.card := by gcongr
  have hn : Real.exp (-τ)/(2*A.card) = (Real.exp (-τ)/2)/A.card := by ring
  rw [hn]
  linarith [show Real.exp (-τ)/A.card = 2*((Real.exp (-τ)/2)/A.card) by ring]

theorem entropy_wide (Y : Law) (hY : total Y=1) (A : Finset ℤ) (hA : A.Nonempty)
    (m : ℕ) {ε τ : ℝ} (hε : ε^2 ≤ 1) (hcut : τ+Real.log 2 ≤ 2*m*ε^2)
    (hent : entropy (Y^m * uniform A) ≤ Real.log A.card + τ) :
    ∃ F : Finset ℤ, (∀ k, k ∈ F ↔ k ∈ nearSet (spectrum Y ε) (1/8)) ∧
      (F.card:ℝ) ≤ 4*A.card*Real.exp τ := by
  have hm := entropy_spectrum Y hY A hA m hε hcut hent
  have ha : (0:ℝ)<A.card := by exact_mod_cast hA.card_pos
  have hp := lt_of_lt_of_le (by positivity) hm
  obtain ⟨F,hF,hsize⟩ := finite_wide _ (measurable_gamma ..) hp
  refine ⟨F,hF,hsize.trans ?_⟩
  calc
    _ ≤ 2/(Real.exp (-τ)/(2*A.card)) := by gcongr; exact hm
    _ = _ := by rw [Real.exp_neg]; field_simp; norm_num

end
end ShortIntervalExceptions.Spectrum
