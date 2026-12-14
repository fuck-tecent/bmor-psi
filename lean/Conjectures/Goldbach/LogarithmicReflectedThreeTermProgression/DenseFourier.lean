import Conjectures.Goldbach.LogarithmicReflectedThreeTermProgression.FourierPT
import Conjectures.Goldbach.LogarithmicReflectedThreeTermProgression.CutModel

/-! The arithmetic cut discrepancy with two coordinates and normalized Fourier coefficients. -/

noncomputable section
namespace ShortAP
open Finset ShortGT
open scoped BigOperators ComplexConjugate

variable {q : ℕ} [NeZero q]

private def pairAvg (f u v : ZMod q → ℝ) : ℝ :=
  𝔼 x, 𝔼 y, f (x+y) * (u x * v y)

private lemma cutCorr_two (f : ZMod q → ℝ) {t : Fin 2 → (Fin 2 → ZMod q) → ℝ}
    (ht : CutTest 2 t) :
    cutCorr 2 q f t = pairAvg f (fun x => t 1 ![x,0]) (fun y => t 0 ![0,y]) := by
  have h0 (x y : ZMod q) : t 0 ![x,y] = t 0 ![0,y] := by
    refine ht.2 0 _ _ ?_
    intro j hj
    fin_cases j
    · exact False.elim (hj rfl)
    · rfl
  have h1 (x y : ZMod q) : t 1 ![x,y] = t 1 ![x,0] := by
    refine ht.2 1 _ _ ?_
    intro j hj
    fin_cases j
    · rfl
    · exact False.elim (hj rfl)
  unfold cutCorr pairAvg
  rw [← (finTwoArrowEquiv (ZMod q)).symm.sum_comp, Fintype.sum_prod_type]
  simp only [Fintype.expect_eq_sum_div_card, ZMod.card, ← Finset.sum_div,
    div_div, sq, finTwoArrowEquiv_symm_apply, Fin.sum_univ_two,
    Fin.prod_univ_two]
  congr 1
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  rw [h0, h1, mul_comm (t 0 _)]
  rfl

private lemma pairAvg_of_cut {f : ZMod q → ℝ} {δ : ℝ} (h : CutSmall 2 q f δ)
    (u v : ZMod q → ℝ) (hu : ∀ x, 0 ≤ u x ∧ u x ≤ 1) (hv : ∀ y, 0 ≤ v y ∧ v y ≤ 1) :
    |pairAvg f u v| ≤ δ := by
  let t : Fin 2 → (Fin 2 → ZMod q) → ℝ := ![fun z => v (z 1), fun z => u (z 0)]
  have ht : CutTest 2 t := by
    constructor
    · intro i z
      fin_cases i
      · exact hv (z 1)
      · exact hu (z 0)
    · intro i x y he
      fin_cases i
      · exact congrArg v (he 1 (by decide))
      · exact congrArg u (he 0 (by decide))
  have hh := h t ht
  rw [cutCorr_two f ht] at hh
  exact hh

omit [NeZero q] in
private lemma split_unit {u : ZMod q → ℝ} (hu : ∀ x, |u x| ≤ 1) :
    ∃ u₁ u₂ : ZMod q → ℝ, (∀ x, 0 ≤ u₁ x ∧ u₁ x ≤ 1) ∧
      (∀ x, 0 ≤ u₂ x ∧ u₂ x ≤ 1) ∧ u = u₁ - u₂ := by
  refine ⟨fun x => max (u x) 0, fun x => max (-u x) 0,
    fun x => ⟨le_max_right _ _, max_le ((le_abs_self _).trans (hu x)) zero_le_one⟩,
    fun x => ⟨le_max_right _ _, max_le ((neg_le_abs _).trans (hu x)) zero_le_one⟩, ?_⟩
  funext x
  simp only [Pi.sub_apply]
  rcases le_total 0 (u x) with h | h
  · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), sub_zero]
  · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h), zero_sub, neg_neg]

private lemma pairAvg_signed {f : ZMod q → ℝ} {δ : ℝ} (h : CutSmall 2 q f δ)
    (u v : ZMod q → ℝ) (hu : ∀ x, |u x| ≤ 1) (hv : ∀ y, |v y| ≤ 1) :
    |pairAvg f u v| ≤ 4 * δ := by
  obtain ⟨u₁, u₂, hu₁, hu₂, rfl⟩ := split_unit hu
  obtain ⟨v₁, v₂, hv₁, hv₂, rfl⟩ := split_unit hv
  have he : pairAvg f (u₁ - u₂) (v₁ - v₂) =
      (pairAvg f u₁ v₁ - pairAvg f u₂ v₁) - (pairAvg f u₁ v₂ - pairAvg f u₂ v₂) := by
    simp only [pairAvg, Pi.sub_apply, sub_mul, mul_sub, expect_sub_distrib]
  rw [he]
  refine (abs_sub _ _).trans ((add_le_add (abs_sub _ _) (abs_sub _ _)).trans ?_)
  linarith only [pairAvg_of_cut h _ _ hu₁ hv₁, pairAvg_of_cut h _ _ hu₁ hv₂,
    pairAvg_of_cut h _ _ hu₂ hv₁, pairAvg_of_cut h _ _ hu₂ hv₂]

private lemma hat_of_cut {f : ZMod q → ℝ} {δ : ℝ} (h : CutSmall 2 q f δ)
    (ξ : ZMod q) : ‖hat f ξ‖ ≤ 16 * δ := by
  let u (x : ZMod q) := (phase ξ x).re
  let v (x : ZMod q) := (phase ξ x).im
  have hu (x) : |u x| ≤ 1 := (Complex.abs_re_le_norm _).trans_eq (norm_phase ξ x)
  have hv (x) : |v x| ≤ 1 := (Complex.abs_im_le_norm _).trans_eq (norm_phase ξ x)
  have hh : hat f ξ = 𝔼 x, 𝔼 y, (f (x+y) : ℂ) * (phase ξ x * phase ξ y) := by
    simp_rw [← phase_add]
    rw [← Fintype.expect_const (ι := ZMod q) (hat f ξ)]
    apply expect_congr rfl
    intro x _
    exact (Fintype.expect_equiv (Equiv.addLeft x) _ _ (fun _ => rfl)).symm
  have hre : (hat f ξ).re = pairAvg f u u - pairAvg f v v := by
    simp only [hh, Complex.re_expect, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, mul_sub, expect_sub_distrib, pairAvg, u, v]
  have him : (hat f ξ).im = pairAvg f u v + pairAvg f v u := by
    simp only [hh, Complex.im_expect, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, add_zero, mul_add, expect_add_distrib, pairAvg, u, v]
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  rw [hre, him]
  refine (add_le_add (abs_sub _ _) (abs_add_le _ _)).trans ?_
  linarith only [pairAvg_signed h _ _ hu hu, pairAvg_signed h _ _ hu hv,
    pairAvg_signed h _ _ hv hu, pairAvg_signed h _ _ hv hv]

private lemma pairAvg_eq_hat (f u v : ZMod q → ℝ) :
    (pairAvg f u v : ℂ) =
      ∑ ξ, hat f ξ * (conj (hat u ξ) * conj (hat v ξ)) := by
  simp only [pairAvg, Complex.ofReal_expect, Complex.ofReal_mul]
  simp_rw [hat_inv f, sum_mul, expect_sum_comm]
  refine sum_congr rfl fun ξ _ => ?_
  simp only [hat, map_expect, map_mul, Complex.conj_ofReal, phase_add]
  rw [Finset.expect_mul_expect, Finset.mul_expect]
  simp only [Finset.mul_expect]
  refine expect_congr rfl fun x _ => expect_congr rfl fun y _ => ?_
  ring

private lemma pairAvg_le_of_hat {f : ZMod q → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hf : ∀ ξ, ‖hat f ξ‖ ≤ δ)
    (u v : ZMod q → ℝ) (hu : ∀ x, 0 ≤ u x ∧ u x ≤ 1) (hv : ∀ x, 0 ≤ v x ∧ v x ≤ 1) :
    |pairAvg f u v| ≤ δ := by
  have bnd (w : ZMod q → ℝ) (hw : ∀ x, 0 ≤ w x ∧ w x ≤ 1) : (𝔼 x, w x ^ 2) ≤ 1 := by
    refine expect_le univ_nonempty fun x _ => ?_
    exact pow_le_one₀ (hw x).1 (hw x).2
  rw [← Real.norm_eq_abs, ← Complex.norm_real, pairAvg_eq_hat]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ ξ, δ / 2 * (‖hat u ξ‖ ^ 2 + ‖hat v ξ‖ ^ 2) := by
      refine sum_le_sum fun ξ _ => ?_
      simp only [norm_mul, Complex.norm_conj]
      calc
        _ ≤ δ * (‖hat u ξ‖ * ‖hat v ξ‖) := by gcongr; exact hf ξ
        _ ≤ _ := by nlinarith only [mul_nonneg hδ.le (sq_nonneg (‖hat u ξ‖ - ‖hat v ξ‖))]
    _ ≤ δ := by
      rw [← Finset.mul_sum, sum_add_distrib, parseval, parseval]
      nlinarith only [mul_le_mul_of_nonneg_left (bnd u hu) hδ.le,
        mul_le_mul_of_nonneg_left (bnd v hv) hδ.le]

private lemma cut_of_energy {f : ZMod q → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hf : energy f ≤ δ ^ 4) : CutSmall 2 q f δ := by
  have hh (ξ) : ‖hat f ξ‖ ≤ δ := by
    rw [energy_eq] at hf
    have h : ‖hat f ξ‖ ^ 4 ≤ δ ^ 4 :=
      (single_le_sum (f := fun t => ‖hat f t‖ ^ 4) (fun _ _ => by positivity)
        (mem_univ ξ)).trans hf
    exact le_of_not_gt fun he => (pow_lt_pow_left₀ he hδ.le (by decide : 4 ≠ 0)).not_ge h
  intro t ht
  rw [cutCorr_two f ht]
  exact pairAvg_le_of_hat hδ hh _ _ (fun x => ht.1 1 ![x,0]) (fun y => ht.1 0 ![0,y])

theorem dense_fourier {σ : ℝ} (hσ : 0 < σ) :
    ∃ η : ℝ, 0 < η ∧ ∀ (q : ℕ) [NeZero q] (w F : ZMod q → ℝ),
      energy (Δ w) ≤ η → (∀ x, 0 ≤ F x ∧ F x ≤ w x) →
      ∃ F' : ZMod q → ℝ, (∀ x, 0 ≤ F' x ∧ F' x ≤ 1) ∧
        ∀ ξ, ‖hat (fun x => F x - F' x) ξ‖ ≤ σ := by
  obtain ⟨δ, hδ, hm⟩ := ShortGT.dense_model 2 le_rfl (σ/16) (by positivity)
  refine ⟨δ^4, by positivity, ?_⟩
  intro q _ w F hw hF
  obtain ⟨F', hF', hcut⟩ := hm q w F (cut_of_energy (f := Δ w) hδ hw) hF
  refine ⟨F', hF', fun ξ => (hat_of_cut hcut ξ).trans ?_⟩
  exact le_of_eq (by ring)

end ShortAP
