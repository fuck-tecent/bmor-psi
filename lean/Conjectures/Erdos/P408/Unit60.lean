import Conjectures.Erdos.P408.Unit1
import Conjectures.Erdos.P408.Unit11
import Conjectures.Erdos.P408.Unit12
import Conjectures.Erdos.P408.Unit16
import Conjectures.Erdos.P408.Unit18
import Conjectures.Erdos.P408.Unit2
import Conjectures.Erdos.P408.Unit21
import Conjectures.Erdos.P408.Unit28
import Conjectures.Erdos.P408.Unit29
import Conjectures.Erdos.P408.Unit31
import Conjectures.Erdos.P408.Unit33
import Conjectures.Erdos.P408.Unit43
import Conjectures.Erdos.P408.Unit44
import Conjectures.Erdos.P408.Unit45
import Conjectures.Erdos.P408.Unit5
import Conjectures.Erdos.P408.Unit50
import Conjectures.Erdos.P408.Unit51
import Conjectures.Erdos.P408.Unit57
import Conjectures.Erdos.P408.Unit58
import Conjectures.Erdos.P408.Unit59
import Conjectures.Erdos.P408.Unit8
import Conjectures.Erdos.P408.Unit9
import Mathlib.Data.Fin.Tuple.Finset

section
namespace Erdos408.TwoSided.ConstHigh
open Finset MeasureTheory
section Fixed
variable {x Y σ δ θ T₀ c a b C₈ CNN Nexp JB Hc: ℝ} {h: ℤ} {k: ℕ} {Ps: Finset ℕ}
  {H A₀ : ℕ → ℂ}
theorem integral_boxResidual_error_le
    (hmodel : ∀ R : ℝ, 1 ≤ R → ∑ n ∈ Finset.Ioc ⌊R⌋₊ ⌊2 * R⌋₊,
      ‖H n - ∑ d ∈ n.divisors, A₀ d‖ ^ 2 ≤ CNN * R * Real.log x ^ (-Nexp))
    (hx : 1 < x) (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 2) {i : ℕ}
    (hfac : b - a + 8 * grid δ (i + 1) * (1 + Real.log (grid δ (i + 1))) ≤
      Real.exp (i * δ) * (17 + 48 * Real.log x))
    (hfac0 : 0 ≤ b - a + 8 * grid δ (i + 1) * (1 + Real.log (grid δ (i + 1)))) (β : ℕ) :
    ∫ t in a..b, ‖boxResidual σ δ k (fun n => H n - ∑ d ∈ n.divisors, A₀ d) i β t‖ ^ 2 ≤
      (17 + 48 * Real.log x) * (CNN * Real.log x ^ (-Nexp)) := by
  set S := (gridPiece δ i).filter (· ≡ β [MOD k]) with hS
  set N := grid δ (i + 1) with hN
  set ei := Real.exp (i * δ) with hei
  have hei0 : 0 < ei := Real.exp_pos _
  have hei1 : 1 ≤ ei := Real.one_le_exp (by positivity)
  have hSN : S ⊆ Icc 1 N := (filter_subset _ _).trans (gridPiece_subset_Icc δ i)
  have hLN : 0 < Real.log x ^ (-Nexp) := Real.rpow_pos_of_pos (Real.log_pos hx) _
  have hCNN : 0 ≤ CNN := by
    have h1 := hmodel 1 le_rfl
    have h0 : 0 ≤ ∑ n ∈ Finset.Ioc ⌊(1 : ℝ)⌋₊ ⌊2 * (1 : ℝ)⌋₊,
        ‖H n - ∑ d ∈ n.divisors, A₀ d‖ ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
    have h2 := h0.trans h1
    rw [mul_one] at h2
    exact nonneg_of_mul_nonneg_left h2 hLN
  have hSsub : S ⊆ Finset.Ioc ⌊ei⌋₊ ⌊2 * ei⌋₊ := by
    intro n hn
    have hn' := (mem_filter.1 hn).1
    rw [gridPiece, mem_Ioc] at hn'
    refine mem_Ioc.2 ⟨hn'.1, hn'.2.trans (Nat.floor_mono ?_)⟩
    rw [exp_succ_mul]
    have := exp_sub_one_le_two_mul hδ0 (by linarith)
    exact mul_le_mul_of_nonneg_right (by linarith) hei0.le
  simp only [boxResidual]
  refine (integral_norm_sum_cpow_sq_le N S hSN _ a b).trans ?_
  have hsum : ∑ n ∈ S, ‖((ei⁻¹ : ℝ) : ℂ) * (H n - ∑ d ∈ n.divisors, A₀ d) *
      (n : ℂ) ^ ((σ : ℂ) * Complex.I)‖ ^ 2 ≤ ei⁻¹ ^ 2 * (CNN * ei * Real.log x ^ (-Nexp)) := by
    calc ∑ n ∈ S, ‖((ei⁻¹ : ℝ) : ℂ) * (H n - ∑ d ∈ n.divisors, A₀ d) *
          (n : ℂ) ^ ((σ : ℂ) * Complex.I)‖ ^ 2
        ≤ ∑ n ∈ S, ei⁻¹ ^ 2 * ‖H n - ∑ d ∈ n.divisors, A₀ d‖ ^ 2 := by
          refine sum_le_sum fun n _ => ?_
          rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 hei0.le),
            mul_pow, mul_pow]
          have h1 := IntegerKernel.norm_natCast_cpow_I_mul_le σ n
          have h2 : ‖(n : ℂ) ^ ((σ : ℂ) * Complex.I)‖ ^ 2 ≤ 1 := by
            have := norm_nonneg ((n : ℂ) ^ ((σ : ℂ) * Complex.I))
            nlinarith
          have h3 : 0 ≤ ei⁻¹ ^ 2 * ‖H n - ∑ d ∈ n.divisors, A₀ d‖ ^ 2 := by positivity
          calc ei⁻¹ ^ 2 * ‖H n - ∑ d ∈ n.divisors, A₀ d‖ ^ 2 *
                ‖(n : ℂ) ^ ((σ : ℂ) * Complex.I)‖ ^ 2
              ≤ ei⁻¹ ^ 2 * ‖H n - ∑ d ∈ n.divisors, A₀ d‖ ^ 2 * 1 :=
                mul_le_mul_of_nonneg_left h2 h3
            _ = _ := mul_one _
      _ = ei⁻¹ ^ 2 * ∑ n ∈ S, ‖H n - ∑ d ∈ n.divisors, A₀ d‖ ^ 2 := by rw [mul_sum]
      _ ≤ ei⁻¹ ^ 2 * ∑ n ∈ Finset.Ioc ⌊ei⌋₊ ⌊2 * ei⌋₊, ‖H n - ∑ d ∈ n.divisors, A₀ d‖ ^ 2 := by
          gcongr
      _ ≤ ei⁻¹ ^ 2 * (CNN * ei * Real.log x ^ (-Nexp)) := by gcongr; exact hmodel ei hei1
  calc (b - a + 8 * N * (1 + Real.log N)) * ∑ n ∈ S, ‖((ei⁻¹ : ℝ) : ℂ) *
        (H n - ∑ d ∈ n.divisors, A₀ d) * (n : ℂ) ^ ((σ : ℂ) * Complex.I)‖ ^ 2
      ≤ (ei * (17 + 48 * Real.log x)) * (ei⁻¹ ^ 2 * (CNN * ei * Real.log x ^ (-Nexp))) :=
        mul_le_mul hfac hsum (sum_nonneg fun _ _ => sq_nonneg _) (hfac0.trans hfac)
    _ = (17 + 48 * Real.log x) * (CNN * Real.log x ^ (-Nexp)) := by
        field_simp
open scoped Classical in
theorem integral_boxSmall_mul_le (hab: a ≤ b) (hc: 2 ≤ c)
    (hint : ∀ t ∈ Set.Icc a b, c ≤ |t| ∧ |t| ≤ T₀) (hba : b - a ≤ T₀) (hσ : |σ| ≤ c / 2)
    (hx : 1 < x) (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 2)
    (hPs : ∀ p ∈ Ps, p.Prime ∧ Real.exp (Real.log x ^ (0.27 : ℝ)) ≤ p ∧
      (p : ℝ) ≤ Real.exp (Real.log x ^ (0.36 : ℝ)))
    (hH : ∀ n, ‖H n‖ ≤ Hc)
    (hY₁ : x * Real.exp (Real.log x ^ (0.36 : ℝ)) ≤ Y) (hY₂ : 8 * Y ≤ x ^ 3)
    (hT₀ : T₀ * Real.exp (Real.log x ^ (0.36 : ℝ)) ≤ Y)
    (hδx : 1 ≤ δ * (Real.exp (Real.log x ^ (0.27 : ℝ)) / 2)) (hδx' : 1 ≤ δ * x)
    (hE10 : ∀ (R : ℝ) (β lo hi : ℕ) (u : ℝ), x ^ (99 / 100 : ℝ) ≤ R → R ≤ lo + 1 →
      (hi : ℝ) ≤ 2 * R → 1 ≤ |u| → |u| ≤ x ^ 3 →
      ‖(R : ℂ)⁻¹ * ∑ n ∈ (Finset.Ioc lo hi).filter (· ≡ β [MOD k]),
          (∑ d ∈ n.divisors, A₀ d) * (n : ℂ) ^ ((u : ℂ) * Complex.I)‖ ≤
        Real.log x ^ C₈ * (12 / |u| + x ^ (-(1 / 150 : ℝ))))
    (hmodel : ∀ R : ℝ, 1 ≤ R → ∑ n ∈ Finset.Ioc ⌊R⌋₊ ⌊2 * R⌋₊,
      ‖H n - ∑ d ∈ n.divisors, A₀ d‖ ^ 2 ≤ CNN * R * Real.log x ^ (-Nexp))
    (hOrd : ∀ (s : Finset ℕ) (cs : ℕ → ℂ) (N : ℕ) (cq : ℕ → ℂ) {a b θ : ℝ}, a ≤ b →
      ∫ t in {t ∈ Set.Ioc a b | ‖∑ p ∈ s, cs p * (p : ℂ) ^ ((t : ℂ) * Complex.I)‖ ≤ θ},
          ‖(∑ p ∈ s, cs p * (p : ℂ) ^ ((t : ℂ) * Complex.I)) *
            ∑ n ∈ Finset.Icc 1 N, cq n * (n : ℂ) ^ ((t : ℂ) * Complex.I)‖ ^ 2 ≤
        θ ^ 2 * ((b - a + 8 * N * (1 + Real.log N)) * ∑ n ∈ Finset.Icc 1 N, ‖cq n‖ ^ 2))
    (hS16 : ∀ (P : ℝ) (s : Finset ℕ) (coeff : ℕ → ℂ),
      Real.exp (Real.log x ^ (0.27 : ℝ)) / 2 ≤ P → P ≤ Real.exp (Real.log x ^ (0.36 : ℝ)) →
      (∀ p ∈ s, p.Prime ∧ P ≤ p ∧ (p : ℝ) ≤ 2 * P) → (∀ p ∈ s, ‖coeff p‖ ≤ 1) →
      (((Finset.Icc (-⌈T₀⌉ - 1) ⌈T₀⌉).filter fun j : ℤ =>
          ∃ t : ℝ, (j : ℝ) ≤ t ∧ t ≤ j + 1 ∧ |t| ≤ T₀ ∧
            θ < ‖(P : ℂ)⁻¹ * ∑ p ∈ s, coeff p * (p : ℂ) ^ ((t : ℂ) * Complex.I)‖).card : ℝ) ≤
        JB)
    {j i : ℕ} (hs : (boxPrimes δ Ps j).Nonempty)
    (hr₁ : Y ≤ Real.exp (j * δ) * Real.exp (i * δ))
    (hr₂ : Real.exp (j * δ) * Real.exp (i * δ) ≤ 2 * Y) (β : ℕ) :
    ∫ t in a..b, ‖boxSmall σ δ h k Ps j β t * boxResidual σ δ k H i β t‖ ^ 2 ≤
      classBound x δ θ c C₈ CNN Nexp JB Hc := by
  rw [classBound]
  set L := Real.log x with hLdef
  set ej := Real.exp (j * δ) with hej
  set ei := Real.exp (i * δ) with hei
  set s := boxPrimes δ Ps j with hsdef
  set Sβ := (gridPiece δ i).filter (· ≡ β [MOD k]) with hSβ
  set N := grid δ (i + 1) with hN
  set ε := x ^ (-(1 / 150 : ℝ)) with hε
  set X := x ^ (1 / 300 : ℝ) with hX
  have hx0 : 0 < x := by linarith
  have hL0 : 0 < L := Real.log_pos hx
  have hej0 : 0 < ej := Real.exp_pos _
  have hei0 : 0 < ei := Real.exp_pos _
  have hc0 : 0 < c := by linarith
  obtain ⟨hej₁, hej₂⟩ := boxPrimes_scale hδ0.le hδ hPs hs
  have hE36 : 0 < Real.exp (L ^ (0.36 : ℝ)) := Real.exp_pos _
  have hYE : Y ≤ Real.exp (L ^ (0.36 : ℝ)) * ei :=
    hr₁.trans (mul_le_mul_of_nonneg_right hej₂ hei0.le)
  have hei₁ : x ≤ ei := by
    have h1 : x * Real.exp (L ^ (0.36 : ℝ)) ≤ ei * Real.exp (L ^ (0.36 : ℝ)) := by
      linarith [mul_comm ei (Real.exp (L ^ (0.36 : ℝ)))]
    exact le_of_mul_le_mul_right h1 hE36
  have hT₀ei : T₀ ≤ ei := by
    have h1 : T₀ * Real.exp (L ^ (0.36 : ℝ)) ≤ ei * Real.exp (L ^ (0.36 : ℝ)) := by
      linarith [mul_comm ei (Real.exp (L ^ (0.36 : ℝ)))]
    exact le_of_mul_le_mul_right h1 hE36
  have hei₂ : ei ≤ 4 * Y := by
    have h1 : (1 : ℝ) / 2 ≤ ej := by
      have : (1 : ℝ) ≤ Real.exp (L ^ (0.27 : ℝ)) := Real.one_le_exp (by positivity)
      linarith
    have : ei * (1 / 2) ≤ ej * ei := by
      rw [mul_comm ej]
      exact mul_le_mul_of_nonneg_left h1 hei0.le
    linarith
  have hcS : (Sβ.card : ℝ) ≤ 3 * δ * ei := by
    refine (show (Sβ.card : ℝ) ≤ (gridPiece δ i).card by exact_mod_cast card_filter_le _ _).trans
      (card_gridPiece_le hδ0.le hδ (hδx'.trans (mul_le_mul_of_nonneg_left hei₁ hδ0.le)))
  have hSβ1 : Sβ ⊆ Icc 1 N := (filter_subset _ _).trans (gridPiece_subset_Icc δ i)
  have hfac : b - a + 8 * N * (1 + Real.log N) ≤ ei * (17 + 48 * L) :=
    length_factor_le hδ0.le hδ hba hT₀ei (by linarith)
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast one_le_grid hδ0.le (i + 1)
  have hfac0 : 0 ≤ b - a + 8 * N * (1 + Real.log N) := by
    have := Real.log_nonneg hN1
    have : 0 ≤ 8 * (N : ℝ) * (1 + Real.log N) := by positivity
    linarith
  have hAmax : ∀ t, ‖boxSmall σ δ h k Ps j β t‖ ≤ 3 * δ :=
    norm_boxSmall_le_three hδ0.le hδ hPs hδx hs β
  set H₀ : ℕ → ℂ := fun n => ∑ d ∈ n.divisors, A₀ d with hH₀
  set B₀ := boxResidual σ δ k H₀ i β with hB₀
  set B₁ := boxResidual σ δ k (fun n => H n - H₀ n) i β with hB₁
  have hsplit : ∀ t, boxResidual σ δ k H i β t = B₀ t + B₁ t := by
    intro t
    rw [hB₀, hB₁, ← boxResidual_add]
    congr 1
    funext n
    ring
  have hei99 : x ^ (99 / 100 : ℝ) ≤ ei := by
    refine le_trans ?_ hei₁
    calc x ^ (99 / 100 : ℝ) ≤ x ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hx.le (by norm_num)
      _ = x := Real.rpow_one x
  have hB₀pt : ∀ t ∈ Set.Icc a b, ‖B₀ t‖ ≤ L ^ C₈ * (24 / |t| + ε) := fun t ht =>
    norm_boxResidual_model_le hE10 hx.le hδ0.le hδ hc hσ (by linarith) hei99 β (hint t ht).1
      (hint t ht).2
  have hord := setIntegral_boxOrdinary_le (σ := σ) (h := h) (Ps := Ps) (θ := θ) (j := j)
    hOrd hab hH hfac hfac0 hcS
  simp_rw [hsplit] at hord
  set coeff : ℕ → ℂ := fun p => twist h k (p * β) * (p : ℂ) ^ ((σ : ℂ) * Complex.I) with hcoeff
  have hAform : ∀ t, boxSmall σ δ h k Ps j β t =
      (ej : ℂ)⁻¹ * ∑ p ∈ s, coeff p * (p : ℂ) ^ ((t : ℂ) * Complex.I) := by
    intro t
    rw [boxSmall, mul_sum]
    refine sum_congr rfl fun p _ => ?_
    rw [hcoeff, Complex.ofReal_inv]
    ring
  have hbad := exists_mem_exceptional (θ' := θ) (boxSmall σ δ h k Ps j β) hAform
    (fun t ht => (hint t ht).2)
  have hcard := hS16 ej s coeff hej₁ hej₂ (fun p hp => by
      obtain ⟨hpj, hpP⟩ := mem_filter.1 hp
      obtain ⟨hp1, hp2⟩ := mem_gridPiece hpj
      rw [exp_succ_mul] at hp2
      have heδ : Real.exp δ ≤ 2 := by linarith [exp_sub_one_le_two_mul hδ0.le (by linarith)]
      exact ⟨(hPs p hpP).1, hp1.le,
        hp2.trans (mul_le_mul_of_nonneg_right heδ hej0.le)⟩)
    (fun p _ => by
      rw [hcoeff]
      simp only
      rw [norm_mul, norm_twist, one_mul]
      exact IntegerKernel.norm_natCast_cpow_I_mul_le σ p)
  have hME := integral_boxResidual_error_le (σ := σ) (k := k) hmodel hx hδ0.le hδ hfac hfac0 β
  have hX0 : 0 < X := by positivity
  have hΛ : 0 ≤ L ^ C₈ := Real.rpow_nonneg hL0.le _
  have hpiece := integral_piece_le hab hc0 (fun t ht => (hint t ht).1) hX0 hΛ
    (continuous_boxSmall (σ := σ) (δ := δ) (h := h) (k := k) (Ps := Ps) j β)
    (continuous_boxResidual (σ := σ) (δ := δ) (k := k) _ i β)
    (continuous_boxResidual (σ := σ) (δ := δ) (k := k) _ i β) hAmax hB₀pt hord _
    (fun t ht hθ _ => hbad t ht hθ) hME
  simp_rw [hsplit]
  refine hpiece.trans ?_
  have hG : 0 ≤ (L ^ C₈ * (24 / X + ε)) ^ 2 := sq_nonneg _
  have hδ2 : 0 ≤ 2 * (3 * δ) ^ 2 := by positivity
  gcongr
theorem integral_boxErr_le_of_corner {κ: ℂ} {ψ: ℝ → ℂ} {M Kc: ℝ} (hab: a ≤ b)
    (hba : b - a ≤ T₀) (hx : 1 < x) (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 2)
    (hψ : ∀ y, ψ y ≠ 0 → 1 ≤ y ∧ y ≤ 2) (hψd : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ)
    (hM : ∀ y, ‖iteratedDeriv 1 ψ y‖ ≤ M) (hκ : ‖κ‖ ≤ Kc) (hH : ∀ n, ‖H n‖ ≤ Hc)
    (hPs : ∀ p ∈ Ps, p.Prime ∧ Real.exp (Real.log x ^ (0.27 : ℝ)) ≤ p ∧
      (p : ℝ) ≤ Real.exp (Real.log x ^ (0.36 : ℝ)))
    (hY₁ : x * Real.exp (Real.log x ^ (0.36 : ℝ)) ≤ Y) (hY₂ : 8 * Y ≤ x ^ 3)
    (hT₀ : T₀ * Real.exp (Real.log x ^ (0.36 : ℝ)) ≤ Y)
    (hδx : 1 ≤ δ * (Real.exp (Real.log x ^ (0.27 : ℝ)) / 2)) (hδx' : 4 ≤ δ * x)
    {j i : ℕ} (hs : (boxPrimes δ Ps j).Nonempty)
    (hr₁ : Y / 4 ≤ Real.exp (j * δ) * Real.exp (i * δ))
    (hr₂ : Real.exp (j * δ) * Real.exp (i * δ) ≤ 2 * Y) :
    ∫ t in a..b, ‖boxErr Y σ δ h k Ps κ H ψ j i t‖ ^ 2 ≤
      3888 * δ ^ 5 * Kc ^ 2 * M ^ 2 * Hc ^ 2 * (66 + 192 * Real.log x) := by
  set L := Real.log x with hLdef
  set ej := Real.exp (j * δ) with hej
  set ei := Real.exp (i * δ) with hei
  set N := grid δ (i + 1) with hN
  have hx0 : 0 < x := by linarith
  have hL0 : 0 < L := Real.log_pos hx
  have hej0 : 0 < ej := Real.exp_pos _
  have hei0 : 0 < ei := Real.exp_pos _
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have hKc : 0 ≤ Kc := (norm_nonneg _).trans hκ
  have hHc : 0 ≤ Hc := (norm_nonneg _).trans (hH 0)
  have hE36 : 0 < Real.exp (L ^ (0.36 : ℝ)) := Real.exp_pos _
  have hY0 : 0 < Y := lt_of_lt_of_le (by positivity) hY₁
  obtain ⟨hej₁, hej₂⟩ := boxPrimes_scale hδ0.le hδ hPs hs
  have hei₁ : x / 4 ≤ ei := by
    have h1 : Y / 4 ≤ Real.exp (L ^ (0.36 : ℝ)) * ei :=
      hr₁.trans (mul_le_mul_of_nonneg_right hej₂ hei0.le)
    have h2 : x / 4 * Real.exp (L ^ (0.36 : ℝ)) ≤ ei * Real.exp (L ^ (0.36 : ℝ)) := by
      linarith [mul_comm ei (Real.exp (L ^ (0.36 : ℝ)))]
    exact le_of_mul_le_mul_right h2 hE36
  have hei₂ : ei ≤ 4 * Y := by
    have h1 : (1 : ℝ) / 2 ≤ ej := by
      have : (1 : ℝ) ≤ Real.exp (L ^ (0.27 : ℝ)) := Real.one_le_exp (by positivity)
      linarith
    have : ei * (1 / 2) ≤ ej * ei := by
      rw [mul_comm ej]
      exact mul_le_mul_of_nonneg_left h1 hei0.le
    linarith
  have hcs := card_boxPrimes_le hδ0.le hδ hPs hδx hs
  have hcP : ((gridPiece δ i).card : ℝ) ≤ 3 * δ * ei :=
    card_gridPiece_le hδ0.le hδ (by nlinarith [mul_le_mul_of_nonneg_left hei₁ hδ0.le])
  have hN2 : (N : ℝ) ≤ 2 * ei := grid_succ_le hδ0.le hδ i
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast one_le_grid hδ0.le (i + 1)
  have hlogN : Real.log N ≤ 3 * L := by
    calc Real.log N ≤ Real.log (x ^ 3) := Real.log_le_log (by linarith) (by linarith)
      _ = 3 * L := by rw [Real.log_pow]; push_cast; ring
  have hlog0 := Real.log_nonneg hN1
  have hfac : b - a + 8 * N * (1 + Real.log N) ≤ T₀ + 16 * ei * (1 + 3 * L) := by
    have : 8 * (N : ℝ) * (1 + Real.log N) ≤ 8 * (2 * ei) * (1 + 3 * L) := by gcongr
    linarith
  have hfac0 : 0 ≤ b - a + 8 * N * (1 + Real.log N) := by
    have : 0 ≤ 8 * (N : ℝ) * (1 + Real.log N) := by positivity
    linarith
  refine (integral_boxErr_le hab hY0 hδ0.le hδ hψ hψd hM hκ hH j i).trans ?_
  set c₀ := Kc * Y⁻¹ * (12 * δ * M) * Hc with hc₀
  have hT₀0 : 0 ≤ T₀ := (sub_nonneg.2 hab).trans hba
  have hejT : ej * T₀ ≤ Y := by
    calc ej * T₀ ≤ Real.exp (L ^ (0.36 : ℝ)) * T₀ := mul_le_mul_of_nonneg_right hej₂ hT₀0
      _ ≤ Y := by linarith [mul_comm T₀ (Real.exp (L ^ (0.36 : ℝ)))]
  calc ((boxPrimes δ Ps j).card : ℝ) ^ 2 * ((b - a + 8 * N * (1 + Real.log N)) *
        ((gridPiece δ i).card * c₀ ^ 2))
      ≤ (3 * δ * ej) ^ 2 * ((T₀ + 16 * ei * (1 + 3 * L)) * (3 * δ * ei * c₀ ^ 2)) := by
        gcongr
    _ = 27 * δ ^ 3 * c₀ ^ 2 * ((ej * ei) * (ej * T₀) +
          16 * (1 + 3 * L) * (ej * ei) ^ 2) := by ring
    _ ≤ 27 * δ ^ 3 * c₀ ^ 2 * ((2 * Y) * Y + 16 * (1 + 3 * L) * (2 * Y) ^ 2) := by
        gcongr
    _ = 3888 * δ ^ 5 * Kc ^ 2 * M ^ 2 * Hc ^ 2 * (66 + 192 * L) := by
        rw [hc₀]
        field_simp
        ring
open scoped Classical in
theorem integral_boxSum_le {κ: ℂ} {ψ: ℝ → ℂ} {M₀ M₁ Kc: ℝ} (hab: a ≤ b) (hc: 2 ≤ c)
    (hint : ∀ t ∈ Set.Icc a b, c ≤ |t| ∧ |t| ≤ T₀) (hba : b - a ≤ T₀) (hσ : |σ| ≤ c / 2)
    (hx : 1 < x) (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 2)
    (hψ : ∀ y, ψ y ≠ 0 → 1 ≤ y ∧ y ≤ 2) (hψd : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ)
    (hM₀ : ∀ y, ‖ψ y‖ ≤ M₀) (hM₁ : ∀ y, ‖iteratedDeriv 1 ψ y‖ ≤ M₁) (hκ : ‖κ‖ ≤ Kc)
    (hPs : ∀ p ∈ Ps, p.Prime ∧ Real.exp (Real.log x ^ (0.27 : ℝ)) ≤ p ∧
      (p : ℝ) ≤ Real.exp (Real.log x ^ (0.36 : ℝ)))
    (hk : 1 ≤ k) (hH : ∀ n, ‖H n‖ ≤ Hc)
    (hY₁ : x * Real.exp (Real.log x ^ (0.36 : ℝ)) ≤ Y) (hY₂ : 8 * Y ≤ x ^ 3)
    (hT₀ : T₀ * Real.exp (Real.log x ^ (0.36 : ℝ)) ≤ Y)
    (hδx : 1 ≤ δ * (Real.exp (Real.log x ^ (0.27 : ℝ)) / 2)) (hδx' : 4 ≤ δ * x)
    (hE10 : ∀ (R : ℝ) (β lo hi : ℕ) (u : ℝ), x ^ (99 / 100 : ℝ) ≤ R → R ≤ lo + 1 →
      (hi : ℝ) ≤ 2 * R → 1 ≤ |u| → |u| ≤ x ^ 3 →
      ‖(R : ℂ)⁻¹ * ∑ n ∈ (Finset.Ioc lo hi).filter (· ≡ β [MOD k]),
          (∑ d ∈ n.divisors, A₀ d) * (n : ℂ) ^ ((u : ℂ) * Complex.I)‖ ≤
        Real.log x ^ C₈ * (12 / |u| + x ^ (-(1 / 150 : ℝ))))
    (hmodel : ∀ R : ℝ, 1 ≤ R → ∑ n ∈ Finset.Ioc ⌊R⌋₊ ⌊2 * R⌋₊,
      ‖H n - ∑ d ∈ n.divisors, A₀ d‖ ^ 2 ≤ CNN * R * Real.log x ^ (-Nexp))
    (hOrd : ∀ (s : Finset ℕ) (cs : ℕ → ℂ) (N : ℕ) (cq : ℕ → ℂ) {a b θ : ℝ}, a ≤ b →
      ∫ t in {t ∈ Set.Ioc a b | ‖∑ p ∈ s, cs p * (p : ℂ) ^ ((t : ℂ) * Complex.I)‖ ≤ θ},
          ‖(∑ p ∈ s, cs p * (p : ℂ) ^ ((t : ℂ) * Complex.I)) *
            ∑ n ∈ Finset.Icc 1 N, cq n * (n : ℂ) ^ ((t : ℂ) * Complex.I)‖ ^ 2 ≤
        θ ^ 2 * ((b - a + 8 * N * (1 + Real.log N)) * ∑ n ∈ Finset.Icc 1 N, ‖cq n‖ ^ 2))
    (hJB : 0 ≤ JB)
    (hS16 : ∀ (P : ℝ) (s : Finset ℕ) (coeff : ℕ → ℂ),
      Real.exp (Real.log x ^ (0.27 : ℝ)) / 2 ≤ P → P ≤ Real.exp (Real.log x ^ (0.36 : ℝ)) →
      (∀ p ∈ s, p.Prime ∧ P ≤ p ∧ (p : ℝ) ≤ 2 * P) → (∀ p ∈ s, ‖coeff p‖ ≤ 1) →
      (((Finset.Icc (-⌈T₀⌉ - 1) ⌈T₀⌉).filter fun j : ℤ =>
          ∃ t : ℝ, (j : ℝ) ≤ t ∧ t ≤ j + 1 ∧ |t| ≤ T₀ ∧
            θ < ‖(P : ℂ)⁻¹ * ∑ p ∈ s, coeff p * (p : ℂ) ^ ((t : ℂ) * Complex.I)‖).card : ℝ) ≤
        JB)
    (j i : ℕ) :
    ∫ t in a..b, ‖boxSum Y σ δ h k Ps κ H ψ j i t‖ ^ 2 ≤
      boxBound x δ θ c C₈ CNN Nexp JB Hc Kc M₀ M₁ k := by
  have hc0 : 0 < c := by linarith
  have hY0 : 0 < Y := lt_of_lt_of_le (by positivity) hY₁
  have hCNN : 0 ≤ CNN := by
    have h1 := hmodel 1 le_rfl
    have h0 : 0 ≤ ∑ n ∈ Finset.Ioc ⌊(1 : ℝ)⌋₊ ⌊2 * (1 : ℝ)⌋₊,
        ‖H n - ∑ d ∈ n.divisors, A₀ d‖ ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
    have h2 := h0.trans h1
    rw [mul_one] at h2
    exact nonneg_of_mul_nonneg_left h2 (Real.rpow_pos_of_pos (Real.log_pos hx) _)
  have hPB := classBound_nonneg (θ := θ) (C₈ := C₈) (Nexp := Nexp) (Hc := Hc) hx.le hδ0.le hc0
    hCNN hJB
  have hEB := errBound_nonneg (Kc := Kc) (M := M₁) (Hc := Hc) hx.le hδ0.le
  have hBB : 0 ≤ boxBound x δ θ c C₈ CNN Nexp JB Hc Kc M₀ M₁ k := by
    rw [boxBound]
    have : 0 ≤ (2 * Kc * M₀) ^ 2 * (k * (k * classBound x δ θ c C₈ CNN Nexp JB Hc)) := by
      positivity
    linarith
  set r := Real.exp (j * δ) * Real.exp (i * δ) with hr
  by_cases hrel : (boxPrimes δ Ps j).Nonempty ∧ Y / 4 ≤ r ∧ r ≤ 2 * Y
  swap
  ·
    have h0 : ∀ t, boxSum Y σ δ h k Ps κ H ψ j i t = 0 := by
      intro t
      refine boxSum_eq_zero hY0 hδ hψ ?_ t
      rcases not_and_or.1 hrel with h1 | h1
      · exact Or.inl (Finset.not_nonempty_iff_eq_empty.1 h1)
      · rcases not_and_or.1 h1 with h2 | h2
        · exact Or.inr (Or.inl (lt_of_not_ge h2))
        · exact Or.inr (Or.inr (lt_of_not_ge h2))
    simp_rw [h0, norm_zero]
    simpa using hBB
  obtain ⟨hs, hr₁, hr₂⟩ := hrel
  have hk0 : k ≠ 0 := by omega
  simp_rw [boxSum_eq hk0]
  have hMain : Continuous fun t => boxWeight Y δ κ ψ j i * ∑ β ∈ range k,
      boxSmall σ δ h k Ps j β t * boxResidual σ δ k H i β t :=
    continuous_const.mul (continuous_finsetSum (range k) fun β _ =>
    (continuous_boxSmall (σ := σ) (δ := δ) (h := h) (k := k) (Ps := Ps) j β).mul
      (continuous_boxResidual (σ := σ) (δ := δ) (k := k) H i β))
  refine (integral_norm_add_sq_le hMain (continuous_boxErr j i) hab).trans ?_
  rw [boxBound]
  have hErr := integral_boxErr_le_of_corner (σ := σ) (h := h) (k := k) hab hba hx hδ0 hδ hψ hψd
    hM₁ hκ hH hPs hY₁ hY₂ hT₀ hδx hδx' hs hr₁ hr₂
  refine add_le_add ?_ (mul_le_mul_of_nonneg_left hErr (by norm_num))
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  refine (integral_corner_le hab _ _ _ (fun β => continuous_boxSmall j β)
    (fun β => continuous_boxResidual H i β)).trans ?_
  by_cases hψr : ψ (r / Y) = 0
  · have hW : boxWeight Y δ κ ψ j i = 0 := by
      rw [boxWeight, ← hr, hψr, mul_zero, zero_mul]
    rw [hW, norm_zero]
    have : 0 ≤ (2 * Kc * M₀) ^ 2 * (k * (k * classBound x δ θ c C₈ CNN Nexp JB Hc)) := by
      positivity
    simpa using this
  have hr₃ : Y ≤ r := by
    have := (hψ _ hψr).1
    rwa [le_div_iff₀ hY0, one_mul] at this
  have hW : ‖boxWeight Y δ κ ψ j i‖ ≤ 2 * Kc * M₀ := by
    rw [boxWeight, ← hr, norm_mul, norm_mul, norm_mul, norm_inv, Complex.norm_real,
      Complex.norm_real, Real.norm_of_nonneg hY0.le, Real.norm_of_nonneg (by positivity)]
    have hKc : 0 ≤ Kc := (norm_nonneg _).trans hκ
    have hM₀0 : 0 ≤ M₀ := (norm_nonneg _).trans (hM₀ 0)
    have hYi : 0 ≤ Y⁻¹ := inv_nonneg.2 hY0.le
    calc ‖κ‖ * Y⁻¹ * ‖ψ (r / Y)‖ * r ≤ Kc * Y⁻¹ * M₀ * (2 * Y) :=
          mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_right hκ hYi) (hM₀ _) (norm_nonneg _)
            (mul_nonneg hKc hYi)) hr₂ (by positivity) (mul_nonneg (mul_nonneg hKc hYi) hM₀0)
      _ = 2 * Kc * M₀ := by field_simp
  have hcls : ∀ β ∈ range k, ∫ t in a..b,
      ‖boxSmall σ δ h k Ps j β t * boxResidual σ δ k H i β t‖ ^ 2 ≤
        classBound x δ θ c C₈ CNN Nexp JB Hc := fun β _ =>
    integral_boxSmall_mul_le hab hc hint hba hσ hx hδ0 hδ hPs hH hY₁ hY₂ hT₀ hδx
      (by linarith) hE10 hmodel hOrd hS16 hs hr₃ hr₂ β
  have hsum := sum_le_sum hcls
  rw [sum_const, card_range, nsmul_eq_mul] at hsum
  have hW2 : ‖boxWeight Y δ κ ψ j i‖ ^ 2 ≤ (2 * Kc * M₀) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hW 2
  have hk' : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hI0 : 0 ≤ ∑ β ∈ range k, ∫ t in a..b,
      ‖boxSmall σ δ h k Ps j β t * boxResidual σ δ k H i β t‖ ^ 2 :=
    sum_nonneg fun β _ => intervalIntegral.integral_nonneg hab fun t _ => by positivity
  exact mul_le_mul hW2 (mul_le_mul_of_nonneg_left hsum hk') (mul_nonneg hk' hI0) (sq_nonneg _)
open scoped Classical in
theorem integral_twistedPoly_const_le {κ: ℂ} {ψ: ℝ → ℂ} {M₀ M₁ Kc: ℝ} (hab: a ≤ b) (hc: 2 ≤ c)
    (hint : ∀ t ∈ Set.Icc a b, c ≤ |t| ∧ |t| ≤ T₀) (hba : b - a ≤ T₀) (hσ : |σ| ≤ c / 2)
    (hx : 1 < x) (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 2)
    (hψ : ∀ y, ψ y ≠ 0 → 1 ≤ y ∧ y ≤ 2) (hψd : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ)
    (hM₀ : ∀ y, ‖ψ y‖ ≤ M₀) (hM₁ : ∀ y, ‖iteratedDeriv 1 ψ y‖ ≤ M₁) (hκ : ‖κ‖ ≤ Kc)
    (hPs : ∀ p ∈ Ps, p.Prime ∧ Real.exp (Real.log x ^ (0.27 : ℝ)) ≤ p ∧
      (p : ℝ) ≤ Real.exp (Real.log x ^ (0.36 : ℝ)))
    (hk : 1 ≤ k) (hH : ∀ n, ‖H n‖ ≤ Hc)
    (hY₁ : x * Real.exp (Real.log x ^ (0.36 : ℝ)) ≤ Y) (hY₂ : 8 * Y ≤ x ^ 3)
    (hT₀ : T₀ * Real.exp (Real.log x ^ (0.36 : ℝ)) ≤ Y)
    (hδx : 1 ≤ δ * (Real.exp (Real.log x ^ (0.27 : ℝ)) / 2)) (hδx' : 4 ≤ δ * x)
    (hE10 : ∀ (R : ℝ) (β lo hi : ℕ) (u : ℝ), x ^ (99 / 100 : ℝ) ≤ R → R ≤ lo + 1 →
      (hi : ℝ) ≤ 2 * R → 1 ≤ |u| → |u| ≤ x ^ 3 →
      ‖(R : ℂ)⁻¹ * ∑ n ∈ (Finset.Ioc lo hi).filter (· ≡ β [MOD k]),
          (∑ d ∈ n.divisors, A₀ d) * (n : ℂ) ^ ((u : ℂ) * Complex.I)‖ ≤
        Real.log x ^ C₈ * (12 / |u| + x ^ (-(1 / 150 : ℝ))))
    (hmodel : ∀ R : ℝ, 1 ≤ R → ∑ n ∈ Finset.Ioc ⌊R⌋₊ ⌊2 * R⌋₊,
      ‖H n - ∑ d ∈ n.divisors, A₀ d‖ ^ 2 ≤ CNN * R * Real.log x ^ (-Nexp))
    (hOrd : ∀ (s : Finset ℕ) (cs : ℕ → ℂ) (N : ℕ) (cq : ℕ → ℂ) {a b θ : ℝ}, a ≤ b →
      ∫ t in {t ∈ Set.Ioc a b | ‖∑ p ∈ s, cs p * (p : ℂ) ^ ((t : ℂ) * Complex.I)‖ ≤ θ},
          ‖(∑ p ∈ s, cs p * (p : ℂ) ^ ((t : ℂ) * Complex.I)) *
            ∑ n ∈ Finset.Icc 1 N, cq n * (n : ℂ) ^ ((t : ℂ) * Complex.I)‖ ^ 2 ≤
        θ ^ 2 * ((b - a + 8 * N * (1 + Real.log N)) * ∑ n ∈ Finset.Icc 1 N, ‖cq n‖ ^ 2))
    (hJB : 0 ≤ JB)
    (hS16 : ∀ (P : ℝ) (s : Finset ℕ) (coeff : ℕ → ℂ),
      Real.exp (Real.log x ^ (0.27 : ℝ)) / 2 ≤ P → P ≤ Real.exp (Real.log x ^ (0.36 : ℝ)) →
      (∀ p ∈ s, p.Prime ∧ P ≤ p ∧ (p : ℝ) ≤ 2 * P) → (∀ p ∈ s, ‖coeff p‖ ≤ 1) →
      (((Finset.Icc (-⌈T₀⌉ - 1) ⌈T₀⌉).filter fun j : ℤ =>
          ∃ t : ℝ, (j : ℝ) ≤ t ∧ t ≤ j + 1 ∧ |t| ≤ T₀ ∧
            θ < ‖(P : ℂ)⁻¹ * ∑ p ∈ s, coeff p * (p : ℂ) ^ ((t : ℂ) * Complex.I)‖).card : ℝ) ≤
        JB)
    (hx2 : 2 ≤ x) {I : ℕ} (hI : 2 * Y ≤ grid δ I) :
    ∫ t in a..b, ‖twistedPoly Y (fun w => ψ (w / Y) * (w : ℂ) ^ ((σ : ℂ) * Complex.I) * κ *
        ∑ p ∈ Ps.filter (· ∣ w), H (w / p)) h k t‖ ^ 2 ≤
      (I : ℝ) ^ 2 * ((I : ℝ) ^ 2 * boxBound x δ θ c C₈ CNN Nexp JB Hc Kc M₀ M₁ k) := by
  have hPs2 : ∀ p ∈ Ps, 2 ≤ p ∧ 2 * (p : ℝ) ≤ Y := by
    intro p hp
    obtain ⟨hpr, -, hp36⟩ := hPs p hp
    refine ⟨hpr.two_le, ?_⟩
    have : 2 * Real.exp (Real.log x ^ (0.36 : ℝ)) ≤ x * Real.exp (Real.log x ^ (0.36 : ℝ)) :=
      mul_le_mul_of_nonneg_right hx2 (Real.exp_pos _).le
    linarith
  simp_rw [twistedPoly_eq_sum_boxSum hδ0.le hψ hPs2 hI, ← Finset.sum_product']
  have hCS := integral_norm_sum_sq_le (range I ×ˢ range I) (fun _ => 1)
    (fun _ _ => norm_one.le) (fun z t => boxSum Y σ δ h k Ps κ H ψ z.1 z.2 t)
    (fun z _ => continuous_boxSum z.1 z.2) hab
  simp only [one_mul] at hCS
  refine hCS.trans ?_
  have hbox : ∀ z ∈ range I ×ˢ range I, ∫ t in a..b, ‖boxSum Y σ δ h k Ps κ H ψ z.1 z.2 t‖ ^ 2 ≤
      boxBound x δ θ c C₈ CNN Nexp JB Hc Kc M₀ M₁ k := fun z _ =>
    integral_boxSum_le hab hc hint hba hσ hx hδ0 hδ hψ hψd hM₀ hM₁ hκ hPs hk hH hY₁ hY₂ hT₀ hδx
      hδx' hE10 hmodel hOrd hJB hS16 z.1 z.2
  have hsum := sum_le_sum hbox
  rw [sum_const, nsmul_eq_mul] at hsum
  rw [card_product, card_range]
  push_cast
  have hI0 : (0 : ℝ) ≤ I * I := by positivity
  calc (I : ℝ) * I * ∑ z ∈ range I ×ˢ range I,
        ∫ t in a..b, ‖boxSum Y σ δ h k Ps κ H ψ z.1 z.2 t‖ ^ 2
      ≤ I * I * ((range I ×ˢ range I).card * boxBound x δ θ c C₈ CNN Nexp JB Hc Kc M₀ M₁ k) :=
        mul_le_mul_of_nonneg_left hsum hI0
    _ = (I : ℝ) ^ 2 * ((I : ℝ) ^ 2 * boxBound x δ θ c C₈ CNN Nexp JB Hc Kc M₀ M₁ k) := by
        rw [card_product, card_range]
        push_cast
        ring
end Fixed
end Erdos408.TwoSided.ConstHigh
end

section
namespace Erdos408.TwoSided.ConstHigh
open Filter
theorem rpow_mul_rpow_le {L a b e: ℝ} (hL: 1 ≤ L) (h: a + b ≤ e): L ^ a * L ^ b ≤ L ^ e := by
  rw [← Real.rpow_add (by linarith)]
  exact Real.rpow_le_rpow_of_exponent_le hL h
theorem rpow_sq_eq {L a: ℝ} (hL: 0 < L): (L ^ a) ^ 2 = L ^ (2 * a) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hL.le]
  norm_num
  ring_nf
theorem classBound_le_rpow {x D As B' G Nexp C₈ CW Z CNN JB: ℝ} (hx: 1 ≤ x)
    (hL1 : 1 ≤ Real.log x) (hCNN : 0 ≤ CNN) (hJB : 0 ≤ JB)
    (hxC : x ^ (-(1 / 100 : ℝ)) ≤ Real.log x ^ (-G))
    (hxD : JB * x ^ (-(1 / 150 : ℝ)) ≤ Real.log x ^ (-G))
    (eA : -(2 * As) + 3 - D + 2 * CW ≤ -Z) (eB : -(2 * D) + 2 * C₈ - B' ≤ -Z)
    (eC : -(2 * D) + 2 * C₈ - G ≤ -Z) (eE : -(2 * D) + 1 - Nexp ≤ -Z) :
    classBound x (Real.log x ^ (-D)) (Real.log x ^ (-As)) (Real.log x ^ B') C₈ CNN Nexp JB
        (Real.log x ^ (CW + 1)) ≤
      (195 + 18 * (2304 + 629 + 65 * CNN)) * Real.log x ^ (-Z) := by
  set L := Real.log x with hL
  have hL0 : 0 < L := by linarith
  have hLZ : 0 ≤ L ^ (-Z) := Real.rpow_nonneg hL0.le _
  have hx0 : 0 < x := by linarith
  have h1 : (L ^ (-As)) ^ 2 * ((17 + 48 * L) * (3 * L ^ (-D) * (L ^ (CW + 1)) ^ 2)) ≤
      195 * L ^ (-Z) := by
    have h65 : 17 + 48 * L ≤ 65 * L := by linarith
    calc (L ^ (-As)) ^ 2 * ((17 + 48 * L) * (3 * L ^ (-D) * (L ^ (CW + 1)) ^ 2))
        ≤ (L ^ (-As)) ^ 2 * ((65 * L) * (3 * L ^ (-D) * (L ^ (CW + 1)) ^ 2)) := by gcongr
      _ = 195 * (L ^ (2 * -As) * L ^ (1 : ℝ) * L ^ (-D) * L ^ (2 * (CW + 1))) := by
          rw [rpow_sq_eq hL0, rpow_sq_eq hL0, Real.rpow_one]
          ring
      _ ≤ 195 * L ^ (-Z) := by
          gcongr
          simp only [← Real.rpow_add hL0]
          exact Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
  have hδ2 : 2 * (3 * L ^ (-D)) ^ 2 = 18 * L ^ (-(2 * D)) := by
    rw [mul_pow, rpow_sq_eq hL0]
    ring_nf
  have hX : (x ^ (-(1 / 150 : ℝ))) ^ 2 * x ^ (1 / 300 : ℝ) = x ^ (-(1 / 100 : ℝ)) := by
    rw [rpow_sq_eq hx0, ← Real.rpow_add hx0]
    norm_num
  have hε : 24 / x ^ (1 / 300 : ℝ) + x ^ (-(1 / 150 : ℝ)) ≤ 25 * x ^ (-(1 / 300 : ℝ)) := by
    rw [Real.rpow_neg hx0.le (1 / 300), div_eq_mul_inv]
    have : x ^ (-(1 / 150 : ℝ)) ≤ x ^ (-(1 / 300 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hx (by norm_num)
    rw [Real.rpow_neg hx0.le (1 / 300)] at this
    linarith
  have hε2 : (24 / x ^ (1 / 300 : ℝ) + x ^ (-(1 / 150 : ℝ))) ^ 2 ≤ 625 * x ^ (-(1 / 150 : ℝ)) := by
    have h0 : 0 ≤ 24 / x ^ (1 / 300 : ℝ) + x ^ (-(1 / 150 : ℝ)) := by positivity
    calc (24 / x ^ (1 / 300 : ℝ) + x ^ (-(1 / 150 : ℝ))) ^ 2 ≤ (25 * x ^ (-(1 / 300 : ℝ))) ^ 2 :=
          pow_le_pow_left₀ h0 hε 2
      _ = 625 * x ^ (-(1 / 150 : ℝ)) := by rw [mul_pow, rpow_sq_eq hx0]; norm_num
  have hB : (L ^ C₈) ^ 2 * (2304 / L ^ B' + 4 * (x ^ (-(1 / 150 : ℝ))) ^ 2 * x ^ (1 / 300 : ℝ))
      ≤ 2304 * L ^ (2 * C₈ - B') + 4 * L ^ (2 * C₈ - G) := by
    rw [mul_assoc 4, hX, rpow_sq_eq hL0, div_eq_mul_inv, ← Real.rpow_neg hL0.le, mul_add]
    have e1 : L ^ (2 * C₈) * (2304 * L ^ (-B')) = 2304 * L ^ (2 * C₈ - B') := by
      rw [sub_eq_add_neg, Real.rpow_add hL0]
      ring
    have e2 : L ^ (2 * C₈) * (4 * x ^ (-(1 / 100 : ℝ))) ≤ 4 * L ^ (2 * C₈ - G) := by
      rw [sub_eq_add_neg, Real.rpow_add hL0]
      have := mul_le_mul_of_nonneg_left hxC (Real.rpow_nonneg hL0.le (2 * C₈))
      linarith
    linarith
  have hD : JB * (L ^ C₈ * (24 / x ^ (1 / 300 : ℝ) + x ^ (-(1 / 150 : ℝ)))) ^ 2 ≤
      625 * L ^ (2 * C₈ - G) := by
    rw [mul_pow, rpow_sq_eq hL0, sub_eq_add_neg, Real.rpow_add hL0]
    have hC8 : 0 ≤ L ^ (2 * C₈) := Real.rpow_nonneg hL0.le _
    calc JB * (L ^ (2 * C₈) * (24 / x ^ (1 / 300 : ℝ) + x ^ (-(1 / 150 : ℝ))) ^ 2)
        ≤ JB * (L ^ (2 * C₈) * (625 * x ^ (-(1 / 150 : ℝ)))) := by gcongr
      _ = 625 * L ^ (2 * C₈) * (JB * x ^ (-(1 / 150 : ℝ))) := by ring
      _ ≤ 625 * L ^ (2 * C₈) * L ^ (-G) := by gcongr
      _ = 625 * (L ^ (2 * C₈) * L ^ (-G)) := by ring
  have hE : (17 + 48 * L) * (CNN * L ^ (-Nexp)) ≤ 65 * CNN * L ^ (1 - Nexp) := by
    have h65 : 17 + 48 * L ≤ 65 * L := by linarith
    have hN0 : 0 ≤ CNN * L ^ (-Nexp) := mul_nonneg hCNN (Real.rpow_nonneg hL0.le _)
    calc (17 + 48 * L) * (CNN * L ^ (-Nexp)) ≤ 65 * L * (CNN * L ^ (-Nexp)) := by gcongr
      _ = 65 * CNN * (L ^ (1 : ℝ) * L ^ (-Nexp)) := by rw [Real.rpow_one]; ring
      _ = 65 * CNN * L ^ (1 - Nexp) := by rw [← Real.rpow_add hL0]; ring_nf
  have hsum : 2 * (3 * L ^ (-D)) ^ 2 *
      ((L ^ C₈) ^ 2 * (2304 / L ^ B' + 4 * (x ^ (-(1 / 150 : ℝ))) ^ 2 * x ^ (1 / 300 : ℝ)) +
        JB * (L ^ C₈ * (24 / x ^ (1 / 300 : ℝ) + x ^ (-(1 / 150 : ℝ)))) ^ 2 +
        (17 + 48 * L) * (CNN * L ^ (-Nexp))) ≤
      18 * (2304 + 629 + 65 * CNN) * L ^ (-Z) := by
    rw [hδ2]
    have hD2 : 0 ≤ 18 * L ^ (-(2 * D)) := by positivity
    have hle := mul_le_mul_of_nonneg_left (add_le_add (add_le_add hB hD) hE) hD2
    refine hle.trans ?_
    have p1 : L ^ (-(2 * D)) * L ^ (2 * C₈ - B') ≤ L ^ (-Z) := rpow_mul_rpow_le hL1 (by linarith)
    have p2 : L ^ (-(2 * D)) * L ^ (2 * C₈ - G) ≤ L ^ (-Z) := rpow_mul_rpow_le hL1 (by linarith)
    have p3 : L ^ (-(2 * D)) * L ^ (1 - Nexp) ≤ L ^ (-Z) := rpow_mul_rpow_le hL1 (by linarith)
    have q3 := mul_le_mul_of_nonneg_left p3 (mul_nonneg (by norm_num : (0 : ℝ) ≤ 18 * 65) hCNN)
    nlinarith
  rw [classBound]
  linarith
theorem rpow_pow_eq {L a: ℝ} (hL: 0 < L) (n: ℕ): (L ^ a) ^ n = L ^ (n * a) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hL.le, mul_comm]
theorem errBound_le_rpow {x D CW d' M₁ E: ℝ} (hL1: 1 ≤ Real.log x)
    (e : -(5 * D) + 2 * d' + 2 * (CW + 1) + 1 ≤ -E) :
    errBound x (Real.log x ^ (-D)) (Real.log x ^ d') M₁ (Real.log x ^ (CW + 1)) ≤
      3888 * 258 * M₁ ^ 2 * Real.log x ^ (-E) := by
  set L := Real.log x with hL
  have hL0 : 0 < L := by linarith
  rw [errBound, rpow_pow_eq hL0, rpow_sq_eq hL0, rpow_sq_eq hL0]
  have h1 : 66 + 192 * L ≤ 258 * L ^ (1 : ℝ) := by rw [Real.rpow_one]; linarith
  have hM : 0 ≤ M₁ ^ 2 := sq_nonneg _
  have h2 : L ^ ((5 : ℕ) * -D) * L ^ (2 * d') * L ^ (2 * (CW + 1)) * L ^ (1 : ℝ) ≤ L ^ (-E) := by
    simp only [← Real.rpow_add hL0]
    exact Real.rpow_le_rpow_of_exponent_le hL1 (by push_cast; linarith)
  calc 3888 * L ^ ((5 : ℕ) * -D) * L ^ (2 * d') * M₁ ^ 2 * L ^ (2 * (CW + 1)) * (66 + 192 * L)
      ≤ 3888 * L ^ ((5 : ℕ) * -D) * L ^ (2 * d') * M₁ ^ 2 * L ^ (2 * (CW + 1)) *
          (258 * L ^ (1 : ℝ)) := by gcongr
    _ = 3888 * 258 * M₁ ^ 2 *
          (L ^ ((5 : ℕ) * -D) * L ^ (2 * d') * L ^ (2 * (CW + 1)) * L ^ (1 : ℝ)) := by ring
    _ ≤ 3888 * 258 * M₁ ^ 2 * L ^ (-E) := by gcongr
theorem total_le_rpow {x D As B' C₈ CNN Nexp JB CW d' M₀ M₁ Cm A₀ c₁ c₂: ℝ} {I k: ℕ}
    (hx : 1 ≤ x) (hL1 : 1 ≤ Real.log x) (hδ : 0 ≤ Real.log x ^ (-D)) (hc : 0 < Real.log x ^ B')
    (hCNN : 0 ≤ CNN) (hJB : 0 ≤ JB) (hI : (I : ℝ) ≤ 4 * Real.log x ^ (1 + D))
    (hk : (k : ℝ) ≤ Real.log x ^ Cm)
    (hcls : classBound x (Real.log x ^ (-D)) (Real.log x ^ (-As)) (Real.log x ^ B') C₈ CNN Nexp
      JB (Real.log x ^ (CW + 1)) ≤ c₁ * Real.log x ^ (-(A₀ + 4 + 4 * D + 2 * d' + 2 * Cm)))
    (herr : errBound x (Real.log x ^ (-D)) (Real.log x ^ d') M₁ (Real.log x ^ (CW + 1)) ≤
      c₂ * Real.log x ^ (-(A₀ + 4 + 4 * D))) :
    (I : ℝ) ^ 2 * ((I : ℝ) ^ 2 * boxBound x (Real.log x ^ (-D)) (Real.log x ^ (-As))
        (Real.log x ^ B') C₈ CNN Nexp JB (Real.log x ^ (CW + 1)) (Real.log x ^ d') M₀ M₁ k) ≤
      256 * (8 * M₀ ^ 2 * c₁ + 2 * c₂) * Real.log x ^ (-A₀) := by
  set L := Real.log x with hL
  have hL0 : 0 < L := by linarith
  have hcB := classBound_nonneg (θ := L ^ (-As)) (C₈ := C₈) (Nexp := Nexp) (Hc := L ^ (CW + 1))
    hx hδ hc hCNN hJB
  have hc₁ : 0 ≤ c₁ * L ^ (-(A₀ + 4 + 4 * D + 2 * d' + 2 * Cm)) := hcB.trans hcls
  have hc₂ : 0 ≤ c₂ * L ^ (-(A₀ + 4 + 4 * D)) :=
    (errBound_nonneg hx (Real.rpow_nonneg hL0.le _)).trans herr
  have hc₁' : 0 ≤ c₁ := nonneg_of_mul_nonneg_left hc₁ (Real.rpow_pos_of_pos hL0 _)
  have hc₂' : 0 ≤ c₂ := nonneg_of_mul_nonneg_left hc₂ (Real.rpow_pos_of_pos hL0 _)
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hkk : (k : ℝ) * (k * classBound x (L ^ (-D)) (L ^ (-As)) (L ^ B') C₈ CNN Nexp JB
      (L ^ (CW + 1))) ≤ L ^ Cm * (L ^ Cm * (c₁ * L ^ (-(A₀ + 4 + 4 * D + 2 * d' + 2 * Cm)))) := by
    gcongr
  have hW : (2 * L ^ d' * M₀) ^ 2 = 4 * M₀ ^ 2 * L ^ (2 * d') := by
    rw [mul_pow, mul_pow, rpow_sq_eq hL0]
    ring
  have hpow : L ^ (2 * d') * (L ^ Cm * (L ^ Cm * L ^ (-(A₀ + 4 + 4 * D + 2 * d' + 2 * Cm)))) =
      L ^ (-(A₀ + 4 + 4 * D)) := by
    simp only [← Real.rpow_add hL0]
    congr 1
    ring
  have hbox : boxBound x (L ^ (-D)) (L ^ (-As)) (L ^ B') C₈ CNN Nexp JB (L ^ (CW + 1))
      (L ^ d') M₀ M₁ k ≤ (8 * M₀ ^ 2 * c₁ + 2 * c₂) * L ^ (-(A₀ + 4 + 4 * D)) := by
    rw [boxBound, hW]
    have hM : 0 ≤ 4 * M₀ ^ 2 * L ^ (2 * d') := by positivity
    have h1 := mul_le_mul_of_nonneg_left hkk hM
    have h2 : 4 * M₀ ^ 2 * L ^ (2 * d') * (L ^ Cm * (L ^ Cm *
        (c₁ * L ^ (-(A₀ + 4 + 4 * D + 2 * d' + 2 * Cm))))) =
        4 * M₀ ^ 2 * c₁ * L ^ (-(A₀ + 4 + 4 * D)) := by
      rw [← hpow]
      ring
    nlinarith
  have hI2 : (I : ℝ) ^ 2 * (I : ℝ) ^ 2 ≤ 256 * L ^ (4 + 4 * D) := by
    have hI0 : (0 : ℝ) ≤ I := Nat.cast_nonneg I
    have h4 : (I : ℝ) ^ 2 * (I : ℝ) ^ 2 = (I : ℝ) ^ 4 := by ring
    rw [h4]
    calc (I : ℝ) ^ 4 ≤ (4 * L ^ (1 + D)) ^ 4 := pow_le_pow_left₀ hI0 hI 4
      _ = 256 * L ^ (4 + 4 * D) := by
          rw [mul_pow, rpow_pow_eq hL0]
          push_cast
          ring_nf
  have hbB : 0 ≤ (8 * M₀ ^ 2 * c₁ + 2 * c₂) * L ^ (-(A₀ + 4 + 4 * D)) := by positivity
  calc (I : ℝ) ^ 2 * ((I : ℝ) ^ 2 * boxBound x (L ^ (-D)) (L ^ (-As)) (L ^ B') C₈ CNN Nexp JB
        (L ^ (CW + 1)) (L ^ d') M₀ M₁ k)
      ≤ (I : ℝ) ^ 2 * (I : ℝ) ^ 2 * ((8 * M₀ ^ 2 * c₁ + 2 * c₂) * L ^ (-(A₀ + 4 + 4 * D))) := by
        rw [← mul_assoc]
        gcongr
    _ ≤ 256 * L ^ (4 + 4 * D) * ((8 * M₀ ^ 2 * c₁ + 2 * c₂) * L ^ (-(A₀ + 4 + 4 * D))) := by
        gcongr
    _ = 256 * (8 * M₀ ^ 2 * c₁ + 2 * c₂) * (L ^ (4 + 4 * D) * L ^ (-(A₀ + 4 + 4 * D))) := by
        ring
    _ = 256 * (8 * M₀ ^ 2 * c₁ + 2 * c₂) * L ^ (-A₀) := by
        rw [← Real.rpow_add hL0]
        congr 2
        ring
theorem eventually_constGrowth_log (Cm D G K: ℝ) (hK: 0 ≤ K): ∀ᶠ L: ℝ in atTop,
    4 ≤ L ∧ K * (L ^ (0.36 : ℝ) + L ^ (0.73 : ℝ) * Real.log L) + G * Real.log L ≤ L / 150 ∧
      (Cm + 2) * Real.log L + L ^ (0.36 : ℝ) ≤ L ^ (0.38 : ℝ) ∧
      L ^ (0.47 : ℝ) + Real.log 16 ≤ L ∧ D * Real.log L + Real.log 2 ≤ L ^ (0.27 : ℝ) := by
  have hK1 : 0 < K + 1 := by linarith
  filter_upwards [eventually_ge_atTop 4,
    IntegerKernel.eventually_rpow_le_mul_rpow (a := 0.36) (b := 1) (by norm_num)
      (ε := 1 / (600 * (K + 1))) (by positivity),
    IntegerKernel.eventually_log_le_mul_rpow (b := 0.01) (by norm_num) (ε := 1) one_pos,
    IntegerKernel.eventually_rpow_le_mul_rpow (a := 0.74) (b := 1) (by norm_num)
      (ε := 1 / (600 * (K + 1))) (by positivity),
    IntegerKernel.eventually_log_le_mul_rpow (b := 1) one_pos (ε := 1 / (600 * (|G| + 1)))
      (by positivity),
    IntegerKernel.eventually_log_le_mul_rpow (b := 0.38) (by norm_num)
      (ε := 1 / (2 * (|Cm + 2| + 1))) (by positivity),
    IntegerKernel.eventually_rpow_le_mul_rpow (a := 0.36) (b := 0.38) (by norm_num)
      (ε := 1 / 2) (by norm_num),
    IntegerKernel.eventually_rpow_le_mul_rpow (a := 0.47) (b := 1) (by norm_num)
      (ε := 1 / 2) (by norm_num),
    IntegerKernel.eventually_const_le_mul_rpow (Real.log 16) (b := 1) one_pos (ε := 1 / 2)
      (by norm_num),
    IntegerKernel.eventually_log_le_mul_rpow (b := 0.27) (by norm_num)
      (ε := 1 / (2 * (|D| + 1))) (by positivity),
    IntegerKernel.eventually_const_le_mul_rpow (Real.log 2) (b := 0.27) (by norm_num)
      (ε := 1 / 2) (by norm_num)]
    with L hL4 h36 hlog1 h74 hlogG hlog38 h3638 h47 h16 hlog27 h2
  rw [Real.rpow_one] at h36 h74 hlogG h47 h16
  have hL0 : 0 < L := by linarith
  have hlog0 : 0 ≤ Real.log L := Real.log_nonneg (by linarith)
  have absorb : ∀ (a y z c' : ℝ), 0 < c' → 0 ≤ y → z ≤ 1 / (c' * (|a| + 1)) * y →
      |a| * z ≤ y / c' := by
    intro a y z c' hc' hy hz
    have h1 : |a| * z ≤ |a| * (1 / (c' * (|a| + 1)) * y) :=
      mul_le_mul_of_nonneg_left hz (abs_nonneg a)
    have h2 : |a| * (1 / (c' * (|a| + 1)) * y) ≤ y / c' := by
      rw [show |a| * (1 / (c' * (|a| + 1)) * y) = |a| / (|a| + 1) * (y / c') by
        field_simp]
      exact mul_le_of_le_one_left (by positivity)
        ((div_le_one (by positivity)).2 (by linarith))
    linarith
  have hKabs : |K| = K := abs_of_nonneg hK
  refine ⟨hL4, ?_, ?_, ?_, ?_⟩
  · have e1 : K * L ^ (0.36 : ℝ) ≤ L / 600 := by
      have := absorb K L (L ^ (0.36 : ℝ)) 600 (by norm_num) hL0.le
        (by rw [hKabs]; exact h36)
      rwa [hKabs] at this
    have e2 : K * (L ^ (0.73 : ℝ) * Real.log L) ≤ L / 600 := by
      have h73 : L ^ (0.73 : ℝ) * Real.log L ≤ L ^ (0.74 : ℝ) := by
        calc L ^ (0.73 : ℝ) * Real.log L ≤ L ^ (0.73 : ℝ) * (1 * L ^ (0.01 : ℝ)) :=
              mul_le_mul_of_nonneg_left hlog1 (Real.rpow_nonneg hL0.le _)
          _ = L ^ (0.74 : ℝ) := by
              rw [one_mul, ← Real.rpow_add hL0]
              norm_num
      have := absorb K L (L ^ (0.73 : ℝ) * Real.log L) 600 (by norm_num) hL0.le
        (by rw [hKabs]; exact h73.trans h74)
      rwa [hKabs] at this
    have e3 : G * Real.log L ≤ L / 600 := by
      have := absorb G L (Real.log L) 600 (by norm_num) hL0.le hlogG
      exact (mul_le_mul_of_nonneg_right (le_abs_self G) hlog0).trans this
    nlinarith
  · have e1 : (Cm + 2) * Real.log L ≤ L ^ (0.38 : ℝ) / 2 := by
      have := absorb (Cm + 2) (L ^ (0.38 : ℝ)) (Real.log L) 2 (by norm_num)
        (Real.rpow_nonneg hL0.le _) hlog38
      exact (mul_le_mul_of_nonneg_right (le_abs_self _) hlog0).trans this
    linarith
  · linarith
  · have e1 : D * Real.log L ≤ L ^ (0.27 : ℝ) / 2 := by
      have := absorb D (L ^ (0.27 : ℝ)) (Real.log L) 2 (by norm_num)
        (Real.rpow_nonneg hL0.le _) hlog27
      exact (mul_le_mul_of_nonneg_right (le_abs_self _) hlog0).trans this
    linarith
theorem eventually_constScales (Cm D G K B' : ℝ) (hK: 0 ≤ K): ∀ᶠ x: ℝ in atTop,
    2 ≤ x ∧ 4 ≤ Real.log x ∧ x ^ (-(1 / 100 : ℝ)) ≤ Real.log x ^ (-G) ∧
      Real.exp (K * (Real.log x ^ (0.36 : ℝ) + Real.log x ^ (0.73 : ℝ) *
        Real.log (Real.log x))) * x ^ (-(1 / 150 : ℝ)) ≤ Real.log x ^ (-G) ∧
      Real.log x ^ (Cm + 2) * Real.exp (Real.log x ^ (0.36 : ℝ)) ≤
        Real.exp (Real.log x ^ (0.38 : ℝ)) ∧
      16 * Real.exp (Real.log x ^ (0.47 : ℝ)) ≤ x ∧
      2 * Real.log x ^ D ≤ Real.exp (Real.log x ^ (0.27 : ℝ)) ∧
      4 * Real.log x ^ D ≤ x ∧ Real.log x ^ B' ≤ x * Real.log x ^ (Cm + 2) := by
  filter_upwards [Real.tendsto_log_atTop.eventually (eventually_constGrowth_log Cm D G K hK),
    eventually_ge_atTop 2, (isLittleO_log_rpow_rpow_atTop G (by norm_num : (0 : ℝ) < 1 / 100)).bound
      one_pos, eventually_log_rpow_le_self (D + 1), eventually_log_rpow_le_self (B' - Cm - 2)]
    with x hg hx2 hG hD1 hB
  obtain ⟨hL4, hJ, h38, h47, h27⟩ := hg
  have hx0 : 0 < x := by linarith
  set L := Real.log x with hL
  have hL0 : 0 < L := by linarith
  have hexp : Real.exp L = x := Real.exp_log hx0
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hL0.le _), Real.norm_of_nonneg
    (Real.rpow_nonneg hx0.le _), one_mul] at hG
  refine ⟨hx2, hL4, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Real.rpow_neg hx0.le, Real.rpow_neg hL0.le]
    exact inv_anti₀ (Real.rpow_pos_of_pos hL0 _) hG
  · rw [Real.rpow_def_of_pos hx0 (-(1 / 150 : ℝ)), Real.rpow_def_of_pos hL0 (-G),
      ← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith)
  · rw [Real.rpow_def_of_pos hL0 (Cm + 2), ← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith)
  · calc 16 * Real.exp (L ^ (0.47 : ℝ)) = Real.exp (Real.log 16 + L ^ (0.47 : ℝ)) := by
          rw [Real.exp_add, Real.exp_log (by norm_num)]
      _ ≤ Real.exp L := Real.exp_le_exp.2 (by linarith)
      _ = x := hexp
  · rw [Real.rpow_def_of_pos hL0 D, show (2 : ℝ) = Real.exp (Real.log 2) by
      rw [Real.exp_log (by norm_num)], ← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith)
  · rw [Real.rpow_add hL0, Real.rpow_one] at hD1
    have : 0 ≤ L ^ D := Real.rpow_nonneg hL0.le _
    nlinarith
  · have : L ^ B' = L ^ (B' - Cm - 2) * L ^ (Cm + 2) := by
      rw [← Real.rpow_add hL0]
      ring_nf
    rw [this]
    exact mul_le_mul_of_nonneg_right hB (Real.rpow_nonneg hL0.le _)
theorem time_scales {x Y Cm: ℝ} (hx2: 2 ≤ x) (hL1: 1 ≤ Real.log x)
    (h38 : Real.log x ^ (Cm + 2) * Real.exp (Real.log x ^ (0.36 : ℝ)) ≤
      Real.exp (Real.log x ^ (0.38 : ℝ)))
    (h47 : 16 * Real.exp (Real.log x ^ (0.47 : ℝ)) ≤ x)
    (hY₁ : x * Real.exp (Real.log x ^ (0.38 : ℝ)) ≤ Y)
    (hY₂ : Y ≤ x * Real.exp (Real.log x ^ (0.47 : ℝ))) :
    x * Real.exp (Real.log x ^ (0.36 : ℝ)) ≤ Y ∧ 8 * Y ≤ x ^ 3 ∧ x ^ (1 / 2 : ℝ) ≤ Y ∧
      Y ≤ x ^ 2 ∧ x * Real.log x ^ (Cm + 2) * Real.exp (Real.log x ^ (0.36 : ℝ)) ≤ Y ∧
      0 ≤ x * Real.log x ^ (Cm + 2) ∧ x * Real.log x ^ (Cm + 2) ≤ Y ∧ 2 * Y + 1 ≤ x ^ 3 := by
  set L := Real.log x with hL
  have hx0 : 0 < x := by linarith
  have hL0 : 0 < L := by linarith
  have hE36 : Real.exp (L ^ (0.36 : ℝ)) ≤ Real.exp (L ^ (0.38 : ℝ)) :=
    Real.exp_le_exp.2 (Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num))
  have h1E : 1 ≤ Real.exp (L ^ (0.36 : ℝ)) := Real.one_le_exp (by positivity)
  have hYx : x * Real.exp (L ^ (0.36 : ℝ)) ≤ Y := (mul_le_mul_of_nonneg_left hE36 hx0.le).trans hY₁
  have hxY : x ≤ Y := (le_mul_of_one_le_right hx0.le h1E).trans hYx
  have h16 : 16 * Y ≤ x ^ 2 := by
    calc 16 * Y ≤ x * (16 * Real.exp (L ^ (0.47 : ℝ))) := by linarith
      _ ≤ x * x := mul_le_mul_of_nonneg_left h47 hx0.le
      _ = x ^ 2 := by ring
  have hx3 : 2 * x ^ 2 ≤ x ^ 3 := by
    have : 2 * x ^ 2 ≤ x * x ^ 2 := mul_le_mul_of_nonneg_right hx2 (sq_nonneg x)
    linarith [show x * x ^ 2 = x ^ 3 by ring]
  have hx21 : 4 ≤ x ^ 2 := by nlinarith
  have hLC : 0 ≤ L ^ (Cm + 2) := Real.rpow_nonneg hL0.le _
  have hT : x * L ^ (Cm + 2) * Real.exp (L ^ (0.36 : ℝ)) ≤ Y := by
    calc x * L ^ (Cm + 2) * Real.exp (L ^ (0.36 : ℝ)) =
          x * (L ^ (Cm + 2) * Real.exp (L ^ (0.36 : ℝ))) := by ring
      _ ≤ x * Real.exp (L ^ (0.38 : ℝ)) := mul_le_mul_of_nonneg_left h38 hx0.le
      _ ≤ Y := hY₁
  have hT0 : 0 ≤ x * L ^ (Cm + 2) := mul_nonneg hx0.le hLC
  refine ⟨hYx, by linarith, ?_, by linarith, hT, hT0,
    (le_mul_of_one_le_right hT0 h1E).trans hT, by linarith⟩
  have : x ^ (1 / 2 : ℝ) ≤ x ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith)
    (by norm_num)
  rw [Real.rpow_one] at this
  linarith
theorem grid_scales {x D: ℝ} (hL4: 4 ≤ Real.log x) (hD: 1 ≤ D)
    (h27 : 2 * Real.log x ^ D ≤ Real.exp (Real.log x ^ (0.27 : ℝ)))
    (h4D : 4 * Real.log x ^ D ≤ x) :
    0 < Real.log x ^ (-D) ∧ Real.log x ^ (-D) ≤ 1 / 2 ∧
      1 ≤ Real.log x ^ (-D) * (Real.exp (Real.log x ^ (0.27 : ℝ)) / 2) ∧
      4 ≤ Real.log x ^ (-D) * x := by
  set L := Real.log x with hL
  have hL0 : 0 < L := by linarith
  have hLD : 0 < L ^ D := Real.rpow_pos_of_pos hL0 D
  have hδdef : L ^ (-D) = (L ^ D)⁻¹ := Real.rpow_neg hL0.le D
  refine ⟨Real.rpow_pos_of_pos hL0 _, ?_, ?_, ?_⟩
  · rw [hδdef]
    have : L ≤ L ^ D := by
      calc L = L ^ (1 : ℝ) := (Real.rpow_one L).symm
        _ ≤ L ^ D := Real.rpow_le_rpow_of_exponent_le (by linarith) hD
    rw [inv_le_comm₀ hLD (by norm_num)]
    linarith
  · rw [hδdef, ← div_eq_inv_mul, le_div_iff₀ hLD]
    linarith
  · rw [hδdef, ← div_eq_inv_mul, le_div_iff₀ hLD]
    linarith
theorem grid_reach {x Y D: ℝ} (hx0: 0 < x) (hL1: 1 ≤ Real.log x) (hD: 0 ≤ D)
    (hY : 2 * Y + 1 ≤ x ^ 3) :
    (⌈3 * Real.log x ^ (1 + D)⌉₊ : ℝ) ≤ 4 * Real.log x ^ (1 + D) ∧
      2 * Y ≤ grid (Real.log x ^ (-D)) ⌈3 * Real.log x ^ (1 + D)⌉₊ := by
  set L := Real.log x with hL
  have hL0 : 0 < L := by linarith
  set I := ⌈3 * L ^ (1 + D)⌉₊ with hIdef
  have hLD : 0 < L ^ D := Real.rpow_pos_of_pos hL0 D
  have hLD1 : L ^ (1 + D) = L * L ^ D := by rw [Real.rpow_add hL0, Real.rpow_one]
  refine ⟨?_, ?_⟩
  · have h1 := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ 3 * L ^ (1 + D) by positivity)
    have h2 : 1 ≤ L ^ (1 + D) := Real.one_le_rpow hL1 (by linarith)
    rw [← hIdef] at h1
    linarith
  · have hIδ : 3 * L ≤ I * L ^ (-D) := by
      have h1 : 3 * L ^ (1 + D) ≤ I := Nat.le_ceil _
      have h2 := mul_le_mul_of_nonneg_right h1 (Real.rpow_pos_of_pos hL0 (-D)).le
      rw [hLD1, Real.rpow_neg hL0.le] at h2
      rw [Real.rpow_neg hL0.le]
      calc 3 * L = 3 * (L * L ^ D) * (L ^ D)⁻¹ := by field_simp
        _ ≤ I * (L ^ D)⁻¹ := h2
    have h3 : x ^ 3 ≤ Real.exp (I * L ^ (-D)) := by
      calc x ^ 3 = Real.exp L ^ 3 := by rw [Real.exp_log hx0]
        _ = Real.exp (3 * L) := by rw [← Real.exp_nat_mul]; norm_num
        _ ≤ Real.exp (I * L ^ (-D)) := Real.exp_le_exp.2 hIδ
    have h4 := Nat.lt_floor_add_one (Real.exp (I * L ^ (-D)))
    rw [grid]
    linarith
open scoped Classical in
theorem integral_twistedPoly_const_le_rpow {x Y σ T₀ a b C₈ CNN Nexp JB D As B' G CW d' Cm A₀
    M₀ M₁ : ℝ} {h : ℤ} {k : ℕ} {Ps : Finset ℕ} {H A₀' : ℕ → ℂ} {κ : ℂ} {ψ : ℝ → ℂ}
    (hab : a ≤ b) (hc : 2 ≤ Real.log x ^ B')
    (hint : ∀ t ∈ Set.Icc a b, Real.log x ^ B' ≤ |t| ∧ |t| ≤ T₀) (hba : b - a ≤ T₀)
    (hσ : |σ| ≤ Real.log x ^ B' / 2) (hx2 : 2 ≤ x) (hL1 : 1 ≤ Real.log x)
    (hδ0 : 0 < Real.log x ^ (-D)) (hδ : Real.log x ^ (-D) ≤ 1 / 2) (hD : 0 ≤ D)
    (hψ : ∀ y, ψ y ≠ 0 → 1 ≤ y ∧ y ≤ 2) (hψd : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ)
    (hM₀ : ∀ y, ‖ψ y‖ ≤ M₀) (hM₁ : ∀ y, ‖iteratedDeriv 1 ψ y‖ ≤ M₁)
    (hκ : ‖κ‖ ≤ Real.log x ^ d')
    (hPs : ∀ p ∈ Ps, p.Prime ∧ Real.exp (Real.log x ^ (0.27 : ℝ)) ≤ p ∧
      (p : ℝ) ≤ Real.exp (Real.log x ^ (0.36 : ℝ)))
    (hk : 1 ≤ k) (hkL : (k : ℝ) ≤ Real.log x ^ Cm) (hH : ∀ n, ‖H n‖ ≤ Real.log x ^ (CW + 1))
    (hY₁ : x * Real.exp (Real.log x ^ (0.36 : ℝ)) ≤ Y) (hY₂ : 8 * Y ≤ x ^ 3)
    (hT₀ : T₀ * Real.exp (Real.log x ^ (0.36 : ℝ)) ≤ Y)
    (hδx : 1 ≤ Real.log x ^ (-D) * (Real.exp (Real.log x ^ (0.27 : ℝ)) / 2))
    (hδx' : 4 ≤ Real.log x ^ (-D) * x)
    (hE10 : ∀ (R : ℝ) (β lo hi : ℕ) (u : ℝ), x ^ (99 / 100 : ℝ) ≤ R → R ≤ lo + 1 →
      (hi : ℝ) ≤ 2 * R → 1 ≤ |u| → |u| ≤ x ^ 3 →
      ‖(R : ℂ)⁻¹ * ∑ n ∈ (Finset.Ioc lo hi).filter (· ≡ β [MOD k]),
          (∑ d ∈ n.divisors, A₀' d) * (n : ℂ) ^ ((u : ℂ) * Complex.I)‖ ≤
        Real.log x ^ C₈ * (12 / |u| + x ^ (-(1 / 150 : ℝ))))
    (hmodel : ∀ R : ℝ, 1 ≤ R → ∑ n ∈ Finset.Ioc ⌊R⌋₊ ⌊2 * R⌋₊,
      ‖H n - ∑ d ∈ n.divisors, A₀' d‖ ^ 2 ≤ CNN * R * Real.log x ^ (-Nexp))
    (hOrd : ∀ (s : Finset ℕ) (cs : ℕ → ℂ) (N : ℕ) (cq : ℕ → ℂ) {a b θ : ℝ}, a ≤ b →
      ∫ t in {t ∈ Set.Ioc a b | ‖∑ p ∈ s, cs p * (p : ℂ) ^ ((t : ℂ) * Complex.I)‖ ≤ θ},
          ‖(∑ p ∈ s, cs p * (p : ℂ) ^ ((t : ℂ) * Complex.I)) *
            ∑ n ∈ Finset.Icc 1 N, cq n * (n : ℂ) ^ ((t : ℂ) * Complex.I)‖ ^ 2 ≤
        θ ^ 2 * ((b - a + 8 * N * (1 + Real.log N)) * ∑ n ∈ Finset.Icc 1 N, ‖cq n‖ ^ 2))
    (hJB : 0 ≤ JB)
    (hS16 : ∀ (P : ℝ) (s : Finset ℕ) (coeff : ℕ → ℂ),
      Real.exp (Real.log x ^ (0.27 : ℝ)) / 2 ≤ P → P ≤ Real.exp (Real.log x ^ (0.36 : ℝ)) →
      (∀ p ∈ s, p.Prime ∧ P ≤ p ∧ (p : ℝ) ≤ 2 * P) → (∀ p ∈ s, ‖coeff p‖ ≤ 1) →
      (((Finset.Icc (-⌈T₀⌉ - 1) ⌈T₀⌉).filter fun j : ℤ =>
          ∃ t : ℝ, (j : ℝ) ≤ t ∧ t ≤ j + 1 ∧ |t| ≤ T₀ ∧
            Real.log x ^ (-As) <
              ‖(P : ℂ)⁻¹ * ∑ p ∈ s, coeff p * (p : ℂ) ^ ((t : ℂ) * Complex.I)‖).card : ℝ) ≤
        JB)
    (h2Y : 2 * Y + 1 ≤ x ^ 3) (hCNN : 0 ≤ CNN)
    (hxC : x ^ (-(1 / 100 : ℝ)) ≤ Real.log x ^ (-G))
    (hxD : JB * x ^ (-(1 / 150 : ℝ)) ≤ Real.log x ^ (-G))
    (eA : -(2 * As) + 3 - D + 2 * CW ≤ -(A₀ + 4 + 4 * D + 2 * d' + 2 * Cm))
    (eB : -(2 * D) + 2 * C₈ - B' ≤ -(A₀ + 4 + 4 * D + 2 * d' + 2 * Cm))
    (eC : -(2 * D) + 2 * C₈ - G ≤ -(A₀ + 4 + 4 * D + 2 * d' + 2 * Cm))
    (eE : -(2 * D) + 1 - Nexp ≤ -(A₀ + 4 + 4 * D + 2 * d' + 2 * Cm))
    (eF : -(5 * D) + 2 * d' + 2 * (CW + 1) + 1 ≤ -(A₀ + 4 + 4 * D)) :
    ∫ t in a..b, ‖twistedPoly Y (fun w => ψ (w / Y) * (w : ℂ) ^ ((σ : ℂ) * Complex.I) * κ *
        ∑ p ∈ Ps.filter (· ∣ w), H (w / p)) h k t‖ ^ 2 ≤
      256 * (8 * M₀ ^ 2 * (195 + 18 * (2304 + 629 + 65 * CNN)) +
        2 * (3888 * 258 * M₁ ^ 2)) * Real.log x ^ (-A₀) := by
  have hx0 : 0 < x := by linarith
  obtain ⟨hIle, hI⟩ := grid_reach (Y := Y) hx0 hL1 hD h2Y
  refine (integral_twistedPoly_const_le hab hc hint hba hσ (by linarith) hδ0 hδ hψ hψd hM₀ hM₁
    hκ hPs hk hH hY₁ hY₂ hT₀ hδx hδx' hE10 hmodel hOrd hJB hS16 hx2 hI).trans ?_
  exact total_le_rpow (by linarith) hL1 hδ0.le (by linarith) hCNN hJB hIle hkL
    (classBound_le_rpow (by linarith) hL1 hCNN hJB hxC hxD eA eB eC eE)
    (errBound_le_rpow hL1 eF)
end Erdos408.TwoSided.ConstHigh
end

section
namespace Erdos408.TwoSided
namespace FactorAux
open Filter Finset
theorem eventually_scales {ahi c: ℝ} (hahi: ahi < 1 / 5) (hc: 0 < c) :
    ∀ᶠ x : ℝ in atTop, 1 < Real.log x ∧ 0 < Real.log (Real.log x) ∧
      2 * Real.log x ^ ahi < Real.log x ^ (0.27 : ℝ) ∧
      Real.log x ^ (0.46 : ℝ) < c * Real.log x / Real.log (Real.log x) ^ 20 := by
  have hgap : (0 : ℝ) < 0.27 - ahi := by linarith
  filter_upwards [Real.tendsto_log_atTop.eventually_gt_atTop 1,
    ((tendsto_rpow_atTop hgap).comp Real.tendsto_log_atTop).eventually_gt_atTop 2,
    ((isLittleO_log_rpow_rpow_atTop 20 (by norm_num : (0 : ℝ) < 0.54)).comp_tendsto
      Real.tendsto_log_atTop).bound (half_pos hc)] with x hL h₁ h₂
  simp only [Function.comp_apply] at h₁ h₂
  set L := Real.log x
  have hL0 : 0 < L := by linarith
  have hT : 0 < Real.log L := Real.log_pos hL
  refine ⟨hL, hT, ?_, ?_⟩
  · have : L ^ (0.27 : ℝ) = L ^ (0.27 - ahi) * L ^ ahi := by
      rw [← Real.rpow_add hL0]; ring_nf
    rw [this]
    exact mul_lt_mul_of_pos_right h₁ (Real.rpow_pos_of_pos hL0 _)
  · have h20 : Real.log L ^ (20 : ℝ) = Real.log L ^ 20 := by
      rw [show (20 : ℝ) = ((20 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hT.le _),
      Real.norm_of_nonneg (Real.rpow_nonneg hL0.le _), h20] at h₂
    have hT20 : 0 < Real.log L ^ 20 := by positivity
    rw [lt_div_iff₀ hT20]
    have hsplit : L ^ (0.46 : ℝ) * L ^ (0.54 : ℝ) = L := by
      rw [← Real.rpow_add hL0]; norm_num
    have h46 : 0 < L ^ (0.46 : ℝ) := Real.rpow_pos_of_pos hL0 _
    calc L ^ (0.46 : ℝ) * Real.log L ^ 20 ≤ L ^ (0.46 : ℝ) * (c / 2 * L ^ (0.54 : ℝ)) :=
          mul_le_mul_of_nonneg_left h₂ h46.le
      _ = c / 2 * (L ^ (0.46 : ℝ) * L ^ (0.54 : ℝ)) := by ring
      _ = c / 2 * L := by rw [hsplit]
      _ < c * L := by nlinarith [mul_pos hc hL0]
theorem scales_of_admissible {c₀ C₀ vlo vhi alo ahi c x: ℝ} {K₀: ℕ} {CN: ℝ}
    (hx : 0 < x) (hL : 1 < Real.log x) (hband : 2 * Real.log x ^ ahi < Real.log x ^ (0.27 : ℝ))
    (hslot : Real.log x ^ (0.46 : ℝ) < c * Real.log x / Real.log (Real.log x) ^ 20)
    {ι : Type} [Fintype ι] [DecidableEq ι] {P : ι → Finset ℕ} {big : Finset ι}
    (hadm : GroupAdmissible c₀ C₀ vlo vhi x P big) {r : ℕ} {a : Fin r → ℝ}
    (hin : InertAdmissible K₀ CN alo ahi x a) {d : ℕ} {u v : Fin (d + 1) → ℝ}
    (hsl : AdmissibleSlots c x u v) :
    (∀ g, ∀ p ∈ P g, p.Prime ∧ (p : ℝ) ≤ Real.exp (Real.log x ^ (0.46 : ℝ))) ∧
      (∀ g ∉ big, ∀ p ∈ P g, Real.exp (Real.log x ^ (0.27 : ℝ)) ≤ p) ∧
      (∀ i, ∀ p ∈ band x (a i), (p : ℝ) < Real.exp (Real.log x ^ (0.27 : ℝ))) ∧
      ∀ i, Real.exp (Real.log x ^ (0.46 : ℝ)) < x ^ u i := by
  set L := Real.log x
  have hL0 : 0 < L := by linarith
  refine ⟨fun g p hp => ?_, fun g hg p hp => ?_, fun i p hp => ?_, fun i => ?_⟩
  · by_cases hg : g ∈ big
    · obtain ⟨h₁, -, h₂⟩ := mem_primesIcc.1 (hadm.2.2.2.2.2.2.2.1 g hg hp)
      exact ⟨h₁, h₂⟩
    · obtain ⟨h₁, -, h₂⟩ := mem_primesIcc.1 (hadm.2.2.2.2.2.2.1 g hg hp)
      refine ⟨h₁, h₂.trans (Real.exp_le_exp.2 ?_)⟩
      exact Real.rpow_le_rpow_of_exponent_le hL.le (by norm_num)
  · exact (mem_primesIcc.1 (hadm.2.2.2.2.2.2.1 g hg hp)).2.1
  · refine (OneSided.mem_band_bounds hp).2.trans_lt (Real.exp_lt_exp.2 ?_)
    calc 2 * L ^ a i ≤ 2 * L ^ ahi := by
          gcongr
          exacts [hL.le, (hin.2.1 i).2]
      _ < L ^ (0.27 : ℝ) := hband
  · rw [Real.rpow_def_of_pos hx, Real.exp_lt_exp]
    refine hslot.trans_le ?_
    have := hsl.1 i
    unfold logLog at this
    calc c * L / Real.log L ^ 20 = L * (c / Real.log L ^ 20) := by ring
      _ ≤ L * u i := mul_le_mul_of_nonneg_left this hL0.le
theorem dvd_div_iff_of_coprime {m k n: ℕ} (hk: k ∣ n) (hmk: Nat.Coprime m k) :
    m ∣ n / k ↔ m ∣ n := by
  obtain ⟨j, rfl⟩ := hk
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · simp
  · rw [Nat.mul_div_cancel_left j hk0, hmk.dvd_mul_left]
theorem coprime_of_prime_ne {p q: ℕ} (hp: p.Prime) (hq: q.Prime) (hpq: p ≠ q) :
    Nat.Coprime p q :=
  (Nat.coprime_primes hp hq).2 hpq
theorem mem_slotLists {ι: Type} [Fintype ι] [DecidableEq ι] {P: ι → Finset ℕ} {M: ℕ}
    {S : ι → Finset (Fin M)} {n : ℕ} {p : ι → Fin M → ℕ} :
    p ∈ slotLists P S n ↔ (∀ g i, p g i ∈ if i ∈ S g then P g else {1}) ∧
      ∀ g, Set.InjOn (p g) (S g) ∧ ∀ i ∈ S g, p g i ∣ n := by
  simp only [slotLists, mem_filter, Fintype.mem_piFinset]
theorem slotLists_congr {ι: Type} [Fintype ι] [DecidableEq ι] {P: ι → Finset ℕ} {M: ℕ}
    {S : ι → Finset (Fin M)} {m n : ℕ} (h : ∀ g, ∀ i ∈ S g, ∀ p ∈ P g, p ∣ m ↔ p ∣ n) :
    slotLists P S m = slotLists P S n := by
  unfold slotLists
  refine filter_congr fun p hp => ?_
  rw [Fintype.mem_piFinset] at hp
  refine forall_congr' fun g => and_congr_right fun _ => forall₂_congr fun i hi => ?_
  have hpi := Fintype.mem_piFinset.1 (hp g) i
  rw [ite_eq_left hi] at hpi
  exact h g i hi _ hpi
theorem markedListWeight_eq_removal {ι: Type} [Fintype ι] [DecidableEq ι]
    {P : ι → Finset ℕ} (hpr : ∀ g, ∀ p ∈ P g, p.Prime)
    (hdisj : ∀ g h, g ≠ h → Disjoint (P g) (P h)) (q₀ : ℝ) {M : ℕ}
    (S : ι → Finset (Fin M)) (b : (ι → Fin M → ℕ) → ℂ) (gs : ι) (j : Fin M)
    (hS : S gs = {j}) (hb : ∀ p p', (∀ g, g ≠ gs → p g = p' g) → b p = b p') {w : ℕ}
    (hsq : ∀ p ∈ P gs, ¬ p ^ 2 ∣ w) :
    markedListWeight P q₀ S b w = (((harmonicMass (P gs))⁻¹ : ℝ) : ℂ) *
      ∑ ps ∈ (P gs).filter (· ∣ w),
        markedListWeight P q₀ (Function.update S gs ∅) b (w / ps) := by
  set S' := Function.update S gs ∅ with hS'
  set F := (P gs).filter (· ∣ w) with hF
  have hS'gs : S' gs = ∅ := Function.update_self _ _ _
  have hS'ne : ∀ g, g ≠ gs → S' g = S g := fun g hg => Function.update_of_ne hg _ _
  have hjS : j ∈ S gs := by rw [hS]; exact mem_singleton_self j
  have hnS : ∀ i, i ≠ j → i ∉ S gs := fun i hij h => hij (mem_singleton.1 (hS ▸ h))
  have hother : ∀ ps ∈ F, ∀ g, g ≠ gs → ∀ p ∈ P g, p ∣ w / ps ↔ p ∣ w := by
    intro ps hps g hg p hp
    obtain ⟨hps, hdvd⟩ := mem_filter.1 hps
    refine dvd_div_iff_of_coprime hdvd (coprime_of_prime_ne (hpr g p hp) (hpr gs ps hps) ?_)
    rintro rfl
    exact Finset.disjoint_left.1 (hdisj g gs hg) hp hps
  have hω : ∀ ps ∈ F, groupPrimeCount P (w / ps) + 1 = groupPrimeCount P w := by
    intro ps hps
    obtain ⟨hpsP, hdvd⟩ := mem_filter.1 hps
    have hgs : (P gs).filter (· ∣ w / ps) = ((P gs).filter (· ∣ w)).erase ps := by
      ext p
      simp only [mem_filter, mem_erase]
      constructor
      · rintro ⟨hp, hpd⟩
        have hne : p ≠ ps := by
          rintro rfl
          exact hsq p hp (by rw [pow_two]; exact Nat.mul_dvd_of_dvd_div hdvd hpd)
        exact ⟨hne, hp, hpd.trans (Nat.div_dvd_of_dvd hdvd)⟩
      · rintro ⟨hne, hp, hpd⟩
        exact ⟨hp, (dvd_div_iff_of_coprime hdvd
          (coprime_of_prime_ne (hpr gs p hp) (hpr gs ps hpsP) hne)).2 hpd⟩
    unfold groupPrimeCount
    rw [← add_sum_erase _ _ (mem_univ gs), ← add_sum_erase _ _ (mem_univ gs),
      sum_congr rfl fun g hg => Sieve.primeCount_congr (hother ps hps g (ne_of_mem_erase hg))]
    have hcard : primeCount (P gs) (w / ps) + 1 = primeCount (P gs) w := by
      unfold primeCount
      rw [hgs, card_erase_add_one (mem_filter.2 ⟨hpsP, hdvd⟩)]
    omega
  have hlists : ∀ ps ∈ F, slotLists P S' (w / ps) = slotLists P S' w := by
    intro ps hps
    refine slotLists_congr fun g i hi p hp => ?_
    rcases eq_or_ne g gs with rfl | hg
    · rw [hS'gs] at hi
      exact absurd hi (notMem_empty i)
    · exact hother ps hps g hg p hp
  have hcard : ∑ g, (S' g).card + 1 = ∑ g, (S g).card := by
    rw [← add_sum_erase _ _ (mem_univ gs), ← add_sum_erase _ _ (mem_univ gs), hS'gs, hS,
      sum_congr rfl fun g hg => by rw [hS'ne g (ne_of_mem_erase hg)], card_empty,
      card_singleton]
    omega
  have hprod : ∏ g, (harmonicMass (P g))⁻¹ ^ (S g).card =
      (harmonicMass (P gs))⁻¹ * ∏ g, (harmonicMass (P g))⁻¹ ^ (S' g).card := by
    have he : ∏ g ∈ univ.erase gs, (harmonicMass (P g))⁻¹ ^ (S' g).card =
        ∏ g ∈ univ.erase gs, (harmonicMass (P g))⁻¹ ^ (S g).card :=
      prod_congr rfl fun g hg => by rw [hS'ne g (ne_of_mem_erase hg)]
    rw [← mul_prod_erase _ _ (mem_univ gs), ← mul_prod_erase _ _ (mem_univ gs), hS'gs, hS, he,
      card_empty, card_singleton, pow_zero, pow_one, one_mul]
  have hsum : ∑ p ∈ slotLists P S w, b p = ∑ ps ∈ F, ∑ p ∈ slotLists P S' w, b p := by
    rw [← sum_product']
    refine sum_nbij' (fun p => (p gs j, Function.update p gs fun _ => 1))
      (fun x => Function.update x.2 gs (Function.update (fun _ => 1) j x.1)) ?_ ?_ ?_ ?_ ?_
    · intro p hp
      rw [mem_slotLists] at hp
      rw [mem_product]
      refine ⟨mem_filter.2 ⟨?_, (hp.2 gs).2 j hjS⟩, ?_⟩
      · have := hp.1 gs j
        rwa [ite_eq_left hjS] at this
      · dsimp only
        rw [mem_slotLists]
        refine ⟨fun g i => ?_, fun g => ?_⟩
        · rcases eq_or_ne g gs with rfl | hg
          · rw [Function.update_self, hS'gs, ite_eq_right (notMem_empty i)]
            exact mem_singleton_self 1
          · rw [Function.update_of_ne hg, hS'ne g hg]
            exact hp.1 g i
        · rcases eq_or_ne g gs with rfl | hg
          · rw [hS'gs, coe_empty]
            exact ⟨Set.injOn_empty _, fun i hi => absurd hi (notMem_empty i)⟩
          · rw [Function.update_of_ne hg, hS'ne g hg]
            exact hp.2 g
    · rintro ⟨ps, p'⟩ hx
      rw [mem_product] at hx
      obtain ⟨hps, hp'⟩ := hx
      obtain ⟨hpsP, hdvd⟩ := mem_filter.1 hps
      rw [mem_slotLists] at hp'
      dsimp only
      rw [mem_slotLists]
      refine ⟨fun g i => ?_, fun g => ?_⟩
      · rcases eq_or_ne g gs with rfl | hg
        · rw [Function.update_self]
          rcases eq_or_ne i j with rfl | hij
          · rw [Function.update_self, ite_eq_left hjS]
            exact hpsP
          · rw [Function.update_of_ne hij, ite_eq_right (hnS i hij)]
            exact mem_singleton_self 1
        · rw [Function.update_of_ne hg, ← hS'ne g hg]
          exact hp'.1 g i
      · rcases eq_or_ne g gs with rfl | hg
        · rw [Function.update_self, hS, coe_singleton]
          refine ⟨Set.injOn_singleton _ _, fun i hi => ?_⟩
          rw [mem_singleton.1 hi, Function.update_self]
          exact hdvd
        · rw [Function.update_of_ne hg, ← hS'ne g hg]
          exact hp'.2 g
    · intro p hp
      rw [mem_slotLists] at hp
      simp only [Function.update_idem]
      funext g
      rcases eq_or_ne g gs with rfl | hg
      · rw [Function.update_self]
        funext i
        rcases eq_or_ne i j with rfl | hij
        · rw [Function.update_self]
        · rw [Function.update_of_ne hij]
          have := hp.1 g i
          rw [ite_eq_right (hnS i hij)] at this
          exact (mem_singleton.1 this).symm
      · rw [Function.update_of_ne hg]
    · rintro ⟨ps, p'⟩ hx
      rw [mem_product] at hx
      obtain ⟨-, hp'⟩ := hx
      rw [mem_slotLists] at hp'
      simp only [Function.update_self, Function.update_idem, Prod.mk.injEq, true_and]
      rw [Function.update_eq_self_iff]
      funext i
      have := hp'.1 gs i
      rw [hS'gs, ite_eq_right (notMem_empty i)] at this
      exact (mem_singleton.1 this).symm
    · intro p _
      exact hb _ _ fun g hg => (Function.update_of_ne hg _ _).symm
  have hexp : ∀ ps ∈ F, ((groupPrimeCount P (w / ps) : ℤ) - ∑ g, ((S' g).card : ℤ)) =
      (groupPrimeCount P w : ℤ) - ∑ g, ((S g).card : ℤ) := by
    intro ps hps
    have h₁ := hω ps hps
    rw [← Nat.cast_sum, ← Nat.cast_sum]
    omega
  have hterm : ∀ ps ∈ F, markedListWeight P q₀ S' b (w / ps) =
      ((q₀ ^ ((groupPrimeCount P w : ℤ) - ∑ g, ((S g).card : ℤ)) *
        ∏ g, (harmonicMass (P g))⁻¹ ^ (S' g).card : ℝ) : ℂ) * ∑ p ∈ slotLists P S' w, b p := by
    intro ps hps
    unfold markedListWeight
    rw [hexp ps hps, hlists ps hps]
  rw [sum_congr rfl hterm]
  unfold markedListWeight
  rw [hsum, sum_const, sum_const, hprod]
  push_cast
  ring
end FactorAux
end Erdos408.TwoSided
end

section
namespace Erdos408.TwoSided
namespace FactorAux
open Filter Finset MeasureTheory
theorem abs_slotMean_le {x: ℝ} (hx: 1 < x) {k: ℕ} {u v: Fin (k + 1) → ℝ}
    (hv : ∑ i, v i ≤ 1) {B : (Fin k → ℕ) → ℝ} (hB : ∀ Q, |B Q| ≤ 1) :
    |slotMean x u v B| ≤ (1 + Real.log x) ^ (k + 1) := by
  have hprimes : ∑ p ∈ primesIoc 1 x, (1 : ℝ) / p ≤ 1 + Real.log x := by
    have hsub : primesIoc 1 x ⊆ Icc 1 ⌊x⌋₊ := by
      intro p hp
      rw [mem_primesIoc_one] at hp
      exact mem_Icc.2 ⟨hp.1.one_lt.le, Nat.le_floor hp.2⟩
    calc ∑ p ∈ primesIoc 1 x, (1 : ℝ) / p ≤ ∑ p ∈ Icc 1 ⌊x⌋₊, (p : ℝ)⁻¹ := by
          simp only [one_div]
          exact sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
      _ ≤ 1 + Real.log ⌊x⌋₊ := OneSided.sum_Icc_inv_le _
      _ ≤ 1 + Real.log x := by
          have h1 : (0 : ℝ) < ⌊x⌋₊ := by exact_mod_cast Nat.floor_pos.2 hx.le
          linarith [Real.log_le_log h1 (Nat.floor_le (by linarith))]
  unfold slotMean
  calc |∑ Q ∈ slotTuples x u v, B (Fin.init Q) / ∏ i, (Q i : ℝ)|
      ≤ ∑ Q ∈ slotTuples x u v, |B (Fin.init Q) / ∏ i, (Q i : ℝ)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ Q ∈ slotTuples x u v, 1 / ∏ i, (Q i : ℝ) := by
        refine sum_le_sum fun Q _ => ?_
        rw [abs_div, abs_of_nonneg (by positivity : (0 : ℝ) ≤ ∏ i, (Q i : ℝ))]
        exact div_le_div_of_nonneg_right (hB _) (prod_nonneg fun i _ => Nat.cast_nonneg _)
    _ ≤ (∑ p ∈ primesIoc 1 x, (1 : ℝ) / p) ^ (k + 1) := Sieve.sum_inv_slotTuples_le hx hv
    _ ≤ (1 + Real.log x) ^ (k + 1) :=
        pow_le_pow_left₀ (sum_nonneg fun _ _ => by positivity) hprimes _
theorem card_primeFactors_le_four_mul_log {x: ℝ} (hx: 1 < x) {n: ℕ} (hn: 0 < n)
    (hnx : (n : ℝ) ≤ x ^ 2) : (n.primeFactors.card : ℝ) ≤ 4 * Real.log x := by
  have hL : 0 < Real.log x := Real.log_pos hx
  have hε : 0 < 1 / (2 * Real.log x) := by positivity
  have h := Sieve.card_primeFactors_gt_le hx hε hn hnx
  have hfilt : n.primeFactors.filter (fun p : ℕ => x ^ (1 / (2 * Real.log x)) < (p : ℝ)) =
      n.primeFactors := by
    refine filter_true_of_mem fun p hp => ?_
    have hx' : x ^ (1 / (2 * Real.log x)) = Real.exp (1 / 2) := by
      rw [Real.rpow_def_of_pos (by linarith)]
      congr 1
      field_simp
    rw [hx']
    have h2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    have he : Real.exp (1 / 2) < 2 := by
      have h₁ : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by
        rw [← Real.exp_nat_mul]; norm_num
      nlinarith [Real.exp_one_lt_d9, Real.exp_pos (1 / 2)]
    linarith
  rw [hfilt] at h
  calc (n.primeFactors.card : ℝ) ≤ 2 / (1 / (2 * Real.log x)) := h
    _ = 4 * Real.log x := by field_simp; ring
theorem card_filter_dvd_le (N: ℕ) {m: ℕ} (hm: 0 < m) :
    (((Icc 1 N).filter (m ∣ ·)).card : ℝ) ≤ N / m := by
  have h : (Icc 1 N).filter (m ∣ ·) = (range N.succ).filter (fun k => k ≠ 0 ∧ m ∣ k) := by
    ext k
    simp only [mem_filter, mem_Icc, mem_range]
    omega
  rw [h, Nat.card_multiples', le_div_iff₀ (by exact_mod_cast hm)]
  exact_mod_cast Nat.div_mul_le_self N m
theorem integral_norm_twistedPoly_sq_le {Y: ℝ} (hY: 1 ≤ Y) (c: ℕ → ℂ) (h: ℤ) (k: ℕ)
    {T : ℝ} (hT : 0 ≤ T) :
    ∫ t in -T..T, ‖twistedPoly Y c h k t‖ ^ 2 ≤
      (Y ^ 2)⁻¹ * ((T - -T + 8 * ⌊2 * Y⌋₊ * (1 + Real.log ⌊2 * Y⌋₊)) *
        ∑ w ∈ Icc ⌈Y⌉₊ ⌊2 * Y⌋₊, ‖c w‖ ^ 2) := by
  set N := ⌊2 * Y⌋₊
  set c' : ℕ → ℂ := fun w => if w ∈ Icc ⌈Y⌉₊ N then
    c w * Complex.exp (2 * Real.pi * Complex.I * (h * w / k : ℝ)) else 0 with hc'
  have hsub : Icc ⌈Y⌉₊ N ⊆ Icc 1 N := by
    intro w hw
    rw [mem_Icc] at hw ⊢
    exact ⟨le_trans (Nat.one_le_iff_ne_zero.2 (Nat.ceil_pos.2 (by linarith)).ne') hw.1, hw.2⟩
  have hpoly : ∀ t : ℝ, twistedPoly Y c h k t =
      (Y : ℂ)⁻¹ * ∑ w ∈ Icc 1 N, c' w * (w : ℂ) ^ ((t : ℂ) * Complex.I) := by
    intro t
    unfold twistedPoly
    congr 1
    rw [← sum_subset hsub fun w _ hw => by simp only [hc', ite_eq_right hw, zero_mul]]
    exact sum_congr rfl fun w hw => by simp only [hc', ite_eq_left hw]
  have hsq : ∀ t : ℝ, ‖twistedPoly Y c h k t‖ ^ 2 =
      (Y ^ 2)⁻¹ * ‖∑ w ∈ Icc 1 N, c' w * (w : ℂ) ^ ((t : ℂ) * Complex.I)‖ ^ 2 := by
    intro t
    rw [hpoly, norm_mul, mul_pow, norm_inv, Complex.norm_real, Real.norm_of_nonneg
      (by linarith), inv_pow]
  simp only [hsq]
  rw [intervalIntegral.integral_const_mul]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine (OneSided.integral_norm_dirichlet_sq_le N c' (-T) T).trans ?_
  have hlog : 0 ≤ 1 + Real.log N := by
    have := Real.log_natCast_nonneg N
    linarith
  refine mul_le_mul_of_nonneg_left ?_ (add_nonneg (by linarith) (mul_nonneg (by positivity) hlog))
  rw [← sum_subset hsub fun w _ hw => by simp only [hc', ite_eq_right hw, norm_zero,
    ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]]
  refine sum_le_sum fun w hw => ?_
  simp only [hc', ite_eq_left hw, norm_mul, Complex.norm_exp]
  simp
theorem eventually_inert_le (K₀: ℕ) (CN: ℝ) :
    ∀ᶠ x : ℝ in atTop,
      (K₀ : ℝ) + CN * Real.log (Real.log (Real.log x)) ≤ Real.log (Real.log x) := by
  have hT := Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
  have hε : (0 : ℝ) < 1 / (2 * (|CN| + 1)) := by positivity
  filter_upwards [hT.eventually_ge_atTop (2 * K₀ + 1),
    hT.eventually (Real.isLittleO_log_id_atTop.bound hε)] with x h₁ h₂
  simp only [Function.comp_apply, id] at h₁ h₂
  set T := Real.log (Real.log x)
  have hT0 : 0 < T := by have := Nat.cast_nonneg (α := ℝ) K₀; linarith
  rw [Real.norm_of_nonneg hT0.le] at h₂
  have h₃ : CN * Real.log T ≤ |CN| * ‖Real.log T‖ := by
    rw [← Real.norm_eq_abs, ← norm_mul]
    exact Real.le_norm_self _
  have h₄ : |CN| * ‖Real.log T‖ ≤ |CN| * (1 / (2 * (|CN| + 1)) * T) :=
    mul_le_mul_of_nonneg_left h₂ (abs_nonneg _)
  have h₅ : |CN| * (1 / (2 * (|CN| + 1)) * T) ≤ T / 2 := by
    rw [show |CN| * (1 / (2 * (|CN| + 1)) * T) = |CN| / (|CN| + 1) * (T / 2) by
      field_simp]
    have : |CN| / (|CN| + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith
    nlinarith
  linarith
theorem eventually_slot_ratio_le {c: ℝ} (hc: 0 < c) :
    ∀ᶠ x : ℝ in atTop, 2 / (c / Real.log (Real.log x) ^ 20) ≤ Real.log x := by
  filter_upwards [((isLittleO_log_rpow_rpow_atTop 20 one_pos).comp_tendsto
      Real.tendsto_log_atTop).bound (half_pos hc),
    Real.tendsto_log_atTop.eventually_gt_atTop 1] with x h₁ hL
  simp only [Function.comp_apply] at h₁
  set L := Real.log x
  have hL0 : 0 < L := by linarith
  have hT : 0 < Real.log L := Real.log_pos hL
  have h20 : Real.log L ^ (20 : ℝ) = Real.log L ^ 20 := by
    rw [show (20 : ℝ) = ((20 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hT.le _), Real.norm_of_nonneg
    (Real.rpow_nonneg hL0.le _), h20, Real.rpow_one] at h₁
  rw [div_div_eq_mul_div, div_le_iff₀ hc]
  linarith
theorem eventually_two_exp_le :
    ∀ᶠ x : ℝ in atTop, 2 * Real.exp (Real.log x ^ (0.47 : ℝ)) ≤ x := by
  filter_upwards [((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 0.53)).comp
      Real.tendsto_log_atTop).eventually_ge_atTop 2,
    Real.tendsto_log_atTop.eventually_ge_atTop 2, eventually_gt_atTop 0] with x h₁ hL hx
  simp only [Function.comp_apply] at h₁
  set L := Real.log x
  have hL0 : 0 < L := by linarith
  have hsplit : L ^ (0.47 : ℝ) * L ^ (0.53 : ℝ) = L := by
    rw [← Real.rpow_add hL0]; norm_num
  have h47 : 0 < L ^ (0.47 : ℝ) := Real.rpow_pos_of_pos hL0 _
  have hhalf : L ^ (0.47 : ℝ) ≤ L / 2 := by nlinarith
  have hlog2 : Real.log 2 ≤ L / 2 := by
    have := Real.log_two_lt_d9
    linarith
  calc 2 * Real.exp (L ^ (0.47 : ℝ)) = Real.exp (Real.log 2 + L ^ (0.47 : ℝ)) := by
        rw [Real.exp_add, Real.exp_log (by norm_num)]
    _ ≤ Real.exp L := Real.exp_le_exp.2 (by linarith)
    _ = x := Real.exp_log hx
end FactorAux
end Erdos408.TwoSided
end

section
namespace Erdos408.TwoSided.DivModel
open Finset
variable {κ κ' : Type*}
def divs (Q: Finset ℕ) (n: ℕ): Finset ℕ :=
  Q.filter (· ∣ n)
noncomputable def listForm (Q : Finset ℕ) (J : Finset κ) (R : κ → Finset ℕ) (c : κ → ℂ)
    (w : ℕ → ℂ) (n : ℕ) : ℂ :=
  ∑ j ∈ J, if R j ⊆ divs Q n then c j * ∏ p ∈ divs Q n \ R j, w p else 0
noncomputable def truncModel (Q : Finset ℕ) (J : Finset κ) (R : κ → Finset ℕ) (c : κ → ℂ)
    (w : ℕ → ℂ) (h₀ : ℕ) (d : ℕ) : ℂ :=
  ∑ j ∈ J, ∑ U ∈ (Q \ R j).powerset with #U ≤ h₀,
    if ∏ p ∈ R j ∪ U, p = d then c j * ∏ p ∈ U, (w p - 1) else 0
theorem prod_dvd_iff {Q S: Finset ℕ} (hQ: ∀ p ∈ Q, p.Prime) (hS: S ⊆ Q) (n: ℕ) :
    ∏ p ∈ S, p ∣ n ↔ S ⊆ divs Q n := by
  constructor
  · intro h p hp
    exact mem_filter.2 ⟨hS hp, (dvd_prod_of_mem _ hp).trans h⟩
  · intro h
    exact prod_primes_dvd n (fun p hp => (hQ p (hS hp)).prime)
      fun p hp => (mem_filter.1 (h hp)).2
theorem divs_subset (Q: Finset ℕ) (n: ℕ): divs Q n ⊆ Q :=
  filter_subset _ _
theorem sum_divisors_truncModel {Q: Finset ℕ} (hQ: ∀ p ∈ Q, p.Prime) {J: Finset κ}
    {R : κ → Finset ℕ} (hR : ∀ j ∈ J, R j ⊆ Q) (c : κ → ℂ) (w : ℕ → ℂ) (h₀ : ℕ) {n : ℕ}
    (hn : n ≠ 0) :
    ∑ d ∈ n.divisors, truncModel Q J R c w h₀ d =
      ∑ j ∈ J, if R j ⊆ divs Q n then
        c j * ∑ U ∈ (divs Q n \ R j).powerset with #U ≤ h₀, ∏ p ∈ U, (w p - 1) else 0 := by
  unfold truncModel
  rw [sum_comm]
  refine sum_congr rfl fun j hj => ?_
  rw [sum_comm]
  have hterm : ∀ U ∈ (Q \ R j).powerset.filter (#· ≤ h₀),
      ∑ d ∈ n.divisors, (if ∏ p ∈ R j ∪ U, p = d then c j * ∏ p ∈ U, (w p - 1) else 0) =
        if R j ∪ U ⊆ divs Q n then c j * ∏ p ∈ U, (w p - 1) else 0 := by
    intro U hU
    have hUQ : U ⊆ Q \ R j := mem_powerset.1 (mem_filter.1 hU).1
    have hsub : R j ∪ U ⊆ Q := union_subset (hR j hj) (hUQ.trans sdiff_subset)
    rw [sum_ite_eq]
    by_cases h : R j ∪ U ⊆ divs Q n
    · rw [ite_eq_left h, ite_eq_left (Nat.mem_divisors.2 ⟨(prod_dvd_iff hQ hsub n).2 h, hn⟩)]
    · rw [ite_eq_right h,
        ite_eq_right fun h' => h ((prod_dvd_iff hQ hsub n).1 (Nat.mem_divisors.1 h').1)]
  rw [sum_congr rfl hterm]
  split_ifs with hRj
  · rw [mul_sum, ← sum_filter]
    refine sum_congr ?_ fun _ _ => rfl
    ext U
    simp only [mem_filter, mem_powerset, union_subset_iff, subset_sdiff]
    constructor
    · rintro ⟨⟨⟨hUQ, hUR⟩, hU⟩, -, hUD⟩
      exact ⟨⟨hUD, hUR⟩, hU⟩
    · rintro ⟨⟨hUD, hUR⟩, hU⟩
      exact ⟨⟨⟨hUD.trans (divs_subset Q n), hUR⟩, hU⟩, hRj, hUD⟩
  · refine sum_eq_zero fun U _ => ?_
    rw [ite_eq_right fun h => hRj (subset_union_left.trans h)]
theorem listForm_eq_sum (Q: Finset ℕ) (J: Finset κ) (R: κ → Finset ℕ) (c: κ → ℂ)
    (w : ℕ → ℂ) (n : ℕ) :
    listForm Q J R c w n =
      ∑ j ∈ J, if R j ⊆ divs Q n then
        c j * ∑ U ∈ (divs Q n \ R j).powerset, ∏ p ∈ U, (w p - 1) else 0 := by
  unfold listForm
  refine sum_congr rfl fun j _ => ?_
  split_ifs
  · rw [← prod_one_add]
    simp
  · rfl
theorem listForm_sub_sum_divisors {Q: Finset ℕ} (hQ: ∀ p ∈ Q, p.Prime) {J: Finset κ}
    {R : κ → Finset ℕ} (hR : ∀ j ∈ J, R j ⊆ Q) (c : κ → ℂ) (w : ℕ → ℂ) (h₀ : ℕ) {n : ℕ}
    (hn : n ≠ 0) :
    listForm Q J R c w n - ∑ d ∈ n.divisors, truncModel Q J R c w h₀ d =
      ∑ j ∈ J, if R j ⊆ divs Q n then
        c j * ∑ U ∈ (divs Q n \ R j).powerset with ¬#U ≤ h₀, ∏ p ∈ U, (w p - 1) else 0 := by
  rw [listForm_eq_sum, sum_divisors_truncModel hQ hR c w h₀ hn, ← sum_sub_distrib]
  refine sum_congr rfl fun j _ => ?_
  split_ifs
  · rw [← mul_sub, ← sum_filter_add_sum_filter_not _ (fun U : Finset ℕ => #U ≤ h₀)]
    ring
  · ring
theorem card_filter_powerset_le (D R: Finset ℕ) (h₀: ℕ) :
    (#((D \ R).powerset.filter fun U => ¬#U ≤ h₀) : ℝ) ≤ 4 ^ #D / 2 ^ h₀ := by
  rcases le_or_gt #D h₀ with hD | hD
  · have : (D \ R).powerset.filter (fun U => ¬#U ≤ h₀) = ∅ := by
      refine filter_eq_empty_iff.2 fun U hU => ?_
      have := card_le_card ((mem_powerset.1 hU).trans sdiff_subset)
      omega
    rw [this, card_empty, Nat.cast_zero]
    positivity
  · have h1 : #((D \ R).powerset.filter fun U => ¬#U ≤ h₀) ≤ 2 ^ #D := by
      calc _ ≤ #(D \ R).powerset := card_filter_le _ _
        _ = 2 ^ #(D \ R) := card_powerset _
        _ ≤ 2 ^ #D := Nat.pow_le_pow_right (by norm_num) (card_le_card sdiff_subset)
    have h2 : (2 : ℝ) ^ h₀ ≤ 2 ^ #D := pow_le_pow_right₀ (by norm_num) hD.le
    rw [le_div_iff₀ (by positivity)]
    calc (#((D \ R).powerset.filter fun U => ¬#U ≤ h₀) : ℝ) * 2 ^ h₀
        ≤ 2 ^ #D * 2 ^ #D := by
          gcongr
          exact_mod_cast h1
      _ = 4 ^ #D := by rw [← mul_pow]; norm_num
theorem norm_listForm_sub_le {Q: Finset ℕ} (hQ: ∀ p ∈ Q, p.Prime) {J: Finset κ}
    {R : κ → Finset ℕ} (hR : ∀ j ∈ J, R j ⊆ Q) (c : κ → ℂ) {w : ℕ → ℂ}
    (hw : ∀ p ∈ Q, ‖w p - 1‖ ≤ 1) (h₀ : ℕ) {n : ℕ} (hn : n ≠ 0) :
    ‖listForm Q J R c w n - ∑ d ∈ n.divisors, truncModel Q J R c w h₀ d‖ ≤
      (∑ j ∈ J, if R j ⊆ divs Q n then ‖c j‖ else 0) * (4 ^ #(divs Q n) / 2 ^ h₀) := by
  rw [listForm_sub_sum_divisors hQ hR c w h₀ hn, sum_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum fun j _ => ?_)
  split_ifs
  · rw [norm_mul]
    gcongr
    refine (norm_sum_le _ _).trans ?_
    refine le_trans ?_ (card_filter_powerset_le _ (R j) h₀)
    have : ∀ U ∈ (divs Q n \ R j).powerset.filter (fun U => ¬#U ≤ h₀),
        ‖∏ p ∈ U, (w p - 1)‖ ≤ 1 := by
      intro U hU
      rw [norm_prod]
      refine prod_le_one₀ (fun _ _ => norm_nonneg _) fun p hp => hw p ?_
      exact divs_subset Q n (sdiff_subset (mem_powerset.1 (mem_filter.1 hU).1 hp))
    calc _ ≤ ∑ _U ∈ (divs Q n \ R j).powerset.filter (fun U => ¬#U ≤ h₀), (1 : ℝ) :=
          sum_le_sum this
      _ = _ := by rw [sum_const, nsmul_eq_mul, mul_one]
  · simp
theorem exists_of_truncModel_ne_zero {Q: Finset ℕ} {J: Finset κ} {R: κ → Finset ℕ}
    {c : κ → ℂ} {w : ℕ → ℂ} {h₀ d : ℕ} (hd : truncModel Q J R c w h₀ d ≠ 0) :
    ∃ j ∈ J, ∃ U ⊆ Q \ R j, #U ≤ h₀ ∧ ∏ p ∈ R j ∪ U, p = d := by
  obtain ⟨j, hj, hj'⟩ := exists_ne_zero_of_sum_ne_zero hd
  obtain ⟨U, hU, hU'⟩ := exists_ne_zero_of_sum_ne_zero hj'
  obtain ⟨hU₁, hU₂⟩ := mem_filter.1 hU
  refine ⟨j, hj, U, mem_powerset.1 hU₁, hU₂, ?_⟩
  by_contra h
  exact hU' (ite_eq_right h)
theorem sum_norm_truncModel_div_le {Q: Finset ℕ} (J: Finset κ) (R: κ → Finset ℕ)
    (c : κ → ℂ) {w : ℕ → ℂ} (hw : ∀ p ∈ Q, ‖w p - 1‖ ≤ 1) (h₀ : ℕ) (s : Finset ℕ) :
    ∑ d ∈ s, ‖truncModel Q J R c w h₀ d‖ / d ≤
      (∑ j ∈ J, ‖c j‖ / ∏ p ∈ R j, (p : ℝ)) * ∏ p ∈ Q, (1 + 1 / (p : ℝ)) := by
  have h1 : ∀ d ∈ s, ‖truncModel Q J R c w h₀ d‖ / d ≤
      ∑ j ∈ J, ∑ U ∈ (Q \ R j).powerset with #U ≤ h₀,
        if ∏ p ∈ R j ∪ U, p = d then ‖c j‖ / (∏ p ∈ R j ∪ U, p : ℕ) else 0 := by
    intro d _
    have hn : ‖truncModel Q J R c w h₀ d‖ ≤ ∑ j ∈ J, ∑ U ∈ (Q \ R j).powerset with #U ≤ h₀,
        ‖if ∏ p ∈ R j ∪ U, p = d then c j * ∏ p ∈ U, (w p - 1) else 0‖ :=
      (norm_sum_le _ _).trans (sum_le_sum fun j _ => norm_sum_le _ _)
    refine (div_le_div_of_nonneg_right hn (Nat.cast_nonneg d)).trans ?_
    rw [sum_div]
    refine sum_le_sum fun j hj => ?_
    rw [sum_div]
    refine sum_le_sum fun U hU => ?_
    split_ifs with h
    · rw [← h, norm_mul, norm_prod]
      have : ∏ p ∈ U, ‖w p - 1‖ ≤ 1 := by
        refine prod_le_one₀ (fun _ _ => norm_nonneg _) fun p hp => hw p ?_
        exact sdiff_subset ((mem_powerset.1 (mem_filter.1 hU).1) hp)
      have hc := norm_nonneg (c j)
      gcongr
      calc ‖c j‖ * ∏ p ∈ U, ‖w p - 1‖ ≤ ‖c j‖ * 1 := by gcongr
        _ = ‖c j‖ := mul_one _
    · simp
  refine (sum_le_sum h1).trans ?_
  rw [sum_comm]
  rw [sum_mul]
  refine sum_le_sum fun j hj => ?_
  rw [sum_comm]
  have h2 : ∀ U ∈ (Q \ R j).powerset.filter (#· ≤ h₀),
      ∑ d ∈ s, (if ∏ p ∈ R j ∪ U, p = d then ‖c j‖ / (∏ p ∈ R j ∪ U, p : ℕ) else 0) ≤
        ‖c j‖ / (∏ p ∈ R j, (p : ℝ)) * ∏ p ∈ U, (1 / (p : ℝ)) := by
    intro U hU
    have hUQ : U ⊆ Q \ R j := mem_powerset.1 (mem_filter.1 hU).1
    have hdisj : Disjoint (R j) U := disjoint_of_subset_right hUQ disjoint_sdiff
    rw [sum_ite_eq]
    have heq : ‖c j‖ / ((∏ p ∈ R j ∪ U, p : ℕ) : ℝ) =
        ‖c j‖ / (∏ p ∈ R j, (p : ℝ)) * ∏ p ∈ U, (1 / (p : ℝ)) := by
      simp only [one_div, prod_inv_distrib]
      rw [Nat.cast_prod, prod_union hdisj, div_eq_mul_inv, div_eq_mul_inv, mul_inv, mul_assoc]
    split_ifs
    · exact heq.le
    · rw [← heq]
      positivity
  refine (sum_le_sum h2).trans ?_
  rw [← mul_sum]
  have hR0 : 0 ≤ ‖c j‖ / ∏ p ∈ R j, (p : ℝ) := by positivity
  refine mul_le_mul_of_nonneg_left ?_ hR0
  rw [prod_one_add]
  refine sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => by positivity
  intro U hU
  exact mem_powerset.2 ((mem_powerset.1 (mem_filter.1 hU).1).trans sdiff_subset)
theorem divs_union (Q₁ Q₂: Finset ℕ) (n: ℕ): divs (Q₁ ∪ Q₂) n = divs Q₁ n ∪ divs Q₂ n :=
  filter_union _ _ _
theorem union_subset_divs_iff {Q₁ Q₂ R₁ R₂: Finset ℕ} (hQ: Disjoint Q₁ Q₂) (hR₁: R₁ ⊆ Q₁)
    (hR₂ : R₂ ⊆ Q₂) (n : ℕ) :
    R₁ ∪ R₂ ⊆ divs (Q₁ ∪ Q₂) n ↔ R₁ ⊆ divs Q₁ n ∧ R₂ ⊆ divs Q₂ n := by
  rw [divs_union]
  constructor
  · intro h
    constructor
    · intro p hp
      rcases mem_union.1 (h (mem_union_left _ hp)) with h' | h'
      · exact h'
      · exact absurd (divs_subset Q₂ n h') (disjoint_left.1 hQ (hR₁ hp))
    · intro p hp
      rcases mem_union.1 (h (mem_union_right _ hp)) with h' | h'
      · exact absurd (divs_subset Q₁ n h') (disjoint_right.1 hQ (hR₂ hp))
      · exact h'
  · rintro ⟨h₁, h₂⟩
    exact union_subset_union h₁ h₂
theorem listForm_mul {Q₁ Q₂: Finset ℕ} (hQ: Disjoint Q₁ Q₂) {J₁: Finset κ}
    {J₂ : Finset κ'} {R₁ : κ → Finset ℕ} {R₂ : κ' → Finset ℕ} (hR₁ : ∀ j ∈ J₁, R₁ j ⊆ Q₁)
    (hR₂ : ∀ j ∈ J₂, R₂ j ⊆ Q₂) (c₁ : κ → ℂ) (c₂ : κ' → ℂ) (w : ℕ → ℂ) (n : ℕ) :
    listForm Q₁ J₁ R₁ c₁ w n * listForm Q₂ J₂ R₂ c₂ w n =
      listForm (Q₁ ∪ Q₂) (J₁ ×ˢ J₂) (fun j => R₁ j.1 ∪ R₂ j.2) (fun j => c₁ j.1 * c₂ j.2)
        w n := by
  unfold listForm
  rw [sum_mul_sum, sum_product]
  refine sum_congr rfl fun j₁ hj₁ => sum_congr rfl fun j₂ hj₂ => ?_
  have hD₁ := divs_subset Q₁ n
  have hD₂ := divs_subset Q₂ n
  have hiff := union_subset_divs_iff hQ (hR₁ j₁ hj₁) (hR₂ j₂ hj₂) n
  by_cases h₁ : R₁ j₁ ⊆ divs Q₁ n
  · by_cases h₂ : R₂ j₂ ⊆ divs Q₂ n
    · rw [ite_eq_left h₁, ite_eq_left h₂, ite_eq_left (hiff.2 ⟨h₁, h₂⟩), divs_union]
      have hsd : (divs Q₁ n ∪ divs Q₂ n) \ (R₁ j₁ ∪ R₂ j₂) =
          (divs Q₁ n \ R₁ j₁) ∪ (divs Q₂ n \ R₂ j₂) := by
        ext p
        simp only [mem_sdiff, mem_union]
        constructor
        · rintro ⟨hp | hp, hp'⟩
          · exact Or.inl ⟨hp, fun h => hp' (Or.inl h)⟩
          · exact Or.inr ⟨hp, fun h => hp' (Or.inr h)⟩
        · rintro (⟨hp, hp'⟩ | ⟨hp, hp'⟩)
          · refine ⟨Or.inl hp, ?_⟩
            rintro (h | h)
            · exact hp' h
            · exact disjoint_left.1 hQ (hD₁ hp) (hR₂ j₂ hj₂ h)
          · refine ⟨Or.inr hp, ?_⟩
            rintro (h | h)
            · exact disjoint_left.1 hQ (hR₁ j₁ hj₁ h) (hD₂ hp)
            · exact hp' h
      rw [hsd, prod_union (disjoint_of_subset_left (sdiff_subset.trans hD₁)
        (disjoint_of_subset_right (sdiff_subset.trans hD₂) hQ))]
      ring
    · rw [ite_eq_right h₂, ite_eq_right fun h => h₂ (hiff.1 h).2, mul_zero]
  · rw [ite_eq_right h₁, ite_eq_right fun h => h₁ (hiff.1 h).1, zero_mul]
theorem sum_norm_mul {Q₁ Q₂: Finset ℕ} (hQ: Disjoint Q₁ Q₂) {J₁: Finset κ}
    {J₂ : Finset κ'} {R₁ : κ → Finset ℕ} {R₂ : κ' → Finset ℕ} (hR₁ : ∀ j ∈ J₁, R₁ j ⊆ Q₁)
    (hR₂ : ∀ j ∈ J₂, R₂ j ⊆ Q₂) (c₁ : κ → ℂ) (c₂ : κ' → ℂ) (n : ℕ) :
    (∑ j ∈ J₁ ×ˢ J₂, if R₁ j.1 ∪ R₂ j.2 ⊆ divs (Q₁ ∪ Q₂) n then ‖c₁ j.1 * c₂ j.2‖ else 0) =
      (∑ j ∈ J₁, if R₁ j ⊆ divs Q₁ n then ‖c₁ j‖ else 0) *
        ∑ j ∈ J₂, if R₂ j ⊆ divs Q₂ n then ‖c₂ j‖ else 0 := by
  rw [sum_mul_sum, sum_product]
  refine sum_congr rfl fun j₁ hj₁ => sum_congr rfl fun j₂ hj₂ => ?_
  have hiff := union_subset_divs_iff hQ (hR₁ j₁ hj₁) (hR₂ j₂ hj₂) n
  by_cases h₁ : R₁ j₁ ⊆ divs Q₁ n
  · by_cases h₂ : R₂ j₂ ⊆ divs Q₂ n
    · rw [ite_eq_left h₁, ite_eq_left h₂, ite_eq_left (hiff.2 ⟨h₁, h₂⟩), norm_mul]
    · rw [ite_eq_right h₂, ite_eq_right fun h => h₂ (hiff.1 h).2, mul_zero]
  · rw [ite_eq_right h₁, ite_eq_right fun h => h₁ (hiff.1 h).1, zero_mul]
theorem sum_norm_div_mul {Q₁ Q₂: Finset ℕ} (hQ: Disjoint Q₁ Q₂) {J₁: Finset κ}
    {J₂ : Finset κ'} {R₁ : κ → Finset ℕ} {R₂ : κ' → Finset ℕ} (hR₁ : ∀ j ∈ J₁, R₁ j ⊆ Q₁)
    (hR₂ : ∀ j ∈ J₂, R₂ j ⊆ Q₂) (c₁ : κ → ℂ) (c₂ : κ' → ℂ) :
    ∑ j ∈ J₁ ×ˢ J₂, ‖c₁ j.1 * c₂ j.2‖ / ∏ p ∈ R₁ j.1 ∪ R₂ j.2, (p : ℝ) =
      (∑ j ∈ J₁, ‖c₁ j‖ / ∏ p ∈ R₁ j, (p : ℝ)) * ∑ j ∈ J₂, ‖c₂ j‖ / ∏ p ∈ R₂ j, (p : ℝ) := by
  rw [sum_mul_sum, sum_product]
  refine sum_congr rfl fun j₁ hj₁ => sum_congr rfl fun j₂ hj₂ => ?_
  rw [prod_union (disjoint_of_subset_left (hR₁ j₁ hj₁) (disjoint_of_subset_right
    (hR₂ j₂ hj₂) hQ)), norm_mul]
  ring
theorem sum_pow_card_divs_le {Q: Finset ℕ} (hQ: ∀ p ∈ Q, p.Prime) {z: ℝ} (hz: 1 ≤ z)
    (N : ℕ) :
    ∑ n ∈ Ioc 0 N, z ^ #(divs Q n) ≤ N * ∏ p ∈ Q, (1 + (z - 1) / p) := by
  have h1 : ∀ n ∈ Ioc 0 N, z ^ #(divs Q n) =
      ∑ U ∈ Q.powerset, if ∏ p ∈ U, p ∣ n then (z - 1) ^ #U else 0 := by
    intro n _
    have : z ^ #(divs Q n) = ∑ U ∈ (divs Q n).powerset, (z - 1) ^ #U := by
      rw [← prod_const, show z = 1 + (z - 1) by ring, prod_one_add]
      simp
    rw [this, ← sum_filter]
    refine sum_congr ?_ fun _ _ => rfl
    ext U
    simp only [mem_powerset, mem_filter]
    constructor
    · intro h
      exact ⟨h.trans (divs_subset Q n), (prod_dvd_iff hQ (h.trans (divs_subset Q n)) n).2 h⟩
    · rintro ⟨h, h'⟩
      exact (prod_dvd_iff hQ h n).1 h'
  rw [sum_congr rfl h1, sum_comm]
  have h2 : ∀ U ∈ Q.powerset,
      ∑ n ∈ Ioc 0 N, (if ∏ p ∈ U, p ∣ n then (z - 1) ^ #U else 0) ≤
        N * ∏ p ∈ U, ((z - 1) / p) := by
    intro U hU
    rw [← sum_filter, sum_const, nsmul_eq_mul, Nat.Ioc_filter_dvd_card_eq_div, prod_div_distrib,
      prod_const]
    have hpos : (0 : ℝ) < ∏ p ∈ U, (p : ℝ) :=
      prod_pos fun p hp => by exact_mod_cast (hQ p (mem_powerset.1 hU hp)).pos
    have hdiv : ((N / ∏ p ∈ U, p : ℕ) : ℝ) ≤ N / ∏ p ∈ U, (p : ℝ) := by
      rw [← Nat.cast_prod]
      exact Nat.cast_div_le
    have hz1 : 0 ≤ (z - 1) ^ #U := pow_nonneg (by linarith) _
    calc ((N / ∏ p ∈ U, p : ℕ) : ℝ) * (z - 1) ^ #U ≤ N / (∏ p ∈ U, (p : ℝ)) * (z - 1) ^ #U :=
          mul_le_mul_of_nonneg_right hdiv hz1
      _ = N * ((z - 1) ^ #U / ∏ p ∈ U, (p : ℝ)) := by ring
  refine (sum_le_sum h2).trans ?_
  rw [← mul_sum, ← prod_one_add]
theorem prod_one_add_div_le_exp (Q: Finset ℕ) {a: ℝ} (ha: 0 ≤ a) :
    ∏ p ∈ Q, (1 + a / p) ≤ Real.exp (a * ∑ p ∈ Q, (1 : ℝ) / p) := by
  rw [mul_sum, Real.exp_sum]
  refine prod_le_prod₀ (fun p _ => by positivity) fun p _ => ?_
  rw [mul_one_div]
  linarith [Real.add_one_le_exp (a / p)]
end Erdos408.TwoSided.DivModel
end

section
namespace Erdos408.TwoSided.DivModel
open Finset
variable {ι: Type} [Fintype ι] [DecidableEq ι]
noncomputable def bandCoeff (G : ι → Finset ℕ) : ℂ :=
  ∏ i, ((harmonicMass (G i))⁻¹ : ℂ)
theorem injective_of_mem_piFinset {G: ι → Finset ℕ}
    (hG : ∀ i j, i ≠ j → Disjoint (G i) (G j)) {β : ι → ℕ}
    (hβ : β ∈ Fintype.piFinset G) : Function.Injective β := by
  intro i j h
  by_contra hij
  exact disjoint_left.1 (hG i j hij) (Fintype.mem_piFinset.1 hβ i)
    (h ▸ Fintype.mem_piFinset.1 hβ j)
theorem image_subset_biUnion {G: ι → Finset ℕ} {β: ι → ℕ} (hβ: β ∈ Fintype.piFinset G) :
    univ.image β ⊆ univ.biUnion G := by
  intro p hp
  obtain ⟨i, -, rfl⟩ := mem_image.1 hp
  exact mem_biUnion.2 ⟨i, mem_univ i, Fintype.mem_piFinset.1 hβ i⟩
theorem filter_piFinset_eq (G: ι → Finset ℕ) (n: ℕ) :
    (Fintype.piFinset G).filter (fun β => univ.image β ⊆ divs (univ.biUnion G) n) =
      Fintype.piFinset fun i => (G i).filter (· ∣ n) := by
  ext β
  simp only [mem_filter, Fintype.mem_piFinset, divs, image_subset_iff, mem_univ, true_imp_iff,
    mem_biUnion, true_and]
  constructor
  · rintro ⟨h₁, h₂⟩ i
    exact ⟨h₁ i, (h₂ i).2⟩
  · intro h
    exact ⟨fun i => (h i).1, fun i => ⟨⟨i, (h i).1⟩, (h i).2⟩⟩
omit [DecidableEq ι] in
theorem card_divs_biUnion {G: ι → Finset ℕ} (hG: ∀ i j, i ≠ j → Disjoint (G i) (G j))
    (n : ℕ) : #(divs (univ.biUnion G) n) = ∑ i, primeCount (G i) n := by
  rw [divs, filter_biUnion, card_biUnion]
  · rfl
  · intro i _ j _ hij
    exact disjoint_filter_filter (hG i j hij)
theorem markedWeight_eq_listForm {G: ι → Finset ℕ}
    (hG : ∀ i j, i ≠ j → Disjoint (G i) (G j)) (q : ℝ) {w : ℕ → ℂ}
    (hw : ∀ p ∈ univ.biUnion G, w p = q) (n : ℕ) :
    (markedWeight univ q G n : ℂ) =
      listForm (univ.biUnion G) (Fintype.piFinset G) (fun β => univ.image β)
        (fun _ => bandCoeff G) w n := by
  set D := divs (univ.biUnion G) n
  have hterm : ∀ β ∈ Fintype.piFinset fun i => (G i).filter (· ∣ n),
      bandCoeff G * ∏ p ∈ D \ univ.image β, w p =
        bandCoeff G * (q : ℂ) ^ (#D - Fintype.card ι) := by
    intro β hβ
    have hβG : β ∈ Fintype.piFinset G :=
      Fintype.mem_piFinset.2 fun i => (mem_filter.1 (Fintype.mem_piFinset.1 hβ i)).1
    have hsub : univ.image β ⊆ D := by
      have := (filter_piFinset_eq G n).symm ▸ hβ
      exact (mem_filter.1 this).2
    rw [prod_congr rfl fun p hp => hw p (divs_subset _ n (sdiff_subset hp)), prod_const,
      card_sdiff_of_subset hsub, card_image_of_injective _ (injective_of_mem_piFinset hG hβG),
      card_univ]
  unfold listForm
  rw [← sum_filter, filter_piFinset_eq, sum_congr rfl hterm, sum_const, Fintype.card_piFinset,
    nsmul_eq_mul]
  have hcard : ∀ i, #((G i).filter (· ∣ n)) = primeCount (G i) n := fun i => rfl
  simp only [hcard]
  unfold markedWeight bandCoeff
  rw [card_divs_biUnion hG, card_univ]
  by_cases h0 : ∀ i, 1 ≤ primeCount (G i) n
  · have hle : Fintype.card ι ≤ ∑ i, primeCount (G i) n := by
      rw [Fintype.card_eq_sum_ones]
      exact sum_le_sum fun i _ => h0 i
    rw [← Nat.cast_sub hle, zpow_natCast]
    push_cast
    rw [prod_div_distrib, div_eq_mul_inv, ← prod_inv_distrib]
    ring
  · push Not at h0
    obtain ⟨i, hi⟩ := h0
    have hi0 : primeCount (G i) n = 0 := by omega
    have hp : ∏ j, primeCount (G j) n = 0 := prod_eq_zero (mem_univ i) hi0
    rw [hp, prod_eq_zero (mem_univ i) (by rw [hi0, Nat.cast_zero, zero_div])]
    simp
theorem sum_norm_bandCoeff_le {G: ι → Finset ℕ} (hG: ∀ i j, i ≠ j → Disjoint (G i) (G j))
    (hV : ∀ i, 1 / 2 ≤ harmonicMass (G i)) (n : ℕ) :
    (∑ β ∈ Fintype.piFinset G,
        if univ.image β ⊆ divs (univ.biUnion G) n then ‖bandCoeff G‖ else 0) ≤
      2 ^ Fintype.card ι * 2 ^ #(divs (univ.biUnion G) n) := by
  rw [← sum_filter, filter_piFinset_eq, sum_const, Fintype.card_piFinset, nsmul_eq_mul,
    card_divs_biUnion hG, ← prod_pow_eq_pow_sum, Fintype.card_eq_sum_ones,
    ← prod_pow_eq_pow_sum, ← prod_mul_distrib]
  unfold bandCoeff
  rw [norm_prod, Nat.cast_prod, ← prod_mul_distrib]
  refine prod_le_prod₀ (fun i _ => by positivity) fun i _ => ?_
  have hV0 : 0 < harmonicMass (G i) := by linarith [hV i]
  rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg hV0.le]
  have h1 : (harmonicMass (G i))⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ hV0 (by norm_num)]
    linarith [hV i]
  have h2 : (#((G i).filter (· ∣ n)) : ℝ) ≤ 2 ^ primeCount (G i) n := by
    exact_mod_cast Nat.lt_two_pow_self.le
  calc (#((G i).filter (· ∣ n)) : ℝ) * (harmonicMass (G i))⁻¹ ≤ 2 ^ primeCount (G i) n * 2 :=
        mul_le_mul h2 h1 (by positivity) (by positivity)
    _ = 2 ^ 1 * 2 ^ primeCount (G i) n := by ring
theorem sum_norm_bandCoeff_div_le {G: ι → Finset ℕ}
    (hG : ∀ i j, i ≠ j → Disjoint (G i) (G j)) :
    ∑ β ∈ Fintype.piFinset G, ‖bandCoeff G‖ / ∏ p ∈ univ.image β, (p : ℝ) ≤ 1 := by
  have hV0 : ∀ i, 0 ≤ harmonicMass (G i) := fun i =>
    sum_nonneg fun p _ => by positivity
  have hterm : ∀ β ∈ Fintype.piFinset G, ‖bandCoeff G‖ / ∏ p ∈ univ.image β, (p : ℝ) =
      ∏ i, (harmonicMass (G i))⁻¹ * (1 / (β i : ℝ)) := by
    intro β hβ
    rw [prod_image fun i _ j _ h => injective_of_mem_piFinset hG hβ h, bandCoeff, norm_prod,
      prod_mul_distrib, div_eq_mul_inv, ← prod_inv_distrib]
    congr 1
    · refine prod_congr rfl fun i _ => ?_
      rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (hV0 i)]
    · simp
  have hpu := (prod_univ_sum G fun i (y : ℕ) => (harmonicMass (G i))⁻¹ * (1 / (y : ℝ))).symm
  beta_reduce at hpu
  rw [sum_congr rfl hterm, hpu]
  refine prod_le_one₀ (fun i _ => sum_nonneg fun p _ =>
    mul_nonneg (inv_nonneg.2 (hV0 i)) (by positivity)) fun i _ => ?_
  rw [← mul_sum]
  exact inv_mul_le_one_of_le₀ le_rfl (hV0 i)
noncomputable def groupLists (P : ι → Finset ℕ) {M : ℕ} (S : ι → Finset (Fin M)) :
    Finset (ι → Fin M → ℕ) :=
  (Fintype.piFinset fun g => Fintype.piFinset fun i => if i ∈ S g then P g else {1}).filter
    fun p => ∀ g, Set.InjOn (p g) (S g)
def groupRep {M: ℕ} (S: ι → Finset (Fin M)) (p: ι → Fin M → ℕ): Finset ℕ :=
  univ.biUnion fun g => (S g).image (p g)
noncomputable def groupCoeff (P : ι → Finset ℕ) {M : ℕ} (S : ι → Finset (Fin M))
    (b : (ι → Fin M → ℕ) → ℂ) (p : ι → Fin M → ℕ) : ℂ :=
  (∏ g, ((harmonicMass (P g))⁻¹ : ℂ) ^ #(S g)) * b p
theorem mem_of_mem_groupLists {P: ι → Finset ℕ} {M: ℕ} {S: ι → Finset (Fin M)}
    {p : ι → Fin M → ℕ} (hp : p ∈ groupLists P S) {g : ι} {i : Fin M} (hi : i ∈ S g) :
    p g i ∈ P g := by
  have := Fintype.mem_piFinset.1 (Fintype.mem_piFinset.1 (mem_filter.1 hp).1 g) i
  rwa [ite_eq_left hi] at this
theorem groupRep_subset {P: ι → Finset ℕ} {M: ℕ} {S: ι → Finset (Fin M)}
    {p : ι → Fin M → ℕ} (hp : p ∈ groupLists P S) : groupRep S p ⊆ univ.biUnion P := by
  intro x hx
  obtain ⟨g, -, hx⟩ := mem_biUnion.1 hx
  obtain ⟨i, hi, rfl⟩ := mem_image.1 hx
  exact mem_biUnion.2 ⟨g, mem_univ g, mem_of_mem_groupLists hp hi⟩
theorem card_groupRep {P: ι → Finset ℕ} (hP: ∀ g h, g ≠ h → Disjoint (P g) (P h)) {M: ℕ}
    {S : ι → Finset (Fin M)} {p : ι → Fin M → ℕ} (hp : p ∈ groupLists P S) :
    #(groupRep S p) = ∑ g, #(S g) := by
  rw [groupRep, card_biUnion]
  · exact sum_congr rfl fun g _ => card_image_of_injOn ((mem_filter.1 hp).2 g)
  · intro g _ h _ hgh
    refine disjoint_left.2 fun x hx hx' => ?_
    obtain ⟨i, hi, rfl⟩ := mem_image.1 hx
    obtain ⟨j, hj, hj'⟩ := mem_image.1 hx'
    exact disjoint_left.1 (hP g h hgh) (mem_of_mem_groupLists hp hi)
      (hj' ▸ mem_of_mem_groupLists hp hj)
theorem filter_groupLists_eq (P: ι → Finset ℕ) {M: ℕ} (S: ι → Finset (Fin M)) (n: ℕ) :
    (groupLists P S).filter (fun p => groupRep S p ⊆ divs (univ.biUnion P) n) =
      slotLists P S n := by
  ext p
  simp only [groupLists, slotLists, mem_filter]
  constructor
  · rintro ⟨⟨h₁, h₂⟩, h₃⟩
    refine ⟨h₁, fun g => ⟨h₂ g, fun i hi => ?_⟩⟩
    exact (mem_filter.1 (h₃ (mem_biUnion.2 ⟨g, mem_univ g, mem_image_of_mem _ hi⟩))).2
  · rintro ⟨h₁, h₂⟩
    refine ⟨⟨h₁, fun g => (h₂ g).1⟩, fun x hx => ?_⟩
    obtain ⟨g, -, hx⟩ := mem_biUnion.1 hx
    obtain ⟨i, hi, rfl⟩ := mem_image.1 hx
    exact mem_filter.2 ⟨groupRep_subset (p := p) (mem_filter.2 ⟨h₁, fun g => (h₂ g).1⟩)
      (mem_biUnion.2 ⟨g, mem_univ g, mem_image_of_mem _ hi⟩), (h₂ g).2 i hi⟩
theorem markedListWeight_eq_listForm {P: ι → Finset ℕ}
    (hP : ∀ g h, g ≠ h → Disjoint (P g) (P h)) (q₀ : ℝ) {M : ℕ} (S : ι → Finset (Fin M))
    (b : (ι → Fin M → ℕ) → ℂ) {w : ℕ → ℂ} (hw : ∀ p ∈ univ.biUnion P, w p = q₀) (n : ℕ) :
    markedListWeight P q₀ S b n =
      listForm (univ.biUnion P) (groupLists P S) (groupRep S) (groupCoeff P S b) w n := by
  set D := divs (univ.biUnion P) n
  have hD : #D = groupPrimeCount P n := card_divs_biUnion hP n
  have hterm : ∀ p ∈ slotLists P S n, groupCoeff P S b p * ∏ x ∈ D \ groupRep S p, w x =
      groupCoeff P S b p * (q₀ : ℂ) ^ (#D - ∑ g, #(S g)) := by
    intro p hp
    rw [← filter_groupLists_eq] at hp
    obtain ⟨hp₁, hp₂⟩ := mem_filter.1 hp
    rw [prod_congr rfl fun x hx => hw x (divs_subset _ n (sdiff_subset hx)), prod_const,
      card_sdiff_of_subset hp₂, card_groupRep hP hp₁]
  unfold listForm
  rw [← sum_filter, filter_groupLists_eq, sum_congr rfl hterm, ← sum_mul]
  unfold markedListWeight groupCoeff
  rw [← mul_sum]
  rcases (slotLists P S n).eq_empty_or_nonempty with he | ⟨p₀, hp₀⟩
  · simp [he]
  · have hp₀' := hp₀
    rw [← filter_groupLists_eq] at hp₀'
    obtain ⟨hp₁, hp₂⟩ := mem_filter.1 hp₀'
    have hle : ∑ g, #(S g) ≤ #D := by
      rw [← card_groupRep hP hp₁]
      exact card_le_card hp₂
    rw [hD] at hle ⊢
    have hz : ((groupPrimeCount P n : ℤ) - ∑ g, ((S g).card : ℤ)) =
        ((groupPrimeCount P n - ∑ g, #(S g) : ℕ) : ℤ) := by
      rw [Nat.cast_sub hle, Nat.cast_sum]
    rw [hz, zpow_natCast]
    push_cast
    ring
theorem sum_norm_groupCoeff_le {P: ι → Finset ℕ} {M m: ℕ} {S: ι → Finset (Fin M)}
    {b : (ι → Fin M → ℕ) → ℂ} {vlo : ℝ} (hvlo : 0 < vlo)
    (hV : ∀ g, vlo ≤ harmonicMass (P g)) (hS : ∀ g, #(S g) ≤ m + 1) (hb : ∀ p, ‖b p‖ ≤ 1)
    (hP : ∀ g h, g ≠ h → Disjoint (P g) (P h)) (n : ℕ) :
    (∑ p ∈ groupLists P S,
        if groupRep S p ⊆ divs (univ.biUnion P) n then ‖groupCoeff P S b p‖ else 0) ≤
      ((max 1 vlo⁻¹) ^ Fintype.card ι * 2 ^ #(divs (univ.biUnion P) n)) ^ (m + 1) := by
  set B := max 1 vlo⁻¹
  have hV0 : ∀ g, 0 < harmonicMass (P g) := fun g => hvlo.trans_le (hV g)
  rw [← sum_filter, filter_groupLists_eq]
  have h1 : ∀ p ∈ slotLists P S n, ‖groupCoeff P S b p‖ ≤
      ∏ g, (harmonicMass (P g))⁻¹ ^ #(S g) := by
    intro p _
    rw [groupCoeff, norm_mul, norm_prod]
    have : ∀ g, ‖((harmonicMass (P g))⁻¹ : ℂ) ^ #(S g)‖ = (harmonicMass (P g))⁻¹ ^ #(S g) :=
      fun g => by
        rw [norm_pow, norm_inv, Complex.norm_real, Real.norm_of_nonneg (hV0 g).le]
    simp only [this]
    calc _ ≤ (∏ g, (harmonicMass (P g))⁻¹ ^ #(S g)) * 1 :=
          mul_le_mul_of_nonneg_left (hb p)
            (prod_nonneg fun g _ => pow_nonneg (inv_nonneg.2 (hV0 g).le) _)
      _ = _ := mul_one _
  have h2 : #(slotLists P S n) ≤ ∏ g, primeCount (P g) n ^ #(S g) := by
    have hsub : slotLists P S n ⊆ Fintype.piFinset fun g => Fintype.piFinset fun i =>
        if i ∈ S g then (P g).filter (· ∣ n) else {1} := by
      intro p hp
      obtain ⟨hp₁, hp₂⟩ := mem_filter.1 hp
      refine Fintype.mem_piFinset.2 fun g => Fintype.mem_piFinset.2 fun i => ?_
      have := Fintype.mem_piFinset.1 (Fintype.mem_piFinset.1 hp₁ g) i
      split_ifs with hi
      · rw [ite_eq_left hi] at this
        exact mem_filter.2 ⟨this, (hp₂ g).2 i hi⟩
      · rwa [ite_eq_right hi] at this
    refine (card_le_card hsub).trans_eq ?_
    rw [Fintype.card_piFinset]
    refine prod_congr rfl fun g _ => ?_
    rw [Fintype.card_piFinset]
    have : ∀ i, #(if i ∈ S g then (P g).filter (· ∣ n) else {1}) =
        if i ∈ S g then primeCount (P g) n else 1 := by
      intro i
      split_ifs <;> rfl
    simp only [this]
    rw [Fintype.prod_ite_mem, prod_const]
  calc ∑ p ∈ slotLists P S n, ‖groupCoeff P S b p‖
      ≤ ∑ _p ∈ slotLists P S n, ∏ g, (harmonicMass (P g))⁻¹ ^ #(S g) := sum_le_sum h1
    _ = #(slotLists P S n) * ∏ g, (harmonicMass (P g))⁻¹ ^ #(S g) := by
        rw [sum_const, nsmul_eq_mul]
    _ ≤ (∏ g, (primeCount (P g) n : ℝ) ^ #(S g)) * ∏ g, (harmonicMass (P g))⁻¹ ^ #(S g) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast h2)
          (prod_nonneg fun g _ => pow_nonneg (inv_nonneg.2 (hV0 g).le) _)
    _ = ∏ g, ((primeCount (P g) n : ℝ) * (harmonicMass (P g))⁻¹) ^ #(S g) := by
        rw [← prod_mul_distrib]
        exact prod_congr rfl fun g _ => (mul_pow _ _ _).symm
    _ ≤ ∏ g, (B * 2 ^ primeCount (P g) n) ^ (m + 1) := by
        refine prod_le_prod₀ (fun g _ => pow_nonneg (mul_nonneg (Nat.cast_nonneg _)
          (inv_nonneg.2 (hV0 g).le)) _) fun g _ => ?_
        have hB1 : 1 ≤ B := le_max_left _ _
        have hω : (primeCount (P g) n : ℝ) ≤ 2 ^ primeCount (P g) n := by
          exact_mod_cast Nat.lt_two_pow_self.le
        have h21 : (1 : ℝ) ≤ 2 ^ primeCount (P g) n := one_le_pow₀ (by norm_num)
        have hinv : (harmonicMass (P g))⁻¹ ≤ B :=
          ((inv_le_inv₀ (hV0 g) hvlo).2 (hV g)).trans (le_max_right _ _)
        have hbase : (primeCount (P g) n : ℝ) * (harmonicMass (P g))⁻¹ ≤
            B * 2 ^ primeCount (P g) n := by
          rw [mul_comm]
          exact mul_le_mul hinv hω (Nat.cast_nonneg _) (by linarith)
        have hone : 1 ≤ B * 2 ^ primeCount (P g) n := by nlinarith
        calc ((primeCount (P g) n : ℝ) * (harmonicMass (P g))⁻¹) ^ #(S g)
            ≤ (B * 2 ^ primeCount (P g) n) ^ #(S g) :=
              pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg _) (inv_nonneg.2 (hV0 g).le)) hbase _
          _ ≤ (B * 2 ^ primeCount (P g) n) ^ (m + 1) := pow_le_pow_right₀ hone (hS g)
    _ = (B ^ Fintype.card ι * 2 ^ #(divs (univ.biUnion P) n)) ^ (m + 1) := by
        rw [prod_pow, prod_mul_distrib, prod_const, card_univ, prod_pow_eq_pow_sum,
          card_divs_biUnion hP]
theorem sum_norm_groupCoeff_div_le {P: ι → Finset ℕ} {M: ℕ} {S: ι → Finset (Fin M)}
    {b : (ι → Fin M → ℕ) → ℂ} (hV0 : ∀ g, 0 < harmonicMass (P g)) (hb : ∀ p, ‖b p‖ ≤ 1)
    (hP : ∀ g h, g ≠ h → Disjoint (P g) (P h)) :
    ∑ p ∈ groupLists P S, ‖groupCoeff P S b p‖ / ∏ x ∈ groupRep S p, (x : ℝ) ≤ 1 := by
  set f : ι → Fin M → ℕ → ℝ := fun g i y => if i ∈ S g then (harmonicMass (P g))⁻¹ / y else 1
  have hterm : ∀ p ∈ groupLists P S,
      ‖groupCoeff P S b p‖ / ∏ x ∈ groupRep S p, (x : ℝ) ≤ ∏ g, ∏ i, f g i (p g i) := by
    intro p hp
    have hprod : ∏ x ∈ groupRep S p, (x : ℝ) = ∏ g, ∏ i ∈ S g, (p g i : ℝ) := by
      rw [groupRep, prod_biUnion]
      · exact prod_congr rfl fun g _ => prod_image ((mem_filter.1 hp).2 g)
      · intro g _ h _ hgh
        refine disjoint_left.2 fun x hx hx' => ?_
        obtain ⟨i, hi, rfl⟩ := mem_image.1 hx
        obtain ⟨j, hj, hj'⟩ := mem_image.1 hx'
        exact disjoint_left.1 (hP g h hgh) (mem_of_mem_groupLists hp hi)
          (hj' ▸ mem_of_mem_groupLists hp hj)
    have hf : ∀ g, ∏ i, f g i (p g i) = ∏ i ∈ S g, (harmonicMass (P g))⁻¹ / (p g i : ℝ) :=
      fun g => Fintype.prod_ite_mem (S g) _
    simp only [hf]
    have hA : 0 ≤ ∏ g, (harmonicMass (P g))⁻¹ ^ #(S g) :=
      prod_nonneg fun g _ => pow_nonneg (inv_nonneg.2 (hV0 g).le) _
    have heq : (∏ g, (harmonicMass (P g))⁻¹ ^ #(S g)) / ∏ g, ∏ i ∈ S g, (p g i : ℝ) =
        ∏ g, ∏ i ∈ S g, (harmonicMass (P g))⁻¹ / (p g i : ℝ) := by
      rw [← prod_div_distrib]
      refine prod_congr rfl fun g _ => ?_
      rw [prod_div_distrib, prod_const]
    rw [hprod, ← heq, groupCoeff, norm_mul, norm_prod]
    have hnorm : ∀ g, ‖((harmonicMass (P g))⁻¹ : ℂ) ^ #(S g)‖ =
        (harmonicMass (P g))⁻¹ ^ #(S g) := fun g => by
      rw [norm_pow, norm_inv, Complex.norm_real, Real.norm_of_nonneg (hV0 g).le]
    simp only [hnorm]
    exact div_le_div_of_nonneg_right (mul_le_of_le_one_right hA (hb p))
      (prod_nonneg fun g _ => prod_nonneg fun i _ => Nat.cast_nonneg _)
  have hf0 : ∀ g i y, 0 ≤ f g i y := by
    intro g i y
    simp only [f]
    split_ifs
    · exact div_nonneg (inv_nonneg.2 (hV0 g).le) (Nat.cast_nonneg _)
    · exact zero_le_one
  refine (sum_le_sum hterm).trans ?_
  refine (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun p _ _ =>
    prod_nonneg fun g _ => prod_nonneg fun i _ => hf0 g i (p g i)).trans ?_
  have hpu := (prod_univ_sum (fun g => Fintype.piFinset fun i => if i ∈ S g then P g else {1})
    fun g (pg : Fin M → ℕ) => ∏ i, f g i (pg i)).symm
  beta_reduce at hpu
  rw [hpu]
  refine prod_le_one₀ (fun g _ => sum_nonneg fun pg _ =>
    prod_nonneg fun i _ => hf0 g i (pg i)) fun g _ => ?_
  have hpu' := (prod_univ_sum (fun i => if i ∈ S g then P g else {1})
    fun i (y : ℕ) => f g i y).symm
  rw [hpu']
  refine prod_le_one₀ (fun i _ => sum_nonneg fun y _ => hf0 g i y) fun i _ => ?_
  by_cases hi : i ∈ S g
  · simp only [f, ite_eq_left hi]
    rw [show ∑ y ∈ P g, (harmonicMass (P g))⁻¹ / (y : ℝ) =
        (harmonicMass (P g))⁻¹ * harmonicMass (P g) by
      rw [harmonicMass, mul_sum]
      exact sum_congr rfl fun y _ => by ring]
    exact inv_mul_le_one_of_le₀ le_rfl (hV0 g).le
  · simp only [f, ite_eq_right hi, sum_singleton, le_refl]
end Erdos408.TwoSided.DivModel
end

section
namespace Erdos408.TwoSided
open Filter
def DivisorModel (x q q₀: ℝ) {r: ℕ} (a: Fin r → ℝ) {ι: Type} [Fintype ι] [DecidableEq ι]
    (P : ι → Finset ℕ) {M : ℕ} (S : ι → Finset (Fin M)) (b : (ι → Fin M → ℕ) → ℂ)
    (C₈ CN : ℝ) (N : ℕ) (A : ℕ → ℂ) : Prop :=
  (∀ d, A d ≠ 0 → Squarefree d ∧ (d : ℝ) ≤ Real.exp (2 * Real.log x ^ (0.47 : ℝ)) ∧
      ∀ p ∈ d.primeFactors, p ∈ Finset.univ.biUnion P ∨ ∃ i, p ∈ band x (a i)) ∧
    ∑ d ∈ Finset.Icc 1 ⌊Real.exp (2 * Real.log x ^ (0.47 : ℝ))⌋₊, ‖A d‖ / d ≤
      Real.log x ^ C₈ ∧
    ∀ R : ℝ, 1 ≤ R →
      ∑ n ∈ Finset.Ioc ⌊R⌋₊ ⌊2 * R⌋₊,
          ‖(markedWeight Finset.univ q (fun i => band x (a i)) n : ℂ) *
              markedListWeight P q₀ S b n - ∑ d ∈ n.divisors, A d‖ ^ 2 ≤
        CN * R * Real.log x ^ (-(N : ℝ))
namespace DivModel
open Finset
theorem norm_ofReal_sub_one_le {t: ℝ} (ht: 0 < t) (ht₁: t < 1): ‖(t: ℂ) - 1‖ ≤ 1 := by
  rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
    abs_of_neg (by linarith)]
  linarith
theorem divisorModel_of_facts {x q q₀ vlo vhi: ℝ} (hq: 0 < q) (hq₁: q < 1) (hq₀: 0 < q₀)
    (hq₀₁ : q₀ < 1) (hvlo : 0 < vlo) {ι : Type} [Fintype ι] [DecidableEq ι]
    {P : ι → Finset ℕ} {r : ℕ} {a : Fin r → ℝ} {M : ℕ} {S : ι → Finset (Fin M)}
    {b : (ι → Fin M → ℕ) → ℂ} {m₀ : ℕ} (C₈ CNN : ℝ) (N h₀ : ℕ)
    (hL0 : 0 ≤ Real.log x) (hPd : ∀ g h, g ≠ h → Disjoint (P g) (P h))
    (hGd : ∀ i j, i ≠ j → Disjoint (band x (a i)) (band x (a j)))
    (hQd : Disjoint (univ.biUnion fun i => band x (a i)) (univ.biUnion P))
    (hprime : ∀ p ∈ (univ.biUnion fun i => band x (a i)) ∪ univ.biUnion P, p.Prime)
    (hsize : ∀ p ∈ (univ.biUnion fun i => band x (a i)) ∪ univ.biUnion P,
      (p : ℝ) ≤ Real.exp (Real.log x ^ (0.46 : ℝ)))
    (hVB : ∀ i, 1 / 2 ≤ harmonicMass (band x (a i)) ∧ harmonicMass (band x (a i)) ≤ 1)
    (hVP : ∀ g, vlo ≤ harmonicMass (P g) ∧ harmonicMass (P g) ≤ vhi)
    (hS : ∀ g, (S g).card ≤ m₀ + 1) (hb : ∀ p, ‖b p‖ ≤ 1)
    (hsupp : ((r + (m₀ + 1) * Fintype.card ι + h₀ : ℕ) : ℝ) * Real.log x ^ (0.46 : ℝ) ≤
      2 * Real.log x ^ (0.47 : ℝ))
    (hmass : Real.exp (r + Fintype.card ι * vhi) ≤ Real.log x ^ C₈)
    (hms : 2 * (2 ^ r * (max 1 vlo⁻¹) ^ ((m₀ + 1) * Fintype.card ι)) ^ 2 *
        Real.exp ((4 ^ (m₀ + 3) - 1) * (r + Fintype.card ι * vhi)) / 4 ^ h₀ ≤
      CNN * Real.log x ^ (-(N : ℝ))) :
    ∃ A : ℕ → ℂ, DivisorModel x q q₀ a P S b C₈ CNN N A := by
  set G : Fin r → Finset ℕ := fun i => band x (a i) with hG
  set QB := univ.biUnion G with hQB
  set QP := univ.biUnion P with hQP
  set Q := QB ∪ QP with hQ
  set w : ℕ → ℂ := fun p => if p ∈ QB then (q : ℂ) else q₀ with hw
  set J := Fintype.piFinset G ×ˢ groupLists P S with hJ
  set R : (Fin r → ℕ) × (ι → Fin M → ℕ) → Finset ℕ :=
    fun j => univ.image j.1 ∪ groupRep S j.2 with hR
  set c : (Fin r → ℕ) × (ι → Fin M → ℕ) → ℂ :=
    fun j => bandCoeff G * groupCoeff P S b j.2 with hc
  set B := max 1 vlo⁻¹ with hB
  set L := Real.log x with hL
  have hRB : ∀ β ∈ Fintype.piFinset G, univ.image β ⊆ QB := fun β hβ =>
    image_subset_biUnion hβ
  have hRP : ∀ p ∈ groupLists P S, groupRep S p ⊆ QP := fun p hp => groupRep_subset hp
  have hRQ : ∀ j ∈ J, R j ⊆ Q := by
    intro j hj
    obtain ⟨h₁, h₂⟩ := mem_product.1 hj
    exact union_subset_union (hRB _ h₁) (hRP _ h₂)
  have hwB : ∀ p ∈ QB, w p = q := fun p hp => by simp [hw, hp]
  have hwP : ∀ p ∈ QP, w p = q₀ := fun p hp => by
    simp [hw, disjoint_right.1 hQd hp]
  have hw1 : ∀ p ∈ Q, ‖w p - 1‖ ≤ 1 := by
    intro p _
    by_cases hp : p ∈ QB
    · rw [hwB p hp]; exact norm_ofReal_sub_one_le hq hq₁
    · simp only [hw, hp, ite_false]; exact norm_ofReal_sub_one_le hq₀ hq₀₁
  have hH : ∀ n, (markedWeight univ q (fun i => band x (a i)) n : ℂ) *
      markedListWeight P q₀ S b n = listForm Q J R c w n := by
    intro n
    rw [markedWeight_eq_listForm hGd q hwB, markedListWeight_eq_listForm hPd q₀ S b hwP,
      listForm_mul hQd hRB hRP]
  have hsumQ : ∑ p ∈ Q, (1 : ℝ) / p ≤ r + Fintype.card ι * vhi := by
    rw [sum_union hQd, sum_biUnion fun i _ j _ hij => hGd i j hij,
      sum_biUnion fun g _ h _ hgh => hPd g h hgh]
    have h₁ : ∑ i, ∑ p ∈ G i, (1 : ℝ) / p ≤ r := by
      calc _ ≤ ∑ _i : Fin r, (1 : ℝ) := sum_le_sum fun i _ => (hVB i).2
        _ = r := by simp
    have h₂ : ∑ g, ∑ p ∈ P g, (1 : ℝ) / p ≤ Fintype.card ι * vhi := by
      calc _ ≤ ∑ _g : ι, vhi := sum_le_sum fun g _ => (hVP g).2
        _ = _ := by simp
    linarith
  refine ⟨truncModel Q J R c w h₀, ?_, ?_, ?_⟩
  ·
    intro d hd
    obtain ⟨j, hj, U, hU, hUh, rfl⟩ := exists_of_truncModel_ne_zero hd
    have hsub : R j ∪ U ⊆ Q := union_subset (hRQ j hj) (hU.trans sdiff_subset)
    have hpr : ∀ p ∈ R j ∪ U, p.Prime := fun p hp => hprime p (hsub hp)
    obtain ⟨h₁, h₂⟩ := mem_product.1 hj
    refine ⟨?_, ?_, ?_⟩
    · refine Finset.squarefree_prod_of_pairwise_isCoprime ?_ fun p hp => (hpr p hp).squarefree
      intro p hp p' hp' hne
      exact Nat.coprime_iff_isRelPrime.1 ((Nat.coprime_primes (hpr p hp) (hpr p' hp')).2 hne)
    ·
      have hcard : #(R j ∪ U) ≤ r + (m₀ + 1) * Fintype.card ι + h₀ := by
        have hR₁ : #(univ.image j.1) ≤ r := (card_image_le).trans (by simp)
        have hR₂ : #(groupRep S j.2) ≤ (m₀ + 1) * Fintype.card ι := by
          rw [card_groupRep hPd h₂]
          calc ∑ g, #(S g) ≤ ∑ _g : ι, (m₀ + 1) := sum_le_sum fun g _ => hS g
            _ = _ := by rw [sum_const, card_univ, smul_eq_mul, mul_comm]
        calc #(R j ∪ U) ≤ #(R j) + #U := card_union_le _ _
          _ ≤ #(univ.image j.1) + #(groupRep S j.2) + #U := by
              gcongr
              exact card_union_le _ _
          _ ≤ _ := by omega
      have hL46 : 0 ≤ L ^ (0.46 : ℝ) := Real.rpow_nonneg hL0 _
      have hprod : ((∏ p ∈ R j ∪ U, p : ℕ) : ℝ) ≤
          Real.exp (L ^ (0.46 : ℝ)) ^ #(R j ∪ U) := by
        rw [Nat.cast_prod, ← prod_const]
        exact prod_le_prod₀ (fun p _ => Nat.cast_nonneg _) fun p hp => hsize p (hsub hp)
      refine hprod.trans ?_
      rw [← Real.exp_nat_mul]
      refine Real.exp_le_exp.2 ((mul_le_mul_of_nonneg_right ?_ hL46).trans hsupp)
      exact_mod_cast hcard
    · intro p hp
      rw [Nat.primeFactors_prod hpr] at hp
      rcases mem_union.1 (hsub hp) with h | h
      · obtain ⟨i, -, hi⟩ := mem_biUnion.1 h
        exact Or.inr ⟨i, hi⟩
      · exact Or.inl h
  ·
    refine (sum_norm_truncModel_div_le J R c hw1 h₀ _).trans ?_
    have hm : ∑ j ∈ J, ‖c j‖ / ∏ p ∈ R j, (p : ℝ) ≤ 1 := by
      rw [show (∑ j ∈ J, ‖c j‖ / ∏ p ∈ R j, (p : ℝ)) = _ from
        sum_norm_div_mul hQd hRB hRP (fun _ => bandCoeff G) (groupCoeff P S b)]
      exact (mul_le_mul (sum_norm_bandCoeff_div_le hGd)
        (sum_norm_groupCoeff_div_le (fun g => hvlo.trans_le (hVP g).1) hb hPd)
        (sum_nonneg fun _ _ => by positivity) zero_le_one).trans_eq (one_mul 1)
    calc (∑ j ∈ J, ‖c j‖ / ∏ p ∈ R j, (p : ℝ)) * ∏ p ∈ Q, (1 + 1 / (p : ℝ))
        ≤ 1 * ∏ p ∈ Q, (1 + 1 / (p : ℝ)) :=
          mul_le_mul_of_nonneg_right hm (prod_nonneg fun _ _ => by positivity)
      _ ≤ Real.exp (1 * ∑ p ∈ Q, (1 : ℝ) / p) := by
          rw [one_mul]
          exact prod_one_add_div_le_exp Q zero_le_one
      _ ≤ Real.exp (r + Fintype.card ι * vhi) := Real.exp_le_exp.2 (by linarith)
      _ ≤ L ^ C₈ := hmass
  ·
    intro R₀ hR₀
    set Cx : ℝ := 2 ^ r * B ^ ((m₀ + 1) * Fintype.card ι) with hCx
    have hB1 : 1 ≤ B := le_max_left _ _
    have hCx0 : 0 ≤ Cx := by positivity
    have hpt : ∀ n ∈ Ioc ⌊R₀⌋₊ ⌊2 * R₀⌋₊,
        ‖(markedWeight univ q (fun i => band x (a i)) n : ℂ) * markedListWeight P q₀ S b n -
            ∑ d ∈ n.divisors, truncModel Q J R c w h₀ d‖ ^ 2 ≤
          Cx ^ 2 / 4 ^ h₀ * ((4 : ℝ) ^ (m₀ + 3)) ^ #(divs Q n) := by
      intro n hn
      have hn0 : n ≠ 0 := by
        have := (mem_Ioc.1 hn).1
        omega
      rw [hH n]
      have h1 := norm_listForm_sub_le (hR := hRQ) (fun p hp => hprime p hp) c hw1 h₀ hn0
      rw [show (∑ j ∈ J, if R j ⊆ divs Q n then ‖c j‖ else 0) = _ from
        sum_norm_mul hQd hRB hRP (fun _ => bandCoeff G) (groupCoeff P S b) n] at h1
      have hB' := sum_norm_bandCoeff_le hGd (fun i => (hVB i).1) n
      have hP' := sum_norm_groupCoeff_le hvlo (fun g => (hVP g).1) hS hb hPd n
      rw [Fintype.card_fin] at hB'
      have hcardD : #(divs Q n) = #(divs QB n) + #(divs QP n) := by
        rw [hQ, divs_union, card_union_of_disjoint (disjoint_of_subset_left (divs_subset _ n)
          (disjoint_of_subset_right (divs_subset _ n) hQd))]
      set u := #(divs QB n)
      set v := #(divs QP n)
      have hS0 : 0 ≤ ∑ j ∈ groupLists P S,
          (if groupRep S j ⊆ divs QP n then ‖groupCoeff P S b j‖ else 0) :=
        sum_nonneg fun _ _ => by positivity
      have hSB0 : 0 ≤ ∑ β ∈ Fintype.piFinset G,
          (if univ.image β ⊆ divs QB n then ‖bandCoeff G‖ else 0) :=
        sum_nonneg fun _ _ => by positivity
      have hkey₁ : ∀ t : ℝ, t ^ r * t ^ u * (B ^ Fintype.card ι * t ^ v) ^ (m₀ + 1) *
          (t ^ 2) ^ (u + v) = t ^ r * B ^ ((m₀ + 1) * Fintype.card ι) *
            (t ^ u * t ^ (v * (m₀ + 1)) * t ^ (2 * (u + v))) := fun t => by ring
      have hkey₂ : ∀ t : ℝ, t ^ r * B ^ ((m₀ + 1) * Fintype.card ι) *
          (t ^ (u * (m₀ + 1)) * t ^ (v * (m₀ + 1)) * t ^ (2 * (u + v))) =
            (t ^ r * B ^ ((m₀ + 1) * Fintype.card ι)) * (t ^ (m₀ + 3)) ^ (u + v) :=
        fun t => by ring
      have h4 : (4 : ℝ) = 2 ^ 2 := by norm_num
      have hu : (2 : ℝ) ^ u ≤ 2 ^ (u * (m₀ + 1)) :=
        pow_le_pow_right₀ (by norm_num) (Nat.le_mul_of_pos_right _ (by omega))
      have hE : ‖listForm Q J R c w n - ∑ d ∈ n.divisors, truncModel Q J R c w h₀ d‖ ≤
          Cx * ((2 : ℝ) ^ (m₀ + 3)) ^ (u + v) / 2 ^ h₀ := by
        refine h1.trans ?_
        rw [hcardD, mul_div_assoc', div_le_div_iff_of_pos_right (by positivity)]
        calc _ ≤ (2 ^ r * 2 ^ u) * (B ^ Fintype.card ι * 2 ^ v) ^ (m₀ + 1) *
              (4 : ℝ) ^ (u + v) :=
            mul_le_mul_of_nonneg_right (mul_le_mul hB' hP' hS0 (by positivity))
              (by positivity)
          _ = 2 ^ r * B ^ ((m₀ + 1) * Fintype.card ι) *
              (2 ^ u * 2 ^ (v * (m₀ + 1)) * 2 ^ (2 * (u + v))) := by
            rw [h4, ← hkey₁ 2]
          _ ≤ 2 ^ r * B ^ ((m₀ + 1) * Fintype.card ι) *
              (2 ^ (u * (m₀ + 1)) * 2 ^ (v * (m₀ + 1)) * 2 ^ (2 * (u + v))) := by
            gcongr
          _ = Cx * ((2 : ℝ) ^ (m₀ + 3)) ^ (u + v) := hkey₂ 2
      rw [hcardD]
      calc _ ≤ (Cx * ((2 : ℝ) ^ (m₀ + 3)) ^ (u + v) / 2 ^ h₀) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) hE 2
        _ = Cx ^ 2 / 4 ^ h₀ * ((4 : ℝ) ^ (m₀ + 3)) ^ (u + v) := by
            have hsq : ∀ t : ℝ, (Cx * (t ^ (m₀ + 3)) ^ (u + v) / t ^ h₀) ^ 2 =
                Cx ^ 2 / (t ^ 2) ^ h₀ * ((t ^ 2) ^ (m₀ + 3)) ^ (u + v) := fun t => by ring
            rw [hsq 2, ← h4]
    have hz : (1 : ℝ) ≤ 4 ^ (m₀ + 3) := one_le_pow₀ (by norm_num)
    have hR2 : 0 ≤ 2 * R₀ := by linarith
    calc ∑ n ∈ Ioc ⌊R₀⌋₊ ⌊2 * R₀⌋₊,
          ‖(markedWeight univ q (fun i => band x (a i)) n : ℂ) * markedListWeight P q₀ S b n -
            ∑ d ∈ n.divisors, truncModel Q J R c w h₀ d‖ ^ 2
        ≤ ∑ n ∈ Ioc ⌊R₀⌋₊ ⌊2 * R₀⌋₊, Cx ^ 2 / 4 ^ h₀ * ((4 : ℝ) ^ (m₀ + 3)) ^ #(divs Q n) :=
          sum_le_sum hpt
      _ ≤ ∑ n ∈ Ioc 0 ⌊2 * R₀⌋₊, Cx ^ 2 / 4 ^ h₀ * ((4 : ℝ) ^ (m₀ + 3)) ^ #(divs Q n) :=
          sum_le_sum_of_subset_of_nonneg (Ioc_subset_Ioc_left (Nat.zero_le _))
            fun _ _ _ => by positivity
      _ = Cx ^ 2 / 4 ^ h₀ * ∑ n ∈ Ioc 0 ⌊2 * R₀⌋₊, ((4 : ℝ) ^ (m₀ + 3)) ^ #(divs Q n) := by
          rw [mul_sum]
      _ ≤ Cx ^ 2 / 4 ^ h₀ * (⌊2 * R₀⌋₊ * ∏ p ∈ Q, (1 + (4 ^ (m₀ + 3) - 1) / (p : ℝ))) :=
          mul_le_mul_of_nonneg_left (sum_pow_card_divs_le (fun p hp => hprime p hp) hz _)
            (by positivity)
      _ ≤ Cx ^ 2 / 4 ^ h₀ *
            (2 * R₀ * Real.exp ((4 ^ (m₀ + 3) - 1) * (r + Fintype.card ι * vhi))) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul (Nat.floor_le hR2) ?_
            (prod_nonneg fun p _ => by positivity) hR2) (by positivity)
          refine (prod_one_add_div_le_exp Q (by linarith)).trans (Real.exp_le_exp.2 ?_)
          exact mul_le_mul_of_nonneg_left hsumQ (by linarith)
      _ = R₀ * (2 * Cx ^ 2 * Real.exp ((4 ^ (m₀ + 3) - 1) * (r + Fintype.card ι * vhi)) /
            4 ^ h₀) := by ring
      _ ≤ R₀ * (CNN * L ^ (-(N : ℝ))) :=
          mul_le_mul_of_nonneg_left hms (by linarith)
      _ = CNN * R₀ * L ^ (-(N : ℝ)) := by ring
end DivModel
end Erdos408.TwoSided
end

-- Adapted for Erdős problem 408 from Plasma AI and the authors credited in P408.lean. Distributed under the Apache License, Version 2.0.
