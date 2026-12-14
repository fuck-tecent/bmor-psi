import Conjectures.Goldbach.AnfMinpIsolatedLoggapTernaryOpen.ConcentrationCore
import Conjectures.Goldbach.AnfMinpIsolatedLoggapTernaryOpen.FirstMomentsAtScale
import Conjectures.Goldbach.AnfMinpIsolatedLoggapTernaryOpen.SecondMomentScale

namespace Goldbach.IsolatedLoggap

open Finset Filter
open scoped BigOperators Classical

def anchorSurvives (P₁ P₂ : Finset ℕ) (a₁ : ResidueChoices P₁) (a₂ : ResidueChoices P₂)
    (n : ℤ) : Prop := survives P₁ a₁ n ∧ survives P₂ a₂ n

noncomputable def anchorMass (P₁ P₂ Q : Finset ℕ) (J : ℕ)
    (a₁ : ResidueChoices P₁) (a₂ : ResidueChoices P₂) (n : ℤ) : ℝ :=
  ∑ h ∈ Icc 1 J, ∑ q ∈ Q, anchoredWeight P₁ P₂ a₁ a₂ q n J h

noncomputable def anchorCenter (P₂ Q : Finset ℕ) (J : ℕ) : ℝ :=
  (J : ℝ) * Q.card / sieveDensity P₂

noncomputable def anchorPopulation (P₁ P₂ : Finset ℕ) (N : Finset ℤ) : ℝ :=
  (N.card : ℝ) * sieveDensity P₁ * sieveDensity P₂

noncomputable def badAnchors (P₁ P₂ Q : Finset ℕ) (N : Finset ℤ) (J : ℕ) (t : ℝ)
    (a₁ : ResidueChoices P₁) (a₂ : ResidueChoices P₂) : Finset ℤ :=
  badDeviations N (anchorSurvives P₁ P₂) (anchorMass P₁ P₂ Q J) (anchorCenter P₂ Q J) t a₁ a₂

@[simp] theorem mem_badAnchors {P₁ P₂ Q : Finset ℕ} {N : Finset ℤ} {J : ℕ} {t : ℝ}
    {a₁ : ResidueChoices P₁} {a₂ : ResidueChoices P₂} {n : ℤ} :
    n ∈ badAnchors P₁ P₂ Q N J t a₁ a₂ ↔
      n ∈ N ∧ anchorSurvives P₁ P₂ a₁ a₂ n ∧
        t < |anchorMass P₁ P₂ Q J a₁ a₂ n - anchorCenter P₂ Q J| :=
  mem_badDeviations

theorem anchorMass_eq_sum_steps (P₁ P₂ Q : Finset ℕ) (J : ℕ)
    (a₁ : ResidueChoices P₁) (a₂ : ResidueChoices P₂) (n : ℤ) :
    anchorMass P₁ P₂ Q J a₁ a₂ n =
      ∑ q ∈ Q, ∑ h ∈ Icc 1 J, anchoredWeight P₁ P₂ a₁ a₂ q n J h := by
  exact sum_comm

theorem anchoredWeight_nonneg (P₁ P₂ : Finset ℕ)
    (a₁ : ResidueChoices P₁) (a₂ : ResidueChoices P₂) (q : ℕ) (n : ℤ) (J h : ℕ)
    (hP₂ : ∀ p ∈ P₂, p.Prime) : 0 ≤ anchoredWeight P₁ P₂ a₁ a₂ q n J h := by
  unfold anchoredWeight
  split_ifs
  · have hσ := sieveDensity_pos_le_one P₂ hP₂
    exact (weight_bounds P₂ a₂ _
      ((card_le_card (filter_subset _ _)).trans (progression_card_le q _ J)) hσ.1 hσ.2).1
  · exact le_rfl

theorem anchorMass_nonneg (P₁ P₂ Q : Finset ℕ) (J : ℕ)
    (a₁ : ResidueChoices P₁) (a₂ : ResidueChoices P₂) (n : ℤ)
    (hP₂ : ∀ p ∈ P₂, p.Prime) : 0 ≤ anchorMass P₁ P₂ Q J a₁ a₂ n :=
  sum_nonneg fun h _ => sum_nonneg fun q _ => anchoredWeight_nonneg P₁ P₂ a₁ a₂ q n J h hP₂

theorem anchorMass_eq_zero_of_not_survives (P₁ P₂ Q : Finset ℕ) (J : ℕ)
    (a₁ : ResidueChoices P₁) (a₂ : ResidueChoices P₂) (n : ℤ)
    (hn : ¬ anchorSurvives P₁ P₂ a₁ a₂ n) : anchorMass P₁ P₂ Q J a₁ a₂ n = 0 := by
  change ¬ (survives P₁ a₁ n ∧ survives P₂ a₂ n) at hn
  simp [anchorMass, anchoredWeight, hn]


theorem mean₂_anchor_population (P₁ P₂ : Finset ℕ) (N : Finset ℤ)
    [∀ p : P₁, NeZero (p : ℕ)] [∀ p : P₂, NeZero (p : ℕ)]
    (hP₁ : ∀ p ∈ P₁, p.Prime) (hP₂ : ∀ p ∈ P₂, p.Prime) :
    mean₂ (fun a₁ a₂ => ∑ n ∈ N, if anchorSurvives P₁ P₂ a₁ a₂ n then (1 : ℝ) else 0) =
      anchorPopulation P₁ P₂ N := by
  have hpoint (n : ℤ) (a₁ : ResidueChoices P₁) (a₂ : ResidueChoices P₂) :
      (if anchorSurvives P₁ P₂ a₁ a₂ n then (1 : ℝ) else 0) =
        (if survives P₁ a₁ n then 1 else 0) * (if survives P₂ a₂ n then 1 else 0) := by
    by_cases h₁ : survives P₁ a₁ n <;> by_cases h₂ : survives P₂ a₂ n <;>
      simp [anchorSurvives,h₁,h₂]
  have hmean (n : ℤ) (a₁ : ResidueChoices P₁) :
      mean (fun a₂ => if anchorSurvives P₁ P₂ a₁ a₂ n then (1 : ℝ) else 0) =
        sieveDensity P₂ * (if survives P₁ a₁ n then 1 else 0) := by
    simp_rw [hpoint, mean_mul, mean_survival P₂ hP₂]
    exact mul_comm _ _
  simp_rw [mean₂, mean_sum, hmean, mean_mul, mean_survival P₁ hP₁]
  simp [anchorPopulation, nsmul_eq_mul]
  ring

theorem crossStepMoment_eq_mean₂_anchorMass_sq (P₁ P₂ : Finset ℕ)
    [∀ p : P₁, NeZero (p : ℕ)] [∀ p : P₂, NeZero (p : ℕ)]
    (N : Finset ℤ) (Q : Finset ℕ) (J : ℕ) :
    crossStepMoment P₁ P₂ N Q J = mean₂ (fun a₁ a₂ => ∑ n ∈ N, (anchorMass P₁ P₂ Q J a₁ a₂ n)^2) := by
  unfold crossStepMoment mean₂
  congr 1
  funext a₁
  congr 1
  funext a₂
  simp only [sum_product]
  simp_rw [anchorMass, pow_two, sum_mul, mul_sum]
  rw [sum_comm (s := N) (t := Icc 1 J)]
  apply sum_congr rfl
  intro h₁ _
  simp_rw [sum_comm (s := Q) (t := Icc 1 J)]
  rw [sum_comm (s := N) (t := Icc 1 J)]

private theorem mean₂_anchorMass_lower (P₁ P₂ Q : Finset ℕ) (N : Finset ℤ) (J : ℕ)
    [∀ p : P₁, NeZero (p : ℕ)] [∀ p : P₂, NeZero (p : ℕ)] {e₁ : ℝ}
    (hσ : 0 < sieveDensity P₂)
    (hfirst : ∀ h ∈ Icc 1 J,
      |mean₂ (fun a₁ a₂ => ∑ n ∈ N, ∑ q ∈ Q, anchoredWeight P₁ P₂ a₁ a₂ q n J h) -
        (N.card : ℝ) * Q.card * sieveDensity P₁| ≤ e₁ * sieveDensity P₁ * N.card * Q.card) :
    anchorCenter P₂ Q J * anchorPopulation P₁ P₂ N -
        e₁ * (anchorCenter P₂ Q J * anchorPopulation P₁ P₂ N) ≤
      mean₂ (fun a₁ a₂ => ∑ n ∈ N, anchorMass P₁ P₂ Q J a₁ a₂ n) := by
  have hsum (a₁ : ResidueChoices P₁) (a₂ : ResidueChoices P₂) :
      (∑ n ∈ N, anchorMass P₁ P₂ Q J a₁ a₂ n) =
        ∑ h ∈ Icc 1 J, ∑ n ∈ N, ∑ q ∈ Q, anchoredWeight P₁ P₂ a₁ a₂ q n J h := by
    exact sum_comm
  have hlinear : mean₂ (fun a₁ a₂ => ∑ n ∈ N, anchorMass P₁ P₂ Q J a₁ a₂ n) =
      ∑ h ∈ Icc 1 J, mean₂ (fun a₁ a₂ => ∑ n ∈ N, ∑ q ∈ Q, anchoredWeight P₁ P₂ a₁ a₂ q n J h) := by
    simp_rw [mean₂, hsum, mean_sum]
  rw [hlinear]
  calc
    _ = ∑ _h ∈ Icc 1 J,
        ((N.card : ℝ) * Q.card * sieveDensity P₁ - e₁ * sieveDensity P₁ * N.card * Q.card) := by
      simp [anchorCenter, anchorPopulation, nsmul_eq_mul]
      field_simp [hσ.ne']
    _ ≤ _ := sum_le_sum fun h hh => by linarith only [(abs_le.mp (hfirst h hh)).1]



theorem mean₂_anchorMass_centered_sq_le (P₁ P₂ Q : Finset ℕ) (N : Finset ℤ) (J : ℕ)
    [∀ p : P₁, NeZero (p : ℕ)] [∀ p : P₂, NeZero (p : ℕ)] {e₁ e₂ : ℝ}
    (hP₁ : ∀ p ∈ P₁, p.Prime) (hP₂ : ∀ p ∈ P₂, p.Prime)
    (hfirst : ∀ h ∈ Icc 1 J,
      |mean₂ (fun a₁ a₂ => ∑ n ∈ N, ∑ q ∈ Q, anchoredWeight P₁ P₂ a₁ a₂ q n J h) -
        (N.card : ℝ) * Q.card * sieveDensity P₁| ≤ e₁ * sieveDensity P₁ * N.card * Q.card)
    (hsecond : |crossStepMoment P₁ P₂ N Q J -
      (J : ℝ)^2 * (sieveDensity P₁ / sieveDensity P₂) * N.card * (Q.card : ℝ)^2| ≤
        e₂ * ((J : ℝ)^2 * (sieveDensity P₁ / sieveDensity P₂) * N.card * (Q.card : ℝ)^2)) :
    let c := anchorCenter P₂ Q J
    let d := anchorPopulation P₁ P₂ N
    mean₂ (fun a₁ a₂ => ∑ n ∈ N,
      if anchorSurvives P₁ P₂ a₁ a₂ n then (anchorMass P₁ P₂ Q J a₁ a₂ n - c)^2 else 0) ≤
      (2 * e₁ + e₂) * (c^2 * d) := by
  have hσ := (sieveDensity_pos_le_one P₂ hP₂).1
  have hc : 0 ≤ anchorCenter P₂ Q J := by unfold anchorCenter; positivity
  refine mean₂_centered_sq_le N (anchorSurvives P₁ P₂) (anchorMass P₁ P₂ Q J) hc
    (fun a₁ a₂ n _ => anchorMass_eq_zero_of_not_survives P₁ P₂ Q J a₁ a₂ n)
    (mean₂_anchor_population P₁ P₂ N hP₁ hP₂)
    (mean₂_anchorMass_lower P₁ P₂ Q N J hσ hfirst) ?_
  rw [← crossStepMoment_eq_mean₂_anchorMass_sq]
  have he : (anchorCenter P₂ Q J)^2 * anchorPopulation P₁ P₂ N =
      (J : ℝ)^2 * (sieveDensity P₁ / sieveDensity P₂) * N.card * (Q.card : ℝ)^2 := by
    unfold anchorCenter anchorPopulation
    field_simp [hσ.ne']
  rw [he]
  linarith only [(abs_le.mp hsecond).2]

private theorem anchor_count_at_exponent (P₁ P₂ Q : Finset ℕ) (N : Finset ℤ) (J : ℕ)
    [∀ p : P₁, NeZero (p : ℕ)] [∀ p : P₂, NeZero (p : ℕ)] {C H M ε : ℝ}
    (hP₁ : ∀ p ∈ P₁, p.Prime) (hP₂ : ∀ p ∈ P₂, p.Prime) (hC : 0 ≤ C) (hH : 0 < H)
    (hV : mean₂ (fun a₁ a₂ => ∑ n ∈ N, if anchorSurvives P₁ P₂ a₁ a₂ n then
      (anchorMass P₁ P₂ Q J a₁ a₂ n - anchorCenter P₂ Q J)^2 else 0) ≤
        C * (H^2/H^M) * ((anchorCenter P₂ Q J)^2 * anchorPopulation P₁ P₂ N)) :
    mean₂ (fun a₁ a₂ => ((badAnchors P₁ P₂ Q N J (anchorCenter P₂ Q J / H^(1+ε)) a₁ a₂).card : ℝ)) ≤
      C * H^(4+2*ε-M) * anchorPopulation P₁ P₂ N := by
  let c := anchorCenter P₂ Q J
  let d := anchorPopulation P₁ P₂ N
  have hσ := (sieveDensity_pos_le_one P₂ hP₂).1
  have hHε : 0 < H^(1+ε) := Real.rpow_pos_of_pos hH _
  have hc : 0 ≤ c := by dsimp [c,anchorCenter]; positivity
  have hd : 0 ≤ d := by
    have hσ₁ := (sieveDensity_pos_le_one P₁ hP₁).1
    dsimp [d,anchorPopulation]
    positivity
  rcases hc.eq_or_lt with hc₀ | hc₀
  · have hprod : (J : ℝ) * Q.card = 0 := by
      apply (div_eq_zero_iff.mp hc₀.symm).resolve_right hσ.ne'
    have he (a₁ : ResidueChoices P₁) (a₂ : ResidueChoices P₂) :
        badAnchors P₁ P₂ Q N J (c / H^(1+ε)) a₁ a₂ = ∅ := by
      rcases mul_eq_zero.mp hprod with hJ | hQ
      · have hJ' : J = 0 := by exact_mod_cast hJ
        simp [hJ',badAnchors,badDeviations,anchorMass,anchorCenter,c]
      · have hQ' : Q = ∅ := Finset.card_eq_zero.mp (by exact_mod_cast hQ)
        simp [hQ',badAnchors,badDeviations,anchorMass,anchorCenter,c]
    change mean₂ (fun a₁ a₂ => ((badAnchors P₁ P₂ Q N J (c / H^(1+ε)) a₁ a₂).card : ℝ)) ≤ _
    simp only [he,card_empty,Nat.cast_zero,mean₂_const]
    positivity
  · calc
      _ ≤ C * (H^2/H^M) * (c^2*d) / (c/H^(1+ε))^2 :=
        mean₂_bad_count_le N (anchorSurvives P₁ P₂) (anchorMass P₁ P₂ Q J) (div_pos hc₀ hHε) hV
      _ = C * ((H^2/H^M) * (H^(1+ε))^2) * d := by
        rw [div_pow]
        field_simp [hc₀.ne',hHε.ne']
      _ = _ := by
        rw [← Real.rpow_two, ← Real.rpow_sub hH, ← Real.rpow_two, ← Real.rpow_mul hH.le,
          ← Real.rpow_add hH]
        congr 3
        ring

set_option maxHeartbeats 400000 in



theorem eventually_gabdullin_anchor_concentration {ξ M K : ℝ}
    (hξ : 1 < ξ) (hM : 2 < M) (hK : 0 < K) :
    ∃ C H₀ : ℝ, 0 < C ∧ 2 ≤ H₀ ∧ ∀ᶠ x : ℝ in atTop,
      ∀ (y H : ℝ) (P₁ P₂ : Finset ℕ) (N : Finset ℤ) (i : ℕ)
        [∀ p : P₁, NeZero (p : ℕ)] [∀ p : P₂, NeZero (p : ℕ)],
        x ≤ y → y ≤ x^2 → H₀ ≤ H → H^2*Real.log (Real.log x)^2 ≤ Real.log x →
        (i = 1 ∨ i = 3) → (∀ p ∈ P₁, p.Prime) →
        (∀ p ∈ P₂, p.Prime ∧ ⌊H^M⌋₊ < p ∧ p ≤ ⌊(y/H)/ξ⌋₊) →
        let Q := primeClass 4 i ⌊(y/H)/ξ⌋₊ ⌊y/H⌋₊
        let J := ⌊K*H⌋₊
        let c := anchorCenter P₂ Q J
        let d := anchorPopulation P₁ P₂ N
        (mean₂ (fun a₁ a₂ => ∑ n ∈ N, if anchorSurvives P₁ P₂ a₁ a₂ n then
          (anchorMass P₁ P₂ Q J a₁ a₂ n - c)^2 else 0) ≤ C*(H^2/H^M)*(c^2*d)) ∧
        ∀ ε : ℝ, let t := c / H^(1+ε)
          (mean₂ (fun a₁ a₂ => ((badAnchors P₁ P₂ Q N J t a₁ a₂).card : ℝ)) ≤
            C * H^(4+2*ε-M) * d) ∧
          (0 < d → mean₂ (fun a₁ a₂ => if d/H^(1+ε) < ((badAnchors P₁ P₂ Q N J t a₁ a₂).card : ℝ)
            then (1 : ℝ) else 0) ≤ C * H^(5+3*ε-M)) := by
  obtain ⟨H₁,hH₁,hfirst⟩ := eventually_gabdullin_first_moments hξ hM (show (0:ℝ) < 1 by norm_num) hK
  obtain ⟨C,H₂,hC,hH₂,hsecond⟩ := eventually_gabdullin_second_moments hξ hM hK
  let D := 8*K^2+C
  have hD : 0 < D := by dsimp [D]; positivity
  refine ⟨D,max H₁ H₂,hD,hH₁.trans (le_max_left _ _),?_⟩
  filter_upwards [hfirst,hsecond] with x hfirst hsecond
  intro y H P₁ P₂ N i _ _ hxy hy hH hcap hi hP₁ hP₂
  dsimp only
  let Q := primeClass 4 i ⌊(y/H)/ξ⌋₊ ⌊y/H⌋₊
  let J := ⌊K*H⌋₊
  let c := anchorCenter P₂ Q J
  let d := anchorPopulation P₁ P₂ N
  have h₁ : H₁ ≤ H := (le_max_left _ _).trans hH
  have h₂ : H₂ ≤ H := (le_max_right _ _).trans hH
  have hH0 : 0 < H := by linarith [hH₁.trans h₁]
  have hprime₂ (p : ℕ) (hp : p ∈ P₂) : p.Prime := (hP₂ p hp).1
  have hm₁ := (hfirst y H P₁ P₂ N i hxy hy h₁ hcap hi hP₁ hP₂).2.2
  have hm₂ := (hsecond y H P₁ P₂ N ⌊y/H⌋₊ 0 i hxy hy h₂ hcap hi hP₁ hP₂ le_rfl).2
  have hV := mean₂_anchorMass_centered_sq_le P₁ P₂ Q N J hP₁ hprime₂ hm₁ hm₂
  rw [show 2 * (4*K^2*(H^2/H^M)) + C*(H^2/H^M) = D*(H^2/H^M) by dsimp [D]; ring] at hV
  refine ⟨hV,?_⟩
  intro ε
  let t := c / H^(1+ε)
  have hmean := anchor_count_at_exponent (ε := ε) P₁ P₂ Q N J hP₁ hprime₂ hD.le hH0 hV
  refine ⟨hmean,?_⟩
  intro hd
  have hb : 0 < d / H^(1+ε) := div_pos hd (Real.rpow_pos_of_pos hH0 _)
  calc
    _ ≤ mean₂ (fun a₁ a₂ => ((badAnchors P₁ P₂ Q N J t a₁ a₂).card : ℝ)) / (d/H^(1+ε)) :=
      mean₂_bad_event_le _ (fun _ _ => Nat.cast_nonneg _) hb
    _ ≤ (D * H^(4+2*ε-M) * d) / (d/H^(1+ε)) := div_le_div_of_nonneg_right hmean hb.le
    _ = D * (H^(4+2*ε-M) * H^(1+ε)) := by
      rw [div_div_eq_mul_div, show D * H^(4+2*ε-M) * d * H^(1+ε) =
        (D * (H^(4+2*ε-M) * H^(1+ε))) * d by ring, mul_div_cancel_right₀ _ (show d ≠ 0 from hd.ne')]
    _ = _ := by rw [← Real.rpow_add hH0]; congr 2; ring



theorem anchor_failure_at_cover_cap (P₁ P₂ : Finset ℕ) (N : Finset ℤ)
    [∀ p : P₁, NeZero (p:ℕ)] [∀ p : P₂, NeZero (p:ℕ)]
    (hP₁ : ∀ p ∈ P₁, p.Prime) (hP₂ : ∀ p ∈ P₂, p.Prime)
    {H y A C ε M : ℝ} (hH : 1 ≤ H) (hy : 0 < y) (hC : 0 ≤ C)
    (hN : (N.card:ℝ) ≤ A*y) (hM : 5+4*ε ≤ M)
    (f : ResidueChoices P₁ → ResidueChoices P₂ → ℝ) (hf : ∀ a b, 0 ≤ f a b)
    (hm : mean₂ f ≤ C*H^(4+2*ε-M)*anchorPopulation P₁ P₂ N) :
    mean₂ (fun a b => if sieveDensity P₁*sieveDensity P₂*y/H^(1+ε) < f a b
      then (1:ℝ) else 0) ≤ A*C/H^ε := by
  have hσ₁ := (sieveDensity_pos_le_one P₁ hP₁).1
  have hσ₂ := (sieveDensity_pos_le_one P₂ hP₂).1
  have hH₀ : 0 < H := by linarith
  have hh : 0 < H^(1+ε) := Real.rpow_pos_of_pos hH₀ _
  have hcap : 0 < sieveDensity P₁*sieveDensity P₂*y/H^(1+ε) := by positivity
  have hA : 0 ≤ A := nonneg_of_mul_nonneg_left ((Nat.cast_nonneg _).trans hN) hy
  have hd : anchorPopulation P₁ P₂ N ≤ A*y*sieveDensity P₁*sieveDensity P₂ := by
    unfold anchorPopulation
    gcongr
  have hmean := hm.trans (mul_le_mul_of_nonneg_left hd (by positivity : 0 ≤ C*H^(4+2*ε-M)))
  refine (mean₂_bad_event_le f hf hcap).trans ((div_le_div_of_nonneg_right hmean hcap.le).trans ?_)
  calc
    _ = A*C*(H^(4+2*ε-M)*H^(1+ε)) := by
      field_simp [hh.ne',hσ₁.ne',hσ₂.ne',hy.ne']
    _ = A*C*H^(5+3*ε-M) := by
      rw [← Real.rpow_add hH₀, show (4+2*ε-M)+(1+ε) = 5+3*ε-M by ring]
    _ ≤ A*C*H^(-ε) := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hH (by linarith)) (by positivity)
    _ = _ := by rw [Real.rpow_neg hH₀.le, div_eq_mul_inv]

end Goldbach.IsolatedLoggap
